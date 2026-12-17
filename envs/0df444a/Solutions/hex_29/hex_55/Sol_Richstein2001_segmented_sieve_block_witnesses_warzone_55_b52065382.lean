-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065382
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:01:52.737803+00:00
-- url     : https://prove2.me/submissions/61337de4-7c7f-41da-962e-620aee6bf605

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065382. Every even n in
[50000270000000, 50000280000000) is p + q with p an odd prime <= 5569 and q a prime certified by Pocklington's
criterion (frame `RSFrame`, kernel-checked by `decide +kernel`). -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace RSFrame

/-! ## Modular powering

`pw6 p a e` is left-to-right base-256 powering with six 8-bit windows, written out (no recursion)
so the kernel evaluates it as a fixed tree of GMP `pow`/`mul`/`mod` steps. `pw` is the recursive
form used only in the proofs; `pw6 p a e = pw p a e 6 1` holds by `rfl`. -/

def pw (p a e : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => pw p a e i (Nat.mod (Nat.mul (Nat.pow acc 256)
      (Nat.pow a (Nat.land (Nat.shiftRight e (Nat.mul 8 i)) 255))) p)

def pw6 (p a e : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul
    (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow 1 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 40) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 32) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 24) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 16) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 8) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 0) 255))) p

theorem pw6_eq (p a e : ℕ) : pw6 p a e = pw p a e 6 1 := rfl

/-- three windows, for exponents below `2 ^ 24` -/
def pw3 (p a e : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow 1 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 16) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 8) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 0) 255))) p

theorem pw3_eq (p a e : ℕ) : pw3 p a e = pw p a e 3 1 := rfl

theorem digit_eq (e i : ℕ) :
    Nat.land (Nat.shiftRight e (Nat.mul 8 i)) 255 = e / 256 ^ i % 256 := by
  have h1 : Nat.shiftRight e (Nat.mul 8 i) = e / 256 ^ i := by
    have := Nat.shiftRight_eq_div_pow e (8 * i)
    rw [pow_mul] at this
    exact this
  rw [h1]
  exact Nat.and_two_pow_sub_one_eq_mod (e / 256 ^ i) 8

theorem pw_spec (p a e : ℕ) :
    ∀ n acc, pw p a e n acc ≡ acc ^ (256 ^ n) * a ^ (e % 256 ^ n) [MOD p] := by
  intro n
  induction n with
  | zero =>
    intro acc
    show acc ≡ acc ^ (256 ^ 0) * a ^ (e % 256 ^ 0) [MOD p]
    rw [pow_zero, pow_one, Nat.mod_one, pow_zero, mul_one]
  | succ n ih =>
    intro acc
    have hd := digit_eq e n
    have h := ih ((acc ^ 256 * a ^ (e / 256 ^ n % 256)) % p)
    show pw p a e n (Nat.mod (Nat.mul (Nat.pow acc 256)
      (Nat.pow a (Nat.land (Nat.shiftRight e (Nat.mul 8 n)) 255))) p) ≡ _ [MOD p]
    rw [hd]
    refine h.trans ?_
    have h2 : (acc ^ 256 * a ^ (e / 256 ^ n % 256)) % p ≡ acc ^ 256 * a ^ (e / 256 ^ n % 256) [MOD p] :=
      Nat.mod_modEq _ _
    refine (Nat.ModEq.mul_right _ (Nat.ModEq.pow _ h2)).trans ?_
    rw [Nat.mod_pow_succ]
    have e1 : (acc ^ 256 * a ^ (e / 256 ^ n % 256)) ^ 256 ^ n * a ^ (e % 256 ^ n) =
        acc ^ 256 ^ (n + 1) * a ^ (e % 256 ^ n + 256 ^ n * (e / 256 ^ n % 256)) := by
      ring
    exact congrArg (· % p) e1

theorem pw_pow (p a e n : ℕ) (he : e < 256 ^ n) : pw p a e n 1 ≡ a ^ e [MOD p] := by
  have h := pw_spec p a e n 1
  rw [one_pow, one_mul, Nat.mod_eq_of_lt he] at h
  exact h

theorem e48 : (256 : ℕ) ^ 6 = 281474976710656 := by norm_num

theorem pw6_pow (p a e : ℕ) (he : e < 281474976710656) : pw6 p a e ≡ a ^ e [MOD p] := by
  rw [pw6_eq]
  exact pw_pow p a e 6 (by rw [e48]; exact he)

theorem e24 : (256 : ℕ) ^ 3 = 16777216 := by norm_num

theorem pw3_pow (p a e : ℕ) (he : e < 16777216) : pw3 p a e ≡ a ^ e [MOD p] := by
  rw [pw3_eq]
  exact pw_pow p a e 3 (by rw [e24]; exact he)

/-! ## Pocklington's criterion (the frame's primality theorem)

If `N = R * F + 1` with `R ≥ 1`, `N < (F + 1) ^ 2`, `(a ^ R) ^ F ≡ 1 (mod N)` and, for every prime
`f ∣ F`, `(a ^ R) ^ (F / f) - 1` is a unit mod `N`, then `N` is prime: `b = a ^ R` has order exactly
`F` modulo every prime factor `p` of `N`, so `F ∣ p - 1`, `p > F` and `p ^ 2 > N`. -/

theorem pock (N F R a : ℕ) (hR0 : 0 < R) (hR : R * F + 1 = N) (hlt : N < (F + 1) * (F + 1))
    (h1 : (a ^ R) ^ F ≡ 1 [MOD N])
    (h2 : ∀ f : ℕ, f.Prime → f ∣ F → ∃ z, z ≡ (a ^ R) ^ (F / f) [MOD N] ∧ Nat.Coprime (z + N - 1) N) :
    N.Prime := by
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · subst h; simp at hR; omega
    · exact h
  have hN1 : N ≠ 1 := by
    have : 0 < R * F := Nat.mul_pos hR0 hF
    omega
  have hpp : N.minFac.Prime := Nat.minFac_prime hN1
  set p := N.minFac with hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hcast : ∀ x y : ℕ, x ≡ y [MOD N] → ((x : ℕ) : ZMod p) = ((y : ℕ) : ZMod p) := by
    intro x y h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (h.of_dvd hpN)
  have hbF : (((a ^ R : ℕ) : ZMod p)) ^ F = 1 := by
    have := hcast _ _ h1
    push_cast at this ⊢
    exact this
  have hN0 : ((N : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpN
  have hdiv : ∀ f : ℕ, f.Prime → f ∣ F → (((a ^ R : ℕ) : ZMod p)) ^ (F / f) ≠ 1 := by
    intro f hf hfF hb1
    obtain ⟨z, hz, hc⟩ := h2 f hf hfF
    have hz' : ((z : ℕ) : ZMod p) = (((a ^ R : ℕ) : ZMod p)) ^ (F / f) := by
      rw [hcast _ _ hz]
      push_cast
      rfl
    have hle : 1 ≤ z + N := by omega
    have hzero : ((z + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hle]
      push_cast
      rw [hz', hb1, hN0]
      ring
    have hpz : p ∣ z + N - 1 := (ZMod.natCast_eq_zero_iff _ _).1 hzero
    have hg := Nat.dvd_gcd hpz hpN
    rw [Nat.Coprime] at hc
    rw [hc] at hg
    exact hpp.one_lt.ne' (Nat.dvd_one.1 hg)
  have hord : orderOf (((a ^ R : ℕ) : ZMod p)) = F := orderOf_eq_of_pow_and_pow_div_prime hF hbF hdiv
  have hb0 : (((a ^ R : ℕ) : ZMod p)) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hbF
    exact zero_ne_one hbF
  have hdvd := ZMod.orderOf_dvd_card_sub_one hb0
  rw [hord] at hdvd
  have hp2 := hpp.two_le
  have hle : F ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  rw [← hp, pow_two] at hsq
  have : (F + 1) * (F + 1) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
  omega

/-! ## Primality of the factors: one gcd against a factorial -/

/-- a number in `[2, B]` coprime to `k!` is prime when `B < (k + 1) ^ 2` -/
theorem prime_of_coprime_fact (k B q : ℕ) (hB : B < (k + 1) * (k + 1)) (h2 : 2 ≤ q) (hq : q ≤ B)
    (hc : Nat.gcd q (Nat.factorial k) = 1) : q.Prime := by
  by_contra hnp
  have hq1 : q ≠ 1 := by omega
  have hmp := Nat.minFac_prime hq1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hsq' : q.minFac * q.minFac ≤ q := by rw [← pow_two]; exact hsq
  have hk : q.minFac ≤ k := by
    by_contra hc'
    have h1 : k + 1 ≤ q.minFac := by omega
    have h3 := le_trans (Nat.mul_le_mul h1 h1) hsq'
    omega
  have hdF : q.minFac ∣ Nat.factorial k := Nat.dvd_factorial hmp.pos hk
  have hd : q.minFac ∣ Nat.gcd q (Nat.factorial k) := Nat.dvd_gcd (Nat.minFac_dvd q) hdF
  rw [hc] at hd
  have := Nat.le_of_dvd one_pos hd
  have := hmp.two_le
  omega

theorem blt_t {a b : ℕ} (h : a < b) : Nat.blt a b = true := by simpa using h

theorem blt_f {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · exact absurd (by simpa using hb) h

/-- the top pool: the product of the primes up to `31622`, as a literal. Nothing assumes what it
is: `PR_ok` checks in the kernel that every `i ∈ [2, 31622]` shares a factor with it. -/
def PR : ℕ := 0x6ce42a43cfcb5915ed5583ea973f79a6af8a6528fc818d18ce8d97a69d0a0e84219237c85ef5d8d76579a89867a4e60cf55a2b2516f8462409a633cb30cabbb812eb9925498a32ece37b5f0d7c8d0235e1c5ce3cb03bd56256e5670e74e39a709ca8552931e2b38aa979414c2508fc6bf6797ca039610d4a49e14f49de52d67fdc1cca2a62ab285a3df0a7605c82a6df785ebbbc1bba8b062b469c4c4fb0734f9a414cb09e5f721b4859550d54f4f62439c4321cd03152ca6c49d284ffe0934639126f90de99e61091502c7120f4e5aac6cf34304ffd6406ec387fd3b00f432b64d9aeebc733147f1aa8932b9f885eb990ac7f6c0554ad4d6b26b220194fe9db16e832a9ca35a68403968df0225c60e41b0c6c1635acf176a8a24fe86f9c1286692a0ee45e61a5d802ef4d4918c5fc945a797a1dfa232a7e27d35de1b0b537592c1b99a0e0cfbb4c51f5916b1c63f1c074e6c7fcb58f998c16d5b0a5497d655099463b456622365bb7aa90799fc15a9f40bd526682e7f15c83262b5a696ce2995277e7d08f8070c02ac5f8a9961343be897e774c33da8d2e92ace0704c15afe251898b5bd2e01d23e5998d88cebcbd355b36ed4bd846eb95ce6f2c329326857215d43b98d076b0750bc0bf9ae88786d02c4635be59d85a48f72adb37fbec94a56a9d80d908a3dedc91e101a488e2caf0754a15e37a8fc26d0e6a571e99e61885ed61854f00e485b6629a5b67b4195d3e2c0448f20a50f2ac6d2044cb53ca645289c4ef21dca8cbccd44d85c08ba0efd83200b547bfcb9f5fed2f8d96d965fca0c882ec9087219becf5484fbc32a4a7d282f020530e5579f8a1ea6d27b599bdae9dca19f4e0d76df7a47fda87e9f3b9462ac109050b05dc30c62970345ea959021d7a76a177f54305e37a5630a7d596ae63901b2230d88ef890307b4f690a98965a0bc1d34c5c92c300802b5eb096598c3c8cd36d16ef11e81dc23e1d2fed2c18234190bc31203a2b932af9cba237c2dca1b304c89971a65547038a44da5852914f4c3478083b78a73f85071961701c019a700cdb022bda90a22b93d1316d3e7a733ee285a2c972557d5d6ca3d9b86c7138056e33f2ec6efee41a5e6b1427899e3dca6b1d9415781fdb2092dedd7695102a38cc52a202230b2c792d27bf65c646f67e9a4c82cf46db4625ff8f1469ac2518db8f5e4a37f20c3cc993e04b8357ad0349b177e8306cad7e396c3b9b5fd9bf495cedf18e90679b36bde60a2cd1b17e8ccf1037236eec86a8c18cb46a835792ed8dbc794c19e0cec08de7dd5a4bbc357ee474b1a08462478128c06400e3eb6c0981b12652c28dcd1b6778dc509d75da49654e3a36493c5c5a47793b0a1156f28d887f2e004fa4fb1a9ac4d8b818ab6102d57b6d6f8724ed123a97a862df0f4ddaec862f3a1c47bbce430729e4e0d848ab212daee2d8f22eaa3efbeb171d601d08d67e822d9db128429e6302684036244b841016ab6a1b912452d84edea230c201d9ffdde3b3e1078774e835a93fa5e039e5981380fe37e1b54c6f8a3ad47efbcb6963be5936a1513b15dd24d0d047c2d5c53f88799a9aae02e167aa3117f2cbcaa76031ec75ee4b415965282caeb7dfb83970dd30006b7ee4a1619fc18526ab3347fcedfaae32b3d56dbb2c62f15efc275e1f9fba32fe85e8a30f3d35b65732fd58531f98a9810f357b8392e8935af8c41adf6d711241defddd595934237f14524895fcc96131820ff03794880b5d02d7743099df39736bbc0b09a368bb6dc6f3a9d56259a354eded3c69e1b0ea12a494e3675e0767e985b77d3cc3cfb6473d479a9f7655503774e376cb0487c25fd733fed6cefcf9635d4d36e60307ebc2c1421ce2bb6e66c09128b0215ce5f9c3b682d37bb487079a268c93227d95bf8ccacc025e3dd14e3e6189eafa963053505da95f77e4404f234938114e90e87fee6ab52202101edc78bf33d58a68e3e1ae21140251c9968c1582bcd145e5a0a0dc06a0b51588d4b19dc0f26e9c34d3acc80152e2362a3c72a72a62a07ad3f7c3a5fa28a6a6db6fcbd45002a0c72bcf0be38b50016e4cda04907a9ed0b4fd7832c463b165483c49ce5f092e89122c6111aa04bdd068324b5565501b34ecabf8a8c11aca9ad01740d3071ac4726d4d51bee7ce217984ac44957fc2d68fe83e80696b5cd98ad187f2aabf2be6de83572d2fd7d1f9145cec8b05fe027c008156111ded4bc850e797a5880abed4176f5d6f607ffc8bccf32287cdbcd55ec7f9f3be5da8723aa148b139d8bd417fee1d83da2fa443f9c058e3cab15f044a08ede9bbac8690bd5e98a884c2fdf28a1f7c036416fd74fd64552900f0f622bf31938e2b0208fc317c6d96df7243557671a986c623eed86537396625e8130e5a7f40cfe2b9bb5562e76f0620f584f6b38d435243998b5e28b3fd30bdc5541d88b5efb7b8e43a855dc318cbf6f000a8c92b37a803a1bd29c402b08b3242d4fc3784f4ad1c18b0f1c37bd3e3c8b9fc549409c074313237ef6435797910de927f432e101ace8308a54ce2ca1296836d8e3f45f159fbff6753e9911a96c7d220496776c99418b82b3e4597659013a8ef16adfa8dda265d55da9977c10cbab15d40e3e31771826b71991d1cc02e6f6480497102abf298c0421de6cce8c541be3bd9e1e52ad7e1b6928537bb261074558bc893024439bad0de3b1795e609e3e42e5f4ef269f69a67824dedf4b43d3696c31837552cecc52b989c47c4a0b1cb1854a83a3ea74f19de449afd36df6b81f3146142b33e84c91139c1b46a2e135d89da7ee5c0e902b273afea5d3deed91233e932531d809cd60bdc5f8edc9c2d15ae6573e7177dd9ec9fd41e1577db6d9a653a43bda59aa9c827cf4e80d0cb04bc22df1d3d172fc71e46b70677f85b114238293a3f01e3422715af69c7374a3e7af5e1a3fcd4f76c41ba361badf0598dd315461bcd2cdeb532738ef835cdcfd2ed2261f093e95f0d1b9b0a2b8fa19e710549ee77d2dbe16a8728e2bd9d875063728ad39ccbe8551ca004fd8ff44d1a855bb07ca758cae807a8cfb50f5eb59fe5db0eb7374e713adb765cbbb12f2b26745c05090fe70e06c092219a1de27ebd7561a6796b27afad76597982df2d775e8ef355f05f744767ed52ce1f2ff94d17a885d87e7e6135857b62b1e3ccf009d52d0e4ba26fa2749ed3cad2b792b63d5b0f9f1cca8859c6daa12bc05896db47d8e33c2a22136a408e26707c126fb6f8a8a8caa97f916743e37bcc76be0168f4490d54951cecc2bb7f91cc3c8f0d0103c32617301752c41a95eab255b1bf4feb77e3e45c8e8b76ac3a87ca91b023b2d1b43d79787e9d83eb797811e81a6c4039d4a119bc58057a177676f35461d39e2f2afb27f399179e80b70d8422b80f8e145ba81d20d5a76b711d55d0380d77568f1bbd45c3a4b885ad96f109b1e2ac3d813b97985f60f38f2fca8edac44df73099417d9cfb1210933cfabbb2fa8932b1bc766292814bf2f80656e367739aa9872ecdbdc0308b181897c470ee926b6ead918db968eb2e3aaa24ee4e54ecd9abee71d94b8d0ce03739e197bd45bea25a92c3eda792afbe8716898843db662a59edefc2ffef39d6baa3feeb6319991bf33dc32f0b8c6e1fa6de240fb2671c001fcd5408b82cf543771cbdba6703a7472b6c7a7a5d18e983a91a0517c781758bad8536957da3129be70a29d6760635da83796f2064d3b078c7827ade2e0d6ea92118dd3cb01693d632cc530a3dcf54ae392c24df2abe4c013c6c08f2dc7b4f1a50c4784133ca2093520a5a16e559a125b0660f8b47b456a68d1ee040d869d938c312b60139dd28d435bc03ad4822030a58219a6b89dd5b138acfa3f3920e59fd2a374fe38b7bb749c0563cce5bb65851f418eaad7a0688c7770648693108951f2235c5dcfcecb2f9ecb0a206768640aabd866589f9ea63fbd47d9b0da24a161db9a8bdbbf5823ec46a951a5896764ee6e42beafebb8fa3b4a569ab87ec145af5b3108274eb27092516e5154d6e355482d0e5c9ed862835ea17947d9e00daf01c33b03614ece95c844d559a30dfa24e126248c70bff241e28a3508c3cfb8855bfc7a20cdfe499541ddc86bfa27a72f08d4d31783969463588e6b179dbf81100793016f6e947901631ff56be5c115df3071073b5d9d74d75c06482c3af2ec0a198ef8779fb75155d68041bccd3011c8fb624a29e002582502a9ea1ac55962395dae660594eef7894ad4c7c5591f27c8d1b15cca8c0907ee13265575169a2371733eeef84e003418d30e545e4877a4ecd9bcb9190e5d85daa592d627b6b04bb0d317a68d11f0e6088a65f2d612b39d26439db8c25a7bc844901fd687c29f513baa20643f3423ba0b0ebaded772f1ab8dec94c92802fb2e480bc3a9200b735126cb60184157e9646bd88610a39d8a8ffb4ada694e387987670c3018c4517f6f2d44cabe0a33d0431b5996e385318d4aaa14fa2b53eb21cf40a598464a5a2d1504aebf68fcd11d9e0123f92edfe80720c16c0f7333924d036cba49abc8f80626670d2e26b0e3e094aa1dcf98dd1c443e697ef1a2debe6c03eb358d5d937de74ce8f052f297594db5516a24ae8e41f6d01dc1338e3fb3e090255a86cf3ee5c2c1879ad3e5ca9ab035a1127b41ddc166cb984c18672aab755a26cd4d9487ea0025e2effecfb310e68d8051ea6a88bbf1ee78fb489216a94dafb2b9436abd9dfc2b961819bbf55b66a55500b34413b06ce843c9fde04e0ccffa580150c3c7309f240dc50bdc7d323f0c6d21f942070812eb319705aa9d2be0d8aa7c009a0823c8b4be5ec105e951ca0fdfcb4bd15a4a98829ba3aed86c379f108f7e7db16f43e3aa5679dbb08ffa3850e31e26a35798f735963a5e180228e57c7890d347f3e7f332c2e6c358de62ad06b2e7f99fc5370749f3b87e230db43ee8deaafa5ea7fff503a2e6a58356fa765b34aa65562e48f86da87a1fff194f4e57a633ac0884dd6c92a292323888e522a49126bc1795f653db625ec2e3b4284526079508e9b67be8a950b5312b9237c274be40af49aa2fa033dc86cc92e8fc3b11807de26044595152ec592343106cf1d02d7ae2190b3769aab8755929111a1217e70626a3c9efc5535c837a619ba0e428bcae3c5780eb7df70a869eed9c2d5fe07833651a8b7aff57431be20d3c46943a90fde0bf6210a01196736cf3bc0ac99fa868b934bc4ef5163ca58d5a4258bb9d5eb95cc1636fa8feb6f0255a980227871fd86abec56e800273bbd2f52e0337a912aa91b875b2c94a95c75699c11c44fdac1661ba25b89373847820815a7664f7a21b76d5d64460f5f5c8d6ac9a7251f30107a4b68be085163fe26b547e929447e494616489d32561312bcccf588680a8c765a5bd94929364576ad34e76a165119de9b04a13232c81e18928696a0999998e16440cbc32b4df811cb954f1d33ceeee83a4b868e498855d2f56e8ff90caa48a1a292dec941ecc74513861bfb83384c69127e377c948315dded0b60840e3c4a76b2c60389d10ec014e1ccc7f3b03e9f30be5698ebe1f6110a6c70af8b0ed6fddfcc93ae68b784919eb64628051903039c6f1a95f6e1610b49151cb9278e9023ae492b9d9f881bc17a4d0c5419bff35b6af57151c61db52917437d6550cb286eecf58b9ed8a16b834731f6c343ddc6422301275759e3f836fb471c2d66e84afe9f951a6357f876a692b3af71270506c062baf5f962891c25bff1d2b7b05f44b535a7c3fc7d1ea8aa1ecb47e8d920b16bfcf5158a77d243a667845ae174788970ba4d16ad3b9755a8caa98d78cd47810cbd5199476308f20f05b37bf2b0f576d247cc547e4aa883296715d55a175a6fbeae05333b838fd3be26fca3dffca3e103afbba8661ff9c4167d553e9461dee62d5612e7c3d3e74063b09b186d63b87c9eb72c9940a37b705cf31acbe1b837ba26377ccceda022c855e4b9694e3be8286c5a0da559e8993af1c9cc815c5e0a15cada0333a064b6829bc9bfd97825c9516e8454aadc1cff002848022a255cf835773512943168bbb1811889dc80e8e7a01d55ea25da2aebea5bb2d919f190e6ad7fb60afd51a8409aa17e5a2444c349bab06d0c57f2f19fb16f4198f97f08bdce69f5b038952fe00e3a8226a6d5e7df22814b173b80d8f90e9babd770bde879902851a8bf15d732d85671779eb298531df8be3ca2e114e6a424556283e67fc983c703fce1fc064a7577c48fe06b26d3f693a5cb3d338791e0b41d3d2d1d8dace9f31bc8144460782b7f57ca53b89236d8b46f2b6953a34098f5e3365b02316d0a101687d9bdc000f93a1ec4d4af40ad5537d8cb3bf73ec18c8159926a068a825c07f8b1f10e10b0514fb92fb7773dbe4f2c7969dc81afff9dd2126a9e74c2059c0ed6e5a3942c8a585463047bd78a03908174642b0effeb3f9936ae869e9645cc3b2da0165a72ab2288a8b6dbb5f72782bff941a3bbb294291c8c2443b8a8576b141013dd48015a673894c4e48532a5f8a07f2375ced245fe077a1c353b071427c84d1dc4ad0464622b94e1af3b12d1ef5b8f3531a684038aa15ac1efc98d5441ff47c5c7abe52192bccab58fa62508437a9dbf550a587f8aaa6d854a9908593237c105d495664f96c161224a910a2ec24169df83e26fcae91bd0b50b52edb4a84b1ab3b67986bdfbce11edee540a5ff295f7bff09ef5e99546ccc972368d36223b8f936f2c21e582baf09df318848137c34a0a590008373f3fb87d6002a77dbc28c1f589752106f18b668aa6abce3b26f17902931030d25f468b7f03e9bee0fb2d80c8df12abc808a035db4bfe02a4963469c90ebfddaa12694cfff73cc776613e2beecaf9f53531498fba9d49d6c6c4c0460704fe177f3f7f4bfd680b210ac44187cda2e8629d353b1d733acf0831f8ce5775ed105324d4c147b1a662ab800faf8f069662973c1de38102bd4abdcbdac72816140668e11d2bb0034e0eb667608a9f150c9289c58098f62ccca7d282a7c45b01b3c27532240ea85ccb169db684eead97a655c4fe9ba160fd4a04413b293dfda94460a5c1b44901e34d51afbd7ba092bc7c1d522f78593c7bce83ad7f9b2a415e0e5b5a563b8abb5f5fe51418eaa4456fb2cdefca0e2fe7753e39776c50e80b03f9cc2b69f3bb9014b00d67fc6b9e3443a8b2f9464550c58aea7e9cc358ef1ef5456c38bdacc4309b47c23558335283105d8c4c728ada3443858a58567d2acd302f80994ca4a79142f82cb0c4d792a611858d2db6da9529870ccbf8a7a6ed627f8c64fff70c0da5a4d7cd1b455bca555f7dfe91c37f038f7a8c8955c5865e5a4c602aeadbf816156fb7fbb7486a0abeee092cdf7e7d1b2c42416e83e27d29dd396531104dc9902b7ab22cffc29743a6846e19c53336eff93c0a4761e1bf7ae6b36f731de8b67883a8e719f38757f5b66db5f268eaeaddd5b94eb83037774431cda571153c202fc61f222ace984e52083f0a7b2fd40528401e3f37e9a5a63f9d2ea0c774f6d96dd68979bdb3c03e7f195589160892b97cb899e48f1acfb002fee57e19cb3a68971d5d94c5ea0a86ee8ee8560efe9bc9b0ac0b7fd02dd115139a34e621f39947f1d68d7d04353700e04fec8883ee377588079b6a1b9cc50b2902ad548954c80e60fd700a8aa53cf1e0034cf2752f6de95ba26ffcb721629c2e454e3930ae6d9a46b83df9e403a1566363b4e6aa33f6ecb97e1b21f92367ac539f9a428f3ee8a178d8419d409e73c1aa4754649d7a57869c3254464e47345959a8dcba02d12120b937b8671188853756049ab5a0b5f29662aef9cf2cbe0ee8143f902ac46b236d6a52bb05c690a7127d9c685880c209c53985efa942b4a7dc2909b04f4dc0681d48848efb6f82c24aa97a4cad5ff68aeaea6abb1203889b5c2d90369e028f13d7fdd27bb53347ee458ac5e1d5979538c1d1e970b8c033a5b1935fef72

/-- `allg P a n d`: every `i ∈ (a, a + n]` has `gcd i P ≠ 1` (binary split; `d` is fuel) -/
def allg (P a n : ℕ) : ℕ → Bool
  | 0 => false
  | d + 1 => cond (Nat.ble n 1) (cond (Nat.beq n 0) true (!(Nat.beq (Nat.gcd (a + 1) P) 1)))
      (allg P a (n / 2) d && allg P (a + n / 2) (n - n / 2) d)

theorem allg_sound : ∀ (d P a n : ℕ), allg P a n d = true →
    ∀ i, a < i → i ≤ a + n → Nat.gcd i P ≠ 1 := by
  intro d
  induction d with
  | zero => intro P a n h; simp [allg] at h
  | succ d ih =>
    intro P a n h i h1 h2
    simp only [allg] at h
    cases hb : Nat.ble n 1
    · rw [hb, cond_false, Bool.and_eq_true] at h
      by_cases hi : i ≤ a + n / 2
      · exact ih P a (n / 2) h.1 i h1 hi
      · exact ih P (a + n / 2) (n - n / 2) h.2 i (by omega) (by omega)
    · have hn := Nat.le_of_ble_eq_true hb
      rw [hb, cond_true] at h
      cases hz : Nat.beq n 0
      · rw [hz, cond_false] at h
        have hn0 : n ≠ 0 := by
          intro h0
          rw [h0] at hz
          exact absurd hz (by decide)
        have hi : i = a + 1 := by omega
        rw [hi]
        intro hg
        rw [hg] at h
        exact absurd h (by decide)
      · have := Nat.eq_of_beq_eq_true hz
        omega

/-- every `i ∈ [2, 31622]` shares a factor with `PR` -/
theorem PR_ok : allg PR 1 31621 20 = true := by decide +kernel

/-- a number in `[2, B]` coprime to `PR` is prime when `B < 31623 ^ 2` -/
theorem prime_of_coprime_PR (B q : ℕ) (hB : B < 31623 * 31623) (h2 : 2 ≤ q) (hq : q ≤ B)
    (hc : Nat.gcd q PR = 1) : q.Prime := by
  by_contra hnp
  have hq1 : q ≠ 1 := by omega
  have hmp := Nat.minFac_prime hq1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hsq' : q.minFac * q.minFac ≤ q := by rw [← pow_two]; exact hsq
  have hk : q.minFac ≤ 31622 := by
    by_contra hc'
    have h1 : 31623 ≤ q.minFac := by omega
    have h3 := le_trans (Nat.mul_le_mul h1 h1) hsq'
    omega
  have hm2 := hmp.two_le
  have hg := allg_sound 20 PR 1 31621 PR_ok q.minFac (by omega) (by omega)
  have hdF : q.minFac ∣ PR := by
    rcases Nat.coprime_or_dvd_of_prime hmp PR with h | h
    · exact absurd h hg
    · exact h
  have hd : q.minFac ∣ Nat.gcd q PR := Nat.dvd_gcd (Nat.minFac_dvd q) hdF
  rw [hc] at hd
  have := Nat.le_of_dvd one_pos hd
  omega

/-- the factor pools: `k!` with `k` below the tier and `(k + 1) ^ 2` above it, then `PR` -/
def fpool (f : ℕ) : ℕ :=
  cond (Nat.blt f 9) (Nat.factorial 2) (cond (Nat.blt f 81) (Nat.factorial 8)
    (cond (Nat.blt f 6561) (Nat.factorial 80) (cond (Nat.blt f 31684) (Nat.factorial 177) PR)))

/-- `f` is prime: `f = 2`, or `2 ≤ f < 31623 ^ 2` and `f` is coprime to its tier's pool -/
def fOK (f : ℕ) : Bool :=
  Nat.beq f 2 || (Nat.ble 2 f && Nat.ble f 1000014128 && Nat.beq (Nat.gcd f (fpool f)) 1)

theorem fOK_prime (f : ℕ) (h : fOK f = true) : f.Prime := by
  unfold fOK at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.eq_of_beq_eq_true h]
    exact Nat.prime_two
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h1' := Nat.le_of_ble_eq_true h1
    have h2' := Nat.le_of_ble_eq_true h2
    have h3' := Nat.eq_of_beq_eq_true h3
    unfold fpool at h3'
    by_cases c1 : f < 9
    · rw [blt_t c1, cond_true] at h3'
      exact prime_of_coprime_fact 2 8 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c1, cond_false] at h3'
    by_cases c2 : f < 81
    · rw [blt_t c2, cond_true] at h3'
      exact prime_of_coprime_fact 8 80 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c2, cond_false] at h3'
    by_cases c3 : f < 6561
    · rw [blt_t c3, cond_true] at h3'
      exact prime_of_coprime_fact 80 6560 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c3, cond_false] at h3'
    by_cases c4 : f < 31684
    · rw [blt_t c4, cond_true] at h3'
      exact prime_of_coprime_fact 177 31683 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c4, cond_false] at h3'
    exact prime_of_coprime_PR 1000014128 f (by norm_num) h1' h2' h3'

/-! ## The certificate of one prime `q`

A record gives `a`, `R` and the explicit prime powers `f_i ^ e_i`; then `F = (q - 1) / R` and the last
prime `fr = F / ∏ f_i ^ e_i`. -/

def prodP : List (ℕ × ℕ) → ℕ
  | [] => 1
  | pr :: l => Nat.mul (Nat.pow pr.1 pr.2) (prodP l)

theorem prime_dvd_prodP (f : ℕ) (hf : f.Prime) :
    ∀ l : List (ℕ × ℕ), (∀ pr ∈ l, pr.1.Prime) → f ∣ prodP l → ∃ pr ∈ l, f = pr.1 := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp only [prodP] at h
    exact absurd (Nat.le_of_dvd one_pos h) (by have := hf.two_le; omega)
  | cons pr l ih =>
    intro hl h
    simp only [prodP] at h
    show _
    rcases (Nat.Prime.dvd_mul hf).1 h with h' | h'
    · have hp1 := hl pr (List.mem_cons_self ..)
      have := (Nat.prime_dvd_prime_iff_eq hf hp1).1 (hf.dvd_of_dvd_pow h')
      exact ⟨pr, List.mem_cons_self .., this⟩
    · obtain ⟨pr', hm, he⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h'
      exact ⟨pr', List.mem_cons_of_mem _ hm, he⟩

def zOK (q y F f : ℕ) : Bool := Nat.beq (Nat.gcd (Nat.sub (Nat.add (pw6 q y (Nat.div F f)) q) 1) q) 1

def certOK (q a R : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  Nat.ble 1 R && Nat.blt R 16777216 && Nat.blt q 281474976710656 &&
    Nat.beq (Nat.add (Nat.mul R (Nat.div (Nat.sub q 1) R)) 1) q &&
    Nat.beq (Nat.mul (prodP ps) (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps))) (Nat.div (Nat.sub q 1) R) &&
    Nat.blt q (Nat.mul (Nat.add (Nat.div (Nat.sub q 1) R) 1) (Nat.add (Nat.div (Nat.sub q 1) R) 1)) &&
    fOK (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps)) && ps.all (fun pr => fOK pr.1) &&
    Nat.beq (pw6 q (pw3 q a R) (Nat.div (Nat.sub q 1) R)) 1 &&
    zOK q (pw3 q a R) (Nat.div (Nat.sub q 1) R) (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps)) &&
    ps.all (fun pr => zOK q (pw3 q a R) (Nat.div (Nat.sub q 1) R) pr.1)

theorem certOK_prime (q a R : ℕ) (ps : List (ℕ × ℕ)) (h : certOK q a R ps = true) : q.Prime := by
  simp only [certOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hR, hR24⟩, hq48⟩, hRF⟩, hPF⟩, hlt⟩, hfr⟩, hfs⟩, h1⟩, hzr⟩, hzs⟩ := h
  set F := Nat.div (Nat.sub q 1) R with hFdef
  set P := prodP ps with hPdef
  set fr := Nat.div F P with hfrdef
  set y := pw3 q a R with hydef
  have hR' : 0 < R := Nat.le_of_ble_eq_true hR
  have hq' : q < 281474976710656 := Nat.le_of_ble_eq_true hq48
  have hRF' : R * F + 1 = q := Nat.eq_of_beq_eq_true hRF
  have hPF' : P * fr = F := Nat.eq_of_beq_eq_true hPF
  have hlt' : q < (F + 1) * (F + 1) := Nat.le_of_ble_eq_true hlt
  have hfrp : fr.Prime := fOK_prime fr hfr
  have hpsp : ∀ pr ∈ ps, pr.1.Prime := fun pr hm => fOK_prime pr.1 (hfs pr hm)
  have hF1 : 1 ≤ F := by
    by_contra hc
    have hF0 : F = 0 := by omega
    rw [hF0] at hRF' hlt'
    omega
  have hRq : R < 281474976710656 := by
    have : R ≤ R * F := Nat.le_mul_of_pos_right R hF1
    omega
  have hFq : F < 281474976710656 := by
    have : F ≤ R * F := Nat.le_mul_of_pos_left F hR'
    omega
  have hy : y ≡ a ^ R [MOD q] := pw3_pow q a R (Nat.le_of_ble_eq_true hR24)
  have hpow : ∀ e : ℕ, e < 281474976710656 → pw6 q y e ≡ (a ^ R) ^ e [MOD q] := by
    intro e he
    exact (pw6_pow q y e he).trans (Nat.ModEq.pow _ hy)
  apply pock q F R a hR' hRF' hlt'
  · have := hpow F hFq
    rw [Nat.eq_of_beq_eq_true h1] at this
    exact this.symm
  · intro f hf hfF
    have hFf : F / f < 281474976710656 := lt_of_le_of_lt (Nat.div_le_self _ _) hFq
    have key : ∀ g, zOK q y F g = true → g = f →
        ∃ z, z ≡ (a ^ R) ^ (F / f) [MOD q] ∧ Nat.Coprime (z + q - 1) q := by
      intro g hg hgf
      subst hgf
      exact ⟨pw6 q y (F / g), hpow _ hFf, Nat.eq_of_beq_eq_true hg⟩
    rw [← hPF'] at hfF
    rcases (Nat.Prime.dvd_mul hf).1 hfF with h' | h'
    · obtain ⟨pr, hm, he⟩ := prime_dvd_prodP f hf ps hpsp h'
      exact key pr.1 (hzs pr hm) he.symm
    · exact key fr hzr ((Nat.prime_dvd_prime_iff_eq hf hfrp).1 h').symm

/-! ## Small primes `3 ≤ p ≤ 5569`: the bit mask `SPM` -/

def spOK (i : ℕ) : Bool := Nat.ble 3 i && Nat.ble i 5569 && fOK i

theorem spOK_prime (i : ℕ) (h : spOK i = true) : i.Prime ∧ i ≤ 5569 := by
  simp only [spOK, Bool.and_eq_true] at h
  exact ⟨fOK_prime i h.2, Nat.le_of_ble_eq_true h.1.2⟩

def mkSPM : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => mkSPM i (cond (spOK i) (acc ||| 2 ^ i) acc)

theorem mkSPM_bit : ∀ (n acc j : ℕ), (mkSPM n acc).testBit j = true →
    acc.testBit j = true ∨ spOK j = true := by
  intro n
  induction n with
  | zero => intro acc j h; exact Or.inl h
  | succ n ih =>
    intro acc j h
    simp only [mkSPM] at h
    rcases ih _ j h with h' | h'
    · cases hs : spOK n
      · rw [hs, cond_false] at h'
        exact Or.inl h'
      · rw [hs, cond_true] at h'
        rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at h'
        rcases h' with h'' | h''
        · exact Or.inl h''
        · have : n = j := of_decide_eq_true h''
          subst this
          exact Or.inr hs
    · exact Or.inr h'

/-- the odd primes up to `5569`, shifted down by `3`: bit `i` stands for `p = i + 3` (a literal;
`SPM3_eq` computes it once in the kernel) -/
def SPM3 : ℕ := 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504000010410100404410004500100010410104410004014010014010504500410010100000514404000400004100014000500500110014110410500000010014500000404404100110400510000004000500400004110010400404400110100500000014104400100100404104010100004410104400100014414004010004404014010510104510410114010004004404000500100000414110100400010000004410100104400104100104414410004110504000014004410404500010114000404110000010000404014414000500100514004100400100500410114410104000014000500004104004014510400100010100100400510400010410404014004014400000510400004010504504400110110104410010100100104514010010510104510004010000404104000000010500114414114000100400414104400404104010100500000410404104510000414014010500504400410104110004104404010110000114400114400100514014004010004404410110410100404010104400504114010014410504100414104010400014004110110100114404110500500404404110410104500410004510004014414104100504510010014500504110414014110004514404110510504114414114515

theorem SPM3_eq : mkSPM 5570 0 >>> 3 = SPM3 := by decide +kernel

theorem SPM3_bit (i : ℕ) (h : SPM3.testBit i = true) : (i + 3).Prime ∧ i + 3 ≤ 5569 := by
  rw [← SPM3_eq] at h
  rw [Nat.testBit_shiftRight] at h
  rcases mkSPM_bit 5570 0 (3 + i) h with h' | h'
  · simp at h'
  · rw [Nat.add_comm]
    exact spOK_prime _ h'

/-! ## Even-position masks -/

def ev : ℕ → ℕ
  | 0 => 1
  | j + 1 => let e := ev j; e ||| (e <<< 2 ^ (j + 1))

theorem ev_bit : ∀ j i : ℕ, i < 2 ^ (j + 1) → i % 2 = 0 → (ev j).testBit i = true := by
  intro j
  induction j with
  | zero =>
    intro i h1 h2
    have : i = 0 := by omega
    subst this
    rfl
  | succ j ih =>
    intro i h1 h2
    simp only [ev]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true]
    by_cases hi : i < 2 ^ (j + 1)
    · exact Or.inl (ih i hi h2)
    · right
      have hp : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
      have hev : 2 ^ (j + 1) % 2 = 0 := by
        rw [pow_succ]; simp
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, ih _ (by omega) (by omega)⟩

/-- the even positions `0, 2, ..., 32766` -/
def EV : ℕ := ev 14

/-- the even positions in `[lo, d)` (for `d ≤ 32768`) -/
def emask (d lo : ℕ) : ℕ := ((EV % 2 ^ d) >>> lo) <<< lo

theorem emask_bit (d lo i : ℕ) (hd : d ≤ 32768) (h1 : lo ≤ i) (h2 : i < d) (h3 : i % 2 = 0) :
    (emask d lo).testBit i = true := by
  unfold emask
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  have hEV : EV.testBit i = true := by
    unfold EV
    exact ev_bit 14 i (by norm_num; omega) h3
  have : lo + (i - lo) = i := by omega
  rw [this, hEV]
  simp [h1, h2]

theorem land_bit (M E i : ℕ) (h : Nat.beq (Nat.land M E) E = true) (hE : E.testBit i = true) :
    M.testBit i = true := by
  have h' : M &&& E = E := Nat.eq_of_beq_eq_true h
  have := congrArg (fun x => x.testBit i) h'
  simp only [Nat.testBit_and, hE, Bool.and_true] at this
  exact this

/-! ## The coverage walk

`Cov n`: the even number `n` is `p + q` with `p` an odd prime `≤ 5569` and `q` prime.
State `(pos, M)`: every even `n ∈ [start, pos)` is covered, and bit `i` of `M` means `pos + i` is
covered. A record proves the prime `q = pos + d - 3`, checks that the even positions of `[pos, pos + d)`
at or above `start` are covered by `M`, and moves to `pos + d = q + 3`, adding `q + p` for all `p`. -/

def Cov (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ≤ 5569 ∧ p ≤ n ∧ (n - p).Prime

def Inv (start pos M : ℕ) : Prop :=
  (∀ n, start ≤ n → n < pos → n % 2 = 0 → Cov n) ∧ (∀ i, M.testBit i = true → Cov (pos + i)) ∧
    pos % 2 = 0

def stepOK (start pos M d q a R : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  Nat.ble 3 (Nat.add pos d) && Nat.ble d 32768 &&
    Nat.beq (Nat.land M (emask d (Nat.sub start pos))) (emask d (Nat.sub start pos)) &&
    Nat.beq (Nat.mod q 2) 1 && certOK q a R ps

theorem step_sound (start pos M d q a R : ℕ) (ps : List (ℕ × ℕ))
    (hq : q = Nat.sub (Nat.add pos d) 3)
    (h : stepOK start pos M d q a R ps = true) (hI : Inv start pos M) :
    Inv start (Nat.add pos d) (Nat.lor (Nat.shiftRight M d) SPM3) := by
  simp only [stepOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h3, hd⟩, hm⟩, hodd⟩, hc⟩ := h
  have h3' := Nat.le_of_ble_eq_true h3
  have hd' := Nat.le_of_ble_eq_true hd
  have hodd' : q % 2 = 1 := Nat.eq_of_beq_eq_true hodd
  have hqp : q.Prime := certOK_prime q a R ps hc
  have hq' : q = pos + d - 3 := hq
  obtain ⟨hI1, hI2, hI3⟩ := hI
  refine ⟨?_, ?_, ?_⟩
  · intro n hn1 hn2 hn3
    by_cases hn : n < pos
    · exact hI1 n hn1 hn hn3
    · have hb := emask_bit d (Nat.sub start pos) (n - pos) hd'
        (by show start - pos ≤ n - pos; omega) (by show n - pos < d; change n < pos + d at hn2; omega)
        (by omega)
      have := hI2 (n - pos) (land_bit M _ _ hm hb)
      have e : pos + (n - pos) = n := by omega
      rw [e] at this
      exact this
  · intro i hi
    have e1 : Nat.lor (Nat.shiftRight M d) SPM3 = (M >>> d) ||| SPM3 := rfl
    rw [e1, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at hi
    rcases hi with hi | hi
    · have := hI2 (d + i) hi
      have e : pos + (d + i) = Nat.add pos d + i := by show _ = pos + d + i; omega
      rw [e] at this
      exact this
    · obtain ⟨hp, hp5⟩ := SPM3_bit i hi
      refine ⟨i + 3, hp, hp5, ?_, ?_⟩
      · show i + 3 ≤ pos + d + i; omega
      · have e : Nat.add pos d + i - (i + 3) = q := by show pos + d + i - (i + 3) = q; omega
        rw [e]
        exact hqp
  · show (pos + d) % 2 = 0
    omega

def pairs : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k + 1, G => (Nat.land G 8388607, Nat.land (Nat.shiftRight G 23) 31) ::
      pairs k (Nat.shiftRight G 28)

/-- the walk over packed record groups (`G ≤ 1` ends a group; a record is `d` (14 bits), `a - 2`
(1 bit), `k` (2 bits), `R` (23 bits), then `k` pairs `(f, e)` of 23 + 5 bits); `f` is fuel -/
def seg (start pe Me : ℕ) : ℕ → ℕ → List ℕ → ℕ → Bool
  | pos, M, [], _ => Nat.beq pos pe && Nat.beq M Me
  | _, _, _ :: _, 0 => false
  | pos, M, G :: l, f + 1 =>
    cond (Nat.ble G 1) (seg start pe Me pos M l f)
      (stepOK start pos M (Nat.land G 16383) (Nat.sub (Nat.add pos (Nat.land G 16383)) 3)
          (Nat.add 2 (Nat.land (Nat.shiftRight G 14) 1)) (Nat.land (Nat.shiftRight G 17) 8388607)
          (pairs (Nat.land (Nat.shiftRight G 15) 3) (Nat.shiftRight G 40)) &&
        seg start pe Me (Nat.add pos (Nat.land G 16383))
          (Nat.lor (Nat.shiftRight M (Nat.land G 16383)) SPM3)
          (Nat.shiftRight (Nat.shiftRight G 40) (Nat.mul 28 (Nat.land (Nat.shiftRight G 15) 3)) :: l) f)

theorem seg_sound (start pe Me : ℕ) :
    ∀ (f pos M : ℕ) (l : List ℕ), seg start pe Me pos M l f = true → Inv start pos M →
      Inv start pe Me := by
  intro f
  induction f with
  | zero =>
    intro pos M l h hI
    cases l with
    | nil =>
      simp only [seg, Bool.and_eq_true] at h
      rw [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2]
      exact hI
    | cons G l => simp [seg] at h
  | succ f ih =>
    intro pos M l h hI
    cases l with
    | nil =>
      simp only [seg, Bool.and_eq_true] at h
      rw [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2]
      exact hI
    | cons G l =>
      simp only [seg] at h
      cases hG : Nat.ble G 1
      · rw [hG, cond_false, Bool.and_eq_true] at h
        exact ih _ _ _ h.2 (step_sound start pos M _ _ _ _ _ rfl h.1 hI)
      · rw [hG, cond_true] at h
        exact ih _ _ _ h hI

/-- the end check: the even positions of `[pos, end)` at or above `start` are covered by `M` -/
def finOK (start fin pos M : ℕ) : Bool :=
  Nat.ble pos fin && Nat.ble (Nat.sub fin pos) 32768 &&
    Nat.beq (Nat.land M (emask (Nat.sub fin pos) (Nat.sub start pos))) (emask (Nat.sub fin pos) (Nat.sub start pos))

theorem fin_sound (start fin pos M : ℕ) (h : finOK start fin pos M = true) (hI : Inv start pos M) :
    ∀ n, start ≤ n → n < fin → n % 2 = 0 → Cov n := by
  simp only [finOK, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, hm⟩ := h
  have h1' := Nat.le_of_ble_eq_true h1
  have h2' := Nat.le_of_ble_eq_true h2
  obtain ⟨hI1, hI2, hI3⟩ := hI
  intro n hn1 hn2 hn3
  by_cases hn : n < pos
  · exact hI1 n hn1 hn hn3
  · have hb := emask_bit (Nat.sub fin pos) (Nat.sub start pos) (n - pos) h2'
      (by show start - pos ≤ n - pos; omega) (by show n - pos < fin - pos; omega) (by omega)
    have := hI2 (n - pos) (land_bit M _ _ hm hb)
    have e : pos + (n - pos) = n := by omega
    rw [e] at this
    exact this

theorem inv_init (start pos : ℕ) (h : pos ≤ start) (h2 : pos % 2 = 0) : Inv start pos 0 :=
  ⟨fun n h1 h3 _ => by omega, fun i hi => by simp at hi, h2⟩

/-! ## From coverage to the block statement -/

theorem block_of_cov (X Y : ℕ)
    (hcov : ∀ n, X * 1000000 ≤ n → n < Y * 1000000 → n % 2 = 0 → Cov n)
    (b : Nat) (hb : b < 400000001) (hlo : X <= b) (hhi : b < Y) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  intro n hn
  have hn' : n ∈ (Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n) := hn
  rw [Finset.mem_filter, Finset.mem_Icc] at hn'
  obtain ⟨⟨h1, h2⟩, he⟩ := hn'
  have hb1 : b * 1000000 ≤ n := le_trans (le_max_right _ _) h1
  have hb2 : n ≤ (b + 1) * 1000000 - 1 := le_trans h2 (min_le_right _ _)
  have hn2 : n % 2 = 0 := Nat.even_iff.mp he
  have hX : X * 1000000 ≤ n := le_trans (Nat.mul_le_mul_right _ hlo) hb1
  have hY : n < Y * 1000000 := by
    have : (b + 1) * 1000000 ≤ Y * 1000000 := Nat.mul_le_mul_right _ hhi
    clear h1 h2 he hn hcov
    omega
  obtain ⟨p, hp, hp5, hpn, hq⟩ := hcov n hX hY hn2
  have hsum : n = p + (n - p) := by clear h1 h2 he hn hcov; omega
  have hlow : b * 1000000 - 5569 ≤ n - p := by clear h1 h2 he hn hcov; omega
  refine ⟨p, ?_, n - p, ?_, hsum⟩
  · show p ∈ (Finset.Icc 2 5569).filter Nat.Prime
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.two_le, hp5⟩, hp⟩
  · show n - p ∈ GoldbachSieve.survivors (b * 1000000 - 5569)
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000
    unfold GoldbachSieve.survivors
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨max_le hq.two_le hlow, le_trans (Nat.sub_le n p) h2⟩, ?_⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr hrd
    rw [Finset.mem_filter] at hr
    exact hrd.2 ((Nat.prime_dvd_prime_iff_eq hr.2 hq).1 hrd.1)

end RSFrame
namespace RSData

def D0 : List Nat := [
  0x800a9f001618804808002a106bc988054081b9fd0005608016074a540014080038f90c0f4803a0802c9300c618802414895000ae0851f400020801ce10025d0806c282758001629bcec0018b865fc0026039a10004e08123df00026c811208006bb00279080603c4290006c0806fbb0195488078032958008c080089b003b3080420e82a40352080238f08ad3880380552f801de08021e500ba0c82780801fd316bfd4802808001a300af8c80260a0930003c03413800520800d69002cc480303b2dac000c08036cd02ddd480a4056534001e7b110800d0081a759001e1880200806c83001078806a09347b500003c802a1c61d000300866c9b0000f080083915a0003c0800925004408803408049370003c08002081436900079c801c080008b0ea2f4808604c3b800780800abd2430b88004127380005004c660000a0801ecb159eac80d20801ca31d16a89598,
  0x8003970056e880a20800185080097700a26d001436453400040ce36400500802ce907a86c80360803bf50174688028080279d00283880240f8df00012080010d078a5c809e080009d0372d080b20822ab700044481b208033790178e883520805d050279cc8012080067f87a8c080201afa8002d01e48e000d804511000340800a8100dea880020801003061804800c0345740058080163921adac802a01ada800180c41e800b408067df020f108018080065502a960801a878fe4004208198fd00050880ae080094d01c1fc802816df94000632eb30001208075b9001b3c807a29f67801981114480058080004f06fb588036086088f0000fc804409a43c00760802cb30421f885e40ddf3001b0333d30008e0800a570041f4804803e214000808052ff020c8c800a234ae00030080009d1638c0801e0800d03001be4806208013df0794c08004082c5730004c8802a0fde9c0026,
  0x8048010081e48048080036d20f9f480180804c0102f3048116080246b0013a8802806ed1800140802abb093100802e0737dc000c08445b70000b4800c4272cc000c3bc37c000e747a4000ac20a198013a0846f6100019c84d83fc08402521742a000060806ebd0025748042081f5550002d080d408028030820888028710478003c034920001a08000a3412d4480187c9f64003c044684005a08020ed000bb0800a08035c3003474801e08001f3012cc0805c4ab3280078710ee800c40830e830000f08014d66028000c0289f00024080f21d0032a8808808005a70f271880685e920801741a7d4005327afd3c00200a80dc007e08002a14a94208070080008b026ac080988a0f100064080052703871880ce08001eb04177c800604396000121133ec00100836cad00048c803c0668ac000e0800761cfa318807e04ee5c0082,
  0x81b81100056880c40800b3f004650800c03baa8002a0882df900002482f40801a8700594c815c1b1e2401380802e57000a148026080c7e100558880b4043b800024163bf8007e9e15ec0040026fc401bc35df84004a0805315001490803aba2c64000c01d19c00020298a0005eb403e4002409ec7c00440811a1f001c4c802408143e1000e6c804608009350069c080380804111006c5080c408001a508004b100acf9000e18ce4400300c789f3000004800c411a84008809295fb00003c80440803e0f0004fc802a273c3800b84e65b8008c0505c000f60831c1f0000648154080041b155bbc8050080010702056c827a27a5780086b275cc026408059b1000dac8004081b0a10007ec805003ded400960808c6f00049080c408000c103220880021ea79c002e1fb7f800320e4c2c00467e5ef8001402cf30000a080032900696c803c,
  0x800043100004709a8f900900cd688009465f490000c024d98003c08001b1072300802c0800d3f41324880360fc3d40048891c4400a608006853ace60820a023e44015e4bb0300016080bb6900179480560838cfb00011880840460d000a60f0774001405401400221813f800240800827002cd0804808079a3006360808c0800257026c78822e0226fc01c67ced2000aad552fc000c022c3c000a080275f001920801e08001758b6c7480380800f2501b4f480f408004270ba1a482360800a99061b2082b2142c9c000c031444001053850c00540827ded000edc801e0801da5004aa0803e04d4d4003a08005cb0038d0807402a84800040c9e400084080007f080009503895900bcc737c002e00b2b000014627da800c408000df03cf9080060800c6100279c802a0802e1f00a3b080201206500010052350001205946c001a,
  0x800eb90103a0807c08002c506988880020d7d34010e4cf1a800040824e510006c0805a82b03c001a08001a52e3da880b408011f5062ed0802208039010019a4800605a1e00030735cc0004821fcf00008970de0002246bfb40050080389900112c837c097e08700000c83c008175f9000f9c80426606c00014080de3d001658801c01c26001e6080123700c32480447c876c001c03d6bc0044082249b00118c801e6714b0000a0808ddf0045fc803e08003d198fa8080120800b65024bb480820800de50042d8807818b7480072080296f00066c801a080233300fc508072034cac0066080a6c1004c60854006386000180800241080050b006bf1002ecee1dc005a44a42000a46e3f08001c080b8bd0010e0804808032f3003330800c080077302287881b6066fb400c6080040f7344c0806210458400a02d681c0054082637b000414803e049b680060,
  0x6e67900066275e1400144138ac00f40370bc000608040df02e8188042080107310e21c8050080035f51e5dc801e080817d008638804608041e702f274805c080346300b27c802a9b1470007c954d38004808018d905467880da080157d000cac802e08039230302e880300800e171189c8800c039c0000c8119a5000420802513009434844203a6380366083fb990004ec8090084b9cb00033c80260800b29008ab08042168d540016080006b080007104a881008c0c87080054037f40004c08dabb7000078802a0801ad7141a74808c0d745c001008004fd00ec4c8054080eee100275480080802b3d050bcc80400811179003eac802c080017fa5b2c480665a94c0001658e12c00488e04dc001e0800a6f3822d880683ee26800400800517004d8880ce0802b4f03d3e486f0080470f00d9cc803002a014000a08003d10105d8804215812400184b6e34002a0687000050,
  0x800fb5016bd880482e1fe800509d9828001c08002f50dd3708002045bcc001008001cf0528b480660801cc9007200803e022744009a84f1b0018808001fd1df740800a4128b4003c0dffd4000e11f7f801e0080c56f008848803009b6c8000a591dec001e0802479000768805c080bde300035080281b2160003c0800a310724f8801e0800dff01b1bc80900800d790017dc80240809ac700270c805a2e80f000545bc0f80068080032b030518803a2585dc0002148ae000242ba3a8000a092e1fd00002480320327a0009a55a844013208009e3002a488054088f6c30001208006032964014c080028d005e9c81c602eb9003ec0a947802d608b25df00001c800608003a102756080180ecc90000a6833c4003c04df4c001807ab8c000e08073570069b8807e080017b00c73c807e2f8120004c0800595022308800c,
  0x289280004002f7000002080651100151c802202bc6800244604d00026100994002408006110111dc8016799230002c0800f4d49a8e8810e1a21fc0186080a5df00b2308010232e90004e051774005408008ad004bfc801a512d8800a00804357001908800c080047f00b7c0801e08001fd01de5c80e40803fbf04791c80540802ac500ff5480ba080293f0034e0805cda0c78006c0602b000340800b8d08bd5880200804fd90018b88244080010fc44ee0802a0802f27000b948068a1122c013804da1c001e0800d87180fb080220800c9d001614806c0de63c00080f341c000a08002cf080035f00ab91001e0801867012444804806c4d400c80812505000ca48498217e2c0114083e4c50001dc803c78919c0018805cf400060802573003158800a100017f00bd6c80240800a7b009b6480c604e300000603141c001e08007450078a88012081898b00045c801e,
  0x57a68000ec055168001c230c70002006fd1002a06b4df0013e08b04c0028081f6f90000b4801808095b7001b5480121200f0002a6c291c0078af9d7c00c241af38002a058dcc0502081a35d0013508038970e40000a03222c001a047a8800100350e800120800e9b007adc80c00805dd7002a6c8012080146b0e67f080720ccd74000235f798000608005e701219c800ac533e800780802b33026b38804e40a2d400420dcb48000e08062d50007fc80605e2a64006008014bd0704cc818a021af8003c080160f00c9f0805601d9fc021a358bf0000609d2cc001a41d6b000540800f5b06aa78801c02fa90000603452400322284a000360dbd0400d208003fd0262d0807008134d7000210803605268c00500a3ff40192081353700014084c60ebd7c001a,
  0x800751002540809c0f2d38002808018d1000a0880b03dcc580096081fa690009348042080444b0086d8844a0a177c047e0e8428008c08016db2549808040114f00000254cc4c00240838bd9000154801c080023b4092e48002080d199002a5880480800cb50378c8801014c3e80072034aac001a0804eb5007ff0807008006ad55cad08044080003b17d8a880040800139036fc0803002e4a0001e079be4004a0800db718f1908042080029305c24c804605730000120800fd324c8ac804a71267800d0084acab000078805c080103f0053f087fe08009050040dc803c08038650019fc8024088530d000044801c4e6144000637be70001805994000300803ee10439e0800c0774a8003e02e42c001e0fa1f0003a080863f0071dc80420800c5f151038803e080094f028d0c80ee0800c2f166740800208771c000a08000b301867880020817ec30000f4803408004e1004a94801e,
  0x8030e500389c804c67c1dc003608008ef00ada0801e7580940002080169701a4a0804e080289f04866480f0084b3c0028080166d0e7594800c08000ad06cc3c8008082166d0007dc806a0843fe50000a8806c080531d01e54080a29df9440024080013d08001a3018c55004a0800d690d8760804e82687c000a0efeb0000c667e180044080059306a61080280800cbb42d080803817df7000880e9400001e080607902084480740532b400dc0804e6700210c82ca0b151002cc08103ed0001188030080040923348880c40801369152cd08150080386f0011d08246080042d00b034803c2c70840006080060707a2e08086080015b113fd48028be7c340020080467b0005bc801c08002091e0fcc801a0807415003d58800c080660101d240801608001bb013b248008080048b5fec04800c08011e700146c8012080395b0003e8800a0802507003f0c802c0810dff000a54800a08008bf0069a8801408006bb0153a0800a08033fd002e148026,
  0x184a1400220807321001ff880240803f0b048060801e0802f75004ddc80ba5c3910007808000292952c080126f41ac00380de5840072062a0801b062e648037e080613900241c801c0829ac100018c8026c93da8003a080006b080006d5b7e8d00360800ef900f55880240213c0003e080009d0800425021dcd006408000e30191f4806c87557400248f94840038089eab3000064801608003e50105c080c606ed8401445f6b5c01220e09c8007810cee8003c080332b032300804c0837e5900043880120800167080017f087da500142843b4001008105e300381c804408003c704c634803a080009d0800233089d010012080235300084c8006054090001808004c10438608050180400001608001cf080030501584d004e0805209000d68802c08011470109608058080001f080002f0a83910086046304004e08019c700245880e408002d79e804084ae095063b0000248024080ea8900273c80aa0829ff5000068823e08001990ff1d48014,
  0x2ae54002201d6700060080161b004bf0801408001e7200f0880a2082f4bb000094812c1981b40256810060000edb977c004e0280b802aa076b6c01a0080028d007ef4807c0800125029fc4800806682400160878b33000060806808004eb26bff0801608006fb005f64802a08000c50800665017191000808018ad048bc0805a5e29640076be25a0005a9bc8d400cc08c288100009c808a080a8c100654080680a6490001e40864c0112080664700ad10810a081ecc7000a7c80460424b0007e08005770066e48080080654d00028480b801a364006e0424b8000c7f52f0007e01fcfc002a0810673004dc0803c0973a800961d8e3401480615e400140800de5045b3c803a4d91f000720800a75057b64807e1be55001f4b06498017408013f3001540800a08007c3120714801254d248008607c61c002808001af0599f48020,
  0xbcaab100000480244ebcb4000408007cd2c8aac802c0198a400820800e873dd20880b05b2b180006080be8d0002d4802203c04800900801e710015d881ca08022670264bc81ce19a968004cc6b43000600a9b30000808004cd123620804c080f8ff0001c880ba968e1403f60eba880002055f640054080edf5002dd4801808e15400469d5f000032080348100077c801639549000c20808fb7001fac80400851cb50000e48018048a8c009209c1f7b000008801608015372bcdac8014080280d004c7c805208001b1037c208056080024b08002dd00a55d00220800301004e908276080008b0e124c8212080815f0002e0805a080043f0379cc802a189158003c1289e0005a13df740100080623b007ddc80a80800e1d74aeac80f25803180154080aa15001590815204a10400040257ac00de20c4d800a80801279003a688002da00cc001e04e0880042,
  0x800191043900801008026350133e0807808000ad08000d31c19d1002622b74c001e89a68800120226dc005408821f50000ec804e08002e7092c00802e0801d870cdb6c80ce0803b81002f48801e089a3400240615440078080969d0003d4822608518950000788050080881900f1b883cc0a44ff100001080601c8b50000a080004908002bd03a04500560809c9d0004f080b2062bd4003e08001c100c8b0816c08000a308000ef01dc89011012fa4800460827fc500012c8008081ac3500040480160823a65000870803c0803c17015a6880c008000490a0a58800c0801fe10076e080260257bc0006081c42d000088806a0806965003f6c812c080151f004854841406387c00cc0c336c0056081242d0002f080180837831000340805808169df000870806e080016f08005f300a6cd001e0800e27264ff880ea080a2d70002248006080045d0057588046081064500486c80020800d79009d28802a0800a2100697481e408002d708006a1009dd500744a539c00640886ed300011480a4,
  0x227c400078080078d4505d081b00800013080002b681e1101fe08034a500533480200808aa3006634800635dd78001669657c004e080050961bae0801a080af270050ec801214f098002a08032e9001c4c801c08072d700066c80440841fcf00008c801808163f70000a4802408018d90e133480180803e3300254c8096474260002e0826fd100083480485283540032038e30004e08002e3024cac8016252f780080080003b080032b113259001c0803c89015930807a082df0b00006485b60534f0003c080046900a2d88336bc874c003602a7e0004a0800059d76624804c30a8b40042089910900003080380800b57025d0080a20927d2900001c800a8cf56800240802eb10590a08038d69970001e0810b79000a84801862068c000a0ef2b000020801727001e14802ad9ad08006c03d5400012083476b00032c800a080044f0e6c888018080e54b000df8804414e510004008000bf4f89308068,
  0x804db10007b880100800355368f588008370b28000c080012550ad70800a080165501a8ec8012955fc8005a4b357c0048080008b08003df07b1ed001208045d9001350809608010a5009504801a1e6b90005408009f541e2c8802e0832845000054801a0803d370018388040443e38006ca27b6001707c484004c20800a3d00248c819208040a9011ff8806410e0f0006c080063d0895c8800c080024b06e0a08078080023b013a10804e02b40400360802c390871f8801408165e500094081ce080061737b0ac800a08009778de8b0801a08339850006a4800424cdbc00320800b47003a90800608000e5080020b01d255000a08000ad080059902e771002c0800d3f001e6880100800e710406c88078051978002c01b250004e31940c000a0800c9d002be0801a08005cb0109e480040800125080015d06f09d002a0823a8f000ab0805a0800377bd4c5c804208950800301017a800380553b800b804714800d803745805f4,
  0x80020b0c97d48050081970f000e24803a080009d08002bd040e7900063c453c0026080099b226210804c082407f0003d8800c08000fb080018d00f781005008001071fb3a0802208013d533888c803c0f702c002c08071e100043480100800043a9299c801a0987b91000028801e0f157c00c00801ac9004ec48198082114900033485e81479640052b5ed0800147dafd000040800f43003cd88054081590100024080420925e9700000c800c080007108bc2c803e01b298003c9609d00058080003d08000a731380100b60fce8c004602ea2800060a6284700000c8042080a5d3005928801e08001d3022d648036080011508002d7011971000c1c0ea8001408011a71b1d908058a6fe6000180800053059d90801a2bb9f4000a0801e95023268800e0806ef300032c800a08020ff000af880da080051b00314c8030226bd4021c08f9a93000034869069c00400de1a9410004048489000060800b2958b6b4806c236fc4001a,
  0xaa4440002209237c004208f7ecd00001880240801f9700c99080ea10775400c60801337018750827e072344001c029ba400841fbe7c0018080232f01770c80ec019ba400720800e57425fd882e2081dae3000964803409d77c000e0800e1d446d2080a00800ceb1459e080320801b7f0135f4803408002ab036bdc800203c010004808002a508003050065c1007808019fd01f250811e1419b4000e0b0ab9500000880283f0258001415cc800004080023307fae8808c080044f003560803c0801f39004d98805202d12c006630fd380024082354f0003f0807e08008db00303c8044a6bf8c00760801df5040ec0800c0800eb70016388008019d980040080d1c3001b488108080554f001788850a7c9ddc0038bbd20c006c02fe9c003a0800509a8b268800802405800223ca1c400f008006d3060ce481520ac4e001800800c890165a080d20807fc90081148010,
  0x54a070046e080188f0350248018086324003410620c006c594b34002407716c003608021dd0236d0809c080015d0168488180080019108002f900b809022809092c500004880620631cc004e102188001608005db003234801e063f00001e0361a40006099d08005c0802ba3000a0080301094200016080601100387c803008ca8400140800827001c94802401cff4005a28fe700012084eb230000a4807610806000802bdce00460019c200110080015108005cf014f01027608039af00e27c8126080116900410880120a103c006c100003b07d97480040a3d1c0012080013d1acb20805a0801d090086948006080008901a460801ac26edc00407bd0ec000c080019908003710099fd00360800a931147c8801808008e90bf8988050080394100c158805ab2c354000408000df08007370132fd006608020e300273080300a17f00012080144527a614802a080acab000d08805c,
  0x807c3100e65480186adec4000608456970003a0807202156c0076080003d6a1850808c08112690002a88378029e1800f614c0b401260801aad010cd08192081319500161c8016075c0000780800c2f100cb080ce08002a508009350056bd00460212e8002c9e20d000340803161004b1880b41716c000126186b4001e07b7e000020810a8f000194805401eee400400811183002b74801e243198002a080009d096abc80c6255f48003801eb7800164c67c400ea0800db700c9488030080540d0008b8811a08002ef0450cc80129f7a10001e08025e104602c8038080061f00f38c8040080061100d1ac809c080044f04c584801a08000e9066718802202fc04000608019ed0514688008080033700626880fa0809e27000174800c0800be100156c802408006bb03762c804e081e305000468800c036c9000027573dc0016049ec0003008000df026b2080c603663c00c2,
  0x82da810004c08028080118d01b930803c0801d87009a98807e080033742462c803008016f701536c81040a2de400465224f800a208001670260ac82ac15ea6c010208006bb046f68807e08003cb038544801a541388004e08072ef0003dc806c0804c15010e64801608191800800800b470043a882b00800a9901486881a608005db17b2a48004080a0d900165c801e0818041000408801a081b3a1000ba4804808043a503187480061034c8005a080059f003784804c266ebc00560801475007b2080340a2f4800740800493312490803606bf540186490468001c08002e306ebe0822e01cd64023c08006b90028dc800a443658003e08003df05e64c80fa0b5ff801040800095164a80805208018eb0179f480360c5730001a0616dc00ee064b6000da058da4007c042ef4001e08006a3003d98804204ddb4004e080014b0c34f8805ccf5da0009a08000c113b1148068,
  0x8072fd003d88802a0800463036d2485c208008bd01887080380e64a0003008000fb092a80804ea5521c000a0eee3000841bd99800085bb7d800040804c730003f0802c18342800e20800511570054802c0805e31000854809602c1700018080c811005020805a04960c015a24ba1800180802185001d288030121218006e4db6c4000a08d6a80096444abc00984c2a3c0042bdb2b800700800abd0e71f8801e080043f7a8e9c804e217c20002c46887800600802fa50043b88478080649f00094880423e2cd400f26f991000ac0aa838017c09066db0000208058080006705d390804857e3a0000805cb7000cc7034c801f2040b04001208bd300016749124004808002930ad454800e6383d8004c0e0ac00086a471ac00283acb3c001e030858000c08008ad3699308068,
  0x374e40060080cfef002e7c8030087a10b00007c8022028068001e0821e45000f6c806017da5c001e08062db001650835c1fec88022ca9e72001d6080032b0148b480120801ff30034108066080001d0800043c6262500100199ec001416b214009a080ecf50001c8808a093e3b900000c8038021884005a0803d75000fb08064080045d004f98807e08001eb080020b039edd00804ded44004c080038f035db4803c09d0ad100000c800c08000fb01d6dc80502cb4ec003a032970003eabea6400940266dc004a2d821800fa67fbcc04c4083945b00019480d008028030384b48084094f70700000c801a0ddb00002a0800ac1514154809608001bb0543808058080e101006d50801e04bd74001413409c001e0ece10008e085fdd700003c80f2081196b0031f08058080034733c4808072034614006e08007b50068c082020809d550003cc80060800e1d3110d080381e44c0000c,
  0x81f3810002c4804e0bbec0000808014a10023f084381804c003600800d852a4700801e1a72bc0060082f4eb0001cc800401d5a400540800e5d5a450c8032019c9000100293700018080aced0093608036080d03d0002648030080201b0610bc803c080907300c2c4803c080115900198c802c080890900160480760200a0000608aeb89000084803c045f3c000e027d000034085da3d00013880300804ab1026bf88096031764000c6d10c4001201ba500002080d34b007cfc80581a2eb400060ceb5000ae09c229300000c80b00fb014017e08016cf08e00884ee1636ac001e0800623002740801608027b3000a2c8060b13f3c001e080177b13d4188030b98b78002a0804325006f54805c08031610253c480a642eb2000e00597a000825fe37400b6080013d259b508024074c480012d76e7c000408016750affd4807808084610009e48020,
  0x34c24800480803b39007d88801a294ba40034a0a004005608077030006b0807008046390159f0810e0801f670a2d1484321834b002ac08009a904bdc8816e06e8a4002c4b00040022082cf170000c08032028f0c0096074690002a905abc007e07e4a0000a08010e7009a748014100000db6bda4804e0805c5100c77880841bb98000280800fa3005910800e359d4c000475cda400560b6de0003c02d0e8004008001c921c0d8805008352800040806a87021cc0805a03c69c014c080052701f454807808040bd0133fc80ba5d51b003007d84f0001e0897dc016c08013eb0136bc80f2527dc8007e091deff00001480160802831002070802406d848002a01a43c003205fd70006c1365b8007007e3d80012c13e6c00140b05ac0018083b84001608001f308f850803c1ca6e8001e,
  0x2d1a40054639b1c002c0222d4001808fe5ff00001c80340801cf300e0f4805008033730630a4805802067c004e2eb8a00026081d9cb000134800a0800095080045506a0810024d578d8001a177d34007208000a72d1420808808009550055508102b0fde4000e081ebc90000b080280c0420006c12c7080134080033d04d7e080360802f750399dc8012082f3650003708012082187b0004e4805409ee0c0070080014b08003c700bb15028a0270d00040182070007e01e4d4044c080136d042154800608001f30bb4908022133d04000e09b6dd50000108066080004f0304948034081298300033c80060801b8308f130807e0800e090083ac8044b48cec006c080013308004bd016955003a080102b07ab8080680800359c3d79080700800347018d5080740b8cb800640800d2d01716080304cd34000140802ff90019b880be033f6c003808046270028f4800a08006cd1068a880561f732c0052,
  0x83f6370000ac8004080094d0ff23480060802881003d38803e1df9d40064080014b0160bc800e79c258000a08039b30049748024365844000201f238000c080d9f10001608030080050b3d24c0801615a9ec0006080011b0c67c8818008005a7101fe880ce10000d301ce948496028440020c147cc8001e08003a900f41c8016080021d080043f00fb4100200800c0b00178080c403232800360810dd10019ec80606dd37c001e0809995003db0802036df30004608000c70596dc80140800e59009c048030080446500ad2c816201ce28005208027c50318fc801e0283f8001408009ef0360d08004073ff8001e08219a1000aa48078036e04001a02025800100e45e8005a07dc94002a08023f30019e0801e080c773008544827208000df08001b102adc10018080c827005330803a080b8930004ec800e080014b01d500801008000898f0160802a05f63400da096c580460081a3cb001c98805a,
  0x8140590000d8800604e354000205d6b8006007b7a8006a09ced2100000c802409810c00502d508c005a35ef58016208d4ff900003480ae1f497801380845b210001b882b00801981001008802a166aac008a04f23000320800101031fb48040080038f0ecebc8030080279d014dfc8012080098f00199880a4080aea70004a0814809399000c82d57800034080028701b4f8800c0800025080026912f3010042080092b097f2c8014060a5401200646dc0046080089f1889e880900814ef7000498806e1e787401180549540038088da7b00002c800608a8391000020800a080010d3ae8f4802608000b501f7808138080295d04fdf0803622e8e400520807415000f00801208100f1000c2480541cdfac00ba08014210b1240802a378d2c008a0800119080041b0258a903060806641023a6c82122b601800160bf8a4017c083c05b00021480460801337009b888038080393d001298813e,
  0x1eb5bc0042080023b62686882840808db50001f0802447fd9800280807e47005418801e1c959c00140809017000b84806a2000005c7308080e4a58118013a1fc414002a080f2bd002d70808208001a500fe7c80ae08216310001b0803208235750002cc81a808001250101ac81a054727c002416a95c006c55617400584f68fc006603690000145c796800660cf734001c080017b080017f01842d408408028750392dc8024080205f004d1c80140def94009a64ba980036990b34005c08095210001f480a8080483d02f4ec8286084b50b0000a882240800d031e6a6080460800fa3001c44806c080032b01647c808c081492700062c805a01eeb00052080036d3c327c80121525980036080078b07dcdc8042025878002a082b9a500005480120800a21ce400080261b5ee4008408010910054ec803467086c002a080560b000630801a08002a5238a5c831e0809b4500ab80804c,
  0x25b0c004808001c11a96348006d6f980003c08056802783c7468017e081336300066c80061a2350001a20af74004608026810fb67080080800ed501bc4080100801bf701d460805c080007104ca18839ca2cd9001268c740c001808017b300826c801c080150b0d398c803e080632f003d00800a0232a4003c087e08300015c806607e28800360805b3d01233c80681ad1540016066cc0008608006d900412480041e34a4001208073c90005288030080a6c1005e08806e5bab0400101252ec001208032350531a8802a080091d0e414480ba08000a304f74080a208010f348eea481a6080187d1feef0815c074a28000a0edec400fc0800f1700390c803c07c80c010a0802e03007ee0808e0800d13001bcc804e0823bd500007880780803637000bb88030c852d800ea08008150227648032080009d0ca8208030065cc0000c083bfd700045880100801b6503f4c88096,
  0x2e54c00ca080e97b0027788042335d9c00180800ec30bfb8c80180817693000144807812b45400480800a7b0de06c8066128e6800620800445005ce480040821db7000774800e988480002a086f69d0000648096049700001608001af176154805020934400340a38e401080800329029b5c805c45e714002a08044ab003c10806008001f701f5b080100808ad7006e1080564b2f4400a0146d240012100011b0398408002156d6400040811c770002dc8038081833d00116c806408002e33fac8c806e08002510704e080365f03cc00062ecd6800520863337000144815e082758700017885f2080006d16a8ec8014080352d01e784814a068fc800180800bcb002948801e080139333b7dc8024039ac400280802597030a8c8050033afc00185effe400420801615006b50802201c89c002c0803e1104d524801c080022309c93c8026038dd0005e080368f000a5c806c,
  0x8002410e5dd88022080485b01a3f4808c1202bc000a5fd7f8002c01d3f0001008000c54de35080740800119080011b0e77d900401bd3f8014014d8a80112035c1c004808048a1035b2c80860819f510005d880ea68d524000a08015d703ab00802a01c95c006e080762100079080100c0030000202f76404420803c8504c0c880d2607b3c00627c8bc000f008016af001ea08030080024b00db80800404b4c80002080199702dc8c804e09e2a8002808a4c2900001880300800dab077448805a318e7c000c0800c0b001b3c8014c90ae4000a0800cc70038a0806c08209cf00061880686d1d58004c06a4a0001811de700006082e4fb00021c801e0800265075198805a0fcabc000e37d878006a08020b90025bc82f60810391004f7884848ddad000121404540038081543f000134800a08008ef680568804a0275e4005808009fd002364805c,
  0x80003d08001010659d1002c082c8e7000098812c0800e8f340c4080480800d3d003e9082ca7457cc01b0080067f0b593c804e0806d270002608046080491f00440480543384b4003e177fb0002270e33c0018080007f0a5edc806e08003a11592e080640802e79006708803c023a60006e0811bc900179c8064110cac008a3f17b800c24a8d2c00a008001cf0101c4802608019a900333881fc5c742000a2804a5c01868347b00006080dbaf0027548006023f5800720806dcf0002ac8078b66c7c002058f6c4004008015050113c4800e3ec25800c40800c6d058c8082e24f70dc001a0816c2d0024c8801e080035f0042d480066cc74000600800419012e80805a080116302867c8084081dba30004048042080048108e640806a08004eb03d23c8044057584007803c004008a085ce570000a08094080397901cf6880b468049000c008001f7b469f0800e080100f018d34801e,
  0x4c5b800220802a8b00ef04801a081e9f50016d0802208005112fd09c80120801fb5000738801e0803fad004b54806e08017cb06d4b0801211d53c001c02befc0048026034009807525400100800125080013309a5b5002408008f50027b4815008001eb080028d075d150026080c55f001fa08010080419300b1c080240848451000168804408062ad000250800a080009d08001b103075d006052f7f400689421fc01e4033fb400aa1fd9b00058080009d02c8808018080010f080048102c0d1001408001a508001e702c75900dc086b0e30000308602080207d01261c800c08183970002cc8006080148d0755a8805e08012df0010bc80740816ceb0000dc800a0800469003b10802a2707bc00200800b5d2e22d4806a03d428000e0409640046080136d0037808056ab8524001c0800515017cf480c8080536301849480a001ac7c000e0800a31025a50801ebabb6c006a658aa0010a1ea72c00c408003a900918c8050107854003a,
  0x802b6f001d5080180803dc90131808018392530000a08001df08002a501329d001a0e6bd8001802ee68006609ea7c00100800c4105e34481980801d2100321c805a029b38000208024c50184fc80120773e0001e080045d4e15d48084705e54000a08001c94d9ce882a006d0c8032c39b1d0003c09f37e90000088012031054011428c3f400d6a3c68000aa91a7640016080023b0918008068080368f0048708028020a60002c11615800ee0800c5f0070bc800808009d9001a3c80ac08012b921a6ec80840801aad002b44812e080007108000e91c292100303a328000240821ca3000508800a09645cf00000c801e0800061370b488068080615500828880b208000b508001f71af965006e089b67500002883f008017e10507b880ae080597500a364801c08074ab00030c802a08057a9003e10806c11c71800802977d8002e0801f510beac4803c0813d810000cc815208868bb000040818c080de9d00095881b0,
  0x80006b08001af0a4e69000658e9cc0008acbc4c000a08002ab0131e880060802ecd0005ac809208040eb00066882ee01f25c04507ff8a400300800059033e2c802e0784e000ea2175e4000c080840500024c805a0800b6f021b4080242b6308000e1b04fc0022334278003c3b7960002a080044f0131dc8084675fb4003c080127d077f94800601bb40001e04893c000c0827c4900047480ae083d4cf0000908008081ab6f001d80802e080112d01fe5480200800a85519e2480540800d7900316c801c0808095000da48024080013901e15c800608471dd000270804a098d44001801d2e400a008006ad1ca8bc80b0869f7400e808001252fac9cc3540a6dfe300000c826a080007f662100804808002930160b080ba2b451400ba08009f74f0d8880320813f19000a1c80d80811b6300490c802a080ea850056608094080081500421880263cdd74000c0803bc3043634805a210f200018,
  0x8016092e94948036088d899000120803c07e228006c080303b001b30817c0800565080058f008549000c0821383000080846c080059502d678813a080c473006fc480a08699dc0110080402b001bbc804608006d901fd8880a80800419007728803e08000650800067032b5500a2aec398003a08035ef000c6c800e080029500b8b8803c081370b000890801c92c74800665e155c00180803037002b2c8038365f8c000a727758005010c0580004089190005c04125801480a9b480066080010d0267b481c402260c03f4ba5dcc00325ef40800243a642000300800b29006d40838808054fd003a5080120da3f40012080017b099d9880740806607000800800a08004070054fc800605e1a00008084ca87000070800a01c59c0018080016f01d5d48006080033d080069d009781002008000e90510408066082258900050c80940800061080006708abc5000e01caf00096080035b4f465c80100800c91019b548036,
  0x80d9a50039908038080546d00058080040809e3b002748801a080026b0df3dc802808196ed0003e4824c527ab400bc080307d00ddcc81c208795430000a080de080690d01e79c801e427be8006a7f992c004208000c5014c70800e080109300d7d4804208006b9039070801c0800aed04d0b880120e46240054080086909f774804a0807381000ab88048080f91100561880340800713c346208062d946e4003008014590011cc828e331a2002560f51cc00500806ae702114c80120267b0005e0c332400120da25000300a731000600dcbf0005a08000e303669c8024b3dc24017008867b900003481143af1b40226a34ca00018031cb000a40800293080062f00f429000a0808be100758480780802309000ccc8038519a4c0018082b0e50006c4804e08004eb00ad98801c0bcc70001a080d6ed000e0c801c2001e4002608007571578b8802a08009f5008974801208000a70800101411041003a,
  0x1b580000a024054004e080003b30f87080062ce4c4001891827c003e06d628007008006df414348803c0800be162874080600e4600005420df180006090812500002480060aa1c00054086dd3b0000d88014082ae890004f080280800db70676208036d56e64008a5ab9a00030080a3090048c0808601c1cc006093b5f4001806925400460807063012df882640800943007bf0828804dbe0025808008bd08ae7080027b9c2c000408150c1001c2c8032080009701b2c0806008000a3034000801e0377a4001c3c9354002a0480d8018e14f44400820803b2306598880440299f000760800f291ac724801a08003b90d0f3080f61a624c003c08ce18300008c80045b80cc00d21be8e00018080019927a59080c81e78e0004808005810091f0826402592801cc08010af0b16f0803e0e75bc001c03a3ec0006,
  0x8007f7028ee8806c080021d51c200800c080092b0a3198802aadb18400e2080198104cb30861808001c122dee080128314ec00180ea0cc00200803ee70005bc804e0802ecd00787080dc02b848001a08c7f40070081edeb000744808001be24002a08000d30217f080181b6460002207f584002c199094000a0be3b0009608242b300009c803c0801633057624802609128000160805957001854805a080006107c620805c05e388004e0800ce301c6f4802a080181305d998803008008bf00438880101672f80164023470004c0bcef803b0086a9a90000f883f608009ad1f9a9c806408001a5141b7c809c2b95cc000608001c90477c0800c08a0c0f000018807a020adc0004080692f0066fc80ba1a2e480044a78330001208005cf0181dc800a080017f009ee88032080045d03d234800c3333c4001608c4bdd000030803654a9ec00a208011a51390208050,
  0x38b50001408006d90db328801c4f69b000c60800481007a64800c0290f40054080026508002830114e5000808018e500177481f208006231344d0830022f81000160800b930015cc802a065c10009e080582d030ee48094080101f00b8d4812204d498009a082aacf0000fc8002080319100079080240d5f98003a0793bc001a0800959009020803a1ea554004808046a90014ac80366ac7d0003e043b3400d0a7aad4000e0fa8c8004e0802a8b0006a4806408042dd0005dc80b40383c4004a08000c708007b5011f3900120809faf000b14803a6ccf00025801f3b002c4c9ce280054085df0b00006080320829da30000ac800a2da4b8013408232e700014081300803c2900ace080680806283002330805e02ad74001a0800c6d2f9120800c0801e1701727880120813cc90007c480f4b6ce1400088add9c0034bdd7340024080058f00336c80d201afe800e0,
  0x9beaad00000c803c7cd46c000c349d94000e476528001e0cb47c001e0218c0005e10001390562ec80200810e2b00013c806a10000118f70f0803c08082d5000348805008006fb24aa1880ac080003d080015b2ddb01006e08151750013dc808e124908005011958801360807f3d00561c802c53c81c005a0828a570001108082430dac004808004a9091c44868608007db177eb0806c08079690048b8802408005933fb03080761077fc000c080146b015ffc8006a6a5e000021a1374003408002d7034ee4802c01c0cc0018080156b009b5c801e084a1850000708028114f60000c0800fd100103880540800f6b0145e0800216d10400460c693000300800bcf03f9908072273aa401b817c764004e080006d05aa00c03c366b680034073da00038710810002e84c9b4003c08019ab11e4f480e63ba3b0013c08005030037c8806c08005772b3ec08018,
  0x800d2d0016c480160803a15001c9880b40801c0900528080660839ffb0000fc80807d774c00ee046e78016e080179500255c802cacbcec003604884800c06a4468002208004a3015654805003a63c0004080055791f77c801408c9a400165a0c48004e08000d312ec1c80c00298d401821571d8046c0800053080006b05ad8100020822387000d54802208008e1026208802008001d388e938805e081004900018c8008021a6c00060f40a000f6c94a44001e1fc6780022a80c6c002412c084010408006850087bc807c02456400200805d5500e95c805259a468005008008690d4fd8800aaa38d400382441ec00a608001bb042eb8802c3077c000424d5114002808000f1080010f34c5e500360e328001c423601800780806e810002a88112080021d5704ec8006080012503e0588296c539cc003a0b69b801940377b00256,
  0x80cce5007ae4803008020e7029fd4806a0800305177b2880080815b890015f880060801d71002aac800c080ab7300049c80480800d03001d54800c0801c4f00ad6c809a5467c8002c08004ff00a030806a08012bf0405cc804a0756380024080025100644080480841cd7000050801c045b88003cac9980012247ec0c006a080071f004ba8800802ac08004c08001331509c0831808000c508004930390310306080122316526480d86bbdf4003e08079670008d8800a08007c918a26c802a74f1f0004a8d8b5400240286ac002408720ef000154803ac840a8007a24e88400b4080157f00a154809008008bd0971a48006080091d001a90801808010af008ae0800a081d3950000cc8008577e7c001208015f701f8388004101cd0004408032f30033c8803c9291d0004c21d18800f208025e103a5ac80b41a2cdc039a08009433f0f78802008003fd00d7a8803c6171800024080062f187c488012,
  0xcf0a8005a08002f902475c800c080c9eb00039c80ba08000e901960880240835ecf00006080900828c6f000600806e081147f00127c800c080177700150480166925200024083f1df0000a8803e08026c9015b6c8058087bb9f00002480f208000ad01614882da08004fd9759b48090bd311400440802653005da480a21ae468018c0803cc703f7f081080800e1d029e4080a808000830a8770801c0808d29000348803c410dc000300332a00092080890b0008b4804e0800f47145a60804c07e8280018182cb8000c08b5c0001e22323c00084a85c40006081cd1b000f688016082c947000474805a080bd6700052880023db86c02e608001a300af3880180801da500343880060802f5101a034807e08000ad57af8080320804ce1000dfc8082a4f8f8021608018b300306c835acdf2d8002408000350595508020080150500d9d080220800071035244802c03ff2c0066080162500296880180500d80006,
  0xb699f4001408006532aaa248012080260f0cee0080b4080018507f14880722d22f4079c0800427b427848002080653f00fad88022080194905f43c802c01c9840006027230000410d5080032149e24007608001910701e88026083534d000044800404140c00200804165001864804293b660020208003b300defc8014082bafb0001848004083cfe300045c802402e6a400060800653080778802c0bf480004e5fceac001044a02400360801e95055cc8808a28d73c00780801ec1001af480020378b0001c080cac9000f78804a2f3bfc001208005b30183a0800c080ee730047088064022c800018545bb0005031d33000347197d800362ab184022431aadc01b04d51ec023ab5474002e20271540058d6356c003e0800481080058f006cb1001c06ea780020080020b080022d0932a9001c0800d0307b2a080085748700034,
  0x329b680320080a691000508807c818eb002e4b93bb800be04b75c0096578c4000481b4770002a02211c00620806c91000de8804043c1b800bc0802add007520802a0897a390000948036835b200066080078d0040c480220a1f1000d20800a81047dcc801802535c0036080020b03d830801a031eec00280819d2700078c80201f55a4002ab0de78004e2869b4002a080332500152882b2068c6c01f208013bb00e240841a05cf44006c0803c7102a7cc802eb545f8004e0ca9bc0006045090005c1f3fd80034736c5000a808002d75f0dc0806c08007d31a63e880180801eef004cf8801a9e8f84001661cb7800120802b7b005124800c080089fd8ea3c802a08000df080015d054c7900605cc6e80014090f18d000020804612ca74000c2d486c006c08068110025d48006080b6630084d8801eae55bc00a8,
  0x800223134a4880de080370101c2e4808004c0cc004608006cd00aaa08002080148d13c79c809429b7c40066080285b0e2728815208036ad0565cc800c0802b27096854802a08092f3004868800aa69074002620ad5802b208005990ddcbc8082019830000655f914005c12eef40028033414005a08007db87bbf880869977fc00d27bef68016c080009d16c50080d20822d6b000abc813808004810cb7b480c829f8c4005a080013d00b9c880220805579008e8c822a0fb03000baad07a401cc32769c0006323e08004e08003fd529b54801408008150c085c805ec4d83800380b7b080046083fb390001ec801a01e5d8002e0ee05c0014d00cdc009006a244001805af7c00220aa6d001280b8be000161d694c00144b5a8c00360f36e000040804f09022b18800c5e8300002c49d3f800a0,
  0x8000b5080015b0212b9000c4a8440004e5084ac0042084c09700006080300808a85000cc0807e08010e7003ec4802a2bed50043a083e8a300019480c608535af00005080f402a79800860800cc700493c804608055b1002a90802a0800599189b4c800e080074b020200802808a3501000090808a080064d00f66c800208007d3002998807884f958003a8d29c4002426f67c00147d063c0004080be5d009804801e081082f004f808006080490d0009fc805608091f10111688040035838012246e85401e053344402020802851011f4085d8083d931000070800c08017090690c8804001e01800080812763000818800c4f0450004c08006f70542b8801e86a27c000e0800b3f004820800a1e0054000801a0e4000a071f88007a080359b000fd4801808023b10ebc64800c0803eff00715c80040d836c001e44fec800120915cc003c08940c00023bbb580010,
  0x12a704048e0800977002ac884da080076d0208b4800a0800e7100fe10804a08013eb097dcc803a08001cd007f6880620997989000014800c1bf784000a08009852878088056080077311c504804608007c3132f60800e081a0b900016c801c0800115080042701a8ed001e4f6d70001201ce24001acb98480028080116f020538801a0804d9b000dac80460800c410172c8803653d744001e080061139b58080060903edf00003c80680841ccf0004dc80460557280078080020b0230e8800ea062dc000a08035ef00d4e8803c041b80007a0875b401d8080028308285480601f113c0398032c9c002408202af000bec805a7ce470003002137000fcb27c78003a0909caf000054803c08003c73d5d14803e080081502c2d0802e0803d1f00ac44809e08039e50006f8818008015d7011cc8816e0801f9d00924480160800e1d54123080360800f4f0107dc808008006b91f66e4800c10aa5c006a080c145000ac88030,
  0x80121d28db20802a07c4ac004462afc4000a0801871094ef08014080011b27b3f88060080009504dc08801c2a627002e208089b90006cc80f00803e7703413480e008006d301e8ec801201e358004ea34fe4004e01e790000c01da88005208002f91b31d48030080474d0168b4805a080268f0146408012082399b00006c807e080d9a900132080260876dd5000184803c0853b0f00005c8096805ff0003c58c6d800120597a4002a8ccb4003b8085519300003081b21eb83400a60800593003f6080f6080205101db8c806e081f18d0000c8801e06a5a40030023b6c00060989300006080f341000794800c080d42700254c80280804c2100458480c6341d9000180800595002b8080087d83f000300b51300048080010703bf80805a080036d006fc480b4a33d84000a043dd0001a080128f02db1480160b37900044280378005208000c51214348048,
  0x8004e1031a64801a08001750800593015551001e0805453000754816e0ead4800540b87b00024080431f019c88805e0804bd9003204805016416404b4080465d008eec80740806521000404809a0802359000978805c0804f6d000310801e08001eb035b3c803c036034004e08010fd000ee08010586d40002008004e1695f00803c0240b800220800fd912972c80c8231d9400180806f1100268c801008013c3025d4c80062fee7800d208162b300012c813e080606b0013f880920800d0100b564828608000533f8fb8815219581400e80800013317a5480c808000470eca04800c9a256c0006524560009c08013491069a881c801e4880022082ee1d00009c8008080143300a3f4800a080be1500a1d08006030c0c0024149004003c08004cd05ce14804a0891b0002a08010c100346c80362ee8500028045e40001e0c4e0c033e081c7b70009b8801c08aca3b00003080d208007b501b9b481e6,
  0x80499702f738802201b81c0012080040f0c417080083d25c0000408003a903580880140800a1f002b30804ecee364019c080008304a0048126986d3001500801b55015ab080f80f896001960800e6b10b09c8218080db91000ac4804c0800cc708505c804a52c5c8004263577c005808bbe7d00008480e006f0d400420803ab700d460806603882400160c5688001e0808cdd0019a4801a080dc9f0052e8808e9ba1a400440812f790000c4802a08012fd094c0080300258e0005239ffe4007208e944d000018806e0804c610008e48180089cb2300005c80105c8b0c0044080850900020c803a16fda0010e08014d5008a0c828207b60003c806c4d00004080092f3c8dd8801a08477410004248016080179b0058088002088ac7700001c800449fbe4000256a7e800460801aab037884803608001f3008100800810b9100016080079f001d6480d87534740048,
  0x800737080080f0021c100080801979001150808211e8e4003e025850005a08000a3876b6c803aa88e68014408016eb10b00081fa11299c00de6d14b0032208005cf04731c80ec0800b513f4484800608008bd522478804010e588000208001a304a95c800a510090000c273fd8003008099850007f8804e08014b7025cbc801a09a55800123bc2e4002e0801003008f5880b012099800a028885800140801d3900490080ba0800b1500afb4827008008dd0052ac80f408001cd0230ac8018080721100bc1c80140800f0b0077b4802a08e6725000058807608001f3028914810a080015d080041b014db905020831c6100012c80020808dad002750802e02b56c001491f34c000a08060bb007fc8803c08001b7277200800e0311bc005813a04c00541abd4c001a082a0110003e88028605dd8002c08001f700733080308edab000100e8b3000b009e090017808005090969608014,
  0x10000292cb6e0c0128a6144004a09cc7f5000008801c08437f30000f0800eaea9640012081b3530012d0800c0828c4b000148807e7573e4003a082c5f7000888803e90ba8c016610bea0056668bf3c0046080201100e1788176142d6c005a08079ff0033e8801e08017b905344c80060a5820000c08001c108003fd01a9f90156084950b00007c8018084cb97000044804008000830601ec80026d9658001c08975d3000030804212d314000c5adfd400080883e0700002c8018080dac300716c803a0311a0004e0800b0300c66c8014080eb3f0014bc802404a20c00a008962bf00002480905ecd34003e0826fb70002f8801608016130014c4803c08005ab006444800608005cb00d0c880380274b8008203db240036080928002a02f544002608005cfb2a7988072201e2c004e0820885000b18809a161ba400c808011a70514cc805e051cd80050686b880034,
  0x145a64006c08000c708003470624cd001a080010102e08880720802afb0538dc801008001fd01056c8024087dccf0000b4804424067c01802cd124003a0ec22000021d01c4000a083e8d30000d8802402394000503351a00016cc67bc001808dd92900006c805a5b45b000420801b910019148036058da000080aa8100028774e40006c467d780012080013d2f3b748090080075501c9a48062080f233000320812a2b5a14002a085ff17000078812c08000610afe60812626d51c0290080025700b0a480a00801db7026e448020080da770001c48030080cdd300035c8018080034727cb24801e7898d800586ad568002a07f3a4038c0804045000c34802808011c3004c748002742e3800602b3978005406b290009008024bb102670809620c954008427310c001608ae1000061b7af4002a571c50013e08001cf3174fc802a,
  0x761ec000a0800305746670801e4c3614002c0f676c000620e310002201abd400060800089080017f03336100fc1d10d800c8081c23b0002d88240082b31b000538852808011c300e788814a08050ed000674800603fb68001c4279b0003c0802b7b00f1c8801e4e468c002a019f98003c383310001a080137b002e7c805a081f07f0001b88034418aa0001e8d7b3c000208040df0076a0807c10dfb8000c08002510395d0802a08076db013f148044080049300422c808208001331fce3080180801e710d4f40809602d3e4007815b91c006008005ad04176c8008080095900f074802a080018d080044502828100160808ee7000b4c80bc080a64b0022c4803a0687d8001e1a5fd4002a0800ce5157188801408000bf9c671080121fe90400840800373004204803c1eb75c00d268f218075c878ef000d801bd0000305a24a0000408010730032b88012,
  0xa826b8001e2cfd6c00020814def0002c8803034dbb800940802875006840805c0881517000028804608552a700003c80141fb4cc005a019d200012080300100e4ec800c0816ba10011bc8066100001f59cb7880100800137080019107de990006c9e5d4001408002bd053a64801ebeff8800060a981c00721050c8000408000b31500f0802c0825b770005d8800607d86c0040081d80f000174805603ef00000403f858012e080033d004d2c861813e80c01aa0803e63002d2880580801b47001578805a081efe50000e4802403f42c008a0800115080035b041449000808005d121d478805817cc88003c080125f00486080240800955007ab88042080044334704c800208005f302f150801604bdec0008081a08d00200c8064085f9d7000084803210ec38003a080026543685480c85d26cc00280800685057abc80481e2a2400600811f2d000594804a080742d00ab70808808000610800101030ba1003e,
  0x8005bf00642080540800cb3004908800209423400220804d8d000450807208008ef1dc88c80060801d95188f40800c1254a80020025fb8007008002bd0149e8803c08006f1003990804e0800059094d94800c081112b00129c82c00b29fc01564e313001b0aad9b0026a0802b6901c19c8144080b26d005a04800a29d5a0001e01e42c0012022e0000440800251080033d018449000408013071c4c70800e0800ac1005e84805a08002bd080060d00616100ba0800c0b01e07c8076080b82d000e40809635ffdc001208001b7012cf08078080045d6aa400801e080392506516c8012084128b000060803614f5bc00140824c790011a480581a76240014422764000a08fca0009e0d32f40004582d8c001209f588001837c72801627679940014080160f000a1c826e1b594002e80f6570017602d41c005479811c00340d67c4004404a3fc00b2,
  0x294b4030cb268e4012008024df003aec80320800419456a10806a08006a325b2348036623d900006b63f4c00b00802911000e9c8066826738000c080092f810d40804e0cc71e3000004800a0803979062c10803c08002a1012d08803842d1480004841920007a05b2a4005852356c009206b6d8001890f658003c08005d50041b080ac7cea3801a03ead78021c08050710037a0817a17608c03ea2095b80028086cd5d000078801e0802755079a04803608013bb02f22080240640c800020b792c001c08ad2c00020800a21a048e8801e0801b6b001a6c8010080457d000cfc80362d86d0008a0802a550056f4804408a72e10000bc80540807c930016ac80161d3ca0003008001018f400080ba0c927c001e4232d00068080067900fe8080460b9664008008013af0b48d4803a22fc8000840807dbd005b688032045e5c003a,
  0x819e8b0005888002028774000624e848000a08000711d7c848014084a7d90000648004080d84003208024fb10d440801e16513c010e0802c69001048800614a604001c0800a8b009bac8038918f6400540823a8f000cf4807802ca2c001801d6bc01560801ea100d64084000809c35000540805408423a90000a88308057ae8002a08011a10036c480226eccd000140803d03003d588064080002908004fd0a3e01000805a0b0001e0801b31003784801061c224000c32eca400a80808e730003b4800c058494001408007c30100cc804e0802291016c70818a080091dce71a48192080f1750001c8800e0352ac00040805a1300633c801ac9d840004808025ab01dc90801e08ddcf50000148052080103f0043b0801a0f5ccc003487a4c4001e08010a30013388020080486b0056c880960801091039e6c8070660024018e082a21100067081e60803d1b028cdc804c119b2c0150,
  0x802da1001fc880502f8718005a12d4e4000c0812961001264800608000b3020da080300806ebd0004c0804606b49c016e08004a308f29880fe3a985c012c0298dc000c169d9c0058080018d199e3c8084080015b01d7cc801208032150157b080380802d650041e0805a04f4cc006a3efaa8006808000c10b262883b208004e106e604810208031ed0452a0804a0818d1f0021f4801c08cdccd00003c804a4ae280007271f24c001e08002f506962080280800223035190811c5037f8000a2b5b6400480800aed0f95ac807408003fd04d9cc804818b09c000c0800dff002f2c806a2def10006e080e3630008fc801c25a8ec0054079bb400500828a1d00028c82e608001f7015fd8837e03ae8402360800a39002a40804015bdc0008c08077ef0077688034029040015c08008270f6ee880141f39600040081518d0008a0800c084086d0000d8802c08066b50010d0807c,
  0x231c7c0084080019900e36c800a08024cd0703c8800e265eec004e219100004608020b90062dc803c3af464001e08050ef0006c0809c763ed800d208074fb00063c802048c7cc0034081b7bd0000fc801e080062309cc00802a067d3400b4080021d0e3934801208000a308002d7055b6100140801d1b092918801c2088c0000208001a300b7ec8028083f96d0004a4800208051e30113488006080b10500256c8022bf87e80030080033d03c4f8803c08050470105c08012175764008416d274008a080139d00d2008014c79a9800580485b800660811f75000ec483de080025f03fa208030ac794002700803c0d000420823a088f149000024807e01e330000c12b8f8000208042f100ec8c80a20800a3d45ee10803c0430e800a6021624000804b14c001808037f301b764802a0451180030080f69b0000e880120225c4003608028130008f8803c81ca10001c,
  0x8033a100447c80420807669014ad8800e8b8e0c000c0800f593aecec800a08000fb080026b08dea100680839e110002b080583955200048080457f000330804ac5d52c0016080ace700b4f0800e080017b0458fc802e08000df0630d8805056ccc8003411a27000385bbd6000e8073410000cb90478001408001e70174b0843603f96c04d008655ff00013c800608009a30831e8800608003470adec4806463569400381b290c00220856395000030810a5f45ec001e080071f003b60801602f55c000608057ef0091388020088d33b0000288004080025158e7208050080501b0005c0801001d2e0006e08005fb5b0b94800a080031d246990800c1561380002081bd450000ac805a9645e00042080006b080014b42a93d005818e85c005c0802653000e9c8016024ac8006c10a130002a33c504002a0800b6f008f288038083607f0000c880e4062290025e080db3b00448c8540,
  0x800a610286c0801c26278800800b9bb801382b8ff8008e675384068c08141370003ac800a0467d000120800fb30017c4803c02daec00660806dc1003408802c08252770006b0801e08000470eb7a4809a080ad3f002220803e08002ab13a3bc80581edcbc003c0cac2c002a066558002c09fd7a70000108036080022d015604800c35a214000cc379dc000601f6d8002a081d8690000dc801c086bb15000114800201c1d800280800cbb0050288026080326b022b74802a08018d1015f6880580808f8012808002591476f880220802501000cb480180800277019efc801208017cb01ae5080140802875000c58801224446c0022080076107278081460bb654000c0828f61000a64800c0211040070080058f00438c804a0802e57014d508612080a061004b7481f2080022d36fe988004080b735000fc0800e080235101e3c48034080004908000bf1051bd001e0806e17014280804e08013bb064c74803c,
  0x80112d201e448030080045500babc80a0080098532ba1c805c08321f1000064800a08016b500573080500800fd946cf3082460215cc00062a1dc80022080019104215c804e22ea9800140803aa9020d50802808000131ef1e080980802c230101b0808a08b841d000014803a08001672fef38802a0800d87001554803c08022db0021fc80c0038bec007a08036e300e6488102019cc400e2080351d000ea08018109b3000de08005ab04773c806e0494c8004c4fb780001e08027e300a4c48050086e95d00008c810c08011f511c24480d412afac02200803229020514806e0d5838004c080006d0566d081b011c6d00030080085304eed0800e257a5c0012080010700df90809603011c002a083cda900035080720800bcf00821c813601a16000420fec34008c122b4c00240a4dbc0034074c0400b402be9c004e08001c90379b080140659c8003c0b53100018,
  0x80058100a9ec800c08b50c002008010f123d644800a20d5580042080089f009ccc806c080058f13b06c802a2232d8004408016d31e56f080a6081ae9d00048c806e05900800580800bb7003678801e0815c95001d1c80320b0738044408001df089a508360da1070000a0801d5310f1dc800e0800641005d8080460881f40012080059300339080ae2f59140036080085d004fc88024078240006e2d558400b8ac45740002171790000a08669f500003c806208000a301a138801e04dbc4005e0800b1b013da0802009e560006a080454101b7ec800e06b39000940806f1f000c48842c081295b00159081ce080086908202c800662f65800202f9888000408011151d2b0080500800b0300f520818608002f901060c820216f95000020802e9d02e43c809a6fbd180008191828009ca929d000847db928000a03e724000e08020a1027638807e,
  0x804fff0003e48032089e44d0000708052024eac00120528a8004e0800c250015cc8032111cc80028080038f04dc88804a0215ec007e080977f0003e880160f1314007e08007c91b75c08018080474d01b4b080200845121000070809a0806b5f0016a4804a08024d700fe08809c0855031000170820a08009e300a99c80e42797ac030436557400c004efcc000608004557c9e6080245b2348009008021dd092c88803c2c7300007a5ce2d4001e5ce090003408003fd0111a8800608009f561e714801a08012290036c880540d0580000c04832800b408000d3338b00800a0801e490035ac80ae047910000e1f72340090231e9c000608092ab0021888016071fac00982c95c4002420c7dc0090080110503a1b482aa37da30028a0800c6d4cf3e480640fff8402ea08000fb013d80804e04804c000c0800cf70036c4809604fba00046,
  0x8006c508cf9880b8277ae803f00807c93003e5880207259080006592184000a027b58007a08011e700a33480042caaa4005a082bfc10000d8801205a1440002080fe69000860805437b848003408004bdb4c030806208013eb05b6ac801008002414fdba4807e0800599015f908032080739f01705c805a61fcd8000c080065332c38080d00e0a60007815a3b001e2080eb31000ea4812c06d9f4007608004eb00511883aa0800dd514890c8070202e840260086d3c300002c801e4920b80016051e64002a080177b023fb88008080ba650002f8800a0805cbf000384804408003a120b9248028098a840056082475d00031080604c3b5000460320dc003243ed60000408020ed00c2588078c64c98008a080003b0926c480600800287031dac81100801c99001e8c8112080018508001b70099910206080582b01436c815a08002ab6a51b0808662da9c020406170c0004,
  0x80132d2f2978801c12fed0009608002f504e78c80a41911f40270093518b00001c802a08019cf15042881360800aa9034a94802a08003710c670880244bd080002c7e576800280800af3002ec880200868abb00003880222da0a4003e08006fd06cd18809a0800b8900ccb48072254dc000d80801e4d0247b0823673fce400840805245007ce4844e08f100004a4841cc001054fce4008603fc400004080009708000e304f969001a080166f003374802e5aca98000612f78c000c080143b084f2480266eb47800ee0820cbd000114800e08002e70406408082081e779000a5c803e08781ed00004080c6039b9c003008002a10725ec80160978a800780800e1d0036188002080031307cd14805a01d900002824519000c6080008b08000c524a7c500060800883080094d001d29000c121b00000801a41000244467c8001208944401f605d8e80162080179b0017c481d6,
  0x8001c92659c0802e08001617bef1c805008008db048b84802a080083f1d5a30804c088fc8016e1c8924003202df3800040815ae1000570803e0908a25000014809408005f30b175c803208861c10000b880280f55f8002a080128f011ea48002347020003a08603ef0001a4802608058970014e0803c0c51b8006002b28800060625ac006c02099c000408003e500435c83c0181d6400b608088fd0001d0814e08013c312eab4814c08051d300044c80c00801b2f0009a4804867c2140046080e4eb00024080aa083e2370000bc80040352740024b65be4006e08020e30034c0804e11642c001e081104d0004b8803a0db54c000c0809829001134801e0800199008b2080120534e4001408000e3048ecc808417f4d400d0d0c9ec003c080227302bdf484be08b6e1b00003880120804831009184800683555800180800f0d001678801605df24002c08216c100020c8036,
  0x800fb30075e480440800599224e4c806a08072cb003588802408091f1005af0804e081d9f5000084803612ae48003e08000ad389dec801008006410199ec8050151bac008a080125f0337b8801e0801fe102c4dc8136080585b002250806e080a0d9006334801e03ad38002e080303b03750c801a080008308000a30692a900b832d528035a08005d10025ec8458080222b00e884805e026fb8002c0e4ec0004c0245880020a1a7e80016757f5c003002b32c00260816af9001c3080400800b93005fd0800c0801aab095b08800612f4bc006e810650002a227e7c00420800b65004288805475ec300010080586f0274b08020019e10006414890800180d8f7800081ee2d8003a0801ff3012e1c80120201f00032021ddc0040081306d00014480fc08005bf01473c80260802a8b007ce8803c0867cbb00013080300802ac50c8870803408001912a625882960b26dc001e,
  0x2ada4000808016930186a48058080e791000ec4801e05145000120816171001a1c805c16498c0028019cbc005c260ef40406038c4003800801529090440811a08004fd1d011480360e1260000a08032c9013dc480d801fb6c000e455440001e3e8f8400ee08448f10003188024038be0000208001a530668c80180800d0f001fdc80720804b77001708802e0823f1d000cfc8018080017505583c800c083c05900003c800e01fdf800ba080046308005a700580d001c1c8b04000c080074f01980c803e080f035000b48802abeafe4000a080028706dc2080bc083ecd70002988124080dff30007208210080006103d0808074c68dc804b68ad96c00403969b4004a08044230007e88094083130005a0ac314000c08013eb0b20ec8002080092500df60804e0806a07000344805a112070006c19b51800120801a6b001ed4802455cf9c001c9501cc0030,
  0x19e8e0017e2eb1bc001a0800c5b0115d08084224e88002408000611ad2208004080018d154c3880500800f1748d67881f6081257d0003cc8258080103906f5ac821c08072a301646480140802f7d011254801c08002510101c48074d1dc04000608025bd093830801c01af58005c0801f49005860803c0818ee9000298802408000170d7d20800408424210003188036d3857c005008be12d00005c8106026ac0002021f380002a0281bc001c0b451c00086d836400b21a35800054080c5410013088012082ab1d000b0480440800a816b4c64801617f70000e608780c00780828603000ab482d40800d3f00912c828a082bf670004a8809401dd6001a01ba8e0003418f94800141015d0000c0801183003718801630d4f400240806e290059c48018080006d08001990cc51d000e0803f3d001a7880541cf2d0010014a3f000e6061844003c08000b5080013302ed550010,
  0x851ec50001c880aa08864ef00001c803a08014bd138630811651b9cc00ae0b1732100000880781b1af8007ea1827c0012080032900702880ca03e27400200803eef050eac800613f198002a08002090070e4805e08027e306595880742972000034080052f08005cf00307900240801e130382b0804208068e100138c806e01add0000608a19c00e408002bd08896c814e080020995d78082d60800191bd8f4c8024080015d29fdcc800804759c0028390804006c081342d000fb4800c080238f1234ec8132082308020a080005308000590f468d00324f61e00090099ec001781b63900104080010f0192088048080024b24b6d8803c710ec000582048100008bbb380001e080059f02b6cc805e79666800082c8918007608001b1008b14802045950c007205e418004003da8800140804b250005c0804008003dfbf1fc0807e08438bf0001bc805a08ce500158,
  0x8d128700001c808a21af1000609965f0001005caf000080808461000d60801c08003df0070f88008080159b001f488060037928001c190da0001201a52c001e08003d7003fc080541fbf7800d2065c94001808dda400900807bd301041c80608d04bc00b4080015d2bc5cc802c02cb54002a064670009a2d5a2400780a0df400c0080006d02d744803ea36630041a08000e57aa7ac81ea06efe8003c1c6a70000808045ad0280a0807008329a50000c0804ec31a040050080016100d5d480660abb180168088df910000388034080015108001850b268100b016daa00028080c07f00177080082f9440006a08009d9002cdc800e54e5100006084f13b0000bc801c1eecdc00020800cf104c6d8816c5cf910000c08008a500322880d4b105f00016081779d00131480f681fb280030080877f0003a8823a0830e8900023481e6,
  0x800fa329f208801408000470b6c00805e080040928eb94800659fc88000c08133cd0005a080360811ddd000ccc802c054e9c00346aabbc0084080276b000aec82b408083ff0033d482d008006cd007844808a0c079001380c392002162d1a24001608005cb2f06e8800e28a1ac004608000171bdc20800603915c003003635400060854a7f0000d88018080dc9d001ae88048080421f004f38806e08001eb21cf64805e01cb3000180800c25056460805057c2c000820801b6b000ef4801403a8bc0028143de4009c0800a97058cd480800802afb016cfc8156025a200006039b0c00040800757002a248060080004308cfdc802a08009fd045468803008003f1087528801808c227500004880420ea36c003008156d70005048018080023917ad74800c0ecd5400300807a27000da4808408038e103ad1c80728114700104455ae8058e6e0a14000c080010700fd1c8048,
  0x801d530ea6088018403958001c0800ac100159080144c9d48002808000b313b348803c090240004409eca8011813d358016a073154015401a4b400aa094741900002880840824faf000170806008319c90001d081002fa510004208007e15bcd7c81c452765c0030061f1c0082080002f08000c7d17901014c0800b159ad7c8804208004cf0034dc803c0437d400540800f7f001bdc80dc08003a118065480120942780012084912f0001ec80c804b02c000c080395b001694801c77eb6c00060af9c8001e01b18c007807659c015e080078d003a3080ea41020401c2080090701b338800c0804e3503818080e40800d3d0e202880c408168ef000150801810001190f2a008024080017b080083300b2f900868dddd4013c122ea401701642dc000a080010f0c32408026107764005e080195b17a28880143556900018649d6000d6080b3810050c48006,
  0x80387d000d5c802608000b5080013d0d1e41002a08004a91c369480540293a400d6038688004208000e50b86d480422cf9700026173f2400880800a6722b954807208013673231f080d4420ce800340cd740006e08048f7001a2480ee0800511004b78806606de3c010408a9ed30000bc80c407e5dc00905927f4009e0edfd000360817035000ac480600800089080014b033af5000408215f5000504805005870c007c06a7f4011475d68c016e0ecb8001d408075b50009a8806089ebd8015c03fd2000440420b800780800107041de8807608164390009548020049b4c008a08051890352b8801808000c5026018804258b44c0060080279b00109c806c08001a3025e44809c08021c7001fb480160809929001ab88012093984002c080030109579480240835c3900005c801e030de8000c10b6200030025880001808009c70483b08006080588d000f5c8096,
  0x440dc001808009d9b1177c80ce0807b55000218803c08000530800151133c910178cb4840002408028210047b8826607d72c009a47d5e800680800c832586e8802e080128f008844802a6acbd8008a0337a4000e093b38009c08219970001708082b7be8c016808077d5008ae4825a270a880034074820003809950cb00001080400342f00032080425b00079c80100741540006080033d17bf2080147876280040890178001401e6b000060c7a5c00543cbb9c00f4030a1400800ca634008e1625b801680800a81046d2881ce0805a9d009c248026555da0000c051aa8008208292c010808007cf002c648246080013d54e0e88126080060d0ab9fc804a0800a13052388805e0571ec00120f3c78000e0809e81000544803c087c87f0000c4803026886400d80b7d68100000480362a12380156080030500877c8010,
  0x8000893bd364809a086d267000060801408001bb2564388018471ad800109bed88002408000970691e08054783ca800500777c800180808945003c688286168fcc010406eb84003a023ee0006008002514190a0817c0382d8018003cab801d408064f9000dc081de0334a40042100008b3f360080ce84317c004647dfd80026080049308005a700719d0016080010d0c01208002082b1d50000ac800c18fb9c0022020700001808063170109b0803008000c50a497080a808001a5047fa0828a0806c970004f4803405445c002a08484a3000090801408005ad02fdf8808a08212e700010480d6080004308005cf09e32901fa08c35d100001481bc041ecc007208046a900aa68801008000c503e928804e0800665002d24803c080017508002690a71e50056080184d00111880160801a2300d8cc805c0a7a7c000c0812c1d0006c480120807051000238803c0822b970003a080f008085fd0004c0801e023c240088,
  0x899fa100002880220806341006684807808055f3001a648012d0d4600038d533d000a608008bf4f87d4828a0678b0004c0800517007c38801408005ab002f30800c807bf8008255469400d802262c025208004090f426081f2d1d1d400080801e2500ebfc8028083415900036c801e080061701bd2080e608680e3000044801e08005bf1f84288006081284d0007248042cdee9801420800f5b00fb6480083eee1400160800d0100b028804255154401aa01c41000740819980154ab3060005a076b240020a783b400340a3ce9d00000c8026080069d01a308803c52ae000006080429d0004fc805402b3dc008e0815bbd0003f08060082ef430000f0800e08004690046f480584d096400aa8c6cb004f6082db030000fc8002b8e320000408004c73d9ae880a4080678100029080600802479042e908034080178d00e088800e0801c2d004774805802d2dc0044,
  0xb10b0001c0800527031f38802a0803d2d00177c801e17b8480044080093505de808016b3118c00bc22a20400460800239026d90803e87a714011e080223900e98882c61b88b401cc08005db0582248236b7750801d20d2ec400140808f83000d84804006cabc00500576f4001208006df009488805205e32c002408018c100f5dc800c08003fb004a64808008000b3015a54805208051a100039080080206c000160802e37000d4480b02baa0400c001fb44000a0800bb9015ae0804e81426c0006080099b00ca38803008005d5007608806e08532400d80879f4040008026f5006da4808c080025f93003480064d973800a2080c9d90058fc800a08021af0647d080ae0816769001104809e1facf80228a49de80046080204d0188f480361b10b000425a5a24005608002cf00b900801c080335f020568801e080011b00fcfc803e5a81b0012c,
  0x3983c004e83e778004c0800a8100b460802c4d0138000608025cd0009a4800603827000160800425003d8c803e080016115149882bc06d950018e0fcfec00a037f04401e00803b9b00aa7c80b00812eed00016c81540800fd300390c801a08019c70c9fc8806a08001af043ddc80023aac20000c61382801020801bd912530c806a080058101017080200806d0d0059b080288a20a0000e080b0bf0003dc803010487c003436e9dc0026080107b003490806606e374001c083823300039c80020813f49000e488054c445c0010608003730152ac805c1a6cd402260800a3900549080aa2d5be403a008005cb00666c8098080015b08001a50fbd7d00340ef73c0012080ee73001ce0808a081eb3900012c804a0e0ed8009a08015bb26a24c80d4080038f09b03c80a80488e4005a0800a8508ada880340800241007e90802606d474001e08004cfbd027880c408018a70038a08008,
  0x80018d01d5e0801a034c6c0016080065b4a4840803224d90c0046080007f15eaf08090d36a10001808002b3078c0080060bfc64006208000b50307308006081f64f000314800c589274001819c75400180802e9307058c8036080136703a4c0800a041cac002608b78ff0000a08084080580300459880a6080121f0051fc83f8080068300e7d4818608042430008308036254a94001001f67400b4080001308001392e89e54140930fd4008a0800b57073df8802408008f9d02a40802a0800cf176370c800a08038c5002aa88044080018d036d70801608019b502f4cc80540278ac0068081178b0003bc801e085634b000070801e03b32c0004d83f54001a08001d300bc788028080686b00079880540804b7700768080380823d370000b0801e080268f004dec81141132040010080007f03447c800808005ad041bb48010114ef4004a10bcc8002e518dcc0018a492d400420801ead008c888092,
  0x338c10000c08001250f16f880f008011593cf6188062080089f004c0c8066046ac8003a09c31e300000c808608053ab023948812415fba0018208003772a0f9483e203b9280024220bf0005c1c2fe8000a080050903cbac805008003550148c4800c0390c4005408011830174d4806408000c7020fc4800e052c0000a0b09ac000240aaf88009208001f3026c24803008017e90bde6c801070f50c009008044a50007ec808009cc3401240812ed1001f7480320800b89004d78800a0800d0301284c801a0801565018ac08006bb3cb40054080908500ad6c805a027698005e0287c4000c0802a01018b34813208010390023a082240abcc8700000883ee08003550123e4803c034d4c001a03f250001e0ca5bc002a07cb4000520802e0d006c6c806c166404001a297530000c0801f1b008ea8801608004a303345c804208008330097988014080e2af0045e08040,
  0x80421f000a608052080101f00252c819a08039dd008848817a0828b0d000134801c08006f10a7724846e08001fd0c87c0801a1540b4001c4f45a4011a080035f00df20800c080035901c51880080800a8b013df88058080240b0140b8800e08152e100259c80be0800871455bb080960800907b0ca9c803812c6ec00220803923006390805c09efd80010c813d80008ae55a8007808019b50b3a68802a0801b25011a1c80300801df5189484803416568400205f4c6400d80861ea100010c813805c60c01540803d75001e3c831809179eb000024800809f146100001480300476ec00162994d8005a01e294003008010790e82548032080024b007910809a080079d0022148048080066500441c800e78daf0000a088b3c000e2d3e00003c7f7d880006d2262400be0d680000c008191cb00078082001dab80000a08092a10007a48026c5b8e0000c08010a5001df8804c,
  0x829c150002b481e00900f4900005c8078cbc174025e0801c09008110800a0805eb700102c800e080095f014b6080100806785000f00801e0800d1f002904809e08021af0009e8809a0d0e5400800f913c00040800e2f00cb7c803045102c0008080222b089d14800a067368004a2fcc5c000a16e4e0001a0822cff000cbc80b408008bfd58eb4801e3d4ed80190083ef81000528800e086eb4b00004c8058a32f84017008000bf01b5e480f408002870327248164042eb40370080e56d002ae4800808010af009ea4800a080103d005ec8801a0808c470007b480547d5b140028472cd4006e080a7950001c080285d0ab0002406f16800900644580018035a1800243b0c10000201c82c001847ca74006408012af00732c80360e78e80092080de9d002ffc806c080011b080017f03a54d001c080044f005a3c801e8fec3800360c26f400a40802c9300061c8072,
  0x8005cf5734b481540801b3704cd1c810a5709a00112081d8570000cc80200c22cc000c019fe4012c9a997c000a080496303b6e8800c08000bf019020805a0a0a4c900000c80b01e409c0226080823f0102c0802a02d78c0008094d45700001480940460ec000e0227f80010a49cb800b008092d50008f8804c0d3e000020a795c0004c25c158000c080bd41000690805059a83000540807aed0037d8806c080615b00a0d0830c0800cf7005b788288080062b032fc8801208001df938a34802a08000490e44308034080031d06ba18803008071c90008e880540802b3100a1a080440bfbe802e007ba08000233eb54002808006851c0854804808000d30800257010e85001a0800eb9012880800a08006074162a480183fa08c002609d67000180801945001e4080100800025080006b26d36100360802a6d0a659c81be0c839800d0080106952ecd880a26d01dc01f2080002b080002f06b8b1001a,
  0x8003f109a6488160081195f000258800e162d6400d07631c400f203297800cc179f90032403353800161be6f4005408001750fda9480560b52669000008803608017f504b22480527a9dd8000c7480e00048080166900c690800608014bd002bd4808c0198ac00160291c00062051b6c003a751a28007e0820237000ccc805a58df2802124a91640028475ca4010a0800eb10014f080340926abd000018800c0803833000510805647246c0070080099b005874801a3401f0004c080a2290031688036080098914e764800c080129702934c80300aeb34003e15b1e8006648133c048a08028030008888038031f880030080eeab00047880ba1f67bc004e32e738007001a02800420800649193e6c802a080028d054d208006422d24000c03350400080d4b94005243fc3800c008001af01f1888236,
  0x8017e10dd2d080644a36b80020084be270002a88090031c78007608006c5003654818c08774a3000114835c077654003408087170138e48054081c44500009c8072a73688005a080619d004824813a080031d0d0eb0802e154134002008010c9004b14800a55adc0002c32e4d800460611640026080033d8bca30802a08117ef0001348006080041b0169908018081003300010080f008127fd0004a0805403611801e607a1c404aa080019900c8488016080605f00f21c806e853bd00064080006d836c88800e889ccc0028080005908002c50e133d00240d59e4002a08000653b7d80805a3c4674001e01c71000d80801b41003060803ebbd08c010c22e83400020822c210005788058043818001e1baadc00661b12f0002c08007db364e88802408002390d39f0802a080992900eb24800a0802513002ef880660802ff90005ac807e07cec00086151d6c0216,
  0x19d1d8004e080015103204c800e936d60001c08000a3173ce880fc080040f0a0890805a7e816c000c09bfac00240f5dfc003c14a0b4005408000f1080072701ce8500240819ab70000b4800209444bd000010804608006b91db4dc800c080229f13170c8014746074007c08001072a656480020801a4d17711880461b40a4000803ae3400a03a4e5c000208000970d2028810c021db000ae0fd5b40152084b527000230801e02f83c001c080119b028fa480020800c83041ed8802804c60800a8159a08016a09e2640586097398006c080163d0f6de0801e2dd91400120800059031b0080200800647043640803c18ef78001202006c000c0a1f5c003a0c29e8001e08284ad0002948002d17868003a231414000e080015d02e2f8805a0800665140624807c08010733d57ec80ae080050b344dc080da0800269080045d00c9a5001c08023ad016e6c8032,
  0x80048b0131d081340418e800a8080097121d41880ca527b1400f808014993552bc8096996db80132087d23d00007c801008010b10f927c80aa0e0a100070080963500f810806c0800f6b4994b8800810e77800480803d9100b06880840805e49009cd080100800119011250800e391e04004c344244001808001fd17790c80661789e0047aaa4dbc04ce080005308002a5070e91002c01d878001e0808f3f0003bc80960800287080051701217100042e9c68002008004cf61a87880040fea000030080326f014e208014080294703e168803008047170013888034080002b080007163f871004208150350003e4804a038d580060182fa8004608103c30020ac807478998c00540801a350009ac800a0831b2b00040880023a40bc00a80801345004ab4805e08049e70088f88074188a1000d8080052703f40086120b257400ba3fe368002408003f18b9de080168ca78c004808ba340006,
  0x3e2a740028083ba2500003c81fe08000ef08001250e2c21003208019450030d480c60800773092c9081f0111870005439b5c8005a08004e11aa54c83480801565000dbc81ce08b7adf0000788050053408000a06b814001e3d4f28002c084fd2700034080301496600070081d077000180801a1bebe40016081756d002be08002448bdc001208032b700eba8803c0806943006c8080420ba2a4007e080062301cf00805e0804e190045cc80a2080095f0069008266043cfc009004091c006636ef98007808000b30a4678803a03858c004a2fe93001cc4b4bd801d608027170d72ac8006081f7d5000100805e080075103bb2c80b4080006742dadc801e08003a900b5208002074f3c004e6c2600007608002b3029004800c081173b0009848002080285100717880602ca8f8003a01c62c010a081ffff00049080100a0230002615ff64002208007790183008078,
  0x2dbc4400220802ea508fa60802058142001660801b9104a79c80c017c51400181581cc004e08009850194b884bc0800059080015b2b581100800801feb003bf0806008001fd396af0801008012fd205dd0802c02c6080048023a28001e0804f7b01363c802a0812c8003c08002bd005bc0802e08008bd03147c804a08244b7000490803ab0aedc00320a1ab8003a0800295041e1481ee13c2c80012080157f0038cc800a342e70002a0800107080010d026b5d000c02e4040024482a2400fe4601c000a89b0ed005c4080226300663880525243c40014469c04000a14c7d800120801115018f3c80240c2ab4004e0800805283500808c0edc9800123662bc00160800449009378800826dec8000a08001990656948090086e8c006219e05000600825feb000c10802808000f150c280802c0df498004607b27c001207078800e6,
  0x8005cf00b9208192080f89f001414801e0808da7000500801e08086c3001234801c01e33c002a08003cb01beb8800c08000c508001b701926100560bd532300000480401e39840038080008908000a31a6bdd002268ae4000240a4ec80018080285d038a78800608013490079748078029bd4001e086d3b1000030804a08046e5005f748462080156500c068802802f088001e08005e7003edc807e56a09000324db87c001c08007c9002d0c802a08043eb005640800208003e5016e4c8076080008b045ab0804e0801223049f8c8018082c3950002ac8012080052765f9a0805a080147116902c800e0800a6f04a9908036081106b00022c815a08129e30003f080543dd958001a29ba3c001e0811ec9000268801c055ce0001e041784006e058da8003a086ade100003c80a202a2d00008080001d266740800a0824d69000b7c812c0800aa900281480263fb228007c08000ad08000c1022b31001e0800d0f52ca1c807a0629e0001e,
  0xc2ce75000004806c082ccb70009ec803404c5e401a008023c90145fc800c93920c00220826b57000a38802c0815daf000130808808006531a86e08068a28270000a08a6ee3000024800c0807721000834801408017e109c5cc804e080302300ac60802a0808d5b0027ec8018027944005404cc9400060491f800361f10fc002e083ebd500006080f607bb4c021608004eb07e0a8830012a8480056084644006608029e90746308034091f9800b6040714006c08006c509a46c80160ecb98020402f6700050080819b0055f08030080353300e450805208004e108005fb0056050026080683b021100806408002c500fdf880ba08078d90004bc8026080011b027328802a5c785c000408480d900006c801a0875b35000098801c081d1c50001b0801233b5bc004a246e380006080142100f974800c143d340010080005308001b70314c500782bb08403ec447bec003c08002590393c4838a,
  0xa0858006628c624000a080006508000bf529cf900380800af321e2888084026b700016080fad9006174800e2517b8003603452c006a080349d02aa38800c0298b0005c082d3ef00071887c6732324006605ade0003223dc5c001c099b640012ae4f20003c080170f006e288012114e94005a0802db506c4b08020080064d39c3d080f4495bb80024080136700636080143cd138008208013d906f93c802c057df4000608032cf0297708030080684b004310800a08045a3034cbc805c080366101b29c806c0bdd540040094a4c00068ec500002a031e8400480801ce1000bc480021daa28000610c78c001608092c300f66080600800d1f00ab608018080ecd7000150801e0e3cac00ec080017f01cccc806602df500070388ef000140882edf0000e8800602c98c0028126e1c007208007b54d8098800c0832a490003f08026,
  0x2138c4004e0238380066080035f367a04805408005150f249c803cd6d5d4003c05807400260808f9f00b90880a80809311000f288430080011500dfc881b074d708004a05311c002e080621d01396880900800455115188805c0867459000050805a333344003c083afe700008c80042c1e94001e15f9c00044918d48000c0800fb50017e0805e0aa22c001e080c18b0001f880420802c4100159c8030080221b001e9c801208075d9000960800c0799f800a2080049d02f34c817001c57c006010cb3400ba6f5570034268170c02fa08035bf015338804008e1fa7000018805a478674004e0f8fb8000608ffd4f000024801e57d620000e077884000a08a0f7500009080b40803ea1002d48803c03a05000300815d69000e1080300591300098058de0002a03251c003a11b2780054080399504a070802408003fd1e44e88020,
  0x2a44400205cad340120083f695000194801e080097700f1f0803008f1db30000508034149ec8000808007e1b85b788046080035b0c3ec480320801cf90ffcf8807c2cc0700060082fd7f00069080804e7010009c8957c801e611132c018a03c2280044080630d001490801e37cf3400661a15380024080eb81000460800402a7f8004eb7da1c00240f71c40018213bac0074a99dec000a51b2980038041ee800a608000e303503480480803bd70118bc80ba17c86800367bc2dc00bc08b9f510000148388088bdcf0000cc801a0800bc30263e080400cd26000681dde50000a08001bb2ed1cc803208405c500015880fc080cc0d005d20808a470944023a085b339000268800a0800029080022d7b94bd000e1683f8020e3cc5f4001a124d4800363d74d400522f9b0800200a3faa300000880280801a230008888012,
  0x15832800e0130118001c2176e0000c30c648005c081d72f0000b0802e1b72cc000e080004305bf88800a111c6c005a0800469003ab080240b67d8003c08000f122fdd0803008b98730000308230c49130004c743c88001a0802a65000d84800a08012af01d5b080440856d3b000328805e08004c708e8cc80a820448c0110080066500b74480de080014b00afc082102bfe20019215ed1c00be08089cf0024008060080130d004740800c0800269137ad880020805da9000b5c804e080050300897880580800e8f0016f8802a03ba8400201aafbc00240e64c4002a080587b001fd88006080020b2cd20c8046080276d01b1b0804809678000120802e01000fe48074b89e5c009c080014b03e42c801c04d34c0078082398f0001148066080253d02587880300800a8548355880cc08001fd013ef082640809995000678815e1e50bc037608010a30b2020801808096ef0006308012,
  0x8017b90009f0805408f9569000048800208004eb008534801608003df13ca8880b40804285002070809608003fb020424819a080dcb5000350804e082cb1300067c80120204500028266400007a080e1f70003ac802208001a50364f88008080658d0003f8804c01cfe00002080051b01a39c80ca08011e70253088188703e28001c080009d1871408002080595d000a1c802208002330acbd880b6526c3c0078146644001c036b34002c03924403160806f9b0059a0815c449d7800ea021c6c0044081610b00135480c60800ae505c6c0801801d9f0001ecc6b0c004c080075500adac8008b706bc002a080095f00b5b8801e080092f0593e48324080502900db2c813208043f1001310803ab244b40054080259d0137c4800c08010b10da2a480180801f970012b4800e05d0d000b208828400020fe6a80012b13a3c00b20800fd9001080807e080aa5d00090c800e08007cf00797883e8,
  0x800049080018554a651005c08001010eb868802e08002810917ac802410ccd4002406ff5400263de760007c129528011a08029f300b82c801a2a1c00009608000ef054c7c803a0535e0004a07f78c000c0800ab52f1ff48028082989d000234810a12499002924fb69c04f8081580f00029480200b185c000a33a2a80032080399504e794801c29b65c0026a23b00002e2c4c0c001808078ad00246c804208025d90f73b0806808136850009e0802e3a977c006e080955700053880541ea0400124080b9ef002058800c08154930002a0802a083d7e70000fc801408665e70000d48030082e8c100011c81ce0a6396b00000880360806d3f000434802e080011537a5e080147c6fd800240800359012bb080d0459c300146040db4023a0800b8900241080a608038c90021fc802006d2d4008a08001b7008390807c08000951add688092aac31400580801d1b0884f480ba,
  0xe19ec001208a478003608013f9080344802a04a108004027ecb8002c81b590007808001b1207f408046080bbf70038dc811408002e70fe8d48066080028d033cc08168367ef00314044d08015a08016b5016c4480b04adc4c01660800a7b00283880060800481050b8c802401a07c001e08005d10fbfb880445414300010082a70f000270800808002a5008260801c0800a8b010338800e03343401aa023438003059f8180010080166f27a788801a20aa6c009a94da300008050d80000a080547100051c805055c0f40142080b5ff000a6881e812b108038a080b07d001dcc81e608005db0050688040080228702ff88803c080001f08001513baae1002c08086410005d8800a08038330054b4801208004a90053708078080fc6d0032a08018080016102e6508006493d4c002aa083300008080aee5000280802a0801499000ac4806c69a0dc0028080094300a26c805a,
  0x6c4414004e8001a000b2080cdc001408000e505e72c80b22d8c10010e55532400cc3fcd8c00620823615000668807005a82801c8080063d033fd8829008b248d000058802e7d98bc000e162490004201a98c0082080008b2a0fa88044226760007e02389c00060b44d80210080004f02cea880464e462c007a0a6b58003426bc50000c08fabfb000018807484e630000c01a558005a0800d1f00667480240ac1540016070530005c080015108001e701748900ee080cd25000834801e26b74000a8080115f023a90800c04bac8017a0801fa50055a481282b35bc0046265d58004a1f7cbc000c2aac24004064c05c033c0805a7f00e4b4833008001850db30c80021838000084080139f04c258800c0229600042080808f010b1c8004080460304d2d4804e10fff8001a080994900b674800c,
  0x803275017eec80180800101136c74800608080db0049508042039774003002421c005c08003f102795c80ee080299b0046f8801e080686900c5dc825e5031c001f80316b0003e40c52c02440800151012174804e080050303b4308086080145901847c804c0810895004dac802a08067ab001c98808007d6a80024302e90000a42090c007402f6d4005e080012500fcd8811c62b40001420809b6f0008ac805c08002e3169c3c8060c799840052bbeae0000e0cf59c0010028dac002c19fcf4016c080009d08000ad04f2e5001e0800c2500adb8816e12aa4c01168c443000dcd442880188077fa8018c08016eb04d170803a0294240018457ca400f2080116f001f88809a0800a3d0021548056375a18007ea374ec004033030c003806ae14000a116868007209bcdab00000c80aa081b3e9001d50803608009d900fd548024,
  0x80004f03fa488084080405d0159b0800c08020b90092f8803a8136cc000608022250973c88024080038f082dd080ae080149f0a1d0c806e1418f8002208056d5005364802008029bf0058cc8004066bc400064c620000a40805c090012c8800405ac90006008003471098908048058f20000e0422cc00dc1b2154000e0812bd50021d0804608173710028d48074080040700731c823a08002230fadc880b8755538043a080017f0911cc803a08005f300eeb0811c7c3e5800760801ead02e20c80120816c8700037880180802beb001bd880425aa9d40006080f2270004c8800808005ab0038c8802e08002c507710c805c11a724001c080c30700527480560806c97000d60803a497b14000c080b8270079d4800806730c00340616bc009e0806f17000260802e0be02c002c38405c004e0801e07003bb080180687a000900281c000287a65b0002a08008a500549c8018,
  0x80bdeb001670800c570bf8003a0801da516f08c8110d300fc008a08002bd0e22508558080128f0e90c08064080009708001990f787900181eb1d800060772a4000e16dc20001e1fcaa400460256f80018080036d017808800c080083f081c90820a082001d0003b481203fe81400c8080024b034e0480a802bef4000408044530042fc811408002ef080059900e2bd00740b538400240802b3d01a66c80300800a7501ad9480640803e57027cb480360cac9800500844053000188801c080acf10055508048087a8fd0001808098020830007ec35d5c001e3d89e80072080134f04033480104c0be4000e0800f53086f18806a04a57400620808c39000b60801033c9c0006e080010f080025f02ed8d042008009230ee6c4830a080a3e70028b080149c0f8800ac23109000900fb97000d80800eb9006cc080140b08d8000c080451300a1808084045ec8001c080006d0aa0408044,
  0x1ad6000120800199442d04802c080432500037c80a60f6348007e21516c0026351d7000480802a5f049b8080069e30cc01ae080022dafd68880e0080016700bfc8809c080097701ca20800a26e83c000c2d38ac00483aff4400180243b400744db3b4003a5a9b88003211932c00300219bc004608000c109fee880500800a49036088802a254494000608146cf001a98804008007c91099688024391a400114080dc510029888108b929980434083433d0005e08220b684a0003c0801d09002bf8804a83d16c003405b67400560836e81000140801208006fd0031e48022026e68000c0345c000725c391c000e08000d3025fc080940800c410160f88020080028700b648808408006410c5630800a2fafb400540812733003e3480247f06140006080153d0191408090082f563000060803218c51400120800d2b00e96880b4,
  0x15206402ee0812f770006a880840960f0006608d91c900005480200480ac001008f37c00a2019980008c1677980012093cc4003408cf6c1000054800607c110004a0669c4006608006a302075080060802b27000e24803c02105c00120c49d800840391c002bc08002ef01a2988032267794001808013690028fc80760de7080032084bdfd0002b480460803a3102e87880e40812d9100069080840803dab001a28818209a01c00e20261c000c608024af00080480020800445513310800609a2a4004e0808e79012068802a08004250ca06c800c080059375aa2c801e080214901f46080066cac6c0016080060d7d6a1880900801b471263d881b8080058106ce1880c60800b5d09521c80e83f3dd400060812701000ff0851818ac00001808000d358f4b08064106ab8002a08341290006cc80620764f000160800151019f8c805c0487ac0076,
  0x8217c1000208801c081a663000660802c0800293007808800a0801afb00f5c4807a081548b000ac0826a9194ec01480800065136884813a0804ac5016b08806408001c90800337009d21001a0809ded0001cc8166091c200230a67cc00064080095503fb58803c101a00002c4ff7c8004c4193700098b01760000aab5694006208013ff033a48804014b3c800742963200070080015103ad4080806aae40008408021dd0152988048080ef71001418805208237e5000084805a1cca10004216a97c01f4080067f09662c80ea08016d30060d0801c081a5790002288014bd473000b2080777100083480c6088ddb10000c0806007d5800038138670002208025730042fc803808008bd298a2480160800407195cf0802008036610206b0816c621888001488aa1000106419d00014080095f05da8880303e8fb8001206f874000406306c00b408022f7007c2c8270,
  0x804223032778800808011050067e8805208236c3000c8480063e5ea8001e080edfb00089480900837bf500057c807a0804807001a988022080044f745e8480920805c770210b0805a083942d0001ac8076026af0000c1f8dc8006213c82c00340801357002ebc801e0801b7f0da01080122061b4001e2119b0004ebad344016208038c50027308024802b1800bc17ba3000460342540066296e68000e01b6940060080c8a100044c805a08000bf013fd88070441048030c0a8d5004b012c210004e0800fa70016bc80080800649c805e4804208000e59aba60800408023c9004ae880d2692dfc00561b47a800041d334000320bf99df000004800c036f4c008e0822e79000918806e0801ad701bd9c806408009ef002f0480260800f951b82a8800c0232600076301344000208069df00473080287e4b6000080c0670002208024c500f594801a,
  0x804d2700105c802406003c00680800065080010f0622c500100d8f3c003c08001af01016480680680bc002e080132d00ab48800e09d7e40034785d6c00180800d1f00138c800608012470021188080084effd0003b880420801625149f5c809a08071950076e08066080413300897c8234081ef2500017480e0b54074000c0223fc0004080281b001224807e0800c2f0fb0d08210080074f7438b0815c0805975000348813a18ab940060090a6bd000014817a0803a4b00a45080600805ea5000490801808276000604fdea0000408004c10a1f88810808023f304dcb8802a080cde5000114801a08000c7080d40802208000c506eb74801e0e88c0006e08008f500265480120800b47009dc0801608029d7004dc480069c8088003c0af7d0017c0250a80054082a271000250825257bf2c001608000ef1b846083e674d5fc000a01a1c0005a0805abb0155c4800607b30000300801fa5027d20803c,
  0x414c5400d208001eb02c80880024f6d3c03a8080096b146d8c84420803bd700963080060d5edc00600a0a640018155ebc005a0800f950226208056080017f0153ec801602bed8008c08009050065f08034099436b00001880300806cf5002628801e2971bc004261b25800540800209080074500d741002626ab9c00400227ac000e0808981003d48802a080097100e5c4800a08000670a96508018036fc00026107b0c000c20f57c001c08067e5015ef480240dfdc4006008151c300123c800e0807d4d000200802a2ea6bc000a065bf8005408008bf00711080240801525027fd8806c080195b038b5080506bf6b0007c02da0801ca868f1c05b20c14c000de092cd4000a0a6590002a0814863001d1c805a08038b70008b880a80808b09007f08801208bf44003c034f5c0002081396700354880a2b4868400426c1a90005e,
  0x93f78000208f98c000602cfd800162143ec00240808c0b010c14804a08184c70007c0800c080c6eb00015880106bfd78002c0800b15005830800a08006cd04ff8c80320801849002df880100f1d88001e08009a30a0104804a0801bf700464880408b91b8000e0802a1d0113a4801207fc8800280800409066be8807234dc4c004208014bd00e3d0800c080091d009bb88020088d780036250b1c053808208250011c480ce080045500c08082da08017f303b57480127a9808002a08873400081f220c0036080008908000a701b65900302fd84800360375ec00540800eb101c7e4800c08055ed00143c805a080016705c558801c4bb6a0005408174550001c8808c08030fd0012e0800a411d4400789fd9d40012080337900b478801408014cb001bd081025f9cfc0010ab4cec007e080022d080024b023af1000c8b67b80020502a68001e080594b000cec8088,
  0x801c9902e4688018102178001eb5fc3c01f0206094010a50fdf8008208016391205c4810a0b5f90005206f18c000603ff000002179b0c002a080009d08000e906cc69001210787c001e0b97f80078041668000a2c45ac001e080566b012228806849f7d800540ad35000881771800054081ff1900010880b00807b71010fe8836a08039cd001a34806e0bc49803ba13c6240016a146a800180802e7f01ae6881640a6330f000010802e814c14000c1044b40050080049dc0ffa4803c0801c55098344802a0800a7b0045d080280fa200005606d4d40034bb2b1c001e08019cf000f30803c0800293013398800c040320002c0aa228002e133f14004208001cd0ae948801213eec4001e0804717000e28800e080460300034c80de0800049076090803c41d838005e080085f00428485909b176c0442,
  0x263bc00100805a3b01e654800c4f983c008a0801e0b032190803e1ccfac0078080095fa589fc8016467bf8000e0800a67042a34805412202c00060812b6b0003888046081319500158480fc4f437c00f0080010f013ca480300975fc003c19f29c00fe080015d149ed080d808010fd04efa080ea195c2c00a80804045000dac81540841d4001808002b306144c801e0a1e680090074e68002a082630300021c8030bd164400060800e5d11d3d8805605c6fc00cc0800fbb05bd3c82925234a001140803457000b88807e20b0bc002c084c18700022c801e0800b2929b17880420dd42c0090590a14005a08021b5001cf0807c08004e10093d8800c08010c9012180809e0deefc03343c9ffc01d4059a9c0012080139301a5b0800208000df3fada480040f8a6c004e0827b6f00010880020800a8500210480400fb4540066080654d00d90880f8,
  0x92b370005a05aca400a005447400080817a010000dc80360813e0d002660807e0803c0101258480460805149001428806c0801ce10993c0805008002f52f956080cc3ffba800be0ab156100000c800808002ef09c73480ac1994f4018e2731e804a8080037307e048818e0802afb06a1e4803c08006f71b128c8066398a88004209da14000c08001af00ddcc8004080132d1279bc807e58987800200800c6d001be8801607ffd400360800a3d007920800e05acec002e0800cf7001f38802c08006835356f0801608000e97c7d0c800e08831800042ecbc000c008000710633c080240bf1a800080803469001d188052080e98f005fdc80aa08003fb0043d0802a4df71400600303d400f008444c00b40875a400ac0801fb5123cfc80b69e16b002e201ffcc02160800277005f60800467cf680018b4f408000cb3e1d0004e0800e21001794805c,
  0x51110803fc080006571e16084b601dc54003c0804c1b019604800a1202280054087d80001e0d68fc00b40800029080002b05ae95003608078bf005430803608008a500360c800608004a900bc28800e04673c004608001cf00ab30803c0800f43020808803808052150131488004afb42000129a7e8c00120a12f8002a08536e1000294800e080b939002528804208929c001e0800133080013d04aa890028c77388001e552684002a103f6800020812a990034cc80101f5fcc002ac622b0004202553c004209948bd000018801a0807c9300e8e4802acc62000082089eb21000054812209bb2807f00807f7900613880cc08000fb8f9640800c080010f3f91988002a63504000a0cc7b00038247e200004209718004208004c125db8c800e0314c8002a0800c95213bfc80040827b110007ec803637bc9000080800b99191c208036027b0c0012,
  0xc44400004208086090002dc80060802353002430807e08016752b767c803008012d1000cb480d408007b5011e7c817a081b1b50000e8800408ea64d0000308048080319100312080a822e150001e080540d00804c806c0800d2b2f4324805a0800d550026e8800c08003f500e8508012080028104688480260b264000540802969006778801208000a3080043f021945005e0801fff01ab388060082076b00007880980760180408025e38002e08007bb00288c80c00802ba30023f4800c0801bd900c08480440801b37000ca480d2042ff8000c81b4800028130cb0012608000c502559c81620804e2b0059a0802a0801acf004ddc80c80805273000d7c8030abd51400102be3fc005408011a5007efc8014149564000a01a058012201f274002a2ea140002233bc7c003e08045490039808004085927b0000a8800e0800af101d9b480ac0801733001b6c8008097d0c0048080281b039a948052080044f013d4080d4,
  0x807bb3004758804808001a30902b8802a08013570015fc80200800a990414ac839605484800a607e6cc0072082a8e70000d880140804a4501f3f080240808c47000278825224bdd4001c0800f0b01098c8030080005908001c103c985003e0800a3d105770805e15807c0014223024006a080003b0ca0f8801e0800257026a8481ca08011a5007b38800ab6a11400b00801ba7000bec80d008006fd00230480b608862af000098808208004cf004c8c811608041bf0024888034033e70007e01f194009e029ee8000a0cdc2c003c08050d501cefc806608000110800101648c01006c080026b0401b8807a02411c02520542f000ba080195100571c803424b61c001a08001670db680800408007c31650488026beb2fc00823c81d800260c214400ae09cc80027c0800a75019aa880840836dbb000280817a080002f080006d36dd7500b4080790700e474801013ac4c006c6ee11c0042aef0480054,
  0x8046d300102482fa08013bb09c100808a0805f7b00025c816e0801a1105f390809a6c44c4004208006f17ac5c8803608013ff04032c80380ac2940006bfdd70000a087a9f500005480542d320400383286cc007e7da1b8003a0a6a3d700000c80d206d350002aca182c00360800035715230801a080064100553c807283fcc8001c080009701e06080020a9f94001c031b24017407f08c04105a603400c408062e90004ec800208006470035908048089240003008006b901fca0802e0809e5f00039c80181dd564008008006d901e79480845c153c01920803cd1000ff88042218f5400a807fce401c208019a309e1d0800408086cf0002e880260ca6ac00040980f4001208001f31fc1d08066235b24004e05a288007e08031ed0037448014081d1cb0001e4802e0801f0d11bb4880120800a7b03318c80a208018710bd180800808005ad3f9110804c,
  0x800dab00427880063451440008026864004c0a1a6c004208017270067e0801e0472ec0050080dc3f000bd48072335ce0000c08001df025d78817e08037490193ec801a12e438003c080acf70099a080460800a210579b48060d37a5401440802a9700f6fc83c2080017f0800259012d1900a8034b2800060c26ec008a080044f3bea38800a034014000225610000040806e770003d880500802273007e38802808094e1000af88006080006b17a5dc802c08011ef039e9c8060063d9c011804f08c00e013517c004c0800d8d00762c80ce0a3ac0007c53878800da080011512f74c802e1192f8003c080ef4d0027c0802a080024b006e64805a8f0ef8000e44e6f4009008025730988cc80283f9c84002c081714f00230c803408015c500e064803c02280c004208001af01f590803208ba17f000064800c080207700202c804e02514800542d87d0031e,
  0x8000c516fb2c8018088f9400705fd264000808003770490c4801022d694006e08004bd01bf2880dc08011ab026100805454574800200800175190bb8821008023f306b79880060807dcb0046f484e608000e308001e702cae1004c12ab18000e4bd24c0024080d8fb00032c80760801bf7002598802401c770002a0800a67794c1c801408022a300134c81180534e4005a05cdf0002a0abfe40002873658001cc43800011408eb78000675c75c001a2b932800760805f4700054c80060800305b452e0801e08010690f261c80060697f80036080d03d000cb480560399400102065b0400a63061b0019e08c04ff00002480d80c897c00300a92fc0008027b3c006c022904016c08030c7005cc48146102de800f408709000020462740030352634003a08e788028a1b9f04001808bc64005e,
  0x581f800a60823fb1000084800608060790016208030041940007808007d303eaf080bca730780154b5149000140f24b8001c08001cd00d5308056524984005e1b6a08001e0f528c000cb2f50c00786fe1cc021208003e501a18082c4080067f0032388294080a805000710818008138430007f0801c5fa3480018080010dafccf8800e04d054000608000c703a040800a4b81fc0012304bd8000c08017d5007b30803008001e717e3b080120e5614001208cdce500001880a20802fb3000a14800e1e70b800780b2d40f000008803c036980000a6632dc00060803a6d015ae080362ba7fc002408111df0017ac80180f9264001408004c1350c9c802e03d33800840f4110009608011c500114c800c2f976c000ec207b000d608003a91f1754807408002c50b4d6c80345b9974002008008ad011b04803a080280d002b208086,
  0x80228500f5b48004207c3c00360722100050080122b020c9080180800e1d0199a0803008001a5080023b041001001e0db3bc009a08001cf014bb0804449f5c8002401b7c0005e080091d048f3c80080ab11c003a041880001e081d393000bdc807808002772d0b34800c048fe40062080286707f888806a0802d1d01e57c801a08001e706ce3080640802a8b0019c88096080002b4c1a6c8030080038b060744809823b43c0022579e58002c600050000c08000e90800257015609007204457c0058081bf3700033c806608001a514008882c617242c01bc1479ec047412700400340803847003ffc8020627964001008001c106cc54803e0806227004588800c087db250000b0802e035814003e01ef28006c28f2e0000c0802d4900129880ac0802755001dd080062a11ac0084080074f003714803c080049d0d203c801808011fb0053c4801a0800971867680806402c2680020,
  0x18e55c004a08c278002804b2e80054124470006897c360005aa23be4004c28cdac000c0801697006b1c8018080015d080024b03a3bd000801b04c00160881f2b000150800e0800c1145fe24807201f750002808002ab0073808014080032b73a27880ac080096b009c0080e02defc0011a0801a2d02b96c80700bbd3400300807861002bd4808c08005a700e27c807c08085cd00330c815c08001f703075c83c60801c8b0440b88258080178d034a88805c08000c1080017f0974f1005408bb393000058806a08007ed002274803e080076d083f0880342810d0002c08001cd080025f00ef9900360815b47000afc80661b5b60001c08003b3063d3880200800f95002a6880908ec41800100dd0e800240803c97000960801e08259e10003fc808c0a114990000148046080f305000b40803e08006a1023254806c080067f00cae480180e777c000a081a7d1000768808c0802f45048c70820e08193bd0001a486561ae0480012,
  0x58c14033e08002e7011d5080124f37e40072080146b01059880100830f410000a8800201da4c009618ef48007608011a5086bd4801e08056d5001e9080980551e0006c081039900050880100815749000468806ec1ee84000408e817700006c801a097390003a0848cb900036c800808004e153f9bc818025e94c01cc081b877000fe480961418b8007e02324400c608002f51b564080140800283023a088024088b949000070800a08018ad002c94802408002a55411f480500808cf30003d4801e0800ae5865538825c08003f116de208050042640004608016cf0014ac804a1dd320001e677d8c00a2080033b053f20803008343a90004c0802801c0b00032bc440c00220800167080017507b0a9006c0b1990006c080031d0d13e8836c09da4000ce0800907075ae48046080e2f3000348803c080274d00456080c208001df01dd5c80180800859003f2c832208a27db000078804a080bc4100052c804c,
  0x8011834c6f6881340809d6100023082bc080a0b5007ff880bc2add0000180321d0003a0801271000bf480360818a870000908018085b9570000c0802c0804aef000ce8801c0800a9f32bb30806e080029508004a3009b150016098372d000018806608009ad00410480920800a99007d788018c8f038005a080280700179c81181cacac0194cf09bc01d2080587b01bbb8805428395000900233d000f60800259322584800205faa000ae025754009c41aa6400b4970b4400ee3021a800140800577102ee080606fcbe000401a29e0001401e658005e080bb2700014480bc080016100d444801c1daa2c00960800409073020800e0800101080078b00fa95003a7370d0000c080049d00af38806c2ad320003203fa84019c0801039001a34825e08016550d21f881320ab913f00000c80444f0e2c001e14aa6000060800cf1008a04803466a5e40098080226701af5c8058,
  0xa73e0c000a0800e5702e1a0803c0800035097bd880480809cd70091c8801408000950c2bf08012c40d2c002e080060d26715080140aa6d8007c7e8cd000660801a3f00189c80120803e05000a20801e0805461000f8480181da51c02060810223000f28800a03fcb4000c03858c0014080060700500c800a080040721bac080140801279072b48804602760c00140800b6f01c0f4801c080244300099c803e04be90032a080d7090057d4837035175c002a08002a5072738801408005c900368080287303b0001286b1c400240419ac007e080201d000f1880360802eb700573c80b40374dc001e053178001a0800419006e84803c27b3e4001e150550006c2a422800a2066a64000608023c5000c58807608001fd0bfa6c81a613ae700096080189d00800c800a08001cf1475d0802c0800727037a18801c0806719005160802a082655b0002f480fe081ecc7000130807c,
  0x26054001e0b51c800123a667c00840d35bc001c3b0f7c003e0808f69002ba8800a0802c17001434803808000df0288d4803c08010390a19b4806c0403b400b808002090300cc82e423fd44001208033b9000758803a91caac0002080085f003ca0800a080833500a6a4802016cb5c002a02ea48002e0800f170021fc8026044d10002808000f1138c00800e0537d40114080095f002f24816c028a04003c02b224006e3395300210029ef0008a080cc41001d5c8160151b0c00202c633c00240772ac00049c006c00200dcda40010081d8430012fc800c09480c0002046d5000460804115002f7c80240801393004d1c803c080dd690007bc837a1afdb00400522b7000540808923001998805a0803cf700158480962312b8001a0802c93000b0c8028081f66d000c3c80085f3bfc003c08015430086fc8024,
  0x800ad902e194803c1fab4400020f7718002a66caac003a080fb8f000ea080143d34f8000c0800ffd10fb2080580800bcf0018f080ba08db31900006c82cc21c854001208008f5002a40801e08000b30d0504801ecd40680012080aaab00051480180451e4001e080078d7c2fc8808808003590800859005d49002c080033505939080ba0801565001dec8052089145d000048803c080462700dbc0829650addc025605743800da082d989000604800415cb64005004495c0006080071f03bb008046080217d00927c808c070cc40058d5abe40024411ef4002608010af02e2b8802a2880dc00100cad6400080805c4d0244c480540801aff1941ac800623c0e000dc08000df399768804808000431be0b880f003f4f8015e0800d8d02623c818a057fd8008a0828fdb0004d481ce135648006e044684018a08013450368b8825e0808ec70056ac801201d4180002,
  0xac42000f612910c021a08078e500288080140293a8005e29ed64000c022494000e17d93800480801b91001ec8804e79450c002a0800665435a58801c08458a100009080060800c833b8f2c8060028884003c08000290800581103efd005001985c02f80801ca500120c8048080d15d0004bc809802b244000a08002a1020f8880240774c0004e089376700002481f808787ff00006c80140803d9d001924801605e0e000600800139065d60801808012b50020108012053c04003208319af00032880b2080022d0dcf8c82a208037df0004408018080092b044cb080484e7a00007005d5a0001208007b50071ac8002a50508005208006650082748054087deb1000024805008048790196c4804208059ed0063e880642892c0012604fc7402be0802f4d0009d8826408008e1014d908014080016108001e702c3c9001606fbac002c0febac00242e379c000a0e76480042,
  0x80014b010efc8690080005905d45c8008080a2a9007984807e0811e2b001ff08004031c3800020800115d0e9d4803007ac8c001c08002a5b5f374805c40430c005a19e760004808007e10276708060080357b000550803c084588d0003e8801808001df18ae6880580804fd900e6b880c6198da40080083a5490001e480a20800a7f002648808e0801877003c84801e185a3000300807577005af08068081fb6d0003e080243c9088002a0335d4001c0801e3d034ecc80200b6914004cc490740308080214900353c82c4080b2c700043c804c5410d4007e08006fb007668808a08bd0400c808017230081d4803408009a38fab1c800608039af035430804e304e3c00aac4408000be04fa94006802f9b4001c08f557500003c80140801741003f34805a0800a971653a0807808017a501441080dc08029a10cfbe8807a41d1840058337e6c003e08033ad0178588052467124028a,
  0x80061f003bb0806408005db82af28806c0956f5b00003081a60848f430001cc80a008007f72d8d5480905303ac005608002e700af288028064488002c08021c7000e308010100950005a0800853088a7c808c0803f67005d3480721e5f2000542919f80006080028d009c44804e080817f0013d0801e0800d69004c3c802e0850d8500004880680801505009c58801e81d034002e08001510cc4b0805607991c036408c04c02060800e5702d5508076080118d0098c481100927fed000014808a080033d089750800a028b9c002c080063d0dd09c80d2080c20300016080160c8394003c0ad76c0068035cfc009008d166b00002c8016b37420006008008c3003660802cb08058003c0243d000b8080470f016c20800c0801b650208c8800808c1c8007808010210251688004180000b29a84080126ea21c007a08002ef0159088076080129732238c801e0801cb7006180802a755cf40048,
  0x80059f1564b480785a9b5c003c02988400427a7830008208003c701a9648414c96414004a08008bf0269508090a66e50001e080d7400580210fc001e080337f0170e8800c083dea10001b0800808009d9263e0080360807e9100025c8090293cbc011808004bd032994823608021fb006c08801c080059f9892e0803c67cdb80026602674003008028db05033c8054585974002808001390ab69c806c08000df0276b481d6117b0000181d66300286d15c2c00b608041150033e880a008018b9065fe8806608009550500ac804a7bdf5800220dc3a4004e02dd98003e029d5c002aceb888001c08009f71dc2b081f40813373000148804e0802867011774802808025ab029f7c8072089390b0000a8803c0801aab00b820802608f30dd00001c80520804d0f019e3080c208018fd005164803c0800e2103ed4481007cd6f403120800d1f020a30806c6d0ab800d4,
  0x3b9ca003de08000a3070b84804a08017e1000bb080ee0800ae5002244809e08013d9052648809a20d84c004a08029bf000d908268080130d00b5208060036060010808006110428d0802c08005db025598802a09a1b4000c581854003c0800a3932c4ec800a257400002608069e3007d1480400800011710f94802c02f204001008000fb033aec810a0806f0d000b18803476adc0058208024790113048030991a4c0026080014b0460d080223e150400144a4eec004e0800be90a386881ea20664c0068082a8a1000af48004080159b00786c800e080031308004cf014741008a044494000c23992c0006afc1080054091a565000020802a04b584001231f9180058039918004a0817795000134804c4914fc00120809d5b0005b8812c0801d7b00aef0803661634400c8080cb71002014802a395240001c9f8928004e08000494e753c804e1aa990001a,
  0x80cca30057c4866002b444000401d88c0018062d0c00061430b802a8080f04f000628801e0c56a400100802cb7001a7c800c080103d005304801401a62400120805f570086d8801608054fd014dcc800208000b3021fb8805a08001a503da9c8046092bdd3000018805440fcb0001408022390b01c88022971dfc001208011fb00d200808a081a593000414803854571c009a501858000208024b503aafc8454080460301008c802423b77c0072b97c3000240808b57000a9880e0370dc800180807ba1004e288042037bd4000c0804a8100319c808265dc1800d2080aa470001a4823c53d2e400640800f253a308c80c80dba6400dc1bd29c0012080010104e5e8803008004a30043c880140edec0003c0b0facd00000880221e4fa4001208063d90072608012881cdc002008004eb3c080c80180800de50dcb8c804e08035990075b0806008085cd0006b080e8,
  0x800b8d09a2d8800e08154b7001bac8088080fbf30004bc80c60800d5511aff080060800d6901cfbc800c08147b3000294802a12f43800020800151023a1c801c880224001a0800e952537488048168ed8000c08001cf0fa4208010517800003208481970003dc801008021af000ad4801402f38400180d86c4002816fe3c001403994c004002f5a400b608006fb40ef4080c40800df3029a18803001ccf800c8026b280100080016f0490c881160800a931da7b4804c080a0990024fc805a08000e96462f082eaaae50400ba080314300246881bc080336b0005b080c61e0a4c0048280db40036024208001604cfa400181cd39400180801feb00255c800c0800d8b089814801208004c70033c080987ed6f00028080032b00b7c0800c3660d80048080f0bf000f18806001a3880002043d54006c34876c00222e3d28001235553c00ec,
  0x7cf98c000e0800061080012506d349001608095ad000ce4806c085d69d00009c801a0216a00018641210009c080c3e3003e1880ae01c34c011408015170018d4801c080005304a37c801a01b488009a08016e5006fb481020801f8508d9f081a408025bd004d58802c08004c7007430832a0800f25175de4820e080010101dc40802c08034130034b8805e0800ce5045d5c80b6080f9cd00064080220800a310154a4801a0803a2b06b878805e1aa1a400085ae08c00300808131003f5c805e44c8e000080820bab00007081980810efb0006e08094470e08002027f808003008023a7007fe8802a0849f4001812ad84006a08000c17a7d8080180dea50001a5da03400a03cee5c0078080011b08003550115bd002a02af78002a8344d4001e063f180024080002908001851c32c1001e080f45500021c836808116f300070c8028080302300225c85a2080fa210008608036407bc400720800851356f308034,
  0x8008e10499cc801c15cd74002a08000b544f5f88026080687100b7c480340fe3f4001a0804b85000b908064080254f0164b880140800a57114680801c19306800a40806d4f015700812a0800e5909e12480f8379c2400b447e3f403b208002e711ceb080b00800355013010800c0800b892b6c888010081de9f000f188014232ab000246cb9f8002e0801a7d10d4fc801408d694002264ea200042080477d00092480b48bbb7c0012832ef0001a080cf1900464c802803747c001e08039bf002190801a08005950531ec801608020ef00909080780801273128100800211cedc0006118550001c027fa8005c62b60001b0080042d007fa087b00803d19001040800408033cb03f3d8803c0809ce9000540801218bbbc0030080038f080051500de6d00120800be9062e38800e0806a2b02195c806c080215b01250c8018b5eafc001c080ae8f000f0c8012cb7078002ad9a07c0048,
  0x8250d900094c810e08006fb06da3881988f9038000a5fb32c000c84867c006613f6200084307e1800500800c5f0c0388800a2712cc00420500a0001e0de9cc0048080754d00075c81680800821002a24806e0800d79020668800a0800fa12050d48242085334b000050813008003fd1d82f080cc080808001a70b82400640810f1900039c80544dccdc001a080029500d10080044ec3d8002a0d89b4000208068ff000520810c04fe480044257c00000c0804561010dd8809401ca4000ea080385f003ec480241554fc001415cde4001802898400662dfb80004e08002870b893c83901dc9e402381302b401560811ecd00010880a4080047f5b3be080a20801d530b3c2c8172057cd8000c026a60004e0800c0700210c800c30e73c0050aab8140016080029300b3a0803608182c90016d4803208017ff001f3080f6,
  0xc18ac03d8083f1401480803a5b001eb481a4463f5c00c607452000020801279017084806c18371c001008086a5005e2c807404bfdc001e08008cb013d80800c080b047002a888016080878f005ebc803803b27c004008001af00ce3480125e3ed8003c58e81000c6080210d001914800c17283c00020800af10a40488004080079d006f0080380874f00006080771d0003348012087c421000020806408512801820800d8b002b9c853266eaf00006080746b014fdc806803f424002e24286800180801e89001b4882c60800b3f06aa148024080020b00d174803a559080008c0f3e180016080183512f96c8032984dd80046080214000205fc48003c073f90001008033c10012308014713498003475de60001e08000490800125045115000e21942800042106c0006608000e5080010f019f8d005c080718700a8448028081b5930000cc8044,
  0x29fb7c00700467dc00b084d2bc005e080792b012e2882224aa09c000e084d1cb000178813208001f7080050b00f58d007c0800611241674815e024c1001d206be2c004a01ca6800400859680014548bd00028080c2b3000a20805008699e50001c08034080108700e088814c0804e3d000f40807e01a8e400220e988002d2064d44003011581c004e08000350f0320801809a7ec9000010803a1b666c001ec53100002a0d9f2c023a08da9800f00805cc900991882600800ffb3396088024086e3d500017080100826bb7000090804e0838ef100005480260800fe900e85880303e987800340802d3b017e8080a2080062302472c800808004c70157fc80180803b3900082c801008bc46d00003c803203db58000c20f66000300801813151d00807007da60003c08000a32e5468801208001cd82710c808440362c004226abe800c85b82a8005a,
  0x8051070362088060087891d000158805202349c008408005f33f0c9c80080800517044fd480be08013d500af5080320803ec300521c804e8db57000780806e330016c08036ab9d54001c080287509e64c809e080303b007520804608296b100051c805022807c005a0f6c8000c00805dd302300081bc080013d080018d02eaf900a8155578000a08008278cce44800c01c59c000608005ad0fa5008008080221b01ba90800a1701840006080015d02b7108018080377504e120806008012b320646080a810000177f78b0800c2f725800121a471403621294100316b444c400660816d17001338800208152ef0002fc803028526c003606a7a8006c08089cf001550801002ddb00002080023b68455c800a01bdc8002a080ca8d003f9c8032054800001c08007f7006d38803c08000250ce310803c023e38004452309000660921bc0004a7829c00120801357000ee880aa,
  0x2ff61000cc0842a070003a8806667f164006e16caf0005e9a8a2c00ba08001bb033d808128080008b08001a31f9cd101200aeb90003c32216800040801c8105331080027b3c4c000628d2a0000443a2080140083576b00042881c6528c24021802578401e4083257500071480ea080266f000a8080600caec000ae08005d50036e48014080463d00126480060f883000880800a8500bb2080a8b9b7100008080025f20f44080223084e4001e080009702a54080740820bc9000c58803008004fd005218800408011c5009ed0809808028db04a2c0809408007090043c88066097465300000c8012087cd5f0000a880560800d810186ac801e0209c0000c31d3c80034080051b008640800808006df2601b0800a08023530251ac8050080036d30401c805a0800a3d088a1881303ffa0802a6080a421000174825a083f6a70000b8807c6e6490003e3b68fc0064080015d08001670d4ea54002,
  0xcb406c0126180000370000080620817065000b0c80a6080177b03063080141e0cb8000603be9c00221fb40800328da2f400180d67b40084038f5c001e080103d10d72080d6081e97300126c82000dc924003a082425d000a80803c08001bb0384488068bdced800160fecdc001e45c0f0007e080648d0003fc80361f01e800ea2baae4028403ee24004208000d3024b3880ae9fe2cc00160800edb00d380801e08002cf01c56c800e100008901e3c88052080051b0050dc80141335bc000a48f3780036085b8cd00017480f808001b100cbec825002badc0050159994000a08003df018e288018701ec800d40800737261c4080a003048000da077134002a024fb80048515ac8039633322c001608222190000908042080348b002124801a0810bbb000158800608002cf437ac4805e0aa610003c0602280054,
  0x80f21b0056ac8042033540001e080036d0d1b14802a088170002008009ad005b10800a01f65c007e323160003c08043b5000d9880a2081689700048c810263c72000980801b3b04ba10801c01fe780048080160902026880440803d0300262080360800dd5259f3c806418d23c000e0801f6700289080c408024f70708d88054082239f0008a0808c0c731801c808002f50133b880400813f6d00292880cc0801607002d60809c0844fcb0000a8820c092adc5000010801c8404680090093ac800f80803c71014a5880284f2348007a4b5f2c0054089a5cb0000c4824a080037308003b3009319005a08009a900203480540d811400020933597000028803408000590e2c808002083628300011c804c0801c4b00c6fc80140810e65000104803c039f1c00a805c2dc005e080364d006348804408001250771508012180f6400280800b8d86b47c805c01a4dc00e808009f703ffe48116d0ba88029e,
  0x8609d9000264802c0c19ca10000048046080089b0116a0801408074390040b8804c02fa60022a0848ff70000748034080110b0013ec803609606c9000018804e080acf100027c8030080044300585c8002080170f004258804c2f48a0003804bc10000609b3de7000014838e080680300115880c201abb4013c080189d001b6c804a0570c800220802c3500f00c801408016d302eba480460800059a1844080600802335004080814408004eb23c568800c02652000500f1cc000a00800f1704ce00818e5a5f7400b4d21b7c003608001670d39d080c40666a8001e0801ad506870c802a08637c10000788020081b919000298804608114350022bc807408020b11463fc812c6e83dc00a208238c10005c8831e0805455006ed480f651c28000f60801b9d0049ac8076080055d00385880180811da7004248805008013d5001268800a080092300f7d4800608018350669a8801a080013901f78c801c01f1ac00480810b7d000b64803c,
  0x5cf88000808030950375c8804e0801c2700239c8016080007108000b31c93510008080217d03f0a08016059b8c001e03a368010e0804d270134348012080229f03ca3880240800cb935a990801808003f13bf700801a0543dc003a698a780038080074b1674f8801e080122900d43c80240f2474004c0652d40062080b2130004e880de12a5ac005a08005ab00417881ae080006b1ad90c8284080106900b4c4803a03c9c00080082ebdd00014080280366f003ba03be440038186e74001cc96ccc00380859749000094801203bfc000661c1b0400225649900018080013300e58080261313d4005408000c708001bb01383500120ac49af000008803408000530800067262801005608039250031c480a008000fb1ffb6c824c0290dc02ae029d20003c08020e3004fa8803a08023c5001ee4803808008697d87fc8048766c04001e0791a8001e1b06d4001c08016cf003ec48060,
  0x803b2d000e10800e080032906a45c82268650f8001a0a7a94001c135c240042436ff8002c0800a210051a08028080614b00111080c0100010f026070800e0c29a6f000004801208112690003108052080dd0f0007d480360dc440000e16c9cc00120b5900004612807c00a496ea1c0184085df790001d4855a4a4e9000dc08068c5010c68800203278c004242fe50004604958401b20343c0009a8f522400020801147024928800c08017f300caf080280801cf9004aa0801408ca2c5000058806a0c2f64000608004a3080058f004069001a0f413c0046080022da747988090984438006008003131a1198801e085065d00012c80264dfff0004211bf7c003c874474000a0800035149fa080e602221400188a1ef4007208004cdb2d780830c1ff688055c08001df2210708050322310005a61c3dc0112080060d0358c88018,
  0x80022d7446e08160080026908002ab01c5610026117ca4003a05fee0000e761944001008110bd0009b4811408000ef08001bb018535001e096e4000060800fd3498c0c80aa0c8320000c0800425010c5880f008007ed00203882a0080010108001c102d2c9006408000d3020520801a40b60400400812e4100117c807e08021e503255080180800377395b8080245a63d8002008010f1017648803008018c1034378836008395d10000f8806008000670300e8805a08003ad0150a4804004d214016408006c501912c800a08027730021488002ac12240088129ffc0036329658000607f524007e080135d02388080143df5e800ae5fbd54000c081ab9f00008c801c04296c001e26ea100048080085902dd2080b40850d77000258801208242ab00108c80680808f83009554809408002d70051cc820a6899b8009e080bc8f0002bc82f84471a400620829e750000e8807208021f10014bc802e8fb7880084,
  0x8380170005ac800e08286970002908012080697100a2448046080013d506b80800e02d6d400129641c00042080594d00775c80be0800c311ad540803208008ad030ac48072080832d000328804e1d284c006401ba440002080151f012fb0801e08072b3001dcc804e08030fb057b4880843c9670004e141cd4002a08018fd0016c0809c080545302865883f43b646001ac0be7680022080bbf900015c8032028a20001e08001331f963c800a0801bd7001c5080300a0b9000024723dc004c08251c300009c8002080161b0025308004026b080032080033b06cd84809c080003d08001bb3ec07500122df868007215cd9c00940801c8110b51c832c08f91b100001c80109df374007808000c501248c803e08003a108003d7009359003608103bb0003648058080af09007ac481fa1f166800a208000ad080011503db1d019c0825f3d00006c804e08005bf004830802008001f31e59f0800c3d1c68009a0800577020e748002,
  0x3469bc015e100005908996880402e0b78004e080083f015e34808a052b48004e,
]

theorem S0 : RSFrame.seg 52065382000000 52065382997614 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510104500404054150055510045054414505504415514141151514514554515104501455514555511514515144514514505114154555555555515555555555515515555555155555555555555555515555555555555555555555554555555555555155545555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555155555555555555155555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555545555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065381991808 0x0 D0 7601 = true := by decide +kernel

theorem F : RSFrame.finOK 52065382000000 52065383000000 52065382997614 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510104500404054150055510045054414505504415514141151514514554515104501455514555511514515144514514505114154555555555515555555555515515555555155555555555555555515555555555555555555555554555555555555155545555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555155555555555555155555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555545555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065382 * 1000000 ≤ n → n < 52065383 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065382000000 52065381991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065382 <= b) (hhi : b < 52065383) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065382 52065383 RSData.cov b hb hlo hhi
