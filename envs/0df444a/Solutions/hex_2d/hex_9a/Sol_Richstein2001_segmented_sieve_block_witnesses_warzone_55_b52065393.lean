-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065393
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:03:54.685918+00:00
-- url     : https://prove2.me/submissions/4d7fce31-a153-43d4-b321-7174d502029d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065393. Every even n in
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
  0x92d01802d804b2080090080021d08003fb00b52900dc08000ad08001c114a421008005ab2000be0ac6440012080003b26a840802c0760d8006a080019199960c8018081446700324c801a01d29000360832c8100005c8040022bcc0024080031d015f3c8008080553d021c048006082b16900016080180801b3b000a10807602144400688c18840012080264b0039108418080146f0a9ce0807a422ccc0268080364f02904c80ea0812fe9000af88084080002b0fa200800608029e3006144801408010f303d2d4801c08009f50d491c80fc08007db00a2e480321ffdd8009408000c523ce50800e04fd0c001603bb080018080bf5d001668802c08c957d000040800a100007f04a6c480ec03a03c003cb8fcb4000a1e2868001a086f92b00002c80580805701008cc480022352a0000408000df08000fb011809000e0801541079fc4802a0e570800180828af30000f8800a0a1bd400fe0804b0702c7989558,
  0x10a4e4009c08024b5002034802a081688900025880268e09b40048080233301b5bc808414d5bc001008003e5003e64812c5390f4000e0818737000400806c3387b800ae2b021c003008021c009408012cd0698ac802a08001b71d00708020080017b6e4b3080540806cf5000868802a08002577abe44867e08006d908802880c00800f0d0779c8801e6b9444004c088742100003c801208002f50b0dc080180437700030082bac90004b080128dd284001848b4fc002a0808a350003d88024080009d11db40803208214870000dc808402cffc0010081368500090c805610b308002808023290006a8805408000c7031d108056048afc007c08018c7019854805cc2ef0c005803f42c0032080cc8b0006a0808408001c90177c8800408012730052b080360800745d2c2dc807208000a701b3c08056080402100653c80dc0800f4f007824802c0214fc00463b1738033208002cf020fe48016,
  0x800fa1005488802808002770415c8808c08095b900226080340804b31000a98802630703c0096748240003010c8a000484f0b500082083ac1300030c80129a7b98001a080eaeb0049f480220ed3300018082cc65000a80808002c38000e80860505000030817408000471595b8806204507c01240800d8103d104815c122f1c011036cab400c408001eb016b848008080007f0401d480340800c8300369c802a087a149000030827829c9e0000685037c00285b9e9c000808004090b5abc800608000ef37eb08806c045e900030080b5ed000410802208047fb004f8c8024206304005a08391c30000f08012ab06b402e40f79c4019c08001df05e4ac818608002f9214080801208008e900f624800e085a0610000408006182a74004008000bf07ae14805c080069d35b33c80a808009f702424480a0788fdc002a0816a6b002628800610476c0078202524000c,
  0x8005930ad5e0807e2d174c001e165048001438b9c0006a076494000c464e74002401c1940072024258004808700db0000a880500aa43e1000008803a063ad4001202d5a0006cb9ff5802360ca9940102019dc8003c080094d072760800a080582d0182c480242049fc00420803d6f0039c0805a0805f9500678c81580e396c01780800dcd001f8c82160800335d8bf40803e0801db701a644800c0804dfb02706480520800a99287fe8801a080004708000ad44d825007c15bc1c000609c27000020cd2f4008a08007db00ac58801c080139d2188808072080177700d824812008305050004ec82ba080018544799880700809a61000f7880d48228e0002e08000d3049164801a6c51d0006012b8d0017e080074b0cdb84834ac0ef800046307fa4004a0802b4f001d2080d21b983c0066023230001e0ebd84003487e82c0062,
  0x5a0c6c00480801aa7007ee4803802a58400600800b9b181f348210464974037255b2b0001c966558003001ba08000223d1cc00b2080006d080021d28e331008c08003a115dcb8812c06a22000be08000c78e57ec809621ce8800200742b800822657ac001e1acb9800060806d99006c54800608043af000a2080420800755cba2dc801e080178d01d6a0809e31f34c00ca08005115cf850802a1733340048080121f01134c803c08000b50800617014d25001408162370004dc802e0800da3040650801808d0c0005443c2d800140829965000130802808005d1a577a08018725a90001e080c091006c6c80200806a2b0071548090081fa4700037481da080010f098060826a2cf20400700809c97000174802408007db13aa6c80600d48bc00320845f9500010080600800623035d4080181d99f0000a08039bb012dec800e08021dd001760808808008ad010890801404c1d80004,
  0x5eb20000408001332cf2088048080061700499880ea1433ac01160231c8020ab38f24002802a3fc03b6080ae6b00632880580835f80096080a32100018c803e03c5e00024080e2570041788022080146f001524801805b01400660800071080051b046849000c08001f3132240800c3e8428000e3254e4005271bc68003c080018d046f508012081f90d0002c4801e08007b51e531080b62f6174000a0801d7b00dc50804e33ee44002001aa0401c016a064012208001cd3e641080160800b4700281480f061f404001208001bb0ae0c08018905d90003c057d680012081ac1d0004ec806e0800d4f0053488016080020b78bc4c806e0804c0103aa30804e01fcfc00580a0532100000c8086800c680244080030505dbd080620215fc00400801837075d2c804219273800b602e0e4002807d39400260800a7f03e12080340800bcb239a188012,
  0x8003e5620e20807a0801999000b2c801608001e70cc300809e04ec8c0004a6ea740006082746f0000f08026080114700c55c80a6080164f0039d880060481d4000e077ad00012080136d208bdc80060840abd00004080540251d8007004c7b80024080018503ec10803676a25c001e080ceed0008888038373d1801d80810fd900514882cc082aa190003508048080cf4d0023008028080bd5f00681080080b1be0004602bfec009808042c500995c80840d228c00660800029cb9290802e3bf9ac005a01fe000002080aac500031c802a08003b3004c8880d8080d8bf0001b880461d8224008408009ad0629ac80c00800bcf0a428c80c801b14c002e0c85c80026082abd500005c80960800305016d80804608001cf04faf4801a0816307001e4080240801655008728802808006d301cf9880080800503144ab88016083e7d90000b48054080065b0194ac808a080011503963080800e92f00108,
  0x8001f7009928805e8a0abc001e082d4390000908042080144d0081fc805a109f6800020806cc70012d48034080046918a6ec801ec172b0001e075654008a0801e01012840803281b6540046080026b31c3b0801e0322440054082c6a700005480fe35f030002a08002ef0b0a04829e0800097080011902b7a102247a7b18037c080017f665b2080080800b8d0764b0801608abc4004a08006551723f0800a08007d3323f7c8012082b8b9000a9880c015892800260d8b5c006405c304005c91969c003021ce6c00480820ad30010848004082c807000b1c801e821e08004a245cb4000a0a8210000c268a8800bc089101f00002080300800107080013702288102560a0af40200a760d4001c443d84037a3432c8002e08082450018b4804e0866a970000308074081d0bd0003c880361c396c003447ae4c004a08001670d4e60807c5dde480024,
  0x1bc4f4008e08060ad021438805a19a454001a0a4e70005408013df007808801007a2380066080009d08000c741ca85011a0802581001698813211f09400900802e3700063c80380800d010145648076242748001a33b654001e08bfa800600800529005708808e2c843400b60849cb50003b0820e08007ed18036c828a0708a0002a0807db70019cc806008003ad9c814c802a08000c10ba158801808016cf001618802e0801459177564800c080630d00714c80080800e2f00edbc803c08003d77ea57c801c080021d5928b48018081056b000d2c805059614c007808003d100783480820800be900bc108050d75ab003540f168800280803167000cd8803c08001990285c08090080017b0a5720c0cc038e98002ab20914001e08018d7000c7880360801a05000954810a0ae5c803301536c8007008000c707390880200801229135aa8804e08005db018bd4803c0809167001a8c806caca06c0012,
  0x10df800030cbc0e0006c1c3b58005202bfbc00081d392c001e08002690d1ee880123d35a4000c0824adf001004808e8e4100005a081a7d70000e483c802d6f4001e080006d08001a302cd81003a080475d02811c801808001f701074c80320804ea1007448800c0800bc3005ba08040088f2450000608038021cd0007615d17c001e0801d0900154880a225275c00e421ea3c002a07ed9803740802345077500806072994000066ff78400780800b1b00508c800c15823400520801b4f07bbe880268774b4001c02e2fc000208020b90af400801e232664001c08000e9036dbc801e0802e5700de30802ac4a8a400083c95240018080c9eb003e1481a80800295058a0482760262800032083455b0001c4801808000c50198bc801e08064c700d990811403398800c40801ba71a4600800601bd14006813931c006a04a1f0012e,
  0xcdbe8000408007cf0039c0809208010c91828348052083cd09000168807a2d473c0064080063d672d4480a20800eb70900a88012080179f00270c803e5d0cf80024080933b000f5084a40b16c80040120f18007808002810501a8801e0800727003c248012083bb9900007880500800f31002d2880941002300024707bf8001a03a1ec00180802ea50089248028437d3c004e0bd6a800d435af10001808023c5015d4080f00802d4300b12082f408002d702f8a8801808005ad00582880660810f730000dc800a0801e8f040308803622a6940054253af4002c080080f394d4481fc04860c020c78a6940088050f64003608001f7066a5080240b96b8000c08006ad00c930809e204a040012375590000cdc2788001608001373e28b480260825b290000a08004050538001e19c20c003c080220900593483b61151d8002808023a70026288014,
  0x1fc19c03f64a5cc00154080004311551880122eb71400421107900014025748002808007f70038e880ae080044f523a1c801e082d3d3000120802a080169302625c80060801af301c9808026080346d04253c80ac034bfc002a0669d80024080001f080002b677ac100ae08004cf0d24a480ba080085300849080062ea064001a085305d0000508018649900009a08003e5c156b480180883c95000084801e4bc5a000320eb54c00121710380040090d43500001880060805d0b00918c805040bdac000a04d9b8005c0800fb5010de080e8080006d031530812208004252cb66c80c60801cf900c64082da3073bc0164022fcc020e02170800bc6e23d0012a080008b08000d30ebbcd00442e076c002204bdb000426cd8b400020800dc70355e880340801c4f002e208012080035b0601bc800c080085f01803c80560d901800400bbc98001414a8300024,
  0x9da47400482ccc440006050140001808004fd02e3d080548854e80052082885f000bf480720800821017760815e0866a4001884bd94003c092954006608088f300a2d08070094b4ad0000308006cdf0a4000e0800a49db3368804e6fb47c005a08358b10001b8808201b60c013e0800167014868803e08023530d4abc81120800e87217998839e080222b00332c801e08008594306c08018076c7000100800241793830803c081ace1000168805c08003c70800407006c4100120807655006874801c08011c502deac802c08017a51c13ec80826747180006157ca4005c08c2765000014800421faa4009e0802fe7011480801e03836c001e0800ae592cb2880600819e7d0001e88036587be40096165cd00082344a84002008001f30800241057825005e080058f0042f0808c08021d7001f488046080de3d004734802a08015c10c92e88014080003d071390800a0a7f1c00200805c870014548288,
  0x867f8d00004880060800be100216c801e08015b50ee1d081ee231adc002e13a98801263f01bc0114080c8db000fcc812208026c30854e0803a3a0d1c01ce0e157002420801a51004a14802a0806f83012ce8801008173f3000168800808003b357f81880525a3d2c002013dc6c0066518158004c0800f5b0499808086080032915e05c801208001fd00a0d080e8080366b00048080080801915179e70801e08066f5000b4480d00804789000c6c80de0805a17009dc8812e0803659000494805e080026513a04080d4080116f00b4c8803c1677e000580866bcb0001b084bc2c6898003609e30c700000c80d26d9a580024080a7570010e080800803e57000920802a0801ad5002c24802a08009ef42a208800c0800d2d0012a0801008136c9002940810203c4a400140804a0f04238c805a0d13e001d213b7ec0036080e2cd005130800c089175f000078801e10000175cee3c80080e19a400a2083bf7b0001b88066,
  0x80052f00f298803a0b2bcc000c08214910006e4800e0449b0006408000fb12a9c880b429b3e0002a080416500290480025ed6f80010080050b08005950043690014080096b0272c0804cb0878800120818517000d14800608022db0006d880369b95bc00800807d590004248072080189d027cc88006080c383000adc80300d8bcc001e14120000c0074180000a04c73400e6240c20065e6f80c4027e0801105001e3880100800a13001848804408012fd2d8b4080060804bbb003f048024080a39700662c8082348678001e72f06c002601cd20002808020ab016590801208001cd00ae9c804e080166f0161d080240b93880026081381d00040c800a08000bf01a4d880061da3b4002c080988300c7ac80522c87a0001e01df7c00080814099000724805a07f820001c927e58001808000c7012168801a08002bd09518c802a0800751006c5080060325240046,
  0x801085001948801e050894001208000c101b0f8801c78066000480801db70c32d080200802e3f01f2d08010080074b0954f08038024ec0001e08021490087ac80888d741c00c6203b38020c08007b555565080b202dc6c005a08009a900e71882a61d74bc005c94e2ec00360800d1304787880300ff148002e0802f0505484c80e60909633000040800408001070800257017a1902903c46d8000a0800acf00168c8014044c84008803a284001208003fb00d578801a093e2b700001c80480801181054c7c802a0c4bb0006c4ea4f8003608018df00f914801008474c500012c800808001af01f48480460803fcd0563d08006080975b00efac801a11a3500022067ddc0062080183b0093b88184080021d568ec0817c0801951009178805408005b321a2e08010080007f022380803c06f4c8006208075eb0004e480405ba154006628837806aa6a859c001c0801d23106284801a,
  0x8020fb001e7c8156080bfe10059c8806c10005fb002d10803005a230000a159b04000c87ea0c00200804e8b010f848076ad86c8007a08001b1080068500c04d000422c43400ae0801505020e20800c52bdc8003c90a6b00038080457d005aa0801608022310cd5cc80240c42cc0084080006d0a790480620807cd50005e0811208000df027b0481ca1909d802b61bda4c00cc08da24500006c81d608016f9000fe880700802333002c88800205e0ac0076080033d074ce8806c08000ef01a0d0801a7f3ae400120801c33012928801e04b75400241ea214000408003a923025c807808001af1b3354804e08003f10d0b60804408009350132f8801028e34800245aab9000a408002f9080044f008ee902bc02dab0024893632001e404eca8011a0800f173a889482220801a7b0023a0803208c4cc7000014801eaba7c0001e4602bc000a08468910002d0803e02315c001e,
  0x802f4b00b1ec804e08001012914408018231d9000400802b6d0043b080180805a7f00a26080267a1854018a1ed68002ac080094f335b688312ae0414001a054d30003c1fa248001c0701a000682702f0003c0280a8008a080f02f000dac805a08000d3018dd08022080ad050007a4800e0b50d00004097312300001880020adec40018080585b000bb480c00802543004754802a0800815002de0801204720c0072081cc03000368803c08eb07b000020804e080025f09dc0c802808000fb010b9c8048080b5ed0002f4801a3f9c10002a01c95400241288f4004015492c0048100006b234dec806e0802e330020988012080035f03581c804630df98004409335000045187a800380c85780030080280d0cfc9880060841fe30002b4806c1032bc00b2125250012208023830101e48186080a4ff0017c080480802b13014f30806608004270737548198,
  0x800047232944801403faf4002a208fd00004080069d019d88803c0803299034b3080660800239028b54806e1a8c18077406cb00002808001c934e510803e080150505c2c480a2cce530000c5c9348001e0800ceb0016dc800a0800c910039d8800608054370067d48078080061f05321480ae080007f9b139080b00a84300018024460002208000df30e52c801a666c98005408005030060808040050d00000602da4400140341bc006a073ff8001208084230006e48012080004f7e1170803605c424002c0801c5515c62c80ca0800b1500c28880802deb88039a0da30400320803d7500514081ea080a0bd00021c82660800e6b00392080189bc830006408006172189b8803808075890147e880100800c830bc868804a08459d30000a48082083c139000300803c08014b107fae8800e1e172c00060800b2d0158e080460801a51003cfc804e08006530115988026adcc440048,
  0x4a544003008023ad0057b4804808203150007ec80060804109002b98800c01e360007a54dd5c0022158988003c08001c1271110803204fec400f01a839c00045f378400b68c9ca8055619a94c005c08003b90a973c802a0800097043700802208001992763b4801408016ed00b0b4800a5b1b8000060488ac005404ce9c00380bdd7c005e08000df080028d01c621009c06757800260812a8700014c8030080164f01606c80307ce9d40016080203302f670800808004630462e0800408004811d6d78802a080ff0d001c14800e08070ed00071881440777a002b0badec0028a080c91f002b0c82820801b4105c3d880163cd95c00380800257059c2c80300801faf003a3c804c23f874001263c6f000503994300016080187100aa7c801e079c3800541b4740003e0800061026804802208024a10ce28080cc080040f00583880421800007cbb854806c,
  0x64d300046081268b0039b4800e3d2fb8003408002d7072600800204bbfc00580218f400480800c83001a648024080a7d700024c805005aa54013c080092502b5cc87560809dc300147080e408000970800449018a39000e085d5db000034803c1ef2cc00280821c850000848056117cb800128655dc000c0804c4b00733c801e08173a70000a080340803581007ab8803e0834b770002b4801c06f45c004e08006fd02e24880a8058a2800561142b4005e3dfbf0003608001af9197dc800208003b908da00807c52bc48007a0edddc000c557a64008a08000a708000e59a73d9000a08365b700021c80680a1dd40042080349700118080220804a5d02eb54804e08005bf003c6080801539200460080b839003de081d63307fc0048048bcc019c080c2cf00a344800e0800a31003230801608029c300648c80860800c31001c188028080016f01bfd88080080d9ff000d288076368ae40054,
  0x5827800180836f770000a8802c0888800016080004f0b1d8c80da08070a50018a08078153e50012408000b58fe4b8801208149ef0002f4801a08006fdb52530801c089958001e8c70fc00800800d4f0092cc80040801475003c5480680491cc00162080c800300800de5005508801e18060c001e080063d1ebc4080a40a838d300000881e0080089b316e5880dc65d90000120808d0b00038480662e0ad00008080002f080015105320100760802b99021ccc803e0830df1000938802210000250e523c80420800347020670800c08015bb12b418800606afec001e0d2390000608001d34f362c801e1bfd98005608007c3165db481ae08000250e916082fa34242c008a6bd8e8005081143800284b1c98003208000df220c54806c080154100a2dc800c13b58c0064829704000e447bf00030080580d0012b0800c028b980018021c88005e088067100009c803e,
  0x38924002a081a9ab0009e880460800a61446a0c800822b904003c0f59cc00060804e4f0034d8800a0aa7cc000c4c910400180ff8c4000e03f5b000060801aa709a964804e0a0f58000a07026c00240800ffb005bbc806e08003df0038f0806a114744000808040a9000d94801e05eaf00012083f6ef0002e4804663a380000e0800301101074806c25129c000a0fc7c8006e12baac0064080017505b74c801e080a98b0002888014080201d0052f0802a08494c5000034800608003cb0412d0806ca3d378001008000ef04c3f880a802fdd800740d95e00088083a8790003f0829c08018670024e882760813c0d0007ac84fe080220300253080043b4ee80006051aa40002080763f003d28801c08002bd091aa080842be9a800060eee0c002a08339ad0000788026292fcc000608071690189a08010080003512a980800c08005fb0c04c88030,
  0x88322d000080803608014d500113c801e3402580036080e1ef00167c806a08075d9000a68805c624b20004675bb7400f008007eb03bc7c80140800cfb00184c800a853f6800440808dd30019d0805408e8e800301665e8003ca8de5001bc2c4b0801e4501e700114028818037a1192e400d0080653f00ae548044108b8c00900737ec004c3c96b40002080055d0231b0806acd1de400060801a69056010800808013191e7f00807808071f50049f0800c080024b16c7f8804026d168000c0800cb5061da080140800f471740f880ac0800529009ae080300800f31025f80803008002c500daa0805608017e92784348042080150b068e7080040801fb50404588012c95f1c0030080085d001b6c8014046d84000a03c258002c3d56500006042d9c0070080033700be5c830e16d9a8072a0801d35001074801a0804aed007840800406cbe8000e,
  0x80044f442208821408003c708005db008b2100600205e000742150080576080151113e3bc81140809e27000a0480541708dc003a16e3d8002c0800d0300245080060806ac1002bac80960800f0b010c4880165197ec005c0a907c004005775c00a20aa55000180803aa5010b608024060a6800125233a4000c080220f137e1480140986a790000148036080cf0700078880360af39c0010039504002408002770800373005eed001e0f74b800480813c25001ed8801203c8ac009608000a33af278804877c628010ed21c14030c02a114027608023510058f88020073f18006a025d64000ea167e8009c02954000160800d4f03963c806c01f02c003c7bf624001e08006850056b8804a2d6044002e0806e4500e9e880b4389910000e080474d002f74804608013af0011288042080b2a9000834803e080092f011b288030350a980054,
  0x56a54012208002ef00e330819e0800eed00177480ea0809ded00ae20812c08001390950c8809008016af1fd1e88084080207d035720807230227c0010091f87b0000248042aa9da8001808008ad0037f880380801b2300b3388028046a28006608032770014ac8098af6754016c08020290011f480540feea4005a3293b8004201fee4002c0800c890013fc80a6046cb00588080085d104f4080c2081473d000134801803025c00a8a59a24001e07eb80001e57cc040034080da8d000b1c808c081210f002efc8012080003d080004f3895a10018080164f00139080e40852475000038801c0801835022dd08026080aee5000304803c080010f080015d080cbd002a0804e91001fb8800c10fb40005228b4d400060800049a52c1080080c65800066070f6c00580807bd3007df48018080055103d764803c0e1bc4004e080007f08000950a794100320800761002a94801808078d900d544805e063f3000d4,
  0x24888023c0800ce5010480804608005e700351c817c08c5b6f000044828008023f900c27c8048069954001a213fb800360811da100223c803c0aa09c00360b7a180016081a2bd0000b4806614f970006c0800d7905566880c80801051002648800408021dd0028808054026418002408002a1045870803c08009d908698880320800dd502d25c801c08085fd0006b4802602b43000c0115090042408000831c08a8801a080089f0b9c84801608058ab0307c8801403b1a0000406b6b80044080025f674e1080944f61b8003c08000e90130b0801e0816fd900297c800818e26c002a081192f0007308346083fdf30001ec803203eae0008e0800449015d7480120804df9000360800c12d6f8000808022f700f2c88070080425b000e8880481c79e8007408082b1001820802e0de39c000608000590ac1e8c03c0801c3d036d80802c21b0680036090f2c005e02f10000c6,
  0x80037308004d500a7ad000c0800ac1044fac80360844f2900018080380801367001090803015fbb0002e080493d03a9ec80060800f4f003c78803e7e6c04001c08b27ed0000b4801e08647e1000258800e01ecdc005408000ad080018d06f1fd0016757f3800a407bee000120800d795ff4dc8048116c7400360801633075400801008008f5199860804e3e5f14004808001cf080025f01517501be080082101038881605113f803ae326b5c0362080a283000578800a08045d900486c800808018710065ec80340801a9302d6cc801e7779f00044081b8930006c8801808016f7046228800608009775daab4800c02371c00181d2c64002e08024f5051d388002024154000a1674900012041c1c001e0877efd0000f080481ebbe0006e2343dc001012d92c0054080009d0c68dc802408002f500579c800e0855e3b000188803008241570002a88018080a3af000478802e08742e700003c8332be2ad800e8,
  0x80017f37aa64800c02dc5c0006082035d0005c0805408020690031e8802805839800480800d87017ec8801a085390900008c806c0f35cc01380800b893e44dc801c88c5e40020080008303ea1c80400800347611574806e14bcb8006a06525c00aa080008b2374408012030ed4071e08000ef159d2081a408000f108001e7047bf9002c0f6dc0009a080261500135c806e5e8b9000480806cfd000460800c0801181001ef8802862098800240422d000060804e19032afc8008080083f042224800a0801025002f408014d6cbe80084080b3000040800a8b00cf7880020809e5f00ea4c801c460e6c003602dde000620a8d7c004e080f3410002008018050cb0002e41ec4400d4081237f00035c80be080eb310000f080a808003ad01d7008068080a11b0033b08094080aef5001f6885d00df21802185b1ae800540fcf50000638b1b4001208a200b000020802e,
  0xc9b480112080b38700a98c8084109cec002c0af46c00280a38840048576e1c00144624f4051408000ef031434800e0801021042aa8801206c65c008297f9e000067b69e400180e99340042082baa5000660800208b4d49000064800a076bd8000e0800c412e6e1c80a8080305b00b29c800602be70007011e1d000260802d4908b66c800a0808ab300b1f0803608011474784c481f4bf1e5c00e8080f2810000fc801a09a088008208041e7003714804e08000e9080044500fcd9005a024a8c001e574b1801ec08001c9064b9082a00806d270039908192067eb4000e419d70002e397ecc001a0de4400034080103904cbd880022aed5c0060080032b0054c4808201ca70000e08c0e4001e1290380042b5285400a845f43c0010650cdc000e082d1870006e880100801145025fc8804e08578110000548044,
  0x8029d7001904807e0c2a28003607a14400340ad28c00780808837004c2c806c080175d0a5c24801823a53400a201c5d8001808018d9038058800c080a715000d208018153ed0012c091d15d000018801e0320c4022a24f8f8006a0448bc001a8d60800054080302903bca880068e53140070026754006c0800f0b0a04c4805a0800d8565b9e0802a02bf44001201f8d8001808008bd18f468803808170e90005c880940813ddb000de0813a3591a4007e0361700244aec5e800a49e75e0005a080179f132674842c8be0340082080015b0775b080120800fbb00462c8002080052f1b18b88022b26584004a080142f005450802e080181d0063e4803c08004d51eea3c80240801b6500f99c800245be70003c0800355377d5880641092f0007e0803707009804802c0804327000c5c8102080ea7d001bf88070080011b080f8881e210a5b400ae,
  0x5be8e8004e01ac7c000608003050074a080600859aad0001e08018080621d003f908006082c4fd000294808a08018c70027f0801e0800dab069024802c849e5400d802d4dc000a5180b800a219dcdc00780822883000dd480500803be1000fdc822607a7d800081c6568009c080040f0a6fd080280800eb9090180804427cfe80058080b8c7000348806c080059300783080fe08006490070dc80a8d846040160081325b00059481e6023ad800aea9bcb4002a01aad8004a081fe5b00025c80220800da300ccf0808a0669cc003e080015d0c158080160b849400380801db30197bc802a080d0bd0020b0804808029e9002b00803a97fc14003008018c10c1674807a080f7690005a880280800655b3e308805008001016cac5881c86febe800d807fec80030bf9ab800de08014cb00e674801008622c01bc08010f32566a480620515f0015c080110500d3b881f2,
  0x8099af000b34800e080a6250003e0800a0811351001074801a0805a7f0007b8805a07dfcc008208001a508002bd00fea1002608d6bf7000044814a174140000c0803841014ea8806008002650095d880300bdb4800c0080683b0084088004203e80001a080025f080026b00c4cd005a031948001e02eb440040080a2a90026c48026080089f009bb080105e8570001a080112d1099f48036080a27d003790802a03a354000c053a1c006009a544003c080035503bee4802a081a465000578801ec0d4ec0004080863f00a5e48030080005908006d904395d003208004fd00463080a0d609b00062085354006608006a3514d0080d22bdb3400e47ea2d40154112fec0050082e663000514800c03b3b4017458970c025e0817b7f0005f08018091220018005d2e0005a39bb0c004c762d2c0096080069d003eb880240216600032216664003a02ca1800c0,
  0x803edb005e5c8036082264300075080a808000470800427043bc1006cbad458004202f784001a08009250073f0805e238794001201afd0001408045c7002e58803003a5980064062700004a0821517000bbc816e09a51001620e28ac051005657c00340239f4000c0a78cf300000c8012080045d0410b880b00800185ae1dd880040802f57087ae0803008008235ca6c080f80801d751538908004080a6f100046880121652c4003caacf9400d40801f010190cc8138080899b0011fc806a050640005a0801b370d3734804414d4840024142c3c005808001d35426048038311b1c000401d3c40024060dbc000c08040a9013d94801e080002f080004720b909000c0801511000f608008647b70005e080d0ab002d54801803a8e4001a064b1000941296180056049ed40040080009d4edfd48546080636700027081d4080028701f9c8801e08010af042f548018,
  0x265d00000607e65c000c084ea09000064800c7e5104006a02031000145be0f8003603b0e40042080428900164880061a3d04002808005db2c037c807208033eb00d7b88038234098013c081e4db0000f080140f6658010649f77c027e69758004a4275cf80028104ce8004a0f5734002401f9340006080241903ef00800a2febfc006c0ca70400120801e13000870802a08174a9000c9c800208032b705bd988040080049d003d98805a0802a730222e4801e8a2aa8007a02f5e400160820cd70003d8801208355d30001a4804a080172305ea9080ee07d88c000c2502cc003808e6ddf000014800c08001250800209013e65017a7c7fe000dc1ccc0800e00818215000fe884fe0296b4001e08000fb01c030801e0800425080048b00854d006a02cbe000060805da900035480440804b310019548028084f573000054805a08004a30437588006,
  0x2e61c0082242070002609d522500001c803c1d98dc0034080013d00fe4c800c080009503bb748080080132700166c803667e8600010754e00008cb09a28050808005cb25b6188164080084128eeb0806a87936c00360807aa1005c70803808001cd080026b00b0e1008a080454100074c806a11ba8800080215a8005a8bfc0c004c080193100426c8002080064104391880040800ae5050670809c4ebad8000c08027ef0011408050091707d000020801c084004900007880200800a93017dc880d00800955209ec880e008010b1000ff8802e155bbc000c01d214001a08009050299e0807e02d1fc0060080cab5007f1c804e15453807845595c0001e1f617c00020800277573b0080be047904003001ef840008080236301c5d4801208003770069708004080021d07de988024080010f0800371014e21002408c27d90000488108581b08002c080f9b900013080120e5e5c0066,
  0x9847000220811fc900014480120800dfd18e3b88012080015b06eae4801a080959f002db0805404082801320800641004a84800608026d50094e8801608051230150e48080149d4400460800bfb0a24e080327f8a64005808008bd003bdc84943b18fc00ac0801d41019d0482d26b9728000a08011d1236db4804a6efa8000360898e190000448010075f3c0036a5e95800623734bc002a060850006015697001540e43480006080038b00e43c800e22f4e000160802d43040074800208011473dcc908058080062b02d000802c08006073631d880100800a9700a0c8806c0801139002f1080e0025750001008006ad044b5083f20805c390085548048496fc4004606c39001f8080319f0064e081ee03d0e4003c811ebc002a08228070003988034059cd001101186d0005802e800004408052db012638803c0f9b0000640804a870281b88032,
  0x800277cf4440803e65c2240028080006d02472c808008024af05e3ac80160ab58800247aaa80004e06c0e400180802659003e4c801e7e1038001429f2d00016080818900933c803608119cb000e5881c401fdb002e2080019906353c83baa45ca8002a35ff4400041e2e8c00aa0807c73001b88809a2faad4001e080156505cf28800c0800aed0018c0805a085d637000144808c096e840004080eb090000fc800c080249b039abc800c0800ffd006e04803008004cf00891c80b40814c45002274802c080c40100a08480420801a7b006d88800c080022d08004a301a80100ac0802c93036d6880503eff4800400820135000108805a1234ec00a20800f430b0310803008073c900051080780c6cc00438080430701821080f20804b3b0084bc80c60802ff9011b60802e08017c9016194802c078fa401da080011b080023b0dde5901240800175080028d05c731006c0fa2480032080e09500101c80168508a8002c,
  0x391c40048080bb43000d3c801e080c311003b0080180808735009910803608104400700800871220eb481fa08007cf0025d0823e08891c70000e480c8080058f1b5294804608045130005b880c636843c01f208004552af64880080808c8100023880ac0804643001c2080180801c4f007d10801a0802d3b09cdc4802a080340f000598800a0800db7003eac80d2080062f009450807a096c04001e08dbf4100008081f269679c00f6042410001e080406d0023e480100800265907dac804e08002e3128d788044080004fc9aa9080a8034fa00216080421f0029b481c808004cd126c34803608095270016d880ca340fa4006c0803275000bdc8078a4d924003c0803853008ff4800608010a52100a8802a0800c2f00d67480680de734002e080016f256638800c08004c10045c08048119eb00062080a18d00232c818c09e5b4003447c0ac00847aa4d4008a08001f30087f0800801c9c00010744de00030,
  0xc02df8028833fb4800d21d71dc01c8080490d00608c8082080121d0087c080540801a230021a8802c080033700844080300811923002c60821c08027770a6f1881d40800577042380802e08128bf0000fc80600800599428cf4801208006a1032f40801808128cb00021080029a2ba4002e0800283006bd0800cc0a8d80050079c88001008042d3002fe880185aea7800660334a40134055e14006c080010d1e4fc4800a0800cc701501880ea10cb0c000e080510d014ae8804002de280104080f5f9005b1080a0da4e7001dc08089b3000f6880ac0803143001a40800cc4ba38000c08010870179708024080010f4a134880c0068e080014080368b0009e0807073efc0008609d4d400100800139080033d01e96d007208001cf21b2b080d25cbb3c01a608000c71a054080300574a0001e154264002e0936b2900001880620507a40064ca6ca401b602d2d00002,
  0x80e351006718800c08001c1020ec08004dc14180048083f7b100007880620802f4b00d09c800c0802ee70194ec800a080021d00ceb880020800883063fdc80520812dd500015080060849b770000b4803008007f70068648066080061f01d628802a6a5bdc0032232be0001208003fb0061e481b6080078b07c45080f608013bb000b9c803606f1780034385d100036080139300dd94801a08006178f5d90803429a2580060080017b03dae8802020bd6800580802c3900ded88174080022300a9b081c20800989070134823a182a1801e2080880300092c804e1ba508005a081090300256c80580800be9007e24803c190cd400ea027f18004208012af03ceac804a9d619000340805d95002448800801c5c8000a08033f100498c80120800bc3077e20800e0805fe7001a84805a04a5f000420699ec00a808187f7000a4c802408142610001e4807c31a454003208077cf0118488036021db40012,
  0x8033a3008b5080b408009f7001c38803608043b5001c2c801e080114707dd60805408001750a7388801a0c6fbbb0000048072083c94d0000e0800a13bffc000608003d7005ac0801a08042550446bc8006720b00006c1f3228007c0801c8b014c1080503466900070080332506eb50811c0891567000038816e080055700d27c803c021a2400061f3628005a0ab5cc01a4098cf7900001482e203d358000408007ed002d30804201f314003c13fadc0002080059f010f90805a080030102281c80520800fbb048708803808051790035d880220801e170120248020307d8c00d0097443f00000c801e08000c50294a8805aa2dee4007e08000c73132a88032080442300142c8016080402b0009d8813e08009852b09ec80060802e85000c60806e073e04001c52c944007a08056330138e8802e080009d030e94801e0549c0009e081133b000644858608006fdabc1c88008657e0800460802345006dec8002,
  0x80015d080017b15f5f5003e080cf6500035883301866e8011e08034a501c9a480060818f550012c0831808168fd001530804808016d9001500801a08072d9000424802a0831055000058808408005b3014110801e3cdbdc00400808a5f0045e48018080184d00419480c00800115016e0c80ea28e3900038080018534e14080180801231004250801e08001671d8d2480dc1cb444001e4fc1a000020800c0b08cdac80d012d254033e06cf40009c04cb98001e08474ef0000a48058081cc31000b6480929e8df8019e0800eb1006b7480c0080a061000344810e08001cd00ce20803a0802b3100057c80020800f250075e88010080013300fe88801808cbc2100001880060801a03032a3c804e0838a4d00009080b4196e18002a0802c57001dc4804e066f180050078068008e085753900021c800c0800eb9007674805a08018b302cfd080140a89b9700000880f609eec400a604c470034e0801cf909b94c80f208000c508002770dc2510160,
  0x802753000780810e6bde4c00080827a9900038c802408d8cb300002c803c05c79400360800b3f033d48802809f018000208005b30154b48126c840b8000408009fd357d80842e0213ec015a08045d9019650818004da90003c0806ffd0011e8802c828be00016080009d0afd7c8044067e7c0082080177b235a58806e080a69300038c8006410200002208002bd3c537c805c08575930001248132080028300ad2080be0808cb100d23c802c0839925000164801e0828e770003108010080037791e8d0802a09b766700000c803cd551fc00063db078000e08010c9017edc81b60801ac90aef10837e03403c008a542c00015c0803e5700089881200801a4d05a818802a0823f530000dc801608002830082f88024081e9f50009c08092b0698c002e0800ce504f74080da132f7400100801a870eeb3c812001995c00240800c410a4d2480180800ac10033b4805a08000c5080011b06918100200271c0002e,
  0x26c34001ead3d18003808000e908001150177f90064080017f0266408006080061f06d28480420800b151ddf30803209c629b000014810c0837ca900009c819a084bdc900008085ec0812efb000fa88008a2b1c8000a63fdec00660802923002bf8801202e56c00840dd58c005408001a5944154807802352c00380801d1b02230c8010080db1700567c806208007570ca5a0800a080050306ab54800e08000a7022550801654c51c004208008f500294080c2081b27d001f9480762853900026403a440004080006b06177c8008023dbc00243136b4004822f024005408052a500acb4809a08000c1080025907aec9002a0800047080036d046a65025208003b90075c080ec5e9c2800f408473cf000480831a01988c012609e300004c080046300586880140800427009dc08006080759700997c80040800e8700d83c802a080a3e70003488054403470003c08000fb3b8a2880420804a57000834800e487be8004c,
  0x3c62d002d8032fe000160260040006080928700133880325ab4dc000c0805aa300a13c804c3a9b54002a02e2c00078080e2f3000ff0804a2bd85400823ab048000e01bb240124080026b00738c80b4080801d004c2c807a045668001c16a1c000aa023ec400f41643ac00ae08023ad12bec880ec080006708004ff0611f1003c240d48003c1b1d20000a080241701b9fc806206de88005a026b04002e0ad7a800cc08023090025e0802678097404786d991400382d64dc026e4146a80002350e0c0018080052700739c800a0801c271b5b50801e03fdbc007208002697ff9508038123980001e5abd7c010e3564f8004215835400041c281c000e1d16800058080391d029a90805421c468006c08023270045f080200802531000970805a119d1400400fd5cc0054,
  0x800d55003958807c07992001020801163046d1c80ce08002e31251808016080089b03753c800208007eb0054d0806a02514c0042080671900442880560805a110058ac800c01bf4c004608020b100b44880080c659800460d6e0c00080800b1b2d932c80520806f9b0019c8805c24fa6001f253636c006c0957440360042f4c02b207b440018c08052730039e8801608005c9007cec8012138a38002001ce08001608028c1004734801e1d2410002408ebd270000188078100004f459468802415d2300024080534500070880840800a6f116e2080240a65a800200827d7f0000c88034975750002a0800b0334e3b48030c4e9b4002008065b9008e34801e2203c0009c08032e9000c58837e08002a1065a34805430dda4005a57551000400277b0005a085440100033c802008005030b3b2480220803071000c4880660813feb000ce4811c02af340172,
  0x116e34002e0800257080028105e74100682cba90001c080044f433608806e1553e40034080336b08cbd480560c9d88005a20551c0018087f3db00016c803008002a50b05e48024080bc23000134800a08000c101747880747b8140003604fb4c02f80823a31000bac804a0836aaf0002908012418ffc001208717a3000038804208048cd0053bc814a0801307003290811808000e5080040903bac100260861483000214800a080037108005e700ab6100bc08aed5b0000288046080157f09ac2c8206162a9000ac08191170017e881ac0bd460002a29a0f4000c50950c001e0619a8000a0bc2ec002008140fb0038fc80280f77dc0030080246b000e648060222174001e031c98005408039dd02b83080260510a4006c201d24009632830000340800a7f46345880e40841af1000330828e2d17640278023ef402b008007c90d57a4800c08016f7000c9c801408ea840006,
  0x32730800280806697013578809c2e170000b03f12e0002a08011d7019dcc803008033d300105483400800a390814bc817a08005ab0800755004d59005086d7d800221d346c028a5dde80001c5573e80048080038b08008f50050b900540800d0000208055ed014f8c803c080508302ef54806c082149700013c802e1b45600042631cbc02101adec4002c080065500667c8052081ec5f0000c080120da5a4000cba1f5c001a08003a1005690804e080f9fd000acc807e3379d8009008005293a1648801641abf400320801e0700ef388036055e9400460806e150032108008081bacf000200801003a86000960cb6640050081f73300007480060819303000128804608039eb0211a4807807db5c00c802eba4012a55f7e8028209a55a300000c819e080042d00d99881a408009a90425a080ec22b268001e08007ed01c84c802e0807295000870803608000478ef6148014,
  0x241fa4001e1ad888005402b560001e02f46c010e90f6a800f208322402b240ce8001dad0681401e408ee1d100006c80060800101025ae8801e0800239080035b0374650054079224005c024c04006008d942d0000648094083456d00009c8006080332f001a888018035bc8000c08001df08006b900b5e10014032b18003c0800c4106e780800c08008bd0a4b88802e1ea494003237634800a20807d770001cc800a04be1000300b4e7000241631280026080dfb50002fc82f80806ae700900c8138660f2403aa064b0800be0ab123d00000c817a08020690e37d880442273f0002401f8e800223e60c40042028920003003d8c0008008030b904c04080360811e6f001214802230f150000c08c372d000078804a0801565003e8c8006080062f002828801e0800a9f0306ec803c022bdc001e08c58010000288022080941300081c800e,
  0x9ead5c00180807225000b4c802406939c004a2927b000a2059c44014e080300100a710808c048248049c08014210224a0812c0800d1f009558816208006470263348026bd611800ae081afa500019c802204fb4800420c0c0c008a354f00003c019ff80008151f580018022988000620993c0016ac2b7000120801bef003ad48062071a280016223134003e052180003408aecc5000018804460e9f00006087394002208008c30de3c080320800d8503688480ee16710001e0080013308002e300ec41002c0802c6900f9088072030f1c066062c35c000c080652f001bec80340804297001b2480ba080276d008d90800e080144d0050fc801201fa3000100800e6b009f30802c1969b8006a9f717c005a08045ef009f90803808124130015208018080019108f870802208051250015e4804208137e1002268805408000e3015f00807e,
  0x850d910000a4802e080d8910025688036660dbc000608718000500627e000040800e95012ca8803e0543dc01180800dc901d6ac80560856a0d00028080363abbec001c0806947000bdc800608031190047d0802a1400dc00320808ac70025a8802a081649b0002d480e2080026901ec0080aa080006d08000fb09d935032a3f33e80070b5984802d22bcd9c001c1487dc000c0ac0f7100000c806c0801dd70d2834805a419bc80012093096700000c800608007c30169f8806e0800065105c14800407f91400506aa22400d86faf840060341a5c001838db84031c6cbf4c00143eef0400de17b108009c0ea4d000a602f1e402120801d890647608060759d60000c0800295080030500729900580800047048cd88026743774000a08001bb0218e880062109240008080aec5000d9c800c03a9fc006c06e33c002e080023b03dfb0805a,
  0x80026908002ef011ec90006c4a4b4003e08764890000d08048028240000a04233c002ca2b684001e08010690013e8802a0822dc3000a64808202b5c000443af0a80088196a5800fe083527500032c81500a393c02ac35116c001e0808d9b010d4880a0080c5470004c880360800c5f00435c804805ca0c004a064868005408168d1001580804c029fe8002a07470c00aa86d940004008015c5025ec080060800d8d017b748014097d74001c2ddf1400560807759001bb880d808003b301af68801c08001912250c0808408000ef02c088809693c5c400980881e3b00002c804c13a37c007e2570b8003c1c8570078e08047c3001b34805e08272c50000d8800815a2e800780374d8001e08187ed00017c803608003970d5790802e059754000e080229f0176a880420800dff01e9748004080526d000c8480060801b6b1c1c40806803c650004e,
  0x8001b7168b8080ca080080f004b6c8090080312100090c806608000a760630080800472000010115320002c01c2e8000603f97c002e06522000901da00000420801085000f3c835408384400268555480004080058177b980802c08107ab0038d8808808001eb00943882a202352403a6084219d000408807e080013306d6bc800216afa800163d7334005008008ad003434800c502d6c007208002590800823007ac10016081e0f7001374800e08022910014f88004080006b13d610c00e0800a13003e3c801e04a7280042080577700ebf480065d92680072080b5a300030480b40238b4006a080334100067880541fb24001e0080024105130080c00800035182b80805c080df0900021880c054561800363caaec006002dfec01f20806ee900167882f808c56b3000048800808000432d2b48804636b3340032681ed800760822d11000504801e3bf7600024,
  0x80016700e8bc800c09ccdb300000c803c0801b4f02109c800c07f824009008649850000cc801a080732b019408801c73e270001e050634004801a1fc006c082b31b000054834e084b5e900003082180876200010080020900d5c08002420a6c002e0800049068ee0803205a6c400ca36940800321ba1fc001e08000d34637c88048548d6800d03ad1a8009602da8c02b21a5d88002c4c12d00024588428000a089b19d00003c805008010a300d87c80360800b1b2a3f3880280800a9902173880080808ba900f2c8800a01db2c00020800eb95cb6f0809c0800e7d2df84880400a9458005608006070e8c4c80720800869018158809455c3e003022e2f7c019803997c003408245ff000144803c080038f00acec80f80804b4900463c814a0a9808013e9df984007c145df400140800e4b0384ac800a08001cd0800347011c290030070008005c,
  0x80773501359c809e0803383038a58805408021950016a080460805d0b00c21c80d2084630010e04209c005c0801337007acc804e0800a75109340820a08019ed10568c809cc72964000a1912200014034238003c01b94000760800bf57476e480c00dd3c400140265ac01da08088d30061d88064080061703645080240822aa7000078801e0802d1f007e54803e04697000701d3310003c080092f6fa78880380738e800a00800aa900e6288230080250709f6c8800a08006c50b087480120804eb50014d080901225b000060449c400540808ee7000bac809e08001df281180801208008ef5a617c804c01b0b40194ba5d5c01aa452e5802161a9644004008002c5006534809e080017f3053e0800c08087470003b8807008001cf01c6c8801e0c6aa4002603e7e0000c08021590007488010086bd890000788036080eb61000cfc802c0b80fc0064037d7c000c,
  0xedbd8017a080035914ba8c80820809fc70001808038093c79b0000108034080089b0551b88102174ad4000c01f194001e37893001100c5ef0002a149c840012084acff0000e880280802e6f007d588038432c98000a0800dd50432fc805a08076df0029d0802a088190500003c800c04ad5400668da81800a40801faf0d1cf0811808000c108000e310f081001e453b94000e104518002808324370000a880501404080016088fb7b000024815c08000e5080040f05220d0026877a080094020ca00014069d78001608012df001b6c803c080115908352c82349147fc046e4882b0000e0c6a54000c0801d3900b7448006080a3f1002ad0804802c500001c08002870206e8800e4475bc0024080033d097b9480720d8880019e31f9e4015408003010aa5bc80e608065570002908022082224000612ee80000e0800277080028d01e705008e0800b9b0367f88042,
  0x165c00001e09d114300000c80660b11680026080161500347c801208003a900dc78807061f4e80014080456100e980801e180224004e960d48000408006550025208012089bbc000c100009d03c41480240800b1568aa748012080004f040d28807208011ab04d3f4805a088ef6d00012080241ef3a8005c0800dcd03c0a0808416ea7801660808ddf002a6c800e03ae5000ae040eec02b80805639000de4818a2650b0001a0e9dd40058080444b0005f4802a0b398800a809c2b801be1995f4000a0802bbd00db4880aa09b3c4f00001c800c080a6ff00044c80700800d8776586480d801fc1400960264f0004202f934005001fb74002408008a5002a1c802808052970005dc800e05d298001208318e50002cc81060806f1f018e8880c208092870058dc801002cab401524edc0001b08121a0001008071db00348080144c2f980270,
  0x80116f0010fc801e1000025338348814855d868000c45657000127d10cc000c28e66c001213eed00002092842b000034801e08004a30dd650802a08048e500bb84803c3d34cc000a022a700042082bcfd00030c807a08291130000e8802a08b70ad00004c807808318c021c0800ddb00a18c846e0802f4d04b860809a01973401e2082341700044880580858d8005c0804c330005c0801002562000780375f0006e080028d006824800408032ed0055d4802408d93c00180823af100027c807e08001c908002dd037849003e01fad400a6ae4dd0006808039fb001c40804e0817ffb0002e4818a8f2a700068abb5c000181f3370003408097b10050888080081c8d9001078802401d120000a080540d001074803c080580f002c1c80ce082da810002388388556c0803080810975000e78802808004810fb4d8802c03fb900028028da00014078158007c,
  0x8012bf394ad08054038958004418b9600034080049302eb18802408009f5005010801808000896ef8808048082956700009080c608003fd017eec8048108504001808003736e637c8068080139f000c74814a0800851013e40805202271c010e048d8000e031054001ea0855c3d00005484da0801871004128804e2308ec0086080151f014c50808412c59800100800be90016088008080011b080013301ad69003408000c71eb4f08078100001d08000471e0001003e2603ec001602473800240801e4901c890800e08049ab0003bc8004082132b0002048002273058005a080215f007e2c801e08cd38d000028801e1461bc00de08004e10614008046081aef10001d4849e0e002800e6153b5c0010080febd000294802c080033504601c8036080f5510004e880785d6bd800462c4aa401e008003b3040cd4826c033f9400221127d00038358c40000c085f06b000028801806b7980012,
  0x80137b0a53a480601bc8e403b40d027c00a0269cdc005c7d97f40018080472900106c8010082b1ad0000b4806c08db04002a080008b08000fb0cf8a10062356b7c0072cb2918009c08074e7000b8081560802c6900125c80400800761016f148044039a04002e080dd17002cd08068080017fb306e0801202a4f4008e8ca66000425dae5400660e8ad000180ce3a000aa080954b00b5b48024311ce400ee081399f000be88024041d60006e080262901eaac80e4086a63900005c811401b9ac02ee0800bf53adc088010235c680012082e72300009c803c0dc25400b60800fb315fad0801244680400780800d69384c8c81d40ffd3400580800edb002eec803cb54f3400ae080b45b0002708012080013315f324801408013ff00ac1c805a0800c950bced0805265d3cc002a157068006808046a9000ba8802808713e90000a8806008065ad012e288054,
  0x8002e707e858801e08005db01500c80180800773057aec803608197870018f0803c08158050000d8808a08307c00360815ef90000a8801858756802fc0800821002570802808013ff01b5408042080150513d874802a082a343000078805a08001e70137f480021b4210000c99887800420800067080041903df7d00c6082f641000068801808029f300df288082080011504b174801208021b50022b08050081b3430019f0803c08002e3080036d01fdd90036080d643000ae4804c0800665155d2481022cda50045c08005fb64baf88024080016f1acbb080442e54a800f4051ba00020080033b08003e5009761004c1da1c80318080031d080041b01bc49001e081731b00057c802044aae4002402fd14000c64330c000643061000180803c89000e00802e080019900e5bc80780800853001b0c8002023f5000541ad728000606a4b4003cb76e0c00403e72c4001a6c8590004808106eb001840806a171d2c0038,
  0x80aa800060347c4005c03a5bc00d005bd4c04745b467c000c11730c000c08013f90f000c80620809fc10079d8802a0800f070ab3bc80ae01c35800d8080c99700146880607c57b8004008b9c8002c053080000c250b9800220d506c00120800443039c00803e080170902e18c807c080010708005c9011515007e07329000364758e4006e0804c8d0004288054080007116fe208034081370b000468802c0821ae50008e080ac02d0780018080075508e578801408029a1061b1080ea29fd44009003c12400b40800df300d54c806c08054e90020bc80de19364000ac080241900a9f8805a08004fd15860480326650b00036a380740060089665b00002c805e02cfb80092032b9c022e04bb4801fe0801e6d05ea4481140843f40010080ba0d003b64809c1658640002300f38001c387b10000c08090950039d88048,
  0x8004c70031288046069d4400560eeed00040080003db21370800e8424a4006415c33c000e080006d08001af090bb10042080033b0f83e48084020b0c006c51bd7c002a1db258009a052554001a138850009007103000100e5a10006c080024b08d9a8802a2980ec004ea607b8007a080856f01219c800a100002b1a8380813856fbb000a80800a1f05ba40803c080020b1c234884b20803ec90017b481ae08000b508004cf01828900300802065000ca88054453780000e08000c701633480fa0803d3f0073b080140801d39003388804008043a503bbf8801a02f9fc0010080188f00c0b4804208007cf003b10801408023d5004448804e080037702551480220e35c8000808042dd000578802807e798005a080013303c834800e02027800180b79280018478f7800841235f0002e375a8c005c080141b0fe3fc80fa080b7d1000408801e302d3c002a,
  0x273fc005a08017ff008cb88024085e3970000f0801257084c003e082bfa90001908046022d94000207a60000c6080042504d65c802a08048cd000c2080a609b130d00000c806092f4240012081c9c70001b0804208052eb00d02c80d4080392f02f7748070080faed00036c804e08004431902a880c8080aa150001b88028080e7f100106880660804193002304801e080028710f6e0804e1865dc0210080139100b5bc84620812e47002b20800e0f9ae4001208d1a000240801e4914fba88006080e2ff00226c810c060da4013e6e8638000201f67c001e08004552caf68804c0825bf5000060802008040bd007ee0802208b0a1700006c804a9f36b800340800acf09e8e0813e07db8c002a0800517297ed080121a8c8c00183de09c008c0256dc0058019b540008201824010e2bc3180144036d4000124d1034055c086326b0000cc80260800c890a89588018,
  0x800a75c51fd0803a284454001a117a480004080046924f48080060248f4003c0f5ed40042387168003608199d5000234810419516c003c0d8344000408003474f578c8032082093f0000e08070199d4001ee07b56c017202e08000fc100000d91bc4880c60805b3d00042c803c080187100555c805c2f524c00180a35ec004c08047e1009dbc801208002837f43a0800208009a988183c806c08099290029e4800a1199700024172458001e081095d0013d4800e3ad83000660800ffb05698c802a08024cb0011b0803a08007ed10af7c80d408062dd001c1c80886321cc00f0a1202c02a20800083080010f047ce1038a08005650a23d480c00800f31019b2c800c43ea6c0078077944002e08030df003be88060082c5630000a8803c1ce27000a405274800182c0f9800300807d450002f8805e0800e9b32a804801e0aa220000e0791cc004c,
  0x499c840004080a4cb000324801e080065500a09880783b6d78005408066cd000450800605ec740032080122b15d7808040037200007e09c354006e080035b02490880d608014592757fc83a408007cd3da50c80460800949105fd8805009da9670000088024080006d08003a90bb941003c08009f701c138802808002950061f8803c10428000183d2d5001da177edc025e0b9a600032080bf0b0099a4800423dc54000c08012af002c4c80bc0c80bd1000004802404e164001008004d50072248072308da800080539d8005a0c3994002a50ab8000421f840c006452a10c008a080015d5b4a60801432fdb8000c080002b08000610882210022081654700072c8086080a7570033d080dea39abc03d642a3f8006e091ff4b00002c808e33345000060805803004254804a1ea07000d61f2b940098048724004ebf71a8016c08c9400188,
  0x8002dd23c08480180801d7500235c8024080044900a5f480040807207014814807a483d48003c080887b000a008016085752d00009c80440b9884009016ee9c00220c0d98000e01edcc003c0fbb0c0016080015b124db880560800ab5174a6c800c0802e37000a0c80580332ac002605fa88001696f744006e080059f01072080722d1a4403780804b130012f4838a0800955008ee880cc08005ad01af6080b40800409490328807e024ac4007c0e7fe4004e08005fb00ddb8802a61b834002a0800b5d036540802408011d701a3888014080201b016990802ad6131400160800bcb0118b0809223f7940016080059901470080080dfd90004008007130392d08018035c40003c068388003c0801e4f001230800208038c9000884802802045400c6088f905000030800ca8a4580014080258d03ba1082be08020690450a4807608001c922210880bc09bbba90000108042,
  0x80006108003cb0ba055002608002810097a88066082bd290001f48004505d4c001808ec5c000ca7763c0050080aefd00698c80f008050c9000334801e0800125458d5082521642b401721d16a800b40800047080004f04e421001227329400303dcd7c0048145a340078c39744002a08005d1594648806e080bc33004b7c800a080059f016308813208016550091148098080609d000cd48190175ca4002608000bf0e5588802801a298006e26f2b400660800fd3100fa081aa0800c5f00121480040800b653fca5c800203b30000061762cc0016080928d006768800808a543f000028803410000c5368430801208002a500567c808c6521ec00ea66eb40000a08093d7005e44807808005c9002d6c80900b646c0162040c3806aa08a2d40016083e25d00052880180c1b1800420aab2c0002030d60004c08000e90800359022669005a0800d7926b914801a0513a0005a,
  0x2831bc0022080160f002010801a08001f3091ae48070080044301467c80023ac73800100cbbc800b4080b33f001a10807e080c3bf0010d48012080e77f0056d0805c080014b00c51880227c809c010e1e3af800b6053854000a11e06800b608008a50e5cc480240800133016324807c081cfbd00008480b081f55400cc14a94401ec080ac3700022c807c02f64c0068080028101040c80280456e4006001e08400180e6394000208013d904c430809a0dccec003e080017f02698080120801c2d005aec805e08dcea9000060804e08000f101188c8116058d7803222800003743efc800c2db3f4006690f57000440ab41802140819000050080039708004ff0095e1001c475f98002a080226700df2c8014082a9bf00007c81841e85a4026008461d700035c802a080002929b730804c025128001a01d1a4000a0800293006c90800e9f51c40070,
  0x7899c00de0ab120007a0800a6300227c80b4039c2c00c40ba144004e080013d117c608042058d1c002608005db004cd081b608002efac46bc87c879972c0006080060d096568801002cc58003808a81f3000028804005b218002605296c001c0500dc001808003a100912c808a04a310000808024f7001360802808023f311ad50800808002cf00ec80800408155dd0013088012098ea40054035c1c00540879b4000c01a07c0012080427d00ac3880369fafa40056092330000c080007102e748800c989d800028080c07d0003f080200b6290010c080e525000138808a08a899700003c80c008004c7003e0481320c8e200132090b14500002480aa06d5280040080078b4481e88020514d48017e080114702fed4857e0e48500004617a18000826cd98000c080d0e7001b40804262300c00280800463005d54808c,
  0x80035900858c80e6080041b080042500f5f90022080010108002ef0424a500080435bc001608038210005e880262040f400b808029110019d4804e05d54000e60806421000f9481aa52fba004140d997801b0080170f0cae38801e5f155c002e0808509000780801808fd009000030803022bf30000608051a10033b4802a08003a13475b0804e42eae4001e0c790800200800fef0844b880ca0813dbf000b6480c002d204001e01f758003801ed48006c0811bfd000ca08004277848001408198950000b08016080089b00207c80060800ffd05467880de080229f0119c4800641de100024080bd9500337880241e096000300804513000e408018080184d032f108012b20aac000e09bdb000b80804dd700252080a20803bb900675c806e25954000640800e090079688014042c700004080078d02e368803c2a6270002608403c70000ec8016911f58000e0803dc102b8bc8070,
  0x80218500301c80ee084a6cf00004882046418e0003c080014b5bad78800c0800af3005eb0803e4857a400101355dc00146fea34002a0897f1f00002880360802b3f002af480240803f7d00053c8076172c68003c08024fb00fea0803c1c7448023a01c08c02b20fd350003e080016f0194748004088d94000e095a7000e20d338c004208000e301a56880021c3f1c002a3d98d0003c080011b119548801004477800440f13d0005e083643d0000fc801408009ef015adc8006276980004c13ea0800500812dd3000658806004af3800360800e0904c04c801e0bed60003a160eb402f60823927000c8081bc027fc8001208000b5032d44801e080fd85000698803009378fd00002882c410714000060290740058080b7d3000ccc80482bca3400120b8ad0000608004ff7b41c480920813537001de0800a080020b0106d48054,
  0x8033350025e0818c08002e3020d4881aa027b64000e0578980036080123703c574800c207664004e082facd00009880e80800065080043f036c19017a080253d034d94803c08291d90006fc802c08016c30f0af4804e08003fb701f4880de080042d01ba3c802408023030c4b6480160800ce500ade8804401ffd000040813a41001d58806236f4fc000a08002f9006bd0802c0258e800040800a931ed530801a01b7dc003c037f9c00185f8f7c018a0800f950d82a080140804a8f008a58802a080555b01daac81200697f402b8061484008208000fb024a50803e19a8fc0004080015d0171cc80ae357990003601ff74014c080122909c77c81b41aa1440018555d440038066224001e08004c7082e8880185fe3280004701f10010808005ab0450c080480801ae3069150802c0803b2103ff08814e0bc52c016a0800713005f688024080313900fbe08016080023b01f1c48098,
  0x8000b3cc4a28802408009f70113a0801408016e5002af880360809d9f001a8c800604e5c0004608003f50041dc8018080119b02c81480060a11a8005a0800647155acc800c08009fd0027e480025b1a680040045888001408052c3037d00803408000170800529190ed9000e0803509000674801808007130330d48550080035504ce5480200800dcd1e7274807c1a2d4c00121904d0004221876c00182faedc001e08008dd4a3460800c480b88003c08017271e5b5080805a9c100016024a14003c08001f333ce7c80125ee6a800325cb244002a02a2f001aa73486c028e080015111c8a08036b5eff4001608b4599000078800c15ba90005008000d3534b50800a907c2c005a0800eed1414f8800c08170710018f0808a08001370112d4807e080121d0011a0801e0872ac00060798180050081c8bf00068880180227d8006408004c1009840804a07495c0286,
  0x63b5d400ba0812947000fd8806808020330043d8800408004490b1c30802a08004d5011b2c805607a5300036a3a6e4007e219a5800c0081764b0000b88148080038b0ae0d8817c9e3a40032808016c301e99080fe08392c0046082351b00022880020811be700041c808853936400b60731a8000c08394e10001d0803a0800083080019104203d00f008120f50005ac801a080137b3704a880dc080434f001dd0802a03eea400087fec9400221518a80012080160f204b1c80120800463003ea08024080b43d008ad880240800653364a70801208012d101a6c4804a08006f70247d8804226ecfc00ca0aa640000e049b14009c08022870009748684044c0c0270080346902d544807008000ad04ec5480300800295819054801a198670006a080085d6819cc803c080044900b934801206e9a00006080467b007df4800c080009708000b506e2bd00a807d70c0014080863f00181c8016080153d02ee788018,
  0x8035ef056098800629fd94004c087e1c003601a6e8004a138f4c002a0735d000420800c730ad3a480f43e97b4002c080041b1d65ac803608013af01418082da080183500a5fc80320801537003208842c08759d700005081689982c0003c3aeb98001c0a13d0007e0a26b400084e3b9c00640a2054000c0808ce300072c80302ea15400320801421008860802a0803109003374800a08029650021d8800e577064002e0802da103810080380800175078eb0809436f1080140b01818007c162750006c080480b022f38803001d9b800d2784e6c00fe8628b8025608009e300ede4808a6057a80354081918d0000f0800e20c864004e080115f007b3880060c7bb23000004801e9b2ed0002a033f7c009a91f09800921aa694006c25301c00d65a138000082f099000160800f6b0ba7ec8024,
  0x8001f318509480242ac8ac0038080116902cd3480102d747c0198080032b48d3148176081e0cb000158809408002a50559b0806e08005d500f53c83bab57120027c0801d9f04797880ea0801b4100083c800a02c70000264c243c00240802ea5006d9480220803455014dd8805a4683e4001e080327b0024a8800c08003d10800577008221002408003732432b8800c15a5c0005610ac4400224e8d90001a08191b9000194800405d924003808090c5003974800c0803d7900cd3c80f008fd2c0028a163640008080568d00956c808208007133631f880aa081c5290000a4808e328cc8005c0795a000d8026a5001ba080017f21e88c83de080221b002940802a0808609002fc482b2022d28005a08025f9001584807a0800751024ee08018083f0fb0000b080240805f5d00071880120809575004ba4801008062ff00ebd48032a51fc00024080016f088fa88004043890006e0802a89000e5c8036,
  0x803a15070054804608000c7640ad08036080527300036c80380803acd00692c80048f168400660807859006360806608000834bfb648042090fb91000030811c08155f30008c88066092aa2300001c80460800517015a8082400b400000200803229049c40806a592df4025a0800be909d058808202cd6c000c0c9e9400080809ff500085c803a08013df003af8807208004b12d764480385302cc008e08006cd039918815801ca6800043fddd0003c080001f1770d8801a9337cc00720828f610001a0807c0622980026280dfc0234042944033a080020b0e9340801ec0d8fc00680801df9006f3480b808173d7001434800e080051105873880a817db08016003ca9800c81ecc58002a080364d000fc4807e07b278005208064c101d10c803808008330e138c800c041dd400ac080f8f90006b480260803bd1002f08800c081bd9d000c70802e175614000c1f1d3c0048,
  0x8000e9031128800c1544d0004e08a957300003c815e084f59d000398814408025ab004750802e43d49c00680fe37401f008001190a4ed4821e080b4c700104880fa0802173000fe481dc0bd17c00be0315c0006e059c7400640808c0b0047ac8018050c7c002604b82000301da34000280813589001b908018080340f0117c08026080392500062c808401f40c001218251800161a7b1c0074080042d16a87c80520801a2f05cfd08012026ff4003c41a7d40006080f781001578809208218390001cc80160b25d80008101be8007009cfe110000188024080062f8ad920802c08007cf0293a8801e080061720d5ec803a6060a801d602bda4025209effd900000883c622c5a40052080e833000108810208066f50014dc80020814c590002b080280801d09003a80807a080188502d674800481371400244f51d4001e0801b83000c00800e080036d00443c8024,
  0x800f9500a7e880326ed0f4004e051c2800608762a80018951958002a081cbc500040480ae21b758000a08508c000208727010000a080c009060a90000208048084e9290000708036080a4ad000224800c080011908004fd02dbcd00300801979206384801e0800139029ad0803408005c916cd5880c841dd18001836c998001211ff8c001008000c7690144806e10bcf800b806d2780006081598f00018c800608092750008a08054105c18001408001d327bfb0804808001c1041b40816c0805bf3000c4884d6080292300cf8c83dc080009d0800623024415000801e65c000c0800c5f0e662c80160808d37000330800c0809f370002888042090fdb700003c800e08ae491000068804e0804a8900182c800a3001f8007a0802ed30600148004080d5ef003564802a02bbd800667d3f640002080751f01bd48801008003a1005d488054019860001a2533fc004e04d8d000060815145002704802e,
  0x4bafd40134056c5c002a080072702a21880240800a9f16d38080a008014cb008940801401d368007c08003a1080042d0046e100bc08012533bdaa8800a1159a4004e080009d01fc68805a035a6c000c1e657c004808009f70035048044081e9f5000604803a08001150137a0806e080b07d009f9481aa082e8cd0000b0800a080014b080020b00c9fd002626ed30000c44d0f803e4080020b1f3150818008073210003b0810808162c50001a08016080150b2a626480540801ad50010ec809e08001cf2c8a90804c23f26800840af7d0001206123c001e9949500024080da0b0010c8803021a4b800600800517035f8881ee028934000a080220300127881f20804c4b000d5c800e080009508000e30204590004c61710000c0801645060e28801403c9b0003423a7c8002622f90c00a808045f70009048064080969d003c6c802c08003e5003cec801e080a5e900263080fa94e74403f0080d8a10001a48072,
  0x807b010043bc80182468c400120800175431cb880b604e51401b6107e40014202cff400e608012af00797080720802d4d0037e4802e0800377204690807808011c307e0c08008080fc590020508016080044574c13c8054082c9710000fc809845def403dc0239dc003c08033a1002694804a08018c7008a08804620766c003c4922ac00448ba8e4004008a77400a814e884007a08052b1005be88040228d98007408006ad00ba508150080a0c9000cd0822e53b96c0004080357b01977c80324993e800100801eef000828805c080003b08000df045d31001c0800065080010f51e08900241854f0001e080177702c34c803808004a30106e4804007f4ac002608004eb088dc8800608038d702e2ec800a0807ef7002dd880d41ca6b0047e08004cd178734802626ed3801f0350c5800180e3988003c0800265045d20800e041854000a0800b650018f08026081fbb30010548070,
  0x177408000c8b3d40001208010b101224c80241bd2b40066080007104bac8803c0800347061530802a05357400081de8040016080011501548080120905f2500003c805008049d3001b9480760801a93014f708006080cc2b003024804e080fbc5000af8800c3644700006080040f473cf48036080060701c2d8801a02deec011a09ad900042020a34004cc655a4001e080045510054880240258f0002c08003136d02288022091e23d000024805a0e28c0002a08030cb031d9481a60828cbb0000e0808e053964010a04c3100108d10860016c0ea5280090300bb80030081591300016880180801537003b2880e002c608000a049e9c00200805ced0015f4801c08002950da40c80de03d590017601dc8c00ead710d0002a0870a8300017c811843c95c01766e4e60001c08010f33a867880200a820800ae08031670047148070,
  0x1d47ac001c08039230025ec8066247f38000808013df16b388805208007b5003d14804e0d1bf80032081d5910001348034080562f00336c801e080008b077ac0806e077d2c003066a4740240080914500088c81f608006650512e8802a089ffe9000024801a0800409b20190805e082541500050482641e9dd4034208009490abe58801408ee6fd000020807820a590000ad326cc002a080017500f7f8802a5d52ec0008080035500cf1c801c1bb61c0014540854000a086b0f5000030802403e4d80014080013da7be4080243a1e48005472c530001e082fb8100070c805408ad14f00003480702d3bc4003201fa18000a0802159001dc480441bb134002a4695880054233350007e865b6400180b0164018c08011c32eb5e480a208511510000b8807803632800de080975d000d6483d23f14f8001608004a900f7a48320080744100136c803a,
  0x19e98002402e6d00058043f2000500733000006088e0610000a4801803194c000a75d6b0003e080008b08001bb05623500c63ad85801180800175080036d00b4a902f408c50cf00003082d65bf5cc000e2d5e280036080002b08003d70a11dd001008207df000084802c080014b01dc44800a02f5500014022838001802a9c800780834687000068803c035050007e08060110007c48006d5fa880058084cf2b000048801208000e902c9ac800e1e8978007e08004a92779b4802808001c10157d4802065b63c002e7a07f0001471eee8000c2dea1000540ade30f000008806c08003372686f0806c04d69803960546c401e008019db00326c800408076df000ffc80d8816f84024660cb880140099f98000408000a39032a080260832b0300004c802e0be9c8001808003f503d308806e08042e300484c800a080dc5100172880200d4e28001e,
  0x80094322c82c80b2080019902c538816a08c078500001c812a046500005a0800841007c74802c12ee0c005a2eeec000a008000ef028e008014080a295000298824c0885d2f000040847a0801d5300086c806608001cd2960808028080028700f0f0800c082a725000738803c0871d9b000060802a273f3c0036532f20000c08004b1005f2880180800d2d004f98800e05cb9c00340807a9f005c9482ca0800a13010c8080543f9438003c080169701ea20802001ee6000300800137080038b024ec1000a3b778c0086080691700056080c60d90e40064080015b051edc813803e994006008000b30800259060f85000e08006cd52510080a27c167400120800b89004c58806c0800043122b40801e76990400480f9a0c000c08370f9000224804c08445c100003c8014988bf40030081949f0002a4805e080020b00f600819808000c516afd08002087d2450000a4800a08154b70010c8804402f350005a53f41c0072,
  0x8dde1500002480e629f5c000060807e2900f5cc804608001912ff68880080804337005378804851f3c8002e31dd3c01040802fb3024374801e080bf390001b8803c080568f001db0803c0746a8002a0804165024a24803a0a9830001e384ec4001e02e068005c01df80001c08061e1000348800208085a5006cf4800a7e4d10001a65fc3c005a08420d900005880601b3bc801e608051970006a484e408002410688d480609502d4001898c0dc00e643970800460822ae10004bc80f60800f2903c6c0800608057af00050480540802e33061f5c802a06d218000c1652a0000619bf240014034ce40028080085f00690c802c0264ec0012cfd5a000580800b150dd550c0b00cc3b0000a1b7a1c000808049e1026b6c800c0800a8108d5e4804208002934713508028041280000ed2bcbc001808016f70ad2c480041a583c0050,
  0x80e5250004c480400802aeb047e5c800ed288700064106608000e08270e900016c803408004c720615480300980d5b000024801e0825ebf000138805a085661b000204800608002dd007398805c296530004e08006d93cb6b48064081c66900014481740801b55006dec85dc01d0c4009008111a3001a4c801a08a83a70000c8804e080097100dfb4801e2dcec0005e080116300332480060803e41001758803608007ed01284c803c08479d100009c80507d7ed400888620bc016208001394481a080500801da5010a80800a1c338c001a0882603000058801808011a723fdf880660801c73012644805a2f05780006d78fac011a08039af001738804218d5a400340816ebf00021c8014ab2354061005c4e4000c35a3e4001459dbb40024aabedc001208156a9000218800a092e68300000c80668359c800080d19c8002a097324005e304128005a133efc0054,
  0xd48d401aa10000e93c1908852e0d4244000808139bd00055c8042049ca800100be6c80014083d471000080800a080249b00c92480620803fd3000a488034080014b02bbc0800e042f44004215aa6000420444bc000a265ae8001eb537f4000c02627400740808be1000254802a0929c8003608141ad00016c812a18fa68000c34afa00056080636d000424800c01ce14001c211d9400aa0800b650023f08030080bd8f007b10801e9ba27400240803259005674802408000d361addc823e0809c01003fa8801406ef8006be24525c001208024a1002220800c511698002a14bbb400080802e85000e7480160800c61006708800c05b560004408214a90001a8801008007730028f8802c1b06a0006c08001af154d9880707c0ed8006c082fc09000a50803008006f100b25080060805a1f004374805008ad4c015c799a5c0030,
  0x80026b15c9cc802c08080ad00d79c801c080033502178c800e51922000dc2304a8006834c648000608044fb01783c8018035ca4000c0198ac00eeb705b8002a14bcd40018043d1c001e9c7218001208000c115522c8044085e9400de083fa8b0001008034080ac7f0011e88032080033d00799c800a36996000080800ae5003f10810c080065301f8d882666783d4050828ceb40030082cd8b000a14800808012970146148010080130d02a024801226d648001e080051b00312c80424ba698004892fdd8000c31cb0000200802f83000a40800a17408400380801a2f010d9c80640c060c0012022ef0000e6790b40006028408000608005b305eb5c80188c74b400346be1940026113a8800be2000007bae34c800208006f10237088082080037334470c809613d9b80242019a5c00604f966c001c,
  0x806fcb0008f880040a5060002a08042430177848102080364f003e88806c196b3000a408097c3002f3881a81bdb48019a55340c00d608001cf062508847c080016f080020b05ac81000a08005f300b8748008080245f1090f480a60800aa9008670803888c8e00028080001108000711254310020084281b000250800c0801d3909cfc8806c080bef30003a0801c0801369001158800e02fdac00588d731400244ff0bc011c69406c00ee080005908002233186c1000e080ba2b0007c4800608000ef080010f016199003c08043af001720808e080085f00336c80441000071160f1c803c70e7fc00ae0800199215648807c081b68500009080b408000950800107464599002a03bed400020802861006290805a03b734002e080004708001f703b8e1002a01b954000211184800c00802acd0053a8831c08031ff02c01081ee0805d1900b14c801c0800a7b07e834805a036a08003c0801d5d1669b0806208033b900e61481ba26bf9800a20800fd100b8448144,
  0x5d39500094080010140c2188038109fb8001204df5403a2583010026a498cd4019e019d800054481328001011fce8000608c76c000c020c64001a433760010608000590fd6ec801408017330037dc801e18e4d00016080004708002510a25c50114028d1c00140249d4002a07f760007c0802f6f003a6880060801ae3009b64803043a31c000608004fd3b32508024081768000c033330002408aa01d000018804208002778ddf2c8018080006503723c80ce0700b8004008002efa0a29880140c5e700022080006d04083c809e0e2270019004047000da086488300002c82e89c3be4037608004a90066008038291410008808001c102b980802a0866e53000114800612a4a0000208a3cf300008c80120cad18000a0801ea1000f6c80f20800f6b03ca00800c0dcfd8000c0801d9f03e890801008002e306b6708044,
  0x3e2b5c003c084a13d000434808201e750000e0558a402b84c78c4046c080040f09270c802a0c319800300800137080025902fd79003ec6a004006608166bd000250805e0eb224001a080064d01b2e0807e081ea9d0019b4803408021b3001884802a0801fff0103f880080800a2124afa880881661b8003e080018508001c900e36d00220827f5f00031880120b642400020229a00108081b59f0000d08118080169f01b2a0807e0249540168075fcc003809121c00a8080619d0028f4835e080268f031b7880e4288d50020a074cac00620800a311bfa8880100680580038080148d0ed3c880042674e0000808000c7ac09d0800a0b5344002019eb74003c0365fc005413febc001008017e1011304800612e2b0002a080026b145554809e082e6910006e0801e560f2c0096238f48001804e5680024081403500208080360282040042,
  0x8006ad19c83c801208011f50476288014061630001e126014006019fc9c007e222fb8027a04e9b401280800f5300c0948004096a9c30000248036080047f3ac02080140a373490000088018080006b04d218800a08032d109297c80020e9d70007ca94478006e29ddc4000402805c009c080166f00bae4803e08007790195a080468e083c00120800727033f308018080263f05760080b6080e4eb001994801c0801b2f0028d4817cb3aff400d2080092506c2c0811808020e700fab083d249562401c4080051b0137fc8012080266906d2408078080de0b000230808a04b63400a208000c501b6e880283bd288004408000a305f7a0802a138d3c000411cdcc004e031ab80066080134506c72c802c366ddc00042628e400267512500058080066501f500808608048e5001624806a0e0820011a0801d4b015a2c80360800c5b00138080320c6a2f70000048018,
  0x8018c1008730831208003c703954c810e01f0b000142f61b8001202b7ec00b208001b706e640802c08007271691d88004035be0002c6210b8003001e578002a7f5074000c0a2f8c004e0800595010160802a046ae4004c080050901638c800808014e307bd6c807008040f7001af4803e08065a50083c8802e4ce3e4000208002950816c8800c084c04b0000708058bddda0000e0affac00a6080fd6f002e688212cc3f44031608004a302e158802a0568a40012080cd63002c10801408001a517cc0881ec081548d0008f080d808008c38200c0801808001251d1c7080ac1fcb18000e08004cd0626a480220ddb98003c0811aa1000ea08066080038b021c9c8024080135d000c6c812608a180005a7498a4006239d7480024c73240001e0802ce1006ed4806004745c002808cc8dd000084801e0822e73000378800638304c00a8019fd40480,
  0xd75ec001a15320000240800977001b08807808009f5005a28802a08006a11cbf94812a08064090023a0803008004270234c0818206713c000608000a703d2708004080008b08000e51426f9004408000b508000c7105821004205b0fc003c0812ca3000a0c8034080018d34e0cc80680802267003334800665b120000411d2b8037408012710014b083e8416b20003e021b9c0046080203300070880540811135000c90806008006fb27e9d080141ba0a800160803ec300039c80065db55000180800449baace0804408005db047b588082133d64003e258818002e0826a190008dc804a06e8b8001e095947500002c803c0800b29003bcc801601f2780050080026567610880220312e4003e08e6ae9000028800c04415000960800ffb01cdb48016080125f012be88126080033d0709bc8098080082901e26c802208000d35ec7b8847a03366c0036080208911e69880260805bfd005c2480120f8e58001c,
  0x838fcb000138813828f758030c0800161080029509dad100200819fbb001210800c080d925005128800a080023300e874807808002dd07da9c80440d290401966acce0015e0801813022d54806408004a900af5c8038529ffc000608001c1057b2080220801d7d039d5c806e080032b2dd40080064fb514000c08003cb19750c803452b594000608039b3000ac880300802141065238800208003a900dc64806c08039ef00263c8064080078b0a9e6c8002080048b0c86e080369ecc8c002e080378d030228803c08059f3005fa080984d0750009c10ae4802ac080363505c1a080a610cbfc002461161c00380801f9916b76480cc080047f0356cc81480801db300138c8012080002f1a397082f6081609f0005d480162e051800cc080041900e1608072080296f00b934805a084b2930003188002178f7c000403df14001a027f88001608008590fc534802a0808d79004db8802408000470800049088a4100a8080025fa7b8f0801e,
  0x84ac4700016c803c0815a550000bc800a03b6400110080221b00b62080d0080311901638081d40801df51295588002080f74f000a24801e04ce08016009b4d9f00001882c0538ca8002a080027701186480589f4ac400e610c718008e0389dc00cc15db240092080a6f7000190800c0800265008d98816602277c00260800259008080800a08007db00b5d4801e08000c70a377080ce0800a1f002b6c803a081467b000660801a0800199011a4c81180813cc900059480020802fed001a68801e0801993213464802a9584f8001608a6cc01200894e404760c36d002ec08d0a80026080111500b5f4800c0800b510031548060080162500100c80060eea38001c04185000aa07513c00420803067001268801008059d1000fd8805a0dd33400060c604800320800445049354804018bea400060807825009df880321cc744009a060ed0000808004a990a04080c4,
  0x8227c001608000130800199442201403c080486d00d998805a01be1c001808005b30035f4802008006790123f4801602c328005c082761d00008080460800d4f131ed4802c0800653055f8481fe08000fb052a6087480804627002370809601c56c0006080055122fa588036020a0c0012081c385000d9880722c7534001a08017cb0032f08016080d34b0057fc80020807b8b000700802e0801ecb000f3c80320800cb9014b4080401c95c000081c1d5000820daf7c001408070e500c6a4808e043d88004a409c0c0060066f4c005403cea4007208008c300dd78806a0814c810013bc803808341590000f481021e47c00154023bc8034e0800cbb005124820a08063d900502880f0669f180026080d4a5000524802a1752c80012098164007c080c62300150c8024080521900051c800e0430b8000a0800aa9155f9480080811cdb004c0480180cbf99d0000048082752fd00062,
  0x2e8db0008a0803eef0305348026348d9000542b136800100800833005bc88018080246701de08808001b23800b80808e1500028880e02ea85800fab7849c038a0800841004e6081f859b8f000ce0801d531c1cbc8022080091da975b0805a08026650094ec801802b164008013af9c001e087148b000050804830e5a0002408004c103a798802e26e5fc001a080107b028078800a04fe84009e09e258001608019a91ebf048014080014b06d024800c08654710000c4802a08015b50034b8801c08000fbbdd2008002080644f00079c8090080127d0703cc807e08208c9000160806008007570b572080c6080229d0c2a14848a080144d14898081e20801aff039c048156294a3000060802923002ef48034080083f00360c801208024f7000d9880a22b2f6c000c0e319c002c822f14002a0541f00018080005308001b71e4dc10006080010f011b34800a0803c890005a0802a0c9c240050,
  0x8005d100c588816408006bb29dda080060805f7b025a44802215d1700008081228f0002c0805808000250800133b7cff100c08b3d7001dc4f26b800480800bb900ca58807608049550006b4800607b81000380863f850000a08016080107b17a864805c080264b000d3c80120800397034408840e08004c701ee24800a08017b30adfe880666b6094001a0a869800340800515728940803c0800049080007f1e5989005a08000a708007c30265d5004e0c211800960832ef70000548038445e4c0022236ad8001816d4180044080023b02fda0801808103c3000130802e08022bd00f7bc802c02eb14001e0854a8b000040802444e828041e08020b103d4f4823021746c01ae08013d901da00810421b3180058080085f03613880260803173011ef480940800b65003a14801eb81628000e100007f058e7c80649db3e4003e06e0d80088870ca80032080ae9d00c79c8090031b34003608029870017f88004,
  0x9a44c001a081b5570003a080040806d5d002958803601dd24004e04cef0000c088908003073426800300801b5900af08801a080015b0681ac805e089169d0000488042048cb400a438893c000a08003013b5c98807208003e5080046900a11d0030080136d00f4ec806e080013daef4e8802808065b9001e78800c0800a49004c20805a1208c4006008001bb08004cd00f8f502a008005b33d0c5c80cc08033cb01568483740800cb902554c80360d6b800010080009708001150a43a10018020b50000802c1a0004e080563300a8448066080072700449880b208034810017c4800c0800be901b42c800e089d20009a22182c0002080139f006fb880300822680006d46324021a059118001e080139d27975c8014080424300428c8048083fe0900009480c6085e873000038801c16a2b00030033a50001813980000800803bd701bd0081200804bcb0010c080700800fad1ffc208158092b11700001081e4,
  0x994f81000024805609fa8f70000088046836b74000e08007b53abe90800a080e8e1006b4c803c03c1ec044605d218012c0806f650002e0800c0338a8004c046050005408002650783188056a1c4bc005e116be002e421e15800280800527b485f88006083c9e3000384804e1e64e000ba0b135400e667b0a000185635f0005e082cec000808003c740009c80280808c9f002e2c80a4088b5e300001c801e080259d00db5080185cc7200022080028102cc648008186dac0046080027700ca8080a8822cf0000c080051b0055c880a20801c13000f54804e01e43800da0816b7d0000d480de0ea6c8067e30da0c00d8080038f02264c8028080010db339ac802a0c3ca800080b69fc100000880480800bcb4c76d8803608a66750000bc801c627f84001a0ad6000016c70164006805eb44001c059034001ea02ab0007e,
  0xa91e0800a4090374b00001081f61855ec00aa704b3000ac13762800020800aab0099f480400804efb0271ec8006080014b08003d100e3e900cc080215f005c7081760817141000ae480d21066a003cad6dba400201f9694002405369c00280802b9902592c8018080cf5f0001ec802c081ecf700124480100804dc900204c802408006fb004d948018041a9c0014080397900539c801015c87c000e1a37b0000a080242900b1cc80423560880138080aac9003af880022432ec022008004070e01e4801e156f1801260806943008d24804808139d500024c81524dce88000a08008bf033cb480080800427014bcc814a0801a3f023690807206cb3c00d20801f4b01269880b20835c530002dc805c080092b033dac804012678c00f0080483d00176480600805d17000ccc80140804ac30059a4804e0aff180028024bb800140807e9b0017b0801002ccd000686d6940002e,
  0x3c10c009a0a0b48000e03f0f4002e081c42d000210807eaa631c02c0080fe4b0044b480fa29c940001408004fd002fc8800412b7f00030179490003208074dd0027ec80ac0fa0ec002408001cf034eb480b425cfa4009264b02000400800acf0074a080060683f4002c08087dd0003048048725eac0090aada9c000a08bfb9f00004880a808003c71102f880ec0809f370003508042210544007e0801b73016490801c08017b905c53881d0c7c3a8021c08017b3003c408316020c3400020a11100006037244002258434000720800f2936609c8024080baa1002394801e08002ab43db98805058328800d655467c00e601bdc0000a7730c400484b2cc4002c08e093300004c801808d0dcb00002c800427fe640066037d40008c08014cb0053688006096d8400284a559c00660904800084,
  0xba7080006080326b0080dc80440800ed1369844800a0a7cd000203f0310001808011ef01e4a08004080011913a4d880200800bfb01338880240808e8d00767080d006bcd0001495b6e8002825a8f80002080021d0075bc80b84c0b0c00da031250026a080015d08002e302b19d010208017c90009b8827c01afc0003a662f1c00020af122f000008800a031a7c008a3398a0038608aa6c001203da5000280800ddb025fe0801e0476040066080277f0e78b8804208018df00ca4480546c32c40012087948000608182cf0009cc809608000b5067050800608007092b5f5480240800d8101dc04801e0802cb30834008044080c613000148803614806c00580800d4f0407f4806e080059500f28080040800d550728b8801808006fbcbcb08806e89365c006a08002f90094c8807e080cd5b002814801e080049339a62080500800ab5082dc0807c0e401801a4100007f026b808212,
  0x8105e90001408070080051785f56080660801db700b8bc80687d569c005eb306e80032026f9c0010355ca4001a080c4f7000470808208000ef08001af117805024c4c00d4005a413d00003e1950440028038c6400ae0918780128080183b0009b8851408c929f000060803801a2700034087e7a9000138803808257710001d880480800c6d005ac8803406c8a0003e080298f00196c8060080002b08000fb6c2b05001c0802581005f7c802c186b3c001c08000e503807c808a9c2238006e0800c91007b94808408002a10fef74802a16a95000b405baf8002e062d9c001a087d5930001588022082ffbd00015c801408000f108004e101109d001608000471656c080805b36c000040811aaf000828801203cdd400321af590007208066e3011494865872dac40018050364008a08001d30108d88078080067f41791880360800e8f02240480620802d710226a880b208356b900012c822e,
  0x80201d05a1f8801e084c10f0002c4804e05610000d4b9f0a8006008003a100561880220ba6840024080026b8ca4ec80080a04fc000c40063c0034d59714003008000c563c2ac807a05447800e81c735800e4080034700999081ce0803085029d0c8108039f3c000c080560b00ecf4805a5c4798032a093f6c005408000ad03c114800e2b1f00007208062d70028ac802a0844b130000b8806c0229d0007e03f6bc0046253e1800aa19aa7c00360817f3500009880660800c8362cc8480122baa28002a08011d703fa1c8096080064d0b41a882e80d8ea800700800a8b00f9d88068080188501d608806a08000ad08001cf1a69f5001e080026500f438802a934d94002a080413b016e0080f6080006d0bb56c816abbcf4000642b8fa800500803cc7000a18818c053e40006008008599e8000801c08009a30372d880020817c63000914802e08008e10bc3b88014,
  0x83bd2f0001c880320806c6500fc8c80520801ef70c3ff080140800b0345f08880c6080262705e5dc8034080e01700378c800c080028729e614800c03de0c003008010f1228f2480da080bf8d00a6908666080028d011fd480f6084de550000588054481490000a7b2d9c002a7c8fa8002a080a2a900a404806c05067c0030080f0ad003a2c801439c50c00900fbe24005261cc5000ae08031b104794c800c0806d99006504802003478c002e080006d6fa980800e080387104b9d48016080047f3be9c880307511e8003008005578d2e088020036ab80012797f0c002208006fb5e3830801a160c4c005801f0d4001e080c911003030806008013370020108018080020b0174c0803630cedc0006bf2a280018080582d01c6c8818c0800c2500630080140a42c71000008872c0800d131230808006080671f0016948070080905300276c80420803979022890801a1c237c00045b6554007e,
  0x2ea8b000f2042c040012025b98000a08000c518e304806e080cedd00011880120800d79057554803608ba0a100006880480a3e8802e87d69f8000a08038a7008e2c807e5cfa78001e02c1e4003208013670fe8d8806a0803cb500684c804e4417f800022d9efc0004cb717400780837e05000054804208001eb02aaf8801401a4a00040080006b0517e080a457cde8001808077f9000418801c08008bf001ef0802c01f168001c82eae000560810a6f002c8c84bc08025cd059a74817a080286100f9288028150b88002a069654004e2f57e80024080011b068580806c17bfc80002080028106e59c802e03bf88001e0801741101274800801b7b40082080043f00efe8801e09645e100000c8054043194002a0803f0b00b4c08006027c5400140bedd400360801d4b000b608058080060d1503308008086f7030000a0803c080b7c10057588058,
  0x80d655001cdc80343fa2b4004a080c1c30009e0809a080538f0008f4800c080184d000b7c80361bc6a800922b26f4004008014a102cb5c8078080546d00dd6480680d5ed4003c34fe74002e085c52700003080bc01bed800d832837800e208002e308a8c480060814831000258805c02df8000b28fc33401c4087092d00012484c60e794800aa01a45c004608001994c666880140800a39002900800a08d302d0000548012080217d031368802a233eec00180803bd1039da4807a08c045b00005080341841280024c02b20000211830c008e72c480005c506b4801180814e730003d88074080014b357af08016093c4bf00000c80500374a401782e023c0086080ac39000dd8801c0800bb97b7230806650999401460a2fe4f00000880281ee208000208023bf06a39c8004080191b023acc80780800de5001704800808008a509352c8064067b5403d2,
  0xe8530007802274000260dc5d4002a0254e0005a183d3c002808017271255d480480803f67001794807a080025f08002e7006f0901020e2f9c029a080136906c320802408010bb03c098801c0800185080023b00dce10030080006d0db60080ae03bf940060080004908000891298dd017c08055f3002bac841808097a500225c800e0802737014de08058080622100735080300948957000030801e23ec5c000e82d1f8003c0803a5b0013c080280932da3000030801e0800925019e0c802a0778e0001a0801ca50179bc802a01de2800480800b47001d08803a08003a90086ac805a083c25900042080121c11b4004a1662f8003c29b9d0004003f27001280800b6f0013a081da01d2e401320a1df8002e080027712717c804e0800151117270812608003a1004b24830e6f1ca8013c11247000c8080018d2f3960803c08182a50007a8803408035e705bd40800803bc90007035edd0001a,
  0xd8f894000608023bf0144008054089928001a0817b8700067480820271e000cc0800e3b001818804419a000049207d474000c0800d55003de4800c08282a100040c80420801f85003868803006716800284480f80096080064700336c803c89004c000608002952b8228803c0d4910002c080003d0eae388010080018526acd88074335590004608000b5080010d01692d005a6cb3d0004a0229c400223f88c8002008005ad003d1880540800c5b00b3f08030080018d059cb08010080004712f7b08002976fe40040080103d419874800ec4475000060809a25003244804097a424000e1ceea8003008007130046788016080055104e47486d208023c903ceb8801e020afc00560801445217090803c0808cc50005a8806ca4f8c0001008002d70bf0a08074080267b00452880289d408800240a6c20002c080017f01fad880360c97540006c0bfb00010,
  0x8000e308001f70cc149009cd5340000700827d63000120808a613d34006e0802c93022f10801e080161316720480ae08023f900cfc8842408c35d1000090819e080830b0035948246080115f267f78802a1a775c001a081bcad000100803608008e9610ed481540db7d400140e3ac4002a082b67b0000b080060819ecd001694802ab24630000c0800d87002098801c08001334d60408002080173300ba6480040823f8300009c803e0804429000fc8800c01fa20004e080ece9000ab4805e08002d7a85748803c0252f00030032010010e17b5fc00d40c20b401180800d1300ccb481d69c60b0025e067cdc00820820f570000f0806c5ed35800060801ecb0130bc801a08006a1007238804e06b6e4006008004fd01eb148216080ec1b0033b080d60801ec70019d4803209419490000208058520170006208003ad00739c800a0833fb5000768802a081b1330014dc807815b97c0032063bf00052,
  0xfd3e800a80e4ef8001c080003d08000e3113221001a080c3d10005e480726d52a8004214c5dc0046080059524b478819a080079d0118c4803a0800e5900b0d0804e0806713004bb4800e080f7e70021c8807e1911bc003a080b7d3000228828acef9cc00060801619000b0880188e0178000c05ca8000520207cc00f608013493d08f08020022510009a080273700135c807e265980001408011a5022498806c0807eeb00338081b036e02000221deca4000826aeb4005808000a7031b3c80982994340058083676f00012c80260800dff000fd080de0800f4d4bdd2c8058080615700333c868a08012df0046b080020678440004102a2c00240336cc004a101348007804e0b80016a57bfc00180389f4001e080001108003b965010100443b6d68001e082d2a700029c801c0809a1b000654804443605400de08001f321f5c080fa080c70d000a8c804a,
  0x24158000c27be400058080023904d0d080500840f27000050805208002770e036481b6080033d2be8a0803008000c701f20080660800049042234800e08073850081b88060080048144991880720804e170022e480043a3f8c003e080ffc7003a70808451f9980052080006d2f237482c00804253033154820808dab91000024804a0385a0003a0817f510008ac80fc0968640132080042700a5308056082fccb000194801e08006530028e880420800269009efc800a0dda90002045e69000120801357157f34805a01fe2800160800301091614809c09aafe300000c801e08003fd005aa8800e080017b14aa9c801e01b64000460aaf56f00000c80086c6fec00125c6f000018080025f416170803a02b14c01260800977008d30845002d5d0003808000f174210080580806d2500d830804808024c50009c0807416118800120803209000b0c805a33b600002a049f8400460800065080021d077e21005c,
  0x8819df00005480a405807c020a08075bb0036b0802a32a764003c080dbf700514c801e153fc8008a0800e6b0042f48022246cf0004208009d908e404807a05f03800523d769400720800ffb00a110802c09ac28001eb40be400520f673800ccdaf2800128080155f19a750821a0800445006e1c80307f506c000c01d25c003008004270e25cc801e0801b6b00bfb8806e5530ac00288a19d4002c083297b00055480240ab82400700800101015a448024081a797000a5c8006080836900082880542106c000a2080402b04cd4c800c3ddea40182080061f028ba08130350580007a082c495000494809008001cf08bb0480180826e69000ee480524a37180060bada880054080015d08001851242310036085a06100009c806608002834edd88802608004550eff1480060800c25001c60810e46115c006a0a6ef000ae330cb401b234a4b0000c,
  0x8005bf024cc0802a09636c00020801c1300bfc8802208162df0002648164081104d0014548504081116700149c81ba0677a0002608013f300649480040800ad996d92c8050080f40d000b24800a2f79a8009c03fd200050089d68b00008080e80800b510872d080de08009e303c0cc803208341d50000b080460802ab90c4a34802608002e715f1a8800408001a502b9b080060800043080012517de65000e1d3858004001ef48001408000fb080023b0116e10040080266901f9e0806608000c108002870ed02500445315140016085b265000060819408036cd0044a880d80dd198005a08021a100244c83b208012c1003ed080501739f00040885c90001408009895386e8804208004450349f4812403354c002630ed5000820800e9502d03c800c09c62cd00000c8002080015108002a103be9100300c2050014808308ad00078080c815a270005e082247b00009c805402073c001e080092b001b908054080f709000c78807e08d27c0150,
  0x9f5af700000c81741e6e6400021500b0043008000970ca9b0808c1bd138034808002e30211b8800a080023b068afc809e045908004c080003508000610b0e8100a208005f301c6ec80360810643000cf0801a35c9240034079f44001408002d700ad9c80280808bdb001f44805c5f9914002292d840002a08068c5019014800c08089b90023c4802008004bd00b00c800641a938002a7446dc001602593800e0033b48000a0f2c040006080015b02bab8804e08005278927ac81dc0588bc06f00805c0f000f7480220800a75648c90805408004630158e88092130cdc00400a6ac4001a080aa17001250801808007450047808010080033b0446a0809241162c000a01e558001298d5c40024329cac00380819a4002202bb48005408007612b37a080440822bef000208802a08049d300cf2c800c1f9fac0046080097100402080ba0801edd000e4c8096,
  0x805cc300245c80c00602e4001208a45af00002080100801bd701350080025d87d400de634dc0001e22f094008a08001150427708004080033b0367c8800e085931500013c8010075354000e090933700001080060800af10179ec8030965414000c4f52e400060802eb1097900802a71d484004eb21150000c1794580010115638000e0800d1f0957ec803c08012790066f4804202c8400034068ad80008080273500dad88036083897700040480780808b13000be48048d29d7c036601b97001d41871d800f6080025f01b3a4816c080158f010a1c80122715000054086054b0000488044080260f01f670803aa871f40014035cb4005e3aba98002408e53000540801b2307da188006080648d019adc802608013071cf790800c0806727005438802808027e301b19880360c51240086193310001008008ef013110806e080bdb300022c807c,
  0x2ebbc4001e081caf9000990801a080e02d0003d4800a10c278005c586cf0001e080682d001ce4820a0800b11001760801e08009e301901c8012080a53b007c00806c2a8ac8022e6ddd2c0306356540008808002a109a170800e08019810394c4804e080074b01d1c88192080051501405c803a08000835a4560802a08002c503bab4800c0801271237054805a0803bc3004bc0806c08a3181000018800208025130007f4801c05c0dc001a08005a7080082900387900400804b0b00c3a880320800de73b0fd4801c422214001808004193005dc80a80ebe6c0030080012508001cf021e1d020a046f68003e080a5c1002fec800408003fd007824801a081908b0009d0801808008db011f008214080027701a74881bc0801ce11147e0833c08009590ca0988056080051b4a0864805480f2240010967a6400360801003002d488038080f4450002d88006038cb4004201d8a800660800ef900be1c8024080013d0b0864800485d6dc0014,
  0x800fa105cca880060813f2700014c800a13cf380044075be0001e11fc84006a0f12f000848376d8010810e40800f02615b8039c0801a030019e0805670249c00223d6b3000320541fc000602a7c00072045134001e08006552826a0802a2b58a4001c2cc274006609bb6800a4a5d000002e025ecc005c08002331d7034803008007c94dc1dc8016057420003202e73c00a20801e49004d38822618e00404dc0803217000484801849fe7c0028080094f004044801e080019908f53880200800fd10054c8807e080089b7aeedc801c0803aa5007a7c803c2180c400320800fd900e188800608003e51c7ef480cc04934c00282547cc0092057d3000240807b1d00953880ca080305503b424805a08001370f360080960803fcd0071048008081638b000dac8046082d08f0009d880fe08028d9000acc800a0800443011bf8801e,
  0x84a66300004480f609cb08032e1118c4004a115528007008001af030c78807a207694006009100c032e080769f00b418800808007e10ec6f8809408000078e713080741dbe68007e0802fa509fe0c800c0806f170003ec801626a828002443d280005a081560100029480a808085f9000954802002164c001201d548000c08003012f8000801c13cdb8000209c464000c080028100df1c808e08058f1008df0800608000d302e7ac802c0b9734008a080b8f7000e9880240800af13f3f5083d0080020b63c690808a405fcc0032089128002e0800aed00dd34803e0804bdd00e42080d0080033d051b40823a08022f70ac44c802a080034700df988008080159b008a5880340800a8101a4008044bebc08014e08006110052ec813808003b3bc08ec803808224770002bc800c0bb2d77000004801e081239d000508808a85082c004008063d9000e64804a0807c6900da80803408004490304f88008,
  0x82401f00011480b008635c000a08005810099d8802c080179501465080660c32c7300000480120800283028540803001f3600016090aebb000024805c1252fc007c0aef6c00c20802b3d008e00800a0fdf44005a08002cf52d38880e40808293015f9080f0080047f004290816a080244d002a34802e283da00014080061700a64881a4080445300083081805fc2f0004c0821b4b000af8804a080157d00e284804208000a3809cc080240802afb0006f880880800107b2ca2880bc147b5000400800f430163b0803c08052eb000fd8800c083d50d000060809008318010009c0800c080107300e53880f8080016700daf8805e08001bb50dc2480d408002ef00f2cc812a17328001be080098500197c81ea080024ba1b050806808019ed00106080d01028400048080025f020250803e080871f000c148010080009502bfd4801208c5621000090805608009fd0026cc802408000fb02e61c80480809c2b001ae480ac01f41c00360fd608001a,
  0x8002a5383400801a0795dc00240800fd10387d48022080195b0a3ec08006080161b0042cc802002b9b400280805a7f00941480200d77ac000a080022308008c3006751013a11e124001e01f1200654282b78005e080c829006e7c80082e01e4000a080246b001608803208077cf000dfc801c17c03400b6080025f08cb908078080fe7b0037a08096a0201c0126080057774b0b8800406daa000604aaae0001204992c000660f150000202ce0c000a1502e80048080052fd6da18801272be74006c640a34000c08062ad000e4c803c080002b08002951fc7dd0044330fc400100807b37011dcc809ead5088022257091402d45c16cc00840f06fc000608000830219a8800c39c180011008155dd000160800401ad48000c08016930bd9c080180802acd00165080ea07cb24002c080357b005aa48064080004f09267c811608081df0068b081ba,
  0x802c9f00286880120ba23400661859b800ce08004070056e480063c5fc0000a080ad5f0004d4801e08425d50001508068080025744956080065e7f9c0024080038f017ad48018080d321001684810c171ffc0024d7025c011a08000bf1698d8800e080a65d00016c806c77218400c495864403b008001cd01321c82bc8af0e4011608003a101542880040801a0512dc80801806c5d0009c0589c80056080017b0a373c80a208058ff00f238804808013eb005828803c0812afd003e60801c097f09b00001880260800bf50557bc80300850c290003a4803c08005150985b4803c1b44a4000a0c2238001858c278002a08010f10052ec810808d36c00e0080079f71e32480480e279c0042064690005e398874004e148488003e08004271c2d7c804608001af081570803c0cd5a8048c08024d7001560807e080103f46371c8014080be8d00209c803a5deb680024,
  0x800f3108f4248086060d900028a6d340000c0805e57000348818e0800347007744804008004bd007284802a0802e9707b1688038080025708003a901e6b900b4080e5210051e0802a080836900466c814a08046a900de9880660801343020b0480c4080134f0220ec84940800751004bac804608020c30014d0803e07f264004c05e34400860802e3302b4f0803a100002b068f04801e1f4220001e0828b55000324807e66b2980246082a5e7000d5c80080800a7b01328c80060800209017a40804609f7d7100000c80440802f4104543c804e0800f6703d810801638220c009c080bf0b00a7ac816a0800989977bd880580929695000018802c08028c1000df080849b4e3800100800139434b0880140800a2112c500800a075d14007a05aef805800800469011238816a0641fc0094363bac001401bfbc002a0800049080006ddc2981004e0556040048088c2cf0000bc801c0800347022a4c800e0803e1d00e900807c0802089004d888018,
  0x84325300007c869601a9c8005e08003cb0065648006c84330000e12d3e4001c9f8f64005a0acf98001468d380001e08009d9025e64813e461ba8003c3315d00022080017520706c801205b218002a080c1c0054080146b051e1c800c081474f00189c809e0999680034b39f70002a0801a7d0008dc801a080074f0066e880240827b6f0001a080a8080edfb002270802808003d10ebd40801a08083c003403fcb400840817e33000234801e15b160000c080098f00268880240800ae50c378080083186d0002233d32c000c1feef4007829e4f404c41d8bec02980527dc001e0800b9b07b4b0800e0800a7f00484c801c080281f001554802c08016af001724807c080e2d30075cc801833867c00200803ae50044cc80300205fc0078038c2400b40850de9000034800612cf8800e2080079d00219c80360808dad0003a88006,
  0x15818400f6080371b0276d880560802ee7001bf48024080364d001784813808008210e2b4c801c0801faf0062ac8014080b80f0044d4805a06c7a0005e02c724001a2b97b0004608043930331448032080538300bcc0803a033654023c021afc00fa080042d361320814c517798004e080019101c4bc80041ddad4000e08000ad020cf88040080973900f1c8808c0800529a8c490801c340788000e08003d70275a4801808007d300388c803608010fd01988080243ab48800c408029c3069d50803002c2b0006e1eb09c04bc83002401841f5e34001220000057f701080aa54fc0400048f412c002436e82c00a8047d3c00840801efd00eb14817c0419ec01900bb4040026223970003403eaa800125022cc00182655b400020800647011090805e08000b5025aac803801f954008818fa74002046e19c0048,
  0x36e54007e080100f0020e0801e0804ec1002944801808004a30b536c8046bfc6b80042080004730c3cc80180800a3131ee6480de08025b10066d8815e0810ca9004b3480fa7cf54801940890d3d0000e0840208003d1080040700749d0006083022700019080220800191080026900b2a5001a080008b02d9888048080496d028a1880167a9c7c002c080029500bd6480520800cc76f55e0803c08273ef00034880020834f4001079d6ac0042080004f04bcc0801a08af1ed000064800ca9f7ec0088080364f0010ec8006081681d0016c880720800125028a0480d808015c5139cd481c802c6640062062cb00042080dab300043480e4080259d00354484024b856000360801d7d03eb6c802e080037308006d30095e90054080021d3d37708026080083f006374803c0803a31006284800438964c005a49ce30001a08027b30e2d9c80340837793000084802404f1ac00240801aff013fbc805a0829b15000570800808059170010c080101b7860028e,
  0x800bdd004770800e1e769c00884db55400060440e80014058070002a194c3c0016263f100006080fdb70013ec841a080006708000a7025cb1019808002390064e082900800c2f004f4080300801b7303e320801008000f17404c0800c082166d0000788084786f60009e1976fc001831e3440036080080f0032f880d8080276d0511e8804e11b42c008e08031db009c6080421800011d33d94800e243340001c0800259030498807408325670008e080360952e40006cb7548007c08515ab0002108014080065501f55880ca080ba530021e4804a062fe0021404198800c84278b800a8080281f0197d88160049ae802280e00e800bc0813ddb000370801ea8fbec00280803001002ea480a8080e76b000144803e02b77800963c73b40052051c78002408001510275a080503dc6c0000a354384001e080240500d1d0803e0934939000014800c,
  0x4641c0036a485600002086b7ef0000dc807c0817aa30013a481da08013c3002250820003d8b001900717f0000209f2440042058ee8000440410000de08746c500018c825219926001e6097efc000e080038f7875b8803c0800137080018d01a6c1004008006070156c0803809f9c1f000010800c0801fa502145880347f40d000981f3460001e3ac39c003c08a8140018081300f00064c800605c8d000240bc5e8000401a0a000560800e09085da48076b6c7d800a208006a1a33464802608001150d8cb8805e08052270008f4801208156c7000348806808002d7031a9881c8469a3804c29aec5c00340801c2d0009248012080bdef0011b88042080033b0176f4808c0a23f400f6b591e000fc0800fa70054c8801037c4880042083817900015c800e08072c7005ab8807c62cfd0005001c8b0002a19d8ac003a8ca5b8000c,
  0x4118b4001c0800f2901e3fc800c036714000c1df4b4000e225d10002218a6bc0020053b04004e080202d0034f084807aaef001e6080b8bd00a7e4801c0800565008634801e3df170001a08001610498c480100d299c002a236028001a08038d501fc7c80180800241710c5c8120080074f30daa48070080fa43000174808419785c00120800233019f6880120b25fc00020b8550007e08708d30000348004080204d01c64480120805527000348809601ad24021e0800e9b00ec008046080074500402c804e2091a8017a025584007a0c5530002a0546940010080238f000bac800cb56224011c1a635401f0080da0b001464800e044cb002a4c05148000801bd4800160863eab0000b48080080a4ef00be6c803c0aaeac007802842c000407b2ac0024a5daf4002c08003fd272e54807e0714e0006a,
  0x27ffc003808006853a442c80160896d5b000108801408019b5004300802a080024b7a5a8c801e08034bb000a9080460800ac101551c8032080325d00b78081e4080a5fb0001f881ec08000ef1d15a080020800cfb58904c8052370d2802c40800d4f0e829081f408b9efd000098800c0385d0007e63e0fc003602f138002808fd7800300949927000018801a080020b008b7c80d208004c700734080100800859b98e608090085f800020080009d08001d302d641001e09a98db000014800a080186700a9b080da080681700037481b00b34d4002808001cd080028100ea25001e080f8e70004b080320803b710192bc804039c48c006008001b77e7584801854f08400380229fc002801ad9c00320803e3301f6a880040800a13787ef080d223c19c001e7627b000080800581142d6084c602fa84005a05562000120ddf9400200911e2f000034801e08003d7012c80806a114b940014080102b0056548048,
  0x8af7dd0000288004080089f785f1080120804bf101134c8014356b34060c0802077000a64800a0800b6f0115f880020803dbb0003f48048083c60500016c83300408bc001c2704a4008c08026ad0161e480060833557000628807805b948001c080ed6b0008408006080044501c73480025f1b30004e080022300ebe48052080120d324330801e080025f00981c803008000c508001513c491500860800a93002bb8800aa9821c002408001bb08295c804201be58000608021c10040ec805448bae4004a0508a0007c080144501cab880ec080bd61004f7080f04a5f9001060803bc300740481d4118074001a066a28000408017b3004f8080241a1ee8004e50448c00240801b590055a481381271f4027001bf0c00087d1a94002a080138b1b6da08040080e717001260833801a5f000300800083080011b154ff1000a080006b080016f1f898500aa0800335118e8880a80803bd1001738805e103a1c000c,
  0x6eaec4000c4866cc0012043698003008adf8048e08000fb0800259010275004c084566d00003c8012087d3f500006080021869c4000c080465d0019e4801c08000e30f14dc80300800b290fc504807a044e58001e5618b4006c080443f0095e48006323218012a080f5f90015848042068d0000480400b00036080077309fedc80240d212c00660803865002610801208006f100774c800844648c004008628c00500bf2c403300801a930010c48430d3ea8c01400801837007c9c807c08161650002dc802608001070efb48800a2a000c002a080010f027db08078146ac00012080018508002ab00b815003008036e3004c2c8012085fe21000108800e0234dc002e0802b330133208002083f03d00017c80580801d21162474801a062608000608132e9002a94807056e67400320808bd900b7b880d0080017b0e4048800e0801f01061afc8060086ef6500008c803a09821890000188020,
  0xbbff6c021c0290a400360fe518005808002cf2262488038062968002ea760c40032032d080004080046307c5308038019f600046081bb690000848036082de450000a8802a080045d01226480120801877240ab08006080321702fe74801e0f2e08001e172d7c00261a10200070080008308005ab03498101524520e4023804421401040802f4d0519648478081b56500008480080800709021cf4804208006530077e0802808011f503a590802434a4780012bf4a2c00627ef4a000340802f6f0616f8804e08002692919548050b7229400300801a350730fc80880802c9f00141c80560e2ae00028401af000200816ec5000110802e19f7dc003c01a5440002dac61800480800a6f00527880121686a40084080158f01b0ec807e08008411e36808240080b839000200827608002e701c52c804cc95a5400024f164800160801997001014809c,
  0x80156502ac48808c08009490056b0805a0811bfd002f8c801c0818e8f00012c809e086cc9500014880be08001c12836448176080074f0f8ba0804808032630069b0802405a75800a0afce180002080892d0001dc802e0dccc80014a2c5c00090080745d0048a0804602b7f400c608001390206e8819e0428f404047dc6e40120215d04001c0a39b6d00000c800208008ef001a1880c608002e7008a94800402a12c0002080063d0c6a30801c06859800500802063011f68800a0381cc00447b5fd4004025a25c00060896c310000f0800e058c3400a80800fa350b174808408001cd014134800405430c005a1bd38000140803c6500a1d88060100178002e080023300e8bc80a2080138b0050b880d20800517100c7480480a0f5c002c0800c9d051b9c800a07f84800ce0ca7c9b000004825208018a70e69f8820e076e0c00068b9c500048080038b08006d90049e10062,
  0x3bcb4800100805c510016f880185216e800120803455052ca48012702c90009802164000ba086ffc000609160c3000040803601b6a4001ecb9948001e0803d1900293c807e08267830000e0801c0800d8d4ab518801ea28a6c001e935af0004e138e7c001e08001370f304880660380940096080a10f0007e080ec2afcf8007c0801459000f308030080c7bd001d108186a49b74002666452800900818ceb000ce88046080240500b4cc80200800dc924a96c81268cc5a002860818125000114832a0800b89418bc0803811e63000160740c40020080010f0800191056ad500d26bd1c000040800be9015cd88018080c4f7000198800208075fb00b85481320801b6b0356608012034f040040080803f006fe4801a08632e7000098800cd8ec30007005751000080224c000ee089d795000084803e04d91800343ec4000006084f9450001448036,
  0xcce83800e608116170001c4851c0800e7d0015f48066772498002808000e3030a68803008005f3004d58801e0800eb7005d0c80020810fa300383880340ff93000060ef8bc0066080e15900040880240201300002081e44b0002e4800a08acca3000078801e019884002608003133b011082e00800bc30161d0809608001c900dadc80120526e0000208003cb0726f480940cdb6c0020282a0c00240c3fdc00780805e210009c4802808018ad0294b4806e080015102aad081c0027bd003360577ec00ae081ad070001c8801808067130040f8801408008cb0041b0802edaebcc005008053410027dc81000dfee4000e5c77d8003c08002e30458208012055c7c0052080011908b3c8800e08025cf01d9e4800c0828045000c94803c385ff400720803a5b00060880040800515d7e44080d40800d87004ad882ac08033070022c0807805f450017894ec60026608002a101157c8186,
  0x80038f0053cc806c080004311b6c480340f5ebc001a080001f20590080100800a499c3720806008000d308001c108c4610018531210002408010210019c8808c080051502963080480800151080035f027801010e2887540168080046307d98481960804e79002b38800c08065110069f080ea859194009c08000250e59d48044032da4002a080009508000c503261900340800337008b80801208001af0cbf34800c0270b4004803f63c004208051a702f0d080080801e01007960800a306f84003e10c390007008016ed02595083b6356554000a0800301418ef080480807195000de08036080d70b00270c805009446fb00003480220814ae9000ed08056a1cc0c004806f7ac005e08004cf04147881820fd69c001608012cd0714d88002081d86d0005d4800605ccd8006608038e3003cd480160800aed0057608012080e62100525c802a0800a63047bc8809c052ad000080803dcf0004a0816e08000c108001e70403b500068e64080070,
  0xcd005000140805cc3018b78800c22da700034168e5800063c0924005cb4fd54000c080013917786c8012080017b0136b8804e7538fc0030c7f73c0018081061f00011c803c04e9ac0012080003b7e9fa08174080263b0034488034618990053a08000c101673480aa08015971c7d28800cc3bf5000100f5190000c057ee80030080cf37001ab880540801549287010802c0801ec1011b78803c08000e908001b70f09a1002a08012290029cc80820808d5f00e538800c080014b01d61082b80800095080016f01ed8100060cc15c002402d6cc000e0800bcb48cdf080100802fa50011d08078159f0000320800971049264808a081458d0000f8801e02de6c0024081dba30015bc801019170c00140813d1500382c8096027650003c080351d01a7e880cc0d3880008a09013400060800c5f004960832a722e4c000a080096b0e9e38803e080422f02cefc803a5d8da8004a,
  0x803923001b80803008000c7274220806649dfa4005e059ef801227b4754001e0800c613f1378801c08142250031e0801225452c00180801efd0de87c80a402455c0088080072701bffc819408dd0c010808013bb00b74484d80731ac00121000017080005324844900140800b65556400800a2105340048087c24002408021730cae3c802a052bc0003e030d8400340800071080051b03f4ed020c0994b400c0ae6fdc006c047494000408028c102a714800807f33c005808009f501a304800e06fbd800340f4c20005a080582b0079ec802c080031d5460ec8022d06ef0001498c278011a0576bc0088080019100f474804a0801c9900a1b080b808019970044a080b43207d804ce04b0fc026c082136b00019c802e0801c45006828801208643c0012080009786e020803032bf8000020835413000064800c08027b9017fbc806c0800f4f002abc80be,
  0x8002d752823480500e1164001c077b440096080019902ce38801e0a172ef00000c80240802513002c34803609c078000c0800e09003cc080180809073000210802c09fdd8000a0802b310034ec804e080003b08006a3066cd900d4066e200046075a2c01aa080009d031c80805c033fb8010e3ec434001c0801d3900233480020804801003a70801c57862800020805c870103c4800c034a74003c08007cf01ec34801c0800aa91dec8c80b4080042d1f8ccc8068082e96d0002b4804e08000670422f8819c08000c119cce0836c019a28003c0800e354290f08002825d3c000ad7b368001aa6114c0006171db80006080690b004bdc808e08001cd044fd080cebc8bac00d2080042d474a908358083616d000060801208003735876c4807e0801f51014e80803803d210004ec96dfc004c05d504003854bf2c0004089d3270000848014060bd400d60c67b00008,
  0x80076d0052a0836c08035c3000bc880466ab84c001a02217800180800a930d592880581821d8004e0800061080006d0982750048086b9870000848012080023b016b48802a08004b10046bc80a20d824000b00fb86000640800745997a2880f22b82ec001001dba4010e0963123000018801806f76800621d9e94004ea5473800360801d21002e8481ba0802e790051a8803008000d301b5e88062080008b03677c80160800083025ae881a6080014b08001af01fffd002208024430a8df8806008005651a8f088054b26d40010a278174010805d26c0004080112700810c802a0806400060080006d08000fb06090101f40801915020e1880301aed18000a03833400b6800368002a57d934001043a8d4016a3018d002be08004fd0800751003cad0078849e84000c0800b930a00c4808208865e10000a8807208342d90000cc801a0824997000070804c038478002a5da29c000c,
  0x55d100002408012b9000e588014084c2ef0002f081e608018d921fd54803c0851edb0000dc800a0800cb30d92d8812608005930075cc8044ba0454002a3139f0022e05d94c02c43de2bc026a0ceed80004080025f0250b0803e38e3cc004008063c50036e4804208000ad080010f05dd5100180830a0d0008a080360c79a4000c08072cb01afdc800608014331d781080cc08017bf0017b88080080bbcf002108804c2b33e0006e0c343ed00000480161787e800a81bfe58000c0800107010ef0802acec2bc005a080279d03b5f88024180de0003c099ee800480800233009948802608042b500581c80400802ba5007aac80260311000004080183b02b668800e08002571972e4802208014a1009618809c08072cd001260801a080078d001e5c8028087d1400f80b5c3c00520815ea7000a98817608078d300d13c82281e6ff40082080119b015018807201b63c00140800047080024b17df5d00ae,
  0x85e4450000608014b65bb800b20802881002244847c03802c006632c050000a223104002a2574d8000e08135cd001a74807e6162d0005a08009fd001ffc802e0800017080007f149101014c250a380046080269b000aec802008150a30000bc801e60b86000220a5e04700000c80180802ce302421c8044c4511c00b837e0cc0008d7cda400340800623025254802404ef0c002a080121f19182080244c861801a60693d4017a080849500050883660ab7640018083333500059c80760800b8d00159081a66d7e9c000c08064f7001f0c80be0818eb700063081b25de35c001608002830285008086038e540004080158300141c80180ce1fc001e08aa800060019ec00002993bbc00480783ec001c08012730042cc80080cd72c00160800ce300aed8808a2eac64002c0810655004534805806c9e4002c9348dc0022,
  0x80097100218080e408051f7009488802e51fc24002a08182c500061880440801af300278080c0080000d762a0082ac08004a90cd9b88162080058100311c8066128f68005408068990002908028080026b32aea0806c08cd435000048803c122e500138083958d000660811c08041f3000bc880d808003f10079588010080006b02d0788014102c5000460801a2d002b5c80480808021002d8480603bf97c00320a30900034080092b02e8d8812608003a10064bc806c0800a3d002e148102019aa0003c080052901402880200d47080024041da000e2032a8401027d1378048008007570562688026085469d0001e480120800ddb0011f8809664885400360819f390000d080940802f0b07ebb8800808000e90194388084144730006a08007eb0c762c801a0800c5f22a0788004080020903e040800e488f0c002a021470010c08002e7009048814601c3c4002e49b9f0000e49d264006a,
  0x80056501481c80129a4b6004e60619c401b60810769001d6880302bb8f80130ce5c0800e008061e100b21880ae087766500010c80a2080079f0caa488004026040005a0801d4b002874802415105c000629af18002a0801c4500411c800c2787b400420807d630007f8802a167dcc005a080128f0c18c0801e02b02c008a080c88f0002d080b6080adf3000254805803078c0044354cac004c08003adcb82e4804e02d58800328d3db40024057e5c011e1f78b0037a0801a031ea264802e08004bd072f60801e0800a4902d564804e02a8e8009208008f903817c804c080eb6300371480140828ae700026c803c080138b0038548036082cf17000940807624909c030e109ef8004603984c000803dbd400060803437001c90800c0800eef0d5368801e080410900233c8040085fe25000114809c094674005a0800751028410804e081285d002a3c801a,
  0x8001990277c8800e08227f500007c802e08008bd04db5080200800ae72c1b9080940ece3800e006bf1800fc08053ef002930804204aaec009008066730018dc804c0fa5b40152282130001608276fb000924803e0c8b28003c064570008808009f700b8e080325070ac005e0800d550591c0806cd24d580002029bf40028656f34007e080043f010cc8802a080042509996c85ea5e1930010ca8d1b80020080426101ab78800a08083e70001ec800e0800a97002d888010080002b0527e8809c15603000b612a12c000a0809e870065708008bb6480001808000470cbe10800a0822e7d00009c802c080e8ed0071ec802208000252cbb6080622abee4010608228a9000090807e0801c0901d3048006da6478005a080080f34590c80d238a03000140800a4902828880120803c9700055c801c0614f40002559ac800523df1f4000601d358007a,
  0x8004091763d8801e024544001ea62c20007c08039410274f880a20806d2b0010ec802429a8c40026080017b0362b0802a0e900c00960800b2913c8b080ee0543cc002a57c42000cc1839d80030080179f0656b880260806553017494804e0800053080014b0b7a41048a080005308004cf04a57500aa0801a7d002a58800c039a40001ecb0fcc000a0875d49000090801e0808bf7001ddc80121e9ab0000830ed80002208003970191348084084624013a3b08c00196746f7c01167cae78004208002658b6894807e309868001ec5869c00be02ded0003609a1f5900000c8128019afc003603b6f801ae01cfa401621af5380014080064109794080ee08029a70050dc80202f909c0046a3b22800303070c8000834e698009c0949e0f000010828e05bcdc0174080205f007814802205bde800780806ff70075488018,
  0x803edb03474c80080802f4b04cfb4802a080e1fd000848807608083e9002ff480060831e0d0000c0801206411c018c08013eb0015b480f208002e70064a0807c96c76803bc08017631f7a70801c0800209601fc88104082a80b0000d0804008024f70017d0803808011e71d2a8081140810d9b000b98817a0e938c000a031d70001e0811bc70048fc80148836c400ee0237300002080033502e00c803008233400b808500d100024c80ba055758000c083faf90005d080440800071080018d02334900460803aeb0004ec800c10fa1c008c7166d4004c080c4870001bc802c01ec7c013835a20c010029c3f4013808df79900002480da032f78014e08590cb00015c82a8080ebfd002624801008017f51d7f54802605d0b00034330b58003c02da5000120d8bdc0050080059f003cbc809c080079d5343bc8060080020b02bbec808e1b577800e60800a850077a4800a058f0800b0,
  0x8035ef038c20800a0802443006dec80301d04b4000c5094fc003615238800121f203c0062db9700006c126d88000408002a10092a0803808001fd1ccab08028083caf9000120805a08086750003cc80200800c117dac1c81561eebc00012020c9c003a029268006e4572bc0010609204003808eac7d000014801601da90007408010fd167c0880340800dc929c340800808001cf430730805e0aad2c500000c8348045e1c012c080036d69d86c842608029d7053040800e7fa48c000c0e0f7400300b1d6c00c4080370107aa0c801a36e1b00028100c200002080078d005ac4802a080f9b90031e88040ae78a8002a08002cf0070bc80d4098fa400fc579134002402fef40016080040746a3a080380800b1101f870802a08000a302f684801e08002b30069a0807c0800dff092f58806e08022ed005edc804e10000130800071d999d100e4080032b05b1a88046,
  0x8013ed00954c8030080e747000d8c80320800a39016df880ba080215f000af48064544be4000e08003550c58c080240ee118002e080bc03002454810208095f900076880140babf000040800e5708461880440248600028080266901a3108008081a197000100807008003291336208174d085e8015e080010f0114bc80f60800d5500737086180277a0000c153358000c0a193000101877d000200d45d000040833e1b0004688062b37b14000608008710273e8804001a8c8006c080065501d6a08054396858007e0caa9400ae08001a301182080360800a9702e104803e082060300101880280802a97029a18805008002bd0066f8801c03cb100054080064d85ad48802a08005ada009a4803c39a0d400120800167026d48808c080065b0223a08046080041b0210cc81d6724aa8011a08014e700334c817a080163d00508084ce080417b00bb64808e02b998006c28ee100008,
  0x72da803ac2b3ef000ea02af2400500800d1300335c80060842df90000508022081758d00204c8006081b2f3000780807836d8f0000c115938003834a438004008077030002e8804e080124708e29c80480802573008e74806629bc5002420ae1ac00342bb92400260829eed00012880c0080329900221880043ca53000060ef3f4001e08001c908001f3022bd90006080326f007f448086086d6c100007082e8cd11a001ce0800af325a33c822016689c001a027790003a18300c00020800d3f0362688082086f5ab00003c801829db7c00420813163003a20801e02466c002608002f906c808800a09273c005a0800ef910cd70805608000d30800515032945001208011d7003140803a2363c400081982740070,
]

theorem S0 : RSFrame.seg 52065393000000 52065393997784 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114041440010411150011400511410114451445015441114510400014015005541004410445454450410450455105555544555455554551410555451555455555555451455551515411555515555555555555555551415551555555555555555451551555554555555555555555555555551451555555455555555551451555555551555455451155555555555551455555555555515555555555555555555551551551455551555555551455555555555555555555555451555555555555555455555555451551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065392991808 0x0 D0 7636 = true := by decide +kernel

theorem F : RSFrame.finOK 52065393000000 52065394000000 52065393997784 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114041440010411150011400511410114451445015441114510400014015005541004410445454450410450455105555544555455554551410555451555455555555451455551515411555515555555555555555551415551555555555555555451551555554555555555555555555555551451555555455555555551451555555551555455451155555555555551455555555555515555555555555555555551551551455551555555551455555555555555555555555451555555555555555455555555451551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065393 * 1000000 ≤ n → n < 52065394 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065393000000 52065392991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065393 <= b) (hhi : b < 52065394) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065393 52065394 RSData.cov b hb hlo hhi
