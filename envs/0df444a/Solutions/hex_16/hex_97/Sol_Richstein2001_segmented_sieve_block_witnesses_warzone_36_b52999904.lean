-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999904
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:13:51.756804+00:00
-- url     : https://prove2.me/submissions/42d63828-597c-4677-9ea6-f44d3f33da88

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999904. Every even n in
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
  0x8097150051ec808208002f901e888801e470d84001a0884ead0000b8801e2ff59c004c080007108001b702268d004a7612a0001257962c001c05850c00080803f0b046b44801007179c00240800551004ca480aebda1d0000e20555c00c0080b0e100be64805a135e20003a6b14d4000c11961c008003abac03ae0804e53006fb8816236436403600c6909900000480160d0cc8001e43568400260800d850df10080be080357b0020648086082395f0000e8801c080775d0198c0803e3318d4002e01c428002a12e634001e0888fc3000078804e08061c9000264802cb032c40010100037300ebec80020800035bc78c0801c0346f8000c080083f006f90802c4ad518002e05cea4001808125a100018c802424570c0018082a76d0007a4801a0800685002da080480350f000660808af50042ac8006025d78001c08054b30125409624,
  0x80661d0002d08104080265307299882eedd56e4008a0d4cc80040024138008017135800fa0c579c020a08006a10327f082f0383ff0003a2b75bc001408011a700d57c807008003d1070c44803c0939727000024800608000fb08001b101ce31001808003a169d500802c08053e90028e8801e06af3c002e08002e713071080360800665085adc801419ba24005a169c88013c65d2d0025e080ad050056f4804a082626d000d00805a2783cc0018080119b05278c806608005991e4e7080160802eb1039b7c80080800bb721901c80900ad204001e1ed35800640807115000270803008010f3018e10805c050248051c0928ca1000020802408006bb16bff880700c1548005009cba8001208002a1022b9480400df59c000c080052f0d2b3480381ba0e4007c080007f066f24802c08091bb00073c803c09157c3000034802a08075e5000eb0805e080076d0622d48024083d93f0002948008,
  0x354790002802aa2000384095b000520803b1b01674c802c12649c0010025c74001e21676800507ace480046087c64900003c80620800e1d0263788070082a6ad00016880320a427c010e10a428003022aa2803f4139d400002adf86c003a0801afb14089880360800b110018548056bb247000040b68380014080328d0277008030088199100002080700800371052d40808a28f3ec001e08002d71fd91081322bf8fc02c60569800240041200002802e29000920800f0d08fe1c806c0800a6300d0f4807208c4787000070800c0814f470000b880240800fad2b25f0800409d531f000018807e080f605002184808408007ed0865a480481e89dc0024080575f0047f480300aadcff00000c802a08001370111488084d0a8b000060801625006354800c08009ef345a4480302f4f8400360804bdf008fa0807e0801337001254801408002ab0550548016,
  0x800e0901c90082d008015c508e3608048117dd0006408eb48015e1a7c8c00281a2df402f0083d7ff00005c8058080002f055d3480260800a810071608034080b22d000168806c08b2600018295470004808002390da5e080360802a89000dbc801e08002b3478b48805a0800d03002c048006030d38005408003f5622770802a0800409daf4e480620809feb000448801e1df96c0010023544002c084e643000044802445c7cc000608028d5008c50803415ade80102080052f008cdc8068080013308001f700e0b50064080018d08e62c803c08088430018e48042d8e55000900801edd002f708026082bb7100055c80fc0811a1f00016c81c6a9860001e00c1bc00284b47948001c0d2f0000da6c90d40130080014b080098f00bc050042a15b48005a030c24002a0806475010860812606b4b4004201f1d00062277dd4002ad8a88800780800d0f0030e8800c,
  0x9fbfb8005c495d70003602967400ba53bbb003582a8460008008dfdb1000020802a0e815c002803843c001e5c4180005c132c8800100816e17000228802408013f9009960805651f4b4004608004a905b7e88086080202d009aac80120813969000bc8825608008db008304800808003fd00644c8010080066500239480500801f97048e8c816e0805297000460806608010251559e48034be563c00180808f3f00654c8042080004708000c705ebd900ae0803b530485c480d40826f8f00008c8216217108019e345d0c005458aeac0030732c4c009a0801f85066ff0808a0800fd107adcc80140801db70036f4806a185d0000360c9e4c0032080064dbd4df0800608005770d921c8004bcba7c007e080009701f3e0800c080159701e258803c039b70004e094bf7b00000c80a20ffff000300800e6b176eb0800c0800dfd2d2058801809e893b00001880e674e664019e,
  0x8039ef000700805a0600740054081716d00056c821c0803be1016f6480900e4f8c02bc08002d702d6b480ce081036d00026881423377dc007a091850b000040804c080153d0d0e18800c082a385000690802c0d5e4800240257b0000a03788400860a8f50003a0801aff16fcd4806c0801aad005b2c802cc56be4009018032c0022581868002a08133810030cc808c0801c4500340c82ca49f198022c0804f85003bd080b003da9000280800257035340801e080004f9922bc82be1063f800ec02e210000a0c4f5c002a0848ad3000168802a081e14900048c8012080005379a310802c95ce88005e0813b6b0013d4805a080107b0037f8801a080060715a8bc801c0800dab001fec80560a5490004c118e1800560800b230043e4802804b8ac003208031b100c968805a0800ac10a5c9480305cd074003c12d3940082080b66f00094881440804f3f036360821c,
  0x8c7ae1000018802442e2e001b20c788c0076080941300f4b080e003a8d0001808a67b9000020806609a18c0030080f2b3000c0480a00803d9700161481a009798a300001c801e5a21c8001e0838a4d00004c801c081fdd5000894805a0801003015570801e08031c300054c800c0e7a8c001e37c680004a0807c73000314837c081fcdb00012c812008008f5005f4c8018083d33900053480080803e1100150480ea0e212000be080008b26a5f4806c01c4f40042099801700001880060800115080024b024655000808010870687d480de08191170000d080ea08000ef61787c802e080005908001b1041c410030c514e0002608070ab001b94803c080078d06e4ec8096037e100018080055103e140801208007d30feb7c80880800125aae3a480c00802ac5014ba4803c08245750006cc808a080016f044400803c5702e800563638ec003008002330703cc802845d7ac00740643c4002e0809a9d0044b881f208015431617848002,
  0x8071c300121883720800125024b948026080a2830001d8800c08003d724c6b08048080241900068080c07d930000880801c45000ff080867153c40028080fc65003e7c806808014590128d4803c08298cd000a9c800608005ab0275c0801c08001a308001b7038359003c0801a230a0bf080240ff2280240050e68001a1b5b0c00300894ab900010c800403db5400200b93cc0006024d60001e56183c002a08bcd0000c0810bd70000e8819808006790083f8815479ab20008c080013d0dcb08803c080227303763081aa084a507000044802e08010390388e0808a9fe88c0056080026905aee08004698118003008000c70352c8802c333ee0005a080276b001d44809662824001a208018d718c26480063999900050b2ad5000720800f4f33d43c801008000bf015d2c800c0821497000c6c800c080016f07a30480602a135c00aa518738048a0800be914535c800801c0cc005e,
  0x3a6eb0000408004ff003768800e01add4000a0fa5a800243fdd70006802a0a00010080009508001cf0ae3c100ea081387f00138c80320800e7d0300c880060861d77000034889a0810ae90001188018080f5d100243880400806ffd005a18800608009eb0ff4448030080051701394480621ded68001203c1340022356e800008080041b005230801208001390550cc800a38afd8005ab1aaf4003208000a3028a6080280801da70475b0801408018d1117d48803408010730030c0806ca680a8005c083252b000050800408012b309ca388026080050b0068cc80160801de10066908030144090004e08002cf02d8348008082d53300005c802801af94001803ae840168098484002ac04c80001808000f108004430135f10054080f743002478803c0800851153ed0801a08030e50578548054080273700509c8006080139d0616588052080025702dec480020805e8b000d6080765c14bc0012045630021c,
  0x28f14016204527000687828c0001608007b50a21d4806608023bf0024a88014080157d1adaa080480800dcd59bf90803c05d7e8007c08001c108001c90932a100b6082feaf00071c80b808009fd100bfc814a052a1000926486c4004808004a954e0ec801008033b90138248050032d94003608035170161f0804c0982675000018801a0841f95000254804206b300005e0801ad70244bc800608001d308001e7015019015e080f7e7002ddc80460395d00504080670301864880cc0398d0002008007eb92c2f08034549b2800bc578ff000660829ffb0008bc80100802dc7002f4c80243563ac00060800f67224430807a083fbc5000214802e345d2000960808ec7001b3c80200c13f400940801afb00213c81040801b230177d48042b46c80003608042730353b48004ca5cfc000208032f9005cd8804e0801aab038ec4801208044a500660880220810c9f0002c4802608006f1002588802408003a90583d08060,
  0x8008cb00e598803808030c7002ed8804608000e902910c801a0b7ef80046080010d03591c803e4b7ea0006c07ebf8000a0a8f8400620800d011c46908018073040005812fb100044080022d08002e302cf0900722ae22400d002da1402d805e3840042256990001e08006d9010774803a08000e374f7608042031fbc01440262bc000c0815ac30003e480120df2a8008c080038b007540811a2ad1b4035213a05800360807e910063cc800e0c59200094080016708001a518283900780804783035598802aa3c8b4001e080000d12e5388014540e900012080121f04edf48004080134900ce64800601b918000e080ba5300041c80460804453000db080920804df90005b480e4079c7c00340800805883bb480a20ba8e8002408000593df83080e603853c0052080002f08002a10943e1003e0800a6700c44c80be286d58003208d174900004c824a08026b3005e5081ce,
  0xac8db0003c0814d550015d88008040cd800100800a97002988801e1d8c4400de08122350000f0824e080052f00b7348052d377900006081324100095480060fcd9800082d83a804ce064024023a080dd8700306880e8025a28003210f3ac002e0801e17002238800e080143b1c76148006080006107ec20801603a9ec00e60812d6f001d68803008001610a0ca8801c0800a1f015b70801a08073bd000674802e080001f080013d242e81001808126ef0003f080361a0ed40060026f4c000608012d1007878802c08000c71c2a40806a0802501005c1c800e38e670015425df580528080061700f858811408004fd0f8430808a04a61c00020805053000398800aac08b40066080160f01837880081029f8000a08002e306c084804a0868cb900010080720800c890c575c80601de9340010080044f00c864800c08ae3400024d6ea000a008085a5011d60805a5b5e1c00ea,
  0x8008dd0d6d1c80180802b8d08d5ac805a08016d30193088086082e15f0002ec80060ae16000101a43c002848b677803240839a2d0000d082ca08112400d814081c00180802b33000a0c801c0800c950478ec80320801e2f003b60800a082426f0000b4801802d6fc0012ba32580050dc34d8007608027770722f4805011a904009a0800935002e98804208078e5000384801824de3c005404a9c4003c2b99740002080073704f240801c06ec28001e0870763000054800608019b5023040804a873be4010e08003df09013084262125640112362ee000a4dc7528000408000ad01bb10803c080049d004c38801208040a90004ec80e6399e78023e0815d8500048c80c20802881047cd8805208023630007bc800808019db017edc800ac68ee000361217c40014080384103bef4801208030bf05dfe8803408001850156008020081a85d0001c0801c080006b023b98800c,
  0x8041f903514c8018080103900371c800a0800dff1d8c808038ace770000401f998005a0801b9d04229480720920d0d000030819e0f23f4049835c9dc000c080a913001c5c8020cd084c003c113534004601eee8003208020630016c48016463e180012080bd9b001e9c809e0810d890007a8801208062ad0104cc8054080050900390480840800f6b020fcc82560801da50007c8800608a05c700006c800e0812b3b000e90801207a56c00540800b15300adc801008001250e577c800c08001c100a02c803c08011d700afd4801208045e3004470801408018550033b8803a03ea24000e08001391e90c8807e08038a700497c809c041d04005405dc2c029e02a66002f40828fd30000d881be081f1ab000d0c801e08000255a5500803a0801ca5011244805a08023030f2298804a2b7e1c002a0801c2d040fd080a673ed4400660803577000828803808050ed02c0f8809c081d159001910805a0800e1d0166048010,
  0x3c630030e0800cb90020e4800c6eb10c002408069430004ac801e080050905864880160d578c004403619c001608715a30000788020bea738030a08096650051cc817c08161fb0001f4801e340c1000461e2724003608005650066d880d83f2118000c3ccab0005c1299580004080006708000c705d6f1000201de0c001cab14ac005611d928004e08024430034848010080142f00f51c80560c3b60048c08024cd06dfa8805e0d0b54007e9548100014287e480052080011b02dce480500839cb900008c800404721400b408040870066848024080aa8d00210c805455761c00140803a5b000764802e08015f708e80080900804e0b007020800608a6f0700003c81340804e05000c04816c0807f8d000774801e0805c890003d8801403545000101031d0005c65c548003c08000c1087be080160811c17001494807e18c198006e08542ad00014c800c,
  0x216de0001408073e700053881b408013670ce730828a0800049037ae48006472cd0008808004a900df2081d044d1c00012086555d00011c80341b1a04007e0819259000168816a08004ff13fea4803408001cd2074448056259310004008008a5003c9080920fcc4c0012089d24d0000f8800a0808b5700b97c8014080151107f99480280ac5cc100000c80200800e5708258c80f4024b4c001e080cb530022c88006594d2c004e0801fff01f41080200800329080048100479100940cdd28015815ced8011e080c8d500018c800e0801cb7002180804c0800bcf0116b881a608002230bf41480ae0ab8c002584ec9700378280ea0002806b8b00048043140004208002cf2893bc801e78ff0000141fa1f8000401fb900026dd4acc002e0806283003e88800639021c000e080008b12dc00801621753c003c080002b0abf54806c12543c00fc08041bd000bf4813e,
  0x800d3d01c80c862608885cd000148801201e51400120800f17002e008010079aa0002408000f1078ca880180914e800180800493041298806e08000a302c7bc80be08005e70034208216584f7c003e081059d000698804e01fa14002a080005908000a70cf8d900100221280026099d3c0006dcce70001001bd5000120807eeb000234800e0a569c900001080340d9e4800140800bfb18ed20800608049d3001504800c080146b001204801c01be7c009008004eb3a4ab480a40800e590049b4831897e0dc00be08004430685b0832a08020c3024fcc8242243028000a0863329000234801a086bd6700007080360819f850003948016080c037000168800c08020470f4da0802aaa04fc001a0802f51088f1880180283d80024b91c2000be0801e0b0025bc802c082ee6700014c80780400dc001c0800de5057e1c80420b3b20004a08005cb09217c80705c6dfc006c1ed71c005a,
  0x8015d7044f088190091b3250000188774082159f000c3080cc080841300f588803005a768006608ad14001a0f9178001605f55c0014080233507a8ac80ca5196f0002c08093550033e88024080094d72617080060a12a8500001480180800c830017e48010c9a20c0062079010001622589400620f4700003603d094003c0cd894001e0800649009b20803c06b06800280809bb70023b880840805a7f008df08042237bac00325bf9280054080013d08001c901148100120858385000184870608014b11a5ef0802681893c00240806187006a34800a14e48800120800071080015b6a0a1d0080524edc007213db6000ee0801d9f00fc3c80b60805b2b020548804009fa68004808000df080045d01a0b9000c01f650002408001370800427019ff9001408a1400054029cc8002e05def4005c181bf4005813b05400060801f9700af6880a406bb000136,
  0xeeb48000e0845dd30002cc80240807b8b003ae4804c56a7d40018c074f400140801981007ba48004083db4003809f3dc002e080001f08000c50aff51402a080006127977480064c44900018064d40003c0800b2d00ec28808a39696c006e080f359005168801e0801345002cec80360800fef0733f08018516e80002a080215f018c04804e0809e23009c7080181b01a000fa026f1c022408002ab080058100d44501bc0800e5d224dc480a6055e60008c08031ff007c888040517b1800184544880054b1f390001a08016390f457c801008001c105c784801a080025701182882c4080472f0041608022132e1c00022425580004027d50005008d5e2d00007080a6302d9c008a189f300062080bfe10003ac801208707a700003880480803b03070e6880160804ecd002cdc805a08003fd04ef188002c9debc000a0817e4f0002a0801e3f97d4001e085c5ab0000488008,
  0x6be140002566f8000583c4410000e1fac9c001604d358001a08000950800191034955021009f514001608022f701abf8801853df7800800801c4b00438880100802080024080606b000bd082220801f010032dc80480817aeb0002c4807408f799d00004c800c0574540016d2b1f00080080033d0a0eb080720801915005c0c80720801afb04ef28806a05bf8c051c6bd05400a208000ad01ebe8811c08053db00bd2080700800029080003b0b1e41005008003fb007120803c08009f5a610a8800a1a7e94000e08003350afee880220801b7f02031c801a7a9d800010080003508005170695a1007a0800f5b01873c80c00808baf0016f4804c080116316e1bc80021a8fd000340800053471528808a0559a4001208008ef0a8570805008009590023f080ac080016f0297d880024f1a5c00c61a18980204258760048430ae18027e08089510086b4801c080f99d00029480181abc14001e,
  0x34404009e054e800040668100001a080033b004774800c08032f900580c805819edd401b801fd6c0294080cf370008cc8186195ca00252193904000c080a6d500036480460800a9f36e448807206eb74001e08023ad001788807ec81ec4009c0802737093954801208000c1080047f044a61000209a6eab000014805ad0acc800165e16340024235fa4000619af58003c08007d30859b0803c09241cb000018805a03f3e4005608015113438e8800a1498bc003e082e9970002c882be080091d006e2c80f60ce860001c1fd0580024080235307aa60808a080024102fab48006095b80002c2d6328001698055c00245c40cc02060816105000ab88124202ce000c82b4cb0001c0810df5001758805c02d6e0001e08377d10000dc80e40801da70028c481e67a74f0014e0cfb1c003c080129705b32c800c03375c0030,
  0x8002ef40df58803e06c2ec00660801337018e90800a08013f301ce3c802408001670a887c80180800b0307cbfc800627085800542f9d90008aa2ce4c0056080b827004ed0802210f3bc000c025d7c002c0826e75000f748048080056500c224800ade1ea800481d452800665288c40060080346300155480120802d65001a58803619a01c0008080adff00a42480160ff9f000247277b8001e0800dcd0027b4808c05cc5400520800e2f11913080d208003730800407019e9d00440802eeb001c4c805a0800d1f0020f080600800c5f002d1081ea0800101080013318ba8501dc08785c018433efac03660883a7d00003080140817645000da8806a06fcb400060800e570ccc188044087b41500010080240809c9700fd588040dc3698005c1e208000480800c07042a3081960800e210062c4800c04b0b4000e080300108f21080061f2df4002802385c00264e1f280016,
  0x800b895ec7408014081f9fd0001e883ba08002590596448016080023b08002c5006ca9002c07d9e0001e09f494000a13f3b000667daa14000e443b28001807707800220240fc002a178e600060080544101266080f002fd00002608008dd8e412c8022080051501299080120673a4003e080d69d00883084fc08001b7142a28805c56ffe000ae25ff84004c08000b5078ec480bc08013df00386c80160f03480020080afab000ce8800a21ffcc00080204f40064080886100981c802a393648002008027d100bd9880760812a4f000da4805008008ad3a51f4809c0802e2d036e2c801008520f900006c801208011a11b5c408024080a85f004cc8803c0800be1059a0080560c9390d00000480540cd3e4b000004855208001df2f2a3882d011f3c8014408004bd08005090087e10022082463d0000848006080075100a8f0803c0800a979b161880300824415000eb88002191dd400180f338c0016,
  0x8002e3bfcdc0800e0e95b400be0801349006408800e069b5c01fc24f2ac02d012924c002c02758c033a08061c900d36880de08e4f7700002480242e6bcc0020080068501700c8054796d24006caa77b400305e22d400580801885015c9c800602059800320ca8d400240801c99035b2480120803059006758807008000a3018ee8806e0e1fdc004e080a079006aa080a0080613901f3208020086490f0000a0808425a7b8000608016e5002dac807e080f80b0012b0804e0800e59024ba4802e096a98001e01e02400240802f270824dc80440240c400660801ea10cf7c0805a1061b40042080625100e218818a0dd3dc02d818f61c000624c2a8007e0804a1d030ae4803c2bbecc00100803b11000f3c8032080963d0076c0805a08013af26203c800a080683900070880120518040048041f64002c080a4d1000494802e100d1000a8,
  0x356f8001c043410000681e814001a2caaf00030080018d02e730809408007db002aa880b4080006d09d080802c0839269000188800404e360006078e520000ea3598c004844800400a808d176100002c803408000f10973ec80e40524dc001a25bb0000780800a99003ef0801e08014e3009e24805a02f2a00046382404002608003fd0dd0f8803c1fb7f00048080049d2cdc40807c0800ef9163bd880140805bb1027b6080b8080759d00fe70804e0801d63032ab4806e08aea8012c0c9c20006408003e5006018802c080051507c940847e040bcc00080e31f40030080014b1c519c80e85c877c003208009f500932080d00800b2d117d80801e03b0c400c6080738d0003d8806e0852cf300025c804208015c11936a88046080a3d50093fc803c08011a7017e2c8018080215f04e90c801408048790040fc800a080010d0188888020203c080034025a4000c0,
  0x800c6d44c6d08050205eb0000608147790001cc8036085430b00008880e208009ef01f0a4806c1b882c0108080005927942c813208005db00b178800299b54c0028086ed40044080a5290002d4810e087a8c100007080b8080006108004ff058801008008009f7180b0080461a5194003e080121d0c92a8803008014750288e88168080013306f4788162080dbeb0001fc81b607d8280150080187f0020688090080013d06e738803c1a16e0006c3a2a7800040802c590c4380805608218c5001414800a0800503095c40802a080033708003d101d725004808f72bb00005480060800a6f0d24b0800c04cff8002a1f0f8c0006080177b056ec8805a080003b048a44806c080251902dccc810819a3dc015002103c00aa02cff8006408002a1009300800c61096800487a0e0800262fa4cc02f8080004725ff4482120805179000a288004100001360fb108056191d7400220800239075f00800608000ad051b1c8086,
  0x8002c503d0e0806608000e901317c806208004fd0273d0803a08004c729ffc4801a0a9ca8000a08003c70056c4809008000e308003fd0574d5002a54d9e0001408005ab0190288054932690006a29daec006c0805a1f002b2c80186fd974000c080006b05ea648014087d7c02ec020e8c0042080982f000228800202236c0036062e88006408015490056a0813208000bf05b2fc8120080b8c100018c81aa08355330004f8819e0cbbbc00147cbdb40006148dd8004e08000970c7c1c802a08002a50e078881a2081dc9b00026480c60818d1500016880021e2dec0006028ef800182a513800789f87080184080064707ddc0800c01ec4800300ebde80014080020b01e82080724852cc003608001cd0429b081c2085ad5d00003481c6080696500e3408008084c543000050808a0800199201d24802402e12c00c40801aab04ad6c8054080ed4100042c80ae08fe311000018809c,
  0xa4e540006080059f003f98801e22efac00220807cf70032b8800608085f900fdd4814a0800a630053e880c6446ebc02fa074298004e01c38c034208f448002a080105100e9f4808068ce3400120800517014ff0802a0a36940076080048b013bf0801e0800f672a6174800e08001eb1577a8809cd019c0003c0d44b8002830649800484584480060080fe9b001f088018022158007a080025908005a700a9fd00ae0396b800160d983c0002109868003c080154121d880800c08882eb00003880180e1f58004208079f700d9cc82d6083a3c300066881560802fb301bb6c801002766c000ecf2660024c08158690031d882c408030d10034008052047e8c003008033fd0767c480380440ec002e080005308000e50d8271001e0faa640018080a301006e4c801a08038a7000410803a0800d1f012984801a080152b003e98802e35675400446db1840052,
  0x8d6ea00030031a40003c08012790148f8803c080017b9e55f08026c9ac34000a082bd930000f0803e024b5c004c08003fb08006a10037d500380585ec00b2924798000c4f23300012041364003c0802ba300a38c803c080481d0022d4803c10b3cc0014080002508003f10954c50042039ea80016081bd5d000e4c802a05275800268ada2c006c08199f9000a6c805e0829fa1000378800814ab6800c04e2c38017a0802a730047cc800a033540001422a3f800349735900080080013341b6d080040803445000648804e080433702c9048012080243d0126d8804808023a702878882ae08011150f93f4808821174c010a0815263000b6881d808008511327f881520800827001e1480fa020850000e023024001e08007ed00933880180802fab0043888048080095500c698808e08084af003eac806e0800af30243808070083c94d000120808c13ade800100c4ab8004a,
  0x2f8b8800780800e1d5a17a8803c0823f6300031080d802b160003c1381e8001c080008b039930800e0805efd0019cc800a0802507003e4080240966780036080d16b0001bc800c0802bbd00156c803208f7ded00001080460800cb507d214805408097cd0031bc80cc08004430bdc84802002cbe400640862461000084800e32296000a608025cd0440f4802443fa94031402ea4400ba0800b930a4810834204bfac007c0a1db402420805567000af0801e05a6f4000a08002950302a0806641fa84008a0800f07328d40803602c9dc00060800a3106b0588044080550d0012408064080610f0132488024080b839000ab0804a093a1bb00002c801008018fd000e34803808020630054ec803a178b48005c3dd0600004047f5800502a10d8000a080e29d0001ec80320802b4f042940803607250c002805aaa4005608080d700c62882b206277400cc080022d0b047484de,
  0x1306140066080872b0002a0800c047d78009e057e6c002408bad9100002c80840801159093ddc803608435b9000070801c092e08000664d4b400680805219010a74801e080052702140080460802c17000a2c801408004cd2c7b14804608007370186c0800808025e10066d0809a05e5b4009c080572300102c8050080010f08002cf0316dd002a46b19001480805e750021c0853c0df0e800f48b36e00194088f6950000b88006080074b8287948004080010d0188c4806813340c000a04f440005008729a3000020804e08a6740028080059909b51480025d4790002a0800cfb330ee480a64e633000301ffe300018080013d0754808066080464302ae34801808002e30055ec801811937c007458ec64000cb119e4004008026c9063d5c803209b8257000010804e45c9a400763301f802b208048b903a3a485a808006cd06bf2c8018999cf4004e2136580018,
  0x807b3b016fe4802208010730e20388026080358f0793b480fa4d82d800120f24cc002c08021e5086c6c800a083158f0003d8801a0bf02c017203147000861644ac000a0801b650459f0806e100c9406a0157854000e0df288007c4ab9200002080161b000ab4800401b4ec004e0801d6319e9a8801a1800017db01248066034cd800900294e8002408010fd02cdd08034086da690000a88006080a8a9004c44808c08df0e7000044802ab5ed700052040fbc00b408284d70002c48012b5f2c00030019f2000200276a0001c080004326986880b408006794a2800805604747c007c08000b5080036d052615009c08011c33cd0ec815c08031db001c8c802608080230083e0803a0806e3301a54483e408491f900024c80e6080015b0525b88178165be8005c080065b03eb1080a2080577d0004f4805408166370001948042660e00001208043270015d48042913e680016,
  0x8000c1498c0880281c51c8002008506b10001d8803a08002ab62b35c803208005cf290690801e0eaf8c003c25171c002a03a478005e13adb4011c2f4b24001e5ec73800d00800bb900b65880cc08e200016e080000d08001153a28ad0590080260b10dbe4801c08078950005ac81220802597001178806a080c55100039c804a0800d2b0c8f60800c080491900ec98803c0800a130d71b080040826e57000b88800221ca640012080120d016ae0800a18053400840800c5f3dc32c800202714000120e5e34001c0800eed0081e48084081c045000924807808790af00003c8336081810d000180813208011e705ecbc801e080457d00ed6080b0080109d0e9d8080300579a0003408010c90c7ff8802c8532a0000a13c9ec006e0b0cb00064080001f080002f24f7c9046a20485c002474000c001014d00c00084f0184003c080bff300467c802a1661b00036885bd40024,
  0x93ac00078080243d002e30824c09c298055c0800101080040f02f8810032030de4003a0840243000168803c52b570001221ccfc001480bdd4009a080036d01827080066fb574003e0801d9f000988800a08012d108604c80480ae0e4003c08023ef05f46c81be080f227002e10807008010f318fab0802c54add8001201d30c00101ebf34001a08011a100ea208012080404502c824801c080013301361480020bd68000102ad0e0000c24e4d8008c335ef0000c04bc8800ee975aa400e6084c3070000508030080e02700179080220824ff1001044804e08035ef069ff0804e08059db00ba6c83bc08295030000ec83c0082c0710004ac800a10e6a80006c554f400503c0e240018274574001c112cec001207adf0002019ba100034078738000e0b14b40118080010104eeac800e01e2c000b208001194c55048002,
  0x818e7100071c825202f14001620803e29008eb4804c0cae9c001a0800e1716dff08030080241703dff08006128c9c003a123750006c0dd838001e080035507a724804e081c9c90004e08024088eee30000a88090080dee3000108802c082d8d70001608028112cb000f8080e80100046080dcb16b88025a31edb4003c15008c005857a83c0030080016708003e5015b4d0002080032b01ae7880a80854b530000b8801008000430800287094c39415c08002ef433e0084e00809c35001a40802a0801a0300d98c8050504c5c0034080010d0168cc80080800805015dac800a08002a51479c0800205da0400040a4f34002c080309100883c80240ef21c001e0ce918006008e2b800467e528c004a070ee8009603540400640800d8d00285c818808032990079f48022081267d000210803208de0d100001c8022042558000e0803fad00f8bc80340d2e940038090561d000014802a,
  0x800293045a2c80620800dcd4918d08016021d74001a06e930004206a514003ac09378002a07c8b40036028b78009c08000a301e060800608118fd00030c80f208005db092b70804e1a370400400a209c004e083dc87000048802402a1500048080e0710005a085d004ea80043e10998c00261ba1f800308c5a7800040800f4d014b50801254ac5c0008071b9c000c019f5400107c6a9400486e30ac003208002bd0f1db0803601e214003004b344000608024bb0dc558804001d11800082b2e38001233982c000c57edec0046080095501f2c0801e08018d9000bf48050af4d44000c0352c400240800aab00308c805408ab09100007480160802d1d06baf0804a5b86f400ea10f49802460a480c004008000d3080035b05202d0066080cbb90044708122416234003a08006470da7a8816a,
  0x2accc0006656d000050080dcb5000320802a0815e0b000374806008000df08001eb0d8a35003c0520cc054a0802905019ec080122045f400020801433058af880a66f66e4000c080ddf500300c801e080059f0191b8806e3684f40018025ff4001e08020630012d0803c02a80800dc0c0f00024008000a74882808020082784d000d408028080793f002250802408006c5004968800608024d9002334802608000650800281043c9100061ecdc4007812a22c00042a408c00060da640004a0852aed00016c8084081993900070480220455a000ec080a9df0002c8801801fe08001608005c9059844806e0400100066ddc3d4011a08002f54310b0875640896400e40824f3d001054801c03200400180802f0900bc7c801208020ef01d790801213e4d4000e1baab0007608004cd5495ac803e28cad800280466980008086a0e70001b880b4ba11200016,
  0x8298750000d880202a8f68000408001d3029100803805293000100800b6f01bf30803e21d024001c08003730d10c4834808095cf00030c80da08016bd003c0880be08039eb018c8480744de4bc002e09c79800bc01b340007ea25fb400ee080074b011e08836851f5c80022085fbb100009c800c080000708001b73277ed000e080001d0e5a20800601c5d400045633ac00244a676c00304c1d24002a036c90002608132ad002bf4802a27c4f00036080045d5ec8a4802808018eb004b84803803f6c4001c04f7340444080019100d8cc812e08403450000b88070080cf370001c8805408002f5006f6080486305100014080ba41000b18800a080567501818c802608036370008a8804008018130013c8807a08093ef0071a4801e0fcdd800540800655004990801e0800b47a6ca14802a182720001ed58b1c016608276830001f8834e080019903f1d48044082c7c0034,
  0x857073000250805208065390011948050080033d043f6c84c6a1b8600060067320002033da60002219304400126aa208000c159ba0001e870d8c00500800cb303269c801e0800eb7006d1880280800a312b24f880680a6eeb9000008800aabf774002c0c8264001c080028700747c80c2080085f35a380806a21fbc400a809c174005c1ec38c002a30a1f0006608718b50000a4807201e0e0004603be8c017408075eb0108248162080fbe3002208800e0803833028ad480282f6544016819adcc00020802ec102a2d8803c0805fc50097908048086a03d0001a08118080390100201080d8080b4dd00b6408230080c6cd0016a080102615400062299594003c0802719002e9c800c01dfcc003c081111700097c80543bc984000c8b881401a214f2b0000e080022d15c26c800c08006fd9e4ed48004080014b06ca8c801a0800a7f031280801c,
  0x2294c002e0801e1709d6c883a408099af000b90800a072eac0008084f5bb00013480369b39c0001e08001c10c627480287a35740008080f001000b2c802a581f90002e33918c00185bb9fc00140e01d4001608004ff00d05080080801c2d003e2081fc080051b55e588805408061930009c08044080081503db68810008042cb053da8800e128fb4001608009a3004590801e080422f01e95480ba10000437c1dc0804e08006df32604c800e0f5ab800660db74c0148148a7c045806bdf4001c034e24009c0803d03029a3c8024080014b041fc4802c0800fd11a99cc80480209a40028080032916c1dc803e08081c7000250804202c9ec00880800a6102ac6c800e1556600244080114701186880a208003130155048002bcb0d000b40805083022d18802a08001a307d39c807c0813b61001524803c21b36400140802a6d00543480a24ea04800a808000e3039bc8803c,
  0x3f258002408016550890d0803001cbf0003e0bfa7c002a1765a0001c0801fb5028ed88002702014001208448af000140802a08033a104370c800a0800ed1001a88807e0e13b40020680e34003a0f1d58002a0800359012da4802c070de4008a080094374d48880240800cb507be20801608008f5001be4804a14c7a0011408006f713a85880f4080008357c690c38c84e228001c0807271007f80802c080b215001508800408002e35f502080fc0800dd5002b9880d204bf3c005002cd1c000a3d3bf0003c5c8848012e14afd4024008058d30020fc80400801169009b7c8014cf655400280c47c40012080015b00bd608008080078b4a4d70804808090df002bc080040800a93114c18808a080510700c6b4806260c520006c024178000ca474f0004608147310007bc810e080018508004e100f619003e0f10c40060080cdd3000fac8028080033d788ff480a4,
  0x80166f1bcb3880100800e2f081138812645ed84006e1adb600040ab66600026080079d001ff481080bc2fc00b804be940002085f70002ad39454000a080008b066fd8803008749b7000078800e080545f0009348012080033700a0188034084afdb000060802408000e508001150203290018b852e8000601f98c001e22f1a0029c08010b11f4a6880f4083401f0006008014529868012c0804dc900148080c60800c8310a89c84c8cff6f40022080008908000e57b0ae10024727a88005608018431432b4801c05f184009071a15c0002080092b3f8890803604bcc400160801145062958804e08b5b6d0000248036345090004208029e902aad4802a08000fb6d2a68805a0807e7100021c800cdbd284002aab05580042080025f3911c48012a82250005698fcbc00060801c7301ad8880360865371000044801c0805e130002c48074080011502497c84fc15aefc03de,
  0x974d75000018804208000250cbf348030688c8c00a208039b3005be080960801091001cd48018098a5400300802e5b04a5448014080fbf3002bf4801c080084103fbc4804419e794000a7590d8006e023bac00480808d290002e480a0173d2400624e3aa8000a03f6e4001a097f10004c08015830281b880021ea34c005a084779700026081cc080123123f32880320816efd00166482c808008db06042c801808c994013802a06c000e316eb80046774dec014008014d5018004818408016ed00af2c80b00821d8500034c802a052850018408000a30254888002080011b0d3d248012410a200040080003d080019103b3a100060800e4b01a88c805c0800c5f0024a4804690597000aa080013900ee0c802808003f500396c800e0964f00058022da0005605e28c003c048ed400100834b5b0001bc804e301440027e0eca040202080024b007a40802c,
  0xecce0004c08002930e91d8801e0806c31001a04801e040bf0004a080062b9306ec805a080949f0004e8800a0ef154005408004a35d633c8006081e4610000c0800e2e0fb40024038b64047a5cb5e802be08039cd001f4c800c03c9940030091364002a080058f00ab20800a84c33c00807d4194001c08005cf199d94804a1c18c0000a080094d0258cc808c40306400580853a1300006c8006437f58002c089b00003c0800ef9543e48806c080094f0d09d0803a0800f31259104800608050350005d08018080036d3a65008072081b3890000cc806c0e2824004a22aad0000a4b8814009c0816cdf002184803c0dae44000e06b570001c0f10f8010228f8fc00541a9214012c08565a300014480380ade9401da054a70030c0800be10337788234402a70004604fa7c00c2080297500a3a0803a4b4c2c0072,
  0x2e823400260818f610000c880040800b893974a0804e25d3dc00081ce65c003046eeec0024558434000605f14000580664b0005608005570316cc801c0800623230484802a08008696e0a48807408755ed00005080d0080a1b70005108372080035b00648c8014080376100076c803003b29c0024055dbc00f408045a300a20c807808004eb00aa0484a60464c80064031710000208003e5011abc80460a19a0000e0800a13002fcc8028170154002408c8d4003e080033d036890801275f364000c080020900f2b480482aaafc00be025e7800320805e2d004a2c803a08000c108001cd0581d10008080015d010f40808a13378400780bab02f00000480520806d3f000618805a080089f0c5d3c8192080011901df40804e0803dc900120c80260a5fe8004208054df0013648030080195100154c835823b14c016a0800bf5068c90807208000e91a6bdc800a03e268008c,
  0x81fa35000c2080300800d8d0337c08078024b3000165986a40012cf3f00000c0455b80074081c225000400807e0808acd001e348088080041b00434480500800d8b03604c800a080103d0b5a40802a0b469c004e0800ef91653f081d4080856d001c0882f40876e5f0000c082180803f6700fcd0805a08009ad0096dc802a080a4750020d880100297d80078081e8350003a8803808078770008a8805a080170f0244c480060801f4901e398800a080508300b8ec8030c9a0bc00200434a4002a08018c7000940800c080040900ccf8801c080d5910003f0801208002f903348c807a080007154a5988010081f8a90011e8805602b0940060a80c6401240810e710000fc801a5ef43001802f893006c408009c798cd18800611018400265917700052a7a1d400020801efd000958807e0803a03001514800a08019ab000be880060235bc00185de6c4003c057744005a0804e050083d080ae,
  0xab54c0001e03b2d40012675d200012080029301ac34805a0800af308f868800c01f830004201e894008c0800b6500923c819c080001f1507d4803e080018d008f60817e23eb240024080585d01773c821e083f49300022080240800295008848803c9d87a000160802f5700ec04800c0873883000024805a02335800c840fef8021a0800fbb24e7e4800208001eb2a3fe0801c08002c5005208802c021290003c080429d00bd5880180800b5102a848813608049e502d3cc804208000e918a7288018116c580078de1f080086051514002a0858d6f000068802210000c5129d2c80360c6018004e022fec003e080444b033dd080421460ec001008a84e70000548050080179b00b69c818a0802c59026cb88278020558025208000e902257c8162083401b00008081a8081de6700015080120a92cc0048080df9900020480120883fb700007880080824d690000988018080065b024a78803c,
  0x800b65001fc88140ad1d8800360ccb7400040800dbd00504c83780d346400f808013d90291ec80360876a050000b88016080015b97527c805428be94005c41008c0022080406100d068800608026cb06e60480320800199080086900ae390012080235103d6fc80180630ac0012080008b080010708b6f1001e5f4b3c00165d9438001408002dd011e60804e06ffa4001e0395a800180801c270aff5880220800577003e7c80f2055cd003783a8c400036080029500e4dc80340800829003a44800608001df0a28a0803e08033730004dc804e08003df080046300417900640800c0b01d880800e8d60f400225e5ea0001405cb28018099a8c8001608078a1004914808c080103f01ec8c80400800e8f00971480b40a3ff5900000c80140801c5500aacc80ea0800c5b265bd080e80805d65002a008030da83e0000c0800d2b7b6018802608002b3080052900ca3d0070080307100174c80060800821042270800e0800ef900324480fa,
  0x808b570085c880149065e00030081d9ef001900801e53195c005e08018d70dd86880e40806aa3005c40811411cc5800380829e3f0002d8801c75d530003808009770c4700801e0de13c002808030a9004dc4800c1a3c0400080827d97000724804208074a700c3f8801c2270d00008080bc45001b8080120802a2f0039a480842d7e04064803f89c0028080247f0017dc80020bee10010808000c70df8a080f601e8fc006c08003d11064ec803408002ab2ce32c8012081002b0001b08050105d70000a03684c0078bba1cc005408069430026948020041b84009061f6b4003c01a8940006d80020004c06cb880048d80318004e080006708006cd023425000cc29b14003c080840500039c80060801e011b25808024080142f18f5e880800800b3f1161c8803a10b95400a84e64a4028228bf900096085468500029480620821019000880804c,
  0x7ca4a8002009a9280064080026b08006790082b100140726080096083276b0002ec80064b361000220d98e4003008033470774548236d9052000240ba2f8003a080269f0178ec80c6080055708518880c802456804ce02b73c00a2ae0928000a080f5b7003b04800803df7c001208008270061a08040080095f3878a080b02171c000c051d9c0002808013df06ff90802a08007c30075cc80120801f850026e880441520b0000a0630e4004808011a71024bc8096080412105c76080624f87ac008208234e3000498803c080d6870034e081220820d6b000b44803c5cce040046080eb07001188800608099ad001b9c8008628fac0052021a68003801e848003608002bd03ed448018087e4fd0000d4800ada50f8000c080048b04a6a0806c440ec80060b93fb8016208036230329f4843e033438010408002690884c080063e54540016,
  0xd054400781beaac0034080002f08002690b25fd00020809b95003d588010080044f1e7248804a0544c400100817c570018e4835c143284011808020ff136bfc8230080346900064481f6080222104fec0803e080eec90033d480de08038e3000d58812a08017cb01509c801e2391a80024086f4970001508038080bc000540ec198000408001330731d0801a0df09c0004080096b835c148024080118d023de48002090f88001646e03c00080804109002594803a08001cd033b288042080644f000714804e080089b003a388006080079d0b282480205114cc0234080139d00567482c2080059f03750083aa75904c00e20816a75001de88054a2bf40001e080074b047eec816a130d30001c01a80800069d0af4005608000c101bbc080160804513003324803c08019b10036b4804e08055b101e0008002021464000654edd0008236f75c0038d5841c0040080e2ab0001ec8072,
  0x82d7c7000058801c26bf50008c0816bb90003388078080577d02bc18804608027ef05055c805a080260f0f3e28802408118b5001080801e02e1ac007408009f700a3e4805808002331c563c8006080033d016020806801ccd00010088bb2f00003080320800b2d0077fc80100ccb7c00561326800040080031d033f008006080012500ce04806e0873085000028806c367fc000cc0569180076080a3090007bc8068080446500bb64809c0806011007b3482b201b85003c00800095038db0809a08001fd2196e48014da37dc002204de5000b408006fb01f75880600a897800600806da50107e88080030d5800100800305012fd88006168744003006e55c00140801b73075f7480220808777013110806608000a72e89e4801e0352f800ce080d7db00044c8046080025901c7a080442cac8800100803edb000d68803601fbfc00fc3d65e4003208088d3000730809a080ae13000c3c802c,
  0x80028701a374803a04a2f80020085ed83000028807844b26800300802ba3008528808408002a50334a0808a0331dc0022080127d0cb1a880020802ddf0277fc80c608fff2f000058806c065c20000c02db48001c0801a930654f080300b29b0002a02d3fc000c081e031000a74807e3d807800f608000b3033f84806e0810d9b00290086521653fc00800800aed00d78c804633eeb0004e2dda04002a080006b08000c104f921001e6c74c40002080015b058ba080c60802b550cdec4800408d0240006080076d07080080180800af3c25a70801a08000532550bc80820804c070009d8801408272c500019080040800dc7001728804a0802969055d6c8004025494003221ae6800b4039400006a08068b10007a4801a0800d0301d788804e0801d71002e3c803016709c0028068e5c003008001a50f7524805c784d44001e302ac8010608029d700600c8756105ae0002c,
  0x49dd00048080071f4260008008080f38b000a90800a080099b3a80fc804808487c00549aa81400420d8660007e08020e70191f4802c0fe8b403a6086c71500018080900800199059b20800812fd9000120aa0ec00180802923007784803a084f7a5000078802c01ce70007608005ad01e75c802445a0bc00a4c57bfc00243ae9ec000a08000c708001010c74b900843eed1000da33faac00542ca7fc0222080089f22ed3081a808dc6000261a0c0c00180802cdb05450c802e080090709eef8802606eaf400a22855c8003008021490478188070080119b0175988054080092501f89080960839ceb00035482d80800b2304b1348024165c9400660826dfb0000a0802217d24c00561fda1000040844059000408803808001f3031a388016081605b00036c80084b7e7c001e0800fbb0dbec080700608a00030695a0000320803dbb0004248078,
  0xe1dd805387f957801f8080148d0aba08804a08003fb0d19748016080002b0ffd088006029964002026ef84002403c25c00a60dcae800180803085003cd880843c4dd0004805ac6000660801871002064801802318400320ddec0002a08000c101456480180834f7300028c80181ae3dc002e08021410007b080500800bb70ac810801808003cb0504e0803c6f861800f40b0580010408155b10004a8800c2e35a0004c0205f8000208015f705a89c806a0801f1b0a48b08110023b90001e08004cf059ca480720800cb902081080cc0843721000068829aaf0d5401f25ede00003a1800005556554c0660800a3d0081c080b44cd5f8006c08001c904f3808002094524d00001c8010080035500879c802a080ab710035e8803c271f50000808001b722238080180801c330077508006080f7cf00010c80ba25b9b0027a0869e1100015c80b008293c0076,
  0xa383c00440df77400de043e1002d608009050062fc8102067c40003c3bdfb8000a08003b93f9024803c08768790000e48024be445400366dc848003608039a705367c80a82e39d400d483f15c00dc0821bc3000234801e084364f00015080d804710000c006108000720800611080085f0034150008080026b009cac8024086a67f00002c801801f5dc004e08005b300f488819c085be490000c0802603884c00906b7764016c02a80400fc0800af100209480fe0800d2100450881145e25e000a80801d7b000cb0807e15445c00100949bc002001e6340034cc7e9c0042100006105d048803c035f70007a18e53c007e080139d013de0801e6ce80400880f051c00060800ed1019b1880720a4ac3d00000c802408009d9023514805a080135701e618801808067e5001998806e81ff2c003a0800e7d0412c8803c07a8b00164,
  0xce184007e22fd400014b572d8001eb34bd4002208000c5183408800245c3c400040800f59000f0c80ba8e34880036227c7c024c0800a49016f748006103bd804c808000a3660678806c080005303dfe08020080e9d70003a0800c08069f70004288036bb10bc00546051dc00a009abb0d00000c803e08003296e41d88024cbf4d00084594628001e4e5aa4000c08002a110a474804208158e10001908054026a38002404cd600096090ca400b8073cd4004e08005cf0335e880240807a65001260803c33b5980036080221b0163a481326c1ab8010836b92800aa0f1e0400762baef8003e16ec040006080645d0016408006022ce40024083d7b900006480a260a6b8005a283bd400702bf02c003259a1d0003c1816d8001809e2a1d00000880062eb9ac004008f97c0024,
  0x80141b0072b0805e101d8400180800ce32b7dcc80140230d4002e0800049080008305ad8100a80805aef00303080d20773dc003e0809a4f0029b080600453d0012c0801c99000ed886721b298401a8082abd50002c4806c082dcf700005480020825493000368801c0802239053550804e298ca40002ca42d000160800f0d0553ec800eb0b9e8003408009f70dd5e0807802823000620304b4006a0805c29003078802c071c8000061d515c001008001f70b115c800e2a4fd8001c08001cf98be00807e5521bc001e69f4f8004a080595d00344c8016080082902f35880680800409011fd88142080013d308f7c802a0801567000de0804408055b70003e882940801565002030844a136ebc003602e610002e779274002a08000e50800101127501001208017090014f4804808001cf0ca74c8030029ae4006e13465000b8d7fca000a2a0c4dc00740812ccb00053c801c,
  0x80238f04c30c802a0801949001720800c26703800060c9f94000c08150c10003d48030107d3400600800175023f9c805e1297c8002c0814e2d00067080340800e5d0010c88012108fe4012208010930094a080280800ceb003d5080242b8768000203c17c003c0800fd306eadc80300807295000cd48028bc2bb400200801025036d1c804808468e900003480a608001af010440800e080824900271c80a808029f303041c80c008002f516834c816e0800745080078b0038d901260361cc02629ceb98018e2581cc00186116cc003a08033eb0014588042087ad4007e031608008c0801633152170802e0800949067764804809ce71300000c80260c0f580004080066504fad0806003ec1000c208012b9004604817a03011800600804cf10073a880169eb59c001e08002ab00e970802a05115c00300800139b4bd2480662afcf0000249fedc0076be2c000008,
  0x139da400481ab3240028080090700a8cc80c0080006b08000bf1030150012080179b049c20803224e1740070a8e424006c22e72c00380401d40034080006508000ef02b05d0068081b6d100018480a8081236500320c806c409fac032403baac029a4f82d80030080093505b678825208000fb025fb4802a5e46e000041fa9580006033c3c005a17dee8008a60843c003e08c17a7000098802855cab8003c0b0a000018080e28700459080840812ae7000ac8803008090370001c88036945a8c001248feb80068080159b001c18800a0800cb3009594800e1f05c800522b4724013808008e9062c0480440811197000bcc809a0824db7000378803c01e9f0004e08008e1002eec80020800265005e90822007ee7002a03a10100002c6fb6c00b4080d27900499c80a008009591300a482580af41c003003f264004e08cce9f0000188032,
  0x3b67fc0006059da8002608106af000284800402ed6400446d676c009408001af371de4800605bde8001a1000013b261b48082080061f31bf00800210fdd4003414b29c001808020b9001254800c0801c8b02835c80260803d1900bc00800a089ba40122080abb9000a58806604964c00282e4a3c006c09ca5fd00000c80502e41d4002a517fc0001608030df0014048096028698002408009490d5ae0801808038c9001110800c080162507c1e8805a05f1fc0006981d68001e08012733d5c8480120802ce100df088018076c38003025d7a800320800e8739c3bc800c08490bd00041c804e5929f00210080075701f3308066080411101ac5c83520800287aa6b80802a0c933c004804302c028e0800d6900198080d80828747000810808a38274c00c00eb02c004e08002e700daa0805c04f958001c080116f113df0801a080c8390062bc800c,
  0x800b990521a8807c17454003ec0f0bf801cc08b050005a0800dcd0a8c9c800807853c00640805213006dec8002080065bcc8240805829adb00032057314003068a28400dc403cbc0318028f8c005c180064006c0772f4002a04018000120a07f59000014808a392ff8003411efe0004e080102504d25c8014080427d000394800c01e6f4001e03ae5800400806c7700040880320803cd1000bb48006032078001608019a31addd480421419d800b6080cdfd00017c8066083c50000c084c0f10000988030080011903d1d8802aa0c7cc001c080112d00228c801a6626380186242bcc00ae0815f2b00017080e4080015b0212c8801651117c0050080062f0fdd6c810e0800a970c8da080460804285004a0484ee13a7f80076080582d01a75480782d4c140006327e70002a08000c108001510bea65003202ad280022,
  0x8003b30101408042cd6734002c080188f000bbc8028080059f0084848030080028d08006b900b215001a08004cf012280800c080413b017d688004083f10f000060805045cbc000064001b400301ccda4005a080112d04b4a0801e0801871045b5482b6642a38012008001b1080048101cf99003c02bd40000808005bf004030801e080026901f1d4800c0802441002b848078080002f4f96c480e4084f0d5000034800405d8ac0008082f50700008c801e08011fb007f30805404d068004008001a500fd38805608086d100c9d480fa0800239010d28848608014b1008e5c80084dcdbc001e0978b0001c08000d303f798800261402c003a4d0a000024063b58006008000f10b182880b608008a5c8f4ac802408010871605a480600867dcf00005c805a2745b0003a04a7e400d408198fd000134808a6390e0006a020a3c008603cec0005202a2ac001a0800b471e417880120800c9d09efbc8006,
  0x8006a107d28c801a0808f53000b9080580800139080085900d081000c08023290c1638802c4f11b0004e0801183005624801606b20800561b97840022086d6430000488030080555b00a458800820ae68002808002f92956f88026085568500002c802e08002bd04a7f080720800bfb0447cc80b40812faf0037bc828e081b6770004f8848e08638750000d4804c7daad4004a0800be90280c080240878c1d0000388088c38ef8000808310df000068807204756400700dcf5c00d2080008b01f53080260836e2d0000a4805208008f91c9680801a0803a6300fb2c80120a6ad8003c080ab0d00779080224501a400020805abb0031a880040800e35005ee080604150e000aa080c5a1002714804208006537834a880484ff10800fa21c3cc030232da400060c4408000460807091000264805c080008b08002f501a3ed000a06e118007a0df6e4037870716401723e1a2000720827e5300087c801e,
  0xd8088003007df0800460801951007794815006459c003e0802ce903c50080540800b9b003338802ea8ab9c003c080020b04b3848002c3bf80001208059570019dc805a08002c50b4c088028048cd801340800b3f15245080f408002f51c156882c4080103f08d18080020250cc0042080166d0e3ed880f679a564004c0800257080045d00b5a50030096444001e080332f028878807a08af65b0000648018080080f00a09c81a2080003d7bddd08042080013300e2ec802a08001e7128a1880182fe5d800d2039f24000e026e88006a05ceec0074081e92f00008c803c0815335001d9c803a0621000014110ed80060080bd6b000448805aa385ec000a0800347908bb0803c08000fb015768805601dc2c004e02d6d00516101f6c0216085f119000038805e080156b2d2e748074046d74000a041e80003c035da80080080856300051880460622d4000c,
  0x80002b08005b30561010050788fe00060082668f0000a0808e0801f0d05a17480120801b7f01ad60847c0801051006cc880420fb2c40012080b62f000340801602670c000608001a502dd988032080085304a95c804e10000291ee138803608181ab0010b48028088bfc001a080388f000ab8802a085ad400ea08003a1522cd0835a082033b000d3c8010038d8400180800a9700348c801e080f881000150800c160ea8004e080652100ce3480960477f0007e026e2c001808018fd05bd1c80020800419150460803a030d8c001e08002334e4950803003255000140a6f1800181cbfe8002e0561e400b40256d400201868a4001c36234c004808003a105c30482a6080010d01a9a08144357df8005a080556301fac4805058bcac003a1e58500026080ae59007594801802886400060800581006bf8804e080178d000b8480840803fad02f1ac8054080fbc500059c823a,
  0x80004908006170911d100060800259014cdc806e080006508002cf033089000a08026cb01452c801a08074e7002ce0802e080518900846c810e01e43800b608005110194548006080008987d0d0803c080077300216880160ddacc0002091e680046beb68400fc0e754c0144080283d00bb5c820c0814e67000c2c801237294000400802c0f001ec0806e0800f4d012a94802e08003f55df5e882669301240030081e3b50000948094080040f02f2748050082c82500008c80e4040b2c0078025844001e04cba00004099e011000018801a08df6ff00002c801608002770fb0b88048080bf5d000138806e0806f8300434c804602a3c000aa0801567000b6c82d60805b79000a40804c0812f31000be8807209fe90500000c800601e1c80018080299b0e0fe8802452aac0006c0800283015f78802a0847cab00009c804e09de7800240801fe701b1b0801aa41d4c001208000b30800313034529001c080c047002760808a0378cc0006,
  0xef918001c089400003c08126f7000a98802a080093537617c81d60802f4d043b08802e0403bc01b8c4627404080816a1b00146c813c7c826400028d0950007c0712980018091df01000048802a03dfa4002a08021e50008a080380b53d0004c069468002408035a100357080d40805a9d00030880066f496c007c08009490444cc8024080f60d0002648014085fbcf00020c802a080024b1c17e08046080008903519c80961b95b8000c0819df3000d50803808003290b08a080160806fcd00369c80320800ad950bf90820808002b3511bc08018166290004a08039bb00055c803c01c144003408013f910665c81a60800a85551b90807e065fbc002e080153d009d3881a01651e801a8060be8000808009ad0023a880421c97cc0010080e161000b4c801213e9900008091a0001022199d4029e0800e173a4dc080200f2080008e163b9c014a,
  0x800503013ef0802608047b100797c802a0806871007f908006356d7c000c080007f08001cf052ae50076080003b08000611070a101f40e31c8012414d750003c080022d036768813402e1b0011808000e308003d1031021000e091c4ad00004c804208089090001c08010080035b7c6020804a0801f49102454805e0801ef7069330802008027c10c30d0802e08046d3003084804a4c9ee00060bf2160002a01c654001e0800fbb1279d0805208016390f071480b407c71c003202a820004c2aeb0800c6080125316599c8086080a31f00be7084cc08000251272a8800c0800463192f00811a0800acf00b85c8012080006d0d0a2880660808fc9000204802609d4e15000010801208005f323ffb4804608001cf0131a08080080065508c3e0804c06c70801d008003ad0045988024080007f1771a080060bfc5c0018080380500718c802e080013d00f07880da032f2c00b401f29400360800f0728ef40801002e56000240800859010ff88050,
  0x90595b000054803e080732b001a68803c0730f000041de9c8001e080d97900018c80740802cef00887c800a027330002c0592d80006080189d0b228c808408525bb00002c801008011630031a48068080024001e09d8223000008809c08030910326c0800602958400240801d9f0d5a84801c0800773006d44802c0812a85001954801e03202000244758e8002a08016eb025544802a0801c4f0024b0811a0c3f7403fc0818ad9000b74800409f756300000c80241bce1c0068080064d493b0480160801e2b000e88809605526c00a80800d210028a482f430d83c001402836c00060814ea3000aa0807c080020938adc880180800d130f8e9880140434300046080079d02eaac803e66ee780084249d40004615d044000c080a6f7000ad4802c081526500115c801603e328005c37e760002a20fe9c0042720088000408009f5191e80807e5c5bfc04da,
  0x80352d0447308044443ee800129ccee40016075708001e08112a5002ba48002082f87f000128801008058c700fd98801eb1f3b4004e080028d1cfce080d41b08c80036080019900d414803a080088303e658804814401800300802e2d00691880800800a990068d882c408002ef027ee080a0080009508000df09dc2101280800e5d02f47080c608012bf00ac2480164b0828000808128e1001be8806402478000149543c801600800b230f400881f40800fb30198d0809a0b9a54007a086bf230001b88046084e3250000b480186c6a44001208b74cd000018801408021af02f180804c08eda63000018808c0802089003ef080222e2edc00782f70cc0098080009d9c9f1c80400ba90c00421662d8008608025cf0191148018080d15d0014ec80dc0a5b6f500000c80ba08000c524d800842008526030000c080ba080006708000970ab2ad01d601a86000280a0b90000208001c14b4b448046080021d0900c0807e,
  0x80258d00558080080882733000050821c08c018d0000288022080013d0726e48078aca2a40024463e6c009e53cd80008e080202d00300c803608006fb0929b8805613d60c001c080074f00737480b40869f3d00006c80060bcb20000e0817e370005a4801825dd7400281098cc01700800089080010f21f49500ca0f021001880800029096380809ad8b5a4002a080205f0f796880440800e0904b530802808028490040208038164030006a0800cf152029c80fe10aba001cc080015103a7e88030080d5590002b88012080300100191480623bb3000054080049d00365880e408038350023f0800404ac5800e0080026924a198816c08001df0507908134050528002a08001250380fc813802d3a402808ba43c0006080127d04fd58801208002950476f4806608002390499f8803015a578002a08f38dd00003c802025d2c4011808016330012cc82c608006a100762880060ccc5c002e,
  0x80b647000370801ccd3c98002a08aaf8f00003c80a8099183f00000c801e081b1450000a8800c280000308000e95d0d41001e06390c000e0803121009aa8800a080069d0ac6a480240813f690000b48096080047f180ba08080080d6a50039e081740809743001748819c3fbf4000de7b885c002c0819ec5000a6c803c01ebd400a21ec5300012080a44d00bb04805208038a7000ac88054080016f7aaf008008080022d1b1db0809caf02b80010080032b153a688266080ff5b0042ac8246080326308b2408040db4a4000601e2d00004a080462500037480040800a1f0114e4805a0807f5b009750800c21991800180802ea303ba48800670d2bc00320870cbd000028806c08111e5001d20800408010930166388062080247f049fac802a08001a3011b0083180800be1003cd080b4133fb8008207536c002c8c542c00360800bc3002f208064080028d18f318802408009d900207080ba080595d0009e480180cb1fc0036,
  0x8016af026778807a0809f3b00223c80120874177000050809a08000f12f9a0c80860800257145ab0801e08b0d5500001c8042080e101004390803c080170f0759e88046026bd400ba085b2c70001688026080002508005b30a522d000c01b9f40054083952700007c802e080c013000870804a0813e6d0001b4807e089620001c08000ad0c81a8803601dea4002a0800e172c1f488062086f2e900004c800c0802b55073e5c800a080048b2baaa8801a080348b001e8c80e8080637700366c82360804f87004d9884fc084e1ed000330800641fab40062112e40000a787ac4002a080001d080002f08e1e900363229740014acdd7c000a08051cb005d3080305b5ed000f83c6220000a3f537c00143ab9340016040b48008a081dee700030c8080080233300589480040802ea50220a480020fa0e8006c5800002810652c01c08015c1008d18800e3e3fd4004c0800071bfcfac805c5778ac011a784f18045c,
  0x8028970a221c85f409bdee900000c802c563c4400100804b650212948002b645e0003c0e319800120223040004080029500bab4802a08006df0048d8801a6a390c0012045bb0001e08007c9009cac80ca05370002060803c710012a48016080008b073578800807a5780006953d44001008007ed124314808608009ef095680802e0b3c7c01e203a6a0003a0800047080004f18e30500320803b590426f880520802507009b0480ce64b848007e080236300086c811e0e7630008c0804dd7000f288066a6379c0016080085301ad0080e6149bcc00220800ad9a675508002080125300139c8016080307d003240805c0325e801fc586e30000807c60000400819289000180800808001d3009d7080ac09b0880050b0aa7800462c51c401aa04f998024c08002512241008342420da4000812a264005e395130001416f4a80010,
  0x8017b30077b8821c080011b08003fb01f7a10008029770003006c5b0004608023e300c564800c9e604c000cc716ac00062cf868007a0850c0f0000648036cd3b98002214badc00a4080513500034c804e03a8e0003a76f9140014717a94000680087800223025d4001e0238380018b78d78005039f278003a0800287010af480020801867078f10800cb58ec8003c0f8da00646080ffa900030c80a20800161090570814c080cfcd000c988018080094f003e18803c34d530008e3db1d400261bf548004c1d1030003208001911f163c809608005a7003680800a1e717c0014080024101792c803a0800679a9ca1080620805cd70003d4803c39c574001608003d7148c38802a081651f0002348056080011936b578801c0884100060081f277000090801202ea94000c082089d0005948038083fe8d00008c8142080035b0e8a4080de,
  0x800eed072db8856ab002ac00221b441000780800089024420802607e7e400166789d8004403b3e0001c0800c0b014f28801e0803121000654801e0802ecd02fdf0805a0800679106b84800e02bd6000304e1400001c09ca68000c080009508002f901f47100fc0d87680042085178500021c80360800e5724ce28802c029c90002a09fe840232080312702bed881560807ef1001bfc807e0808f690110d0815c03c768007e95bc74029c082be79000134804203c6a000060800a9fb05c1c8058083e44000c08002e318ddac809c659dfc00cc080109302cf94800e080024b0169608034968958005a34cca4002a086540b000090801a082c9330007c48018b952ec003c080074b030484804240a030003c4ca308007203f55404800808c5d00050c803608004a31a1308800c3ee310007c241758004a097b14000c0805c7d015dc481ba,
  0x800e8f1d72b482920400f8001a3144a400a60948480036ac995c0054080078d05c13c80020800ed52644f0804c05c328004e0800b99025e0c8140026b54007e0800abd046ba0806a292854017a080aabf009dc8800e08045550218748030080025741d4e4801c0800e2701ce3c80540804ec1000d2c804808001c102dc0c812808021490414c4842c483e6c000a08001f31ff35080183fe4c000321f4674003c04666c005aa63450001cd49ce800a20810fb5000a44809608001750188b88138080146b002118802408076c30098d0806c08006494f8c18807408023530e31b0801e04f69400420871bb1000050803401be880014080424300044080300805a8500032080cc1c614801a216ed14009c08061f10005f4800cc3ce7c00260372980016073f140008080857b00354480b437804c000c0c05bc0064080ab0d002db480d41f6fb4002a,
  0x80004734610083600853c99000040804e080997d00143c800a2c367000c60808cab00c0fc800e080026508003d1014e2900e408004b100e56080ac05d1f8003208030d7002d2c812a080010f012ed080080804d29001000802e080110500167480c808014cb000dcc80043c1b0c003c1e9414002a5ea4c003060acfd4011408013572496548162082d905000138803208562a300005c810017d144005013289c0052080175d003f608026082a3ad0000648018043624003608009f702f908805e2094cc000208043cf0022b880300800301080062b007e5900a01ff4b801d40f5370000808005d500b0608042d2375401aa080102500458880585464f801b20840f9900004c800c0800883156874806008002cf00edbc805a023bb800646563a0000c169878005060dd4800580ef3580068080177b002f988024028820005a052fe4001c08018d1000cb480a2080006708000df189cf101b2,
  0x309d0004e080fe9f000134802a080009d080051105cf810172080040700a71c83ec0868e5b0000748018034304001e0fb3f8002809af980084080000d16da00c026082467f0004b480280802395013014802008127bd0003ac80160800b11107e9880b0152dc8000a02c2740096080094301d7a8803c08031c7004c20801802b170001408059210065f8802422fb40001008066010035a080560508fc0288080143b00babc8118094e0c005a080202d00a680800e0824ffd000ac4804806c5740028080c293001614801808ca3bd00008480786a0e0c003802fe64000a11f6a0004217e6d4003c0800a21001a7c802603eb58005208040db0003fc80e61c6f8800185752e800d2832f24000461a46c00e0169544002a178d08001008001df65d3a8800e0340f40010a5567c000e08009230067408082081714d00017481260f405001b8,
  0x8016d9001e90803e0831c0d00044c801e38ed9800760dcd0400020800985001ce88040037b4800ae24a1f40002422f48002a098f2c500001c81b017cd4400586a38cc002a080481d002f1080180802329019d40800c60c13800181455480006080094914fc9480548e96a4001207ef60002a0800b2d00327c80ba08040eb000ac8815e03e6fc0264080041b223a14807028965c02c00b88a400a00800f31004d3480141d9254005e080201b17091080380800617007d20802e0803a31010014802422707c00020598280048246218003a04debc00440801f6700d8f480780431d400dc08001af00f564805c080e875006a6c8028666b940030b64dec0014080fcc5000154805e046ba8000e064b9400041c383c001e08003b908fce8800608010e700399c81766597a00034080007104321881e0287c280164,
  0x8003710072c08006836a84000828753c001608070e5004188800e0c041c7000004817401c7b4003c0800cb32bd48c801c03359401f8080122915a6a482880800fb500396c80f208000bf080026902ae61004208009ebb80f84804c73cc14003008010393f85ec807e1f0e4800c2080976f001cf4809408004c1013b3c801e2e6800003e5268ec016008003c70d3944803608002b321f918800c0bd9c000320801d3500f94c8048080115f01f3ac804c0ebca40086034c18006c080207d08af708018080062b00ce208004080d631002a1880020801e2b0152fc8022080c88d0003908038075ee001b65514d400f008005570c2e9480167595b801e2080135d042604818c040b3402dc05b004002208092d5001710801208002d708005a7010f45003c080796701304480080800425032b54801c08cbbc00ce084acf30000708082080008b1e5724802408003a101fdc48020080319106c8ec803a080064d2368b08030,
  0x4ed7401f80460d402f60801db70142d08004299d78003c08004cf0c17108038088125f00014080fc02f4f8006008bf48000a082ab45000054801808005fb00d2e4800602f178000c3cf5a00020045fa0001008012c1005ac0800e080e4d3003b44831e0800a6785847880300472180048080108504ab788034b67d5000062fe1f400320805d41020d2080345a44e8005a08004cd01037480440801d1b004304802e080abfd00ba608042080018d09764480086d99240046080007108268081ce08b159f0000b481ac100001d5b7b54825005706c0036082ecc9000a808036045354003208026cb01d59080360a621c00101ff94400860800047071848804c0800bdd0a5a8080062548bc00140576a4008a081b4750016b881b008011a502cb8881d40803aa9012a10802808d401d000060800c0802b3102f68880382714d8001c0800e1d01b1e080b008087cb0012408040,
  0x51a1400180d7fc400120801e1700ad70808601a3e4004c0801c8d000a14803e17fa50001608039a700107480260860a8000a0800a7b01a934800608012d126b27880d24db254000e2e62080034080011919c890803607a60400200801c8b1d527c805e06aa88001a080042d0a76fc8090034934004c0805219000a8c804a08007cd001e98801c35b5f0002477c718008408000ef04164080c0048cc002b20804db1001a4c817c0805b67006b748010080029501fcec802a08000a303d1d0801e1876bc00540814bb1000b348054427cbc00540a7514012e07eca0014a08024fb02d29c81aa09530c700002880160802e0300339c805608042f1004ee0802204856400380803afd03aabc80240fd6e4001c0800581002f0480083a802c00280800e5d006324801e080032b007cb0806808000bf01d9008030081251d000260804c46da78006e54aea40190,
  0x118a7800f00800ed548f41881fc023250001e080062b08e53c801a0808f3f0001a0800a28f65c0024b31a8c00680e867c00760b7678001a71792c001853ac2c001c052a94005c89d214000a37c92000300800407013740807808005f3016ad08026080153701c27c833409015d9000054815e08002590a7f20819c0801f9102c8f882ee080006b05d9e480140276dc0016629958003c021f00006e080c23f0005e4800a08026b30196b080a80828c0002a080615501b11480aa08000490800683047a09000c499100000429a438001a348674003c031304001e05a8300028049140000e08137b90013dc801632ad98006e02033c001e16576000221384bc0014058c840042080006b4e791086660803d9d051bec820a21c5f0007008012b90232b080320800047080005904ccdd001c0800c610013ec802a0801d5307e240816e,
  0xb46d80000c08000e508003c703688900ae0800c7303f0248006080042d004e008006568bb400aa01f22000cc29478800060800067080009504782500521a48b80074205450005e08001cd08001cf01fa1d0032095db0001c364908004808847730001088062947fb400524d322000c80800d010506b08286080033700c804804a08149d50024708034080a5fb00181880805154f800a00810fd90001c882aeb25e5c0334080392f0011dc805c08548bf000244803c0822dcf000104800415a254006208018b9025748800c087d3000100930300032325b7c00280a88f4001408004d5003674808e5efba8003e0800469007da48036080021d08ee50812627a6cc001608163db0003d88036189f6c0078080264b000a5c805a341bc8002004c6a8000410000a30e652080926a46a40004080395b0008f4802402952c00fc080080f01f1c481dc080001d08000bf1ab2f5020a,
  0x92c34000c080247d008f64800610c6c8000c0a6b3000180800097150fc080060800ffd0199ec801208001c9009870806604743c000e080735b00137880b2d752fc003e03c17800be201ce4000820a46400520417d8002c0801d5d0176c082020899095000054819a6999f801ae080e9950000fc8066029760004e0253d4002a08060650003308008787f60000c080075103e908806c0c0950005808008210030c082820804d81002c04808009653c005208001f70a87f8802052f588002401c930001c6a6d8800664f3224000803961c002a0801981087208800c08003a974e4f082280807f33008bc085760803d33014954801c0bdccc001e100000dbb27e0802a02c96400260bc840002208345e3000774806217f8580016189024001e026cd0001808c1bc100006080320805a13019e9480160d2a500048,
  0x35f24004e8d34e800760ef5bc0018080d9f10044c4807408005f300c1dc803c0824781000284807208016f900102880ee01c0d400ea08026530033a88420b930e801f4222770004608013d5001554807a05c1b0009c080055701d698805a080065b2b7c3c80f60803ebd0006288012080033d64b5d4801608074b700055880060846fc000c08066b90045e4800610eeb8003c080052901bf608042080669b000c9c80140805f47010264801c07569c00560800eb11effd0801e69367c016866d46c007c030d1400d408ce7c0040081570300036c807a080005908000a36a1531039602593400160801087006e28804e07758c0036079890007401b62800ba07870c028e08016090389688186080017f6e2dd480068279c00088082f665000690801e1ebd24002c080073702f5fc8046dce7500026080ab730086a480ca08090df007b308008082f27b0000e0803a,
  0x82aa3d00025080240800c5b012fe881ba0800b230d8d44802a0802467000fc080300800281184860801a6c69a4004208cd5800180dd098006408027af002af0816a08023c9004fc480940e064c00320a634b300001080600800a7f0033508006084940b00024480407f17fc001e0958bd90000188074695e600258080030501fdb0820a0a587400c00523ac004c08006a31f1e2c805408054a9014ed4800608226450004b0803c082a109000618802608295670002fc8022779b98004e083f9430000b4800c02214c000203439000220812b23000c9c80140801db30027a480780822aa70005e4816c08001a306078c814a10f87800a8080068300769881440854e1700015080c6080ff4d003564821e0804c7f000b0880b808011c5375288800e0392b40042080b30900ab28800a04b5ac000e0805d55006328811806571800e60891f8d00010c801608000e50180c0803c2483b8002c055bd00036,
  0xcb45400320d8eb0001e080003d17b6cc80180e759c007e064af800460801b2f00239480140800f31018284804e08000e9080013702c429004c09ca20005c0833e1b0000c881f60802ce90ae654826a13657801448675a0000608000251e76d4803208006410598d0800c080708700a9b8801e2329e400485328740010080130d0129e483d27b403800b0038fa80006080038f1652ec801808002591202e480360ed4000010080322908682080a802b9b0000222bf940046080003bb7ea00803808012b5181af0800c3301e8001205e27c003a0805873002fa0801808001af3b06d080021344dc0036080f96d0001c08066080026b03e224805ea6648800621e967c013657f588042c0800bcf019f5081e20a86440012033ab800343c4f2000140810e7700086880dc035d0000141342a8000c08fa40001008001070d7fa08068,
  0x80b729007800801e05150400c80800fa300b144801c695ff4000e08011c50131e0803408000ad258828806c0800757017be080f607ff74047a3d5b40003601e15c003608057e5008118801a116e3400100812733000ef4800e6474c8004819bdd8003645d474001e080af130001c080180800133014170801817956000308cca80002a08003a91d104c818c6a172c00400800bdd098bec80080323fc00d2080010f08001370824610040080044f005a6080380333b00004081d023001638800816934800e808033d300ea7880920800acf01f5048046471a080014080103f00c350800cd547c800105c20c8063c1a718001d0080048b00a660805e5fb56c001a1aad7000240800305014ab880420c3604002a3482b0001c08140110026e8801201cfbc00a208000b30982b080121b5fac0086077500000645c2e40010,
  0x805abb0025c880740b43100010080227f0177f0817c08089b300129880ee08008270b4f0c85ae49582000e8b21eb00008116b00001c0811d67002418800e6ccd54003c073c3c00b80803a030334d4800c08002d700d14c800e01ff10001c084e880096080103f0115ec80504eee1c007e414cd0009c8c9558001c080040969b3a0804808005cb0c033080420800869006edc8002080545500f8c880940b7de000b43c5d4800440840ccf000430809a0811cc5001d7c8060de1fbc004a2ff9f8008a05ae9c019e2e2c38016208037df00086c836a08311fb0001808008080030108004ff0122f1007c0803aa905e698803c080010d507c0080240804b1303b17880142e79300018080023376cea0806417794800a808175e5000c78805008375290001d880781a95a800063e65b400240478b4000abd3db000360801f4b005c7c800c089358100003c8366,
  0x801aad00c6c880e806c52800aa1ee5f4019008000c711c63481fa080067f0091a080ac080150500d2488024080485900b100800e61d174000a0807151000f30808c0800b7b001948803c08014a10082c0806408220ed00118881320803469016104809053844c001217caf00002d8cf4c0006a7f540002e081f9a900009c802608110c50008c8804c080241700c180807a0603740004080240b00450c80c2218300018c0805e570071a885760801dc50648ec8052080098f010818804a0a4a5c00041a628c00c608000c1017250801408b9e800ea9f475400360800083076bb8801e085bfd9000214800c0800755007a44804008011c5002f348018080519700066c80180809539008d0c801e082298d0000a88006019f440042c6e9e800360810f19000a2c801e08013d503132080324f2f1c0096080188500251080ac03d6f800200af0a8018422b8700062a92d7c000a,
  0x9fee58000a24af2c00ea08038990070b0804a08196610003dc804c080b6330072e482d60845b63000348815208001f7021efc801e080084101c838804854adf80004080046901aee08008068930000c080044f012ab8800a0aa10c00540a26d5900000c830608007c92a7170801208ef01d00003c800861ef44002e0b6a6000180831cc30001508098024400001608406bd0004bc8044b77d5c001c0800859d5dd7c80c2291650004808001b7080026500e501004001cf80001e080085d009dd4803803a204005e08001672e456880f60806d9300ac1480e6080257300496082520b861c01b41294bc0006080007f08001b70371b9000e29731c001823c77c00221ce258001469eff0001020fa90003837220003c408017a500a15880a4080021d01fb1080343dae9800140282200012057494004601f1100006080025109ca5c806e0800ed1006de88018,
  0x8007f74d43008018080760f0081f0800e18b3bc002e0802027000fd8801801b5b8005601f564004008018b9002034800819b43c0048080137b003a94801208007c9028f78803c0350c000366552bc0036080195b0474b8808205b1dc00b66563c800de08001b7017ec481c808081bb01396c8070b5ff2c003208002230197f88028081daf70001688036080353300077480183e0cac0024377a3c0038084e2db00008c8642080254f031840800a08000e3010efc807402fcd4002827210c002a080013d018420806805521000225068a40042080a4ed0013c8801abc89dc000a25cec0000c08001c91db6f8802a31c7f4003008016070df2e480201f26a40090080554f000db480420800c310161f0801008000e98f27d0803616faf4007208406001921edd04004e76a6a0004a080327b000c3480c08f51b401d21ebec800c8,
  0x801a870106b080061982dc000eb46238001808008f5001bc8805a0803023000814801803826c000c0801f4b059374800408003d70b72ac80560801cf30033f88030091b5800061000017080004f1ebdad004c081609700042c8126080208907b8e8806626997c057c0832ec012cb5d2440014080276d01b464802e6cbcb80044027e3000160efe5c0002080008901e220800c0806b27000c38813607a9dc00140807f8d00854c8042080240b09745080340801aa70203b8801a080159703f8848006080e287002a8880121aab54007811de2c0012080ac93000b9080b4086a38002a080016f5f6b8480a80312a4003c0800e2f01b7c4800c08065fb012c2c800a08080210002a0803807b590005e0803dc101d094802608003b900f7a88082080099bbf994c80860d92c8006c080e2c9000c40804c08008bd008f8883267516fc00c6080745d00a750829208725350000b481bc080175d002b14805a,
  0x80336b056740805801e4b0006808000bf080058f0130c10060033b8000580801a69089bb0800e08001df0d6ea4805203b0d0006008002f5158010812602d32403c80a63f400de236a2800240800cb300ff50801c0866f47000048800c1f8ba00002080fd990014a48124080028d0647c48158080efc300013c80f64ece180006029c0c00460807c0700d020803c24fa68004408003a90170e08004080832d0093488078bca0a8007808024cd002e38804e247fd40032080fc59000b68800c02cda0000a04242c002a0800679044208801a0243c400520800043080022d15ae61000802f17001440800dc7002fc8801c080077942da70806008001a302c4f0858e8055fc00f20358f002bc0817a1f000288814658e8bc003408000a3262cbc801208006851f35c0800608002770a4d3c800e17949800400800d8d00e4d880140800aa900449080160800de5004e5480382fe3240022,
  0x80128f095fa480420a2620007c08000292e9c9880121b416400d2080121d03de60800c0800821006b88801207d034000c15ef4c0024081c4fb00102c801e165dc8000c2d435000440800c9509ef98805808001c1080026904a329001808002ef080035f00b269001e080085100d434803e08208e5001610804608245e1000fcc806206034004185d8c7000260804dc90196ac80640868ecd000054801a024de800040800eb9013bc0800c08000531de0988110080706300144880760800c731425e482de0816a770009e0804008005170d09e0801a086b96500004c801e0510b0002408000ad021778801c054390000607a3ac000e08005ab1b8738808203e0ac008c032d7400340ba2ac0116bdc72800ba01da9400a00800371006ccc8036081fdd100097880380801d630007e880c602764400c42ee24c01e24be47000281130a0003c08004190037c8808a11cdb4004a,
  0x80033707fb7080c60800dcd00f394800a0680d0000204d4f400361c99000010084c60000808071c300043080702bef300026124c84000a08001bb337470801e0802bfd015e1c800e0870207000038800608001010efcb480227b1248004e0809f3b0002948086080116f0c0d40802892db1001a477d6a802ac039090010e2d1b0c002057e2ac000c03ba4400480c98cc00420800067430a08803018a11801ba080004f080009d58a6c501f402060c00706123b40092232948000a080701900b9ac80020c9ef000a00807f63004290800c03da28004ecefd24000e093ab3100002080040e0928001a8eec7400b408750c5000044801e08055b7000700806c087b31f000068803c0d59500552642e74001c08018ad0017dc80260802b6d008f4880120814a950003bc804808caab300001481ae08000f1080067f011b990044bf90b00006,
  0x8321550005c8801e083333500008c802a0803865005588802e2434a400720a65d8002a03371400600800ef92c8b8480d4674014001c0812761002cc4803691aad80006080e8db0050dc803e47251000dc0800f53028f3882a60800827076c14800e08014e3005d10801808103e5000c40807208007130411dc80421598f8003c0800137b28aa0802e08005a70508bc823608000e309e8b8808202e02c003608006b9023ce8810e69ddac003208004e10192988006080112d021f3480300874f3300019c801808013492111a480a60826939000cc080506a2a6000040800df3001a28803e05e0f4006a033b5800140bbee0001802a7d002040894ccf00002882ca0211fc00a60e94a8004818f8e800060a3045f00000c8006331f2000244948c8008440f5900048034b00004252e23400de27f3c000b001cfa0020e222ccc001a,
  0x80037301a364804e08000d303e67080020800d010168ac80940714e400a8083e51300024c81264693380098514468008a0811bc700020c81f0087bdeb00009c800211f4e0003a08032b7037614800c080d6e1000b04807a08000b302e520803c045728004208005ad007e1c80040801d1b0015e48156080377f0251d080920430e400ee1a0b50032008092f3003590800c083c480036466d44004608000a708001af020fa1004a08c1ec006a0800eed001908801a08001d311c61480040365dc000608285a7000e108084080b915000a388008028348004e1816e40046080f7810003f0808c2cc3a8038e0809f77000a2c800203ab38001cd48e00000e0802a6d00fca4801c0235140026093c111000020805a080015b02c5dc800a08001910b5fc881a6067e44000a1bab480036086dd8100006c80320842ec5000058809c08019990018b080a80800c11002d2080dc08050fb0221e882f0,
  0x5076c0012ac6f50002a0800035080003b241ced401e0cada0004e080c0ef0065948014036ee400284af5140020082ffab00006480220803a150136088050080049d032f6880940db8400012992dfc016808045d9003ffc80f002f9f400200218fc002808036d1006e4c8026081cd1b00023080305a0f70019c081d50f00070881d008001f350b988836a11f51400600e3844005004330c000a08120d7000450806808007cf006440801808006410062308012022c04007c034a4c008a3ff360000c080057707e0d8801e56ddd4000e1000043808b5080060803a670022b4801e08437050000688012315d9c00100a7281b00000c816428fda40072080043fa375b88028080fd9f001a8881320804e050289bc80600801ec700b61c81e808289190007cc814e0800409006c7880260803df3000a3c814a0867b6b000118802a566b64009c080017f01832c8018ae87ac0028,
  0x259fa4002a1805e80048cab588018e085481d0000448094bd2e8c028808089b30032c484dc0817e450001dc804c0d1a3c002408000614d33f48014256b9400460bc0280006080055139d3d4806208006830033888052080116350850c8008133cb40016061e1800800dcd08000c0868a59000050800c08049190235b880703ab01800782673a800f0367548006e236d8c00361dbfc0003c01f02800060800e7d05f2f4c0360291b0006608049ab00d5d480701faba400069c8b08007a453904017a0800eb72f0b3080785124400276623e7c0408348b5400a209e600002a09ece4007e0273d0000408000a715505880184ed308001e08044bd0046ec80242627340024080016f09be74800c080993b001614802a08030ef07a040803c3a5c18003208057770017bc800439381c0084,
  0x8000e90f6600803602fe8c00481d78ac00180801fe700228c801e246d6800320800fb300d57c808e8eb8b800140b969000760a806c00063bd8e800080ebbf80012213ff4000a08005ab5a0c30803c080dbc7000f788036081ebbf0000fc8006121740005040dc6000e80fb3700008082ec0900014080220800a93592a64802408001f3011b5c8048080249b053814808a0b13f0025a056f6c01560848df300017082e8080232702c960806008000e3080043f043461024c02b2e8001c080496d007e90800e0765740004d4b89c000608488bf0000608036a6f26c001815b76c005a08021f10043b0800c08097c3004ea8806c080244d00126080840ebc98001a08007db2e66fc800c0a636c003c175b7c004209a7aab000010800a081152500027c80020803347043be880ac08010b108cd608008080015b03985080e40819e77000da88004080010d047ac08012,
  0x816375002a108006080f7910009448004085a6fb0000e4801808086170002c480320803cd10195b880120801aff000fdc800c8128cc00160a2ae0003008006c50d9680801209e124006c0801733010d948084080cf1900012c8048080048b01c3ec819a028ef801d2080042d745c2c81260800f5901bd9884200800dcd371598800e08042730187b4801208116e7000208801e0818fb90001cc800c08004b1130b44801635e908006272d51400060811be10038c880160803139001eb4800e08008210024b0804208001a308002bd052e2d0018080cce9000224800a577ab8000808004a90213c8801e096304008236f7c8006601fcbc0078082e61900015c806c080092f2a1f2c801e0a53780012051c84000816dddc002a8857c000fa08002dd08003010093e50014080160f0037dc810216b46003d8080135d011410839001a05000c608054610035a480a21b45800010080010f171f6080020818f05001ab4802e,
  0x80262706f01c80ae085689f000068803c087cce1000020802e026b4400320e9e600018155230002208035d502da2c802a5ff50800422bc26c000e15cf08003608b88c002201eb58008008005654fd7888118080029378b568874c16d840000401a208001a08001192c10f4802210000351a6dc0800c7f41d8000e4266440018295114004805c554002e029130007206b28c00320320d800e4080078bc5f86080280418500056110a040040057d74000c2ffc34007e081386b0000f0802c08008a53544588046081d0ff0001bc80a88f86ec008010ad74000a66cfd8005c08911000760802bf30834b4802c50cd5c02700801c09001b2c85fa0801cb50967e88004068430001403da4800a8080085923b92880760e1984002a032e380030080062f0066d8800608021af0f573c800e,
  0x808cdd000320807c0800f95009a98808a0886c99000024813808011fb00156c8032080016702ed00803a0810dff0002348098081ad43001e4c8018080118d02e564802e0800161023d9080260aec44004210de00002208001330dacac8006081b5570010b080ea18cd8c0038051f140006080e3e1000a6080400800a13937620805008001c90239c0803c03fd5800a00806ca9011f88803208041ef009584800a08b29af00003080021df59c01de086730004a01dd5c0028088162500009c800c74727c00feb14d08045c04502000780805ddd001210829a3202e400220c2388000e1235fc00aca15b6c0018085ef6300027c80245fee8400260831e97000400800a1e8c1c000602b9e00006031164005408000e5045d5c801e08008f90182d08018dc0a40002a02ecd4003c0820ad3000744806608503bf0000d880308e7808003c0800059116f70800e,
  0x800209080031300850900560d012400460d1f10006c08004630414a8810e20c2d402f40801327059d24801202cc7000242e78f8000208002c5006dc48066acb7e8001c080016700ae60803e04a714003c0b2cc4004c0819afb0019748132080120d0500d082e857eca000200434e0006408002414c70e8800e577c6c004c1e6d7400200ade9c008a0801df5042130803c08010c903f908801e0800cbb07707480cc0802275000c34802e08061550017e880085ac4e8004c08007bb33b7c0802c082a3fd0000f8800c080286700a0f0800c107a2801420855ce100024c801a080002b08000530b3381005a05c29c002a080065515a50880780804c73019ce8804c01a1f0013287795c00e008809400160ff5a0000808020fb0dfe1080782b2e200046308c7c01a608064c1000c0880960800c89004c5481a8082f77f0008dc8224021554001045b3040002,
  0x80a5610001c080a81472b0036008003df003eb0801c058ed800120800b891379dc80660b38c8004e080092f036f9c802a0c1158003e082aba500007c80884ce5dc02fa0800b470045a8808457be5000b0080e1ef002350801220eccc0016080004f08001070319210008080b6330012b08066c64d1400540e6fcc005e0850a49000120805608289f90000c480c4a9e354000223a3b800a8057f58002809ad5800441324c0006a0800cf1172e3c800622a2e0001e0823f1b0004ec80d20802f83003480806c0a7ce8025468000029111e0c1c234638400e4200e0c003a0802291003fc0800c01a17800c80271d800c68588ec00d228601800280800f47109fc8801248a8cc0024080057700b4e480ba0ecec800a802a2b800ce084230500019480a813354c00462385900012602b74004a080285d002ac88028,
  0x24d5b000a2081674100082c804c1081d400540b19840080499c240034080083300b8bc800201ab60003c023e280004080d369004fe080e6085631d00031c809a080247f00066080029469cc005e08003d7004c20813810000bf1db23080a408050a1011c98804208059e90165bc80540bb24400a01038b40086080226301fc9080420808e69001abc82d4084d4e90003b4801abbded0008203ea5400860f094000e808034d3002c1081d4084f3750003d8803c22b39000020afb0400180800af30236e480467f70d00012080254f04efe48014080187104f86480ba080130d0505d0813008003c7c99810816e08002873383f4816a080006d0ac940806c08029d7004658804008198170000a8803801db58003408011f5048b70800e5df62c001c080cc1d00018c803208003e51535c8808e0811221001b0c80441ceacc00340a0cd4003804bb5400340c30fc019a,
  0x800e1d044e28802408011e7037660803c0804f2d000a18802202633400020807e670006a080a608003fd09faec802008d9baf00001c81e0076d9c019c0800b154e009c8176087e14f0000b0834ed70ca401c602fef8000c02283000080805a9d0171e080100f9300007208004070de5348020109fdc0018093066700001c805e080388f0007b080020800425056234801e02dcd000220806f3d0002048092109bb8006408005932ce980800c080061f005cb8801214baf400780829e8500056480322cb370005a09149ef00001480120838765000658805e0d9e9c001406c22c0010084743d00036c805c5fe93400b4080576d0016e481840806ff700612c807a0852a830000c882700390c80090aca018004c08024dd013020804208009fd1c4f9481683507b4004806dfbc018620f7300038069d000006043eac008808000d3097a7c802c06ac94007e,
  0x804d8d000eb080122e9b5c0046720e4000380800925001c90802e08c083300003c803c40d97c008c0217640046080042d31279880c006c2e8002008004d531cf28801e08874400040811a3b000774803c085e12f0000cc80e004b52c000613613000481478000018045c100022c9786c00540bf424005c22f60c00760800b8954e7c080c0080031d006fc0808c444158007e359c2404364d9940036cb3c598002c0be39000060c38ec003608019ed114668805e08003b9019bfc808c08028d500ade480160804bdf002d1880120d2174006c3c1f2c0014047464001e0267c80070ae1d280014080050b029ad080060803929061d548004276234005c08fe63f00002c800a08024c505e530804211682c0050055fb4002a0bc5a8002a08033d302320c80120ac960001e043f3c001e,
  0x269e2c017608068d70005e080280800fd3184bf0805003ec90011e07128c00208504a400461e1db800fc4e9e100120080011903c75080840fde18006c080629f008670807408022a3000c88811808004c7ca00988204029af000f00812c71000510800808000f1044b00801cb312580002232dbc00421783c000060b555c00ea0800035433520800c146798001c080af5d00045080e638a52400c018194c0064d7c3dc018817d17c028208008690936c8805e0ffc5400180db5ac00960891d65000030807408696f7000088800c0849993000050800a0800c6d0d00d48068080884300266c8004080ba5f00a2cc80480d85f4008c062b4c00720800a67176368809c0f7b200184080227302dcd8807409ef107000010800a0803c0d0086f4807e080215f0479a080483690f0002601e1f4001c080bcb9004df485f0080961f00043480de,
  0x80016f08001bb032bdd003001bd9c00101f5c6c00020e51c800781000061029c48801e257e84003c095164000c2491dc0052083534d000048800e08009250022b4802401ffac002e38be18006c584f10003c0acf6800f00f69a8010e285bdc0414080236301598480502b11440148081275b002454828427db4c001868131400100800dd3043734803c080074f0340a4801a20044000340800b15214ba8803e08111a300043c80240c2024001e0318f800660807673005a348034080dff30002f48006c271f80044080001f27a69080160805a010005dc801408018eb0011bc805227334802180c12080234a5c50001c00800581007080805007e220001c08647800380a3e3eb00000880122e0e7c001008009e3001ecc802068fccc006408003d1409d7c80260296600010080282100648080a408008bf2807388016,
  0x80082318c828803c08006fb1890608026080085916088c801c2fdf9c001e08053f50004208042080135d2ec44c803608f6d000aa080159100763c821611bd500016bbf25400680803103019454804608002ef028308802a08013f901bd8c803c0d71cc00a2080139d000dc8800c1b8100005408001c10599b88230080067f01b9c880285edce800ba08043070014ac80360813a81002b08800c08002dd00e0108012080224b0038c480140802c77002bcc805e080003b08002a1079cc9000c0800577c4a790800e080008b037e5c80041637c400d8080021d0080c4804a1df4b80058a13bc8010808046430011888018173fe80024080015b08004430223b1000808000477fe3e0802a080107b0f6ddc809626f360000698f42c001e949a08000a080026500c33c80260341f8019655c62c06540800a611caf94803007554c004e0800ddb00d4588078083b455000348811a26d5ac001a24fbf00042,
  0x8f650007e080032b12a7e4802406e59400780834b2b00005c801008006f1574af48054c09ef4009c02e5cc001e08000e311ac60812e054b2400702741640044080247d044d8c807e9384e000100808d5f00588080620804be902433481cc747fcc03c02ef56c0150599cc40024afc644009c08005511820f480feb62d98002e1cd5a4007a0810f570000e880240800907007eb080666489940012021d000036be95d40016098c28002c112e1000b43dad58004808103370003e8803a080c739003234800e08009a377d628800caa585000640801b9100979880260f8b7c0046084ccd50000908048682440000e01df44002470b6a40012027368007e51b2f4002a0800853001ce881a4d481e000961cd7d403ea91a4a000480804e8b009b30800408012af01f1e8800c08108230000f0800c,
  0xaef94c01960801fb500654080021562b4001c3f1ca400183bb85400365b2af8005a0350f40006080025100a81880500802be701e59880060a337c005a3fe1e8012c080a30900019081ae08042dd0018248140080154900cea4822808007131cc78c81b402cb74001e0c8520002008001b747efa0801e037064008214bfe0001408dd6c50000288004042d5000500abd90000a507da4001e0802c87016500807208abe750000248104082a691000b6c800470cf4400660243c000380800aa9006d1080480635c0000a502794002a08025d9057258804408c4d001060800b65023544810440535c03a80800acf2a1f848238024354007203bb68003005bc98001e0648fc0014080ec0b0017fc800c08063b300b624801208034bb000578802a080052f11b7e4800c084fb610001848064092e5c01984a80740032,
  0x539a000061757ac0042080b7f5009630800e36a2ac00105f4f0c000e0800f2505acb8802208015050032f48032080215b000850837608046b1006d2c805008007370456ec805e080526d000798805003a5f800160802e8500194480540800a6f03efac80060274f800120800683008a5480140800209199064806619b230001c0804229000678804454119000363245a4002e02a28802700801f0d002178806e0801069069b7481fc08193f100252c81140802ea50272ac8246100000d8073c080320821deb00008c803c0800b9b298c54804808012b30047b4801608b705b0000a88054c0b10000c808003730046d08010ddacf0000e080051102e934807e08b59f1000098804e08619b100028480060800be164de1080a6020a9c007e4da648001408008bf008a2080180cb990009602e54c00782b153c00e241efb0008c05336800300800e21053e18804c08003d715ab00828a,
  0x272140058036f3c0038080c0f10032548034080010d0374c48026080029300650880900ae2f80034a571d000781c1ca0007402ca38001e08002810bb60c8016080022308005570083d1000208150e90010e4801c19476c000c0801d4b047c94803008072fd002844801e04d6a0001a231274020e08003a908003cb005311009c080035500e35880c60802dc700063c83ae56991000300da790002a0802f6f0075e4803208234cd000668803a0802969002f3480f6030af8020c080377f0031a08052080011505d4bc8008084cbd900022c800608006470f49a0807c080314503df388002086acdf00015480a0044034002008000b306ebc4810008001eb17e1dc800208525bf0000a080188daed0004e080033d0800709008abd006c0802635000a3c80341337dc0020080aa39000194804c083f5ff0005dc80020860f1100003880c0080092fccb18882763d702c01b6b1592000ee080091d660ef4803608297370002b8815c,
  0x5234a800f602f2fc0130081454900336c804208b376b000018803008011d702ef3880800802327000d48810805fd0800a80800a750263a88132902f4401da08009a901f330815606b9ec0154079b5400089983cc001c080017f09d92c803045a494008c080801500a4fc8016070ad0003ebf5c1c001608000c7050148800e1e4a6c001e08009a3001df0802801a880004275acd40012124578004e2fb2b4000c08029e30363cc81dc08130910022cc802406e51c05400804c670118e480c008000830637f4805e0800f432fa4f8800e0809de700023c801602a8a000cc09899eb000018804408151c3000400805a080017500eb1c800a08012d10024a8808408006655957d08018c4b60000b4a539d800d408072c7000230814e6309cc00cc15abcc00380800fd309058480c4081669f00021c806203380000f60806719000bec80181492ac045c,
  0x8045ad01cf1480a24d6e80000c708978001252344c00548581d4000e3062800010080002f06af20803604ecfc024ec30598026808201ad000b88803c65e6b0003603da1c004802547c00780800a972302bc801e081948f000258807a9e43d4006008004690057ec80040802add0006e48012792408005014d8680022080041b11ed34804a0818a870013d080340801c090246a8806c0459f00048080002f59e5c0803e08001af05ccd4802a8f92f0000603749c00400868dfb0001448092884b4000c002d040010208112b700035c80b4080043f00a7bc81cc03ea6c000c08040b70011348012080006b080007f07c381001e16065c0044186d6c00e89bb6bc00660800ceb17d1e080840273480062174eb4014801b68400de080046301c308802a0800283080061700b2bd004a04ece0001008010af001200803c0938a310000188068,
  0x262d7000780c6de0009e0800241237cf48034080658d0035ac8672080e98300502880500801c5501079881848aed300006082b837000084801a08005d1554510802201f53c00680277ac004cc41fdc002c08005771aa31c802abbbf980022080125f3b490c80384946d4005488c364006003c9ec00ac080665b0002f4802608cfaf7000028802202004c003208118cf0003508010087343b0000f080484296c0003e2dbac40058080079f002f6480e6080397d0013b880344384e0005a1864a400380865339000154800c08001f300d4fc804608025f70015d883fc080004328b2a083fe040cc4003008b46c002a6a46f000061d3c9c0028086e55d00003c804a080042588640080c608043af0470b48016080b6ed002b38801403046000360cb3d400a0082e8eb0000cc800608020c5001b48804408285bf0001a080845c2928016e0d1ac4001c,
  0x80091d00e770800412ef8800080355e8008e0804be50021cc801a080085f119e4880540802b3f034360805a080170f00ea8c804201cce800520801025275de4800808051a1002aec8040080015d080024101b805001437a81c000c0a33b4000602a6e8004008ef947000018801e032214000e01ad70004208003fd010ab4807208029c3001b68804008002330dda7880a808003f52c12588030080586d000648807801b528010a03f83c033017170403c408004eb10ccbc801a08044fb016288802a08671c3000044804c0800ed100474c80a20800cfb0a5d9880206be0580034046a400086081aa8f00092c80c476a7fc0042080066501abf880a25a9edc009c081aaf7000fcc80560800013c19b80801008015411555e0800808003fb0038b08010086c779000030804e02820c002608074e7009358801c74f010004ab440f4002a0800bc3333908800a3ff924002c6bb16c0016,
  0x80076da2c6ac80060ede38003c0804fff004610800a0dd154000e034ca000e8080013306b0d0802a08afa8f000054801e027f00002a0800e8f0049bc8008080008b053efc802e08004c7171cc08054080280709e9b8803edbe2c40094080c43300024c80500266d400ba080cac3005860858608000b508000df050c7d00120800043184a7080021fcfb40030d4777c0078022ed40094082e4fb000054815ead4578000a09d9bd500000c800eb364e8006a048fb4003e08018ad0059d880d208068e10002e48066080a6ab0064d8801e08093550001fc800a08001a50efc58800c0812dcf00012080061c8d74000208002ef08003cb00de11001606af5c005608001610200f880300c5798005208004438f244c8054080064900444c800e08003df014c50803621f97c001c080063d0030fc8066080038b09ff00809e08027af01e0dc80b8080022325e69c84d4030bc4004e08000a32022f083d808032ad0007e08038,
  0x82957b000a14805008005650511948004127f74004e080034700a9688006044d3c00060419d0000803344000100daa60002c044ac800960804339001dcc804808001670da68482260800d03008940801808003050084f08090080061f004350803208365f9000274803008000d303d00480340803941038dcc821209bb18f00002084ae0caa94003056517c003808025f7000dc480720805197005530803c0864e73000128802e0ee44c0014080a28300b50c801c09bb8c0056080052f0fc5b0801008001af068bb0801a129314007608001b127b970802028d6b0000a080a44d006b1c80d208037ab003408805c01f640004c36a66800a40f61a00070080003b08002ef168c01004408041f9033488810e08004c70085dc8034021dbc001e0a61880078021258036c080436900375082a2038c44000608006f70029e080400843d9f000060800808000b3165af0804608006fd09a7c48038,
  0x804e0b02947880f8082f24500005883403aae080264080a079000540800c0800239006bb8819808000e50800335023b9901b00bc9e80060080064d0441d8801e08000e9080026b03663d00080800d4f0a4dd480060806781000d0080300439a0004e19b5cc0004082dd3300009c801a066328007008000c1024a08802a08023dd00e60480140800aed07534c8004787d1c001408016252dfee480240678140030c304dc001608007bb1491d8804e027fcc001a080069d002588805408081bb0016908024288d78004607d43c00500802aeb005f74809012103c020a04bb38063c080131903e7b0809608033ad00049c80640800611004bb480660804b0b0280b0804e1bb9940030080871f0002ac80244692840006059c4000660800557006bdc800c07c5e4001808000c708000fb0c5acd002a0800151022a8880020827db1000124801c894dec001e080010d06d920800801aa700010080032b0091b08042,
  0x424c78004c0800b11003630802c08243b300062880b4038d70008e0857c890002c481ca08004cf003fe080de0244cc01264110e800100e27280014080354102ffb08022080b8a500117c800c08037df010cd4801e03b808000e6808fc001e022660000608039cd00850c80040806871001974803ccf8cf4001203d5f0004e08017411f296c8002080015d08001af04bd31004c08176ad0000d8807808002413cbc8880421ea2fc00300ca8fc00b608045ad000ba8805408030df000d10812408005db071d1884800800305151a8880e60802b31002b3c806a19e5b8009c38e35000e00804aed004bd08082081b6cb0005348038080289f00259c800408000ef2193e4806e0800c0b005ea88054080505300bed0800c080428901b7488018082c4350000b880340806b950021c080020320240076ce5950000e822c1c0024080e35f00035c80180800301058ab4802808cb38f000024800805212c00b2,
  0x8004d500a2b480840801795001d0480860801e2f0080e081f01b48c000622205bc0148080150500729c808c0376f400280800d4f06faa4803605dd08002cc6a5400048080151700631080160f710400a80801b410b81648014072d940036080da29000620801c0800dff043398802608001a3011fbc803c08b375500008c80520800ac10fd380812808000890297b080060801867034e64801808002f90229f480181cb64400c608001f300a988824c03b02001ce08fb9c000a431d90001840bcc00018080bc8f0046b08020080340f008a7080d20800649021dcc823a08003d722a3a8804029be4801d687dd74001c261e6400560801421000cc880163cbc34002a1f55580026036e0c0078080dd9b00463c801c45819c000e0397b80070092fe5100001880066fbea4003e2940b0001608b91fd00008480420800065c7ce0084a00e9140006c,
  0x80055d0038a88022080723b014b7480507ce4b4005406b5b4015451adf404b00803bcb009ef4810e5f0ef80044a29770000cb5f618002e9ecbd4000e08085db0004c0806c0800133080020b02d849000c0800305080069d005631001088c950003808a6fe7000040800ad956cc00620559580084080173300af60801e17093c004e08004a30ab4b88048080095f0a9ac880540809b5900067080a213dd14008201b468010807a898007e080e521000a8c806e08033070037a0800408001af00bda8801a080815f005ce4803026bea40006064f58004e08020ed000e84809608640d900007083cc082e0cd0004b88270034c28000c0ff320001c08001f301fff8803c100470000c0be8480072bf8a94003247f650001c2001a8003002abe8001e081b4a5000f3c8002080983b0026f88030042298008433aab0000a4f83e40384,
  0x1d17f800141a513002a0c41b1001f202326c001c080009d026bbc80ae080d32b000468821814d47802500804fdb00160880440802fb3004ee08108080008b0800191143ff10006053074004208010bb0013c0801c0800425003cd88002275e9c0028080c8ef000b348042023370001e1dbe24003c13347c000808133330011cc80160800125080013d090241000e083a4c500023c800a0800f4700f3f0805408014cb00f1088024080038f86e1a0804a080039700c6bc830ca19e04008808005ad04dd84806209544ad000020813c080001f08000b30bb27900740800f0b021dc083e408016d30b286880540800ddb001790802e021174003c080007f22c464802a07dcb8011404458000140804d8101bd48801e08006ad0315a480100322a40024080016708001850156e500020801e95002d70802a6cffbc001cde0024002604a3a801240800d8b06903080fc47d7380072080244d00569480064bc1f80050,
  0x82a3dd0002b0801205477c008e080f503000510800c0822159000408801213b24c0084210294001a08018370b0018805e05fff4000627de90009e058f9c000608008dd025e8880a611c22c000c0801993057564800208041150023e080ba0267dc00341df0040012100003d06afe0805a0800a750016bc8014180000b9dd6a48040a6a4240062080125301718084e00803ab7001cc084740848b530000c880281f6b48000e36ac3c0028080024100b574806805c6bc0040080044f010a1c8042b741280020028f2800700c808800500805aef012ed8802407894000344a4d68002a08006bb2e00148012080003508000a720d961001e080c56f000474803008033a30007ec802c09645e100001c800a096c6e500001880060ec72400246affbc00060adc28007220c55c00180f8e740006039e2800247ca970001e080077904b99c801e,
  0x8053ab00142880120802359023a9c800209754000364969cc000a93aec000300800abd001f208060080092b6c5fa080386339b0000408003d102fbf880022c2234001807b1ac004e04293800ac080020958248080c20802479016ba4839008006fd7df8ac8408080019108006d9010715001608001b7008d6080303330c0006c1c4148004e0825763000444809808002775d85048174080040909dccc801c0800869049c148012247d88001408015cd29809080280800773005160800608041bf01196480382557240030084a23f0000ac805a0344b0001608000ad08001f3015c0d002a0804e85003c90800608157c10002c480de080042d005028800c080123721c570800c0807195002e08800821c7780016080636d001a9480c68e4af0004e123dec001e080006b38a108807808001510f5f288068080a5850002c880f4080028d068a908572080af570089cc809408000a711c13c8086080048bba7378807c0cd9800158,
  0x80159700198c80328f8b58001603863400840800d550a670480080800ef900178c80060a78b80004080004905b8c080266c747400180802bf308890480880b421c00200808af5004364804c080033d2710d483fe080274d002120803a08030d7003c0c8068062044008a0203c80148080189b04a77882520805ba3000dbc80ba086d1bf000120800e38308c002a0807705000dd0800ab8856400246a6cec00503c79cc000c080249b07138c801607443000080800af30b7a6080240802173048bf880b8080391d02152880560818f730001b48006124c30004208000651bd49c807c08000d313b75c80060667380014080003b055f00811a0217ac00420802345024ae880fa2656a4006e08019c70017f880cc08023d5047aa0854c0dd3a802aa0808077004524804a07556000ba08000e502849c800a086dc990000788012a1a06c000c0397ec000c0827a93000144804e,
  0x61b65804cc123360000e3171dc00a652a418001e1993bc000c080015b063f0c803806e27c000ca33964006c05719400f60800125021e48801c0805d050152a0808a0800b6f0026348044142cf40022080006d028d40800808ad90000a08005e704365c805a080096b01d088802abd150c0164080336b01f15c801077721c006c08c78400ec080050b089654802848c33c001e080819d001110800636c4ec00300808843014ebc80080d235c005a08000d308001c9029cc10040080158f003b40818e089d7570000f480d2080b10700a40083b20b1a1400200553ac00160802fed002a9080a8081bbf90005a0800e08009230291c480405762f400c263fbc000640806e9f002898815601cbe400bc0800dff42bf848082296130002a080b4f7003384801a08075fb000488808e080338300e16c80926e5f1800049f900000201ec4c000e2,
  0x80031d0bd240806679f4ac026a0803581035160801408099ad001018801808010e700b28880062b29c4002a080d685000178801208008710037b480120802033000f20802a12064c000c12b8cc0076080033508003b30054d90020081ee2300018880120c0ecc000c08007090121cc80a208166db0007e88006080148d0e13d48046080125f00cf30801e08001910223bc808006e6ec002208000ad0ab1b08074668e480078b249d8002e1be6f4016e2819a003e0055b2000a80a7350003402a528003011f7d8001208002cf56d864800608000710b8c98800e0805e21000304804808000b3272f5480fc01f0ac002e0810349000918806e089431b0000448066082b60d00055080f408001a50120d8801a080111503e864801e094271b00002880306dd4f800100800a9915d09881760804b65000ac4801008067130052a48042080006705f5c8800cc822f00030083c6550000f080860c14ef500000482a6,
  0xd86ef4000808caa0f000034801608001a34d4d3880620f7124000a08000ad08009fd014df1007a6e42a4005208faa80014080193103f490803035fcf0000c027c5800deb94a6c01c033fe1c001208000e508001a50235c9002c03a120006c0800ec30129b8800a08009f7002b148138080b66f00246c80540317c400de02f76000200809283000fe0808a29983403480895dc500008c820a0800d2d25ea788060157dd800340802065006180800c08031f7000a68801e1e95f40006080014b034f20802a5d2e74005c01aac4007e051278003608489f1000044803008033d30005b480d207e838001e01a98c004e058690002e247e3c001e10000b305c5688026080484700254c800a08a1287000018801e0803b590404dc801e08005f3ab5fa080c00801583003ae08074aff618016c080041b2888a080305f04c0052e08002690c798c80cc0801343002b2c80c6,
  0x840a8001441bae0000408007cf0cae788026cfaa5400880b595c022a0f3c88006c08024d7087f5081201377b00070080009d072e70802a0801565070d34802a080263f00655881d60823a4700098c80be0812e69001e608042080008b435bac80080865dc00ea02ff7800461eb3f400500801231000f2c8048080041b128e1c801c0805afb02364c809c084c6190000e48192081507900016880f8dbd118023e084ce6d00008481b6080006d03ca50800208015cd00212c801e124450002e07d004000e020ed800480803f670091d8801c0873300012080064123f0dc800c069ccc003e0810a41000128801c08013930293a080600826189000060805c140758003c08432d7000050816608003d100474c8182080a3fd00116080be026c0400787c737c010404b994009a0819f390000a880c208028d906902c80600802635043a9c83ac08000c702472c80b6082569f0004108046,
  0x8302ef00067c801206f91000100804c610003908072102564008408001c195874c80205a76cc0024019f7c0028080a7c9000c9c800e0c03b00070604bf00170099a66f0000108024100048100a678803408cbe0026c02a508018408002c50438c080aa0804d0f0002fc800cb0179c00cac5d9c0007e0801669006f8482a80893ec5000074801608006b914ec68801408041110006e0800a19bedc00e00801ab9003a64809a080cab500121880e0080afd500a8b8801208068d700ca1c8018058634003c30a4ec005e080049d012ab08006080002908001610c5c65000e08026f50093b8800c0842b00054080558502f758804c080244d11067080260800c6d0aa45c80101499f4009608007270075d8808c081bd310004a080dc037f38007e0807a4b0031ec81880443bc01840821ac700012c80c0084315f00018c8150095493100000c80aaaf3e200048c517f0001208550f700005c8052,
  0x3e7940010159a74001a0800517039340809c08002dd008d6880c0cc3578004c40d610003e020e0400580800191017eec80200800f2900413c807208001c1080052f014da10004050658002a0800c110124bc8014d7c4a4003c080276b0053d4803408008f5010404800c03d61400f0121a0400e454a104001a3760d800420d079c00a80801229001f9c8142080006d156510838408766570000d8827004c758016218a4c400200810321000a54804235d400003c0803091050ac8801c08eb900018080015b03b460800c0800251033648803808003050070a8801e01bea40016892a7000200800dc90026f08018051940009654bfa400420805e13000e90801808001853090208040080006b2b9aa0802608042230017fc8048112c3c01720800599048f6080c60ca38c01d024a0640108d63e8c00240d21fc022608003ad006c3080ce,
  0x8029ab001890800c0802c41000f7880a2080070905edc48048080040900ab6c8012049680003e0805c75001f3c800a08023590064b0802408000890800191058549002a24ce7c004e08010f1057918800208d79a7000044819871e454004e0307d8008e23ebb4005423a8c4001205b8000026080220909649c802270e8d0023004573001d20800a4921c99c806c0485ac00a20800a8b0096f083681bb38000840ee828007e5df3f4008e080351d033f608006080d199000234809608003290c2f28800217431400722fcd4000060340940030080026b00e764802e061c68000805a778007e024d6c002208003e503f0d88030021e58004403dfc00006026684002e2a820802ac08004fd02478085cc080281b000c98800c137770000a0823b490000b480800895f8700001c800a04b3a800185b3e1800060506c4002c,
  0x1abd3000a60800445900c5480980802a83030ab4801006795c00140805a5b00686c803601a8c000a8080009708001f3054d31000c09eaacf000008801c277860008a080040f0090b481460490000054080049d09c9b88016080055d022ac4805a0cea1800721ecbf400180801ac900bb1480a404cb2c029a6346b8026e08004eb601bfc806e0802f5705429081060815061000144802a08103ed0008d08078080010d01f020800ed16aec00360803dcf001318804e08007f7c01da4803408247c10001d48044080f293001cfc804608000e3742d408084080121d072a98806e0803e87000a7c801e0801993124d2080580801da5006bd080cc08079250003a8806e09e2fc005e08036d10015c0806e2062940004080012508004fd02427d00b60d907000a881bfe001e0066920043e080416b000a6c80f6080366b040348802408009ef01c930800408001eb014298800608010c9001824800e277300002e8244fc008a,
  0x3ff080072084f17500004c802818ac5c00200802069000fdc801c3e5c4400b608013d50731e080360e6434001c01fdf4002a0801c190151688036685cd4014a63f6a802cc080804b0050908006087508b000064803a080071f0045908042ab5a240014031e140040053fdc00900800517027b94808a1b9270026615f46c0022080028700bb20802a16461c007215fb880062082481b00064c80060f1078001e090d9c00164bad700026783d3400362bcb2800120225ec000c573d540052082daf30001f8803c05142000b42eb1c80056303a5401bc06eaac02a401cee4003e386930001c2151d8002c080af9900094080be0276cc00b408000a30380ac8240081063900387c803206d948000c6e77a000700800d2b01320080720800d8101428c800e0317000048,
  0x5a0a980006080003b055e24814a08003050333d880c81056f80214080003b047eb081a046cbb0007e060944001c33bab4000608303a3000270802047815000400aa9d0004e3cc1a4004208009c75c4cf08042042a8c004e6ac7d0001e08661c00240802a8b002ba4801a0b20da1000008808a0fc53c003c180cd4007608a0c002fc0808b210084c8817aa8ec5c001008017e90255cc805051f29c00ba29a920000414a7c8003644fa6c001a08c198002e0884bad000024800602dff001ac8cd088026e080010f02e11c804e0800edb041ac0800e0f27f4004e082364d001298805836fa080024d82eb0004e080118d001524800808000c1020c74801e557dc8001c3800003944c70803c05adf8007808022750ed1c8807e08001f708008bf0088d502ae0802e0d00b590803411be78018230869c0006,
  0x8067c10002a8801e080049d0fdbec800408000a7437d0c802408016330050dc804a0801bd90ff8388042c2fe840034074154015e082946b00022081a20421bc0084080062f0f55bc8008ad4184010c02f0340272069998000408000e308002dd01b481000c3adfb80008032f3800de080576100049c805e1333e00018080637701af70801a0d420400100865d9d00012c80cc08005090176dc800896af9c006408000b3537f848074081ca510000ac80c01e9e8400960808d79000988823e0800d210028ec8120080026b08002770072e502720e63d800660804bdd008c148048080402100347c81c801d92c004608259910000c0803643d724001a9882a000289a0770000220c3bc009a08013af0062b880600804789008688800c2190c000020800305c428248064099e31f00000c806e1207d800d2082a60500028482526ef6b0002833000000840802c81000ca88018,
  0x83d47b0001e8801e074bb40042080096b001ca8802a088e47d00008c80ae157d78004608c423d000024835a1b67680168031938000c0962889000030800e42a81c00340800139222054800e05b1500030081b0dd0008f080586046e00008080017f0d2950807809407a90000208078993e9001386de5c000ae6639f400f0081fe8b0001b482040802527000e24807801f75c0022b95ab8002611a6bc0046329370003c0c3b2800120832b030000b48026086191b0000f880ac084b9430000f080900802e370496508128524a4002141fae0800021dc8340030081309f00110c805221ddd00180ccc3900018059460004e08033eb02bfd48096080162500f52880020856cf3000094805807595400da04dfb0020e0800133026b1480aa08026690043c0801208039790026ec801e0801069004760808408cb780096080010101888c8042,
  0x807b8b0003f0801208007db00f6cc8002028148003408302f90006c0803217894c001801b88400180803e0500239c82380227f400b6080fbe90015a081360814d4100027c80984b89a400ea052ab000dc3073680020080006d031718800c08000c70279a0806008004a9576820821c08031db001c1880220800d690ceae4806203f8e0000c0801279066f68818c03c710002808037610125a0800c081e83b000348805a0801b2508082c800c0800a85016b24806c3bbf8c0036055ff8007408002771c4710810c08000e5012b5880c00aa0280002080013708001f7029e9d000c080040799191c804208055a9004df8803a0803a6d05bb2482160490c800fc08005db7311c08042cab87c026408012af07e744807404db9c000602b30000240814e67000de8805e08001d32faccc800ecb55a000665399a400c0080147104519480341f0014001e76f1d0001408010f107a4088030,
  0xebb6400d0812304001a08001010800761012a89003c080970d0015508036066764006c080065596bf5480a008002bd0d398c80320802a9700a98880ee16857c00980ada3403c00800683002cec81420805e07001c08800808012df002f08800a080045d54e994800e0876db70000988018082f1d100090880049affe0000808017b90176b0803410dec800440800a7b209ea082621faff400120645a8003206367c0022166530002a71db34004a08c4061000038804608008cb008acc80ae08016c300e2808032080458f00ddec800a2df4f80012080046901f11c804805ac84006c080003508000df09aa4d00e416f1dc0002080d23500073081c034b51002160f6c24019a054e50002408154d9000f38806408025cd01a340801a080087101f2448036088017d000020800402800800200353c8005ea9b18c027023556c010a08006490422f8816019a4d8000c,
  0x800de71d01f08018080033705cb80801408107a50040b88042080002b08003351eafdd0072080040f06c3d08058995dc000e602db8c00460806d3f00a5d8807808a8869000048805003a11800820800593003ec480ec02d784032a035678010008003dfd47cd8809e080073701e5e4802a0579e8001208035d505c4ac80a608067910222d880e6086b1290001fc806005ed74002e080065300bf40802007fa000070080122301fda08050464480002206636c00320800905002018806a08000c70d11e48018080035f00a5248006080218501ef1880a833fa3800d411fff00096089fd1500001c819608004810d5138804408323ff0000b081a8082b37b000360821e0cf67400300802be700101c804e08002e70230c8808e080037101db74807e6b0910000c08004bd00ccd8805408f80cb00003081c8080160f025800803e4f11ac003a0800e95005550801e1ea35c003208012c10e6f508046080071301622480a4,
  0x80009506326880720bde44004c1c4bd4000e096a64700002080787d563000060c358c0028080109d00899480180800c9d00149484a6282bf800e2080019108001a30191f501c41b75f401b40800b2d145f2c800c18a8e4006c080035908003970066b5002a0800013b749e080620802ce101d014800a3825a8001e2fb734005608000a301bf208042080030515c03480643b6d0c0002080148d0097d0808a020224002208031d5006e88801e0800517265e2480182fae1c014608116ab00430080180802ff503a4f0802a0801d5d004f2480825c28a800840723f0001a080048b07039480f0080e2870001248156080050b07ab7084240e305801d40800a2108604080060593dc0024086627700012c8044283b2c004607d74800380801565003938807c08050ef00099080020868edf000104801e080006506d790803402b758005002568800168f6d3c004e0809a7f0002a08198,
  0x8014b7096830809008c6f000281cb0c000020828ca500005c800a035238001e08550f10000548080080033b004bbc803408005fb009e64801e26e15800440800a49006340810c0817ae90009d8842608001a311223c83a80803635005484802408b674003608001c93183a88002080004f080013904c57d005413f25c00360801da5049040800a01d55c000e08836930000d0800c061df800420804a8700d64c800a080014b57c7e0800e0c1e86b00000480540804c0d0009dc800c08e4a400ea0801f49000bf0804008009a3037fb0809812098000b40842b75000118801c03ae60004808016b50b66708012d811c4004a0aaa1dd000008802a4db39400300c7f0c00ee4e7578000e080e837000f1c80420c10e800400518b80030203a4800321cadd400880800827aa7144809008019ed024a8c8014084ec17000044803a1dfad8000e64195c001e3883000024,
  0x1ae920000e54a8ec000a0827131000150809607a55c00782cbac40006082fc7d000318802c1a19d0001602b47c0032080025100f260802207d6ac000c06723c043208007b52d0ba080365177040002080035956b490801c100000dd9f1b8c01e09c1a4000ed5032000a2080640300b9448040080078b04f6ec8050080010108001c10139950064080365906af14801a560980007e04a45c00700807f3100df74801208030d10016808002185dec008209817800bc496600001e0800bcb00ccec8016080509300157880740809d150024d080be52e4ec025a09088002c402d1d802da6cbff4001403773c00040800aa913701c801e081f92100136880420803c5b001164802c08008e1011204801208004eb94ea58805402cb70000605443400d00805071000624801e220d28002a0801999007a1c804a3f32e000104c37400008,
  0x8059ed021860822e08011ab004cf4817a091cf3f0000108162080018d05462c802e080012517e7708042088834300008480180800f6700705c80020801069499a08800420faf0004e0800b89a487f480443a5a840082080094d03031880b4080006708001330230a10104080a10b00020880d008024bb0b6bc880d40471d0000408cc2290000188024799500000e080cfb5001544802802feec009c0808f2300288c801e034620000808006d36d5890801e0800a1f07d5248010080018508002870129fd00542dfb3403a208005fb00346882b808091f1001c6880260c383e5000004800c08080ad00af548082080062304be70801a31dcec000a108a38002c082395d000070803a182274003c0a226400500800acf001e5c8048876214009631dc4800360f3344001e080290308bd60809a22f2fc00625e620801622aa574021a0802c930010508164080364f006208801e83d5d40018019f4c002e,
  0xc383c003408001b14460ac80ba077f8800c60804ffd005ea4821609f9f000442cb168028e1f287400ba08040a30011a8822002a1f8000615a914002602bcc0002e08018431d08ec804e08004cf2cdd08801201dfc4000204e3a0001c0800aab00f168805a080357701352480120802f830049508032044824002a080001711564880c01578e800240ddd7000b4080017b02916880060807b9b00dc4c80540865aeb0000a482b604f8d8007e080085d02e01480b4080483103ee8c801e0800d790824b8812646a91c014a08006c5061b7880b6080dc510058f4804208032b704869880160d520400aa038e18010c08009ebc5490080bc08001d308005a70105f9000a0800dbd008cf4803c080165500de3c80246de7bc001a3d2980001c08000a70880388068024578007808004d511bf18806a0c32dc000e025588000a08028310007ec80380807c6700bd2c81da,
  0x3cee8c00e012f95c00600800eb7004c9481ba264cd800fe07254400420219f80034027180002a08084af002b14808008ae1930000c4800c0843eaf000044841408018a70d313c803c1d138c000a0800059080017b06672100382dc610002e454fd4001208000651b2310800c080a511006888800c08000e308001510c1a41002a080050b00672c801e080092f0501f080a83785a000240f100800ea0e58cc000808006d9003b24803abe5cc00056161af401b4021f8400c8080a7e3003d7c80a80f576400040231240062020800031e080179502f05c81e4055b9c0044d2959c00b4080922f00166c801e0800d130ed67080943a3f080048042b580012034254004208005d5028cb08062083ab250004f4807808036370005d48046080109d02b290801208036d10018248086981e00002408038d703162880a008016bd0028c88018081e3a90000a88062,
  0x41f9001a80800871108780804802c97000083613a0007834d2f00022080080501d49c80260804801006220803008000d308000e32fa101007c080006b08001df08bc0902fa12c33c0204080006d141dec803608537a700006080240805f3502b3688008080110b09bdf880220ab4a5b00000c80140787640058080a70f001af4804408005e7020f14802233636000080800c7706a81080360397e4009409482402ea08216ef0000b88040025a280110353848003c02a070001808001cdbf96208042080153703769c8028625b3c00ae08026ef02f97080cc14029800080296a800a00803413002b988144a37100006e053f2c001808051170009f4802207ddf00012480abc00c0357b64000802bda40070080010f02e1f48060,
]

theorem S0 : RSFrame.seg 52999904000000 52999904997740 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004141040010411550115441451510111155555515451514510451555511555551514514551555550515554555515555544555555555514454555555155551554515411455555515555455515555555555455555555554545555554515555554554554551554555454555551555515515515555555515551555515555555415555555415555551115551554555415555555555554411515555555555555555514455555555555555451555455555554555415455554555551055555555555555515415454555555555455555555515555555455555555155555555551554555555555551555555555555551555554555555555555555555555551555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999903991808 0x0 D0 7588 = true := by decide +kernel

theorem F : RSFrame.finOK 52999904000000 52999905000000 52999904997740 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004141040010411550115441451510111155555515451514510451555511555551514514551555550515554555515555544555555555514454555555155551554515411455555515555455515555555555455555555554545555554515555554554554551554555454555551555515515515555555515551555515555555415555555415555551115551554555415555555555554411515555555555555555514455555555555555451555455555554555415455554555551055555555555555515415454555555555455555555515555555455555555155555555551554555555555551555555555555551555554555555555555555555555551555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999904 * 1000000 ≤ n → n < 52999905 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999904000000 52999903991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999904 <= b) (hhi : b < 52999905) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999904 52999905 RSData.cov b hb hlo hhi
