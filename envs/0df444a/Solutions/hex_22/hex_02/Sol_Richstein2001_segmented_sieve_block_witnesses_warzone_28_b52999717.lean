-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999717
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:42:36.874627+00:00
-- url     : https://prove2.me/submissions/f5b69dee-3458-4320-9afe-9cdf95cc7ac8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999717. Every even n in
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
  0x86ae4d000030804a080223901c5048082080050b005388800608085fd0001bc801208026c3038538805a74397c000208ebbf7000070802236527400600802c870025ec803608002e7080049300c7e100860801d6902cbcc807804493c003a106cb00020080346d0020b080d20814a47000274856a320f48038a06b8fc000a0800fb30012f0804208004fd1c8b94800c0e38d4003008001a59ff36c8032077470001c01f548000208006bb6b51d4801c025d3400a2080193102113880300801b4700580880029dc45c000c0810cd30001248010519eac0002080024195f94880180cdc28002208001512264ac800608003a100ea1880140800463007f10801007f35000300ced3000240b914800362c613c000c081a0830001a4806c993b6400669a86c000440259d800ac080018508004eb018ba1007208075d9000534801a08087dd0002a8802891cc38006e0801445000c4495d2,
  0xb623300030080119b09b330800c0965223000028817442c9b001ec0ac7a80012025694004e0800a57a6ff18804601a96400cc08004bd0358ec818c0874fd500012c800c8235e4000c28c41c003c0800955003594807401f52c01061e26a002c4a5124800ea08003fb142e3c80060a48f80014080115907fc10801808113dd0000e0807e080044306e80c80045bd37c002608006cd04de70802e0801073004944800c5b089c003208035d5002698809a08146510002648062080048100a600806608001a501608480040b9ebc001a4d48180012080863f002e6c803c0800abd00b2e480c60a7710004808029e30b45c0805a080560b000cec80700ace57300000c84160805c330002808144039188019080c38801d008aa4d1000038800c08000ad05456080040725280018362148000e08233d50000948012043468003a080103d00384c812801d0cc000a,
  0x804423013074807a66d7d8032a081b3d90002b480420804291002290803441d40800140800047080020b099341003408076b50007c88074b54750002808000ad01d0a08048081b9dd0002d0801e7a3c1c002a0806b8900af80806c03586800022c105c0046083981100004880da080322902812c8016ac41180062080064100283c80340801b2f0017f480263229400058080044559c9d08002091b04008e0801df915951082ae083598d00014c805e08011272ba0b880d8080097709d188805404938000448b1398000c28bb20001c08384430006188048080204d00be08805a080f52100422480300c3a8c009608b9ad300007881ec407a00024c0800dff00106880120806191005ebc8050117644000c0a29087000014812616f3c0001e080031d03f9f48012081cfdf001460809c0803263014218802a080708d0008fc803c0801f7b01886c803404362c002602b4f8001c080c4570002108020,
  0x566e8c00560802735037120800a14f46c001e48e25000b00800ed10033d080a6080510d0003fc80cc0802ba504494c809011fd0c008c01d3740036080004f0443c8801e08023c9017f6c800a0802e97000af8803e1259740022080016f7c7898802069f3e8000a08014a10016448026025d08001804d54801ae0367bc0044080285d001a54826489f4ec009447942402b412cc7c004c40553400362ff6b800080827f35000a28800a08041cb025a1c80260be8f800be01b32402583ce3f4002c0355cc004808112cf0036d4800408028bd009b7c801424e42c0010912204001a080042d03548080360809fc1005764801c080013301c47c80440801fe7018b14807c01f47c00127a803800c60818c89001e3c8062030968038a08043bd0006dc821c08022b701e7ac80060800c41002e9080c608001cf4843cc8022189e400012,
  0x8002ab038b4480140806cfd000e748028080005329e1f4800c099639300000c813e080008308001b106925902600674d800280807aa5004818807216f434000211956000600801807000aa0806c0804adb00e5e88156080110506ad2483880800aa902ab7c8050080170905a01c800a3fbfe80036080011b03e8ec800e08004431ad910808408002570bce18805e0f4d4c005c088884f00008c803008079250007848024080048b004654809c0816c670014b4801c25668c001e0801021005f40800e682fac00763a28e80014080aa35000eb0805e08102790013d4801a06bc600082080051b00434480200d0b3400b2080020b08003970151f9016208093f70091d4852e080127d128568817c3189e0007818d5d000120802bfd006d0c804207775800122d6e9c0006295498000c081a759000500801e0800059080006b08ccbd008208013930be8c0803c080c7fd000348802a080b01500063c801a995ec0008408003d71cd8888016,
  0x2f8ac0006128380002a0800eb70c524c803c080329f008fd4802a08000b513d060801003ccc0002a067b2400540802821004bfc81140801b91104dfc80b4083c49100012c80620800971005dd080a008007d3a5c6f0800208005c90517ac801801e5bc003c08013432953ac806a06e730006e0432c4004e080071f3d0ca8804806fd8800840800751099b208082080003d04bdec806c14e86c0036062208003210c1d40010080007f080016102b23d0030090c5ef00002480488f4abc00f008003d7421bfc8192080199706e2208020080184d0009e08072080089f004e8c819e0832bfd00010080a8d17950005237f8cc03f20ad2d710000088006037cc4000c15b0bc005e08004490f33a880c20800dab0023ec80162280a8003e34a474006408388130001d4802a080649f000300801a0800581004a74801e31ee30005804c56000360d799400626ac0700046,
  0x801b9d000cb4800e08068570044e0800c0800d3d00abb8806602851c00344398fc001a56a860001e08009d9985bac801208013ff01d680803408011150386588030080217d006bb88018087026d000198800c080187707d4308038080003508000ef3c6e0100d608001a502eecc806c76fb84023a092028014c0800185030f1080ba141b44001e01dec0008a962fa400220803b21002d1880440b9aa00058167fd0002a08001a31cc9ec80722643180212080319f0281fc8312021f7000543d48b8004c0800dab13fbf08008086fad90000208016080018d5172b48018080016f08002a500a73500680800ab543372c802e10000590a3a888044080134f0d2b5080280801a0513d7008008080040f003e30805e080048101704c80600800bb961f9a480540800ed52fa48c80420801981001068806e08006b9232d3c83460801bd902b0e0801e07ef9c010413b89c0016082a9c5000690800c39ffd8008a01c854005c,
  0x63e640038087fa400420f82b8001208a83c000a08012cd00a8f0800207accc004e080358f0008b0801e080f12100016c803a07e90002480800907002390806a0801c3d0048e48212080431f0004d880fc0800805798f80800c1cf478000ac47664002408000b52d0a8c802a25e348014c0804bb5005060834607346400480800841001bcc80380804bdf015c34800c0800dd3001d6c800a0800827230808801e08017950366248012824bc8001e0802141012534802c1bb74c00060807dbd000c588048080100300ba98807e038f6c004825e7fc003c0801feb08afd480fa08005811bcba080320800f6b338d44803a080003d080004303ca99000619d51402ee0804f6d0007e0803805b310007608004a303cad48014084027d00005c8174080224f0546148012080051703cfb080220c36e40012080002b08000b309d2d9005c024f10040c443cb8011c2c9d20003a3b202c0018,
  0x1b6bb0003c0cbf48002206803400180beaf4007e33f2280050188fd8004008056d500b778802c90db50006008e4c2f000010802e743ab4005a08069c100024080180210900090029f7000122c829c006803a364003c0da4d4002e037cf800c6080025104568480c208012b301fcd8813808000fb067828809a08004090038c4801a080004f03a9c0863608003550043ac80240800d01015284800a116e08001e080215b0071ac8030080417700b67c803e0218e0008e34cd64007e080295d023388809c0370b000562156ec000a08008ad07bb10800808006cd0029c0800acb0904002c22ff64001c080009d02c22c81260800eb10038d0801e08002f5060864801a19c760000a03da04001e080013909885080200d6850000601c424002a0aae10002aa01bac0138910954004008005990df7ac8018,
  0xca50c00560800a810066d0800c144868000c3a2f40008208012b900b4cc802605b5d000e40acbe8001206ac940042dd4b00001208024790161a4806a080928005c17575000340802875020a78800c08040a900d5f080140b6e78000ade0d440012080028d097fb080f20808675005464802421ad2c061008565430000e482782535a40010092842900003c8018080097700eea48044082213300032c8006080049d264110800608007bb006e5480541ba36c001008080ff009a8c801208001a3037d88800c0309c00060080013701d8808036080018d08002dd01bc3d00300800eef000fcc80240327b400aa080120d0dc678800c0800851190a008016080032b09d43480963aa808001a096f28900001c804208006d3364a90800aa4b524004a34b748002a03b20400121abd90002208033070756cc80260806f11000dc0887008042cb00212080524d32740026,
  0x9ad24b00000c802c0e0b0c001e0800b8d087860801c318558000c2198d0002008002e300cbf0803a08009f700213c8084332f4c007e19c4b8029666cd84002e0800c2f005e50800608011a70029dc8012080077911b620813408093e5004ee8805208f9617000054802608002c5080035502064900be08036ad0007bc80540eff04036208004fd02f8a0805e0cd5fc006012429c000e0ed6580058021198006ed74af400480cbec400880846c9f00003c801806d584004a6f9f08001e73811c000c6e1f2c003008025b1012134808e0802735000708801808003b302572880c208008151283bc8054080156b00142c802e0800805009d50801e533bec000e09629800a808048e5008f98806c08003350b1a7080100802e2d008e508012080027762cdcc818c080004f0667d4861a13f4c0001c18295800060608ac00321577f8004c0331800072,
  0x800dd502a57480be080118101b600810e2f67e4011a0800065099450824203a3dc000c0588bc002208006478577f080ea08021970618cc807e08a60000de080076100f47480e402c7fc001a0804b0b002308807c0801e0b000e7080662e3fec0122080015b21aac0c0360d8d9400ae087cd9b0000e8809c086f9bf0000408022056dfc001e0636c000984c9190009a08007d30020c4806e1fa4800018080047f0038f0802adabe340028145adc00f8080184d003b2c802a0214a8001ca390b000381811c002f808008c33499b080302e3f500008100005903d72080784de9f00022020d6c002c0804ac500178c80aed41578005a0807e2f00065c804c08001fd02dc3c81220b2a15d00000883ea08006530b1c4c803a080b1f50030608024080006503fc188006090686700003c8018080035501479c800808005f300da24802e34d850000e0804fd900079c8010,
  0x800641022c2c804438702c001e0800eb9038000802a08154b70002bc8072087038000a023274006008016e1002ae4804e080074b09edd8802408005812bb570803048dd10001a08002c502773c800c080049d01309c8028080153d00e13c801e0800043166ae8803c0299a0002a44394c0008082102b00044c807c08f3e05000024800e112c48002e0804091004e6c800e080082121b4d0802e0802b4b00d95c801e08064a300c8e880a40a0ebbf0000108034084f83100007880307aba28001408002571643208040080035b00ab60801e08008ef001b0c8078080010f01731c83480800b1b001d3480d20800a4905e2c081520800cb901221480d60801f4b01557080260800c2500774480244f7cec007e0801ca50148a0804c0800071080013704d329006203a5c4002e08385070001088086080112700277c825e224ea00042080009d68ba8c8018080094f00209c8006a66c600016050574002a0577e0002608092f300487c812c,
  0x8003d12052c0802a08002e300524480b6080207d000d008100061b0002e808005d50b57d08026535dcc00a0080006707acc4803208001c92f8b4080122e090400420320d80006082c940040109d7c0026087130b000040800a08003ad592efc808409499ab000024803876675400120822e7d000bf08010080614b009090804442dd1802c40d106002084ff83000c2033f74002208f6b29000018803809b9c80012d22a740034080d7b100090c80b40800d0f030bf48026080023300cb18803c08016c30025a0825008071210014408014022c28001008003050cc2b8800c08030d7065b20801408001e7080057700d05900582081b8001408001370b752080640803a1301867880445b78700066080bcab00490c805e02872800140804c010007a080220811a13000804806608001d3080024b01aa91002a21eb2c006c71c6f4012212dae0063608002332022a4810e094958000a,
  0x80c3d100273c808c08065ad000dc4805e052dd00020080df1f00055080180800b3f130fc0809008425ed0003e0802e0806f17000d44801401ea94004008003f500a74c800c14094c00180802d07000d7480905b3644005c076cb4002a08000470800191050b79002abf29640054082254300009480100446f4000e0800223017d10803c0477b8005a42a22c003c080044576699c802e0801aab0090f0810201a37c01f408cb1a7000034853a080019907cd30805a399374001605e6b0008c080134501485880120819777000ab4803a080063d077580800603ac2c0012030990009c1ae7280002080205110601c8102081a02300193080220800b51004f5c80800800815002abc800a01ee88000218557c002a080263f002b60809c02eec800040803b1b000420803c080035b0277f88044aa00600076088170700012c800c080060702580c81e61ba83002b203feac0096,
  0x6e42c000a080088303e6d08030080050316f8f0805c025fe8016008004c1188358810a08017090460b4800c08bdd0100001c802a080563302ba08801c1e3d20012c0800139595ba881640800e5d0b4d408040080202d0273c080420809b17009abc8074082b2650004048012056ff000a004611000b60803fd30024d4801e05bd4800d8060608033408008710069f0802c01dcd80012025934005802394c001808000471401fc804206f090006e080151700ace4803408000ad033d2c80741624b4000a0862f1d0001508038043360003c4651a8009c85f25000360805323000394801e9da94800300807f3d003b98804608007610040d48012082d0f7000168804a08002591a37dc805e92c53803d8246c48038c080097101f220800c0984e800489005c8000608000ad08001670150050072080166f001948802e0810d8900030c801e0806b2700087080080800eed000f20802e,
  0x80086915fa2083126067740036080c1190006f080c6080c3e30001ec825808003f50a1a3c8134080326f064f6480d208002512598388072080279d07319c800a0800f4720fb5080380803a87000460801c4a1a380050044848004808036bb0014788046080a9130017ac80540b682c000e08005a70039e8805a3e5834002408097930001c4801e0800c5b66f37080280800191009c608134080411500b188804e19e70400180be054009a039c4800420800d79001d1c808002a94c005a0800d870142c08046080106939a50c80c80804cf30006c4819806a9dc036a0254a0005a086fc470000cc812c08009ad012f5480804ff23400960801c1309b06880280804f2d002e0880120803ab70021fc802c08024b5001c6c80880800d85001be4806208035c30567288010080cbb9002c28804206ce1c000214e16000300224c0004e07e6040004531b040042b0f44800148407900036,
  0xf1e04000a068a7800a20804c55000474802a081b27b000c60806c08004250044e8808a023db40066b32ab8001208002939eee248096c8f6e8005c0470e000ac083b6cb0000a8800c550170004a08059b3015344802408111fb001c04803c0277dc00d2080018500ec08802e5762dc00860801181001b708190080452b006e108012037914001208002950372a8800c0801655008550800cbec8a80038080398b000b688004080002508001337f7a01054204278402be0841b7b00020080840808a6d004d188006100004325f06c800c080036d56650c80280800db70086ac802a227bb00014529a080030d6c2b8001c0801433009510800e0811f8d000ea4806c080056500578c80120806df700f898801c080038b0184e0803c083738d0000a88066d850f4001e145e60002002afe000120413fc00f404604400122e3350001e0804ce702f154816a08009ef00832080a0,
  0x8001bb00e514801e0802669000fa8805a5df054001805612400b65b6238002a0b03cc007e08001f36478d8800a02a204032008008bf20742485284c3094002a0918bb900005080042b3de8001a08013d5383254803a080153700798080140800e0900ecd8801e8ea5cc000c20c68c00220800989002dc08006023dfc002a080198100dfe0808063cfe0000c08004eb9e4578810c064230010e080013908001a3014ab50020092ee400060800cf7002ac8800c0803fad00541080040803be101b078803008008330ddd48802426b80004be1f5e5c00102a6f9c03d4088bebf00011c808e08000530aeba0800e08001390701a4805408187370011d4800c08003371bfb0c800c080f233000cc4801c08014bd00a01480128b9f50003c2d001800240800277046530802c08003c700b0f8807ea4bc7c001008004270e6ab480188853fc012008027c50011c480382a1a9c0078,
  0x7f45f400962417600028080055100dc50801808028310007e0830604abbc02280802e57001d4c805002b46c005a080086900bf90801c2187a8003809d4c800a8036938002a20aee40004080370700282c80601db05c002c02167c001608000ef01d62880140801087007210804808009239c57a080300800107025940804e080f1af0004ac8078058f24008208023270301508074088e17d000128800a50a7a4004208003d71378b0803c0801bd90c91f881520e56540150023d7c00242837140004080460102ab648036a473180162022cbc06020802bf30061308040022d70001e1ba4c400381cc564000c03bb7c0058080014b0b5644804a75f9c800108f40a8004412d9c000160811b2d0035348008033f34002846acf4003e13bc5800181586a8003608006f10082fc8024080134509d99c8028,
  0xa1e5000180800c9d00408081d650488400dc0e2fd4006e0262c000dc03d5d8004208165b900012c803204876001380bd6d0000a08005d500453c80c030cf84004e02f70000ce0b01d4005208032f3010a40800e40c474004c082f8a90006cc815608058a900ada0800801b8f0018a080178d077874810461b0ec0058d1c724000c085be4f0001bc800808004637d354c802e0800611009300802a08001cd2ad104802a0800e21269298801a08000e508001cf030d35000c085e1d500006480f05224ac00220295f8002408011ef00c8a081380830abd000090840208c162500002481880802ce903190c805401f4cc00280805243012474800e08055670006288036a4501c0058142d64009870160c006015157c00460800bc3002d908020087190003408003355580a8806e09c1cc01009c32dc00e008015430b2474800a08005d10054a88026,
  0x12db540026641e18024c0804847000550802208004930ba1ec80440800e713e1e2c808208006b9ae75c0801a106f9c00460800a13002b8081c4082c3c90004d8800cd3d2600030053980002a0c78d11000004800a575f8800088708480022080052f09c45c8044092affd00001c81f00805e850018cc800e08031a9054040803c0802911001e58804608001e700ae0c80bc080099b00f60480be08001eb081df8800207db64001602a6a8001212153c003801d4a404980806e1700370c803008015110086fc80100e0acc004208120e900111080560a0422700001480b2082eb310000c0806608012bf001fa4806c0800059080017503549d00020816949000118810632d024000801b634000cc50da4003a0800107262d708018a8f6c0003608002d70800455019f2d004a02c44000e2261fcc014403c00c004411123c008a0800d2100240881c8080281b018d188040034c68000c,
  0x8003b92a72a480f008001cf08004ff00f975017a0800c9d08dc5882b6051b04015e0800239101d40801c0805999013b78801e080035902c9ac801208000499cb0b88002080076d001dec8018080e38300098c8010080469d00549c803028a93401fa495e0000900801619015ce0807e080b9030002cc80280803d8500b8bc80300800083250fd4800c080085f0032ac804208001af0800209048cd90062094987900001c8160de25ec040a08001df07d9008088080006b080bb08002589bbc0094080319f001dc4800e0832047000098806c5d3910001273b7840052080991f002448804208001d301a10c803c0801ad700612c801e6723f0003e06e8ac00785ac22401b030f11c001608002c5102108801e0804c07001404807208005bf3aff688078104a480072080080fbfa4d48008080010d023f3c800a080003d080009d0f6cc100080bac50006608004810110e4804608000d31443a8815208468c029e08008f5007038802a03e3dc0018,
  0x80157f0535b081220891d6500002c80d80800359005074800a080729b000888801a083f24700010480520805e2d012d50802615a1e40028080109d0025448002085511100025080300252b000520800757030eac8042080cd25000798801808003fd03d578806e07804c008808000478e2c6c800e0812143000650813cb857080006065d8400180804ce104053c807408011471f0ba4805e029d78002a024dec00180800821abd71c836031094400de084c777000078817a1796c400f608004a9004fc8802c0822c43000080804217e98400889cadc400023120980382031e0c001e026a480014080069d3dc480801208001c100edac80484bda84000c21f8140030638fe4002a16fa0000468c3b1400140346c4002a4bf9f8003a5fbdf400480801ae301044c801a08005cb003d4080220802ff5008cac8062080137b0067a8800c082209f0009208132,
  0x8000fb016dc080d808001610162b0800c08006650104a8802408006fb0030d0800408003d708350880560825c43000cac801e0914c000241ec9c800220e451c003e55b248003a0802ba505fd5480c00800b9300eb8c8324080302306db9c855a080051b847b388012072f1c0028582684000202c89000240809b6f001d3880b4080227300f6e0805825059000200506900022059ab4000e090be4d00001080060802da9000784802417e094005e08009491ce840800808037f1028fd080120819f39001144803a09fd3800d2103cd4011c01d0d4007e08002cf020d40807208004eb03f2fc80120801c27007d788004087937f0000308050cc01d0000a3657fc00728c6f58001e05e71c004808002690df9bc80aa377b4800164adb7c01be08002e74ba99083840801d7d024c288082080047f2fadbc81109739840094080151f085104802a08000430800047260fe9006c,
  0x8613bb00005880ba08078610048c480406a75bc001408096a900974c80420806845000bf8805208065c50132cc824e11e568003a081066d00032480f60800f310069d8819a20f8ac03120802239000dc0812008003353cd900806a08000650a0a948012722ad80002065aec003008000ad3bc9fc80340878c6500005480180990540006080062f2be9008008105170002a0801edd00766c803a0802d07059d788006082f87f0001bc800633b5b0006211ac04000608002dd21a4c080720819b730000f4810c080378d01b15c804e08020b900295883ae08001371b399c83b6080091d20c7e08004080446503b3b8812201f484004009996e7000024807e08003ad2be43880300800ad904a2f8801a083efc90000c48042080222b04d600801c0801337001b788006080de3b000354801e0b3580001a1f82e4003c925b340006085fe990000288036076b34001002abac008a06e5680006081e1af000ffc806e,
  0x801c99000b0482c008002f5010d2c80060800329019ac8803c080051b00aaf0805808002930470a0802a08044f9006414810208010910d69c882b40240e001d4053348003473a370003008e470001a19a02c0024025ea400520800aab00d53080740326f800100800a7b00973880b4713160000e08001072c960c805a1841900006208acc006a080345700267080186937800038319250001208003b900b12c8016080470f004ec0813808002a10f26d081321eaeb4000e0847c7d000350802a080236b03528480dc03720c028a01a650039c081333d000a88806a464ebc007427e854001e08035a1000c808030093a927000020803c0854bab000038800613ebbc000a08001b1050e0880120800ceb00612c80e60815113000278801209716c0094b148e4005005f36c006a08009c700424880421d496c002a0802fdb02d300800610a2a4000e,
  0x80632f002a50809408009ef48cc18812e080178d03b7bc8102156d78004e08018a7078d9c80480801b2500466480160f2e50000c080013d080045d011d4900320800a930078d4803608244d50004a880361a0024005803bf4c0090080018d00978c801e08007370231f0803601b3cc00180a6df7d00000c8012080078d040470811a2fa834004808001070531e482c00800827007f5480a20814651000208809a39a26c022a215c8000041202b8002a10b3fc006206cb20002a080138b00235c806a024108003008128cf000228802ccb338000c60800e1d014564817e06f7f80080ba07e8000a08000430ea1148020025d6c00420a9d2000360825f4500021481fe11817800a002ef080030080003d080006d11aeb901c2080058100486c80544b7bcc000812492400060811be10012108028a59780001a080766f01b76c80ba08c056300002880760811e2b002a9c800c,
  0xb87e38008008159070002a88004d4b6200060080008b0961e0800e080c0650001348012083d0c90001a08046080020912dac4805608007cf002768802e03765c004a080b1b9006bd88006022ab400220a582800021cca3c002a08072c70026f0800c18add80072080e14f002194809003dda4003a0800c890021c0805a08023dd063e348012080017b0132488074098c80061208003a1011494801808019db0883e4800a09506ef000018802a080118d00327c815e01f028004c039f300030080067f035c70802a08015b500e6dc8012082a34d0000a880e00fe10800660d989400103ec7cc002a1f4f580032080265903a90480829e37f000080802fab003ca0803c08014d504d19880d209b30c01fc08006a30bfc7c80660801c2d02364080d2082f7ef00021c805aaa23c800360800fef00285c801e08068ff01b0c0802c19491800cccbb69000ac080022d08005270086290134,
  0x8006ad04cc58802411c92000c60478f4005a0c8ce0001008000ad02f400803c0803ab703772880c60800de72e524c8044080075500367480f068eda4000c0329bc0006cb85b0002a08004bd0037b480220815580026080fcfb000d6c804e86d670001808247910002c0809a080038f03f21c805610fde0019008006470177c082424a9fb4008e08010af0851a0801e027f5400420809a570001e0809808000b5039f108058056b80003008fa37300006080020803b9b006914801e800de0005a24ca3403640aa8e8500000c8068080032b00c0ac80580800f312fc40c8026130a78005a12cafc00d218a940000a172f74008c045a6c002e082202500022880540221d0007a4bf76c00180800cb32871f4807e0e38f0003c0869b41000118808e01b234008a080006d0ed468833608100a300575482f4098b1400fe26a6080028,
  0xbd4be1000004800c38be8c008a08004e1003fc88010543348004203ebbc001225c4100008080b54b0006e0807808000950640f080e808009551430a080444785380022080044902568c80b001e44c0022080013d0417f08006d6cb6c004a0800de5008650806408007130037688050080026b00ca7880580801c090c5ef8806c08000830857a08086080026908ae84807802e7a40544361ca40044081375100035c80541e271c00240815a990009c480040801b4100303c800e08161f90003808004080410b02e5a8806c080017f5821e08066563d0c01220800035061270802a485bdc00046e5d0400500801c7316bbbc80107ca58c006c24c90c001e08155b90002a080480813e7d0016b0801208000e3010c448008081f4990002bc800c1a4374001608002090089b880ae87f23401ec080003ba6b8dc810e2b036801681a9f280228272d480008080404302b2288018,
  0x8004bd010b34803008083dd0057ac802808006170293f4801e0665e8004e0800cf10bfa548144080059901f86c80e4046164017a0800337578d4883d8424458000697d4fc02ee080210d058a70803214107c001c06657c001a080144d00656080040821f7d0001388038081c5e90001a8805a13a584005408004cf080076100335d000c080276b00ee3480ea309e6000580800e4b290a308008080001d0a4060800c0281f8004204c90c003c08024bb00241c809a080060d0536b8802624afcc007608001eb1018e0806e08012d10019f480700800e1758fd04804a080017500cdd08022a1847c00549a373400662ce69800380817279001d38811201b9240206080121d01508883280833bdb00007881b608005ab0dd5ec80f208026690039f8800c149bc0008aaf058c004003b064001e0803af300c6908036080094900192c80d808006fb01686c8014080e5a3005e84807208003b907cfb88072,
  0x835e0f00005c8028080756b011cf4803805eccc009a0373c800428d7c140014090ab6f000014802208006a100445880064fd094048841434401f20800871001d088004103cb0001a080b62f00031c80d803822400d808002ab203cbc803c0803c5b008714800410000352b5294807e2f3a0000140800e57007828800a081c4450006cc80080801a030b77f4802807815c002a080f80b001590802a02c03400062051d000140800977016628800a0811fa50002dc801a088548d00004080f4080264b0f5808808c08011270424c08502086947300003c80f8910dcc01920803f79000938806c0809ebd00cb30802a08027370cf454802873d73c00023391d8007608026cb0579548072b685a8001e08056b10025d480440814183000214801e0818b990026a88016393f2400900ef0f400500695fc00421632c8004c080055d00357080323e3a8c002808000e50215ac80a4,
  0x817ac009a080038f2bbf9080980802e2503ff20800c08006f70ff568802e022ecc000c3d5144001290f93000900800923018ed0805008178430006b0801294e0bc011808060cd00756c8110220234017e080010708002e301230100c8024cd0000a54042c002601bf70001c08002ab00f9d8804408010850091d080f44d1c18001e08002772c295c809610000290800049185d01403e0d94d400120800907003260804c052848000c6227d0007a0806f3d000944802402d4b40130081bf910000fc81a6085fc4d000158818c4826f000e40853d1f000128819e080ed55000a7c80600800af3092df480160800905234240807803b1f000320ab914001608757bb0000c0805a08199cf0001bc801208003b92fb72880207db9d800c42d0ea001a0080158f1fa8a0809411d13800420800e75002ff4804a08008dd0e82e0804208c6a9900004480ac0e8044005a12ac50004a,
  0x82f9e900098c80160889785000120803c01d50800320cb6f1900000480ee0423a801a037ece800f6082405b00032c80280fe5a4002405922c004a0c9490017adbd3fc00ac660e4c00d80800277035a84801814289c004a0836965000130802a0800fb500184c800a08009e3004038801808012cd1240388030081413d000378804808038d701864880e40809e2d001d408120080030502a3008276080298f0061bc80aa080011501bbc0800c149b5800600a5e0800540905835000040802a0886a13000044832a085911d0002d88036412124007e0800493011bd0801228d42c002e08021c1000990809808003293f7280801e08006c5678d2480580c26c4000e084cc2100012880160dbc9c005416194c00d8069e34001e0e2d58003c0802861000e40806e080028701fabc805e03c19800d47c0600004608031730035ac805c4188ac037c093968500000c8140,
  0xd978f0006a080002f080020b05b55500080c9bd09000004838a080022308c8888004058170001a1a03440004058fa40036066708000c1bb910001a81a204005279efa80008098803b000028800a28ab2c00b423d174028a0aade8025001be580008080357b01e5788034080037702220080062f52cc0038080954b000184805e08000718e4b38802c080119b0fb410806a08eaac003e08029a101b620801e08c6a40070080fbf300015c80300437c4003cde2664002c08006795d8f7480f60829af50005c881600806e7b000498806e30f65c003c080408700064c80e4080e17100328c80760801807000a20803608f17f500006c80120800683605c70808052f450011a58c83400d20800f31001ec8837e0c0fd4d0000048010080009508000ad01be7d000208027530006e88016080fc37002cf4801811043c0018080074b0074dc808a080006b08002a10273a900725e34c40044,
  0x8058a3000dc0800a08000a73a7ab4800c081cbc50008c4803201a230000a0934e1b00000c80d2780c18005c08007bb002540800408161fb000888801808186b300079880080805363000848806c0800fef03a5a080dc21aa28005c9e4a30010c10000974a6f58800c03c000000c0844861000048801a171d8400340804c7301287c818ea8ba50002e6dca94006e080020900ce088292b02ac4003008009250251ac801e144ee8002047e6a80010080158f0063a8807a16015c0036086b2a900012880041a7f90007e8d0fb40072a73fd0007e08000590e49cc808c324b5400b208000c108003010cafc9009203b8cc003c03dfc40046528ed002f0073a50012c1ac63800220800de55d02048014056fec00d6081170d0002a08036085ce5700015c800c348bc4004a0806bbd001a788004258a80006c061698000e243e9c001e,
  0xc96d800014083372b000058801801bef80210080090702bd6880e408014b700ecc080400813bd100024080780800a9900baf08078080051701d820800203e36c001e096c5bb000020807c0801297017808803e041e9c00549646f4007c0436740096080006b0d76a0807a08106750000dc805808006a100f90c820c081595b0001fc80b41dd59c026452192c001c082ec6f00063c800c0811083002874801e080011506da2880140800683040b408004080931f0062888024044eb000061dbd34000e1338b80042080286100a99c80360800cb50016d8811e01da9c003c080e7490025bc808a0db210000c0800425255198804823ef0800de08003a90048b480243b22fc001e0800cc70797e8802610000251cfe04802e080026908003df009f01000608121cd000a148054558a2c001208b9a0100001880980801ec7047ae8801e08011050017e480180800175042db482e60dc140017c171e480384,
  0x7230402942d1f4c004e0809d97000428803c206c8000600800313145040801808011d732cdd0802e080044900776480540953dc001a0805bf3001148801008018350adb08801808001b126d22880480821a8b00034880120ba744001e08012d1007548800c080014b0af50080480812671000270800c08015f700d6f882ae08008710067fc806c086991d00016c800a67bd5000780802f410004e080b4080562300682883ae0800c611cb024814c5d31b4006002c15c000c82d9e4002a080463d040198801c53b560002c080079f238a08806c04e0b001540800059080013d0f8839001e0801df90bccf4801e01e9f00026100032b05440c805e08004c11f8258801808044bd003948801a084f0d90000348024080007f07cc5480b493cc04000a080ce510001e0822a08000bf0800139157d3d0006081ef67000280807c718c68008a08002232107bc81d6628eb801ba07f614007203ce70000608008bf0023f48072,
  0x355b0003c01c6c8001e0803325015d8c806c098274010808001cd00d6a4804e1a49a800088c6f6800be08022670203dc824610bc000026080002508000e52a5abd00a029b7c4007a0800a81024380800c0e25f8002408000bf0308e08084682e880078a0e9580010021a380140a0a248001608007370085d4804408012b30080e4803406fc0c003208106930028788066860734009408013bb002a6c8108027da4008c03ce0c0096080023900a240831e053504000a080046304deb08060080001d080018507ee71005013d83002aa080fa9d001e3c803208000b30efdf8800452839000188900a0001e0807d45000414802c0be9c3b0000048010084b78100042c80660800529d56ba080320800b5100337c80281330bc001e28857000300343b0004a0d4204020408001a50408c48126080c9e3000368808e080071f4859ac802c022124009c,
  0x80187d01665c80cc0806d7b000edc81d6157fd8003608065390009a48024080172326590c80a8020b7c022c08001a308005fb016b3d028206b6e80044029b10006408002831595b880245983200050080468d036d0080180410b0001e3cda9c007c08013c307386c80120800fa1019fc88054a03e9000360806c3500f714803837390c000499af44000e08005a70292f0804e087cb7f00010480820c8550006e08001c10610948066080bbed001f58804e529ff400b408001f3035aac801608070cf001cf880801d5fd80126031cb4007c080283f00348c80b60814d53000a7880180802b4f0292a8810c6ef3a0000801de7000300c5c90004208021c701337c800608008330affa0801e7888cc000a5ccd30009e08079ff00a93c822208268d30001d081e608e9f9f000014800a0802719012930800804bb600070080006b08001610f30c100b4041988003608005cf26edc4804e,
  0x20effc002e080050b01d3408030080480b0043e0805c081c1ef000188807205cce400040800b2d0ba954806208041ab000de88022c6477c001208017a5007830803c01f6c8001a0801f670f38fc802a028cd00078082ea5f0000a0804808001a300ebd080102c7870001e081865900129c800c084cea700003c802613d4100070080008b028d7081f804c080029414797801e008085a50121f880e008080650037d88024080005302c8f0802408001074be99880700805227000fd88020285bf80006080217d0022c4808e080072701890080987104b0001e080624b0047fc804e0801105007d18807608002e30096b4800e080005903c61080f40cfa68002a7fd67c00f208025070012d0808a02a29c00160835dad000210800808010b10de080802a080046304f514800a119d480026081c17100035c8084048cac00c60800955731f1880466ddd3c00c808d61f30000148022113d78007e,
  0x80040f007898803c080d0810001f0801828ed00003a17037c002a2e546800140801079002750800a9090b40024080020b04a8a480480801fd31523f4800e09eeedb000008802208001b70ae48c802a081d1fb00087080b608020c3000bbc83482f80e40184080079fad2e9c81f4553a840096080035f0049e8800a08008db003bc480e0333dc4008a04b1d0002e324cb400488497d4004e08083dd0001f88072080071300249c80b406423c001a039e48009c1b4c30000a0802593000f0c804ea44180008a70e1bc0050397484007c0800f29005d54807891ac34007208023ad00db00806e08023f900a54c801e0807c3700b7388006080075100359c803a0800679002808801a0800fb505d67c801008294890000fc801a342e200016421734005a47c400003e0f199c01cc0806d61000cb4846405da4c00a00800af301a4e482a2031d200042,
  0x16f080001801cf5000ba080019912573c814c02ffb4010006af5c004208006410207c083b00b4ce00022080dc510007d480080989ebf00001480120f5fa8002203153c0002080033508006bb005ae100600808015001360801e08000970653ec800a4a439000b40806607001f6880aa08223ed0003d480f00804cfd00d994804e068968001e1fe82400240855cc30000d480580d37dc01140804dd7005a84825a07b2c8000a0eec8c007818ff24003e0e70e8004e086cc650000dc801208005f3016f488064081a2190000c080320ca3851000004805e066ea0007808000ad3a9dd080bc0801a3502e0b881ae080141b01caac80261d4fd00022080038f02436c8002550af800580803541038d1880429a751400e0080169f08f6b4800a6d41c00056141d3c0052045e70006c0821db7000d6880d40800f4d03bbf080e408003cb021e18829808001cd0513788128,
  0x807a93000a9880440800a4900766080a20f9e9c0076080028700d05080020836d790006ec803c109edc00227188f0003220efc4004204adb800a8026e280076080015d06bdb4803008a5ef500002480060e4c60000608000c5080043f013ac5002a0800133013f80802408008210213d88068087158015c082cce3000af0803408230b100067886200800fef0f6428808408001cd0202008016080c5c300773480140b286400780805209000e3c800a08134c3003258801208000a3080016707449d0006080010d00d788804887cfa8000820eb280052034b8400540a36a400620801c8b00cb78803a3fb9ac00680348a400cc232654004cb8a10c00060800313080033500bec9003c08066c500a41080484827c000482fae700018080518f001f8080023d9dfc00340ad9c4001408936c0394080014b0e091c800e06ab68002e3cb3ac000c089ea310000b4805a,
  0x801fff033dd48038080078b00a49c8012085ac19000058805e080499700acec806c0803ff10004748018a782cc002608082150005d880243ecd10001e08011ab0707b480104cb5f40030161c9400140e3804002e0800481072870800c08000e55bf6f881260801951008c1c803808001af6f1db4809a0801bd90255d88026087fdf30000ac8102080017f75f8c88364080003b08000ef785c1103063cecdc0290089444001808001a502fe9c8012c8d9d0005e0800067080006bb4f5ad000e08815cf00003880722302fc003a0802ec1055e6080300800679c0f24080140896cdd00005880ba0d9bc400a6080041b02e158806c972f00000c01e34800140815c13001cc0802a08082b1000ed480640801ad5000abc800c08a328f00002480320ad618b0000088054080360500868080a20801a17004ccc80eab76f68029e080016708003c700ce6501b60808c39008040815e0cd836700000480421bfc800010084f38b000360801a0803b53003a848022,
  0xaf42000520805ae5018e34801208001391a6d48801a08003d704936c80f67edd0800408d58f800a47e7730005a098e0c000a08009230043c88032080039702b6e48082ade68000381f9070006c0837ccf0003388834096f0bb00001080b253eddc00080801421034b7480400abbdc001a093c68001038000037a4d6880321dd84400601861f4000408001151ba9ec8018080154117bfbc805408037f100068480120800a6f049020800e05383c009a080045d015930800c020aa80036080ba170001bc804a0801ae30c5ca88004080dee30024f0801e080260b03c1d480060ef2c800320c5ca4004c3b52e4002c094313700001c80101d7aec00380801b7300448487981a360c016c0800035080004709a08d003c09fb51100000c802403eb440030082532b0001ec801e080011b2515e080120801d9f01442480080330d4000a080c8390001f8800c08000fbdaf7008072,
  0x92afd000580822da70006608020159da00040080141b0c1860802a08037f3007f44804e080aa8d00057080ba0800cfb0059ac80620800e752ca74880100803e05022818803608030a9050f04813411e43c0058080059901137c80c0080096b00792c84ce8177e8023c0820c45000340802a020ad400360801ba7032a808010088e60009e3eb0cc00482fddc4001c0e0154000601e090008c02ac2800069d6fcc001818c014000607ee3000a0168c90011c08001d305d1e8805201d8bc003e046378002a0800ce300118c8046238d58000608006f109e73c809008017a527e04c80420800cf1007e18806819fe5801780805e2b00589881da771e9403780807dd500027c801408d9d590000448058081c6db0001a480120308e800020801f91002cec80041f0a9400260800df30889d0805a037864005801b1d4001202a5880014,
  0x371824005812954c004a080149f0181908082100010d024594805c30a20400240921799000014801e0800065028e10802a080065500659c8064bd417c00560803e77000b08801808005650843f88048084e9c70000588060081bceb00011880de0805c8701fc1c83f00804fd901f93c82e60800bcf04d1608110080034703ee0080280802d1f008fd080c808092a10002208004094968003219b3a4001808000f1080074f0177450028081215700255c80060802e7f0057d880421b46d4001a0838c2700041080120807bb3000f4480180b4ac400702599bc004ec0bee00012a2fe7c004e17d4e000aabdae1c00a20bab0800305d8618007c053a30006cba4cf8003008011a7000d68816a0800bcb00404c86543361fc006c078214002e0805cf90026b880140800119042f20800ad8215400e0080071f7e0b8c801e4943b00006080ef950009dc802e080040f011d78802c,
  0x50958000608a2f2300003c80320802abb027218801c0804205028bf0801e080454900039c807e7d5b48001e08001a5a8dd948008386d04008e06b91000ba0a4a9c000c09b04c00020803c970048e0803a058524002610cca0002a26426c0010cf3804001e0803c1102b7d08018083e0a7000540800c07e438001a09081d5000014800a2149e0000c080be6f0085c880380807d330072e8803643580c0094042d74001e0800c5b3aeeb8804e08016db0173ac80ae0804eb3000330801e080a1e3000444800ccba1d400060800e590663f080800801df5001b508088b887e0023a08009f506ecc481f20801a6b0044b8828206f6fc01e6dbd4b8000c08029ed021060800802959000e4080ab730043b8803c0e2c300036080a7650002fc801008392530006e48002080009d06568080048aedd8001808004fd050d18802a0800f4d006b948026081459d002938802a,
  0x9c57e50000088022080f1b700230480360808dcb006cd880962f5c14007402495c003c08048cd0142548036080108700d69080169ed714004e049608001e5ca8ac0060080003b080043f0bb6bd00667308c0004e081fdb9000aec800c04473c003cbb551c00260ccbd8002a0811255001f54822608009a98284f8804a0646ac024c17aa4c00e20923b800069c0174026a08040db00ece8806c0801cb71446008002081a8630011248048080014b04d4ec804c059b1400cc08002b3045e9480380800185080058f01870500181f9994002228ada80020080d34b005c0880122508ec008e082a3ef00025880ae0463740024081ea630000b4800832bda40022024060003208019b503cb3c802a0800a1f009008806a0ec5a401160800a3d003f588474080059f0061c0837e080223905be5c800a8b5e10001e292fa400bc08026830167ec8004050c4c001e,
  0x823af1000ed08006080003b578c1c80301e912c0036031818003c9e376000069d401c00380c7d9490000048004081929b00039c814408052930241ec802a83a6c0007808136fd00033080686d8400006408097d3000e58808c0801c99002720804809c3100046080d4e700012c8026c077c80088348948003008016070049f8804434d3c0001e0a0ba407bc05071c000a0802a13012b8880442996b00042081bfb500040c800409f6fc00720814801000900800c080013708001b70173590024080309505cee0800c08009eb54ad88801e1157f4008c180f5c001e587c380030080022d025328804608001a50454d4805c040e4c003408008330b7a1480320a79d8003a0ed93c0030084d52d00003c8012208bf000c2080357105d07c8552bc7ff800d80e99a8012c08014990017208138020b1000a60800abd00f59480067dfef80050,
  0x8002e7119fc8801c08002bd017160801e08008f93e87948044049c84002a0859c390001b88012080d28300713c802e0800de702ddc8800604d5bc000261bbf800340801d530092108024080c0d30018d8800e0801feb036f04800a0800a9902d7c88018cefd78001e08001b10104f4802008296a70006f48070473034002a08000a708001153a5f1900561595b402160802c41001f60851a080071f2691fc828a042568001c0800dd504b3608020082b1210000a0804609dd6400300802ac5003aec801ab92240003a15590400384bde2c00160803577009510800c341dd800140818fad0004308066a9532c000a0809fe5003e70803208002836ba3c4807e1bcb5000161f416c005a0802309000ab0802a08052c3002c3480320a9069300000880460804855003504801401a47c0006080006b063268814405623000780809f050027a081a408038e300aa988342080037301157c809a08009770a78208138,
  0x1c26400642015ac004e5c18e8005c026b10001c1c129801100800737141838835a08e1f5300002c84323961c0000c08035330023d8803a02c91c003e527878001e026d9400361924700072081814f000914802e0800101543270802a087f61500003c801e6da4c0003c0800d0f0ce29880080f76180052080011b18d31480a8117fcc0048080146f001284800208002cf0541708066080160701f744800a0802203092a30802408001e702ce98804836271800480825d9300028880142066c000121461f40028c63b64004e030750006c05ed280018669648001e46f164001e0869ed5000030808a02f10c02a002076c002008001fd1aa97486f00800ffd00af64801871f204004603ba000012a36dc4005c4b34dc003c08034370111c4806403552c001208000ad08001193255c100126cf1740002,
  0x8006a3088950804a0895e69000094804007895400a20802029012c7880140800e75007c10802a0801139001654801e080f001000b6080601399600028080014b00f9f0805c0800641034be88018cca97800040833ddf0003608002293074004e6271c0005208003df014b2c813a08005f3015c58805408018c7023180808408066cd00755880180800dd5074c0880228f05bc00020801ab1092900803c028028000a08004b1002f94805a080004f31c2c08158080457d0012d0870e9a3abc003c0865b4300017c809608020ab0018108034b4f28800480ca1b80038091884f000028803a080033b01b8048048033324001e598ff8000c021e7000020348ec0046080005308002ef03f601002650b2dc003013197400c008674c5000044804805204c007e0811be70015b880ae09a1bc004608001fd0cdfe08062080014b845b4c80461f161000080800035c12500805408170350008388006,
  0x562340016084fd510001f88080080caed0043a8806c14ed50008e08016d901dd6c822e080033d2633e880380398f800061c8eb4003668ac50001233f05c001208026ad0eeb8880460abfcc002a0801bf7004a58805601fa0c00660800059080013d85039101ec081288900092884f80800c4104f778801c0801bbf0eded080440ef768002810df88007219ca34003c14732400b477c904006c0ef46c002406b7e4003ca477bc0032391be8000c01ec80002808002332b3ef08018c7f200003028dbe0008a083a5650004ec801203dc08004801f8d8005c080269f039ce0801e080259f047e7c800c080a8e5005764813208006ad56e618804e08008597f70a48004080005902894481980800053080008b098ea500320590b000344a01a8006003b1a800ba09311dd00002485a0045c24008608127010005d880040807ef700d74080a8,
  0x80e53f0011e48028a0a49c000e02004800102fdd980044063860001808012c1042bb0809408006b9010ab8804e080094300285c80e608bc77900002080700800dbd1647c081ee080257300098c813c3adf7c00320875b830000c880120816a59000f2c803c6d07240004cdfe6c0026080b3e30013d8805e0803b03002a84819e08004eb0c76e083c209de7c00b413c57c00180800923036ae480120802e030031a0800c0801655000ae880360802681004d5480364036f00010080085f0099908060049ad0000608015c50021fc802615917800340802d4d0022b0813e0803d7501ea4481b00800db701db8c805c0db1e4002403b87c00160b29f8008401b240008a0c83ac00440808c390008bc8034090eac002c08dc23700001c801820cb34002e022bd8000e080017f02642c8022036f180024080044303495080140aceebb000008800c08001df0800683008ed1001e,
  0x246d4001e0299a8006608006d9009adc80b40801145095a2c800a0e1ed0001204fdc4001a0806803000ce880480800b11005258800c080037304ccf0800a0814ef7000894804e080251302a4e080960801a2f0263f4817a08164a70015008108080296500b9708116089b353000064817e08000ef08002e700f229016408023a7001d0080f604461400720800e1d014530807203b21c01560313600010080004712b880800c0814afb000b588002085b71d0000448022d4f0a00048080112d007ad08090080095564233080621d343400ee05ac3000080b1c400124574518016a0802a5500778c80701e0c3c0014062ca400d00800c1124fb0480420806efb003bb8803c08001b7080035b01290101aa07419c01c2080127d0017288162080296f00144c806e085f183000038802a0801d690657ac801201c01000160800137011b5c80c8080ae490001cc801e08056ff000d4880220f4fd400920812db5001270801e,
  0x806f8f001978804821ada8002e6484a4001a40aac8004221d66c005e2d4728003203d6f4002e08006cd2d0348800208039a10005ec80ca0847b750000c080440810a2d0009b880940801b831619d080545234b800ec329fb0016c2ee5880042080010d01217480020dd050001c080050b2342b8800c0cf66000740802383000e4881320800a6700223c828e08037a302559880160802777018c54806825fcf4006408006b906f7448012081b4970000908012080286702252480300801ef703057c803626b6e0000818aab0002a0484fc004608026dd02c850806c02adc800b40809a9d003750820601e34c00366af9d8001008041650016c8804805f5c8002c08009fd00233080781ace00000a17b6d400540800f31155e5c80b45f2b54032a0808b0700277882ac0800d7922cbf080027b344c0018080038f009cac802e08007d31075e08026,
  0x8a95180028042e88000c1229700024c290e8000e31a5640024080ecd70034e4809a080009501ab5080ae080011b034344814a0801085001620802c08054610049b880e2080082700264c800c2dd76400140800f951a1724805808065f30006fc834a080038b0053c0823208010bb02efbc81a404ce2400300801a7b0029f4800e3feb5800240810d1b000230803681367c004e08001fd036388805202912400080801a69001154809c2a2e7c003c1113ec000c05adfc000a0802c5909544880681ff89800ae1771c4006409ca6f900000c8098080055700bc0c80040841ab30000548030718ddc0032080019108002a50460a9005806835802a01119180128087ffe1000068803c028ab000c40800047080014b0520c90096094b8400140ea42400a801e004039a08dd4350000308012080004704c83c8098080061f0041d4804060bc1c0032081522d00065880c0,
  0xa6c5800100803c1f03ac088008080164f18e1588006080348b00910c80240800fa70c9fec81024070c000a80734b00184059ef800b009dc78001e0790c4003a08ac18001a02e834000417eca400200817edb0000d4800408054e901473c801e3af2d8002c0804f3f0055c080c40800101023508806801e1480070396a680008080003d0afc78811806a308011a080017b10fe2482d80827109000764808e08049df003018804e094254003e1afe7000762158bc007407258401502ecaa4020467bfc4004608000b30614b880320801615006ff48052080092b04e4e0801eb664b4000c0a59c8100000c805606b62001860801d710018c48048080008b02ea6c802408029f3012f1480042974140048252dd4003c27693c005a080253110d4d882d608004d530b31c813a0ec8e80054c7607000c00803275029d10800c,
  0x80025935195c800c080046303241c8034080011b1349f480aa45f5c00004080018d02fe9880840c25b000aa0805ddd00db4c802228948800360901440014051b9c0016130c68001441b9f0009608022a300d8f4802a080056500293082105294f00460080003d08004cf03f571001e08a02cd00003c8048080a58b000c9c80120229200002cd838c00a20863ce9000248801803d1d8000419bd20005c08a208008a080351d031454802e9103f802f0080c9cb008f98802201fe0c004e0e3fb800124b9bdc000e080153d0451e8801caced80002608002950068ec803a0800167080089b00ccc1001401f04800180fc718001e0bc31a5000004804808052ab0002ec80280233dc00360803c6b0026a080600800b57006ba080380d985000182e2280004e270bfc004608011ab10cd58806c0803fcd05f28080aad7f7bc001608005d137d400859c,
  0xea9c400540805a2f000404808208007eb00307880182e5438001e080f0f100294c80389f584c00060804dc900067080ba08001dfc9a0cc8070080058f007dac803e0972d7b00002080220800db7004e3c803221dc88004c0800a67004320802c080024101503880280805ced00f498802a02fb5c0012083032f00018080360c057c00380800a3955feac803c08016b5000a54807208000fb027ce8802a0801bd70211fc841402aa6400520801c8b139728841008198d300228880a808008f9077ba88016080233500a014803c08004090f0dd48026033868000a08bb540024c8c9c4003815778c0004080109132f04c80d89c390c00080499c40016099d68002c297010007c01ae98005408673ff000030803c0800c5f45a54880240800fef02e290803e24494c001c087f30900002480180845fe90001bc800c37a57400427d0af0004408025d90010a880520800035080004348a22500c8,
  0x192630000808a8eed000020805a0814b87000fac802e08b4d000024114dc000a08000ef359d78808a080b657007254801e08019ab008928803e08017ff001874804e99d67000f4122dd8010e08004e10d18ec801408a70cf00007c8028080c4f1008394801a12a120002474a308001208019cf13b8bc802a080003b03c6a080c4a8be98007a08001df08003b901a745001c02135406900dde8c000c0802dc500117c815c0800419003f84800c080091d045414800605551800240800f0700165080146a1a38002408005db0a8b60803c1ba648001830bcd8001008005950d1268800e08019fd006ca480dc08006df003d148092080008b080010d07b16100b80ffc900032080697100269c80040830a790002dc8054080063d0101ac800c0805cc900045c803805db9c000408295c003202be680036084b1ed00041c80b8080018d8bd37c8042080125302914882b408061c9000fa08460080011b012660800e,
  0x19dff8003608003050a3d248028080003b4b3a148218081272500021481a809c71400320803853003628806a080811d001e9c804e12172800c8382b580010080279508b0c883e0058b8800bea31c0400200804bad003ed480280b5f7400300802429003d2c804e099270001a080137b004b1c802408003a10043948004080aa9500026480920800e9b0b10088028022a88003e080028100e97481e6107510024a0ae804005408018df0b78648042026190007406ab58002a08335f5000674800a080337f000d80804e7b67a400620801bbf136420800c08011d70146188048081a4b300009880ee0808e0100030c807a08000bf0887c880880d8e5800a4447bb002a60802813007bac818608001b1080035b02ac390016080dc270007a4800c9f3d74014403831c00062431e000241a2098001e0876fc300003c8020084c44d0000d4815003027402680deb94001e,
  0x8000e9182a84803c1d16b4000e08005fb03a078800a273f0c000c20df84003c089f403000054800608027e307ea68803e37fd8c005a080032900b8b8801008013911fffc880386d66a8007e08003350a508c805408c66a7000034803603e24800060805ffb001e1c800a080050300c5b880068ba484003061715400380803bb70012f4801c0803821002c7c824e0eeb68015008001b10138e8802408001d30f6b2081da086bf2d000044811e0806b5700d7d082603cc9b000300826cbd000b908004077328009008000e301576880660800f310077c48018623d8400c608016a90061e0803c080010d012b58801e0847af50002ac807808009e3004dac800c05d9fc00a408062ff0010e48040080010f016d34800c0a9cbed00000c80449b1d84005808043250032dc809e361850007202008c0184080406700297c807802612400aa100005335782080700800ed10033008014186bc800c0,
  0x3ec1c0002bf64e00004080159b00f58880e408025190045908066139a4c014a080106900147080742e1eb80012080762d000a7c802a3cbd10002a1d40a40006036ad000902818d0001608001af0308c48074080095f001acc808207a9b8011a09e3fef00000c822e0800071411e28802a75afec021203f3500262082e1ef0001ec800208000e30234f8803a2601e4002005b10c000a08007eb003720800e4f176400ba1db8d000940ecaa800d48b75c0005a080397900713c80420ef6c8000c05c6500042223d9c0022080199700220880080800a8b8e1b88800a08005fb016044803008032290006b48006039d98003608017f301c65c805008095270065fc800cab87a400400200640032041ef000e204185c01340805f63012ab4801e080092507cb58803612f4dc0046080051513b15082d8080092b0ca58084ea,
  0x8017b900726880068b3fac000a0979f800620800a9300c14c80420800ceb014db080240d20e8007c08002ab3937508060080028d18d9508026080044f03894480240800815021c9480660801f390023f080300a2274f0000108052080031d9cac5c800c0993fc00080806e45000514802ad3541000e407a0f801f808013eb00a318809c0803161009ce080220801c99182dfc80f80904f8d00001c803a08c6b8003602172c00e60800aed0721c0801c6b0f88001408002f9bb3e20821a1d1b04022e08018b90230d081d627f004002e08753850000a8803008a2155000018808a5486ac00320800f7f137d10807866e6800018080195b00095080040ea1f800c006a60800200801727039758802e080085d05550c808c0201ec0010080300d00438c804a0801d71161360812404bac801520800fd100178c80240a933c005a0833d91000088812008653bd0000e88012080099b561ae48058,
  0x800097080047f01f7c90010080013900f7f8800c080031308005d5007a110002080aee900baac807c08001f706477c80ae08028f7001188803c08024af03aa4080b608002650f029c800a08033410035408030504de0008c01f378002e03536400a2942f78001203f24c001e07ff680032080064708af748042122f2000220c774c00a2c4399802ca048cfc04821e55c001ce08049e70003ac801e08008512f4428801c04fd1000364fb4a400080800ae50017d4800c0b9e7c001c051b1c006208002e31112e0803623f0e4000c0462f4000a07a9e800ba0800f6b05abf480a8080966500039c807e080d891006d9880a40c988000240244a8001c08000df09b400803001a9a0001201b36c0074b30d0400e2080102500da70819270953c01680820377000414836c03bd0c018c0a62c3900000c801822fa94002004130c0012,
  0x59914c00220f2a4800080846a8f0001a88082080010701be34813812f2ac059a080368b0006c0820a0800fd9006054804a37da28000a023c0400328612600006080023b0a065480540800e710ccc74801c01c6a400122d9ab000020840ab900007c803a0802203005d488044080326b083c30800c08001010497c88054088fc8900007080045362c80054080002b190560803808575470000d08016080046300f03c81520805a29000ee0800c246f58001c080020b0f75f080060801183205c5c801a080018db4b9f0800c080031d01a04880100800cfb3fa248803c191e20000c06961800263e7cdc00360800409a4f8f08024080899b001fa88138080259d00921884444b2e7003a21594e4004e08004bd00497080cc170a58001084e1a8005008607fd0000c880040801bf70026d08024150888000207382c008e080518900cd98801a440b4c000a0801d9503c1e0802c,
  0x80285d0006f880420800b1100ae4c805e6ce1a800180acdb80056080af990087f480280800f47018dec815e0800fd11187c0800608001c900dcdc801c0e87ac00921126480006080363700224c808204c518000e18e3740004086ea40056680168002224c99c001e080024b1545d880a408001a5011b3080d208071c900050c80e2080578900493880e007be78008a09df5cf0000148052178c5000200a4ec4100001080b20802285055404800c0813cc01460815043001e2884180802f7d006318805a0800047060ccc801830ec7c001a47e4c00052080035900fc6c80fe08028bb09f16080280800a212155508012de27e4000208030b90008d880100a86d801100812eb30001488048080023b00e2d8803a0f80f400500802911000b3c80703ba75c009208055f300c1c0803008010a500106080ac081d9ff000348802008018eb039278801e03536c00820b6ec80026,
  0xc626c0003c10eef8000408001cf45d5c0802a04908c0014d9fe1c00060ab928005208118e500140482f0083eda700023c80ba08000b505e9c0806c08003a90800751007bb9014a0800883009fdc81800a59dc006408008dd0062dc8038080d27f0006c4811a1800007271258826a4f060400240366940022080fc29003ac880420cd614002408029c302b3a4800808002830503bc809a571ab8001e2b323c000c078a5c00307feeac000c180001f20c3f4800805fb3c0010080142f240f24804a08004c108008690039e9004606f87c002a085d0310000488018080049d33d0c8803c0804a89011460822a080098f001f0c800602428006820a74a4500000c800eb8a8600046080003b100003d06ee450018082a5230000548006081b775000858800e0804a8701a1d480160b72d0007201fd3400b60802d3b000a008004080061f07c068800608ff3400440801cf302a9d4805e080684b0029288020,
  0x8001c90160308348080312100604080dc08009490095888026188474005a8077b800ac08008690123908036080568f00063c800e22da28003c0553d0001e1ef494005a7c5440002a9e43dc001c8cbdf4005a032e800050080042708005e700586100e2127c2c01b60800e6b001ad080125e868400a408052810010dc80228235000048a8c0f0001499b6c800ca14f9dc0296033398000a08001cf3391bc8092061210006c08012df0060e88010033a08002642f5d400de4d9cf000064b544c003408133cd00062480da0806e3b0011a8819c080044300351081104f5f7001a202453400f608019a308e020801e31395c001e052518000cca3d70004408001b7099608800a0803a03000774802a080aa39004560804e07c0d4003c0816d3900057c80320803e65005db880040800ceb1715a0801e080004f13cd948092,
  0x80adf9000198802a2036f40018080571300044480ba080061f01d6a0805c08016f7005e1880ee06b01c003e0801ba700089080b201d6dc00b408006ad002184804a64bfb00078080050b007480803a080446500050480bc4359a401ba1f602001b84a01b0003a0800125014dfc80660800529005a30805a170a5400080438dc00b20802ccf001098810408012cd080140818060b3c0002408006653e2f188034080293f0195f0802a16590c0042685158004a06bdbc001c91f104013e1b4bf000e00a35b000120816640030becd0c001652e900001e0800af10061bc801408002e30c65d4811a0800fe900378882e02508d8001e080377500f06c802484fcb400f60800a990017e8801e080011903a41c802682913000360803341048eec805208000a74ff62080060804115038964806e08025b1017f9880180b24fef000008802e087c3af00003c806e,
  0x4db93000280800007080000ba8c001401806fed00026080035505656480120800ad901766080a81e99b0003c081f55b0010d8801e0ab36400280800cf71d325c803e08000df080026905401100b2abd734002a080035b04927880ea84633c03060538f800ea19f05c00385713ac00480e54fc000a085a1ed0000f0803c92d2b800900877a49000108806e090a5cf00002c8012082f35d0000b880b46f0e30013c08018c703a51881a409502830000308056080011b029bf480540800e1d166cc48036080121d000fb08024681dd8009008002ef0347988030080838f00b7e8800a080cdf100558c801408079910003ac800a06ce5800301f3518003208207d100016c805a31ed00000608320b300011c802e80284800f00804cfd018948808c08000470762a08210028e8000483656f0003a080654d000414800c08fbe4900003c806601e558000808000a3080035503d0b9000a0800bcf0016bc804e,
  0x77496c004408005ab006184812439501c02d836902c023408003b300b83c82d60800653107120802457cb180012083d1e700016c80520a56f0009c0800871033e288030080136d010ae8803c1f2e40001808001d339255080300f9ab0002c080001d08003e50f1d79004208007bb11b2648018054f14000a09a1d00050053ef0005a2d8744004013c62c00363ce31000080803dc9005140800abb8654006601ba20020453302800740800419043c30811208020c50064bc8084080062300927c835413377c0006081a953001e90802c038d68005867e5580062082e51100014c803402a3b4002a0800e27006ac880200a7892f000008800a0ddebc000801b1b4006c08039cd00152c800a080f4750064c8804a0854269000034806c086767500004c804801af4403e8080302900441c801a0800083115418807c081f46f0000c0801a0811bfd00094c801e,
  0xa072340022147fd800020832b2500017c8012c17d10000c04a4e800580800d2d04bf1880320808f9f00103c80362df8a800120e3cec00a80806593009c14808e0825505000e88806c0802ba50021908078192d800018080144d14d0f0804e0aa3340012169830003e0806fa300024480460800115080017f01a659002a0800c0b00a05c80b0080fc9700013485b008046cf0054fc8236cc5a38004e089cb5900001c800406b0dc00446ee1b4001e0801a170a14a0805a08046c7019a8c801c01bdd40038929d8c0010027eac003008002599406148194084c807000074800a8e0f9800a80e9688000e0df25c00d008025b10045fc801208087c7009a38800e08002f5067f7c80100813045003264809e080edd90005e0804c0801025017748803c08044f9044310800e14bd8c004801b8b40076080041902fd48800241edbc001e2aafa800460805179002904803c,
  0x89e94500002c8042080330703b678805a0805f65005384805e9109c8010e06d41c000e1a03c0002a982114005e43197000240801843000e88803008000b5c6a758801e22058400d430292402800806439006cfc8264029d3c0002080033b0086188036446be400162a9cc0035c72300800f468a720005431d47800060d12ec001208000f100f378802008009590db0f8807eb7965c0016080159b25b060801206d7f40008044b0c00423f6d180022020b2c006808017e1004364800658c588001811bcd80058082b6af00016881380cffd8000208000597d059480a8080045d02dfac803a0801c8d00c7b08200081f03d0007f0874e0800fd35570dc8030080023b3c693c801e12ee68003c08001df1ded408002090336900002c802807c944008436f80400080806b59002bc4808808000e9017c4c805608049b5000368801e,
  0x800b2d41840480920828e000580440d0006c04d7d8078e09bdc8d00001c80221c0ed800060810c870000e48038080035f00544c801e084580001808018d9010510803a05658c004810164c000e0809953008650800cde2858002208090af0009fc805a08003e57fd9a0801e08142870007ec8074a07cec004608007bb14e2908036088e3c90000fc80140800fef0095b4800408029a10059f480b6080099b181e88803c272db0007c02b7b80044080275f0018d080060551e400180803419024ee4805a835d80011e53a83400d80800f2504316480a805f274009608137c9000138800c08005f30081008026081268f00022c8070080114707e3b48092080616f017c50804e080160f005f7482dc08001b1009d6c8246044d10001008007550c153080a208003b305b5cc800e081056b000770824c05e2f8000a0829a83000b1c801e0702480020080016103e2b88010081b593000bb8800e,
  0x80a8550013e884000fed7803302962c8003209ba49300001c8018b5c58c002e08009eb8181188030083409300004880382930f8000c0806a3d00b1d0800a0cfd8c000293e458006408a7cff000090804e09540c003608000ad080022d02f2c9005012012800ae080450503aa3c8022283d880050080156502270880ac037e900086ae4b1c001e083a7810003b880724d6704016621cac801c40806e750179908148080bc330005a0823c0e2d6801ea03873c00264e9328000a022704002604b368008208003c700bc94800e150ef8001e0806f9b00366480640816fa90000fc8042080094fbed1008096034be4002008002ef04630c803c080008908000d302b19d005a0845bbf0000c880040898200006304e54004897149c0026081fb3d00011880220298440062085217700029080de080676f01d3148022033f30000208019ed02812c8094,
  0x8033350719b08034080e963000258803c081ffff0002d08026080047f014f24801601b91800180803599000f4880440802e390423a0805207545c00080825055000aac809608001f3aa5180803a08010a3246684808601f60000280800c9d33c33080621e58dc0046034860007a545a9405040800751002714821c08287c50000ac8006081b8930008e0801008019c7000f008018bf10f0002c131cd800360c5e4c001033735c000e0805c0f00a310800a0802b7b00426c8014183d6c00342b2a4400c608009fd00ab60806008001df0080a0802a08011c509a1dc80fc08000c116a30480260800c6d017d688064049980003210857400520800ed502cce8805c085f525000040802e8685e4008a08007d3088410801816a5e00050028d800078080035908003970082d1001c0800c732214d8803008f2e6f000048803e0800e950098bc80be032a00003e08061cd018aac80a004998c021e,
  0x8576bf0001c4804208000ef0800199017f1900604ae7d8001e790904001c34f5b400020800a633a0f10800a08000430994148006080574d006450802008021490007f0803a05b3ec005c0808bfd0008148052080041900894080240801afb0de7388008033e3800400802e01088758810a32e5bc00460a8888007e080fee9002124816408014590024048030080002b080006506a3ad00e20431a002f608136c900029c808a08005c9080082300302100820de15c004e080017b82b84080240801159000e58804a0caa485000004803c08001c1080023b0aef0500280805585008bbc80569941b000f408079f7007ed8806002fec800560826cc0012080545f0209a8801605df84000e0828e2f00043081aa0a006090000148352184908010208001b108001cd0af6ed000e080264b003578805a05b714004e0808d410002f881de0db93c003608149a50015608056022094002a0cefe0005a080064d61a0e48070080b39b00042c80ce,
  0x8000b5053e2c80429228d8003208099af00020c805a08004cf00347080480845d5b0000a0808e0800427006b0481e01ffe0c01f4a1e63401181937ac00147db6ac002e0c448800200480f8006607dc8c00d802977401c8081ab4035a080095f3ed0f880066bc98c002a0e6438001802b708001003ed78001e0f8fac003c080ec5d00021c80aa08001917ea6d08022080d837000cb480326f4a1800042340000042059d54003008008a50134dc801e12d7a0006c043878002a1920cc0012080121f0071708032088234005801da3c002a05002800ae18ce4c03aa08550f10000e881000805917001ae88408208ed8002a61a1540014a2bc54001c08004a900ee5c800883c2c400720b0b40004e080025f00b89c802208000d3090a208006080017f02e7ac80789193bc005c,
  0x56028c00080303d40028041f04002634fb7000720f73540004080afd500018c806e1a6f68000a89922c000c3a8054004a08001bb01dd8882d0b8cad803942db220002a3c5f7c00600800dc700141c80060803463003900800e13747c003455b504006e8b9de0003c0881a8008e0801ec700c6548024091d04001e0800b9901cc68801e0805c750015fc801e08012d100e9d0803cd03308000c08001f7313f80807a0800047080004f089885006608002b303cbc080541bdce8015003f568015a080014b06f414803e58b09800e8080022308003f500d7e902e4080038b2ed7d08006038e3c00ca0b5ad0013408002f92cefe881de08001f700717c805a080a463003b588006080028d1e17f480540805d19020124804808277eb0000b48080081e413000284800ac6d9e0000602f42400b40804f09001e84800e08026dd0011f0801e85cd540004,
  0x20adc008a08025010188f880460218f40102684828047a08007c3029724821608001df01b5e881322330040026230a080076080ea89003444800e08003e5025bb08072080018d07508c80180800295009b6c808a0801e2b00e3f880364e1bec00880264e4000c08004c1007374800208b67000120802a5f000e148048080a94300a1bc8024081257d000334801208001af03239080160dd4b4000e97b1b8006a07f38c00200805d670035e4803c8969cc022e678d60008a087b35b0000f4800a0943e5b000018802a080249b006c84802a082d5f9000630800202bacc004616f2c0003077fd6002d608008dd02e104832c781cac000c0247b400340811d530001bc8060297cb400c6025950000223f6a400460800083080009705898100440801613033f888010080da7d0059e8800e08012b3142ec480e2030e28001e0800e2104848c80a408000e500fbe4822c,
  0x1fd700001e08004b1008e1480020800761017a4080461b5424007e1360c80018080e90f00121880aa080143300bb24800a08022f70064e080381993d0003008005fb4ba39084440801e4d0590d880700809c3500f6d883807567e8007206d7ec003a12ce10004a08006ad015634809a0802029080b68809cd39ef00024080002b2423b880200801af3000c28802a4b013400063866480034080063dadcf40801e080704f001a948050398054004208020ab014360802e08057ef00195c802c08082d5000f5c801e080201d1208f0803608009ef041dec801e08083d50149a8800a0800a9f0124a4804e08001fd03d8d88072c8d8c400060800985007d288030058e7800480800b9b13cf688090080c1150051a88068080006d31578880100804e790162788044195b6000100803c4f000d8080420800281034ee480180464040048252f9c00b69e63b000280800373038280807808003df0126308032,
  0x80060718752c80360801a23000ad0801c0815fd3002208801ec64be400620db17800460801915192abc800e08022a3000850805e080210d01e6b480060806d990020b8802c8a0050001605c81400b408009a381ccfc80c82dadd40144083b603000044800a08008dd02ac30801e17deac00aa08085a9000d00803c080b22d0087f880fa2d285c006014535c00c00355bc004e08003b900b0b8803ccd26c0003c08015d703e238800c03eb5000561f33fc006491a9f4003608001fd2cb6508002412c5400820800ed10162488068082fb730008c880100ee57800540800a85008730810e0800ac1002e5c827808032630009c480eea9f48800320802f830020b4800a09c510003e3bdd3c002a0800209007600800c8234780036289594004c08008412749ec806c0800035045954806c0809b6f00021c80aa042220002208551ab00009c8014080148d0035a4803a,
  0x6084a000820800b47002ba4802c27481c0174085756b00007c80900809b93002f5c80f07bf7ac01f6dccad00066d37f7c00c00800943008f6480261990e8006c080022d009740805a08285c00f408274c001849cdc4000e0802c59000658802e024624007e0800e2f008a008144090f93d00001885601a2738001208005fb080090700311d004c080fe630027e4802a0f52f800686d6108006a02475c009e059b48003c081a7e5000cb080280809725003000802413a0580024080264b022dd080140496880012084490b00012480240842e1500019c800608005514e7ff0803a08005d500638480d8080051b00ef948042080016f0830b880c813d19800302f20a8010e083207100047c80d8a3f1e40018206c740004082c9b700048c80060806109004008810808001190508c8804808004eb00a81880540800ab500402082300801625010a8082280a3070023a,
  0x8049d30114408016080110b153edc8030021804009617ee18067a08001d304faa4802e0855c390001388056885464001c0800a6f1a5ee4803e0fae38002a0803bd70647d4811408006f701b484800a4e59b80020080009d021278803c6f79300018080055700c860801001af400062087714d0000a4803408003550a9d9480621b5e3000040800581002bc88026081d17700026c8040a3d72400ea8ba2c80060869c58002c3ab170002403ba58005408014cb2a5660805457bc48002e082e7590000fc84aa081a3bd00172880fc080043f014610831e0801a5100087c809624c0a8000ca0c4d00008080067f1fec40800669cd94005a080092500d280811a11f684000a83f748003c0800f5b55bcc0803236c5540036081ab4b0006b080280800d1f007f20803c7467a800501d56a800126c6c34001e1a3968001e1a4fac0006,
  0x13840801d00802831000d8882800816307000228829608000e91481ec8018191eac001e0801b6b0d7860807e08cd76500008c801c080087163690c80380800cb31a7934804c085531500012c80540eed34000e08736ff000020802e089ed17000084805a9b8590007212798c003e0801c3306581080464d5cec0002080166f00c3e080a00800737004020801a01dcd4001808012bf1239948048977474016c080004f0e628c80ae0876d802640d2630004a0802f7d000f7480422afef800540800823745cd080a2083664700044c800408000a308004c1021dbd002c039ac4009c1bc6740010183d8c00ae0800029080012546d359004a05ba84000c458fe4001c24cc2400746fe3ec001e08013af3e1f10800a08021b302d6e480260c9af000480800139011aa080640223c8002409c63000a40827d801a40802e07001580801c0871203000198800c197af00038,
  0xb2b9c01620805c05002e8080c60f1674000c080023b00bcf4803011df840006084e83900027080600802eb7008c7080500298f0001e08017b3005fe48072751f30000c1ec14800048231d00024080224b00070880127c51d4000204ff6000720827e9b0004e48022126f48015e3de05c011408167630001ac853a2c4b2000700804eaf0093008072080014b08001e702b135006e0849c850001c0800c661c78004624bea40012087bf2b0001088018080122303037880080810aa50013888034659d90000c080042d22ad1880180848f430002288042db9e4c004201ba80005404342800500684f8002e0803ffd002bd4804408005030df3dc802a392600002808001fd08003d100ba9100080800f0b0282e0802808004091810b0801a082ef5500004c807c082cecd00078c8054080476f00f9b4808a08016eb002328800208026d503f16c818408138cd00137480aa0800a9904bb1880b8,
  0x800d556fb0a4819608007510030f0802608188270000c4801c0ddff4005ad6c248003c0891c0001e0806cfd00317480305f268c002c08e384006a0800e71010488803e08001f308005b30109650016080119b11433080020c355401200805815011fa4807e080016f0a16f0803c0800455090a2880900800281006688808e0a18b6100000c8062080058f183da8813e0801511029e3c837e08027c10020608076080004f080033b0c243d007823502c000c0800199035754801a0801d750efee88040029598001e0801d4b06288c800613e1b0006608000c1024d5c80560aed2d3000008802208004451884e4806c062fac026008152630003f4800408376070000e4801a080017517e360805a08144250006ec8022083482f0003188020080038f016c7880401a97d800900800c0b00ac98810a080092f00509c802a080003b080011b074361002a0801b41002a8c82dc08fccc004e08040eb002428801208087b3006af48004080033704bedc8018047154000c,
  0x80044500876880640808963000cf0804408003a90291588018809048031608002ef00509480fe4044100028080229d000720800ea8748c0028080127100545480060801807042a9880140271c00090086aa990001a0812a082b7dd00012c851e0800463db2f90802a06e6bc006c45b1f4002208027a7006a2080180801f99002af0801e0800161080033700c87d000c081336300021c800c080f0a3002c1c80020800b23405080801008032cf0320a0802c034c48001c0806607017910801a090184001008202c70001d48152260488001c0800853095e2081d6083283d0002e480ee0c4bd8030801a81800f00803b9f00482882760800727543bbc802408000650278bc800cc78a0c0052059ec80006080065b16560c808c01e58c005e0217f800540808957003e10800e1fb64400a608008590125b8802c0800b93029c90801ebcacc40064029364000c08d3d450000548030080128f11241c80ec,
  0x8000c501474082e82143900004080001708002b37341190024034aa0003608001fd0113c480120202b0004e0819c390000e4801e080047f042498800e080003d0800101249945003a487b78001203b514001408011a50d562c80221835e80002060154000ad59180006c7271b8002a02bc2c001e07bd9801b2080048b012364806602703800d01504980018080067f4a9178803c27db60006608a6e4002408016db003b4c800208001390e7818800c083ce350001f081780800a81001680806208012b502c71480169abc30000c41bc6800a20839c9d00015c802408000df080011b157b9d004e080d4050081308056025d9c00220641a0003648003c0062155b300048098fd370000208238080006d08009550296d1003c08007cd00ab1880980800e5910c658806408068ed0048c0805cd91a6800cc0800b99263b70802e137fdc007808006cd23d39c801e0818a3f0003a88008,
  0x1cd084000a043d10002a08000b3080058f0451150020c3f6d40024087cf0d0000d480221c2bd000080258a0007c0800ed500316880240a1d600026080c853005084803c0801fbb10d824803408006a3005e7480080c83440022080628d004b608030080011b08007cf010a41006608001150eb98c802a080069d0194a080860a937c0034082fce90000b4808a0809de70002e880480804e190027d8804a0800dc9001834801c7a3484002aab8b08006c08139c90006f08074081806b0006f885383a00380126097d3401380909fc00ae08021f1034c2080240803199000d98802010c53800640806ac10009908014080170f007708802a10132c003608006a3047788803c0802f27015fd0802a0bd9d40084080194924cb6c8120080134905c65c809a07bd2000060800167010c5c80360803cbf0214988012aaaad40014020b64003c08041150004cc802a080090703c1d080962c060c0492,
  0x80051702baa4804e080059f008998801e07f99c000a08008bd002928804408012790034d0802a34b51400302b92740058cd2ffc0092074488020e080f0170010a4807808002bd0060cc80d208001191e91c880f20800a6f0199dc801c080043f0099fc803e080332b00610080100804fbb004aa080546bee4800320a361c002801d54400bc080010f0f63ec81f203d0a8004c0800b8d2dc2d0808c45bd38006c080040f3e522081182c3370001415d5f800ee84257400c6261d2000140e11280034acc830000835cfc0002a5be8d400160393c0005a0800971001bb480d80802f4104e0e480c00237e40012bfbab8003c080127320afc080b00395e005c8092b500012081742f0010bc800267e908009035b738001808015f705ddd880240a36a7900001080c00800bb90075d080964553e40018080092b0021148108,
  0x2094f00062080cca3000284800c086ba1100017c80122c75b000dc080263b000ee8802003c6680034137430045808001bb05ff60816c08016c3003f78800608020ef005a6c809208acb6500002881e013af38002a080383302abe480a00b5e840066084a6ad00037880080800bcb00e788804e0535fc001c087134d00006c80060815eb70006a8805627c61c007236ab6800426abfbc006608024c5000a48801e08122b30017b48034b325fc00120803a4b001b60807808001b1014fd0813808000b30800239030e4102e808079d90034b08050469130003645118c002e2e5318000ec3d99c008a0f2f080004027810008c0800137020458802408016f9013b50802208032ed05705480080838105000374804c7c7ab4034a080006d211970807c037cc800b008008bf168e38803c0800083022ba0804850d310000a079794000807aa1c0046080ac270001e0800e,
  0x80004308005c9042c0d003c0886b0d00003c803e024b38003004d55800360802cdb00430c8210088ee01000034815608c9c0003a0f7c5c00d2080095509d9c8800c08038e300b730807e081fe3d0014dc815e2ff4b801200804783001e5880101274e8006008011692a7a888048080061700e0b88044080005902b2a080641620d8000c0800d3d171fc0806608003df01de148012094d7f90000308060080085d0e0550801a0800151014e9480e404a46401200821e6f000bcc805a0806c5501cca080180801a050330d0801c0483a8009c08003f1007b00802402bde801020801279052074809643a2c8004e0b8e84005408012fd00162c81ac0800df311450c804201aa88001e0c824c024408001c1d8f72c8344080cbb900605c804cda9e2c0030080134f11c94c8048080047f2d6e64800e0802ac5000968803608000f10340348016d34460000e081551100052c8036020098000a064eb4002a,
  0x805dd7001c4c80840832b6700031c8024436084000a0800a9707a2b080846f0e58018208008dd18538c800634d1c800100800089057fa8800201cdec0016080285b015af880060804223000a14800e0803ec904d840808a0801fd306565c819c052464019a0971c000a80815aab0013d0802e0803bd10097448276080026b0817c8818008008cb13c3f880ba22efcc00740801051063f648012080618b0005d8803008005e7045f3880160395ac00500921d4500001c801c858cfc0014080d72700233c80840800d5527bf2c815023996c003c04e3c4001608000e3080011929c6110002b249fc000ca4ce84006409b7feb00000c80120800059077d1880d4051560003a0800b8d03bba482fa0a3b48015c08088370037808008dcae10000c0802b7b001598804231637c00060715b801e468c70000b0a00b200006081183d0011bc800c08081af008e54803c08007bb0042d4801c,
  0x80003506b09080160805d0b000ce480b44f1c9400200800e751220e4803a19a6b8002c3e497000300706100034080a3fd002d18800808003ad007f18804c056580002008071590053c080ac73a56801ca593e5400a8044e24001e080732b003dd88010562938002601b7ac00fc01d41405460809991000478803c081e515000ce0800419ddd8012e08f0d4003a080059f45421880240803161000540802c120b08001008000a31d79488024080146b01c98080661102a40012080101f0f1770808a0802b310a6314803e382c000046080041b3c40ec804a080644f013be0800a044874002c13b814001622af880098080179f0e80b8800608001c90b7d4c8136085fc59000060820a0801d5d0183e482e8020cf400362e533002d25f7ae400220800dd500d7b8803642bdcc0014063854002a780c80005a0804ab10018c4800c,
  0x5f6500072386d940042338fa8005407aae00042049b1c003008020b9006224807608450250002d0803c080060d1515a880b40801c13000c30801206b154003807cbec001c55bdbc01280862105000254818a08145f900018082b808032e90049b0801e70c9bc000c080107b002ea4803208134050037288022085a0e900006c810a26c000004008169b100018080ba0800469009f24807208029e900b448816e6683ac0032089c571000028805a0b8e5c00722ab090000608017e10009c4807206a4200012ae6cdc00249ad7bc00281938b40032080417b0011c0802a080035b08003d70045ed00360800eed043d8080040800a6303fbe8801401f9d000280800ffd001b00802c0a076800ba19620400421e7ab002a6080183700265480c408013190391ec81260a1bb00116083c41300017c805208012971c914081fa08280e700028c8016080033b0045608008,
  0x80076172ea44802e0812701001710806206cdac004c01dbd402a0082734f0000b4819a300000208000e9d02f6f40c0020e00004e0800cf780f494817208003cb10518080c0080b56700750080742a3c88000408017e90028b080260819d9b0000dc805808016e500858c800e0800c5f0013e8804c08012790a8060806e080377f02db3c802a08e0300018081e1f300070080280800419024a508102b82ffc0032080017f0161f8801e08016f700151c8100aefb340056080047f3ab9a080b408077b3002fc880780c54e803babb80a4002208509f50001b0804e08017410a599c802670ae28004608009eb003a7480a406439403ae080ce93007d188040080013d5760d8800608102fd002994801e08054df00045080080ae5e000580801b73182130801854d9800006259284000c080144d00ab6c805a02a588005c080125f06043080e2346a34004e07ce9000c808001b700e80081362254bc0092,
  0x84d4100008080bc0000408004b1005d78809c10000c775b400803602ff6401a003ec2c000404d9c400780857f8300006c8056080c3ad0027d0807008013670013b0806836b30001a408107fb0000e880220f32f400240809b45003dbc800e050b30002a329d4400120800641017558800a0c2f1c001a0797b0010c0813847000678809601b12c00aa08035e700c02880b2c9d77c03023a7050006c08000f108001f314c999017e0800bcf7f5c24817c083e3c013608004e1003f48805008009230374d88124090e1bb000030803008001a3088590800c0bd28800320c02d4000a0800905031440802a080033b990594801416fb0400300800301179e6c805a05941000660801d7b00d564800a022d10002c3f21c8000c08017b906f9a08004080003b08000976ee759006c08000430a9980813e0b223c011c08000c53142cc80249e73340018080010f080042d013c6d0054,
  0xa463a8004c093d03b00003080020bcbc400ee0816c2d0014d08014307648002e0805435000444805a080d6c70024a8800e087e3d900003480221b0408042c0802fd1004ce080440809301001f4880340808f3f00e7908068b09920001005a000006c532428002a08005cb014334801205b890021e6552d40004082c94b00011480600800329d76acc80aa0a9ee8000cc58cc0004e09d01c0034029a3c0030080429101a964801202c988000c0813f6d000d20800e0804ffd0249ec800ad5ddd0008c0800305433bf88018080dc9d0029d880a6a2b69401160ccad0022c031fc8004a080316100bb3c839a080b5ff0003f080d20806193000c24801a9155780036038f4400720802f2900396880b80830a910000a88050dda9e80030ac0aa8004e080759d000a04802a0468e800226bfdfc004e411fd8005001ab28001c,
  0x8051df000604805a0843f8d0002f880040d39b000d8152e800002a2be0c01ce4ab120005ad4459c02a40807fc300120c82e809293c500000c807412fbec000c08261cd0001648052081dbfd000330802c1e9c28005e083e7670000fc800609213ff0000308014080470500150880a6cf1f8c000808001f700c61c8016d33c200036080413b00048c80480800727020f1c804808c6ac006e051ae8004e0803ebf003df4802208005a70ef6b8800841efb800d00803ed7002d7880a808056e7001908804208095b700a3bc800e116ba800521ffbe400021bde5000303359500018080101f163180807808000fb0510108046444b1c02061abf4803e4073d3003420b78b3900000480700804229000f84808a0800fd90012d88060073728001808e848003c0800841122fd0804410f748001808176b90009288010080c595001518800c0804bb5026a60808c,
  0x8000a3034a3081420655ec010e080094f0021f0803805b100001e08008a537865c8006080094d002128807608001b73a1eec801a080028101f80884962ea76c006c08002810176c4801e08bf285000078806808002e700f3b880b23d1a0c003e080085f03a058801824c17800522bb0240072064710001a063394001e0800d0f24b080805809477000e60801fa50ae0f481b4496e9c001a6803a8001c0204f0005c091bb800280800e7108da6880b615e02c0052080028305f65880783850c800120861ac50000548440155d74012a0800da30153f0801408466d30000b880240800089033bc0803a04fb0c004e08005151f1df080300809c65000ab080b608006a30042f48012084fb2900004080360485b400701af9c4000608000830ac1e8806c08069df0009f0803e08001a506809c80ac51d194010408002e70168ac801213baf0007c080051127c4f88056,
  0x8002653a4b208062080273702435c8036080e279000a90804e97c0ac000a08004bd9544808018025770004e6394ec003008005290868bc867a01e3a0001608028030a152c800e04dd6800240803e0f002ad0800a0801f6705cd3c809e080100300da8080b4181b880072141ae400461fc7e800622381ec00f40800a75d87a94808c080444b0019548004080298704bcb4801e0b7ba0009212094c004608002f90b9f10806c0800241299598800605a0840002080227302a968800c92ccb0002e08000f1052884812802bc4c00a802e3e400a808db1bd00006483fa080007102a690800e08000b5013a3c801c08024dd0f3bc4801208000e901e228802408005db003f3080ba080007f47a5048032080167504c6a88058082dde50000a8800208114dd005104806c082d35900005c80480802a8b083b1c80520803e1d01af888012080d32b000744801e0826645000708802a1b7194004208006170a8d208188,
  0x5962f80018080389903ab1880440801877002720800c08002f534940880240baa40012408004270b11f8810a3712e4006a086a3c7000030806218358c019808004490f58848346080202d0087908002032974001203c878006a08006f70020348006080010fb9b158804a0801ee3178abc805a1a00c0000407aa780020041438004e0800b7b22f87480820806e3b01ed0882e801b6a8004230c324001801da84003008014210369fc80442460a40066063920003408039cd075f488038082d6f10009c8807e2676d4001008006d30185c4802608002dd01fc6080180593b0004c080023b00d3c88048080ab9d000168817a08006a31ec48c80fede2b580012080a243004d6c80400800fd3001434822e080fdf30005b880200802063001b38805a080020900735480100973ec00200801c4f00bbfc802407daec000603d690000602083c004004cefc0042,
  0x8001250212b8804208494cf0002dc806035f214003608009f5060a98801a024e14003c0803a1f001c3480940800e710081cc820a080055d037e6080089744d001b40801297453bb8809e0800ec30608fc81a2080001d08000434a9599016a083d7d100004c80062cd7280060080064100300880e208058270050dc815e5407b8004e080a0bd0043048022096f480006080017f02898c805410000b5291b94801e080214911cfb8800c13ce60002cd4bcd80006082b303000a6c809401eaec00560800b5d006628806408d7a1d00006082483f13f00016080007f0697148026a7b28800160806e0300048c80060807b4f00096080c808000a7052850800c0817c170009f880e2080074b00543c82e454808c00060a14200090167840006401e76800b40800599016e30804208020a100081c80902d86ac0042080296901a3b8812608001cf08003cb010e55003e2f5c60000a08018eb12c38480544bd5540006,
  0x934e00020040de00024027b18000602d89c004009de2d900000c805c080082903625480cc0800223080054833a0800101b336e8833c080120d2e28708018080072709dc2080060804297001e24805005006c000422863c000c01fcec005a11b6e00008080cf6d0008508010091886d00003080662e2534000c0800d690024e4801463ac94007e08247f9000e18803c03c13000700ae510003e0814bff0002548006256168005a088c6a100002c80b40895b4000408008230383f48092180000b24db4080ac59800800da0a4834002a1c9ee0007808f4aa70000508396083a6e10001c4825c03dca40080080d687000f8c805e08b025b000090808c080006b08fcd8803655e8b40066081210f002300802842f45000080800e7d105820802425d8a800580805cbd0013688042020f4c005a0801d53000db0802008011fb001bd08004ad11680018,
  0x8f9e0b0000108084080092f0425388010b0d76800020333a400960802fb3014a58802e0801ac90293f4802408cf7c000e55c538000a163d1c004208001b10f8b20808a08061c7000a2c80663d830003a230ce1c0126075ff000900264f0001a01a47400d8342d4c0036080179f02980080283f89d0006808011c30fc220805a966fdc001e080094d499f10801e01c864000c0815dd9000b44801e0b5160001208024df11dfac800608029f3004430805a2079bc00360810a83004fd0803a080030508073c80c0078f9c00383696f4027a0805315000948805c08004c1004400801c0c7d2800b0174818000a0801a7b024ec480364f4fb800d44f96c000c408002ab0092b880200801b0500461880240802c5703d0f0800610000712c56048058277f74000808028510c9ff481900689ac00b6080564d003c0880160801aab0b4f6c8006,
  0x8002a105175080ce0800de7009b8c82ec080023900bb2c800205f52800180806e81006008801c0800a7b2344b0801e0800137080022d0105e500320200900024081b059000248804c06e430002c59b808000c0802fe703c0a0800407aec8001e020ba4000e0801445001480801e0536e400160e1348001e100002b080002f0584950036087d39500009080240682680062080028701f9fc804c19e234001e08000350457b0801a081599700015480300c7f15f000004804c3d5204011c080018500caac800a08001d3031ba8820a148d7c006c08082cf00096c84bc080116f00830480360800c9d006648805008198e90003c8801e431d64000a080045d008a18807809cee80014080dac3006440806a77cff4002a01a3e80044080559700e65080a20812e1b000944800608000e5080025f0babc1001e03c3040054088aa1500004c80780800ffb009bfc802e0800d8101bff082780730a0001cadc808002c,
  0x8010a30c9684809208001fd31c9d8815044cfc8005208005959e478c80848e0c8c000e0803373006da0800a080483d006fb4803209d838000404e0600006063d5c001460d3dc007c080050301770c8066082a2350002b883fc01f35002fc038678000a08005930379d48006080259f003c1880da0881d6f000044806ac69f90001e08056d50008c4800e080143b025ce8801e0f6fec001008419f5000354800e71fec0006c08009a900863880b2080064d62f5448002080110b019280801c04a3280018aae338008c23d500004e091b5f1000014821a3c38d0002008002b300ee70801c080594b000498804209cbf40042080022d040dd08018030780006e08005bf0109e4803c0804b6500a69c80781b3d94002e0806db10005a0806c022ae8001407c8200264ced12801bc178de00202084912f00009c80c02891dc0018094993500000c801e,
  0x80063d044e5c806204c850002a10294c003a0805fbd001b4880080801c4f006c98807008033830201788138080038f52e408801e080046301989c801408029650021a4801e08192b3000388809a080472300165c80204192cc00340823cf5000edc806cd15e0c022e977fb8013a1e578c00b20800137a71a208108020e500284027328006608077cf01a284803a0807063000fa880a428cf0000a80385900144243fe800720398a400040800eed00321c803823ebac002208208010001988048264c78006c0c7aa000481f5ab0010a3c9fec009a091458002607949c00a0080074511396481142ed2bc00de0cf468000c08140f3002ac0802608008db0346ac847409fd9400220800fb30622f8803608076850005f4804201a86800560805da900a7e48108080106901916c803c2ef03c0046140868000e08020e7042dfc8028,
  0x83670f000150800239176c009c155c5c001824918400180bc0440016080089b031e48800c02dbd000441b9428001c23793000ea0b89ec0026029810005807ec00020c0802221005f1884f8083aa290002688018dcfdf80022094734d00000c8026138d28001208009f500187c80640802abb02a6cc808478d23c00660817c630001f880c00936333000018800e5a3ca400102db9ac006801d5f4016e0802d3b00c610800a0802a4f033c6c803c0800d4f10e174803601ae6800540800e0900345080240817dc1000828802c199250001209070400708d4e54006cb48034005a01a7c0000c06055800c608010b101c0d4821c0802ed309b8d4840408002a1006f1c802408012b900104c809c07871c002816d8d4000208018d1005d088012ab223c00ca08002ab024c90803c0396d80098081068d0006c8800a,
  0x802a97000b0480cc080021dc3e0dc802c08070570011a480423fb0c800600467a8001c77b44000020385f4001601d910003e023e34005e6995e801ec080011b1a7480803008019811a4ba0805008003a90074808016076aac0014080114500fbcc817e1719f001e635d18c02e48861ec000608034370043f0802e02b23c000e08065710037e8800408009770378908014080b5a30074f880240801c5500b1a08030ab4e4000a2080044f12e08480420812ee70024b88034030d5000080804451038e0080040298f8001a14bacc002a0833a250006d08024080159b00a8c8803c030350004808004cf57f3a08004080013701e138830c08018d7008a0080368c9e44001a0e59a0005408004d508005e70061b900040812be90006f0822e642954003e13d8580184080142f124e90805c0801ee300078880a208006d3199a5c8030103324003a08007db01fe008048,
  0x5d9cc003c1da06c003208004bddca738804e19d38c001645798000304a5fe0002a02e43400602d1464000887e6ec0112083af69000198803008019150a3ae880b616e9bc00660ac0c0000a1e62c40090080402b0173c480e60800053519f40813c08001d31af088801a080015b57b32c8028081909300111c80cc09ad640018081d32700059480b6081ab55000af080a008005fb002850829c3f2558001601ae1400260800ad90630e08022081e21b0001ec814a0800f5300a00881b0039d08001486ce40003c0561e800100800d55002238802c0808acd002b90801008004ff0bf310800c0800a6129d7388026083baef00008c804848ec2c016e082b8530002e081a40c099802bc08006530218a0807e0800a9fc838d4803608000e557853880aa0cee9c00846f8d1c002a570da8001c08013f3004fb0805435b4880012080ca55004884806c,
  0x8001a3012ed0803c08003e508009eb0039a900a4080025f019250802208032c90021e4807e04a6d0004e080646700beec806c104c94006637b51000121bd62c00143996bc000a08111df000c308066080097100c9e48098958a7400127c78f0017808000831d7240809696c38400060804be3000cd8809c080ec1b0002d0809608006fb4e12cc80a205c220013e08003010079a48062065a200040080078b1484a080140801619002bb8804e073d5c005e092b2000500821c6d0004008024082a16f000118802808000c579a748806608008bf005ea480b40800b650580a480960800ffb00361881ac275290005a08c34ff000014809403be8c00140803ff1048af4805a0bea180016081962d00029480800c58040228922304035e083bb010000c0800c080bfe1000828805a08198bf00014480d2172e9000240a8e58001e080063d008afc80080a7d94000608009550559908046,
  0x1cbe280102a2180c0008080432502065c8048598e74008445cea4003608042b50070f08046082e5fd0005f4810e0800b9b0028088020080064d005a28804008011c5009dc8800e0800151080057700e1d5001608009fd1df2e0800e08015252d9914805a0837751000130834e0800ffb13dabc81c00802141000e94827c4a144400180a45bc009210d708002408079ab001ae0800495e48800248f1ab0002608038c9010c4c80184a899c00060800d8d7ecd48810008001c100f678805a3daf4c001208010390090f0800808f2a0000a081f5230014dc809008096a7000324814a057b280072082d4df00062480202647c4000a1ae6e00032080004308000fb499635000c3b479c000607db5800540803857003130809c07508802460878fd300008c81c20917f801b60802cad000a4c802a08018eb000fc88058081231f00019881d02c0af800480c8cc80028036c780024,
  0x802e9d00114c807a0758f0004608018b30d866c809e32d9b80016292ee400c015f444000cd973f40062037f4000280242100074021c0800540803acd0287e0808208072b30098dc804218d8a80006b24ebc000e097b0eb000010800c080011501e9388090080569b0086f881d2147c24060c02f2140060661bb40050080058f06bffc80180802acd0c823c800c31e21400460816bcb0009d8802c080341b017f9080900809883001fd0806a080011903095480a807548c0006081dc6f0003608014080de6d0013b8800c080257304c720805847bb300048338a60002c064138004e0801ac9001a74803c080305b05dde480160801e6d051c18804e192fb400086fe12c005a5bcd18011a03e86c0016080556f0133c880e60800d0300b78c868e08b33ed000060802601ae64001e146068001e080059501246c801824be240082,
  0x5d5d0000c08017a513846880b48c0af000fe0c9e84004e0801f51003e4882280b6fc8025e260c3c0034081cc51000204804e02f328001808007090021d880320800e8f125e24802202bfb0002433feb80006021da4000e080044f01b98080040800c911802e88006080cd570001ec80420804b130007f8803c0878bb70000f08032c58744003c08008e163658c8022080074b6dfb308030272c10003c081dc5f00178880480d5c18005a776b5c002608008a500257881a408032990005e0810e080079d82767484e436f96c001a080dc3100057880284053a800023056cc003a08008f500ce40803cdd6418004e080074597632c8002080076d002288801e3645d4008e04e5d00026047504000403057c003008018ad208be480080807bef007d8c80341cebdc00500aca14000608000d3044c38804867b448003c0800c41005ff08076,
  0x800ec311cc10800e084d09b00004c8042080ad6500047080360540dc00520802795000780805008000c508004e103a66100a012642001020288cc003e29ad60002a09262c0010082b02100006c80020873e8003673d6e4006c0804705014b4c800a081d7550007b0802456da0800e0028568021c080b66f0002b0849e01ee540114aff12c0004080766f000204801808007b5018f54804808001f304761c800e02eeb800100807f19002c88806c0b09d0002c080214104f4d8800a2351dc000606121800540800923005c10827208108cd00016c805226e4b8000808006531a40e88016197634000c084a23f00006c80387160e4002209546000960cc7bc0012080011b096690803e0c07dc011e02d76801b2080028310e41c8024080063d005d948016080044502db4080020805d5b000274801c04967400360973c800420800137062f348012,
  0x18d260001e086abe300003c80542597f4003814f35c001205715800180bbd1800ac0800d550539a080bc0801105003c68825e030c34005e0764100048080042547a5a08018080068381b25080360a4d99700000c801204146000021dec1c003a080b4f7002058802a0805585021a1480440800a850c17b4839601a060034e080363b0782d48006080eeab000b68801c0804fcf03768080060801ad5015f9c801e0f2118005a080035b00624c8012031b600044080364f0004d8804e0801c091b3d9c800a1e2988004808003b91d2ab8809608000672a510c801e08001b10485d08054027228002c01b910005a1b3f7c00100804b070028d480140800a6162c5fc80360a9bcaf0000088016080002f2209d4803c066a44001e081564f000168803c084a9030000f082de0802e85003cd4820e08000a3080013906cc79001208007f7006d2c80240f8a9c009c080003d3b73248018089062f000084814a,
  0x800301114de48096098920000c1d6818003c080009d01ed1080fa08010bb379bcc8038080529d00305c80160800a9f00e580806c080045d073c088054080187704e600804408008bd0189888052080064900813c804e57346800de083ea9500009c8056080b0b1006d10805a0801421019f3c803a3ff37800ce3737e400b80805c5100f93c804a0def8801f6080003b08005cf047f6500e408000ad080042d02112d00849cf6cc00ba0800bfb7af5088018080c8cf0017588080caee080024317de00042080307102cd0480543aac84001808127fd0002d480be6edbb800620805aa10038cc81920b936000d2063a8400480807d090013fc803a080fd31000798804e25e1bc000e08000610a81c0812a0845c470001bc82d2081070b0005f880f6a33c84000a251e0800da0800d870081ac806a08001150bb2c08054081c0ab000fd8800c08000350800071096001002a087820f0000cc801e0801bf7001e90808c8173e8001c,
  0x80065509b5ac8052080310002c0802a65001678809c080715d00368080d60801ba70050c480ea080024b018000800c02434800ce08000e9048044801e082d96700005080c60800d6902b67c80880811aaf0000fc804a08095050007608042094662900001c80a0d6ad0c00060ab63000441f87d8000408009e3001f80803e180001335a13c81028db6000060080312d003bc080be08004550d56fc823001f7b401c68b8048006c08026d509ab008192021d7400560801e6d006f5081c60800a7b00312c800605fe08000208008dd4fe32c800a465780002c4f6048002408000fb080065301b3a1001e08016250095ec8012034e8000e8080004f136050803208019b501e1f4805a07c3a8009012c628004c080006b0538e0803c08018670181c8804a1b389c0004080d715001d1c805c0800e5900547480401ccb0c001a0209e000dc0800a99005f28806c5cb65004620997140020,
  0xf3444001e0b0dd800480266e8002a080049d195b4c8036080022d006ca8801e0800d790361ec800c0855f6d0000b4800e080043f0fcdd8804c08000b3052f80800c0960b9100001880020fe924009c0801079013b648054027db400220814e09001d40802c0c5df803300a4df8500000883a808038d7004ca8800408016f9032850801837ce0000200397400024b683e8015608001c103fd9c8006081f4ef0004c080100800cb3001260805621d7fc00040800067062f7c80180829bdb00027c80cc080040700a2b4800808009a3004eac807016c05c001e08e0233000018800c08488ad00012080420807cd5002904802a080007f0477d8800608014e32a7a948006083c26300045080560e75cc005e080007108000ad032749005a12723c000e213278000408a0adb000030803c01d958007e01fe9c017405e8e4002c3a95f40018d2090402200801eef00878482640801d7d06180c8008,
  0x80013759ff80811a0801d230961548070058dc4001e0eba700044080009505886880120812c95001b6480180800f670a7dec803002632c003007458400220800dc70046b0804405c968006c0816ab1002390809a1a46240120173f7c053a080001f134f8880f002d4f800c0080042d069bb8800c0801e0b10d610805008000f10104b0802a0801b31000bfc808208007db03e3b8804e08025970767c4804e080009508000d36e29e100b6080279b01dd8c80120854ee1000050801808000a301f06080287351b00006080269f0314ac80800818d69001e04800c02ec3400460802afb0005a080f808004b1011b90815679b56c002a91cc90001cb67c180072080031d0247748134080151703e5ac83dc0800b470084e4802c080013901b0ec80240805c4700085c80ae1a762800040801b4f0429308024b17788009616530c01ca080266f0026188060dde2c8005a539adc002e0803481007c088042,
  0x80023b05b770803c080215b0045d88026080d7a1006c6480dc080b0ed0013d4803e0fb79800664e6f340034909a44002c086756d00002c800a08023ad00fdf8803e0800e8f34fb5c804e16c700005408004cd20c7088012a9e6c4004009965400aa080452b03dbe08076079e5400121c6bf00008084e5470000408042080e681000284803605c2700022080019102931c8092489e38006608003cb006f0480720817dfd0001e8805e0ed5c4013a08003010196e881686f6478015a0613bc00684bec6c01000f6f6c000c083a3670003fc800808045a3005674805a080169700957880700226c80036097169700000c819e08016d90217b0812808031ff00d4008010080007102346080fe08b64c015008ddbbd000014806c01c5640016080146f005dc08018080024b065010803808008830e34e0807020e8c0006c08003b30dcc088036080137b2ae514806801b0d40096,
  0x219f0006270c34c00de36c850048c0803ec90009e8802208072070175a48080080f3af000dfc818a08006d333dd40800e10d0e400700800dd5005d84803c03e79c00309658a4009c096a1f500000c801a272e000018080144d006e308028080f599001080801887ebb0000c080493d0026e880f202a35c000a0800fa31bfcc08056415bdc007266bd70018608005a712b37482e208532a30000a0821691897400e20801f1b004830801e08084470005dc8002697810000608013692ec63c800408002dd0b4f0c801421a3e400600ec7140046814f08007e177ccc012008061e1001704813401a66c001608003fb004098803c080018504c260804202544c00060f549000060805c75019d34806ccfe2ec000e08000710800305042791001e06b524002a0802047001940801e0800e3b00279481c6021b2800f033e1a8000208000a71251748532,
  0x8013f92740a0806aa9208400ae154c50001205de9400080809f89005d14802201de3800200800239080050300f8a900900809ba1000188803c03dc60007e0805d470025dc805e080010d19ef48803e0820f270008fc80c0087569700003480b208013691f3308802a0812c5300069c80b4080f02f000894807e205f5000480803f6502490082600214c000721d624c00340c57fc00088458e40076080003d10dbc883ba080089b007b54815c080035f0055bc82c6080099b936140801008333170002a0800e0800943273c04800c08337d500058480240800089080032b039f45001803c38c001e0800da30046588010b852b8000c080a55b000300804208010f100116480020801b6b005618801c0800a97054cc08032080ca73003a248034084244500003c804e01bee80020ca6f4800a8091558002808078bf000fd8803c08001e7007680802a080047f61a90481ce080103d000f908188171980001c100578000c,
  0xb2fe4006a0807f5b00d458806c08000350800049050f710128080112723a7a080040810e2b001f988036080020909a56c8002080368b007958801c08969ad000030806220470c03dc080041b83cacc821ea865380034080152500d8f0803cc1c96800140a15700010080075701e8d0802c08104b30003c880460f584401402a84a40124080bd350009cc80242d80340008080006b08000fb168c15005208007cd07e9788044094b200004080d825002a48801e08058f101d8ec80bc080023900c094804e080bd19003d2880ae05d5740102064c58021c0807a9b00145084620435ac000c09d2f4002e163488003c080003b080026528c44100129830f40066080065b02be3080360abef400120804d0f000cc0804e033aa40030585d74000c1dd1d4002a0800c95269fb88048081a5010003d8806c080e027007d1080480a72e00012080110b0afa048026330590000a02970c003e,
  0x8090230099a483cc1592a4001c0800f59096264800c080a43b00399c805a1963e0000e01ce1400ac65250c000c0800a970045b480020a178e900001080580800f7f0016e0802a0469440026082477b0002008028022c5000ec01dab800160800097083a54809e62fd50004c0801e010046f88024082077d00069080120801e8f0009e4802a71f0e8000e080582d022cfc807c080033b031b6c80f608007c30132d880bc0806bdb00176080280359100096080378d04f7648200087794100011c805a080063d00eff0800aceb79400060800da300e79080086bdc40008208000f1080011501686d003e080062b00c44081c0080201100aa4081dc08028db004778814e081776100194480b60802a8901298080540fa978005e05ae0400186dcc14009208004eb05ac988144080204d00b0c0801c08000a30f29b8802a02b89c001408000890337548006080042d01948080100800313802f2080964fef6c008c,
  0x8067e5012fb080e80801a21004ec0811c070ca803580800c2f003318800880b378002247088c01f2052da001440800cb91bdb48801808037d5000a98800e03d574004e0a3b10003c5c0c3800480a40980064828ae000020b3ec400040803bf5008844800eb058680012593594004608082070027d8804e08004c100651c812208017c92b4fc882c24aae04006c08080ff0072b481e66cb28000c2b93164000a0837c4500058880840805a7f000360800e01f564001e080c499001618800602251c00421760d80054685910007268585c0108080900d0018bc81546b8f5c000601e558001a08046b1000b3c80241734dc00c6080177708ebe0808813311000240805fe3009df8804e02d27c0006085ca31000120804ea2a2840050081ebbf0000c4804c080043f0a3074815e080406700095080d25fe29401f8,
  0x827c79000a3880800802f0900de0881da657ac400cc0804de10044ec80362a2c50000a08004196a0584828a1962b800280edac8000c026fa0006c25add8003008007db7371488002163a9c0052080042700480080140814137000158804c05fdc0004a66785c004e080017f08003370202f1002e080f35b001e2480240803f4102142c808a08068ef000318802008048ef003218802208079690072fc80f6082d3cb0000a880300489d800a23da28c0030092fc6500000c806ecd3bf800de08e52c02f40800503535f0c814a08004eb92c570821c0cfe68017408108eb001990804c54d8d8000c78690000020352fc00d026d93c0036080103f107670801a020d1400160800f475f17b0803c063cd8003033b9b80008084d5690000e880100800e71009bb880540800f9500eca0804808015430020d0804808187af0000c0803c08002ab033438802a081165d0029c481b2,
  0x16a878015c0800b2300af408108080b56f00031081b0ce3690009c08007512744a880460800761b2a46c81700800ed112b6a481bc080007f08000890255f50042080e833000d10801608027af025ddc808423baac003e035e00010c0800bfb24ed7880420803a5106630c80064b20e80030b084280012040d1c000846109c000a08000f131e4b0803c08016550177a8802416293000e660b3ec00900800b11c04b648208084bf850002648138248a240086094c377000038802809165e500004880324ebb240028080004708000952ded3d0026080006108000df174d19001e57401c002408016f903007480707a3c940048080320903081c82fa304ec0013208062ad003f84815208001f70234f8801625a1fc004a0e5e38001e081228d00091c80280809aeb001b9c80080804e8b000a84804808a6dad000044806008003c700d3048016030c60001e0801c2b004d7c809e24bdc800c00b7a8800a0,
  0x801e95008fe080248d1dd8003c4e0ce00018585230001c6a9ed800361f13340008080006702ca94801008011ef00131480a23a135800ae337404003c080006da2066c801e08007450088c88006080413b000f3c800c042e1c00620808a4100f32080fa08002810132cc81c207d7a8066018415800420800083024a8c800e199118003c1b1db0001214f794001c0a49dc002c58b404006a08003df31e6a88014dbf820000a0e48dc002c0800aa91802fc8046039f480026032a1400700815c230021b480140807741007e6480520800e352c0910802c02ed48001835a268001e080122b01950480420f23f80010080bd410020e8808609323c00420802c0f001a4880b40801fff004e50801c08025cd00d7e88060d200180068080089f04100880100800dc90031f8803c08009a30341108024095f580008813bc80030,
  0x3c808002805e9f800141e1a80002801fd7000020802f29000a1c802408000f1012d548052086272b0002408008082eea1000050804e9fb78c009a073020002a0a4dcc001a08022ed000938800408001cd1a63d0800808244210002c0801c0812eed00061880025d89e400de02dda8000653c10400340340ec004e08000c708002410245b901d608002f94f1294868820387400c03dee7c002408001cd0976448054d4ee84003015afec0002069e1800300d06e8002e0d7b8c001a0a3468007e080e14f00116c8022080063d00b448801a0824ec90008d480d208013270028a0800c081faab0008f8803a0801cb503915c80120b3c1000140800fd30020688004080009704cd40802405f3b80038049d980226080062f00d98c80e6902c5000b2050094009c08031a9017e2c80fe0ff1480174021ef002520a136c0036,
  0x801df5019af48080080702701129c800a696cc0001e08015410017ac80c022dab4000c0803e11029d84801209fcd8004e091b4fb00003c8054089c7450000248050080011b11a26c80246b236c003c089abc00160800049060738801290926400781dba64002610c8f8005208b027900003c820c080457d0049cc812a080009708000d36e1e89010a641fec003c19d8ac036a0800b5d00604880080806ff100179880180c5618001cb6b59000f208053410005ec800a154b780018080560f0140b8801e0802fb3000804804a0339f8001c086100001e0800257007fbc8008080059f0bbe4c8006a7cd6800420801c19065234803053aa04006a08000a308dab0809c08279b500016881040e2130004616c25400544adb6408ba0800f31245858801008001750a8978802461f9e0001208009d911490c80860a156e1000010802a35af94000403bf34000e,
  0x8001d3065480804c080358d0420d8806c080da1d0003908042b0fd3c00020800e090042b8800c08004cd0b05f08012104f14005208007f700829880380800d876152f880047087b000920f0db4010608004a304ce0080665258ac07380800265007a94800208011c500544080d24111dc00280800083080011507a84500320801cb5001c8880061c895c007e080014b00f620800608096c1000ba480120beb50003c080033d01e058802e04cb84003c01c6d4002c08e5d400340bda74002a08006230371708020289d500036080919d00025c800610d8d80088080178d006a68801410946000841b1438001009c378007a046c6c003408016d307f3ec800840f8bc00be0800dd30919b0814c084d0cf0001e8831e080015d02b8048048b6264c035e1703700032081047b0014e48090080016707ce7c802208aa380026091deff00001480ea081e2bf000728803a,
  0x801ff300706c80b2129e2800900808d91000588800c037b000006080358f0266c4800e8716180040044a7800060800935005ea480c8080747b00437c8028081fb6d0000848036080001f080024122800100663a500c003e272d680118052098018e02b304024602fd20002805b650001a0805b4900217c810608225b90000f0802a080074b002394801e019ec00066cf5a0c009208003df021890804801dcc000d808085fd0008b080be0803dc9006f84806ea49c6800420801db30016fc804008000717c3f74805a08002e787858080a40800281631298803a0800ef9035124806c86ad14004a080179b05699880fa08045f70018b484941c5cac00280803d6f0019bc800e08158e10000d08016023e74003608039bf0008b880360825105000ccc8036aaa060015c081d6470019c8805c08056330022f080c03fe150000a080236b00225c8056db475000b405e53800e4,
  0x8015170019788016080444500a3a48030119a54011008006c5005a9482e0650124031802c40c00660809bf9000600800603c87c01ec9e9274003602ae10004416955800840800925004ca080120803c1100052c80f00802cdb033404803c0827c1f00019c804244ba20002e063e04000e719278000c08015b50a3ed0801e0f4c7c002a24a000000c08008db897ed8805ecbbe54001427e34400042f70cc00780821599000444808408ddfb900002480300801381008874805c087c21100002c8018528bbc0060080169f00c3ac801208053ab0056988042da6474000c01dc2c005a0810a030034a880a001d26801e2080025701718c81cc08009c71675bc80300802f4100657c800e0800a130039b0806c5ef05800c60800481013394801606d26000300823e2d000780806e72dcc4001e0801c2d0076e880a80800a5711507882a0080538f0175e8801e,
  0x8006c50800853003085000c34791c003e0971421000010822e16c2c400340804ac5000ad4803c080c14900171c80242664840002029318001c080002508000ef26fd910072085f66b0001ec80541574ac012e08029a7001ec882ca08867c02b2d03510002e08000bf05337c80020804aed0006b0804e080016100ba7c8028080028106ef64800208001a5093b60800a0922ec0038080116f22fdd4805e0380a00030043bc0003c08003c70236b8800c2b2f30000c08001b7009d68809c080006108000a30e9ca10018329d9000500801a6901cd50800a0802e6f0295bc803c080260f0005f48038085a0c000a02c100002008070c700a94083b80800e7d00a830810e080337304ebdc81760804261000c3880be1419fc023c29cb4c006401fe3c0026ccfa40000615a954003c080052f01636c80400810cb7004bcc80180835aaf0000cc8084096885100000c808c0928f7b00004480360ec780000c,
  0x8064f1021a8c8014406c7c001e767d3800b4080696b0003a08052080021d08003f50177b50126235c50010a080012500eefc871e0800151bb7520804808007f7003c3080546ad3b800020802e93002594801c3590dc005008014210035748010093414001ec873900014080017b080038b0251a9001e2e177c001008001eb080081500b7850008080392300313c80ae080dfc7000100802e14937c00140810e71001eac8036080376102fc30812c0805c4b0005a880100800c77263a78803e08000c7080033504b08d005e08010f3085aa0800e08043270013f48034080847700047480360800dff04b3908062184384005a02a758021c2cfcc001fc070b4800443770c003c608088d3006f4c802e031f380050081f553000208800a0800233010af48014344554004836c18400123544b8003c0800ceb002530801e0800f0d08a82c8052080038b007a108042080219500243c80780847957000174800608059ff0131108006,
  0x2883c04fa0800e6b0cff888246080150b015a0480161705e000840800be10022f8800e0822b1f0000a480340821b0f0004ec807a213b60000a07a19c0008100000d61df14c0300803cdd000d24804c080d03d00066c8072080004f08e3e0801a3d34a4006a025ff8001808015f716bbb88054081e05b0000c0807406e9f80030334ce8002408012d1008a10811e63a88402ea3ab2e0044e087c8cd00006c808a08000c10cdf50800808074dd0140e080ea08d13b100001c801008026cb02c64c802c19126c000a068580003c029d48003008208c7000168805c0e5850001e0807e2b000544804c080006d8012dc805c0800949031c048016080bf800066c73140020c058b400120800c9d0057b88046080a469000594801a023f08000408025730bb50080240800185411cd8802ccb08a0004601b5ac000e080b0cb0061d8800606f5e400360800a49221a40806a,
  0x3e73a800300376f80072812994000c08010c90015e480140c302c001008002690d157480480800655052a3480124a7db00018034980002457c94800e40800277042a50802a5bbfe400a2080026519a6e8804ec610ec005016894c00120a8f3af00000880229dad84001e080004f41b458815c080007f08000e342dec10086070bdc0178080015b043b8486540809cbf002274800208072cb000418801e09a9e40024080efc00720790d000480808b0900b7a08012080bd9d0075ec8042081c2dd001e88800c7d37a00018095472f0000108024080007f02dd488016080bf8d0005348062114ab800040802e79007bf0803205521400060800dbd270b00809408003f1004b1880060829729000234801809a7dc0006584af0001a07682c00a80292e400040821f0d00018c803e080854f00158880600804fd90051b88070a6168800bc080dda10061d08112,
  0x3a6608001808011ab004ba880260cdb2c00820801a69001158805005e2b8000a0a15a4004873a19c012208005810829f081143e14b803cc066e9000b812762000140806cb301053880d8080045500930880040801c4f01434080303b496000242bf7e8003c060960006608020ab022c2c8014080096b721c1c8018080073716e164805e0804ce70156c0804871a39000260801cb50523c48006086cd9700005880282453b8002c0c0550000a0800d8d002c648036b24730006209b9979000014801c3b6184008408010f1000fb4802608000bf4761a0804c13bee8004ed904c400120801b9d088f68802608008154c242485a60814503000e30801008046f9001770801808002e7039960806206cf8c00340d2b640056080152903bd5880280800043080006d0e12590012080298303470480182405dc00020801e070007a0801e0802fb3003d94801206a640001c,
  0x80211308ee2481be08042830154e880721312ac00402ca0fc0048447ad400723e25c000483df3b00008080128f0033a080b801b930002408019b5000a08804a22bd9c008808001a5a29744800e08000f1048f28801c0800359954cf080200800b5d2a2d10807e0df21c000403fdbc00500e2cf400420839bbf0000b8800470f5000002080146b002f9c819e78f4c003de02003c05d607ea78001008000ef9d01b880067926e400180807ef70021b480240803dc1004734807472f164001808016af066964801c080e8db0000fc80600802cff000714800c080004723ec2c800208d2680012963c64001e08087bb00039880285ae268000e080df33002e34802e0d0f2000300800b2d3c5400802008001cf019dc080340801d7d03d3688002814154000a080a6e700204080120800059072b3480c00ac1dc009008007d30c4b0c80720809c490040088060,
  0xafe1e4001c080107b006114802a133d580096080838f00afa4806e080b92f000a1080b40800a9704a37880540800053080017b046b81001008009a9074520801a0801a8900251c80041eec64005608003c71469788022080e01d000bac802c0f3dac000c08005e71e229c8034080074f006c24807e343860003c6dcde800322f4c4c0252096a15f000020810c04120802600800e2717a8d88334811f2000684cff10006c0801319010568805808000df056a48800c7d9970003608336a7000444801a08000653df810801608007cd00f6fc80060ec778005408026690010b080c603c30c006e08072d900912880820800199079a7c802001c0f4002a080193300e5f08060885b3000363eef8400360806e4501860880104af29800900801a170020e88020177938003a08002c50130bc803e08184c7000488803608005090d74ac80240bc00c00ae5a06f80574622050004e,
  0x800dfd00a938803608134bf0001ec80a802292c007aae885805e0046ae80078083f5830000a8801808113510000d880300801c1901b198807a08001f34e7c048172080009d0366c0806208d5b4d000014804006711c000e0800b990dc1208064025b18002008447e50000c880480805e57001078801c1490100096080017526a1748032080377500a280801e082434d0003348028120f84002009b5c4001273fa5000300801d69000b5080be080032b007164802408000430b3f648092080187d18f80880b8021c4801dc02486001720f3da400c2081f2710009988006de0e2c000402103c005008194810001c48292080b8d500966082780806f79000e908018ddf840006401bc78000e02f4bc00de09b260004608001617d102480060800469085f98800c08002e708004bd0061b1001a0814d3100022480160cb6100020054cb00058080015100bd60804808afaed00003080b6,
  0x434dc8005a01af8c016c08002d700768c83f802ad940036080103d011e3080104788f00036020cdc00247ca73c00260801471007d90802e08070870153548054022f2c00260a942001ea0801115012264814c02fbf4001608001af08003d7025ae900060524f40032080654b004b28801c08c990d000060817601e31c00124771100022080a98500018c802c1958cc000408005fb006534802a087e2ef000048803803b128003610d57c00b2080690101873883c84c5e7801b00813a170036288034080004904c980807408023c9001f1880ae04d7440018082cb4f0005fc819e080039701235080a825148000160800eed000f6c8014083208300061c802808023f300138c804e0832ef70003c080bc5039980006080028708002d7029b6500400804b0b00b55c800608003fb02eb90805408007bb002a48801808130450000d8800608018fd00363c8038055994000408022e10006fc8066,
  0x8003df0089c0802a0815d25001234803a026a780096084db2700005481640801bbf017254802e4b44e8007811f8c800620f22ac00220800b7b07a1f080200831cf30000708004c92b0800060b54ac000608000c1320cd0800e06c914001e08003a122dc48806a1000013b9ee84800c080404500351c8032722378008808030d100049880c2081bda3001e2c81e00803e2f0004348034048c3c00060807dad0001e080089c6430006608b5909000014824c080fe2f0007f4811804ce8403d40802afb006b2c80820800c5b24c510800e084b24002a08012fd0183e0801c080004908000674a82a9000c080137b260910800e08000a308003f501ceed0034151404001208005d500676880ae082df5900072c80a20805d1900100880aa0d5f4c000408001b1014ea4802a293718003c0c5b2000620b1a54001e01d6e00034080136d014988804e0809e6f000e648006080060d004890800832abc00084,
  0xd0a8800060053ac0002c08002ab97f7c881b40801a2f103b00800c05d978000803e9180046080a98b004074802008176f50000c480060e9e0001783ceaf0024808004a90e8180817e05858403ce0804b490005d8804008003e51320d88014c6f440006a09b7cc0032080351701af988022328b6c000e04e7180012047a2c0070081c9010000848006325728005c5e0420001e08001fd0072748078097e64005208004e1048510800608012d1051bc4802a0b3010003208000a728ace480ae0800277080038b0073d1001006789000300804ed1000ed0809c0430c8006e0800ec3002624807e08001eb197da080d2080204700152c803443f8cc002a05160000180805efd0092708002056af4009a08000d30c9858805608000fb1181a486a2080035b0142b88036080a993000964800a080003504dfe8804e083f263000474800e19f5d0000a6628a4000e,
  0x80064d02284880380801e2f0abe68802408004ff4286c08012080082900a694807608009e3005190805408056330013988018080040f2a01088096081159d000864801e7d001000661e87b4001e080015b01e1688068348f68018c0415000334080032900e7188462080072701f86c801a0817edb0022a080480800751004010803a08004e10a935c800e080009d11e5808010080017b01f9e0802008719a50000a0803006d1c00028080009508003b902475100aa0804801000484800c098404002208001eb360b4080260455b4008e080113900af38801207d01c00c00800fad21f99c801408002cf005c848030cf202c001606de00010408095e3000508815c08d8abb00004080ee08020fb000f3c80140ad8540022d257180032080013905d25480a80801a93015514839642bff8014a48efcc013e080493d001e5880287b19c800180805d3d007fc880060800eb101bcfc80506881bc00040800eef4ac304802a,
  0x8057c501139c8060080260f01758480220816933002bb08018080010f070200807a0df0ac00ee0260d0007e4e8cdc0024080fadf00099c804a09c628009a62534401380812af9000834803640e2880030ccfcd8003ea47fd40006651b20001c0800a1f1273f880324d005c002233c180002a61404c0032415d7800060800de503030480160801d99006c908048080033d118200801a080019907bc1485be15347000ae080f223003e14800401e234000608003e5026a6080ae0825d3f00018c802436675c001e08059b300e70080300800097022260805c0254f8024c0d9690003a08676a300003c801882ed1400080826de900052c80280802467013e24801414bf64001e08066cd0003688010080006104fdb880c208046a903fc04801209bd20001618b7b4007e9603d80002069f64001c08021d700306c80ba15b65800a8,
  0x83bd730004c0808a0804ea1002044805a08041110020a881bc081e355000680816c368178001a08016750b644480d80816ff900033480404ab2240012549f60000ca62e28001a0f413c005202cf7000c8080233300f8e080fa08000670302c48048080059f0c9594806e03cec0003ac5951400080802f830073dc801e0800949008980801e07484c00120880f450000208172080031d01b1a48084084ef40012080127d3cc63080240800551ba0228803008033d3005b088044080023908003ad010721002208009431d405480da0801a690422d8802aa8f01c00240800eef02d884803a4f82e8000205e484045a089e200134080035b004f48802e03ab6c000208007d302a1e880583225d800c80df0b80114207d90002e08005cf012354806622def8006208002653baac48046021048011c0805cbf000a4080f0307660001244f7d4006a769de8001a,
  0x80033b013fcc83dc080fe1d002364800c0803cd100170480500348d4001607fa700008080007f08000c5818e0100420800bcb170abc8024080017f080023302674500180804ac30007fc802e081b415000ee8800608004a300d584800ea41680003c103c78005a08069f70074fc8024065f54001e8efd5000040800f950ef98880421159a40054080771b0004bc8012080028110dfe8801a07f574004010938c05100800565133dc4810e2abad8005008000710800373033789004c075c90016e0de33c005426b31400120800757004ed880380b5549f00000880720b63ec008acfae400096a1d8e400340d25f4000808001cd01050480642d41dc00180800593088b24809e07ce3800240abe20004203d8d400460800989001d7080a80800b1505ebc08014089dd890000e8811407cb10008e0801ce100189c813a0800107057c20815a080009501827c803c08004e1035ebc807a,
]

theorem S0 : RSFrame.seg 52999717000000 52999717997402 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410141051440511051155411415415411155551541555455554510454515515555555555554555555554514555555555554555515515555555555555555555554555555515555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555415555555555555555555555555555555555515555555555555554555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999716991808 0x0 D0 7644 = true := by decide +kernel

theorem F : RSFrame.finOK 52999717000000 52999718000000 52999717997402 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410141051440511051155411415415411155551541555455554510454515515555555555554555555554514555555555554555515515555555555555555555554555555515555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555415555555555555555555555555555555555515555555555555554555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999717 * 1000000 ≤ n → n < 52999718 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999717000000 52999716991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999717 <= b) (hhi : b < 52999718) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999717 52999718 RSData.cov b hb hlo hhi
