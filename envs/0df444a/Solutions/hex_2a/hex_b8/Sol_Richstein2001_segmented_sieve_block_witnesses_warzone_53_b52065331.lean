-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065331
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:57:43.651156+00:00
-- url     : https://prove2.me/submissions/97038585-aac3-474d-af2d-7f13dac26045

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065331. Every even n in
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
  0x80095901fa5c80c6143a70004ec2cb3c000408094a5004b84807a0816987000f8880c4080003b1bb61080ae080066500351c8042080006b08000b50667b1004808024a1002640806c08004b10044e8805a08016eb00756cc0a41b7dfc000a052f68005a080349d0535bc8062c33c20004e062f5c002a0800281472450816008029d70139b08038080052f04114085fa0aebb40036068620001c20fad800080801e2f0385b8802209159c0026b18548006431a6400012080019103d64481442c21f4004a080d9a500080080540800abd022798807608226b100030c801e0800c91029a908026122624002e0805afd000d08801a080dd6f004664805e08176ad000fd880120cc14400241e9b94000e08002cf385190800a2322fc0020080058f015ee4803023faec00108e491c000c11db7c00080801163007d848042089215b0000d08006080179f0181dc8066081ac1d0000e89620,
  0x8004a93076f880080803ad5009028804808134c3000628804e08026810184dc80242e3f54000a080079d0061208042080009508000e50292bd01f208008050247088008080023902f64880300ad574d000008800c080044f081fb08018080116f0014c081f228570402f808007e100222c8056083ae1100004080060800ceb0029fc80400590040098080d19500053c80be3df33800361ce69c00323b8f78001203bc0c000c2d875c002402e69400280410dc002608001a31bb648800a080064109393c800e30aa68021c7fc4f001cc0800d0147e9f880e40802e9d08ab1080180804fcf00072080740982d37000028804605f06400540919d400ec811e7403700800425006b1c80360804751011e2080060800761002454801858b8c4003208004c17879c0804008143d70027c080185cae10000209db7c00d229d9f8000a08034a5032cac8074271064003a0807673007728800e,
  0xa4ada4000e08007730034e8804609e49c00ba0800fbb001668800e0801915058ef4802a08e8219000028801e08019490065548046181c80000e03286c007c08002870169d480a2080375d0017e88044080230b004ea080408dc1e0029a09a6f8300000c818292946800062acbb40028080095f01ec6c802c0675f400a030d8b4000e08012710056a8805a01e5e4001e1128880042085579f00016c80b813c224002a230fa0010408028310037788208089e0bd00007880860805deb00e35c802e0800c2f09d9e080bc35f7f801e408006cd00b76082b883d63000140802d1d00276880cc2362f0000602770c0046080b14d003168802c080072719e340803008055f30046a0805853cbb0002c35e8580070080315d0113e880080801bd9016ac88006080690100d234808208e0257000048800c0801459001a408096228b34003c0806dc100120c824208002410b88388010,
  0x8082090036508012081386b0001fc8088080759700183c803e0803daf01ebe080d008532f3000180806008048ef0005408198085f25b000030813e31239c00483cf93c0012080008908000ad6c4da1000210b91c007608044ab0004b0809808060f5002fc08012055c1c00480c6cad7000004803c04d7a4000a08001754aac0080445c2718006c01d7200006082237f00018480100801d09001e3c80780274d40644db22640046080081511055080e0080ea6d003af0800608078ad002764803ad41b70001e06eacc008c0801e130d8424805208000f106ec88807e0803299000b7c8048299cdc0042a4e5d80020301448004e06b90c00780800329017b848028080e65300027c80320804f91001918800a080a55b00221480141022cc00280800065106e848078303f0c000c0800b47298a4c821e080033d010a9880a20805d6d00298481300d13f401c208001cf091ad081640a0157b000008800a,
  0x941758003c0515c000280572700008087c5f500002080c4140e0800920805cdd0013ac802401ce94001e08019790009108054276e08001c0865779000030801201a34c00260681e000e87b8c7002700801a890cdfb0828e08007576819e4806673b3d8009821f29800660ddddc003608004810ff560800683cfb40024080092b12bfec800c08015250011548048080b14100052480580318fc0312584970005c0811f510001188018081b18d00155880060801b2f12253c80402b75d400620a6264b0000088024080b105009b30800a08005810094a480840c95f4032a59592001c20806c5b000fb48138cb94fc005001eb5c000c1c655c00180801795001b7480360aeb5a7000008800c0400c000f6080f02b00026c801c01cf140032c94178002403fd3001fc0c9918005a433cec003808222df00065c8042,
  0x813b2f0017f083ca5c1bac01c80372cc007e45c2700008080044f3cdb4080700800c83025260801e046b5400140820c2f0002e480280801a690017ac802608142630039e080062ce1cc001e0805323016df8802e100001d20abac8008082e00100005c805a080179f004418800c0801aa7001d6081ae08215c90006548102080059301548080360800115047c94805008071fb001b5c807e045f680006139db4001c080031302a50480d4081b9470000ac806005d3040070080064d00273c814c0310fc040c040e84000c6b64b4009c08072e300174c803ecd1450001608000df0302c4803808002a15f652480040808425005f94800c0806fbb007a34808008016e1002d7c808e953838009e28310c001e214d6000060bec34002808017630340ec806e1cee3803a608015430059dc803e083ba490003a080040f364800183f2ef800667676ac0030065ba40002,
  0x12f370007ea6a7940010080275500209480480807cd5001ac480480802923061284807801b8ac006008001a303ca8c803c68db34005c02ff5c00160793080006080005904167c803208081af006b088018080035b5948f8806c08059e9000fb08082080286100285c809808180550013048010049b9c000e0800d1319d8c0801008007db39a260808a084278700005481b0080e8eb00369c800e08eff00078080aa8d000520804008085510002a08150080056500e70082b801f7700288080023b84c48080f008042910287a080209a24a0000c65c5d800060833dff00005c8010080089f003f6c8068080d21f00011c8024080658d000f2c801208003df183e20801c19c5a800080802197007168800408004c70185d080020858b5f00004480600b98fc001e08017e90014f0802a0801727000e5c8066024dd0002e08004bd0034448014c36004003c0805eaf01a23480460802e3301e7f8806e1b3c94004e,
  0x8006f707fc8c80600801999212eec80a80627e40032080a58b0010f08046081222f0000e480660801c0900ead88014201d900004080038f06d548802420d000003c17fe08003e080a0fd002024800608004c7c5890080100fa560000e403504005e080312d00c588800219b01c00460394f800745ed3f00036080040700b7f485be0807e9b0067b883de0813f99000214802208123df0002e8805c0810e65002530800c08045c7004888801e0800b290039348042088d2db000128806a123534003608002ef00bd7880362edf34000c080102b001adc803807bbec001608022750010f880120801511001c5c805a0801b3b00b2208012020fdc000c3b829c001e0806d3f0084a8803608000e30a443c80560802e85017570804e081eb0b00055c8010798ce4002408001c1080025f014ab500480d188c001e2a8880001e080035513b9b4803240d3e00016080015b080015d07893d020c07f9c40456,
  0x801ab9003cec803c085698100023c803050d6c4001808000a702a9dc802267933800200d36a801300803c5b0003a880240807faf001c2080c804b7d00004080c103000738801208f904001ad0d4b0003410e8e80084071580011602c6b4007809cdb3d0000148232080001708000bf09cc0101322600f400960800517063f90817602983400480801777000e4480c40804511001824802a08534950001c8801a02333c00420ca0a0001e1e833c002ecfab480014bc7e6000480808f1d000530803a08000dfa7e02c801208004fd146aa880480732a8003c080285101c6b080020802267078ff480a88bbc1c014a08019a301b4b8800a03d7ac04fa080024b0adc80802e08001bb02f9048030080041902b1348066080490d000ac8806c080139110ef60802c080025902a8f8801c4cee10003c080108517626880620803c97005864804c154e3c0006080002f07f7108036,
  0x8be30300004080840800a390037488028080110b000fd8807808014e3004c38807e2e3e84001e08005ab00ce408020080120d014d80801c05aca8005c080062f006110804c08063430018a882306d82f80036107d8c003a09d7880018080613901e5b880ae0334bc000c03d554009e080156b0226888016043c7400c60800fd94f64a0803c0b5308005a01cd34008c377ffc000401ef84000214db30004e26e3cc00e408004ff14fdac80940805471000534800e080ff490002c8805808037ab0065b8809608007c3032eec80120800f670015a880068c62a400420217c8000c0805a2f000a8080420830af900023483080807ba1000b5c80100800949097194803e8ebdd0043008006a100c4b081f4036278002e08006ad1e2b5c8050080c34700071c800a09de1800541576500030057ff00024ac87c8000624c48c001a080023b4d9e28802a,
  0x800dd500ddf4800e414f68005408021e5009cd08286134ae402760808e510030a880081ae35800060800175031084800a080e8e1000888803808f95570000388006080f21d000e9c8066080041b038d80807008038990271208056062804008a0531e000480800373b252508016ab1af40030022efc001e080548f000348800e1a956c003c08006fb0656fc80b4080d1d5002f3c80c402054400ea08d2e63000030841408008690f78a8801808451930000d8802005e79800068a0df4001e080002b0f6c70804808011e701e34080f015dbe000340ffd08007408033a101dbf0800c87a8c80012080617900058c812c080e55700175c801e08000c108001af05294100180b83f0004e4988bc00280824ecb000234801ea61f8802720800e9b34124c81c208047fb00080080344e41e8000247842c002e508e78011a080032970400480320805c890150e0805e0806c35000b1c8152,
  0x8016bd0021a08042080158300ebdc812c080227f0edc748012254ba00004038238006008003b3099828802408011a700693082ee08034810007a480080802285057ee4801e9aec38003a0f369c01f40839dc100008c818410d97c018c0ce154013e08003c700561080300816d290000f0804a01ff4c001202f01800460a6efc00240a5e7c003e08002c502ae68803c0800043080007f037a5100963ba3bc002a4fc9300010080026500987080ec08113890001288030245b18000cb597e0003603e77c00220800355011c7080b00645b0018a01e54c039eae9b800018080245f042fd08012032cbc0048bde36c004e08175e500050080582bfb90002c08035e7036d48801e44170c002e0801b591d68e0802a0804f6d0007bc803c0800089346764806801c79c000a089ac6f0000308026253a540048080017f01586c800a08000a303b1c08006,
  0x8027af006b6482061eeb88004608085b70099cc802408c6ac000e0800e596c1118800c0273b0001e460364005808356f900086481e208031670019c082bc08087bb004f08800608047bf0121ec801852df4c002c027034002a080069d02f4e0802a08358d90000c4800c5e7d64000609e138002803775800205b7c18006a07871401140800dc92355248078086d16300009c803601d58000720805a4d000e34806c38f784005005134c00120800119080015d0cb0010084695398000a08003f100b43c8360083bc4d0004bc802c08322ed0001dc80fc039cc4000c2a3f5c0048652f64001208000f14962f8800a080023300aa4c803808001eb1e42ec805408021dd00ff2c801c070b0c03ec0800347015b14807e54ec500022580e9c004a29b868000a080fb9300017480184467e4002a0827b11000060803208033f1001114802e76c6e000e0,
  0x8364ab000248826a28a2e4000a080071f05a96080080521500006ab037c0094080191b000cfc801401fce400580801ba70aadfc804ea515d80018080033d0485e8801208042cb0104dc806608001c9046698800808003010060b88084088429b000110801009ec1000d80815a0003008039dd020c40800c08003d70058688008260a08001c091aa0002c0800aedbf34f881963d3ca40066080038b04ca1080a87d15400266080089f00b53c8046080822500130880120808321007fec801e097ea800145213200006acba9c00caa017c0002095ae00002e0829717000114805c0801d5d118dfc818a0b7a08029c08020c3007060805a080bb610045a4801c058a34002a0805f63000660809c0803c2902a3d8803805a08800761f15ec00bc08009d900e114803a895fe0005490979800429df86c001a82c2800090044ea0002e,
  0x8008291dcd0480063662e00022081cc7b001adc8032711c0800e4126f1000c0080075701375081920912a40186551480008a0812c1300046c8166ca026000e6ba7f0c005a0482600040a4f7600012080d8d7002394801e08002f5877a4080f8cc817001a20834a6500054c8006080020b080028d02130100781754700024080004f04210880300fad880048080035b0279488020080031301a1c8800686bc24000ac49968003607ac1c003808c2969000034840c080b281001674808c080184900155c80e208004eb0117d880960813dc5003534802a0800a752548f8800c67bbd0008c05ee58001c0805bf300054080200803497001a8080ae0806521006f448042080b111000e20801c01a058003c2945d0001e08009a90046a4801e080021d00ab48805008000950259e8801e08003fb01fe5c803a0f5e380080674308025e349dbc021c0802db507744481b6,
  0x2431200078627bd0003008010850545d081820800a21002cbc801e9a91f00024080026b007b088004c59d00000612905400627950b0003408005c9d3516881463da84c0166080004f08004e10418b100427cd75404fa0a1858000608045410078ac808a02c4f8004c080d757002dc0800c0801537020418804808008710b4e58805a080274d01f3a4806e3e08e8002e08003e50ec45480660592e001940440c8001e0800d6900183480540810f40028080207d05286c805010911400040800db700222c8042019ab8003c080f4c300156080360801583001e8480443dfd240124080025fb297dc838a0800101d62c30804a2132b40082019cc802827e5544000e08008ad16a6c880102dd7b8000e0807b37004814801e2452600042081141f0003748010100dc4003e033640003003d9a00004082d7c700013880ea08370450006b4802c,
  0x800bdd0374c4805c110204003a080004706a590800e04133c002808032cf002034806c02e0740102166188006e147a6c016008008e1541c14800606bac00564082fc950008288056775bc400360803b8105e0a080040820c950008b880de42cce4001a03329800040b6e200008080823f00a51080060813ae3001d5c800a38cb50012808001bb0276e08054080c56f00096880060809e33003e8c8006249aa0008208bbb4000208e1a51000058801ec96bec004e080028701cfc0803c0fca58001807c2e8021a08d440500002480380823a2b000d6480160800f29009a38803c08124750000f0803608001a303bebc80fec79b08001e080058f01a4d480841b673c007c080066510536c811408026050026ac82fa08001af080035900a77100bc080f50b0024b880a06596b8004a021ca4009c08018b901598c8090080cb590087ac803c080016103376c80040800b5d1cdfac8006,
  0x8002f500b8a4801208004e123539880320800449d01344c03605a338009c08001a3827f8081cc080017f01e528819a0800ce50065cc848608116b90040a880a002d318002a0802f81017034807a01cd20001c0800f432fb188803609e63c700000c8036b48df0000628a9340104021f1400043778ec000e080080f012c58800a6ebf44006c0e7e640026055160000c080013701286880280858fb7000168803c08205c30003c080c8080078d16c9708016346f440002153200007c08001eb089088802a0803173002c4c800e0802bcd098f9880d20265b400060842d800ca082bffd00006c829014e59401e40a81a2b00000c82cc08005cf013b4c8084d0ca3c000c0b783a700000480660800e8f0077a880ba081ab810005b4809a0801e010588c0802608011d70a7024803a08011c3004380801e027ccc00680802ddf06a6648010080102107c9d4800c0802ee70322d4800608002a10062d0802a,
  0x80103f002694800c08a323100006c80120800f310054a88012080684d0015cc8018080003b08001192981ad405448cb3400ba080040700d12881d40800f590183f084700800cfb0f2f5081cc08163c70004c88038080051100ba5880040801807037f20802c080033d059f488028400000354a598808ccebe20004299600400829bcf88004a292b94009401aacc00201ef1ac001642b1900042b2fa340036041100000e4d5a0c002a0800a1f110d50801e080016102803c80400276fc008c080006b08001eb121eed002e080060703c5a0807a08011a11af3b481aa5b5b78053e1805c400720801fa51762c8800830bb1800460804ab1000ad4802a0805a7f00f0d8803801cc7800fa743c7c000215e6200028080017ba4af3080f6021894001a080040906adf0805a1d7aac0006080022300ac308040d5a5f0001e0810a030001148086051c0800460c25bc0018,
  0x10e764006a0800599026c28801408009ad0183d0813008007c9592ad081f8082426900012081580924b0100001081de08001c111ad148246326b680014080002b0784008012372db4001c01c704002030e9a4000c09d9c4004e717f500028050be0000236214c004803f86c00041d283c00180320f40038096c1dd00001c8028cba504005c01d54c002808001336e904c8078c83304026608001a30255b0801c0801b7f0f3858872e497f3c000c08022e50011b480288101d4002a08003592f3c408024935058002a0818f9500072c80800800c3100d4e48018080004f0746a4806408000df4eb3c4801a0805c0f000a2880348d2cd0001210d7cc0002080079f0221a880240801bef005f2080ac2cdcd800182762e80006082fa9d000294803640896000800809949001160806c080326f001b58802808006c5093eb880080a37380022,
  0x8012410150808046080581500471c803e587258001e080004f1167dc81a8097821f00000c8042080f9710012488086088440300007480960801dc5003c7080420800c070015f480d074103c00a404a56c01ba08001f72ea91083aa08001a3037f04801c0800e590125ac803e11c2e800460477cc001a080011b080038b05ca6900720800bb7002884804c09f6f4300000c801a49f808002e0800a85013ca48018080f4a90001d480140819c93001ab4809a0802ddf0006f080b00800709002c508042046e74000a0800de716a6e8800c08005ab002ca080022626b4001e2cc9600010080006502328080d208065ff002cc4809008015370069cc809e0801993244580822c0804eb3005e6880ce0248bc01f814a14c00280800065080022322476d00962878e0002c2be158001c0808e91002c10802c0a5736500000880be080562300698481be077740002ab3a064001c080143b001b6c804e46c72800180c39a8003e,
  0x1a4f400240814aa90004f4804612573000020802e79000d34802285bf18007e0800bb9556914801e0816f00078025bc0000208000e302159c80a2281848003a0800ce50011348006080049d16894880420834c93000054803608082c7004c08801a0292240046076248001827f9a80038080135d368108818c08059890023f080b81b0de000300803aa905e440819208004d5052aac80ce080163900eb00812c07ad2800041423e00024082e1150009d8800238ba8400d2080d23b000a30801c08040610007f881e008000c136148881e80800c5b218708820e695f94001a059768003c08016092689a08018563890001e080201d145d2c801e01eaa8000408023bf000630805c069d48008a041abc01c608004810d2a38810a1b4814000408162b300126c805003949c000a0800503088878806204b79400a03c2364005401a334000e,
  0x80073700607c808a0803ea1000970800c080096b76568880520800c31027504800683c268006808014e3000b48800608000df0d7204800c04ff9c003c08004fd9fbe9c802a4b3e68003c0800257014650803408734ff000048800807e8f80010080045546fcc880320800a610095fc809a0c2dc0003c0810f750001f8884e08125ad000cdc8006080071f00aa208064080006102872880540800be97ff230801414b86800460800f590bffc48036080170f231930802610ff540012080a5f7000520800608034f1007cdc80823632d0003209631cb00001c80180807b3b00273480162942d0001808044d701f0208006080021d0afc44804a080f3770001008078084daef000170800a0807439001164803808006230e4d5480fa08002f90056b8803e028624009c0800dfd0956fc80c004903403181dce9c04b6259e3800100805e2b0262f88030080011b024318801273295400486193a400c60817c150009d88002,
  0x443bac008201f9f8004808077ad002298801a08039ef04487c803c080321700925480520800313124248808c08019db0122e082f806c690005008002dd004f70825e08038c9074ec4834240e370006608029e300c91c8010080198100099c80140804b6d000514808e0ac6e0001e049a04000c2e69bc000e0801f970599b0800a0767c4007408017410277dc807e082be07000578801c0800c11006e4080480800269025cb0802a08016e1008cf48012085b62d0000788026192424000a1881d8002a6472740036220b480012090d8c00bc0808225002d8c802803413400c6110e20005c104ed800040818a7b0008a080560806d2b00553c817ec2b458057025678800081702a80034080082111f8208038084b6c500037080342c67d8014008005c9003f38804c08008e101e9f0804a0d2e5c0016080472f0015308014a40e1800048bbd80003e,
  0x2ccbf801ce083df73000054856a15ceb800384a12c800220800d2d00167480061f06c8001a0804be300139c80220e4f60000e080085900db2c803408009591c19ac800c217614002a8eabb0002c3e7418000c080013908002f903d181007219cf840054081bddf0011ec80060257c8000608a3a9b0000dc8004080394d012e34801a0800095080074b02bca1005a052f1c0030080083301f4bc801e1681f00082464ebc003208212e70003888010080d3eb0004f88014087a37b000020814a7e76b400a808062dd02360c80760800fd927033087343c4ac8007c1315b0005a08005d577c094800e0800b932238208094080468b0013388008081f5c1000088808407dd20002222fbfc004e09fa80001a06dc6c0024080028747c7ac80100739740020080199914545c804e0882cf100002880165d198c002a0800329009e8880441fe700004c080011b0230588086,
  0xd83638000aac37ac000c0802be701e3fc801e144ab0000c0836e990000a8803c08011050014408042085dac0020080094f03613c801c5b3cd40014080a03900023c805a273e08034c080526100add0836c080233500bda881bc08000c7067500805608052b1015094801e0800b6f3c0ae8808e08017d500abcc803c08008dd004f7480200805f650028fc802e08006c5022fc8800e1a1dfc008ad4d39800700a5138001a04b43c00ca05cc1000080800377056c008016080051504275c802c0807eeb0029ec8018d70b8400640800b9b0056dc802c087b203000094800cd551a4002408000470fc10c802a08006ad01a188801208001c107f544805e0cbdd800ba293de40020bd8374001229d4c0001808000c708001150120b1000a09b91c00080511ac005a08032590005a880160801db7019b0c804e0800bb700495080aa080364f05f24c80ee0800685bb83c080c21c3ebc015a,
  0x5d4ec00420800017080001f7a5ec1006e080028d1a06a480a608116fb003e8883120805cbf0281f4800e9ec188004c0a80c0000208057e50002cc80960851ba10000b0801008000b508002a5023011002a8f055c0018062de4000e0804ce101e2908036284ecc001c0bb92c002c080f38b000b44801803885400160d6d580054080002b08000e50a8ff10044127af8000c0800f67005ef0801c080ba790001f8807408003375afa308078080013d08004550381a1001e08006d33c90ac801e080235300d02881b40800139080018d028d4104d60a0cb400160805c3300649880f8080015101dae8800611c08c005408045e30188cc8016534258000e0993340066396a70007295bea4007c7cbda4001e080c46f0098288024080013d43b0f0801a0914721000014802a98f4380006110b3c007c080011b01de4480020834fa90002c0803a02d2c4006208003970041c8801208103db000b74806402bb6c0032,
  0x844a70009659da1400840802d3b000b04812e01bf4002f469914802e00800e6b01582880780800f6b001128803603b55c00420803b11015f78800e081a747000d94802a08e08cf00002880460815aab0021fc80500803d79031dbc800a03757800120800a13001b54802a080010d12f390806e0801445013844802a216220002a080429d008b04800608009eb0089808028080016704f0b0805c03a288001c08077f9000b408350babb600130161f400080725240000a0b1e7c002008d8c1f00007c80f008246430000f4824c0800251b72f3c818608000b32d2b4880be0821c4f000474802c08078dd000de4801e3b3e78003a9dfeb400085d832400040816f690000cc80184ef5040014080251901d1c480e208006d308847080241215d8000208017c913e344802e20b4b800540807771001e608132087282700002482f047de84007008002954fa55c80300800101010f2c800c,
  0xc306c0002080153729540880300198b800461528bc00240c85d4002a080015b39828080d201be7c008407dcdc0060304a4c005c0800dd300aec4808e0802185020ac082d20754fc00fa08000e503f52884683eb24800423ac50c00180801003001fbc8044804bd4001e0361a0004008084af0089a0800e1cda14005a34beb0000c080fb2d0048f880040801fff000bd080260c23ac3000004801226e58000222abf9400ae080f4850059a0802c0637d800340800503044d60816808004690169b080e6080088302ee1c81a40800a750019c4808a0ea568002e088704007a080076d7c65c88048072ce8003a08011a502081480f20800cb91299d0807608027a7001af480680fece4010008008ad0a49ac80680edc7c000622ae48000c080002f0c52408028194fd0000c41fcb8008a57de6c009208005db0dd9208028,
  0x80d9a90058748080080009502d42480220803f0d003c308030080d9330013508002080a55b00113c80403cdf7400240f10740054034b9c002c08020ed0cf46c800c08043a900775480645af8dc008a80db100038081209b0001c0802a08001c905837c803a08000b307bdf8802408031190007508056092318700001480700807a1b0194dc800cc4b7440006080085900708080c07cfe000020080064901a6c0801808009f5009c50800c97565800040b9f700044a19e5801320802d070040fc821608003d7009748829a0294c4000c08025d90539e484380800c5f018b1480660d0870000a0800ffb3488f48030084f8b500003c80084a5e14004208075bb000478800408098fb000240800c08036d1073cf880360351b40012080089f0715f8803c19d3a0005001f700001c08002dd010158800808000590317a88034080043f014af0804e0800fa7114ccc80020282d00016088074003c,
  0x8003d7c6671480503330140096082a7b70002988010092660d00001880a401a8d0004c80203800ce0804e370007b484c065087401e2080269f072608804215fba4003c080fb3f000a24804c08000430dc2cc806e08015290027088040080157f1c7e9881ce08058ab00191480480a23e4004e08000a301be408014142d78001c08006530148e0801447c768000c2977a000707a76c00008080160f00127080300800295011cf0805e080055717be6c807a0441e0002e2221bc000e907c88002e080226705588480142ff9540016080012508008a500c0d9000808001af030fe880361c0c04007ca98624008c083196d0007c4803408077e100111c819a35bd30001eb2a2dc0162080175d00125081da03ac9c005e0800c8901f560805a081b70d0002c4841003bd04009402961c005a03a11000c00804b6d03f09080249d81f800720802cad00672c8078,
  0x803f91000fb4802a0fb5080024080002b08001cd2b1221006608115eb0001a4803e080102b08dc88802a15a8f4001c313f740008080064d23698c80760800d3d268bf0803808007130b93e08028b5e9900194080063d005a08818c0800be1003eb0839608000c7029f3c80580801a1705409c800c35a024001e037560002618982c003a0820363000ae0804a1f24dc0006385000004c0e7a0800060805e8b000b04803c0804f49009f24802a091ef0000c0f8328000e0287840078d69a240040081764b0010148092082366f0000688024080103916ca8080600800841002e4080581987b0019a4c830404a2080322902db58826a0991d4005608c02c300008880368f5acc001608075b901a280801a085bb73000154803c3e5bd4005408031610214fc802e280b90000e080280700301480f6d03928001c08035d5009bd0800206d7a40028080ae4900111c800c,
  0x49104002408038c90004ec801201b798005a33012c003208004d5252460804002b4a00006080738d000edc80480aa3ac002008002232dcd84800608000c578e618801e1d36e400ca08010b103b9e8813e4f9c7400c20392c801a20800d2b53613c839203fc80019608074b90013ec804408ffae7000044805a0316a800040800d011152f0801e27b8a4002444b8cc00320802f2906ed28801e0800e3b001f6c804041bc8c003c0a5187900000c80027ac0f0001c30dc68000865b918004608001c115cbc4807a106c780012a9ec1400ea0654d0009a087145b000024800e0803e1104d060804e08009598100ec81b00812adb0005d482460809b6f001be8804608477910000cc803008c0bf5000024800c080591700039c80180800eb7025c8c803c0834a8900024c82300808d29007054823a6b35b8018a01bb1c0014080062f91522c803a08000a31ec2888096,
  0x8013f9048be8802c086e959000100801c04fc380042080771d000a2c814410b504025e08001af28530080f2080044313d224803a8b3548005c08383450005f0802a080038f047b7c802a065ea800c4d929c0020c083145f00005881660830db50001bc80ec080328d013744807e08fb180022b445840002586240003c0802ec1002a08804008d16800140800e5d004760801e14ec94003001c5f4002a080403f0209508010378390001e080094f00f4748012402b10001808001df00bd00804203f3b40006103b30006009de9000aa892c54027008001a3008c748330081c30d00008c80280a1f0400780809409000a148020089f57b0000bc80580800685015a2c806810eb7400d206c1b800240617b000b20800c89156f8480180c8394001208003b3004218801e08025190043bc80020d95e8004c083fa00066304e540018,
  0x8024d7000a3880084d19c800060807a59004f6c8064080076d01796480a208967000960bef14003eca13d80046080890b0008c4801a080004f080069d031349000c08003970048d0803a0800cf1052b54800c03e1fc000208003f198df408030080247900082080121668ac000408002690e016c803e08084e3005a688060080c59b0002f8801e08007793e9af4803c080082701534c80fc073c3401d208000d308b2a8804a08107db004d3c869c060c4c003a40330800260800425578a64808e4ced800020080107b36d3c08028085b519000030803833ab8000360800685002464800a1401000054d456c8000608001c1012774801e55ebd0001208004eb00375c802a08002234c81f880243f2910005c4cfdf8008203b5d401ce02ad680036080058f0b7e4c8014bfb73c000609baadb0000088028080366103880880241e8340002c084c5cb000098805496e8c00034,
  0x943ff3000038803008d5299000058804c0806c3500e0a086680ba2f0001e0e528c006008000e508001b700fbe5003a01f620000808b33000166a581c00261acf4800301269c800a6080268301e96c80ec0800a9704009c8016080cac90006a8801e145c2c0056080130702450080187c2b50003a0222cc00309fd4c400140825ea300023c800401f3bc002008030910040548072025858000c080ecd700019080160800301004f4480241b317400320801ebb01986880c408005294ab1d080060801cf30083f4805c08230f9000214801c080085d004344805408006a3002664805a1735f80042080063d0fa08c80b408000537d213480aa4bcf58008a025d2c000a08032770007b08066100002b1334f4800e080e2d3002b18801c07b9f0002608008a50bf0a4876c020bd400540829e6d00020480060801a050d38d88084aa16f0005a02e86c003810000ef047d1c806a,
  0x7eb18007008002d7461a1880260b140c009a084d82b000048802a0712740036083260f0000a8802a08024cb002f94800e03ed98002e080098f001b6c80620801d8712168880340800851011a3080362c844c00aa08002ab1b61308012080a5fb006dcc801c20646c001804782c001a020cb00036083ad8300011c80e20800b9921f480803007bba00002081de4b00184c803c01d524016c08002cf10d25c803036afd401407ad4fc0184085aa5b0000b4849a6373d0013c0800c89002c288026080035f0a432c801628a7c0004e0801867018e948002a70360001808005d5041630800a1000047952b9c80686509d400160856e0000e08003a13ab64c800608004a308005ab00338900180801091008ed880c00b46b800160802c3501392c801437115c0006080085d0862e88034544d4000e414bff8007423df50007c0805491003f1881142b2750008c,
  0x806b05001ae880120648fc0008078524002e08001eb0a3a888008081fda5001138801606879c0120080a2a90007748014045b54002808325d300009c800c080191b0008dc800608005fb3292e080a2d648ec00060839973000450804a08000670800083033e2d001002e254000c080033708003470069b50096080af750007f8804e2139fc004a080044917b8e8806c08004e1391b1081082c03c002e04a5380001808005bf015570804208a409500003c802c06a90c001008004ff006fcc81860819a27000348840415ae40005208003a9004a4c800208001a53d9238802e05b9740002080018d09d648803c080112717ee4080340806d6101fea88008080008b204428807008113330000d880060e187c00682399a400703a10f4003049b7bc002a025cc80014080010d08003730194f1007208002f90055cc80b4039d1c016e08002650a736880460882e23000024853a0819a6f000108801e083d4570002f48092,
  0x8003d10efa20812c1f895801180de4c80042090ec40008072a84002e080645d0004c8802008020e300bf68801e08012370aa384803422a3dc006608000ef2c5158801204d82c00083f832400ac081d50d0013d4803e03f050000608613cf000064807c0801f510c47c4809e14cfb000c61d6e9c0280074f0403000806ae70154ec810e08196e10005888270080615b008dd8800c080115f002d9080087e13c00034080015d12a0f880180801ec100b2f8800208262a9000104800c0c22f6f000004803006c8cc00725b4d68004008014cb00301880020592cc002876f764006808037d5004fac8018091e10900001c802e0806a7b005538800808024cd00332880ba0a44f4002408006a10153bc8042037118003408cbe43000060806c01bcd801c460e900036c0800a3d0a644884080800dc904dfa8800a2c757c000e084688007208000b308000df06ff35005e,
  0x8003710083b8801808000a3018f188030087652300019880268d8d9400340800101080044502049d001408c9d400dc02ee84001a2f66900054080041902508880101406e8002054b618001c4140f000180801229013b60803209e5f4012404836c03da080265909b78082800994800188085ef450000b0802849a3a0001e01dd0c002004fec4001c5030dc006208008bd006248801608012970bb2b4802408009c7009714801a08000a3080010f0d63010022101a2400360800119080013904eff1003c0819edf001278800c0f0540000e08004a30041fc803c080add1000614807808af3f300001c800408002f50cb0dc8024080085d08e5fc800e083ac810001308076080803f007044805401f5e40032d97318003c08a21a5000020809a080170f006ce4802c02837c009401ab44019408000590de2e4824401cbfc001eb4f6c0001827933002e408036bb010a7880b4,
  0xe88fc000608000c708000e9014569000608008e907d2bc8096040bf00018100003b6ad280800e05005c01740cfdb40342080065b2a1988803a08019fd0014f48020a2d5f404d802d48c00069b8cc800aa47aa7c0004264a5c000e0805209000fd08016080041b7e7aac8012037740005a4cdd240018415c8c0020557d44004208017410081888040044928000e081b433001c04800606227000180617c000ae087e98500003480640263ac0006080031300b25080141ec038004c0800b2909fd50802c592648004603ec9400322df12800221ff62c00069da898059c0832f63000580819e08022bd00839c81fe0283d80040029c28009e18d5bc0016b146e000420caf74000e0805f77001dc0804c04cd580006380e2c003803d9b40030080092b7e847c80220cfc180030,
  0x25113800582f4be8007208003fd005094803203ff100030903cb000dc080003d21e6e880260694ac002208081a7000858801e080891100036c800c08008ef436eb480d2479c1000123ecbbc00d80803ba506cd448036080d67b000f908048080b2d300648080360f1dac002a081c451000b40801e08000a7042b1c80081a2d0c003408000710265d48050080109d0053fc805407601c003a20c190033e30c10c0070027804001e0821aff0007688024080121f0020d0803e0800b578bf274805209c030002c0814e670000f88096088174002a17bfd800340662d0000c080010d00dde8803008007b506b1d8843e08016ed004c5c8014047f6c000c0800d69148174802a0800c77010f78805808019150a2af880502dc0f80004083934f000210803607d4b4000c08639400200800c5f02df5c800c0802ff90515448028b8872c00a40a20ec0064,
  0x710f80000a09684c000c0800e9b00b4cc804a0214c0000a080017f06477c81c2080157d000e588036380000376b19480260801ec500677080180800137034c408058080363b01c7d080020800f25223c34806006eadc002208005d50e22a8805408015490025e0802c174c28002a01a1a4001e04c3e800ee093f33100002480089fc0f4072602a940001619aa54000c04d70c001e0854e6f0000c080140802e93007628800a08279a1000a748044080042508005cf004f1d00060801bd9080830800404b1980020080a6df003308801e08024d91110748042288958000c096250000a15b754001e0805419000c008008080139f068e7080580801d7b0587408054740e98001e3b1f240012089d90700007880180804c67004428806e0804ab100943c800631d8a00036080285b00262c809a627a8000ec0803191001678812c0804ded00d9f0831232c3b40378d47794002a,
  0x8002d702dd78805a08ade5700007c803405124c00a4043b2c005419952c015c08001d308001fd00841d00766931f80056cce554001008001df02ddd4803c0800823073e24800e0802eeb000e48802e08003df00396c805408000c701fcec806e080c1e1001e98806a08005ab3bffc48008080067f02d00483c6080033d2baba880300e484800ee08007575050148018082d9f500015c80420995e800e6216574016085c704009e0662b000780800c6d3990e08076b5580400c008063e9002544801403e8dc00520460f800aa0807f3300154c81547b4bb40098091a06100001c80284af24400320e90c800460805a1f00105c80241e864c000e08a898000a45a6bc002c148ccc002404067c01bc0801475001ab4807e0801639015d7081c00804831003ff08080088a14f000050802201d7b400121f02a800300801b4100ac0884aa038eec01ca,
  0x80841300ffa880500e1628007e0801885086f44805a0803ebd000e78803c0804bf70036708088080011b021c608032213e7400222692f8048c080478700516083bc08026c3000958805408001cd0178c08016086632b00008480080818d5b0000a4801606c5280018100001f78f58880cc0a4fd0000c0e43d8002608003cb02257c801c1401cc00140800ac1124634804e196b10000c0304a8000a65a1bc0008080217d0f3ed4805a07c3c0000c08002390200a8807c0a62f000b088adb0000a0a5a8c00320660f8008484d85001a29025a4010408338f300035c80540803ad5000cdc8112083600d000048800e0c3e14006a11563805a20254a40012080a72d000f2080060549640022081a7590018308018510660008a080112700a1048018083efc50002c480080325fc0006060580006a080014b2a7284801e08362ff0006f08044,
  0x2122840030067b340052174f48001e0801459029a0c808a081267f000738801e0486e4003c080d0c10003b4810208004552805008014080075500570881120804a8701314c80c61c1fb80384080082701a3a0833c080016101993880180301080008076fa8003008438130004d8804016d1d800620294ac001c06cc3c003e05fef0006635305c005487dbac002404fa54000608082f9001798801c08acc57000030800e186e0c010606ff4801d60804bb300046c804e08001e7034660801071b980005a08002a105727c8092081568b0001a8833408001c95e944080380802d61013f10803c13cc480034363db000b408012230f7a288062083b13d00024480f40227340042042b58001e08000c510809c800c01fbfc0060072c0c00026e99c000647e36780080358cb8001608eac7900003c802002e574000a,
  0x80191513557c821008157e5001a4c823a0678c0008aae987c01b608003a9019ec080c82072f000240800a85001cb8804e07666c00c408005650be14c804a0ce210006a0801d7d00a9bc802a3feaa8001808004a9238848800e080051107e71c800c5e379c001e05679800dc316d7000c00804b0d008a90808c086aef10000b8800c08005bf008300801e167404004c9de1bc004e1243b000501a62d000280800115017220808c0804dcf002f7880720be41403ae081278b00021883420832cf9000284809a08118a9000150807408008dd02b8c880160ded8c0012081ccd50000d88078069648002a08015f70373d480180778d400120823bab0000c080083bcf90000a080006d08001010f6cfd0036038f7000060800ce30035ac80260892b0900003880ae081834d0018448028080e6c500066c80062c2da0002c23fe4800825212bc0050085b5c000c,
  0x67aa0c000e080c9cb000128801282372c0012080d9f100488081300be92001da080384b0613bc803862e6f400540337dc00400471540008080365303a03480129720e000223d5c24002a0806e75013ab88036081b89f0014ac80480dd43c00081e74ec007208008bd00b9f88082019c2c02120842cc10004d081fc08945d700007881e224907c03c01b85f4000a08008e9040260800611751c00ce08008e1065878805e52c2840002080006d46dbd8801c08001a37992008018680d900006019ca4002020aa6c000a080004304ab50800c212dd80030080031d0d86a8802a5c1c54003874fb04000c080341b00b5f4800c9bf5540010612f8400920803941022540802e0802b31024324803c08005db11d6cc808a3aa02801043e2df0008408005a70106a880dc06d47000360cda04005002f2f40118,
  0x823ab30004ec8026027dc0001608002a108002ab00a35d004e0800115010f38808c080269f0045e080700800509a01b80820c08bc8800be05f7fc00300805c75001fec804e08027c10011d080900800e210088508054028698008c080357d012af0800ccbff48000c03cfe00010080078d03a14080e00d7b00003c03f5c8012c08003770cfd30833c0806b41002be880d00803dc901657880b6088f46100006480be01ee1000d2080005908001990439a5003e6c611000101ea17001b808223f9000080800c080a001001ec88040075498003c108630000e08003590700c4802219a430006c08000b32eb91880180801c3d0012a8809e174a3c006608289cd000b00805e20f2bc00500803e63003274803c01cdbc000401989c023c0beb3fd00000483e20ced48004208007c903d95c810a0808ebd00023080c6080441703a6348016080080500232880149adcb00028080028114a960801e,
  0x146fd4001010be7c0002986968001c2dde300030039930002c08004819cf908803c0926e0016e092e6a500002c82d608357530000588186080036d6312c481e6080031d1f5b808054080cb03000368815c08017b9001120803c74bf28004608041cb0008dc80962391900048080064923af6080d89406b0003008006a30978f0802a0300fc00540806a37000f54801208000110d0710807e080beb10002f4802adaf8e00002080009502828c802e0800a81012d80802a06ff540030080050b00c66c800c0800fb50067d480200e9204000c080660700029c807817ea3c001c0dc95c00a80808ecf001914808a080a105005c70805a01c7ac00068d3d5000080800ab501c100804608000297fbe7c801208b0b000960800d8b0927fc80500802cb30c1ad480de080044f580bf8820808002591585f8810a1aca640018211d2c003a0800f0d14460080a4db75580196,
  0x24b5c003a28c0c80008080204d000e388022767bd4005a080028d0249908006a5666c00323b1be0004008011c31be520829c0800b03001808820e0fe0340048080002f0a09ec803608000c108000e304cbf1026c081e6710002d8805a243134002219d58000061bd56c002401e6cc005c08020110044bc8006080dbcb0002c8800c02f5d000b80800071080091d01fb61000e5db174001639af08005008006551ee49880280cad280050080b4bf0002f8812008002ab014b588084080260b00334080342f020803f808068e1011f3883f403c780000e98baa4005e818f880014216980000412be38002408098830002108014080096b002348805408012df00ffe080480fd210006a1aa50400de080163903dec0801e3166d4004e08006fb11c08880020800bcf70dd1c801e062ed80046acb38400080800265020f44808a0800e270016e88006,
  0x271a48001208001f76992cc8096b2f9a8000a08fc97900003c804a08001a5080037702de81007e080b0e100079480a202cfc000ac08018c1091ba882880802d7102aca881c2083b10b00036c82040802e79016aac800e082963b0000b0801e0803a630005bc80240a6dbc004c080089b01305c801a080017bd463e0805a092b6c001e24d970009075781000367c6e44003c080312703fc2c800a052668000c11a6c0009801b110003408078ad00604880140801e2b016000800617a41c005a8311c001488a8f1000b0c7319002ce08091510008dc80ce081d85500008880100316f80030080bc03001a288056080d1c3000394800616baa0001c08000b5080026b0285a902420807c67000c4481621774a0003c0805cd70020388088d26978003c9025e0002008003130286a0801c0244c800a84fb768005608038c9000544801208442b50004e880b408abcf5000020802a,
  0x3644a8002a08109630000f4801c09a2cc000201aff8000a0827b950006e480aa08006415821a0802a08a7ac00180b7f345000004800c0800e3b0226dc80cc0804577013804801e0803d7b00ddb080ba0809c4d000884803c212c6c001c080124721d38c80542744c400fc08001011519ec80264b09e0040e034bac03ae080100f001d08801c080319f0004b08044080011b088bb88036454f3c0046080dcd50001b0808a080006b347a24803c0aa1cc001e084e6d700007880ccc97dd0002404fb78005440296000060804eb5000384802c022a54000401c044003807292c009c080c91f0002e48052080017f00bcb880420c9834001e080032b013f98801e0275dc008c06814400340800b11002ea4801208004a34053d8807808002390800409011bf901fa0806887000a94800608042b50257d8800a0802ce9016ddc802a0803215005fd0806608003730c794480f608015170217c88020,
  0x80025901aea08064ae4908004813dad800f608003010f3924800e0819f43000380804808030b9012b9081a207a3f402d039a59c035408008e925bb948008030d9c000c373384000608000530d47b08036970ebc00a0089117b0000e4801808006470041ac804a448840001208008e1300034801c117a2c003808012fd05de8c80c46f1b0c003208006535fb838802a1fed6c00a2080d4330017508004089ad63000048801a04b56c005ec1b3180020052eb8001e11e93c003608002810e1c70800a0805b19000354809e080017f044240809cbc7a18003608ff56300001c8042019c880034d33a100020080335b0035b0800a0805c0b01113c80fc0841ff9000534808a0806b590005d080600807bd300b01082ca0a821c01a40805ae500069c845c084d49b00018c80020800065080010f052829000c0ea4a0004e08000e301246c8004da5f7400180800e170efd24807a,
  0x8150e30028f880444e12100078080028700b6c0804e81f84400d003f15c00240801693006e7c8150080050901a7848270080004954afbc80fe388f4000360bb0fc001008002090800239018dd5000e087ca57000068802a4dbf6c01a28b668000da01ab6c00b40a9ccc005e067a2800140803109002380828608006f711b1c480120803a1f04a19080020800a21053da4800c2a7874004c08003fb00912c80741a52ec002808161450008c4805404f404002008032f301fb94804010635c01ac080e2ff000c04806a080adf3000990839208005f30040cc807015440400c20801021011678803c0800907087310800a08816650000548056072c50001e60fb8c004208000892af8f08018742fa00046080078d0814bc809c08002831a3ed4800e08003a11c1140802202db9400a2217398005a080429102dce48050acbcdc015401babc0036c561900038,
  0x80134f0c68dc804208001eb209ad8802c05ea00000a080010d02910c802aa96758000208000610e977c800a08008cb4e5580805a08022e10006fc808a12856800c63c0e9400de080051510bd508026082e5e9000254800604b95800183c86a80072081dc41000134812408006230e0ebc83f60883dfd00003080240819d8000e0800bfb01234c8006080031d27e120804e0800b8d00191c8094818f1c003e06ffa0001c3b9b380020579898000c0990b0002e08c5140026080010d08001b700e739000c08000b3034c10803ca669b8000a187734008c0801d75023b0481cc0aafdc00d411ec1c00a00d646403aa0f417800280835a730004388032461d7400040729e4003c0804d6500ed24803008011c30b98bc80380803f5f016ed4809063a6840060081d84001e08002590538588084081f10001c052a28000c080041b4dd1e08054,
  0x80023905ada8803c08003c7009a70803a0801e71000b9480080804847049ebc804808005e70053ec8016510330000e0803acd01dc44800a0802af1003360802002ba20011208020e3020ff480e40814f810000cc823608202210017388034080c3e3007260813411e958012618f92c046c088529d00006c801e080e7dd000d68808a17544c003808177df0010c4800c023924001c84e124005408029bf002c34800c0e6c6400601b5f94001402a38c001808e588900001c805808002bd0142ec801408023350019ac804e3ccff800fc086fbbd000100803a1dbc44006c084a4410001748038052c64005e81aa5800200b2778005e06db5400142b2fac01c808268190000dc81ba0800ad900a1a080e414f898003207196c02582aa2ec01260800e1d00fa18807c0800b2d0039c08002020224000476a88c0036711d38001416b5600262,
  0x8abcaf000060803e080146b03a5c48010974244000e08000a708001191ae4c90036573d3c00160800139058a70802c081e9ef000508800a09ea8a300000c80060b3bc80050080014b080038b02f559003c0801d39000dc084aa080149f001ad48028053c3400860ded10002806abc000200bd380001e78f9c400823ab9c0002608000e508001332f2ef5003404effc00300802d4d0008c48050050ee40144080357b0066ac802a080337f013930803a26f5a4003008029d500be8c80320806c77000b6883a60800b8d0a488c80060767a0004e022d7c00200903ae10000148030053f44008e608448001e06813c007208010e701fea880122867c4006eb7cae80028080016101be58808a08080cb0025bc8002756ec0001e063dfc0084080267b00157480101579440054d884cc000646ce18015ed4ba8401125061780120090c00f0000188020,
  0x80a27900023c802408003df19bcac807008002a100e8748026080056504d008801e083074500035c801614dc60001408020890167a88060080618b00428882d4081df5f000210807808000490332a080bc080065b086d0880402d3c480012cfdcd400ba08001c136f750822808001c905b2c0800c088b9e5000048807a2fa6440012067c7000103c0e70001a08002cf08bab4806a4d9ce80014080a1c500244080180809cbb0039508060085cc9b000050800c68fff8002e08005c900599480a4080399500542c81982747b400e4080b477000d7c80de0800853004a60804809bec4b000010804808504d900004080100eaf6000900802ba3047e8080320800e09001e2c80b83c4c1401560800a850a9b0081b0080392f000420803e080173300272c805e08005150064988024080035f0134a080742a6cc800300806dc301d6a880b42ab4b0002e07b6840182050ff00070cd4190015002313001f8,
  0x6a9f24004c08125c90003e4803ed46200004803d430004e1e913c00d208004c100a87080969c881c00962acf3802700800e21087808809c158ec0003a0532ec00ec080968f006ae483ba044500007c0803f0d0041b8804808dc26b0000188026080475d00311c805208000df013e1880361c07ac001e080030500f360801a2d0cc4001008001b700864c800c37857c0074037094000408066970005048026128338006408006a101b99080f0080015d013a1080260800a1f41029c80845ca9f400fc08764f500013c80b403b8cc006446848c003e0808ee70032988082080010701cf1481fa0ba860019c08011150029e88078080015b080017f018e29003e393dcc013c0804c33001a7c8026085d33d00003880460834de700039c81500800089025eb483c8081160300011c80100800dcd076a04804202e788004a9aaad4000a080102501eed0800c0700f8000e,
  0x26ee9800d208017b31c3afc800a02a510008a0800a853c19ec80060802185000b10800c0805aef0009d8802608038cf0004648064080062b00df4480720809bf900f420808a8a36e400140812dcf003e4480160800c77012f78800c083da2f0000608018080138b01c3b0804208000f10110c480f0125b4402302f74040076085c0050000c08006081f6b5001104810a093160001c084d1310003d88008080c92f000cf880340801ead0047108042081e05b0000e48090080250105ffac8006080085f0051c080060452dc004e0800047136c9880600257b8001e046df4012847a2cc00581b1014005a0e5638008408005fb0b436080440801ca300486880280e5cc800f008005ad018a6880d415f58000101b5b200018148350000e09bf2c002208006f10150f08032603e24000a08000e552a9288020707c78001c08001f7019c20803c5a70c8008c081f7870008f0801e,
  0x6d740003208050c90019b4800c0c1d86b000004804808000c101e9ac80100c8604046a0b89c00048081ff9900031080104f45b0003208001993188e4809c3679f4004c0804c930015cc80c2176e28008208ef8c000608007cf09b118802c080254b00149080040809635005ad8803e0802a9d0aa30c800408097f7007bb4801a5794f000840a18f4b0000088084b79d600276080becf00083c80903683ec0052082f11f0004b0802003f3d0002e0818be3001fbc802a0800cbb008700803c0802e3f01b0a88096080023b1efe4c8012080076d8370a880242f69700006028bcc001208001190636c081b80804c010006d082ca0364f400120800c0b0031d8810e114af4004601c4d000aa08006490355348028c6de3c006c95bd4c00840818b99001a04802a153048001e081ed7300057c805008676210000c4802e0824b6b000120801e01c254005a23f1300074,
  0xffe88008698306c006003a26401c0a7ea1c0020176dbc014808508df0002648066080010d015ea0803c08002870b90288014083540003a0802ea5014a6c806e0aecb000701716f0003e0804df9000a6c84080801d8902eb5c8132080006d05c620805202fdfc0048080416b01812c80300800af197f59c806e0768b0013ec3a42401ec05ed24001e2aa5e0001c0803df3000438800c08000c112fc30808a07f0440068080810d001e44807c0800737004314807a2ebf8000401d61000038080296f00a730800a08103bb000bf4801e08016f90369c0809608008e913700480140263cc0034049d64004408006ad19abcc8046100000b5ced10802618359c002e080253106004880546e772000ec080026b0800449006e19006408033a3000a80832a0801237006e4c806e0c9b5000100800a61163050800c0812077000b58800813fb28005a034454000a,
  0x822acf000c1880e6031bbc0042691f18002275e034001865e2540038b4845c0018080467b000fc48040080013301adcc8042080c691000150800e080031db9eb4c80760813d1500061880260800329005044800408006a335c99481320800a1f006c908002193e4403520804a87002d78804403b480026e0800097045894801422478c000c4b03640048080283d00f5a480120801ec7008f50806608003d16c8b3c802e079f68013e0803b030267fc81a42b7acc00140800d8d007f6480720806557022e08801208018d7026a348022080905300321080241ac77800720e9cac002408001cd0777548020080446f0003dc804c05d924003e08006a303a3b8831e080103d003f2c81da0943e800ac084213d000240803821c910004001c530004419337800c408809290000c080022cd74c00360800b65010f70804c080b951000d98804834e768002a127f440006,
  0x25d280001e7c0efc0122080048108004eb00460100ca0858a990001ec80c0082dbfb00017482400aebdc00360802581000600803898107001a80806e93000240831e08014e306150c80060947e53000018800208007cf95b7bc800c08032c900ed348024081ac9900061480840800fef0047cc801202cc48001008032b7059a78803008000c7b844488026cafe0400849a7e04004c0801c8d00b5448192083c8510003488020080cb59003878802a089764300002c805a0800cf114aa1080d808010fd0bf4a0802a01b0dc00661f9c40004e06f83c0058081e209000ce48072084055f00051081040800a7f0e16f880120869f770000a480fa080024b041a908074080070900459880220f2b2c003e0ce728006008002c5284df8805e07feb40350080028703c0448100039dbc0020ca4eb400ca0800a75566898826408000ad0404d0801855da6000145e98880060080290301520880820802a5f008a3c810e,
  0x8022730306ac800613e40000100800f4f00a2608090adf4c00024020298001a6e54ec004801f99c002408000c705c78c80720803037006f58818c2028b000280847af500006080c00800043067b6081fe0801a0500e574808a02f3700182080946d00844c805ea55bb0003c21dcf802d2080335b03abec80940800df300399c800e06e0b000460802f090719dc805a08009e3016f508008080010f1a46e080662ab554002a080022d0931008012536d04004c0800e6b003f9c800c57ceac02d80803ebf00097c8006080127329c690801808033fd0124c080040802d650114d880500805e130007d880160802ed300dc448050080988700df1c8018090e2ef00002c82d028d77401bc080775d00036480c40802a5500063c800202c218000a08000c7080017b0310ed004a719930001861d4e00040080664d00c420807808001f30156908014a39a3800f608f5b7f00001c804608013eb0240308048,
  0x6447e4001a0805e39000b688028080025900d098809611a33c005a09e9580474269850003c06727800e4025ef0002c080083f09746880a0080061f1e7f98802008017c9000e98800a120684004a09010dd000010800c01c5e800360824c370003c4803a082646d000f188080646568001e08009350129bc801e0800f47006a40803c01a4c800647cfb00006208083e700027480040a494bb00000c814c1f051c010274d2a800464b32ac029c080051701ae64803078b894004008665f5000054801a180000b792ec080720802e7903573480f0a31ec40046080b5df000390805601c3fc001026892c009607fb78002c38c920005e05e854002a080553d0016508014080292102411880040800287785160809c10c008007e5fe3bc0072080002b080004f5ac529019a53959c026208030d1029fd08044035308001c08027c5022a108002,
  0x1b98dc0050081a02d00010c81aa1a429002c8080091d008340807208014bd1aa11481045dc724005a08004ff016be0800a0450540024080050325218c80500ebba4005e08003f100ad58804a086c87b000044802a0cf080002a08001670119bc801e4044b000c408b78ff000048801e0844dd70000cc82b4080bfb900080c80780804c210198ac8018154804000ad3a610001a01b10c005808002a5042a14803608003b909fe40808a07c4ac001808391d300006c80443b746c000a0801ca50364e0803008006c585980080200ad9c005020800a9760d3d4808a0831b6b00019880a208031db023274802c080010f0f1ea4806008017ff071974801082d64c00022d40580042080a3db00491c806a0800d2b19725080540800529002fb8801a1ddc44002e1d44f80020089d27100008880580817195000348807255bda403380801541057934802208119e9002730800808e3000022,
  0x800161711eb4802a0814425000398801208017f500121481560800869011468820204babc014a1168b001da08fcf400d4663dac000408039cd0705fc8030080fe4b0001d4800203f69800421d7eb400ac080119b00603c804e08274d50000f0803208b7973000014817203fb88002c08061c90008508072080072700335c80f606d5e000301e3bc0007e0855a1100002c802e09e99c100001880240802717000d208020b90720016e0801df90007cc824608039910014c880ea080335f02a28c817a08010850719908016330ffc0018024b04009c02a21c000e0800779028c00801008024430058e080240801ecb000ca880b4080a795000e1082e20803379006abc801408002570bc24c807e6e1368011e080061f026a0c80320a3d68001208002a11979fc800431a6f4003e081cd6f000800809c47d9980022080070926dec480140803d370004848064080293f0840cc8018080016102d4148090,
  0xce3e0003c08005950b8d18801c124cb0000808004e1080052f00586100060806ff5001574804e0802069000ce8801e581e6c0010080038b006b048032041818003613df84001008001cf01b27c80564d2a00001803a2d00010939510001a6133fc00220800907001a2880620800f075ce09481180807c370033e4829a08060bf004d10800202015c0012080021d080023900df190036080046308004cf0035b500c601ba30002a033fdc0082080024b05aa388530975ec800220608f400260800e1d020428801243f33c004023505c004e411948000263ff1c00460212e8000e0802e0d000754806608006df89a2b0800a08010a50015548068080163901097c8006080001d0800047c44f01001c197c280048989dd800b6084d5bd0001348006083a25b000040802a1044ec00dc08001671d8b848134080058f00bf5c807e15cdf00036080a6d500262c806437a1b400c8,
  0x4881fc062c151ec400c43fd764005c08001a300ffdc800c08016970145cc800629fe48002401c3d000100801387001b30805a080ca39002ea4800c08161710002ac803206e840004608002dd00753c80260805675000a78801c68d270005404000800423b4024003c3988ec00060800b111e7c80807208002ab8d9114803e080005310c8e0805e080102500bc648008561efc0006081f65b000908800a08027ef000aec80020250d000aed1273c00228fe770007808017c920a5a080380800d3f004cd0802e080001f096a8c809e088584d00003883ac03cfc003ae0e856c016a778630001cc6fe580036099f10b00000c8008082d1f70001948010080125f1001ac8074837a3c0018040d74001e8f0ee8000c08000bf0a5190801e081ffcf00094c801e0800a61827be8804008009d90079c88018019968002a05580c00120800d1f0232508068,
  0x8000e9080064d0133bd0026d65d70002808000431705e080600800d0303a86080aa0801c45002dec807e0800ae5007210818608b912500001480ee0806641006a38804852f4b8003e30285400166e20b0003002ea7000200807a650011f0802e0812f83000744800e08003a92f48a8801e082fca70007dc804208005d1002ff880ac08009a90114c080423810cc000c6d151400540800c0b1ac63480ba08005b30045d8801403aa200160087016900012082bac169fc004e080d141000670808e74753400de0801e3d001d58809208023ad0017ec807008082df000b0480f008001070758dc808a08002e324aec08056a0b8a4002e0802803001248800c4519e00062080043f533324802a21186800a8083e40b000118809a06f60c009e0800fd3003578805a0800e5d102344801c0816f93000dd4802609526d100001080340806aa300f7f88008173098005a23a40c007013923c0126c4bb580012,
  0x80a8b5000a90802ea27a34004a080138100cb00815622b2bc000a3573c00008090af0004808028c1093da0801c08013ed0685088098080f8350002f8803408006f70037b08014081b2710009988046080033736a80c804e2cad80005a0394a4004a08034910049188028080be27001ed8801e01ecb4026a8b87c801dc7e6e2001967ca4e4002c6ffdac000a13d988005c04835000120b4374000c0802a13009484803a0c9f60000281bc6c00be080810d00d3e0817a080042702231481380800ef901b2c481da080700f0116b880ba080657100201c804e03f10800380f06580018080285d0019a8801803050800240812d730001a08046317a24001808024f501242c804e080833501588881561e4374008c08018370050e482c4080909b000604801283cd280018080413f02747881c21e7e5c001208002b39e5fc08022081a5eb001d948060,
  0x801ca3001360817208013f3005c1c81ce080377f001f20800201bac4004e0801e6d03a7808012080be8b000c1c80161185900024080031d0f2178801e0800c6d4fd49c801a08033f10005488004083c7a5000210802a081485d0000b4802a08e7d7f00001880440800071031c40802a6708c400460800067b9fee081860786b4002a0806b2300c000804a16df4400dc0800ddb00162c8326080179f1534a8828808001b704f34881b6080002b19f744805a09b0c8005ecc00e400080c4aaaf00000480243d6b7400163b43180002038674008e1d8c08001e01a7cc0042080032b025878801408003f50064f0800a3e23bc001e046e600018080a7fb000150801a0325dc0012080247d001eb880ac080276b017ac0806808009350cb27080220823b150000e480245da38c0260047d4400100804be30109ec805c0801a030db66480b208005cb008358844c087ef000540801c7306e1e8809c,
  0x80238f01158c80500802cb7005eac80940eb1ac007a0739b80012080322900056c800c080139115f4f480220800101016278802c0804cf3000590803c617a980028526878007a869e2400100c0e7c0078bec38c00141555cc00640b8ac40018976974004e08003fd026238804208003d7cd4ebc800c08003050a134c80302ccd0c0056baadc000ee07058400260820b1f000de880542c64d000e4083c0df00062881240d446003f6080097700b2ec81ce71a8b800020214cc003a01cb60000e06dc3c005e028f38002c08005d1a225f0808a32b93c00300809151001f84802a08025d9029c9880040337e000140a82f80060019d480022085b54010424dc64003a08001f7044058803808001254bf6f880040804e37001440803832a29000461dc8d4001a08001bb0a30d0846e0802af10013cc820a,
  0x1842f0006801b7c0004e08238e500031c804c1165bc001eb316f00020080f0790018b0804807088000ba031fe4035208003e50ce50880b408019a9061e0081bc080684b000f1880f08225b800ec03a0d000ca23427c0156080049301d2b0803078fe1000320a0ab410000148016049c20005c0800c070966088006080051103ebac80220810073000d0880685cafe8001846e658003caab1e00006080065b6c60948034080ae4f00102c8078083ff770001a4800e081ac470000e08046080266503dbfc800e0800529622e288004027e100050036550008a080152500274c8630bd5e9c000a08003597dfaa8812808024f50016a88040287e08002401ec30000c2ffa480032228e9c002807512c00d2080114735c9408008081c5e9000410800c179d080058080017f03c168803c01ce30002c91c62800060800427192ea48004,
  0x56a60002c036b4800180dda28000c08011fb035540802e0826ebd0006cc809008008bf005d548024025044000e0f466000a63d3a4c02a8080064d0c529c803409bb14000271910800b434f6d00012080ecc90008cc80ca023fe801dc0800b2306fb8081b0075ca000100800233087900802c1aec2800341304400006080d7cb000ce480020b237000100801a9300b610803608228b900051c80d208003372e5000810a08054710005a480340811fdd00189c80201585ac013e0800329122de8805408000bf019de080280809c230010b080060803e7702bb24800808006cd068d34805208399250000f080f20803469030db481d869db3c02ae227fe001f8045e3000900803d19001ff080640e1af8009c0802b7b0ab3908030080246b000c90805c08016970031b8804e0308d4002e080018500ed00801e241bb4001802b74c0084081c93d000324807e,
  0xe1bac000624819000080945e00012080027700a604802802c5740054031b240306082789b00022883b608e964012c08043bd04299480420800359707450802e8174dc00300800f292713a4806e09b5a8001803044800d80816f5100012880280801f85002fe8802a05670c00180802ccf0564e48014375cac007e080018d0995c0804008007cd0c81c08042080092b0920f48068579ee4002e059790006601c4dc0066039bb8005a41afe400324841600006080297500a5dc80480804ab10004ac82280802d6101431483425bc2d0000a63c984003c08176890007ec807e0800dab0e68f880440811179003460802e0ab9cc00360801e2f00157880240800427110070801e2d8d3c005409006c026408045530275dc805608002e300b3388064080027708002a1053431006c0433f80050084151f00006880c01ea438014e0800443137dcc801e,
  0x8013811ab0b0800e08619400f6080363502ed088060987e98003a08042050344dc8054036e94015608000830fd38081620802a83067adc80ce08e47b5000020806a0ddacc003e031f30001008002690481b080200800e2f013150803a2f17ec00660800527018e7082b40800b3f004688802a537b8400bad13800000c0799b8002808020651415e880240805f650051f080200800fd3154910802208206fb00159c802408006cd08118c800c08103a3002d6c806e08002dd009b30815a082d22f0000e482180800cbb003db481aa04b118007c0800313029820803c08005bf0030a8809c0802be70103b080180801319379080800813fd900094080002508001a5068179003208003fd0038cc800c16f214002a0b432790000088022080128f007f7480500857c8b0000ec80720800c0b0574f0805208063b3007794805a7eae48001408003b308005db004c310040093870018213358c0072080078b009fe8801e01e0d40028,
  0x195e48003c5afe90001808003e501aa80803481e118009058795800140801229275ed0801e08317c000404a304001e9a2690001ab2aa2c00420800161184288803c6e20a001c0080035b080e2085fc039748007667a8d4010e08dfe95000060800608ba6cd000024801a083e449000560800a080030100555c80420800239041e3880020f12640028082b4e7000b1c805c9c814c002e0805c2f0041a0803008000d319e30080681b90b00024085862b00005880a208125d10002bc803c04c054000c087c91900007c807ec1292800c0464498003008230a700014880160801ba7013ac48008604024003c05ecfc00060eb6e80060080001f126038803a080394d019cd48428080565f00c3c481a208004b108005ad0048310284080366b000d58801008001a308003730197590072080035904eb7c800e080c8b7000218800c048490007c0800a49019b788092081abcf0001048022,
  0x8025cd0010d88096027b7400240a1e0400dc08956b700005480ba021fa800380800065028e38801c081059d003e108018034aa000604d26e0003608006f733486c804e10ebb80104039cb0035462240802fa0808285000434803c47144c0030034afc002a0fcc58004c043350000c085f0a70000d88012067ee4003008006d327df14800e08020a1010dc88070080181d0a47d880680801307040b688052080ad4500021c801e0da598005a08003a900963c80300804855000ffc8066962d7800201f8f58001077da38003808003d7080049300f699001208008590bedec8078399a34001608010b104d62880cc080075132ac6080ba0ac2e4036e0804a810003d082ec0813e370029b880360800427010c8c81289635d400300802ed300cf648100080020b00771c80185621f4002a0802f6f017868802a0833e1b0001d4803807d69c00060800f0d0010488090,
  0x800427016b3c8014c68f14003408757bb0000b4800204a3e00046361a0400607878840096080648d00193881be080703900046c80e2080187d05a43880b60bfc9c0276048590019807e9a0010e02042c017a0800e09003850802a12fd7c002808000c7024c0c800c1987440020080e521001a3c800609d7d800220800c61003dbc8060080013703e0948066072e880048084790300004880609f0768006c080157f0026108054080067901f2188044580de00028c201f000309648f000f20818e9b001144800408005932545ec80500b0fe4002e0800029698598805408006b90061e080120810f690006e4803cc7911c001e08000bf08000e5124849003c0812cf10006f080060729cc0032431f60009c0f63c80438080166d01136881cc08020fb1316a0803007dc4001020800dc777973c804a0803fdd0036e880120801e71134f3c8028084294006e,
  0x8023ef0116b88042025eb4004208ddb450000308024080300107f78880c602382c005a19549800d4080707901784081a80801d4102dc90866208712b100016c803608fb40003a0803ec3000b7c800c08000c101e63c801278f4b000088bef80004c941d480008081409900312880100801e250171a8800e0800277056764804e6b8a0000122c7b14002a085667d0000c88022082705f00020480aa04f8100022080094d6dc6a480681e2aec000a040f9800064ec5f400320373a80052021714003c08000b51fb0e4805429550c015c57918c00aa080951700677880b4043060033008023c50029c0837c01b378001408004a3150c208036082085d00041c80100803bb7040e0c8002080023b010b7080520a63b3d00000c806c0802135008d6c80020811ecd00011080401e5430005c85725800400800199055008802c0d3880002a080f3af004114801c,
  0x116e5c00728621400056080013703271480ae052a98003c0801e49023ec080a00802eb700570082cc0800a3100483880b4053e00042401ab68007e080020b013c2c802c0800fad00127c80602f559400840e2844001045aaf4002a9d69f800960801faf01b1d4803c0198fc008a080033b0860d080a2bc66dc0098080264b021554800a0cdb780008046e3800823cf8340008254a34001e08196490004288054080026b00ac6080660802bf301ce5c80100810b8b0006548084080968f00ce1c808a0807fed000438804e0802b690017dc832a08016e52106488122041bc4022603241801a001cbf800246a5590000a0800107080022301d8450048902844005007e3d400a808000e901930c80180800115080020b00e06d00dcd9efb40012080024132781080f80800737004c4080300806703001160800608002c50edab48006080017b4acf18809608377870001048052,
  0x43e4ac003a01a700000808003a18388d0802a080130706090480820803ffd02d2888012080949f0034bc802a08002cf017820808a081b0e5000924801836402c003009e90400068aa950002008405410002308018038500004c08436db000078800e083119f00030480280217d4005a080275300b3e88030083000500022880d8024348000604005c001e080060d169f5080560808245008c8c800a080085d002c10803c4fa268003655359c00d2080285d003348805a49325400cc08baf40458070f940046027f6002280338d000380aefa000185a3970000c0816a590018f880c4024450002a080001d080015d0d121500027b3bc800d21b18d4008208000b5a3ce30806808052c701b3408028086c88d000150800e02cd2c000a080020b091d408104042f08001608005cf019854803c02efec000e08004ff052d0880160801e2f0011948054,
  0x8005570070d480320800f7f0011e080180800c73001ab0802204a1cc00a8080fa2100012c804e08034bb0285c080020324ec000a158088002a41f19c00240e8ac40036080a7d1005d60802414b398002c080000b08000f1a21f01007e0803c17002194805217f8e000f20812407002374808a12cfc80208a5214805820804789005b2c800e988f48001e0800d8b0029e4800a0801c4b01f4888026024b8400be079920019808006557e9ff08012084da4003c61815c00140ca2bbb000004800a085baab000228800e01d1ac000c93eb3c001802f0a4000401c55400482e03a4002c44efc400280800d1f0022d48068080346d004d8480060d25f800040810dc5000150806008009890041d0801a08096cb001d0c801c08e497700006c8008c31ff400960800641016e68803c08006070bb490849224d1b4046236a23800061c6fdc0024,
  0x80052723f91c800608024d70034b0806e30d1840082080d23500021080020800833001edc803009e554002e08ab767000090801808005d10737a0806808004c1498250803071ea30003408047290494e8804ed9bc3c009023568c000e080092f00565080720807af90005fc80462a9e400050080049d005f208576080094300422c80360803437002a28801c08182e10002708048080150b0d1580809c0800c11002238805c08045ad009a9081e60910875000034802a39d4b0006c077a0800e8932088001e03ae6c005ac43a8800180800bb7084d98803008057470012a8807851b20800c619646400080c31840010080c371004ddc80546dd5d4000608003d71e72a88024031ce0008401ca88006e080546d000acc829a34c508027c085ce1f00013080900801c4f0b369080042ccef8004e080236b00b004807808049e50008ac803c01d5ec011c1d471c0154,
  0x80013d654e64821e1a6ab804000752e80042050f4c002c0807b1d006c4c80160806ddb01b4e0801408739630000c8801cd3bd80000e019ebc002408cc8c0004093e7b700000c806608006a102701880fe0244c4008e08000c501ca70800808022090021a0802408001f70800301018479000a082ec85000264804e0800133445c98802608005c900620c801208019cf0014f8802e15897c0014080a855000c3480d008005bf03029481a6499c28013e081a26f0000ec800c2f2294003c049cfc000aad0058001e08041bd0172d4808a0efa78000c110c40003c08001df0e3868803c0803bcb001cb0804e5a5544028208121cd00075082c0080649f00bc308100080035501ad908042037dac00320803d6f00a7a8801c0ae9900020c88ed0008a12079c002a0800175067a988012a531dc008204df40000c080a29100b298800e081485500050c8112cbe9f80036,
  0x1359c0007a08045310005ec803c1b0644000608011d7001a3880340819b35001c208012d494e4002a08030d1000d9880f881e0d80174ad7230004608012710521ac8140713b6c0064080219701101c8176080015d0e0210806c044858009408000bf080032907f7110012080009d0898ec802a83b1e8004a91dd64001c080263b0cc324809c08006a300d6a481a018f53c01c208002a100bc90828e08005a700679c8084165db4001608000590a0d40802408198830001c8801831eb28006c0808dd300de3080cc095ee430000188008080844f0001d8801c0800115158d30804a0837c6900011c801008060f5000dd4804e0806b05007a408002080059f0031c48052096e6a1000018804e3718ec0018096e9f1000024804a97a848019e07354400a80805b2500aa14805a0800b47002af8801604fa1c0084080280d002cdc80600826ac70005dc800c08a6ff1000024804e5f39d0001408051d302b2c88142,
  0x17fd3c0092669e5000d6051da400860da248018a32d63c0170080039700c29c827608033fd007d7881e009147b7000028800a08000ef08001d30120fd000c0800167013b54801ea40af000501a693001ec08add800364a6e6c0004080094300e1e480480800ae7a5d4ac806c080993b005304802a080160f11cc58800608182470000b4800e0800665016100801246d704003c123d1c007002298c002602e058003c08002ab0985c0801c08000c57444388002054b5c005208000a3885de08026ce7824005808077c50004ec808a08020ed002310802a08000590800161857155000c08001e7269c94847c02b6c400661626e000a6349f140006a5ec88001808001df0421388068275e2800300811d83002dc883100800bc30012d88030080020b0e3fe8802ab1d4f400c6060a08000c067b30001408005e7002e48809a2bf434000e01b538001c,
  0x8015370cacec80a208018711cc170801a08005ab0c98d48036835f10001208000b3059f248018080105121757c81080803a8700195480ca080f25f0019c88026080262700326c807e080109105c65080c40804111031038806e08006530edbfc82f2364cf800126589140014afd5dc005a1ad0f80028086333b000048801404b59000120800d130024f4805452fbdc009a0800acf01e0308006041724018208164170000a081b006a780016e0e615c007e07aab8000401f7a0002c0e474801ba087a74001809f6cc00184ab1dc011002061401da0300a0009608015c12151bc80240d94fc00040801cb7013e5480380de97400460800db70025988012712fbc00560801c2b02912880040489f0003c18d9c80024080939700ad1080180800d0f46d8208042080b0cf0078fc80ea0827f95000648800608185f5001dac800c41aa140018,
  0x61b5c000a080275f011e68806c081b7ed000420804a0803cdf04860480582ecfd400bc080384b0060d484b008108ad00133482700280c400061416b8000608415150001fc8006450c40000a080095fb978dc800c3092dc003e080917b00053880220800685134c34802a080015d015180800c085bed30000a8800609e874002401f8fc003c0801e0b03f564806c080001f080023b0bbe9d001e080029308002f50088f9008a08624a90001a4803e11ee38015408018d900dad080c029d5d0004408a6e80256080018d0a599c80e6379b5000b20800065080009704b8dd02be0800b99041730806e0801df5011d64801e02c49800301045480010080062b3c70c880c60806a7500024c800c08001e71f1fc4805405fcf4002c087529300013480120804fbb00c850807c0383e800ba321fcc002a080025f0077d08008080a1e30008c08030122920007e0803307008e3480400800dbd03e7cc8110080041900634c82f8,
  0x3b44800500817639000938804001de08008acc09cc006c0800abd001eb480120804859013d288020080032b9143f88012080050b00686c805a6000002ad68d2c088080015d022410829a20484c004a08028970c40e88166080015b018edc85f01599a4001c080ff8f000744802a083243700009080080d7aa0002a080335f02bf948012080006b08005bf048239001e191e3c004808fc44001208006656b5b988016080460900ef6480020dcec8000a0f9a140006792d68002c080010140c6f080a01453b001b80814ad300016081a808009f5dbb850809292bc0400f40ac824002a0800dff0f8070800808019150823a0801e080c0b300032c80700311dc00bc0802c81034b4c806602b7000004110628002c080e5750006a0801608014cb00639c8096080a4c3008ef8802008025bd008f78803a0800e57016134819a631be000e808004091a50b080322a28f40010080f83500060c8020,
  0xac590006008000a711a0f08024080030139d39880360836b4700006c801408000c50353bc801e0801ee307a488812006c6c80174080036d00881085b00248100134080265902c9c88004930780001408002f90e4a88801c019e60001401a3d8003c020f80002a086699d00007c802808f4840006076f50003c15c198001e02ffc4001841cc3400302bd61c008408025cf000e34829c027d6c00a806de440024080062b007de48064080e1ad001bb4802604fb20005a0801faf01642480b208003d7026c288066653bd4003e080034701e040805a052e9403b208016f700250880cc36b49001160883ee700004c80280800313080092300525d001a05b0a000780800e57009eb080a697d52c00ea080002508004450f5d91026c0802a6d00b66880fa117c24002c0801efd01030480101aaa8c004a1c3f58001e2f158c003004ef5c000a,
  0x80166d0084788098080011908002e70617d90058bdade8001a08014990a23d4804c080649f004434807208001af0b1678800812bba8001e0b696c000a0835a4900004880e6141614003a0873a8f000168803204eb740022080025108005ad006f0100f8080b9470020508042085f1d700002c80600800b5d002c0c804e08039290026b0801e08008f50b625480460a0c6801b009f0a800c608000e3044d24800806df4c000c367d8c002a0802abb0011008006b0e29403540810573004904801654a62000120800ae700d83c813403514c000408070c7000f54801e0807861007d1080140809a13000e688040057798001a1ed8ac0022080044f15ec7080140801b8300b6988202081930300020482f442a61400540802ce908d4d4805a32e5c0003e286eac004e1f9af8003008000b5028bb880121cb184001ea40188006a08073e500dca4804a0800b3f5ae08080d80465100040,
  0x802861000c9480224f1cb80014080014b157a3081fe0c8798d00000481863bed4800a635120400020800c6d11f63880288918e8008c0801f91006c1081960ca44c007e97228800621a3f3c006405031c017c08031ed00b54c80a256e180000402068800380805117009ff8800a2d8db400440805273003d9c80e234db0800660800b5100cfe48018093544500000c804e096810001204455c008c279df4003a0808f9f00e8e0812e1e2a4400408501dc00920800a81271d2080de0243dc001c0801843001a7c800291a03800d0080323500d728802a0800e27001a6480381a1e9c009a08078e500c450869c35cc88002608c569900009480580801b59006a2c800805e0640024080319f001754803a1c2c9000060801e01025e848020080307d0474dc801e01b148005409b8a000a00804b07002be0809204336400b2,
  0x80013d055aac802c085143300004480280822c210003548038082cf870001fc80420d59c8002e080094901a694815e0801247005b90806408004690228a880f22bce64040c8f0ae403060800c0b1306208006ad84ac001e01d6880014080332f001a508004340f38002a080191b008544802608038d70007e88084040a00005a0802975010754804602a9c0005608003fd075f94801269bcf0001e0811d110002748064743cac00060855add000060804410008230066e8800c0493c0002e0802627043b0c80440800a6100d3948042080001f0dc05880b20801de1014ebc804e5f33b800080237880084be67c003540b667f100000883584bb59803ba076b0c001a043f4000060802e25001cf4802201c7d0005415d1e8000c209a30003808021c70008c080180808d370029f08030050c50001608026cb0099b48006030b88000c08000ad08001990b2aa10062,
  0x800d0f02f0c0806abd10140108136d7c01c80800679008dcc805c080029509562cc00c080f46300677c800623d6b0001e081ad5f0005b4800a080017b7978e0801e08029ab0006cc803e08080bd002998802408016bd0009e0812c080014ba4f438802e04479c005a080cf7d001b488176b3748400720802593023e28800a0bfeec00381f12f401da025c90003ac0ad64008408017271bdbb480741c43e400d6b0d96000bc083a5310003e88022086e30f00009c800831fe1c000a08223bd0000c0801e0800097313b3c800c08093730013a480c80800095071b64820407d53c016c08058f100048c82de080040f2ac7c080640800bb703736880740843e5f000170801c08dfa800200800b57238fd8801c0800b9302dba0802a0800fd1094efc8006940200005c127468002e04a5a400141c770400de11c2b800480807063001178801c0802c57038040802a7d53740024,
  0x80c5770003408016180ccc004a0809a1b00020080465b74fc029a08009f70030c0826a0811a9100069c804a0800167080025109a7c9001604206c00ce080020b0cd370805a080046901e3ac808a5cd278000c486a70002a0803437000584800a08017d5005658803c068fd0004808004490d7ac0801413a188005409deb07000010803c517538001e0ad31400b40800905016784816002ca9c003c0801607062a848008149284000c1c294c00120c9a100054081a6bf0004488058080326f0305e88008080486d018368802e080de3b0012548222080e17100016880bc02cef0005e08038570018cc8032099190001e54dc0402620803c29056850838408035ef0015a8803c08021af058650800212cfd40022081101d0052c8800242ee24001e0802947006ba88018060f88003008007eb651b08805a05c2cc00c014deb400c40881c5b00003c800809fe9c0006,
  0x800a9321260c809060eabc00221b202801b8081ee090003f881ce136c64017208287ff000108805a51c72c0008d91dac0076032f280048080fd6d002868805692668c000408e104006e080010f01a5a880280832f2100073881b808002934eb2d8800a080059f003024801e080e73d0010c8801e3383f4004411821c000a0800fd9001a40804a3c3f1c00940818ae1000edc803e1544c8004c080047f0098d0803c0800059080008348feb9001408303e9000050800430b6580054080d37b001b60803c0801e3d048b88802008000f108002a1036719001808001010230a880360800313010d84804650bec002185ca1f0022222692400160803bd7000720800808010850019f0803a0800cb50183b48096073650010e31bbac00baca30e0007401d3080030080576100ce08800623c564005408130190017ec804608001eb123c1880740805dd3006af080100800eef013dd08008,
  0x80922f000ab0801a08002f5024f34802a0803b81000c5881c209dfba900001483ae080348b000478806abae4b400780800b2915fabc8036080121d001f0880060802e9d08b82480240818b29000414800e09e392300000880640800f250026a080c208078bf000fbc801291656800225a06e400f608001fd00a0c8803609763d700000c804a08002ab0637e8801e0cf0d40040300000366701c805a0806377001c688228089d4a500001880140805c1d00b7e0803a0810df500018c8050080019901c2bc856e080a5c5000db0805a33be8c00060cd47000860801093023fec80240340cc000c333074009629add8001608013430022d48020080293f0130e480cc0c32cc004208004bd008b90800a094f7400322f1808003a08009fd001b248042022fe0006608594400ae08000bf019278805603c53c0054080044300605c8010233bec00fc115074006c6b81f4008c06cb740108,
  0x70d68800ae030eac0002019c88004206f4dc0016032d78005c1c4720001008003a9035ac080260816fa90000ec801e83d8c80034080033b4a3670807a2ca37c003a08000fb15a33885fa029e1400f0080c07d0013ec80142d00dc00303d720c001e0821379001510804808079f700e9c080160800577004bcc80200801e4d001e348036080993b000638803c080025f019270802408baf800c60801ee300799c804ebb2880000408002c502d918801a7ee9ec007c080013300fe1c8096080d321003d2080c2079dbc000a08001af00e3b880060801df9017a2480686747940070399d740014080020ba6a93c80220800b3f0b70608012029094000c08008271f8624801a15941000309c4f700054287638008e080051b0097d4801a0800e09002468801c080092f1f49a080600813b610002a080c20801e2b00c55c813c080018502c7fc81168c55e80064,
  0x848a0f00005c83900800425010d9c8046083efc300034880ae15fc6c00a40800e7500444480467c870800563cece4004e08002590800287019c010064080002b46ce48800639db84002038f734000a0802a89000ac8803008013bb126378800e08a0abf00002c801c50e43400308c15ac003e0835c1d0004d8803c046af0005808113ef000c60804202451c0006073d70006c08102bf0010988018327a68001408002a50158e082aa0801a0500843c80122aa7e800480801a3510762880f6180000710000113b25cd42a6080322907c9e080201f46e0000401c9680060219cd8004a080ca3900160c803a080887b00081080260806fa301cf34802872d8b40020baf44c0064081a4ad00045c801402fbf40058080401b0004ec802601ad98009008009251af788820408007eb1116e0800c0801afb140de880401df4d8006c7fdc70008008371d50000508004189a680180,
  0xf81f00086120e74000421cbac003c04251c000808019db005654801e08003e5051478801c0801ac9166ce0802003f8e000300e1ec0001608836ab00003c80360636a8001a080002b080003b13ff4d0096081052500020880045ef8c000300626a0003203ad9c00840804bbb004cfc82760802011002818832a080f0a30007cc815c02587400240c7b3400160801727035b38801460cb6000b20809bb1003dbc80b60b8790009465b2180090078108006208026c9000c44803405873400aa3718e8001c26ead000a2082ad9f00027c80664ff080003c12d4b800060800503020a6c8002080392f001cd880300fffc800160c618c0008080090700607c8022c28de8001e08017cb0045e4801808469930003b480ae0b769000080803263009ec0800a021f8400541ff61400120801a2300102082540803e29060ef8814a,
  0x82b6e1000078807a0818ded000524800a08362330001b0800608027b3016d1c80180803b210013a4801a150ac000101a7ea000540806475009138803c0800067041d0082ea0800419041e34817a08057770136a8814808042c50034f880da0e663c0004d80ec400420331380024d24c20001a1b65fc014208000f154d66880240803ad50061e080140a335fd000008807c0800d2b0cb100814a080128f0015e4800cd5f2c4001a0800175009920803008002cf2c17c08004088f32f000108801e0800139080067900c6b5004e04bd2000081af21000c01f919000483e3e40002a080a0e50005e480123a68c80060506eb8010608004d5006144851c65145c01c2225e400086082f5310000bc807e3d5fc800600ad9e410000088012080cd630011d4806409453c000825fc24002a08022b705469880060b9e340016080abfb001950800803bf2000480733700130,
  0x80220f002c10801e0801c4b002b5c80320808ecf000190801c03a2480068080b813001dc8801c0800577008f70802608017b3045a6c808201de80000e504d9c001646da78002c08849a70000e08052080121f000e4c8002512d0800660c82dc7000004804e430bd0001226104c000c080602f000d3c801008011c3017ab480740800b2307193c8004039c6c0038041b64004c080ebd500021c8066080154100381084b80805a4d01b94084c2c694dc00340800313b59bcc80080809da900171480540802e5705749c803a042f18002c0802b33000610801071b8300054080019108002dd061f3900540373e000060813b490000cc800608048f702d9d8803e08000b537e46c806c0805f33001f04801c065274000c0d1fc4008401a4e400080801b230009ec80c00804e37001cc4802808006550590348032030b18001631104c00060800b1b002ee0805a08013f90059c48054080e9b90001ec8006,
  0x80307d007ea0800a080cd1f00492c81380800065b695ec80da08071db001778803c0801c1905905080340331c80108c366d800b602641c00d6030ba00014080062f6fe94880180884745000058801e08067ab00f6bc802808005274cdebc80201f9d8400340804f4900141c812808003df0b67148034080026900f7bc800c0809c6500435c803e152f38014a08003b900727c80f001ea1c01b43c738c013425eeec01da52397000d0080118d00cf30808acedd8c0066186e10007a0802fcf00154c806c08ccd01000064800a01f770005c080010d0117e8c01008069f701054880020805e8b004574808208209b70004b080aa0802b270a5e24804008caa93000054805a0813a410010f8801205688c0002080caed0072e080400801183032220802408031ff0005e8815208029110086b4803c6c56d4004c08020470011ac807e093ab07000018815802d308012c0803d33012be08514080e6ef0010388084,
  0x2e3dbc005208005810140d0806e0da33c0168036b5c02d608001bb01140884985536180010080009d08003f50328990084623d0000302000003a83ea0804e080260b001ca4800208006fd04ba00800408f15bf0000188012080035901d8d480300805f270003fc804e948138000c08084130128408036080916100071480ba0801b41000d20800c0477180020021e680018080fca7003f288036085bbeb00005c801008005d50a725c802406602400600800d552de84480260801a230084c882520800df302b5ec806a0800029080002fc3cf0100140801e01098038800a05bddc00240800611020d6c807208009d900c1f880361f0e54002402ff4c000e624fe800425b9e7c00e27a6280001a080008b046c9480220816d800f804e6c800163125dc009c13acf40228082413900105c81ec08021b30007a480141d638c00460aeca8005608000830b866480300800199032b9c8036,
  0x80692900076880380801597000cb880cc08008c303ca6080ac0b560800aa0f7bd4005e3f4848001a0800db713d6d4801e2338b8000408005290bd780800e080058f01110480240801ec10dcabc813208000890800161093b4900de089254b0000a48066038f50005e080495500162c803c093ec4002a02938800183c9d980038080016728df48804e080475102521c803403fe1c00360ae828000675f0e4004e0811d4f0006f08074c090380484080035945f60081e008003fb6741c0802c082c9590002188004033de0003e305534002a080041b08d3d0807e080357b0008b481f0080812f0165848018080327b0012b4803c08005030800551003685001408007d3079ad4800608716ad0000b8806c06718000f6080023b164cec809a0802e030272a08060038ca000480806e17000a50805c08000c10800269021e49001c08001df00c4e0800e765e74003a08000df0174f080200811d4d00029080300800c95008990804e,
  0x8003010068248072080020b89e648806008067c1018128828808fdbb900003880220800de702c8ec804e080107b1ee088803c6b0940001808001cf080027703051100800800c73119fb08016072834003808002a503e22480ac08006d303d22482e4dad1cc013808016690077b48198080100f049574802408122b30014cc804c08018d90627248062080009708000fb050e710030069d7000041058e800180844639000138801e6781ec0078080424302372480540800419da08ec80060478f8001e123d8c00062cff70000808000df08003fd011d4100f07782a0009417167800cc0801475001da080060830c7700012c80e6222b0800040800565006fc080386470300018086c6000dc1a9da801aa080268f00fc6c80c6b87aa8043e05a0cc00bc08013ed00212c8012080002908000532300f10082080008919ef9c80020811365001598802a0ad54c0064524c4c00080800dfd01765c80160800133020eb08054,
  0x802f75003d50800e0800b230048ec803c089b21f00001c80520801afb00169880129b55e40042080052f5a94508158274720008a080795d005f14801c0e97cc001e23de2800060823d4f00008480740811dc004603b80802784fcee800a011068800f206864401b46f0c8400440800e571299dc800a8a6fc0008c041e7801620800115643ec481780aa15b500000c801e0e18b8001e08088eb00206480540808f3f0063e480f2049ab00006329d440070081a3f500213c800c082c70b00006c805608006a360cd4080520800e350718148080080156700161c82e84c4a1c01fc39d6d4002a2a8d0000140846d9900005880420802969002864805e0806f2f0088988042080018d05265c80e00800b9b29cfa4804c05f49c000c08007370d377c80260d47380052acdff4004808004bd0090fc80065bcae800aa1fd894003031fb1c000c,
  0xdda4c003c08a8f0b000094801608002dd00a020801e080acaf0002ac802c0803c1f0004848024080183b00194c807c080429d0017dc801e08001d3080062b008d3100381a6aa0003c0803feb0005d88046123e1c010423e12c000a80190000606b10c000720820e850004a4841a021e2800bc0802c570031d080280515a00074087a809000038805a22ea54000608ad28023e0802a6b0963cc803e08024dd1078408078080625f007490801e0fef240028080159b00111c800208000ad08003a9045ac100c60b8934003a051fc00056080050903d624801c0258fc00320675f800100805323003d988024080154305607080120fe85c008c2b9e34002e8bdb3800d82881c8033e08008dd70bf1481d208000c148d938800c080038f01011080262d99d400842fc11c00be0800abd009fc0805c5534c801720326ac0158080047f284adc8052083ad830000f08030,
  0x80013303c42c818c1543d4008c0833cf100053c80341bfe3400a2080ff9d00027082c040a23000be080cb3b000b1c80924eaeb00010143f70005c028d7801c8068d9800b4080120d0015a080ac238098009e54e80c000c0800c7300170c801c716eec00027fcc18000a09bd8400360801ab9003fa8800e03b5b4007e1b112000040286c8003808036590004e8819619620c01440800d2d44706c8096091c38001a7f7ac4003a080023b100e6080ea0808edb000b4c826a08314e900034880d41be7d0013c34bf18007e565bcc004a08006b906dd38800c08001c95351b080360c6e140078034d8400465e6c380086083854005a06c2680024048dc000060800281485e04814808037610087cc809cc9f69c00720800821023b9880f208010e7002cec8184082882b00039c801e08004ff18e0a0800e,
  0x31fe0003e6acbc40004080d5ef0016d4801808006cd82ce9c80560809739001dc0802215e46c00ae08051cb00822081be080352d03626c802a0f7670006408000470800049350c290036080281b01a724802608002bd043d30816608000b308006790184d500989afd24000c0be337b000004816e08003cb06a220803c0800ffd015bf880720801517001664823a08006478cddd08060c1e0d0002208033eb045f84801a08709b7000028816008038470156d88084025110004207d604000c080137b0b4444800c10b62400120808843001f08814a080124700915c808c09c796300001c80b408127f70027a480a8080017f0ebf3c8016215dd80066080ecbf002b14800e080049d145f4080641c8cd8004808001b10331088026479ac4004c092e41100000c80120803c4f0043e080300804d2f0043808012088ceeb000024805408017b30da2a480021c22f000601bfdf0007c0a67b80036239dfc003255cec8011e,
  0x116be40012055c60000a2b40f40032080249b025c78800602214401a8080078d027c24800c0800c6d01077c801405c1f4004c3dda2400f25cb8d0001218ffec002a080b8af00014880b412281000dc0800b8d03b838809c0807901012cc0800c0801f3901baf88054080025920910080f80809dc30013f0802e0800a3d07e0fc81920822fb70000f0831a5f1134001c0800e71017fc48026112d0800120896dbd00007c800c03bccc01480805aa900516c81229bc848003c080eb390004f0800615ee7c001c080322900108c800c0800191014bbc813e08057af007728803008031670007f8800e0801ec70284b4803c080201b0020cc806c08066e300259c806008009ad076bbc805a080871f0066b8801608000590800683038e8d00721e83e80054080003b47e08080ce04318c00940d365c001aa7a5680132080075700f56c838808021dd0044dc81920801fd30cec70801817b8c00090,
  0x80c29f001e38802408015c1002ff0800c220ee8000408e88a1000030803603876c00b00217840196080df99000258800233308c001e08012b90073e8802e080032b9de294803c082004d0013bc803e02b04800281ae0c8002a080010102a98482b82aa20c0122083a24f0000b0807c3f082800446a4c30001608004eb2ed0348066080001f08002a5436ab9010208000b3d7c28c831406bddc002a0801609006578808808010510c6528800e0800ae50023e4800c08c7e2300004c804607c42800240800053080005984b16100120c0d7400720802605015fa880ce0809feb00331480280801e4f0dcfbc80f030e6f4002c341fbc00120858d21000050801801ae60003601c94c009a2cfe80018c03c888016a021f3400d677bc6802120bdf5c009a024e7001dc064ef8009a08152a10008648048080a2d700bd9c802007bcc4001e1baee8002a,
  0x1e7e60004233adac006e080430f001ac0802202675400bc0222f4002208001fda01340825408001334a8238802208008f90275948032080022dc94570806a080175d14292c802a0e962800062a825c00020803335000b68804848ebe8003408249b300084080c8082d57b000070801c081123f0011b8803c0800043040980805017daa0022c080003d080006b069e59005c08003ad3aec1080463e1ad400a4080002b08000c70b9ffd016e080024155e560809008048f7002c00818c20b40800160889b5b000084802a08004931e7818807e05bdc402060f41e000b408019ed01ef38802e0800bcb011964803017ee3c0048081969900024c803008047ed0010d48006037bc0000604b8f400f60570a8008408006fdade8c08002080300d001a0c80fa356fb80036078504001a5130f8006c08383b70002b0802e08008cb0bee84805a080046939234080c2045d3c00be080856300114082e4,
  0x6bb3f8000808027950cd988800a084cb790001a4801875ad4c000e100001d2ac5c880240804d290012b0801e080fa9700301c806c0803d9d01819c800c2f6044011e1420f800bc0800641026a50801026019000720bdb4c01da080020904810884f801bd68006008477e9000078802a260fc40032080089f001fd0804c08001eb080026b011e09001e0806c67006ec4802c028bc4002e16e94800509b0a38004c0807e730012f0800808005f3008a408034080401b014d18802608013f90026e480240813a2d0002848066080003d08000c5275d090030379d680004100001d59e950807abd3434034c02b20c004a080119b0a8bf080e80e40600006080033501a004800c080033d42b70c8042053fb8007e0825e53000b94808c0800fef001544827a080127900b73081040814083000248804c29a210003c0800eed001c08801a081ab8b000514803001afd4005408068c5000b3c803017c564008e,
  0x804f2d021b38801819f868006a0836e7b000564801e0801475085278803c08012b901fc2080120faaac0002b85e4800180dcfe8002208005276644f4805a0808ad100ab308014073e98009c98b55000103754b000360802bf9001fbc80420800d0100762080b408474c5000168802a08031c3000c5480081fc8a4000a080026b029b8080440800959021128800a098d62d00000c806867ccdc002a0800b2302524080182195b0002e170a6c019e083790900022881b88ff848001008000491126088060cb7438000208019330166e483fc08010bb04a08480e4027efc00161b17e8001a069e440064086cc4001408038ff00106480220801a11001830800808001bb045ec08016080c28f003f54806225855000ac08008cb0167e8822e08018f505922c80f20801df90c5168801c2c71800032019dfc018a029688006e06a634008213ae380030,
  0x806340008032d5c00ca0902700020095350009408000a708002c504a1d90020b0d69801da0beaa4025e08036610086a8806a0800ce5005d8480841ed1ac008a02cbc8007808008ef0048a8803e08005510050e4801e03ac400034242ce8007e05c72400a83aa61c001e0807cf7000330803e080038f080044901552d001635d8b8006e080c70d002914804208045ad001e98802e080033b1dcae482e80800e17027ffc80ae0801391012540800808016e1001db0802a08675170001848034080114500270c80143e9a34001c0825c4b00006c804e08398cb000348803c0618000122080436900b0a480a02a8604004e100001180ad20842008014a107ce608008d212d000c00800a21002470801c08d519f0000188008035f48000c08005aba04210800c080095f044c18800a08013670a44e48042080374906bd0081340dc2b8052c306b40002601eadc003c08cc75b00008c80d2,
  0x80025708004cd00a54900600e4498016e3f7a94005608007c92f63e080540800bcb1c28788046b25aec01280722540046080001d08001a530f1b10012050acc03061b9a20035a08002d71b240c808a08002a52193a880200800a81062368804e028d24001628c170004e080099ba91b8c800e0800d810369b880ba1bb3d4000a08003f509c15080020ad41c000c080017b045364801c080081500f99c800268c9180006083111d00018480280802a9700ed24801e19c0e000060801541167634801408000c10800133396c4d0096d61d8002163430ac00160800e7d003c78803e08065e300124c804e08002830165d080be08006f70020948084083e68100023480c60d4d00006e098ee33000014805a08013190333b08018409940006410efd800900802ba3002ad8800c045240002c122228005e080035b1c7d3c823647fec0022608020fb000d1480120815677001b9080140818143000148800a,
  0x36a4ac000c099213300000c8002080dc8001c0802719001ad0804408721090000288016060aec008093b854004632f910008a0876cb7000024803c08017e904e9b4801e0800fa70f1278811c039790003c025dd80024090f5a10000108010079410001a612e5c00220800455611d78802c53de800138080013d08003470426d102dc0d9168035a096ef49000014805a08001fd08003c700a731011208001a517955c802408511bb00003c8036080079d0cd188804e08005b300bb748056a6e890004008000c506a0508024080003b03e4d8805484ebe0008a18f894005a08001eb08002330281b9007808002f904b9d8800c0801565017f108006089e5b50000cc801e737838000e140a5c00700801537000c3c800e0802159022ff080a001ad90002a0800067022efc800e080008b02c480800a08006b909201c8006080a55b0014a080480803d3700ce10803006aef0006801ffa000100800335080038f01d881000c,
  0x806f17006bdc805a76dd48001e0211140026bcf200000a0800e5900d14c802c0dc684004e1c4df801b008004496945288618677158007e0330f4007034ef9c005604c160006408007db001ed8804a0eb90c00462fc958000612d7640006a6abe00038086c6cd000050803620f3540004080ed59005db48056080018506a5d080040800fd90011888084080001f0800095170ac1004a080028d03979480580b814c00122e5c4800482237b8000c0803ff1047490829c0800b15031e5882be0803455000af480ba080207711bfe8805e38715c00060849b7d0003c08018080076100fd508060080051b015f90803008ca3c9000030801e080bde300035480180a4ab40012080006b337f208012694314008c08006ad0222d48034080078d00a62c8206080263b0015b0802250487c002a0803445069318803c029160003c08019a30345d880501c005800e2,
  0x26224005815b4240084d73514006c080102523714480322b7af8000a0800e4b0076a486d4080096b00489480760800871061ce0801e08001cd01305c80a2080013d0a3b60806808855f100011080582e4d60001a0801c2b1a8ea4803c08bf7b5000094804c91a70c00ae080011904a40080d403e78800a20800277015634803a0800017229b608062080082795a9bc801e6653e000342588e8003208016c302a9048016080100337afb8802608009ad07851481680216c4002208287c5000c1880143c752000060a4ccc004602bea800ea02f2a401e602f9b8026a1fceb4034208002ef0280b0802a093654000e080042701cbe0807e0edd1c00a00811cdb00057c80060800ad9080778800e0800b47003b8c801008000d308000ef258dd500020805cc3013dd880420804d9b011204802a08000bf9d51c0803008001cd2994a0800a0ef81400b0027fdc003c0818101000ae4801c,
  0x187e6c02d20801f7500e6f081980802b6f00062080d6080908500671480843db144001408028db001214803608137d5001ca8804c03ec4000ce080090748943c800c5cf3bc005a020c98001608002c501c7c4801a021958000408023ad01f47080188b35c0002a024b94003c08008c3005d0c803c359814006c0801aab002ff48036080061f017bf88020021998013c1dd300001e020ea400200ec45c005a0801b9101f2d0822808000970800251048981021c081424b000f9882e21d375c008a4b8c500028080642b009f608054080215b007b7880b40800407288f308038080143b0271a0801e0800599005b04801c08014a1000eac809cb52924007208035ef000ed0803c03aa280074035590001008000a708002d7062431000206ce8c004608001cd31ad00800c03b3e800380699880078021a48003a08005090035c480cc0815797000bac8012080046348f738800e,
  0x1cb2bc00820819df9000a2080b408032ed023508801e05558400500c1e740010080349d002e44801e080108713c980801a09a63c00d650f160006805003000d80f232000040807441000558807a036fc4003c01b6d4015443f56c00da848d1004a20c9fb400c60809103000d808012080028700e04c80140803c710008d4804608005b30f8a48801440fd80002a0b81ec002a05b55800420800e5d0155cc801c08007c934251c801a0801475002608800408f8e8d00006081680800833009570801e0801e2b080f94802008015250254548028080025902e28480481245cc000c08057130166bc80a43629d400360804d8d00d0288030030598001208002950067dc803c0801c45005af480460804fa50040208084040e480138dbf5b801dc081073f000bf0803c083d5d90000688048080690b000a78800446ce60008c0b11280042182dc40148,
  0x80064d0c0d98800861b008003a08000b39ef91c804e080120d0028388086023f6c0006080077301c9f0802e01b03c000e080690100032880180804dc9016988800a0800083080021d0255cd00120800d1301a8b080c21c8ecc00ea059a5801dab94e4400c40811f39000414807e0463e000bc0ef27801c20cff8c00340807f6d0172ec8024080007f0c6714805c01b614013246e60800100867c93000228803808001190841e880280802159000bb8808033fe3800604e8ff80072084b3b900013c8016080848300304880a2099f240024080060d00c534806008019ab016e9c807e08009a90853e0818eb885840172080153712bee081260805f63000dec81740801f970e942480f6080b111003fc0800872f6d000340380b80032076b740004080094f00453c8092024ec8001808089950003c882583f597801a2080033700ed0c80020800c5f041ed0800a8c1a74002c,
  0x23f64001e03a0980050086467b000028800a08007db99546c8030080114738b05c819a66f7300010458e5000da01a6ec00060c5c9000520800a13b202b4803c085963500021c8062346e70034c031ae8024c032460014408001c1011a188008082feaf000a58800c0801c27004f7080180807d1d017d80801807447000580cde60008a08010f14286c4802c08079b1000214801208030d1000730813008008f9015150809203409400520800209007cf880241dd720001a08017950fc44c8018080ed9500076480ca127fc80002080031338b5048028c2fbec00140801af3000d948030b386fc00e82d39b401d611e8500340bb2b100042080004708001b110f375001e0645f0005440eee8026c08281cb000350801208006bb2e6e74801c05042400800805c4d000cf48006084694b0001788042255274003a0800ab53ad85082e818e3a0000c,
  0x803379019638800c01e69000080861e3500022080540801511004c48803004e598000c0800f29001780803a057f6c01a60ec5c007ce2ffe04001e843de8006410000591753e080121451ac0042080015d01da78800e08016e504fc4c807008009e314a12c80440805435004d2c8036080de8002a080ecc3005dec801c11000400082f4f2c004005d29400600801ad70f3da4800208001190191c88016a6c25400360800233a7e110802401c8a8003c0801c2d1d4210804e081d6ed0008048048087a44000608008596b7df8803e079c9400ca081177d00055886aa2d66bc000c7d506c00160804e05000ed0803c0800df32d00d8801e080359900171c80362c00d000b0473e30004e080bf3300211c80246d758400283ae36c00362f9df00032a9f64c001208004c702cc688058354498004808b05250000788036741da40024,
  0x8aa34006608b41d3000020802e0800f4317a3e4805c328d2c0264030a6c0034288294002c16db94000624c8a8004c01f0e00008081131d0002908016080017f00d94480720473400036080108700903c801408010af00908c801683ce80002a081825d000da4800608025190040e0804207a00400060801b730c21f0806c40ef1802841242d0001c077bc800fe032824012c10f384000608000e3080015d0b70e905860980c4009e04c850000a080149f00a9d4807a13d758001c4a3430001a11d854000a08006f16ad748800603f7440044090ba4001c0891d8f00003c8018080089f025f14810214974800b00800dc903f3f8801604f77c006c2fd1bc002a02373000028167ac0046080016f08003e500f601001404f19800066c3e9c00243051a4003008084e30003ec80160800e9b0027a88018,
  0x80017b168a5c801e347028000e080b93b0040cc80300826add0002e480362cd19000be080683901af1c801408000e5c51c1c806c08079f3000a3480ee0800b895e837880c208008050c26cc800608000a70201e8801c0804e8500ee50801408007090023088018074e4800ac0d3620005608003590139ac80360800cf70065c88010080003d0499088708d14048011a0808cad00f9b480660801aff004db8801a0900f150000148012964ac0005e0357fc0038080074b0565fc800408006f7002b448014081f04b000b9c803c0810f750016cc8024080045d0117f48006021ec8004201a7ac0052092e0ab000030803c1aa708003c0800251274e0080b415d8180002080052704b044801e605f780012c75364004e21e0a80036080fbc3002d948046080d2fd005d6080380801d09010130809a080983b001e5480440800e211631b48160185ae4046a08005d5005ba0809c08000351fbd7880040800fd90016e0801a,
  0x8b981800660416ac006c08055fd000ec48012080010f68b170800c080071f0b3cb880020804ac50176fc804c76f5e400f03a7f1c0068080035f2f9a6480ee0812dcd0000f08018080001d08000a308f641003c080ba7d0087488030080051724dc08802008894ad00003880d8478538003c08001670a3c0082e608016f70014f480840a082400da0807d3f0109888246022dd4003007ed1c004e0b009000301b1fd00010080003b08001150ff631002408077f300d36880a4bfba2000460ed5c4009c0801a69046e2480720811b6f0009a88030080026b018738808c531a40001008047cb0421e080e6bcb9c400ca080797300e4c0800c080119b011ef88020097868001c081b13300015080141b3da8006c02a8f000dc08003ad00f078808c080addb001360805237c524020a08005fb806d78824c08002bd0166508198080346d0014a08050106e40002239cf3c000e79bca00046,
  0xbaf08c004601a820000608008cb0bea64803210a1d00004081556b00022880b00803c6b00309880040ebec0006c10bf78000604986c0056060250002408000df012958805a114284005a080004f6e3480806408001010271c8803c083046d0003c080789f885000860802d1f00ad1480280810cd5000204807408015f700229c804008000ef08c8a48054080748d00063c8042082fe0008c0810f61000f38847e8b8a2c006803082400100804dfb010d34805a0800ef905fd788062084099900010c800619c29800100815ddf000288801407843000106be590004a05a89c0022080157f24b3b880660800043080018504a57500800815d250005fc803408c3b4b00003c80324000002b30182c1903e166000200801f850026e08034080243d0efe68801a080c509004894801608026b3004f98807e0800cb303513c81d6080078d136ed0834e08c4d7d0000748126080411100041880de01ef14000a,
  0x872718001a083683b000514807208002d718dea0808a099f8c0028c5d93c005c019954006a84cc900032080004fb0dde482be080531d004bb08010080238f052bf0802cc104180010caabf8003c0800e35003a808056080563f003cac800407ce6c007e5796f00270080146f001e9080184713c0030ec183bc007e08044f900200880b2080263f04fb6c80381855e4001e080553d002cc88010080240b0063d8806c08021e90007e080361583040032052cd00024082ef87000188801e0212ec00040811baf00066c805031bacc003408017f50c591c807e08000a701cd40805a02727c044608001cd04540080c4b10dc800309eee480006080019900aa1c802608039a700e8c0806c1a13c8004e0ff5bc0072505388034e087cc5500007480fa08000490fe2f88020024298000a05d2dc001205fa6000184bf1b00002,
  0x77e200008084710500007080221dc6f4006c080396b000474801208599ad000030800603afec007813197c017608004090800761006ad9037c08064f9005eb08068a47ce00028168b7002e4221548007c081fd4b000450801e08e62c0002080227f000cd0806408004b1049bd8800297aa74004208001fd383c00800408000650800107045cd9001208002b300c42c801208003fb00a95080020801a17004eac8066080a2130027a0809408000438877788012322b6c007a08071d1000460800c08347410007e8803c6130d0001e080062f0050fc80303f758c00ae08038c50032a8803c0807d09000520808a080089b001a6c83b20802cef0006488024080068300af2080f608000c5080022d12663d050a08323ff0001e0800808007c302a7f0800a01f44c003e0305c0001201f4e4000467ce6c0042772c50005c0806c8f0002a8806630cd24001e71b690000c0808491000268801c08001a308002950280810084,
  0x5e1688001211e914001e080038b144858802c0802bfd069e00814e0800907002a24807208004cf0e658080660800ec30c4df4801e0800eb133a7288114081bded001b308096080018500bd2486180800959dba4ac81ac080b0e100068c802808013eb00fc0c80742f4e54001806dfcc002e05de2800141c4bd0003c1b45e8005a02ab2c007e01c0e8001609b874005c07372400400800b9b3d857c801e1d4af80020080bd67005618804e8ddec40024096de400120807b0100e960801005a48000ec08044830150c88022080007f085c2c801808026530060b480300800043080006707199501b21c8550027401e88800565fdf040142080128f194cb88188080184900135880a20800509011b6c8292051a2000120800053105414800808c894001815722c0006080049d6c6bb08072cdb244000a0439f800080804c0d00039880340805639002a008030,
  0x80159b30f6d880141d9ed0005e6469ec008a08003c70119a080b608084830065b4800a081478300012080360801a1100a61481401804c4005e2395f800300802f29000d98805a41832c002a03f870000804150000340800acf01a8988092226d3c00ae0cc0e8000602683c0006080e0b90040008012080079f01157c80ee0800175c26a008014080363b0049e8800408005d16a10108096080594d02c0dc801a01d830001c08d1db900001880840801b3b01bf3080789243c002fc01bf8804e008004cd2c51088028081012f00208880240801d5d000db0805a080312d06f96c800c120d2c00080800b991b2744804c0802f0b00069c80380ce5cc005a0801f9d025e68802a63974c0046d22118002408072fd009db0804208724a500006c80bc170cec0006112798000c7baed000283609c00014040cb8003408003770e2230800c0803d3f002fe88030,
  0x1aa7c000a08002f50dcc808078080024b080026904d0d1003208245c30002bc801808091f1000194800408008bd001a9480fe191738000a50bf5c004e02041800c8786658017e3f194401c4b4b4d400300ff91c00100e8a7c001e34a2c8000c042ea0004e04364400147b22c4000435571c0056080016708002cf060a79000a08000bf080061701c135005a0800f0b0055e080420802755044a24801aa4e9a8001c022b3001fa01f94c028002918400ae08023f9002a6080fc0802363006d38800808310cd000098803c0800c6d003c20808e1c23840078080161503168c800804b5e40090081967b00010c802e08000a708000fb036ac90128080ce150004188024080db1d001a90825c056b38002c1059200018080094301c6f0800a03027c000c08018b901500c80360815d9d0001988032029a64001808037c906bc3c803004f2f405b807e454002e,
  0x801c330014ec805808047c3020f6480120804dc90006908020080268101367080340832a670001f88080b0e778005205424c0036545688002a080013711ebe480202c8afc0402517820005408030910011788046084878b0000e4806c0b5c5c009602f418005408030a3013980801e2d89f4003c5e20e40008080434f0007f48058080033dd5a674800c0801bd7005304802608001150e4958801e08362c300017c80580939f81000024806e083e44d0000e081263164bc01fed7fa68029e0802ce30052d48030080096b0044ac802c0807efb017b8480f60800e170496d8814e3a4ba401ac080080503b12c8028292ac40006081423d0008588038d52878005e0800af306882c80200800a6707b19c800426283c006e080e683000368804208018b3000dac805a082d0f70000a080700f5d000006129a5c00a24c3dd000300358b0008c08064490089d8816e05408c03e4,
  0x8004bd08004eb00a6c900327849cc006008026c900d4fc800a0804bd9037920806808062d7002650808808001c1b25b40807e0800607018eac805a080007f1272308036644dfc00c2040c6000160805e31002ae480540804ee900df44806c0800af101323c80120812eb300285080c00802eeb0398708038080c4cf00016080240802b9903b13881fe431f2c0090080103d0253cc819c08fa0f900003c801208aaf8f000060804208018c1008f7c80564370b00018039dc0006408001f3030ac8809e080177b027a6c8076080b48b000a508282080451100984c82d208002b35aa5888006082f221000424800a535098000e084c7b300010c802808004cf026ed48018090c81f00005480180a5a740014080dcd50004dc80660801bd1009608805e04466400c8080d5b50001c480400801ca311a5f480120802ee701786881d6cd814c01b008002230b013480460800d13053c4080f2097a0c009c080092505503c803a04d1f000184bcc00003e,
  0x801003081790801c3346f80050080014b02f1b880880ae1f8006e080899b00a25c8042c350c80036085d2bf0000d480d00813c430000cc8002080125f02cea8802204a55c0002257e70001608005fb0055a480de6ea5580032088353900007c807c080085100cce480782a5eec000e08029e90b5960801c08709d900016880029e9e3c001208083b90019008028080009d0c0b7082a21dbdcc01120c2388050c022f10000c080019912164880063954140022a9a838009c483930004208002332fbe2480500ce33c0018305e0c001801cacc0010064194000608018df0021608060080135700d7a0801e08000c10221dc80c8080004f08007db03ec750096081929b00188880227827fc001208156610000c0801e03731400f08dc66c00506cc1dc033c04ae84003a6ef2c8002a98bfd4001408000650ac684815c6266bc0046,
  0x28f140066033f6000080802ec3020f3080663e9b4c000c0805e9f000b14802e195690005408248f5000d38800e0802a9d000734805e9570300038086fc8f000020801602c1b4073a026200003a080017f022104801e343110000e04357c008808005e700c45c812c191c1c00cc43566c00126fdbf000080835acb00040080340857ee9000078804a0582ec000a0ef310003c080009715e778806208004196b91d4803c080dc6100032c8048035af4000408112c00140800115022124802406592c008a03d0600064019a5801a40a1610000c080031d00b7a88050080811d0002d8803c0c4a60001808002c5009df0809c106d98003a0d55f406900df22400060800a9301ed68803c84cc60002008033ad001220800c070568006c2a5530000c966f080024b8175000781671200048,
  0x28034005a08006470084a0806a0f74f400bc08000ef1e866c80ca0800c610af140817607160c01e008099d7004e1c80cc08002870486f480045a9ec4003e06d34800880800c8930a728802a04b774003846b23c005e22ab0800480262f800120d01640044080058f00643c803c4e4f6c00460802ed30ac69880f8083bdd90002488010080006708001850bcc890284019810002a0cc77c001c4070dc007e1f936800f6080051700300c80980814999000d1c804208004072518e8800c080e2d30019f0800c08007795f21688016040d04001226e5480026080089b0027c48046080067f02d4b08048203e800186080551b00a194830809c3f4005436958c00160800b5700213080380800e5d0357a080ea0813fdb0001c4800a058fc8003208086a500027481a87ce18c0084080df2b0014dc809806196c00301f63b4009010466c0010,
  0x800335080042500e835003c7904bc01da083670f00017080a82d6c2000cc167f980022080e23d0001d4802c080875b00b08c804c0802a5f006624800ea42868002e081136b0000fc806002bd1c00e4033d440012080010f04a5b080900802aeb0b30d0809e0807f130001dc80580811f5900012c802a02d7500026080b4770019b482a60800481003f88800c05f32004320c0934000a196de8010e08005d1051f84801842d7ac002a05f20800180800d3f0344e88044d94290000a0376ec00420801a8900eaa88090086fb270000a8807e524fdc0006649590003009327fd00003080123c4f7400260caa00004640592400380816bd3002bc480060813af30002a880a208078e50017e482447fddcc002638fea0007c0800c77008568800e0800101080023301b1c500100276fc0042080069d08008290033190014282d0000be080045503b9ac8032080c6f10040608126,
  0x80808f001bc8800c054e3000300802a65065d5080060aff84001e08000970255e8800c394a9000460248c4001401a2fc00900c37640012080e83d003518802e03d56c007a0af3e8001e049f84000c0804dfb01f744802e081627d000b2880fe080031d00db5c80605b190c004228a588006a0801cb700693c800c02616c00b4080e663000594807a08065e30010f0801e12d03c004085c82400a2080014b082d7080140801f67007f58809453c10005d8080013901643080a0080065309bdf0801432e468002454cfe00076080026900dbfc8020080134f10aa2c8064085364100003c800808056d500cd548064080075707e00c800c080122b022e0c8018277134002408000350a14b48002080a38700184080480444b0000609c25c000a02d0f000120802527083b1480021149c8001e41e8bc001c0800407007524802059a2cc006c,
  0x8004cf03ac78806c080470f008cc080e8280410002a080283d0dccec800608001390140d0805a0802ec300cf84803e04b6e0000a080010108007cd013ca50192080044927c16880aa254ce40094080035b113dfc80da084478f000038802e080033703312c80921fd30801440b9570021608006fd0028cc81860830a9100072880cc4959a00058186a5000180800c5f0033c0801a0802ae30cecd4803408013df0030e4805a080230900081080bc023bb8003c62a200003c0802b6f007378801808008210029d8801c070c20002403d4e8000e08000fb08004b1032e55003408000611484348024080006b0cfa448012080090502c988803e03f50c003a08051e30007688450080340f001008843808000bf068fe880623cf53c001e08003470adf9880280802b4b02b9f880780e4c78004a08000b50800511014b3d004208016e50c3cd0810616a13c00020801543000b80801002fee000143beef80028080050338c3b88020,
  0xc556b8005208000df576a5c804ed5fc48003e39b00c0036086570002e0801e2500218482be080490d0014b8822808001a5012c188488083416f000608803c0800239037900804c080158f009ee88078080010f01dbc8800e0800ae5001bac801e08063f50078e0801008000173db300800c01f2d80048080094d0278e8801a0a2314002a069670001e2758c4001608021af001f088044080cf3b000e20802408021fb0028a8801608011fb0224ac800208001b70ba3988006080175d005cd4807c082c13500015c8002080025102cb60800407ba08002008004eb002cd8803008691f300005880340800a6f06c57080980312a0004c0800115119cb8805a08035090207548002271c30004808006530cb140827608054490174ec84a4083444b00008c801808ea8400064c49b0001c0825fbb000198802a08005151c9a948032c617e000580ab3300074080f67f000e688040124bd8000c08000b31e2850808c,
  0x80187d01bbb080460800d1f6eb3bc803608001c10800599010e49000c0800067024600801a080c37f00a03c800a0fddb8001e08042dd0003fc80140929b40022080028d2b24508006080658f0010a4809608007c34457288002080132d20abcc802e239388005a08658f900020480500805d6500064480360e9428003a080289701be0480320802be70b4320805808008cb012bd080025a5e9c000a0801e9500403880b4424410002a080004f5fd39c800208002090788c885d034626803a801f618002401d8a0002418107800042ac750002408001755078288008080b2630014d880043784500038080013308f600803408027550027d8801e3ddcf40012070d88004208001070102e4802606e7880006082bc4500054480160fb4f0001e08054c5000564808607efc80076084d92d00009c800c1c17b40030063c6c000c1d162400060385e0000c08007130156188038,
  0x56833000460a862400300e97fc003625174800020461bc000a080cbb3000e40803c08042550012d8801208002e7492f0c803008087c70003fc801408094e10003ac809653d130000c089f18004868712800760809b350001bc80240800b2d11477480b63b0a88000a10a2d400128df33000c00805245014cd0804e0721bc0128095adc00ba080ee49000410810e08070cf00178482ce0e2c3803ec080455300070080301145e0000c080317f0125f8800c08003b303ca10801008054eb000c308032080135700d7b4801611c1c0003ccdb5e800e40804de1010680800e0813ba90006ac80183ebb14004003f72c00063e79a800180925c0b000018803c08001f39ed6008012080088331f7f4800e0800773066ec0801809072ed000010806a08001b1080022301704d40c21b38d8001e083651d00005c807c0802f2900879c884e08004bd07845880ba080be270005448072,
  0x76371000541fd32800140a798000244f16a80054057a90007808003b90d9de08010050b80000c0806023016a58803608062dd011664800e1942a0000a080066510401c80f2080077998ef18802205b9ec01b608031990079f881c808003130434e880660804d8303d5cc800c03df140012460aa0001808005f300ff90806e080a7e300127c800408006d90c05dc81bc09a674035408000710800557066085001a9f4958003408002b303b43080660f480c0030086ecdb0000e4803294b640004e080033700e72c801803904c006c0a54fc003c0f11fc002e2814480014082b4750002208072080dac30002a4800c0801eef0007f4807e090b847000028800a08008db05760c800808007eb268d3c801808000e9954b848076080002b4bab1880a40822b890002e0804c2c689800aa08036230011e480a208096ef001490824008125d100043085dc08002bd080037701c419006a01d46c001a,
  0x53ee401ce0805cd1002c188006151c3c006008012791aecb480100372e400080800c415c71e48018080b1f50001b4801c08011810139d48138080006b2369ac85820800bc3001620811439fa98001e08038cf00a3ec80020801ac9001838801cc67bc0009608007db02c16c800e0800301005468800c215960002e01c7dc002c05d784005e0800d8500c57080f00933a87000030801402c758007008dc1bf000078803c08007133a5ed08020087fe01000110801e0a325c00600800fa106077c80469eda98001408000a7017620803c0805d55001a7880060b1784000a083cdc70000d8801a080068309b35c801208008c31e0ef08034080001f0ac788805008001c908001f306beb903600806d0d00425881209c6de8031e0800053052454809034c1e4008808003710256d48012031ed800a408009eb001730803a080002f08f91c806e080002b34a300800a05a1a4003c080042d1203cc800c0800dbd00fa448006,
  0x18ca7c003c080094d00a6f4805e080006b1204c880560800137012d7c800a08002c500ab18808c9faab0001e08086d100a3848096063e4800b2b4ee14005c5669a40018408344002e0800f170162608026080ab0d00127480226efd90004e13ba14009e080373f041878800ac1674c00029fe2a000283691b0000e4648cc0012080103d038690803008000df162010801801b9800042080a291000cbc803a14dfd80074060760002817feb00072080e9950004bc808c10754c01ea1c2a800092d11b7400060800ec3001db0808a10000df030b1481d808684401e002817c02e20832ec100010880020803871000f8c801e084ee15000118803a0368340024080098929274c801404c7bc001c4d88b40074082b4830006dc80780800aed0f1fc4802e083ba9d000048803221a6340012080112700b1108024100061100e438802a,
  0x2c393000a6081242d00066c804a08001150800329020d11003408020a101d6b88036081235b0009e4801e032c40000c08000a305188880301000047123288803857bff8000408022ed003a50817608099af0011848010080fd0d00129c803e0802d6104a76881029d73fc014208000c720094080c2080654d000284802808002bd01abec806008001510800329015fcd0002080b63900a77880100800ab5015dc8812841d538029a1ad2a402e2080007f0259c0803c08011c5007bf8800a08034d3002d54800604b138004a0804445000ea480b8080038b080050b009f6d001e44dd9800260801c0900161c8120034b8c00b856814c0006080253d000ba080480800679409a7080860800dbd00f7f480100800db700e04c801808016451a325c80c2080166f02999080702c6eb0005c5c1a58001c080134f3e616080300800061167340802008014e308c000805e04f5cc001808000df0b39f4864e08067310002b88074039e30000c5916b8001e,
  0x4f2fc8008837819801d001aae800e266b10c001e08001330337c8802c89ddf0000c42e2b800364b9764002a08000a304f17880300803bcb053fa88042048dcc000a0ad3a0003008005950644408042080017504112480ae67b5a000200282a00460080033d00cae081dcbec8280012983e94004c04fb0c00247724dc00142d521c0040080018d124d4c800613be1000a8080bc99000420805c019e88006407c1a00018072e1001080800c07016fe08090145d4000c602d21c0002080eb07000290807808225850004408006080878f000304816e53dde8005a08025b1002dbc80280803b8103806480260352a801380700d8003a2c3424010a52243002e60801b910010a4818e01a9f8008e080010f02a1d480440e2184007c171c3c00027b1a4800600801dd70396e8800c,
  0x80089b0b28bc824c08005650038a480460801b9d032cd080f008004a9046f5080e60801a6b00f2bc832a0808d9b000190804e08005110213ec80160373980044080e4d30004c0800a08016f901d97c800c084436500003c800808011830023d4808292e380003c084e8c50000a88084032a0000b6080480b0003f4807008090fd007bcc80080196fc00601c74f4002208009ef01f6e080fc087b67300004881400e916801f2a036b4016e0825a2f0000688046080512501fb248006084930001e3204fc00060800f5b229458803c08003a9851d30800811d2000040080013d012780800603dd7c002a080091d22dee0832c0809ba700077880e8080103d013638806008003710b9c58802c08002230832a0809a096e6b500000c80060800b2300462080a822f4d000500524f0004244534c003605bfc00010080050902e320801e0804a410005048096080a5f70001f8809c0800fd10a47008044,
]

theorem S0 : RSFrame.seg 52065331000000 52065331997342 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414500410114500115451114104541414450014454504505551040151144414414104100544115051414514441410454410551454501551050555550514414010145551414455114554505514450554555550415415454551544515454014555545510415554155505515550154551544515455554511414515555154450511504551154515155415454514551554515454104514545510555054550411110455554554545515415414555455414454154554555515555514551555511555555551554515555555555555515554555555555555555554555545455515555555551555555555555555555455555551555455555554555555555155555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065330991808 0x0 D0 7594 = true := by decide +kernel

theorem F : RSFrame.finOK 52065331000000 52065332000000 52065331997342 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410414500410114500115451114104541414450014454504505551040151144414414104100544115051414514441410454410551454501551050555550514414010145551414455114554505514450554555550415415454551544515454014555545510415554155505515550154551544515455554511414515555154450511504551154515155415454514551554515454104514545510555054550411110455554554545515415414555455414454154554555515555514551555511555555551554515555555555555515554555555555555555554555545455515555555551555555555555555555455555551555455555554555555555155555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065331 * 1000000 ≤ n → n < 52065332 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065331000000 52065330991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065331 <= b) (hhi : b < 52065332) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065331 52065332 RSData.cov b hb hlo hhi
