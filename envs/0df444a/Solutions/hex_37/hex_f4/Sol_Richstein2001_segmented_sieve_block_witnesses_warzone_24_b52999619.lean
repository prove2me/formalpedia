-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999619
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:29:28.38113+00:00
-- url     : https://prove2.me/submissions/57719a60-2b53-4b4f-a80d-30598a1eba91

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999619. Every even n in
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
  0x687fcc035c0800e71072c04800a01cc5000200800871034e70803a44cab4008027314c0010080611301b48c801a09c33800188bfd18001021211800360800a813353948026080b0b1002cc08058080056508005b3005731006605f96400d8032a84000c023ab40008080028318ea74802a08025bd031da8800c021a000024080285d004e28805408022bd021a10800a08969890000fc800c034a64002c090defd00001c8130a6a97c028a08024f7065cd881b40c7c5003f20801327024364802e320430001808602770000c0806e085c2d500020c804208000b5b8426080960800679009fac803a10c8c00002025a54009c039a6c00040fb97c0024082220b000834801e082f615000528800e08011ab4de42c8004080dca900011480380e3494000a08002c50193508056080281b0172b4802209d0e0002408002ef00b388804808003350ccbe880da080370300ebb4956e,
  0x2c8bc00960573f000b60aceac031857620c007e0802821025198802a02f81c014208003df582420802608064930011b480342fb7f4004e080335f000810802008016130e85b0803a086114b000084800801bb0c000a081ca15000258800c08000f105d060800c080e3ff004fc88060080454101dcb8805402fa6000540800925b75058801402baf0004808016db0080c082920800fd90231848584081167d00420480160d96f800560801fa50047e4802a11c218003a4ca19c0038090555100001c80220800655005c40800c0808c89006a68802c01f15000280800c77025500801408003b901815880821000029966924803c08066410002ac800608003fb2fed1080325fc29c004608b920000e0ac9dc008a0807cdb0002b0806a65a9cc002c463e6400480a736c00280af9d4001a0812fe900041080a2dcd01401f04d4f6c00f2425d380226,
  0x80385701304c8016080c83f000360800809a7900012062314007208004c718b768801c08001150800185022831000808fb72900004080a27e962c00700800c250169448038080013704138c8060080052f007a8c809a08007c90078a8808c080836f0016a081da08113cf001a8c8006080a3510003a083d8086d7000340800d871eeaa880420812d6f0021fc8072ce7120007e0808b57007134800e3e100800dc081e0a900009081b808001d3080035504bce100d008009052b6f80801208088f301101c8002080181303a9b880120800097080013d023d35000408005155c7e7c80620800167214c7880dc07065000bc08007ed01272880c6080ba5300ab1480220c823800300804faf003f4880483e2458001a08006cd789acc80240802bcd03463c80580df1ac006608000430cd08080380801a3f0720b080521cce0c004e0800511006db0802a270d5c01d438f5a400d4080061100658c81ae08082c7007a10825a08008330081d480040a317c000c,
  0x634500003808015f7002230801608001d310296c800c08016cf129834800808014711c1dbc8016759cf00050080166f007bd0805208007b50800853001dad003c08108af000c9c80321cdad00244074c88028e0520ec0312363858002c0801591001870803c0217d80006089f45d0000ec801208020e7003358801c08000951dd99080a2101cf4008c08005a700b0748106080e5a3000a38801208000df029e4480da0871a190000508022080078d00b2a4803008499150003cc8002481b98003a515f1c007a080d4b100026080541612580064080349700297080020802ce100beb48078080004904694c801e080dc93000a0082142f8d88049a085da4000a080436901aa9080480800b0301c800804208000df9fbf4c80140800ab531eb14805298c790004a996c8c003c47e364000a01e5d0002608015970103b48016080043f08006b90059b901760802077001c0480340800a7b01719c814ad925100032,
  0x714f80019e01ee840042195140003a08005991b8e2c80ea45505800c6080080fdd6904801801e18c00800813a3f0000c4803a082cf80012080288101a04c80244147140044181fc40016080580d00583883bc080b915000190800a15ce94006803f18400e2058638004817bd280066a9b0fc001283f2c80024085b9bb0000c0801a08091d900140c80a60804ac5004ec08002080029507250c801014a2040068080349107c61c801e0b1f50002a080139d004cc4804c25191c00023365e0006c080167500f6b8807c0e325003b008009ef03f19083b80800133080020b07da0102480e25d0002401a6f8001c0b29b0003e15020c000c6da8f4004c081883b00090c800e135208004c0800b99033330801a0800773364484802209fe8800425f0ff4000e549748002209e35f300000c8032095de310000108028,
  0x2f184000c52473c004e0801aff0018d8807a09481db00001c808401d1c4000a026d48002c0804f3f0066e0801808007ed0c3dd080d807a540003413a9e8007a7e583400f008027af03772481b608008a501b2d8810c08012470012008024080009d1b727880ba08031ed00047481406c553401427d40c0027e0801c3300231480ac0807e2900db84801a0403880016028adc006208007090028d8804c0883be5000030803c05f29800260804c5700109c80122b2f28001681348c00120800f2500a7588134080005303b6b0801e085c2090000ec80280800a1f00246c803e0806989020918800408002ab009780802c52e668007c03795000e471c11801bc0859c5f00003080bc054728009c4a92400366080185500304c802e3693780038080091d00c7d8808e02181c003223843800820803c890133ec8042061aa0002a0800d1f01557c80e6,
  0x80011b017dcc808c0800ce30039448034080010f037c7480562672e0000c4a8e6801384f60a802fe08033d300126c802c092804001c122154001e08000a7016170802a080125f003b7c802a0e7af80042080094d04250481b01d3f04041605111800340800265012cf0800c0800409066948801a08cdd5300005c80520813333000780801408008db01227880040800223169a708036080026b21963c800eafda38006008095ad0011d8800c1bf350001c0801b25013ba88092283c34006c080018504244c81a2080064908008290024190378080123103aba8803e6e1464001208eaafd0000588016023eec0026814b50001808005fb018a40800a0210b4004e08004cd0429f0812008279050003f08002080028d012a34832e7984b00054080329f003eb880560525f400182a8f8400d2080017f00a478800c080015d0c84b0803c080e68f000fc8800c0802a1d014860801245868400a0,
  0x8001f301f8a080f40800ad908d46880d8080187d02bb78804a08000e503d06480420807ebb0002b0800a08000470800101518bbd00625fdc98008485277000a6070c740002080006d0416c0800c02af68007e080079d0097cc803a0800347047328804808005773a82e880180807b2b000228800e521eb4007008002510a31c480a20801a4d001d288228080026501636881800800d8b04159880a210e474002a5a9090003e0801ad703950c801e080130703a018806c1d6a40006008031d504b70082140805fe7028b188020cdb44800341fb63000b4080021d047718800e02357c00ac08016f7005d84808a087eee30000c080b6080009503037c801c664adc010a08e9dc1000058813c08196550000f080320800a8b0017848028080090759cf048032080221b00791880160800bcb26f01c821ed9241001843daf88004413ab0000640800167080036d00a3990062020ffc0016373ae80014080095f01a360800a,
  0x623b8002a080109d21ea84803c0804a450004a4805604f540000a188154000e08016151c4c30802e0800c95818514800e0801ee300134880300803e0903a04880360813b2500020c8006080220303a0c0801c080230307dbc8806e08000b3033664805a080285100bc0880346229b003fc0822ffd000348804808013df00c70884c20801fe1001dc4800808461cb000274808208003fb020bb0806e10b14c00108a471c000e01ded8000608004815043dc801802b88c0064080172701f794801a038560005e1f18d4001e05f868000c04bc30000808f600007e08038dd0004ac800608004550ff3e8800c080059310cb20806a0803e57001e6c8068294ecc0006080081502e5d080660806d0f0029cc8172083360500078080c20806b2700f1ac80580800119080013d047b75002a0800295016998800e0801ca3057f8c80a0080118305ad2c805002ec6403221044d8004e08009ef005cdc8176131f900048,
  0x31756800a23284c400980808ac7000afc822098e3bc0218080562f001ed4800a4b6300002c0750980016080013900d50c80680813381000a048090080011b080013d2ad3250004bf63940080846e4400720802113038d20832a08421f100019c8118084d83300033c805a0801bd10009488006167754003e0257200010080028d2ab640800c08049690254b8800204fdfc003408014d50a6bfc80963d6a1000320802441000e0c803011f624003408002a5c8d0b4801a5f947000645fce6800140802285092cc0803a091ca40006100001f08000676daac1006213b28c00a6080860900969080064c3464002451156c001e080006108000d30479a1006e0c29fc000a080066500627080b667081c016813993c034e080134501644883f496a41000660855439000144804e08063ef000528806c1942b0003619884c000802240c005e080003b080013965f5f90060,
  0x800d2102f688804e0801e490b319c80562729e000220800529004af4815633db900092080077909381480640809b95000294821008001d312bcdc8146080568d0075c880780804d8d0226b8802408001f7275420803c0800679394298805408000c5015bc0810e0e993c004c0801aab00254480120800043076248801408c58fd000040801633471c0002080217d0a7e108012094014d000014801208109990035088070039fa8005c166f1003780801085039440802808009591ab170802a08012d13136448060080c4eb00041480500800c2500e1ac80a00eb9a400020801a0500c788822e08017e9004594819208002330295b8803c08005c9003980801e08003cb035c148034080011503a6a4800c2debbc00060825ce1000078803008006ad04fb48802a058674000c08002d70080c480120800175010338800e03cb5c00583f084c002a081f6ed000d0880420800ceb00bff48030080f2b9002a24802a2c3df0000c0800e4b005aa88030,
  0x80540d0028bc802008002ef0210f480720800ac1d199e0800c0805827011be880be0941c401b6081af8d0007e08204185d7804b60800185071ebc8012047b680048080394101d8f88096080006715947480441d63240010084b08b0000e48008094ccc00300d84dc0018080132d04e9c4800608001c1051fb8801c022bc0003e080078d0d0fac804608225530007f88014094cf00096080055d00391c801e0800e950054388036080c9530015ec804e082c293000160800a03203400b0871ab4020e0800b7b354510813a080051b11c8348130080004f08000c105e6a500da080661d004da882ac16de7000241d28380030080b0cb000568800c080c0ef00677080b2093f99100002480b40803145000c3c800c080d4f50035ac802002057c0088080928700ec1c805608036b9006f70800a8917440092080035b1c784880760801445012bf4805408036af001bcc80120802b6900456081ec0810523003be8806e5263e40142,
  0x688580012080283d000ecc80160800515003318805408076b7000a208086cad9fc002208011fb078990800c080057701243880420800bb9264d8c81e808008ef32a2a482d40800ae72ce29c80020217e80018080a1530001e88082080e377006ccc80b63e1ae8000408d12910000908006080033599ec4c803c02f01c003608002b304eea0801808005d1042210803c08b72530000a8802c072160002e0856dd70002dc807a080005308000975568b1009008020b9000e9083fa71b1c4004e080006b080023b0a37a100320800b930037dc80cc034714002208006b995dde0801a0800f2907a054804208011ab0012e88028418098000e0800d130050e482bc0d7574018c081f7ab0004ec80680ffc2c006a08000c50800265012a99000208060bb0002fc8078069f5c00100800c9d01edec80140506d4008408005bf003994802a7bcc500010145ef00006030f54005408013190140c4802a0816997002d788008087c28009a,
  0x27746400e4080bc3b009d8c80e0939f7400d80d4c440070080974900b3c4820a04833000e608006ad02f284804801af0c004c08040b703a1c4803e082d2510001a0801c046b18002a8967e4000c361b9c00060801ec50d98f0800809e0e00004080009d01a9e880ce13cffc007e08045a301f0c0806401e468014608000d35579a481f608001bb36cc008014021b4800ca0800757001f8c801e75bce8008c08019930558108058084bbcf00024080246a2b28005a0803d0d012894809208018770c1d60804e0800829006e8480f0393814004e11cb780264080085dcdad4080d20801db307ba6c801c11d21c003c0800407010b6c801e03b010005c04bc9800160d12140006079a40001298b284000625b8d000322649dc00769ccb4000244259b800ba087db85000024801e026aa8003808d38803c0,
  0x134a2c002e01b168006808feb800cc0840ea30003a0804287979400840800a5745455c8054119d1c0090080a5df00551c8066039f80001c0800a490019988038020638001c2e9020001208015d72642c4800808005bf011084807eb67fd0018a08002a1009a8c806803211c00d0080260502826c811a080276b00a5a8805c080314b06ac00802208000ad0385d4801408f1d4100004480064715d801729a9be4016e0803119022d5880303d5b88003e080089f0071848048080092375dcdc808e08010511857c080420819f0300021c8014080064d0029a4828808006473c9b2482f80800e87008ae4801e0800257043218801a080cee70009948012ca43000006080049d1924b4808806d4dc000823d2d400dc082babd000414803008b22bf00003c8048065a84002008003b9a25d1c807c080f7eb001314806e080010100e96880ba08001afc827cc816808a6f2d00001c80280462540024,
  0x335c840052080ce15004518806008475bb000048809008031270005e8802655198c004808531b900004c802e022ad001f808038d50009c080081821d0004045d89000680ba32000ba02161401780adebc046e080033d0901e0801a3e5274003c080082301becc8012080130d008950803608007c300b54c8024cfd894001e0800d2b0017e0800c0601580022037e0c00721205a0006e037f94002a08096fd00bdb0800c0917107000038801204ad94001c080064d128d6c801a1753d8001813e718004c08000c5015c00800608010690fec0480f2081bd930004d0802ea7e164009208024af003c10810062df9000de0801af3004134824c084acbf00003c8120081ca530001bc808c49c40c00220800b89006d208044196e2800ae080991700056c806c08003f100617c800c02fda4001802bc2401088473640042080f0bb0049b880d2,
  0x841c6b000074806c0387c400d808020ef000f5c81a8080485902cc1c801208117ad000690807208036bb00066c804a089dbb90000688016c46ecc001e080b465000c30804a4ec5d40006bd30d000220802b330070a4845e74eb10006a065a0c0014080055d036b2c803608000610800241032a0940700801319001458801203ea54006c086c3d90001a4805a08030d702dac88020080204d0c498880300802903007be880b4080003b049b10800a0a6194002c084abd5000034801208013070d1fc0800a0803eef00672c801e08009a324de30800c01b618004408013690013d082ee080f42500181c81c008003f102565c84f402364400060dfd00003a08332a100053480423359b8000c0fd110003008043eb0025b0801a3c9be40018340bf4000ca76ad400d201c750000408175f90001088044314c200084042a880004081a2c9000810807e080395b002de480060ec838006e,
  0x80089f1f24f8800c237b40001a0803b5f001ebc802e3c71d000a4b46c680034080090706810080fe0808cad000a94810e09d4ff5000008812a0f7c2c0182083ad990004d0805441628800700d7b38028408001850e690082d00851ca10002e0800408001991a0718805a0a0efc00020801af303ba20800a2436840026080040fb990c08016033c24001a0f44200046080032b00e22c804e0ce9b800480806ae700fac8801e143b7400021543a80012083c421000064802807fa1c006c080e10100525c80b6082361500023080340f3be8034e080235300924c8158081ca5100048480162047b000140aa252b00000880240801003004e20800a049b9c005a081fc09000258803c08000130e91608032080b91b006ff4803a0807771001a28802aa2696c00080800f670066ec802e0800dc903b118801a4232a40070122bbc00a208004c701f2f080122288ac0020,
  0x80271700084c8044080268300ca1c800a99a54800140888100048081b037000c4080b27804ec01c4453be4004c08075b900243c80861813f00010080023b00b37082764e201c0054022dc4001a0803e0f010808800c080223100fd7080781a2ac002440800751b11098801e08000f101433481681e882c01020800d03072a68801a090f78d00001c80063835880018087f68d00005880821251fc003001d01c00440a0916500001480e808022e500087c801a05c638000c01dab0003008062830038f0800c1f95c800362e4194003a081f4800141e07100006bb8ca40024088f4550000f4805428a594000608024c50399f883c0082bc790007b880f608007f700fbcc81de175800021e13ea34006c040edc0010983a6c002c08baf9700002c80160800ce5110508801201debc000608b762f000048802408002e3054e70803c,
  0x81b01f000260800a100004f395fdc801865fdcc001208fc28000c08013490566a0807404c528000429da5000320805d9501888c869008019330b0bac800a4aa048002a0805c7d00221480060800305215ef88012052f5c000c08244c000ea0e3e0000a080a54003601ba20003e3a675400760cb898002408010f1007470805a5abb74005603d090000408000e309f078801808014330bea888074264a90007e72fa4c008e1fbc180024081e100006080035907f14c80780800025104ed4801a0800fa30028a0800a080049d0040ec80a4971f5400540805d67005f84800c0808fb300143c807c021564000e080279502a050801023c010007e08027d10160bc80d4054dfc00e40a2147f000014823e031c38024893c6b8001023a4680194020a500018710c60001c25fb480008080011b0281d88022,
  0x8033cb021c0480360804723001190806c0802d0701542880540801f0f07bad0801c080019108005bf00b1d90096080002908001330dd9f545100e67fc002a080838f000ca881d4081ad49000090801e080291101c40480720803cb5016650801208004c7616854801e161430003e1074a4001c0803eb900774c80020849c1f0002688084080083f0036508024080014b080027707d07900480806f110016d8801008000970218e880423682d4001a08004a301cc0080ac08042dd0009a880600377e8001a8253bc0022080e17f0009f0805044db50002a080283f005924801e080358d0006408096060cd40012080024b00c4d080180802d4304fdc08024080018d03db98806602ce8401bc0801ae3002f548276d7fe7802f408016eb003f20810e03f82c001c08047890008648024080021d13e6e480300a296c0012080040917afc080c00d524000080800241113f50801c08016d3000a38800e0e8cb4000a040d880006080170f0015b4806e,
  0x8001b122fad08078051a800014080bf33000f98800a08004c1005634804a093370001608069e3000b04805c345e8400941da89401e8080025906d92482e60800f5927e2c8820626b1d400461ea170001e0c2bec001a04ff000040080018d033a80801a0802897000a5480c408001610800233013ac50002089237700004080240302f800a621a0a4003c08086c3003b648030081479d001854812e080024b02a578805a044d4400040805a0d01a7b4802003a9e4004802f4dc00422891f800ca5bb864006c0f0f24009808003b910221480e8081833d0024248336080048b171930804408014d5000b98801008017950046f8801e26f154005c1d4124001c0803f590104f48074106e8c015a0808ac70079e080780802507000870809e08041f9000f2c8018198a9c00d29289a000d2020984001220c948004601e92400e40302c40014,
  0xc9fae4002425eed40018080008301c384801608002ab8fee90814a14123400500800b8d02fd148058083069d0009548036ae23a0003204f5d4004e021b60001c0f7368028402e5a002d6d6e79c021c086a02100002c82be080024b041f00801c08008210179288036080025f0101c4801e0804eb5000420803c24cbe8000c02c6100014080615b0039988004054de000420800cbb001e5480080800dff35d2bc800a02bab8001208001993ab90c8036080061700889880060e991c00321d3d28006608033fd001e348066cc5da000762fd63c0206080016f08002a501f929026a06844c0034080a5430062348032046f7802568fa5f400fe080019108002410522e1004e0804e950027c4807201b6e0016660be5c005c163c34003008007550064e4801608016090065108036080a70f00015c807e0801d8916e5588024768ea0000cd99308000c,
  0x33ba4000402616c005a0337f80066080031dccd7f480380800083080025f1ec5bd007c038514002409143d700003c8054086fc65000024804a0838281000440800a0801f0102ae948104080c9b500067481320f5d400270105f200150080099b00c2c081f049b7e0000e08010e700106c8006347d08000c01f7e0002808001c10ac050802018c530004c0800265046668809e081e8a50000c4808e08005bf09f060815208064ab01028c80220d6c38002408002e300ec708014080c8950001a8800408013bb019ec0801a1243fc001608001bb039c60806608005c97bab0c80f008058ff00446480846881640324622b9c02fa0800e9505ea10800c080051b01963880260371a4003a12e568000e08293400060802ff5004c7080100800f95269eb0807408008330022d880480800de52abd88802a076d14002408005152e906480961b323000720802195020f2480540defdc0078,
  0x8000fb080028107ba21000c080019957c6a8800603dee40042485b0800320d579c01fe163fe8019608016a9002db4800c081d23f000a2c805acc02a0003c080076d57ec28804808000e9020ad8802c08010f105908082260807c930011048192080276d019050811008f99000a00860a6f00003080080803aeb0111208054080c5a7000248802404439000043761b80008171a18006a327324007e0807b8b00f73880920e7f2c00840c8254000a08009ef04ca8880b613e1fc009a870fd8000c49b6f00014500a28001e23268400c0c99a34008a080001f5be11880760858fd300006c82b408df6c7000014838e0803e290152e880682e18b800dc080103d1180e080145a8bb80046080065302b9a480180a49040050084bc7d0001b48006080f5b1000bb0806a08013eb00119480080bae9c0022080222b1043b880da096f1400b44adc4c006c,
  0x818fb900082080cc0295e8022c08085f9000690819806e580000e08e27c004208003476734e080660814ea300260c801e20e6a800280232f8003c0800c31151cb0800e05d26c000608020770015b88054255dc000828f3ed400860802b9900733080c008002a100aff0813e080016708002410360f502200269dc000209f026d000010803c16cd68004c8b63200012214434002a07f698006c427bf000200761b0003a0800463020d0c8042080534b000b28804a087ee890000a4804208000e9c59b4080180800727017a10800a08003293535ec80660806673000c308020080c7bd00085080a0093630001419ed780918043b98006c080029300c380801608001fd3c7a1c8036080074516117880382a24e800180903e3b000038801813368800402a5c58006008078950113b8800c956640000c5b2708004e080139f067584803e08076b50008908058,
  0x8007f73e26d480061b0f78004203f1ec002a0800065080026523ef21006c08004eb040c68801e080021d0078b4800c0a7b740020090937b000034805e0801c8d000a98806e08029050013cc805208000a723c6e880480800c0b10c1e880d208001850800281040d3500f008008690020c4804808008db461afc8062153070008a6303bc00ee0867997000060805c01c8b8001e47c0d4001608086a7003e40805008002f902af20800c08d6667000038800408001b1269700802a08000650800233024c85002608002dd69b6e0803442d8a80062026dd400d2080060d005c90840c080429d056c5881bc38dc00027001e06000f00846f3f0000c08020080045d01fd00803608153430001948022405b1000124b1dc400124bf4c8005008006cd023888804208003e5dc267480184ff1bc0052080d99f0002d0804486c1b8001008029e3006ca8801a0800259074824801e088c20f000028802a01a18c006c0800b150020448096,
  0x5e22400a80a39bc003e08003df91c358801604ded4001408012af0024bc809ab5d580000e08001e708008050077cd0042080032b8cf420803cb01ba8000c091067d0000508070088a7000a80203a0001808435fb0003308044080037101ea58805aabf7b4000a18a8600008080150b0023f0801207a3ec000a08003d70268c8800603435c00543fa194001a0dcb7000e40800ec302d4488222868dcc00420802239028ee08054081f5890001e885dc0801a2121ed8080a2046744002209e2f800060859de30002948078033cfc002c034b2c0082080ba070004e0801e30774c0030080509f006f848012080a3730010e0804e0800a6158fbe480205abb6c000a287fd000aa58799c00768c8d10000c6ae5280018d1c5f8002c0800551007af0802a02a01c00ca08000ad03235880740800f31038ec0802a09932c0094,
  0x800be900f15080a4080f78001e0800cb303e624801e06ff10000c111278007008554e10001c8800253aa040018084d5b5000134804c080013708001af01c195003208319cd000428801e080cc1d0002248094d9debc004208002c5058da08168d9e5d00702170de4005a025f38003008001af080040f021319000201a8ac00282ac69c00020806a670221e0809c06f24800160dc50c00025ddbe8002408f3e05000050810e026ee40022081da07000990800808003a1057d40801208096310042a4800c3ea004006c0801e2f00148c801e0802c410473b080120e762c001e123eb0001608122710001a480c20808af1000520804c080027700f5288122080006bd6f54c802808001331b62dc808604005804180801931001f98806008023ad033bb882e808003cb005bc8805004776800480814137000308802e080303701854c8018094494700000c80421ae848001e0802fdb003ffc800c,
  0x80154300c0fc809c08000532f9d8480440727e4000c090104b00002c809408089cf004194801e2b3140001408008c32a39e8801608000b5086eec80ce0be190001c05ebd80758080e0e3000158806008042c5000b48804c08000498c9f10803c919e48001e080571f000ce48044022c9c0028034974000608000c157919880240c23d0006608001f3039b9480080816d2f000ba4801e08013af02faf881120802d9d01700480120d6b30002408000c7080024b1409b9007226ab64003c08014d5055b0c80060800c610130e0800c71d4c8000e0800f6b0066ec801c08001cf7d9e8c801a8f2d80001e0800a7b002e0c800c01de0c0016776d000096080070907221c815c0260ac00c23429f804a41c4e10020e08010e740371c80720807dfb000510800c08045e3000eb8800808000e508000ef44910900100800517009798801823b2d8003c0800f5900222080744d44d8005a08002e716a4bc806a,
  0x80521f00316480183f18ec00a0080169f01125c801e0845059000498800c023730000208009fd66a2d4801e358150006a080018d022d0481b20802c170014f8803008001991906b88028080004f18f49880020924ac0028027d8c003e080034700f08880220a4a3c002008033a3001414805806e5bc000e080037301fca8802408000f12887c0804c0abdf8003c0800df30299d0801808008ef00360080bac6738c009c53d9b40158091b54700004c81080ecf5c0354a38e14045008063d900605c80366ce96000161adccc0054080b3c500042c80e49c3d8c000217504000285222700012086b1f10000548030080050b003d2c80120802ab9000c188006884de4001825bc6c0014080025704f49c80348034b4002c080085100e3a4801808004b100c86c8046073998004802dbb8004408b47630000b08006082cd9d00025481da080005308000a70cabd1000a,
  0x874d4013a0800329178700809c08a6ed900008880640801499025b0080500396a0009c0449a8004608005db03eb5c8002844558015a0804d330007d480a4ab07c4024c08003d704298c832487263c00540800ce344f72c8070081edfd000b0480440803c350010948004097eafb00000c80120800f4f19b1808018024510001408001b71e45688064080092f009ae0800604be4c003008150f7000114803c6b4564001e0801a7d024840806e081bec90003bc8082080228500ed608024069738006205aecc013e0805921013fd8801c5aab6000246d7d7800b4080050b053af0800e082f55100004c801603ec8800081a4d18017802818800ce080230b07dc448028080062b7f32e480180808bdb00084c80740de134003a056670005c080406d009038803008067370042c8802a4c6db400580858e5f00015c809c0807d090037a48158089528d0000ec80f40925bb10000248458,
  0x809cbf000ce4812e279ab8003c080089f042800800a080475100165c8012345558006e080316101912c804e080023b080026900917100be0237fc020a1f3ec001d608021c100233c81de08000bf0371588092080110b001564808a1f1f200016085a0400440801d7b02f98c80760808bff00168080121dab0400140a946c002a0802a6500212080640800f5b005898805408020a1006cf080900800ab50019b0824ec686b40006376c1800220801bef00c00c801a0a79b0006a0801e950057e48170081b5e100013481786da16c0224086a6c300013480ca08601310001b080380801393010040800a080014b080018d01683d002610a9600004080004322cb78825802cbf800de0804919040a1c801208006fb0c74588056080045502a6a4800604ea3000400801549131df080140fb90801120808ab3005fac80505189e400fa080010d0282f08014080029500da6880600828e6100005880280802e07000c788042,
  0x801e3d0008d08024596658003608001c11f6e0c830008000a716416c82a007f67400440800e6b03b704801e0811087000488802a04880c001001ccd4002a0801021001d108084080024b08002d701c609001406b3800052084951d00039c8014093df6f000034801ccb14a400060800ad90132f0808c08a32800841fc9d0005a080151100922c801e08007b50042e080120800cf11e09ac80cc19801400840801d8901654c809c080118100607c804e0807e9d000478804c08004cd1143908006080017f00fb7c8008053e640070080046900dee4802a10ff20054607cdac035a08000670e4de0c014080f8650003e8803408026b30014d0805c0b45d80006080006b0290a4800a11bcc8002c08008273a736080900808b0d0009408006080079d00cc2c800608009fd0ef218803608000bf03457c804610b810000e067b1c000608c2a17000088802208019a304ebdc800c6341c400d48a04dc0058,
  0x800db705fd7080300815c0d00013080340800713032208804ed7cc6400fc0801b2f0a28dc808608022310014d88006119b1c003c080946700094c80180433040046082358500064880240477c000e608ff12d0000148342797ab0007c2dca68025405bfd0009a02a294001406583c001e049c480034080bc33000690800c48c16800200c68f800100e1708004e0235d4007815c6cc00b608003b901fea0800a1b3a8c0212080051b21522882027c3a6400620806ae70003a0801c04945800325eccfc006c0804c73041f5c841eacf890001a0800d81001a84800a0800133078d08805c0c26f0005e0800b9908d6fc80e03e78a4004008001850097d480200804d8303c68c80123983b0000c081bfb9000098802e0266c4004407807c00780806b5900022c800c1109a400160622e0000808005110c7f108070,
  0xadb68c008a080035b0091808050080031d067be0805a088ab1b00009480061a5c600024061aa800122d49c4008242d9b000f208b800f000014803408002570094a481160800617173d8882b608110f50002ac82361f6ee001c23065740072080044f578f988010082a991000078801e029d9c004e080011b6ea900801a08001c900fa9c800603b24000300ac8e0006a080b3030065ac8014080661d0035cc80ee1acc58007a0800137016f0480405e005c001a08013d9006e60804039d0e0003608046250018cc80020800d2d7ca5d0800a0a9af8500000c80a4080303700c8fc8022080094d0be530806c066558000e3b2244007e1ec7600036052ff4003a5d8e800218045710007c08002592cd4f883e40861787000210802a1502ac00a40800259028e64809601dfc8009408009070759608042066edc0014084b65b000034808872b55c001a,
  0x973258004e0801d2101ed3480d609b7c0000e06318400288cc64c0056080da3f0014488088080355105ed5882d80801669007708820a03253c028e0724b801fe032fa40040ae9f54004821c12c003c08003fd07a79c8036083b30f0000d880082384980012080042d00d80480220802d65011a908006080078bcbbf74805a033bd0003e0804c0d00121c802a1180c00058083010000c085c651000048802c09602000100806fd30003008042080d9a900021c803608004a32ce8f08038080aca9002120800a0803173032c94801809b27400440802f410080bc80760800a1f16b5e8808a080049300a4ac816a026200002808001910800259027c9100decebd4c044a0ced60011a08b9bc008408016d302a45c81262362c8001408000a71bf0108006080093505f6d4800441ca54001a08018d1023a388024080481300032080360804c9300052c8006080db3b007328800a,
  0x8042cb04b4b080f008032770024908066d5db0c00f208003cb007c4081cc0800139032b0880a8080c97d0065888020080201b000dd882ce01be1c002611f35000c00804d33006910806a732804016a0573c8001c080153d000f3080d408001d3ca74e880160800139080075100cdbd00800800503005bcc80361c13b0002e08003d7176574800c5aa3bc00aa0366f80052080c8b7002994801e082f5450000d8801a080286100161c80460613c8000e08055970015ec802e08000591ebe50802a08017f512126c800c0a7700700000c80448dccf400be0800fa7581340878208035090011d480dc15fbf4000606b32800180801c130371e880087320e8005808004270052f8801202b01400d20f27c00006080149f0c324c800608005bf09ee08800e0800e3b08207c802e0ece50000808055630041e0802a48f4cc001c2b692c002c080abdd0007cc801e0800ad91e3e00803a0824b1b0010a48002,
  0x4bde20007e52f1b400a00804b0d0006fc808099b48c01d404dd8c01380b353c049e08003350889708088080003b0a4880803608003f108004e100d1ad00180800cfb4045bc80140323e400340aa1540036098c8d500001880329b62cc004608004c11646e8804e080712100777c80440b87cc002a08013af15bc80800603c2fc0048080125f00170c800a1cf110003c08004a30413e8803610b234000e0801597023650800a088776100002480a20803c43038838806c08025970022e0812208316e70000ec804c0801f0101ed44805a0800e57072870808008267ef0004f081c05f57d0015e14a0dc057c39e5c40012549968004e08005a7002e7c8004327bc4006866887c00041a964c007e03d5c0001e08001070aea1480240800e2705b8e4801e08003df01b780800603e01c00080821d4b00023c802e080fe1d000558800ed4a70c00180acc340076,
  0x80970d000258806626360402181cd5c40286080368b004230815808b484100004080d8080194501943080120805413000a34801c0801e250564b4805c0801dc507c78c804852c3dc036608008511a0aa080042e04b800021c1ccc001605c3e8000c0acdd00024080094d008598800e0f03f400283befbc00180800a9303e67c801808136f100027c808c0806971009e6c8048514004017a080689f00656081cc08000e33a681880e60803b450021ec809408002937643dc80180c8e5c004a8a6fd000460801eef00f144835c08080770002fc804008206470000e4804208997cf00001880200802bfd001b08802a0422cc00b208077e900b310805a0800dd30075e4803c0802db3004a4c800208005170072e0806a187014006608002bd0d1c408018022d1000860990ec003408058030165e480540b724c001e38fd7800b0080029500c0f8805a08016b52881c480b40531c4004e,
  0xa8e55800843fa49000ee08009eb007c74814c05d4dc004c09c1d402c6361b28013c7737c00144089d68b000018818008011a70162188024080150b01c0508002080008308002dd082425001208119ed0000e8802a02eaa400160cb32800120d32fc006e072e9800180802ff9004468809a080017532ac9c802c08017bf003cac80120463e800960948cc1000014805a03ef08002a0c2ffc002808092f3000414800c0801faf0093fc80e409d20c0008028f640078505b7c0018084a7410000ac839633ef38002408003df080065b003be101440800305390c98808a0809ba7004c5481fe0800071080007f04161900d21990c4005e72124800080803173001f48802e08030ef0087cc802a080016fb9ce68809608003e5127d34802a08897430000a880063e4abc00060a85100062080327b007d54802e08043af000b1080860f4d2c000a0802231129690804e58d16c001e,
  0x80b0b10040e4817808063c1010734802008a042d00001c801c0812f8f001be480f0080058109720c80803ce1340040403efc0008019e4c00ac10e174000608013bb0027f0804a0800d030aa984801608028130392d082f4080007f08000f10a02a90084051ba0004208ac77b000084805c0524a40058080314b0097448122490670007e2387ec012c0358ac01080bd4b400220820cd10001c8802408000a308000fb463801000201fa2c0040bbca04009001be94007203e5c8019a3d7d8c00f64d2cd800ac044700009808000a3080018d183231006c0313a801c0153a080006080843b0003b480b408082610002c4806c0803229016d04804e031830004a0835c03000224801c07b54c00120803605000d20801241f43c006809192d5000044803c191e7c001206a9f000301e91700016080118d165d14808a0800097190ad0805008850ff0000b080fc,
  0x8c7aad00002082a650b7fc0034026184000c0433a4001242273000060804c07038e5c802a05efb00062080048b19f62480160234600020080092f0050e08028a80d5000080803653001040801806d1b0007c1e586800d4080100f0099708096080c41f004fc4801c68b68c0018ad2fd4008a0800371012c78806c080042d04f050802008278b1000550801e080035f18946c8030080c09b00296c8028033a740066254748003c080160904bf00803232080c0022087b419000108803c080178d06ace080360d9a4c007408502150000ec8060695e9c0018a93b2c02e2081fcdb00009880dc08001fd93cde0824208004430217dc80400801837006954801842924c0032080040f14e3b880163b0b8c002c0801877001bac80ba081429f000190822e0757fc00402eaf64001e0805b010116588024304bf0000c0800c770aaf288008080018d0092d8807e,
  0xc22520004c05d318002008066b5001d68801e080036d0411bc80963394a0002e08023f90654548038038ac400060db268002299126c0018272e44000209f010018a25fefc00e40833bdb00033c80240802d89000ccc803e080050b078410803c08000ef43de88804608005bf36c84c804e6647d001c2080bb5b00069c8600c2b6bc0026080152b00f400801c0806cf500340880080a0598002e08012b900ba9c800e082cc000060c2dd4003a080065300a74080080800607b0f9f0800c061ca8004c08139c900060080365490b4001a083420001e043f8400ae0836c6b000068802a080c56b0017a48088083d8c50003fc80fe08259d30001a8811e080038f408a44805c080637701972c8006283fa80034080158f075300802608013af042634822208004550036d0800a03024c004e09dec00044276c58008e0800a67001764803c0801a2d007eb48302,
  0x80438d003dec8008087913b00002c801c080019904b12c802008002a1030c74801c08000b3080010f090895001295e6980018023568006005f478000e025ba400060800097080010101c011003c08018a70082b8804c0801b25016860806c08282a10001988098022a98000408d03000c822598000220c1a6400122fb8180720145f98001808009250098e8805402610000622c14c4001e0800b5d19be0080280800c07015bd080e4080f30b0003d88006080024111d1d480320802ea50ab718804208036e30083cc806408007510c07ec80200bc3d400300801bc500678480846ad9a40006066988005a0d81c4004823c4a4002a2c4fe000ee0935c2900003c801408024c5011044808e6e16c000d2080071f00c504805c146b6404e606314800de0800a7b0034e4800c080bb9d000ee4804609da93b00001880300800035080044310240900489d3e18004e07cbb40086,
  0x62a4c8001a08004bd04b9ec801e080470f001658801208010b10015dc805e067e7800da0806d3f00060480460800e0900bb0884da0afee4003208650ab00013081ea08006b9052adc807e0804be500f9c0800606be5c00320803341032e70804e0800cc70038e4808a08009490019a080ca086af1f00009c806ecb26f0001c0800be90b92f8806c2707200048033810002c043718000a080040901824c800e0801c3d028328802a113924000a049f20004408000ef0b580880ae0414bc002a0a472800120800aa9561b8c804808981df0000d48024080033505ad34807614a30000380985ff9000010804e22d0b400240895275000074802808002f5af2cfc803801a13400c4084e7c03560f909804ae04d6f400200595dc00280801bf700e2ec8044080655f011d7c806a08671e90000308014081dc5d0000e8811e164f6400ce0822c1500041080043a5b28001e,
  0x4ee98002408046c90015d08024080009d54e1c8812a0804121000d2c802a1c4040002408032f30143e880320800071025634800c02b02400a808080210003ac807008005990af7ac803e08000a70800125372f1101fc0801d39102ca8810a1019fc05140532d40014080683b00022c80189f55e40016042528002608023090006bc8034080059f0072e48012080004f080010d05dcc100380801d3f001a5080e8080169f08b3808018241410000625adb400c802b7b400040801f0d001c8c8026080146f11f7a080a004eae0002408001b1088cf88002155aa4001e08000e94eb1c8803c080116900c26080a0080013d0f726082f608017092457bc80cc082ad9f000094843e228f20008411a05800185230b8000a2c6cc40036036f78001e08394fd00015c802cda7194001c23e86c002a0801d3502bed8806c080c2ff00195080a808039a70199e080840800265579018808607fccc000a,
  0x80546d0006a880140800043080008308668100be066dbc000e0801f39003388869c080016744eb708118080240b007f8080081484f000880412200012080121d003b1c802602b9d0000a35cab40030080035b013cbc8018147084001e080016100eaf0801e0c0804002055f7d4001808006c501fc9481063d38a80110086bb800a663105c001e0800f5303609080540800097080022d144e89002a8867040044c7b56c00100803bf500e9c48014148f9400160800f17002b9880542612100036cebfec0056080b2d3000568803adbf39c0066217128056408201970005108038080075100b1808054081144900027880280689b8010476a080001c2f3ce800123c639c002607cd78000608e60400360804d8d03ca60804808051f7002ad080de088035700001c80ca081b1c3000d808006080069d002cc480120315f000028a5e6c002a,
  0x3a23c00200a4e6c02ee08d3200154bfaca80012092c5b700003c802a02e380001a0828a4000608025810b26c080461620fc00420800eef0a50f0800e0802113003c5c801c01cd34004e0800061080025111f1c1002a0827c9b0002f48006080136d238aa08036083aebf0004bc80422d05100042209ea4004e080069d015330801a3fb35c00521f42f8003608009d900315c8054080b5ab00093c806677bb18006c877140001401c6e8005ecbe91402d6080c94100051082b40d3dd800400800067024c188008080065300f0e8802a0800565150e84806a0800151011a3081ca080103d00214c80782ee4340022080a7b90009788026057fbc000a091ed8004e0d541400240809dc300162c80320802a25006be0811264deec0018d88f94000c087ae7f000054802c080069d0032fc80100471cc00440348f400420800313004870c0c4,
  0x86c1910000c080d2263bec0014080033b0291ec8046903e2800142018c00004227f28006e084159d000584802a080273700ed08808e0802e570330b480380801459000de4803c084d1350003f4802a08001a5047590800a0e0de400140804b31037e74803008311930003748046080d2a7000a988110a4972800a2080446f000644829a1e55100022080428500048c8024080dcd5000e64800c07056c002662c080001e0805449000aac804608023c50551888122044fbc0156080067f005bb8800c080276d080b90804208002d7008c74807e0800355014650802202cdcc02be0bb530000c169ea800080818e830001b8801202555c000c08002690392ec800a080021d080023b0804a9004808011690014b8800c020430010a08014e728678480a20800a81002e58812c08046c700aa6081b6a3f87c0192b4bf30005a025804005808009a9001c5c80540bf6ac000e080279b0106788016,
  0x7313ec00900800167068bf480540800af340ee0c8006913ab0002e02d5dc00c806002c000408149e10004d48038083846b0000dc802a080a18d0001e88034080070901d490824ebcd26c00040800a6f0125c4806610176000142bf40800de080114703b5b4801ede11c0000c080013300c278801c08030590899108038081f1270007008028094df2b000030800c080008b08003fd02d709000ea4774c001e17c5c00036ac9c54003c0f7ba400840800607006a04837e969f58008a080326b003434809c44af1c006a3353280036080080f175af4801e658050000210000490916f4801c08000ef02ebcc8042080630d0041d080540814f45000108803e0800be915b8dc800c0edf7400a008279ef00032480b6435038031c080152b1e8d90806e0800b8d9a8ecc8052082c7f5000150800c01d59800060800fa30c37bc803008509530000e48084aaa21c021e829fb80214,
  0x8044c9036ad080640804325000378801e08d66330000248068080756b00020c80720dcfa80070080416500bda88006082657b000294800e08001af06331080d618adac000ed00fb8006a080031d113754807a0a2b200126082d81d0000c4817a08075e50183a080580f159002d20800335006d6c8178080029501e27c8056080d4e70009d0817a05903c0120827b0c0016080019937533080661f0d04003245fee000100800dfd365880801e080058f01d7cc8020628ab4001635eed8005619b0a4003a22d118002a0d0e6c003e7ce718005864e948000c080060d01a460801e08001f700a464808406846c012608001eb0d9fb08074080aef500681880240801aad000be080344f771800920dc78c004c0802a01035d6c804408024b50bb0cc802a08029830026e08076080015d430adc81681952ac01347c3d8c00641944fc02e2080022301a19080b6,
  0x2e7300094090048002a0806c590163d4803808016f900be3c80e808331cd000324801a08002e7018a40803c13b81800420c4904003a0800c4101eb1080200257f0010803b8000052de11c4001201c5a800202c15780040080b86700145880369de96c003808016ed060e7480040a4529f00000c80546c81b4006205a0c8002a0800bdd00a2148078d4736405440b285401440301bc001e08ac4b1000018803008000fb010d28802a080483100465c8030080011904fb9c8050080d085007784804c0804d270095dc801a0800e1d006998809a0800aa9032544802408007eb3670d481c8080002ba27efc8048080148d05403c800806daec00181dc8b4000a284a7800c808001a500c8688006041ce4006411ced400448cdc04007e08b82fb00004081c803e530005e8ae85c008c01d564003ca9cc7c004c07d76c000e,
  0x8002ab151efc8002066c10002a08375df00018480480392b4000408003b300849c801487d0c4003429679c003e0803bcb004798815c080001d282d00864e03052c000601cef8003c080016108002a5026a21002a372244000a0800c5f03bd18802408004d55abb50804808022ed008ca0802608f284002e14d52800124aa1a4000c0805957026d8480e00801d9902c134808e0b41e0000c080fe03000108801e01c38c0008081f46f000c9480340801aad002604800210d2f0001c080021d25bc188066035b44010e0a2150008608003d73a585c80b4d143dc002801c7ac00061ab560007407f828000411469000120992c4004208000e9028698805403e9a000140acac8003a080663100dc148300085ad1f0000cc824021d5b40092080030105df208022081c46300023481be08009a91bb3e0800c4e58e800060b921710000048006,
  0x7145e0038e13866c000801b9f40048b5f36c005808005091c14fc800e147038001c5089e000240802cdb001488800c0fa8c0001e080435701e99c801e1343b800960814b7b0030fc80aa0800397006838808208027ef01dc04805408049450023ac800e86da00006627b01400d60800133215d48807e08189d70000b4800209c938003a04a8bc00b605cdf800060870e1900011c802a240838004e080049365cedc816839bddc001004eaa400060800f0745759080780b694002dc080010d0800407011fb9039808062270008a8805a08662f90000448030080065b08006850049350046371ec80126638bec007208008db025ba8800c080006b08000c10cbbb140081d94a0002a01c6c400760804d65012d20805a1070640002cd6108000c098a29b00001080100511b000680800641002b608030080669b000c808034080329f01f3f8802004d4880112,
  0x3c2484005608014e300b30085640800e5d0c2f98821401d1f000667bea540042080232905ed408020080227507e68081060801999011694801226e170001e08020a100e2a48020080277f015ee4804275605000180854e0003a08000e906f05480680e2da4000a8b65d8001a2e589c001608026c30006a8800608000c102ab4c803e0800d6908dfe08058080008bcb86508072093702100000c801e080033700d470805c04b03800e2080011903bfc4832a080083306fcc083d238649c01920802db500bec880320800b6f30cf8c80701afea4003c08018b30de1bc80320af1df100000880100b1b88000e08002ef01b05c805a18dd18006002aa18000c064eb0003c0868cab0000c8803408c45dd00003080200801f5102191080220e6f4c002c085cacd00016c800a1ac4c0000808000594a353080b402807800fc0800cf117173081e00803fd3002330822e08005ad01336c802a,
  0x8002e7018808802a08881cf00002c80424bcaa0000408008533e03b8805c82b8e001fc250a2801503c451803306eaf4800620ad4f400340800b29045c9c801e080075107c440800e0804c010018f48054080f7310001948024074cb400400271740042b83f500018080044f01d280809e083ab250002bc80c00806a690010ac80be0800313013cc880c003c2b8005a5cdc84008a861300001a080040730a0c480480806217003fac803a0a4a18002453b680006e081cf990007cc807210904002f80800dbd11ca908290573110002808004cd0031e08072080007f047a3c80320803d2d0005f88018080080554c6e880a2036a04003004f61c006a0800b573ada30801808003a90138c0801208013bb210cb480260edaf00016080399101db1480020802911001ee0800a0e5674002031720400280359f400180879e7f000054803c080b61b0005ac8054,
  0x80737f00a11c802a080110b2d1ab8803c080014b101d00803008003050176a0807e0617f401b609feb80116021b9c020803393c037801d6ac0132080dc85001128802c081cbaf0014b08018281320001c08000a30ef35880860840ad700014c80182b21ac000c0a1a8fb00001480460818580054085541b000060801408029d5002e88801c0800d1f3e8b0080060800b03003b9480320801a2d0055708018080401b0020e08016080801d0169ec801a03b60000e4080045544fe48801e80071c016e0800cbb4df2a0808808000fb086b508098080037705216080b409ad380484081716d001cb082ae24fb74014e080051125bbb8802aad3c3400260803e870022588070bbd02801080803b39061db8800ea9894c0064025cbc00020800199037000801608002836d8d5c8026030638006ca45a3000040801aff0068e880320e104c00420250c000660809e95002b34801e,
  0x50e44005008004cd0eb184802207e9a801f401e56000242ba70800109c86e8008c0801aa711d3e08010080010d0b1300803601a13c00080805e0d0002b4803407e114000e0800301025400801e0800a9f00b5b48052082b5c10009608036080d3a5001164801e080ae05000288803c0e5e00006ec034940072080d4ab005d408018980510000a25bbdc00200803e1d000bd4804205a2f806887133b800ce8d6ebc00420b34949000008802402bac0004008001072559c0801e0419040012080431f019fe08002c466940028080028717a6848018b4acd4001a1466d800540801fff00ef808006083381100043c804e08077e9002fc880300e7c98005e0e094c001e03c180004a08043f10093f4804008037450008dc80120800a6f0128b8800829d69800820809de7000354800c080156b0164048066080a9c10001b08002130cac0040,
  0x8018ad0127a08034095f637000018800808018c700ab68802a080024b0327048006088778008e08113ad00434480180879b7d000024800e0800bfb00926080062085a4007c0807d3f00207c80a40803cdd047384802a037480000608053f300eaec802808030c70053ac801e08000f18946a8803608011fb00e9f4802c1550140018510dfc001008f40f7000054803e06fc9800dc23cb2000c611eddc0194080cbd700459483f4082e7a10004d4805a081c8c5000450813a05b81c01ba089da51000078802a0db6fc000608054fd0248e8801e85cac40020174ecc005e080002f0b6eb080060802287001af4804a08015652001508018020200002446c3e8003c0704c000ae08011c542724c80480800dd52b39dc8070080004708003cb0414b5004412742400ac01bedc00264be30800360cdd2c000a08024f50572b8808c1f9bd0021c38c7f8026808001a51173a8831e,
  0x13f7e4001e08003f5092938806408019ab00231080860b0f14001e083f78000c080064900faf080cc0dbe6800ae0206a401a4298294006a08013bb1afbe080140801ac9000ec880040d6ad000960801087028e54800e01a18800100c3a6800d809ae1dd00001880a42535b0033aa416e4001a08000c130ec38801610af940104080011508004ff00d67d007e0802abb0d3bc88156027934002a12bab8001c080033b19d3408054b33cb8000606246c000c0809da50055bc804e0fc648000e0818ad90007dc807608211b100009080429fb484002a08005c9005e38808608005d518b42c802e6cc0f0005a03a7dc001e0805cdd0045608032479d5c000c1aff0c008a08003e50057d080340811cb30012788066080226708cf04830c0838de90000e4843e0800053080023b316399006808030d10007e8808a02d64c004202c3200024080139300c128809c,
  0x313d0003c080187d000a788082080148d008b7480540800e59005e2c8006080009709420080140c24e800480831e17000188803005a39800780b213800820800cc7007ecc81c2080017500d4d081bc0801a2d001ea880120800e3b13bf5480060a180800326f06ec000408011a70087cc817c0ce2ea90000048426031b58002208016eb0e8cd480b60806fcb00179880a20800f2500180480165adc980018080229f000dc88054080293f001ce080060ae474006e132bc8016e10abdc013208016c3001018803008cc82d000058802e080cde7005ed48026082f78b0002b080160738cc005a080085900ecd080060375b400663cb2c8006c080009505d2a08018080028701fa7080c6080071f327894801a0800407191a1080ac080010d01024883de08023f90750e481560ebb30003e0bd2d150000048004199314000e01ac500076081b65500012c803e08560ed00033880100805d4f001ed8801a,
  0x33e64004804f9a400da08004bd016b9881b60804e2b00da9c8174091b0e500001480280807c1900029480020eb940002a3d063c001008141d900030c802a0800199014298802408000a3016650803c0801a89015b88801e0800407010014810e08002dd0154e08024087f15100004880ea0803e0903d764802a28947000f241782c0016254e2000a808004d500c750811a6c2b740116081c3610000d0806a080d68500087c80380803fad01ec7c8076080325d00048080440398c800305bf46800160800c95004efc856608016390129e080060800335007564802e06e59800240800a9382d43080680367a00010080008b0e9700805c0a71b8002a0e075c003a08004bd01ae80801a080016700a8a4807e0800b2300acf0816c1fc1b80236080025f00d0e4809a0801b3b0028f8800616ad9c003c02df54001401f55c002414dd54001e0802573084aa88016025fec0026,
  0x805b3d0002ec800a0800aed001458807a080016f92d74c8004080007108001a3046c5d000e1b4300004c021a68000c0802285004fb0800e25b97401c869d26405b20820c0011a323444000a3d6698001e0801c8b0191f4806e61b8e000fa42507c0014087c940048083ee190005ec80526341d00012061014005a20a5e8001a08059f301733c803417532c0030080a7150029c4803608000ef08001b112e6110032543394001c080143b000ce4800e239818009ace54340024461cdc0024b8e1ec002a08041770004808050716720003c0802d07048c08809408000890675c0802a0800c31012d8c80960f15c000f66adeec00c20d24f00336080a7b1006e2c8120b7c964001208002a112ea8080ca080132d01385480500801f9d05e684801c0803023030d2c801209b010000c16780800122fada40042068c100042,
  0x8000610c8edc800a0801b83004b188068088e1b3000098802a08000e92b721c800a08000df018060806e08004490356ec803a01a790003e0817983000f8c802808000bf036bdc804a2f24f0012aa44b04018c5efc5c01e20ef600000a08039fb01197c802a0800fd101030880080801ad7000f28810c035a90004aabb834009608005cf01519080b4023518001cc65430003ca9477800de08000bf06eff4805a0800a9f098088803e0883f2d00007c8010b213940008147de4002408005d1a1e8a4804c0801bd70e1a8c8020dce3ac00060e91700024088078005e0800b3f12842480ce0803e41027f5082700801afb0009d0858e23f974000a080003d0475e080300804955000840803c0800b1100268880204b935800300cb4c80124080016f00f5a080540936a80032085b5a10000948006080006d0dee688016020d6c00b4479d3c004804685400bc,
  0x803607004fd48014080279503c52c800a080b98d0001f88048080008b39ece88120020ad8012208046c7003604806a080008346b8a083aa3bcc3c01181c38fc00140801fff06edc480300801ec7008bc4801208067bd00eed08060798ef000100805a1f0004b08140576c500018080021d00722080a80821c61000670817a08252e500033480dc08003a908f28c801408007130098e4801c0804b401646b01dc000a08017a503cfd880120802a890799bc801e97b4f8003008004a9004308807208000ad080056501d58d0050084294d00004c800a021150001464b5f8013208044830045ec83b8080144d00e82c817c08002dd010dbc803a1b6408006c080094f05097080960804d410260f4801810a094002a020be0001808007db121f50808408002a10066a8800e080394d00041c800a08007cf134e38800e081d4130000c480180801c8d0f041c804e08543a9000050810c1837c800cc032b2002120ba47c0048,
  0x80230b00a038801856d618008c081192300080080c00800cc7002080801608008e9110964800c3b7c6c0026081167d000310834e08017e9001d5c807c080205100219c80388cb9340016080002f08000950ab541001e08005d500f12c8018045f0c001e0800a13008a18808c6d1c000036988bac001608032ad018588802a080408700048c8048021a14008c083ceef0000ec85869f8820006008013eb2539e080081736b0000c885e38005e0ab5ae100000c801a11eb98005e080052701149c8066080006d08000b50393010054100015d03d5a8802c08013570c8e00801608032d10635c4802a05b38000420807a230005c48014080169f000a24801008002e7012ccc801e378f7800420801af3003804806e1f05b800722e551400b831d3f401044299f40004080142f0010ec801a13c88000180c68500084065278004003274800ae0807c07013b2480a2082957f0002888072,
  0x738c800006afa1a400d008002691bd29c8020080016f08001cd01534d03460801a6900916880b408004693b95e0803e527f2400763ff198002410d8b0001a531704001808020650007c480284f5f54009c08000891e378c80b614ca68007e01f62400ca2c63e8007808000831029a881100f1c18006c08006dfc270e080ac0804d05003af8802a7718f40176110338002e08009e300fa7480060800097080062b0299a10036055eb4001e08004cd03c228800605f2bc0068059104001203efc8022c2fdea002ea0800139c5d7f480760806863018ae0802408003cb1333f88002080903700ed948004698ed40044086589d00004480160800f0d005aa8802404a1f0004a1830f4009c095b3c004e021aa8000a080085912e16c800c23094c001808001bb008724801208000bf015c7880120ef754005c15cc74022e01a59002d4,
  0x3c93a0003008000132288008016080164f00285c806c08096d100648c80a2080eb39006738800c08042550308a08026088478b00004c804c0801ad505fafc80840819007001374808423ae1c0048156bc4007819365c0384080d1bd008d84804a81bab000540800469015868802808001f32163488002544b34000a08008694e1980808c0800757127268806a0255e4002606845800909b5e98001c2e7250012c15e6b8003c08002871d1960801805da50006008002e70861f0802c08003add42cd8804e0954d4100003480160d81b00018191ca0000e7d9914007e08004e10050488070080815900a0c8802018b0f8005a082b1710000d480340803c9700c984818c0802a5f03f804805c085687500002c809cc413e4000c0800427018c04803028e08c00180808b4005a03da38009408054e9000f0080e008a5f3500004081ae72ed6c002c08025130505848006,
  0x800e2103e620805a08017b9000a3c82fa9ae068042c29c2a0002a080f02f0033448016080035f0070e08042080119b2560d4802608046d30360d0800a0277ec001e5568c00084080030108a318800e41734c00900802c6906c4648144082c9ad00089c800a046f20002004b4a0009a080f9710003b4801e0800dc718d050807204bccc000c0ba36c003605521800b607027401900af10400024de1c80048080064728c0d8800a080a2d700474c803037f20c0096051828018248938c04d408003fb08a5748004080008b01ca64805a08003f5013f20801408013c3005018801608000611a895c8026254f0000400816c6700198080300448e00012080532300462c8090d1e34400240e3ed4001e08051470006a880320800b29028454800a08001d300d92080200b4320014408bf78009408002a12868f080200801d53000cb080900800e8f01b7708018,
  0x80465d004aec80540800e3b3c0ddc802209019d5000030805a080722f00023480560806b0500421080460bc484001203d92000c6080280d02c754805c24811c00520a135800682da6e80070d5b088004e08001e700d1dc80660801ca500a320803203d324001602caf0005c38dc8800300ff968001e97157c0334c68a3c02880800269db881481ec089f5d700009c814a55de68000215dd5c000a041100000e0746b40036080040904f1a88012080202d028294805806149400f008023ad008c04805008002091e3544806608007cf7a9c98801802c7580036080473500fe1480100800713a4157c801aa53868001e12ea1c00963994000036082fe5b00005c8022080006108002f50374d100c0055050000804acc000880803d030072f080080813c870021a08012035f840066080325900b930801c021138002c08009ef777ca08060,
  0x56320001e03fdac001c080bc77000b7c809005c31c0056080667d0021208004020c28000e0813625001b5c804601cb9000020800469065a2c80225e816800a40800a490299e0800c08aaab300002880360800af3028f34803002682400e4080c4a5000154814e7a30b80026091c34044e1463700030c4eed0003809652e1000020809008560000460a78aef00000c804484ce0c001e68c3b001024f4aa40066080085134b7a0801e024b44002803eb5c009008004251a4eac80260809e330046188034080004741c280807208001cf00b0dc8048034b84000c79718400024a2370004e0803347000f2c8114080569b01fb34818c0800a2115f47c801208011a10011f0804808001cfb3a260808a080025f3f970c81720eb12800da0825fcf00008c83ba0935c00010080025103cd20806808071c300661080040850a470001f8802a1b9054008c,
  0x4c3e6c002402a5c4003c6bd5040032803048005208000d30388ec804803af740056080031d0990b8804c06bdc0001a0801421019744803008cd29500002c80480801ea10fd28c801608012df0a6110804e080081501548c800e081e26f000548804e080018d0d9fdc80ac08012d1148344802c081289b000724805e08003d1022230800c312b8802345bef9005660802f83053a34809a0800b47031cb0806c080004f03a128802604f4fc00220810b7d0015788014080696b007160804c081e859000258808c0800283008cf0801e064154001e045628000c080307d0204a0806608cf44003c9d0f2400b4080c27d000a1c8088080002f2de48480020808c1d0016a0801c0550c8000cbf74b0000c462f18004e6c5b14015cdcdfac0174b25c6c024c08009a90192e4831e08039790411a880de06defc008c42f3c4004e0fbfa800ae5f2a9c001e,
  0x80292100211c80161738e0001a0f9bb400220eaca800320803b7100d324800a08002418c34f0801208016c307eb4c802a0801d350019f8806e080a6bb00578c8004080006b037d1c80ba080009d06f7e0800e0862dc001e0800cb354e2b882ca0800b11001a6c81963b01a8003e8fde3c01d8c9bc94014608011d700101080e808070000f20802e0300199480be080002517ee6080480b6d30003c0800dd50e1798801a08091d9005fb4805a080008b01a090803645be54000a080062b02a150809239d514000a0831a1d00007880621491d400720800905006d70801c082eda7000708800c080201b01aa0080740803e1d0041488088081714f001d28803608a08fb00005480067e5cd0001808ab0af000060807a0808461015a5480162ffc40003c089df51000018802008004b10e0c08842c042dd004bc0b5290f000008807223c2940010080c1c00363f16f8001408009850026608022,
  0x8019fd026db0800a0800c3109b0c4802408006ad423714804e080074b006c188008091c663000028801c574530003c08117a9000378800202128c001c8e0644000201b008003402ceb0005008297003461c0b24012208008e9010ae0847e0da6c400624abea0002828b690000c1e39a8002a080844700089480080800a39107944801c0483840068080b7350079c48066132200003a087c7a7000084801417f774001297cac00018080215b0746f0816c0813481000be8803c0800923015fc08002080277f027e5c800a08362c3000258803cb43930000c0800cf700d7e88014080cb530006d080e483e618003a08000c5013c7480384c766c005408005cf00406480407e2c1c00c0097adc040a08048cd00a05881b00800409008db880520800a7500171c802a08045af01d6708032083afc3000094809a0814863000678802408017e101e8d0800632d174005c,
  0x8068e1011e308054080adf900044880cc0804285047cf082e20801db700c56c8198097b7c020421455c00120a46fd7000010804e13bba400844da07c000a080035901756880060800aab0f674480060788a0001208000ef0106ec806c0801223002a6c801e08000ad0f57a8803612aa940108080553d00e10c821608019a303d8c080060800a6f0037ec8002080003b061f30802a1fd44c00160800283006cf0808a081544300018c801a83a18800063e93bc004e07dfc00034437598003c0801bd1001da084680800eed06a7d0809c621fa8003e080f94100049c8016080072708e650802003ec50004e86bf1c002a08000c1080017502f6810028080111501b750806e24dc1c000a0df8c000623cacc4009c0d1554001e0801ca5029fc880221d93c4003e0801c2b1966288180070e580180080254b0a5a88800a0801b410009fc805c0a70cc01140801ba70135ec8012,
  0x8038b7001fec803c02760c003208426a700031080180823dcb000ca08012180000b3d868c803a0804bbf017118801e08045c700f6fc8014080060d007bc4807076af3400020826887000400803c031aa8003a08154d500030c808a08011a115960080fc183558002608005570d5344804608001610695d081080800e9b049da0803e0bae53b000004810822454c04ba09e460008c03caa8000c0351b0004070a01000360895d29000024802a08007cf0163508012053334001e080cae50001b0806626f91c006c080043f2874fc81ec16a274004e026538000e044aa400281670dc00260d8680005408002f504c808807c08023c9000a20801e14efd40042c6de60001a673874000413d304001408000c102ea7480100800f5900f6cc802c08000b50173fc80060838eb70001b880dc080035f02e6808096032ba4001e080003d145758803c086bce10001e08068,
  0x131cd0019408d05800400805f63004ab8800e0c2d04000a089b08002608013d9006fa480040800a390b3a0c800e08009e301dae880362a52340078080175d003a24802e85d37001100800a630016308028044160016208013ff1cd634801805b71c0014080276d026254807835f54c01f60610f8000e3eb6dc005408000e301975482440351cc01ec95c0f40068129d9c003a081910b000540801a0a006c006608000e30f42408004262368003808006850f309880ae050be4002e080040905a2d0808a5eefe4004208018df000978803c08001df10f0808168145650004a0800a8b002cbc802a080c461000c08801e08021b30111d480480800ffd0016f4801001aea4006e080463d02b600800c087429100002880e45c19e000d808024190079f084063593340026080122b0081c8801e01fea4001c080257303b7cc800802827c0154,
  0x8083e9008a988016099e7eb00000c801a08009770031e880340804d51024360800e08014590012c4804e080bc5d00026883cc339590002401d30800c65ba17c001e01ab40002a080035b05c774801608047e1003540800c255fd8002408023ad0302a0802a0800dd30155c48044026aac0004083bf1d0004bc8068049aec045a0801343006e88800604e1a4009c080135d02340c80900802af104e1bc801e0802f090069d880240801de1014430802618182c003c3c9dcc008e0801bf700b250843e0801145492f3c802008003df01666c80060800c610022a8800c5fb6d000360801ec1002d4c8064080169300390c80140809b6f00f8a4803cc66f1c00dc080804b0033b4804e155ad8001408067ab001580803c080528100401880120800161017a3480186d45dc001e02552800240713900058080189b119880801819af700038bb2f200172480d5c024808008bf22d87c80ee,
  0x845f0d00008480b004fde4001808006b907e9ec80220807a2d001b18801a59d03400540e4664005a788e880444023320004e0bfd65b000004805a90545000040800be91734d88038080b50f0001588070036498006608000431c196480420295f8002007046800300fa688002e080157f01f14c804e080051706e010802609f8703000014813e085d8ab00024880b4080637f016060816c0485e8000c080560b0116d080540804847000d6880720800115016734800c0801ba71167cc80080884540010080a82b0002c4800c08016d32813c48026064838002408019b500df9080b804a04001820800f430010dc802e080026b017ca080984eb4d001a242bae4024c080028d020a2482221000071621db08012089d54006c0daf34000208007d30134b0802a06b32c001e08029a7082d008114081531d000398802a02878c003429655c0014423cac0006,
  0x80032b0073fc808208010e70e311880ba080024b027d8c807a0801619001130805a08002f905c4a48262080013902140880860803a1300160c80225f1228007a0800761626dbc8034081a1970002dc8024080033702e70480140834eb500052c8004387f5400060c5628001e083efef000054805a0803a1500c3a8803e081c5df0001cc81607cda540002154d6805b20801a4d005044804208007f70021b0800459275800140e6a2000300321400016026acc006201b67000224d775c00421afdd800027c600c0058083259d00012c806208011c5006af080462e72d40024023d54004a18b1e8003c0841fa10002508082c02d9c00200800bb701b83c822610001af048120814008016f9023e608136080018501ad9c8014119914005e08017e904131080089a1a40003a081b4070000b480dec7b330002a08003fd003b6482f60e117000fa0800287036bc48048,
  0x8122350002bc804644f1d8006e08000df080010f08aa0d002a02ee9800480823927000d58800a0800edb0d9464801e4c1118006802f8a8004626adec001e0802795019bc0800e0805461000374809608004d5025c78806004872800520813f870000b4802a080130d047c40801408f475f000068800a02f4fc00960801b5917d31880f208061b50236e480fa08006a3019f80814a09677f500002481bc0833f5b0002dc815e080872f00c1d88202080128f048084808a35bce000a8bf4b700038080050900dea0800a040ee400080800907015bb4800a080bb3d0009a8805c08001e77c379080240803079000a28801e12d6e4003037d1a400889ca4ac00440800abd0109ac816094fb6c003203b3b0002408004fd0673b8807c53427001ca080017b149f5c81f608e23a9000030801415b608002e23e2cc000e0943e2700001080d00821d5100081080080800b930733c0803645b66c006c,
  0x210e0002e07cf74003c080153d0ac92c80540c5394005a7f6950002608020630055fc801e10356800767cd88c002a5a625800202101a8007c0312f0005a0800f6b1f902c803e0800ed5007d008112172ac401760800d4f04ba90846e6096bc01aa042bc0009033fe20002a08059ff0009ac802e16125000484b0ba0001e08021b300204c808a061cb0000c083110b0005e8801e08024fb00879c801eceef80003202b2d4001609298a7000030801a29ba6c005408761230001ac800a552600000608002b3005334804e080047f07a98880c242c17c0046840708000c060ff0005608001f3009934804809da61300001c8010080458f001a34801e5be6a8000204b1cc00660802fb300bc78804208002c500b6ec80ca01ae500162080286101041c803cacbf540452080181310379082c88601c00026,
  0x8013df0025f88012080011b0155dc80ce08005cf6373b880600356d800d6080181300c14480a808000a70182dc8060080116f02d48c80f0080004708000891168ed005a4eece80108195648001e080a0750001d480381a7fec001608034ff005550806808008c3002a4080120838d9d00027480063d3e10007e0595f40078080658d0007dc805a394210006c080a913001318802a08419bd0000ec805a0804429000b50832a0a46a4027a080161b003cd880362ee7ec00320824b1b0007d8801e042c7c001013289400021bd8980054080123727a7b0802408033470568d8807808033f100395880220804a7d0287c480440806bff004acc803a080a3d50007f880b40a7a3000e673643c010e6c509801ba080001d45f75c802a14a420000e08151510012448046080010d18f1f88018080008b04d1d880120ddcac00d405ca4c02fe03dec0002030cc80006670a1a4002a,
  0x1b388800260800295029c5c8030911c24010e3db11001440a05f6100000880c666c0740016026a30001a0802d4d00902c805208132d9000f78803c0a33e00050083e0000be08000430800059b3831500f0091302700003c80d20800061156300803008072950061e0800208004930d159c806c08db03500003480660801a6b06d2b881d849fc3800b60800f174c723480a0226e3c00e408041bd001ca481f4036d5400a8d4b8040142ab6f78000808008719d45b8801c1340d000420800283006354805a08063b30002b8800e22807c00060800b99005150813e0804e0b00d8748076080042d33b9b88018177d680056036cf400941c473c00562f7c9800900809257000278807297f90c00967171d8006008008f9081b4880700814bf100313880180800115080012502b7b900720807c6900561c801e662838004a07769c02e204646001c61baf8c0006,
  0x37b1f400a60820e97000738800208028f702321c8072022460001e08003a13910f48022021720003e4414fc000a06cb10008a09f770b00000c803608003df04e510811a0800407901224809e08000fb08003b30158e100be0ffd44001e080031306c3a8800c08009ef5ae67080321edd44002483dca4008e04696800d249dcdc0606151c080008760ee8003008009d9b30fd8800a09dddc00a28eb210006c0800047277f68800808024fb0023488006027694003c08014bd1263ac801808003a9005cec8036080281b044e48804615024c0012589e1800020224cc006093bb0c001801ad14006043df84000c080990d0001f48076080120d05c5208048080121f01167080180800be9219a20801a044fd400540803a270021a4809006eb64000c081d1c500178480660837211000080804e08362f50001cc801609d441900001881c408007db002b90801c,
  0x8002c500a4d8801c0800c839c62d080a40d2e78003a2e5b9400540800b5d002ed480ec08016d900862480c60f1ca80028084405100019880240800175038df08024083e219000078802a0351fc00140c42895000004801e08000a71bb030807008060850054308014080d387000368804241936c002808010030034448002080089b059ef08048080003b080040f0a59e1023a08004ff01a9e480f6080002f14c08080a20800b1b00533c803005aab4000433029400260f432800160800581ae891c805a24520800780808a5f0001f8801e02bfbc001a30185801564a113c00161bff900038080005949b1008076080a22f00045c800e79a138002e0802e07023b8c8054080398b00069c8026d28638009408001d3080025702808101ec04c9c801980800083027a688024680490001a7dbb44005808005d50800751003abd015e08005090c6370828e12fc34021a0800265ccb640808608349e10006bc8030,
  0x8270e90000748018379b5c008a0803cd1008cc8803a0801835075504805a0800c6117a4b0802ca2c33803400802ddf0094c880240801d350b10308018152640005401fc3800020803ba500053c800a08000290a410080ae08040b102f484804215f36000080801ec70097f08024080107b4cc7d88018150c08004808078d30068d881cc3c6bd0000c0800e2f00bd4880380803cbf019498807208010e701ca9c808a05663000be08043cf002b5c840a2006600046cb292c0050081753300040c8012dc595000060802027042f4c805a09a176d000010801e082fcc00f6084e077000178811e081dc1b00021c805001a374002a02b7d8000a0801f51000a5c80840257dc00360e83b000b40800c2f0a4d18805c0803c1f0023f0800c0bf308003401afd0007e08001b1010b6c811672435800b808001f308005d1007c0902960811a55003b0c829208001a30c54d8804e122fdc0032,
  0xda0b2c001a0802803006c88801239c694002808005d5002b148048080030500bd3c807808000650800071028ca5001a32bbd0001c08030fd00955880361597d4000208032750005388072174c1c00a01e19740110080175d2b2dac844410dfa4004e348280000c12fda8004c644e50000e08006bb0381648070251d24003008b7eb1000024802a2242e000266fbb9c008e26a258006e08002ef040b4c806008003c71779c482be0800a6700232080240815cad0001e8804c08000c513194080060800ce300873c802a2ec6e0005008000c70f5fc080840800449084038806019773800520b351400ba080546d0107a080b67e7dcc002808040f9001a048002080e29d0006a0800a2f3784002a196638001a0864ac0022082106d0009c0804e080063d014874803008009eb0021fc80540825da700018c813408054df00c7e48430102fe4002601f3180006,
  0x1e5e0016c0801d21002838801808002ab03d90880260820ec900017c801c08881b100006c805c0916cc0046080002b08000b561107102e4090c56d00002880700718c8001a0801bd90368b480522575b0019a08035410004c4801c0effdc006e080046302f128800696fb74007e080268f04ba008058064ef0000e080332500229481840800095080040709a68d00f214f99800be2230d4000208046b10215d880460800ed108bd0480363e6fd0005002bd50007e080259f028144801e0801e0b006218802808003d7628848811c08003c72db0f08022044b5c010e080043f08005f3004051008008026d5000b9081a2080138100357c825a080017b0142a88072080b1650003a4801e08bb86b000068800a27288c005008020e700466c8018082c437000994800620ec18001e0800ab50030748028080c31700015c804a08001cf55a60880164f5f9c013e080024b0068408284576158000687f50c0060080007f080018d0649f50040,
  0xc7aac8010008009710e8ff88050067f4800160a372b700000c8012111b88005c14fd10014a080df0900040482140800b1505843483020815f2b000110827404be580056145024006a08003370800577005d190008936e78005808088850006188054162cc000540c15a8002c0e57c0006c080035b60b69880040800e7102ffa0809008005c911a2408020085700000a084301300003c804e08006d308af9080141342b8001625119c00481ef75c002408007270053048162ab5460006c08000290800239080959000208043f100681480968ab9f8009c08001990800233036be1008408004196e0c0881060936f2500002482960f81a000300801e2b001a80800c0806c35006278803a0a90d4010411d55c002e049ad002b808233ff000120804e74ea94001a09bbcef000010801e080038f00d75c802a080002fa832c08004080b56f0051d8801e0813c0d00036c8042070b48002c,
  0x8cce2700001c805208029a7020a3080862c943400040810a830002ac809002928c0102602fe805cc1213a0013e23cc3c00d0390b3400140823e2700017c803c49ac3c001601c8a800240800b89002f70801e08006a17d10248002080dac3001310801e08031ff005a14805a0804459008d4080120811abb00016c803c0f745c006408c79c007808026690781d480ba080366b000c188068083e76b00021880160841dd30000b480020808acb0001e880882cd438001e080e879000dbc802a08006fb0027d880b408000530d11f0804a080b04100028c814e08008f502ab4081220803acd0077fc80040928bc900000c806e02d1e803fc0b2e200030080094d0ad840800401c2a800720800b3f005664800c0946ec0014080037700d87c80043174fc00142562ac00be0a4f280042080bc03004704802a08f8ad700003080da0800aa9067afc803c98e234000a01ea50002c,
  0x37434003e0b0e78003a08026cb02b5b48056053938000a63a20c002405d0fc005008001672ebf44803c026f84004e2672d800a6061d1c001e0804115000720800e04bac4001608006cd67ff988008045e78004689154c0020aeac04000c0803fad044824802408033c100702480660801da71b3730802a0800935006b1481fe08169330011c081e66749ec0640080166d004ddc8096447c7800240800101160c80804e0800067080023308efd50026048418003c0209e0000a080074501188c8012080042d0086b880a203ef940012272580000203d9b40016082277d00021080020801d2100537480100800047166f5c800c08167410000fc80c8081f5c10009dc8006a338b800241f82b000100bb1700008463f0000900800eb70048e0808e13e89400ce0800c070013d880540809287001780800408018490353e8802002d1b80012,
  0x1dfdc005a419478001a080010706025c80123ff760018a01c734007e0800af1013cb0802408000c5080029504507900680803277000b3880240bd4d0002e080008b080013902c22d000e084533700014880c408000618dff90823a0810b250001a483cc08209290000cc812c0fa7c400380690ac00221071a8001a08b306900002c805e080089b011a1880143f4e80001c080a855006018802c15b15000967f1954001e01b208000606a48c003003f7e40028083a247000054802c0804369001564809c1d9bdc00060804e5f0142f0801208001d300946c801e080061f036c1080100ed750009c086f83f0000d88014039af0003cd1e3a8006a0fb2d400023334000174080056515df1881c6081bd5d0004bc83f60641a001740801a6900196880f033e478002c080075700f9808034655ab8002c0334c0003ccf1da80060040a38003a,
  0x800f6b00203c8208080cc8b00143480b6073168002808005b37db42880cc080025f08003970141310194c8c5e800ba0800b2d006e5480b208003e5003b70803c238008000c0840a590000c0806ed9b6bc003c08010c902107c80040cf0540002080006508000bf0307a100160800115043254807808002dd90e97c803c080026b01760480020801e170059c880d61b93e402a201aff8000c08002331fa0c0805a083ddef0002d4808a080a93900c7b8802a0801df90009f480102ba37c00a2b12640003c084ee3b0001f880c816c5580034080006b08003d106c87100920800c5b005dd4802a8da37800700806ca900c168800608000f101836c8048080a4ef0043ec818e0cc4c002ec5b52880066080005312186c8002080089f41e918802808016931783688024080d661000300804a03a20400ca080018500d7b8804402b3d001a405c36800a80a47680048087b545000068813e655e64003408000d3901e3c800c,
  0x139920002c08086c30006c8803408005cfbd65a080080803bc3026f908036080366b0101d4802408085e100e48c801e6188e0002208002411044b48060a3efb4001e08000590d1ee08068046210001268630c003608005b3008e0081909a24e0006ec1d1140436c74c5800082c0d58007cb36d30001e128d84004e089964d000048801a24371c004c63a29c01766f2800006001a0c0004208019ab0c0544807008000fb067d4c8030080591b028e24800c082425f000f5480300805c0f000c6c802a0803001000ab0805608000650327d4802e0210a800daab00dc003c0804897022c9c80ac080040715b3c4802c080b107008e9c82bc0800517102aec802a0800059a6fe00803e04a41c004e08001a305f078800c5439700042080024100e05480600800a210440bc801008000c508ea1c802a0941b800447d45b00054d69e2800a808020c50009988132,
  0x8059bd00828082d80802a9d009730804e01ba6c03d2080c401001850806a8638bc00240801cb70d97c4800e0803d33001768801008041b70038b8801266435c00140b68cc008206c438003608000471c461c802a080071f003288800667c44c001208ed15b000018802a304f4400300437f400320f7360003c08001cd0158f880067ad65c00120800b7b174f688010080017b328d2882162fcc1c02f40800233008f64802008311f900053c80700812079003dec80de080048b007668800e85fdd400040800c410ae03c801a01ce50007e08009490109348076080195b002dd8804245e0dc00500dc81400ac0800ec300300c805c5906cc0042c8e1b0002418fc58001879d918002a32ff8c005e080116f252c78823608001f337fb7c82bc331a1c004a08007cf002c50800408009230d03f8802c0800089080013911d9d101de04bfb401c2064b900018,
  0x80486d00056480120802d89003108800e6078ec00b201e168003e08f55400245d4f2400a008017c929a42c805c080125300161c80220800db762cb088012b075c40060080022d0631d4801e08013af01a328802a03b8bc026408006111fc35c802a030b28063008002812bc18880021735540004080030102ba64801a0815c650002a8804e080319f05617c800c06b2240012038380009651ccbc003c0a002400340801a9307245c8014b1056c001c0807c67016b24802c080015b02d14c8046080332b0023d080080800af101efa08136080017f04af4c80020800059074bf0801e4d04340076080022d00e4488066081d393000f6c803c080314300062480a82363c4002c082731d00022480300806ff5000afc801e08011c5012d00802a23d3dc004c0984cc00360808f15000408800e23398400181a137c001e2c24e000460800871009f0c808001be2c018a,
  0x8a238800de0818749000e1c810208000fb01972883540800a1f2f77b082a8476ae0000404c7b8001809304800b4080071321a140806c0801e4f170958801466364000be040614004a082bc0d0000b0807e33b13400ca08007cf2570a08002abe9cc002483354c0016a14c7800505b9c88002408014b10317c08090080007f0382a08030080006508000a7057941005a08002590d352c8070080008366ce6480140c518c0006081e0b30006888010099e0b90000188038080245f02f878806610385c001e1288a0000c0a5e54100000880be4d6b8c000627bdc0027006066001b25007ec05f2080099b087ac880080a0238002a0800409306f4c8058081fcc00020808333000a008052080363703b634800c0803c35004b0c800e05af68006008777d700018880540803b890406c0800c080008b149e48802a319864001e081de8d00065880701dbe780006,
  0x326504001c0e4eac006e0800a99009f08807e0800b57001e4c80420801ec1008278800aa6c9bc001808050a1004c1480900f951c04740800f0b002484814a09481c5000018816208013d901853480320800e71028d80802a08002690f590c80224145b800021c0534004608035dd0108d8808008135fd001f48804c3fbdc00008080de3b0003108058197d000230080bb27000e60802a082e5790007dc80461a1fc0000808033a10005f0800c03f8c8002a2e6c0c006411bac4001e3fec400014ba36e800fa2f0cac055e082353d0003d88156080028101fb6c804809d074001e08008dd01aaf0802608059750006f4800c07d96c001269057800640801297008520804a0855bb500002c80b209bd1ad000018816ea1799c002406a41c00440b762c00a208002590235b88036080e287000164803c49264c002408028df08111c801808034c9000cac8022,
  0x8204910000cc802008038d500580c802a7b4b380006158b4c003c5e7974010002ad74006e0803d85009b68804e945334008408000e3080020902943500f026b0ac007c0800cb500123c81a6080006b03d400819808009f700ee3080040803229005e68806252a92c004072d704005a080073707cb9081140800377006f1882be0786fc0008a314ac001201ffe8004067f6f8004808166af0003a8814015a55800220800ae700399c81bec897c8001205caec003a0827d00014080156b000a788048256918003008005cf006c988034080565f0005d0814a0800463035eec8386080c6cd000290800a0800f4f004014801a05c008001c085a5d500003080480807d530050a080140800fad089eb8800cada5e000480c1c1000ee0811cff00117c800c0803a5b002c04803608004095d09f0808c08264f10003b8813097d5c80134080110515c4d080480348400012,
  0x227cdc0014afb154014206741000060800a7b0a134c80aa08028750e317080040803a4b03d7888038b874c8002208000c50800337062f4d0024080c8e300038480980803cbf00074c80de0805a9d000620829e080462500057c803c1b981c00420807361008868804885d238001201f3ec00360b4b8802fc0d103000fc080438b00084880040800593264b10801a080139300b7ac803a0806f17000f18804a08009fd004624801008005e700ebbc8042080078d00e1908038022880001608057770007a48006080226303c0d880c8b76ab8004208001e701c8c481f80bab6bb0000048004de12240026056ef00096081a82b0002e4803a081414100015080480800eb719dac080a20802e0100d9a4801eaab5c0003c01f39804c49c8fc000de3df9fc001c030ce4001208000e50da3b8803c08098bf00753080121000059d643ac80060800bcf006480803608082250053dc80fc08004090682a48030,
  0x26f3c400a4053fb4000609c30f3000008805408002ef004be080224743e4000208c58f10000688036080109104b5e4807e2a4ab00024080815f0106a881480c727800ea0990cc063e08000e901e0c881540811dad001fe080ae0e4f6c00567327d8005408001cd190570801e08001f302608c80183236d40024020024004035d834000208006797b2348803428b210000c080f8810036a880060801181001fa48026a821a000100800fd9014ac0800e3b0bf400360d2f68001e080007f32640480284b3e34012e91667000f4130d280060047268001408004fd00b380801c0800abd0213d880b008009251e49d884b4080074f20bc8080da080118307fe2c801e0aed30008401b658000c08052c30199908006080012502074c800408018f516386c803614f5b0000220eaa400520803dbb0596e8801a080018503029c800c08b47d300008c8070,
  0x4d7318001e088e7230000848012bfb968000e086b22b0000d4800408318400380a0a2c00400803fbf00285c800c080051100ce7c8008080afcf001264802e0801741026fa081c80800f4f077b508140081a61d001a908054080309500095880100e90e8008a90ff3c003c0eff1c0020083012500080c804008051d301605c802608005a7021fd08006377d440060027bd4001e6900e8003c080100f489a7080f005765000220803aeb0003e48056080246b0380608028080f80b00039080080801e0b01a30080be0394d401a00e1a3400600800b47855bfc811821bf3400ae483a08008c0873f9d000020805e08004a31a9acc815c08310a30001a483d408002c505b16c801243622000063e369c0022080015d00c270808c0b52b800480b7f9800160463a400aa0877dc5000038800a080909d00f534802a3ea9c0006c519d6800303087480036,
  0x8087dd0003248006080093503a1d080c608001611bf174801e2f7978007419a860007e0bb5f4008808005d1009114801e0800a1337a208806c08001c1008880811a08000c18eef548066080038f285a8082000800455a9228082560801ec7001c2c8348080002f1e1704803e0800a8b016f28806411d300003608003fd1dd5348032080007f040a50802a081cc8b0002e4803c08004451a336c8018080315d0012f480100802011034b8480140801c4f13fa9c804692dba0000208006bb013f84800608011a1005d1080720820309000364800c10000e5038cb4800435bc8c00422262d800380869e09000028803a950cac002c57043c003a08000ad080063d02b81900aa7922b401d8041d54005c0830d4900061c802408b2a400be21f7c800083518380060080f3d7001da8801e0528d4005a08008299dea2880581579c801340805ced0184c081ec09c00b500000883b208129c7000a748032cdebe00004,
  0x80749b00c87080380801979028c00800a0887ed10000fc80140807091002b7c80060802d07000a8880046563100488376a60037c0800fa305c9b880320802e330949e4805a08024d7000b9080ac08007bb14c98880d804cf08000c080953900429080441595f800242f79a00042050834000a08006df04d328800e15cd6c001c0233c4000cddbd4c00260800283197b3080060802eb7002e4c802e0446280260080160f000f08816667a4e40008722fe4007213bb3800120d0e9400400853515000054802c082b9bd00005c800a1d3cb800020800655080074b00373d04500800d1302517481daaeb900001e81b72c00283aef240006078318000808022e1001eb880100800265067d5880140220f00028346bc0003608024af00acec80d20801bd904c0b08002084e1ed0001ac8028202af400c608012b5003810803810406000460803b45009b4c803c,
  0x80008b0251c0805a1c9864000a0803581001068806c3eaae00050080023b08d9808022b75cf40048080036d07659c80120800599061188802a01bf0c00540800af1004b0c804808004fd020ae4800c60300c001e0aabc8004408002590105e08198317b70010808017a50122608010433a40001808ab09d000030801203276c00300803c8502d6e4800c0b1bac00080c041a7000004800608068d7009398800408049450321f0801e08014b101752c807e18a7e80078080284904cb1880a8080e8a5000b5881ce6499ec046a0b09ccd00000880220a5b35300000c80740804c3303616c81a20842f430000a88026030304000a10001192a0fa8800802c4f8000a080014b0dfc7480320801d350486508024167408000405bd4001260b39dc00de100788002c0207a0000c0800f312902e8801208061c7003814805a0bff30002a08001670100548004add3540012,
  0x2c67002120800a570025dc82b889902c004e08009a93fda00804005c880003c08274870001c8801a08181d50000f480400800557037fd4802a080383300cc00800808001c9020f5080100802905000cf0801addf21c000a29b098013e09819c00020803d43000cc8801c080502900033080200244d000240800ffb0cd0788082080a69300155480540300cc007e0800679178860835c080092300791881d40875961000040802834ef30010e03eb1400420800a4901d5508176b9acac009a0806ddb00acb08026080370702d53c808217f52000440800125022c28800c080299b044fc0800414cce80030300df8006e08064f700580480e41db564005408041ef00e5cc801c0800683008c1c800c080050300c444809e080006b036500802e1a972400840817239001e3c805c0801b2500394c805208009fd380ac084ca080090700440c825201be9800100434b8000e029ce40006,
  0x8021b302a0c4808a0801a2f011198803a6128340036285b28007838a768007a08024cd004d74801cd515fc0020071cec00900312640034080156b11b14c81d405edac000e080028100688080b4023f68000a080b5bb0002ac81be2da1d80010351348003208008515374fc801c080251900285c802617ae80001208344ad0000c480100818c350001d4803c48ad7c001a080059300fd7081740aba8df00000881b40acec0001a0bfac510000048396080529d02c6e0806a080bf6b0006e4802a36e59800182a7e18009603e964007807d874001e0893da90000308032087ee4001e08000e3080046304cf7100584433a0001208005c9008f348032080549d01cc78800408850970000308050080007f08001a3041451006c0283b8006a08004490cd7f4807a080003b08001850a0a5100fc04c468012408019a9005070824c080ff8b0005b8800608002f900a89c8014080ec690007b4806a,
  0x8001990cf71080040800d4f00bd48801871c1d800c80316480100d3180800300823fc90001c8801208003b306f48c8018080062b5d3b34801806b844000c080016f07eb94801e08008bd01a4f0800e020c2c009c0800f4f00db4c804808007790e0864803ad36ff8002a080023903cb64807a08014bd1c20d08022046404003899919400d01e0b4c01a40dd82c015c082992700012c80c0080260b0b41d4820a080035f00ca38807e080083f781c5c8008ae91b400880800b2905655c806208113bd0027e8804608009fd4bf1ec813e0807c37004920806e3e43c40018080120d000cac80780286dc003036b554002a0800a31005ab080465fa69c002c085112500029c803608065110003a081f208496ff0000dc80ee08003fd06b8e0802a08884cf00003c804808cfdf9000084802621a7f000b40a674800720800713002f8c823a188590007c08005d1002a18813808005f30bce0880b6,
  0x802b3d03507c801e0844da30001f8806e022774002e6a10a0020008004b117b2e0812a9a4ea40020080b82b00017c8028080015b52f83c800c08016070a4004801ec26c8800240245a000180800821004170801a02606c0010262fbc001208b4cc5000018805a141d5c00620812f31003200812408008ef141ee88258992bf800080804cfd001388804e0801faf00595c8006080050b01c6f0804e151b74003c08085510002a48418080004703f00c810e080095f002850813e0804b490038dc8032080026b013e5080182d1ba00012080275f0006a480580373a4000c082bf01000a8c800808057a1010fb480280802903013be4807a05ee200004080b3450051a88038273c38002208079d500020480ce0815d8500048880be11ae7c00260cbf80028e081f7ff0000ec80de022658007e081846f0009c48360059b5400b22acc48002608032e9001e64800a02b548008c,
  0x8019510cae30804808000b30800359023821002005b3a00028081ab55000bd0825e19cb3c00322c63f0007005e290005c08003b3009e788016164a6c002c080050b203f548028080016f0d0e9c80563c132800a60803cd101953c802608001e74fcdc080dc08014711793e881dc095a86b00001082d6091b2c0016080102b00d06880300803e57007008801e02c5ec0098141f9400280800bf500d35c804e083773b0003c080080802519008410800a0851f41000054800e9ad20000060803f3d003c2c804260f7f000880801e2f03426080206783a000486276d00046050b74000808024fb013f94806005af44019c51857400f208005bf4c6a48810004fea8030237d63c00fcc3085c003001d50c002808003f5011dcc801a080122b02a2c8802e0530ac00ea1717f80092526a0c005e055d880038576f98003008099ad000bc88022,
  0xf96a400a26ea608001e9106b4001208018d7005888801c02b6b0003e610e8c000a0af260004e4c48d40030080743900114c802438dd5c0024080060d775fec819479a314001c4ad144002a056160009209cf2c009acc9bb800444ddec00010080127d000de0808c0808f65012ec883a808036f706072880ba02c1640012093be0000a192e9400660459c000f2080067fb1833c81d408009f511137c812c08023590009c4801c080b0e900c2dc80b4080025900939c80506373ac000608048970468d08010080036dd9f8f08048a2e2e0007e027abc0018081b65f00176480300398dc001e2800003080008bd6bb6900c0228f78003c0800c0b024a2080b408012cd00f738835404431000da0800d2b00d9f48012daf36800720803a79014f0c8054d868d4000c086f1f700008c800a080d28b002580802608001b71439d48082,
  0x80041939ab0080560818f6d00091c804008023b10077dc810a08287290002c0804004a64000420800727043494805a080004fb519e8818e0816d3f000164802a08002e3080044300a4a9007e0983349000014801c0802ba9004cd4802a12cc3000e0102c70019804e0a0004218d5f40004080017508001bb08f49d001e0912dc9000018827613ff44006c95892c00e637ab180018080103d001e68800a08079390003b4802c151214008e8018d000020801da7000ebc829e0801f85036e108198081c23b0001e0801808021dd0022508056080013d080038f01eeed006632b8b8000aa07304007a027a700010080015d08001bb10e691001e08001cd9f1bcc818e080112d0174c880d603984c01fa04b7780016081185100030c805a9f5088001e0800e6b04257c80260800b3f00ea7080a2082643d000154800c08186590016cc80c4080065b0171fc801a080018502d448802827532800da080138b0028fc821a032be0016a,
  0x4d55800900878c8b000098818a63c5c4004203d9b0034801e8400132080017f080032b00fc6d003e0804e1d00d7e080108b88400032277b74002a5cbe080162141394001802cf5c00060800c5b150f58800603c94c000c3e7a9400120802e6f00604080300802665003ee0805a0800cbb002f8c8036716fc00006080006b0227e48004cd596c007a1143c8003608064a301123481560321e00034080052921b9288032095c44000a080022d0084c08024aa51e8003e083b8390001cc803408047a5000a7480a801bb340008080658f00160c800604edd80040080061708006c5003889003e03f28c00040864ce50000cc810a080e695002350804e080005908f074808408097b100292c80c00802c35052424836408000fb7e6d8c809e0dc41801ba08001b7c5b05c802a1030e000d808001a508003ad038c11004208001195de70c801808c5d4001a08161030025288004,
  0x252d80008080016f08002090537e9000c0800dcd070b20803a0806fd300140480540800e0904cf748092027860003c0801b550426c8800a483dbc00180b81c400440686b4006cc28f7c00460800295a02bb880142d017000100800ad90222308032d9e5d4006a0801d9500a2a8803086bf38000e0d72fc003a0d9ff8000c08002238dc510801205d1ec00720325f80014046b80002e08009f700ac44801408000ef0277048046080048b0e9f70803caf2fa8001e080134906c80483b00808963001c048196271f50002a0801e0b007974802608000951b02b0808a08020c3000cd4807008180cb000c6c805c0814f210002a4801632bd2800f8027db800c608001af00afb4801602c250002608030a3062b24800c087f52f00001c80527684f801b6082e5fd00050480f00b0ae4000642a2f00032081d42900145c8040973d7c0038032f6c002a,
  0x8478df00007880321ec47c002868ccac00320800883006c70802a080c85300031c804e08000ef0a5a00805404bcb8005e601d1c056a08028670161b8801408001751161e0800a0801807012234807e0800c895518b0802ac8549400020800d010028d8801c0802681022800805607b664000c0800a930073dc800a08002e7b9c9b88002022064000a08000c708000ef03d8f10008080025f018b0080121f75e4000609841d100001080240801d990627288106b99c4c003836331c00426575f8002402f44000e4057448002e0800b99001434800e080042700b5008024086599900024880060805045037ce480300b12fc0084095595d00001480720564e0007c0564d80174080a8b500078080fe2ffa8c044a0801093059f9081b40803d33000d08814c080080f011b70800a08022f700452480480261fc003004473c00440800d6900697c80228f8e600008346cf00064,
  0x17a5a0005a08079690002ac80620a54a800d05023c800181d3bf80032080011508002ab01b255001248d1300120080123703ab108102080999500af4c848a080155f026ef881760802a01003f8c800608001995c558080160802c1700063c800c080132d09f054809225433800300429b800640b8c50005c08330af0009388046080002b08001250704f50020039884001008099e5006bdc803608005f3016b6080080803e630055f0803a080fbb700597c803c35f25c009008162170000fc80443d160c00300804b7700052c80886d353c0012aa1d08003008230d500007880c60805f3b00296480d4080095902fbfc814481e32404421800017cebde8805a08a896d0000248008080319900112c80dc27f6fc007ed6c53000500800167217970800c404d680136080136700119480fc0ae39c003c8dfa440026069910002208010e7004b9c806812d954005a01f9a80070,
  0x80430f0333c0808a1e387c018e0804ab1004df080c417a168009c0800a39005af08036080044f1f4acc807208006f79e0280800eab46dc00600800dfd02e1cc803cc6dc1c010e1d7cd001561185dc003c6d450c00340800ce5025bcc808c1d39b4006a0805c8700259880480807d03002f5880541d4c6000900800d0171b440808c08019cf01b248819606b04c00080c8c84003a046398002c080031d1f1b60802e01e1a4000208fdec50000408046684fb4005ad50780003208168bb000184804e0d7780007608013d901e0fc80380811395003794836416683c00b406708c03b6080a6ff003d28801ea609e4003008004eb07225480640800dbd1319c4803608010f3371e3880c80849945000038800a0944b1500000c8008080770300128c806a25aeb0001e08002590ee5cc800208014b10039d08054387248006a03f53400c89bf6cc0022,
  0x9ce32c015007b2e402146456cc021202882000f008002ab01f400800417f8380054042d50000c08005e7703758808a091c2c003c094b2ad00000c8032aeb1880018085bdad00008880160811f0b0008dc80381b7b8c00a8080060d006a348214080040f0049d4803e08000d32c2378806a2dbbd4005608051f5024f98800a3a4e8c004a01c360000c0800f0d0ea218802208039290018cc80260809cbf001718805208001d308002cf0082ed00361d9e38002c080f835005ef082fa0adef4014e0806b930009c081d007af20004e080374501444c800412c144002c09008c0024271afc00580801e9500788480b603ea4000c608031910877c481f20800d6900181080041000025ae3b2880240801edd05730080120801c8101ba8c80a201fe780012080109d00342c805008b9755000044801008007ed00225c80440813b3d00012480be08164a1000270801a14c054005e,
  0x35e6280010080069d08fec880ae04569c007e080003b06f0008006023f640012077bb0004a089efd50000d4805a08016cf0e43588010080178d0022c88018080a29b0034988006024eac00aa08001a50800277018db900b408002090ca87080b4084c90d000188811e0805ea5000324812c080006b037554800e080c8d5000598807210000970d606c801c12f00c015c01ae44009c08018c7000ad4822e4635900014541048000c095a50000408000f1057348801403ba8000104d2e60004a080d873000a2480060360400030080087106bf20800c0800c830218988030101818004c026d30003808000e908001fd00f521003c172c88004e0802ff9007154808801fc1400b443be4c00b6080007f022ad8814ad05c6401600823f59000ccc819808008417f57ec807a0804c8d000e308016080028d06b0c48030752634003e178378002201da84000e08005b303c658801e,
  0x15fee800200809aff0011488012181d9c000a08000a3028c508038080026b059da0802e080f8e7000bac8092086ed8f0000a08018040df0004612a98c007405e894009608ab8d7000050800c0800827002818813e08003d1017d2c8306296b30013c0b0388003c080033ba40880800ea47a3c005402861c03ae6cd9a000b22abfdc000c080003d48ab0c808a0804091000450800e0cf6ec000c0856e7f0000bc801e90446000220803a79017ff480360801843002070807408024df00cde88004080f88d0053408038080079d78eb7080223562ec001e07aaf000ce88496c005e08014b1170bf881f40800a7f00a030826208004632a2f9480fc11ec2c001a08010f10035208054080028336dbc880360482fc00340800871637d4c801805465403265a42b800c0080a12f009928803c08003d103c9d08024080246b003b0880360802dd3007e94800c07f3940036,
  0x80050900499481c8080af1300355c8018066b2400821cdee0001808496d900015080020d753c000405462400060800a610ceb08801e08001252047d480f20355b8058808010911604a8804208016e5112ea480364f87b800460818eb7000c248018080068300273c803c553a04007a0808d01004c708004080963b010878805a13da3c006008090b900c9fc8030080013d080035b00f805004813146c004e080509f0003d8802008058c1013fb8803c08118270004d08082080123100219c8018080007108001851ea32d006e0837d0b000580806608009050b569480c0023fe4002805339400240800e3b00366c80fc4ede3c0300080268301884c8492ae7c80000e061a84000a08062fb0026d0800808000e90215c0800c742388002a098384001008012af007e54803c08055850086c48002080254f00e8d8801c031b00002a0801fb5000ffc80ce3e6b3000ac080eb81006e2880ea09cf83d00000c804e,
  0x1341a4002a9ace1000120610c400420c80f8042a0b9cdc009c2d549c008001bdac00420802e3702685880b25c5344007431d08400901372240148083da8f00012c80e051e89400060800dc9001090804013c4d00038080032b077ba080360801997001984806c01bbec0016130950001e0800f25008334804e0803745025f68807808004b1005148816e08009f5001b0c801449212400b80800a75001ddc80200aadec0006315f38003c829330003a0800c6d00780c80500800b8910e634813c08244e70000cc84a408021c113332c806c2ab03400440f2d44004c691bb4005608004ff0a200880040800d030023108008394760000c080676f000fb8803608005930078348054080c93d00032c803038d0c400820802c9f066d50801e02b50c004813f29c00260803b21007238806410000598612d0803e04c4240228,
  0x801b65000c80802803ac50002c21c878006008440d70002f880480a35b8002e02b6d401920816fa900025881a60c93ac001e0800b930c4580802a320ecc00821a4df800080843f8008e08000d30280a4801e080004904af40801e080a291005ebc806008001d3030d2c80142caac400220800e710162188038080023315ccc8808a080035b008864800c080058106be54801e0800c112f198080f4080f2804ac08017f31b65c08016080215b0017048042043770001e05dbf40032080908b0004f080d60a9ee40024080179f00d7348038546fbc00ae08004b101c87080105d7a7001280328c0006c0830265000698802408004271a1ca0801806a250005a085da7b00002c808e08002f99038a0810808cdcab00003080f6087ef5f0000b4800808018ad00b34480280802e25000c9c8002880040014e9fd0a40024081e0cb0013ec800e080887b010dc0800a1eb4240044,
  0x80010d102a98802a2acaa4003008023c5009f9c801e08000bf71eff880441feef0000a4ec2f4000e0800db7006820800a0eea04002608000e513fd80803008001010800647010fa10046081802b002a9c80146cc4040040080051b003654800808001c100a9248028080078b00344480960800e3b08aa20803c080013d4c6ff8802a01be1c001e7e859800248bcbf001a0121f7001ea092b5c0032b30798009a05fed40036656ce8001e0800de703a3d4816e3bf0a001e203131c01ba080147500457880980800067080026b0c2dc900c6028f6c0060080b52d0040f48042256ec8004208009a3345634808208000492fefe0805408002ab00da8880069222b400120dd688002a40545c002004d9bc000ad013a000260cfa94014e78d7b804326ea41400380803a4b003fc4807602fef800140960d0009414ce680014,
  0x61cd4c00780221ac0060080021d0100a4802a1dd5b8000228669c003a0805f0900e520809e080264b00aa3c81b602147800700800647075288800e07a83406b409970a1000014800a08007e10cd140800e4faf6c00220802d3b00b460800c03c61800180c0a680054080032902a150800c0802da100a848806208348790000bc807818ef24008208004c100426080187524300014080033d03911880c602420c0046080015d71895080440683480036080425502c954806a98e7880018081bee70000a88020080160f081868814808008e100dc9880060800133080020902049d00380424fc0018080015d01109c8024808c4c023a100003517f900805408000c7080010d171e19001008105490002b8817c06884005b808002650d67508010080c307000270806008009c702b1108012080011510b99c8002092d880004080235300324080240800b570642a8801e1e2904000c0800d21007f2c804e,
  0x3a91ac030208002810b5900800c0806e9501b0988006082e19b0007ac8010080037701e27c8012b54e68002408c4f0000c08db36b000078803211a5e4010208021a10650308070080007f07d5508008a712600006080d76b002924802885962c009c08004070321cc8026053500001e08051070031fc801001c884001201a880003008000bf094b6080bc085209f000178800a1bc62400140800dab11b8ec81000a9f48500000c80a4021e24038e080de6d006a088006279e340012a97148000c0804b43000fc080540800a93018e58804a08744f100002c823a231b90005a05c804013e080150b195fa08288289f3000880804c7f001140800e090a17f00004c800c033d9c008e08006ad004890800c93fb580014170990004025df7000d80800f5b005700801209f2c400560808f4b005450800405ec08000c08000290a035080420668dc0018,
  0x8002f51ab800800e081f64f000074800a0802f050095d080d2081104d000bac801442faac004e0373b8004e080a1c500323c816608005f304c2008018080753d0088b080149c7fa8001e080038f50a7648006088043d0000208010080dd870045c080e40857e8003c0800aab01a7008044035bd800e80813a3f00019880b69f029c01320808f1d0001b882800806c7700b928833e0280dc00400b916c00260964f0003c0800175900c0880460359dc00082716cc0052aaae580026080467f002ddc8018045fdc003a08002391a686880300800c4100e71880901c1688009008008bf001d58800e08006a3003a948034081c933000f6c800e072488004816ec9800280805ad3023e388068080032b08004cd005159015c495a40004c0801db3192498802a080047f00a6a48032090ef9500005080300801c2d036cb0800408009eb009258801a0fbd94003c234e3c0066081929b0003708406,
  0x8006550f1f38805a0836aff000084804208011d70e48d0801a080d235001a2480a01365cc03c067bad400740802441009d9481a20802bfd099ff0819e01cf2c00f0130fbc00240800bb992937c80140800755011dec800606cbf8004608e97c500002480080fe5340016100004f15cd50809003c330002063f79000120c599c00101510ec00c2cb8cd800400816ec50012a880b402d8a00020720fa0001eab398c00c660af880120080068300435880b808022db00202880143ba340012c0800b7b44a5388010080116f04f5d88054080023300d9e0800e7315940054061c64001c0cc27c003eb63f08006a08001e708002f900cbc50128635174056a0354d00004080015112b928802408011630fbd60800c0afc98003c24c630001a04cbf4001053c964003c08001cd080051701a9c500120fa26000122a4dc4001e,
  0x80612d000e9c80b80b8be400cc080062300b3dc80360800059080028707eb41002608494570000648066081960f0000b8802a03a42c0010048d14002a02e260001e08004cf1c5fb480120fd20000a4080e8010063f8803c0822acf00074080060807eb901499c80120805fd50070708004080006b041b08800808003592b2d48808a02a73c00b80a4d96300000c823c78055400ba2293b804e0049af800600800257036908802e0da91c000c01d1cc001e08156010004c8802abcd78c005408022090a5624805a08056f3008508800e0c6c2e900000480a8092e9e9000014804e08000d3bb6820813208024df09b46480a808e30400160852c0001e0805999006f9c801e24e5680012099626500000c8042080061f1bf660803806d4b0001008002bd01fd10802a02e04400080801f91019334801c08081b30101ac800208acda7000050816c080214102b2188032cdfdec01025bb1f00064,
  0x80038f28aa0080120802cad022b84802a08003b300a0c8800e082aa5700032c806408030cb0004a4804a08000e51cefb0804008006853339308056485e4c00041218b4005a1fc9c8001e08c3b0300005480420802a55002f888054385bc00030094f20007a023e84007e0237b0034229ae2c014a54ffb80010080073701da1884ec080035b023520800e0804a8f0044748052594d200006080028709e7b4808c08018b9059a4c803c080283100b1948064031434004a027b6800280804a5700d3f880300804243030d08805c081c06f0001c080060e83b40012080014b0b7230801608036e306b0948048080399b000a74801a1ac12000160801c450aa94c800849937c002208002a100a1a080660800257080033502a21d001e0719b8001a032dac00d65c2758018c0fd3e0059409c12ab000018800208003d1005a8c80c6085e3f900003880041705e00050080025100d3c080c6,
  0x37698000e0812deb0002148042080d891000518805808001330d9ab880440ea83000721d0a1c004c075d8c002608014a10a9bb8807e08000fb01f3e480402195f4007421305c029208022e1015a8083e008006654ef9408040dbd1400074189f3802680806efb010608800208006f103e9bc801c089b7890000b4800c0800e750039248014080173325e4ac80280814ee50000fc80204835e4001e080385f00a4c0806008089b900a2808094080215b00a5a8800218000077337b4800a08318d70003c0801290b25c00200834f4300026c8102090b380022080c065006f24803c080010f2fed648044080f319000424802a08ae6790000408010080094d00c2a0801410c89800288a28f800240800d3d00de6080624b079c004208000670492f881b041264802b20817d2900026c841a080016109ef2080dc0803f370008e8800c080049d3a7c10803216838c0064080a5e90001ec8008282f44000a,
  0x81509100047c8088d414d4004208002232ad8c080da0dbeb4002a08000a708000e3a603d9003c21a34000462efa0400320257b000583ccf6003560cb3ca1000004835408140990007fc82f208023bf0100388002080244d00071c806cb6767c002e1191f0001a0808f5900026c801202826800100801b590072788030b0ebd8001230b664002c04a21c0018056bac001608069bb007f808014b3b5c800a00801a03021b88800208040250188d4804c01dfac005608e30b90000708004084000900055880540805d1900a4a080380806d7301f6f0814e08aec4006c080b68700030c800204d038004208001c100e03c808808043f1001794810808003d107d6ac86b408005f300780c801a1408e800220800fbb002ed4800e397988004808eff9300002880280800ffb010c988002023ee4002a08346a30003e08072080079f021be4800a7bb568004a05150c0016,
  0x28b780024080a44d008be0801208006ad0038c4803e5d7d80006a08069830004ec80b60e0540044a080348102338482ac0846841000044801c0a1391100000c8042a325b8003e08000d3438e9c8040080075187cc84800608008cb0abf9080300800e2f002af0803e9c6e54000a080009708000a30268e1002add3184006c08ae1c001e08000c7080020b046759001208002bd00e64c80020b969001d80801727077460801a0800185080044f00b4f50024ccef6c0018085eb4900004c804001e6b400020366b0004004ccb000ea0805d3d0014c4800203d778012094f2b802bc33492002dc186738004e0a2c6f100000c804e32b95000e0080093501661080060880279000064800a0800ce31bb9d0802a08056ad0072cc80265f4790001c08b0c6f000018801a02c6d4001e080025116c9588010051c48001e080026520763c804e080b729000150806e0824ec9000bfc802a0c5da000c6,
  0x8000e503f0a8806e08cf2400e2081a6b90009d880c611a1ec00f03dcfa4008c1a855c00220800c07080c708014081dc9b0004188064080013308001910785410024080566b000648805a0800a57781e2480180804d2f0055a4801a0808425008f6080480801945026b10803608000b30f7e1c805449cebc001e50000027919b0c048030f700096569384008e0a8f18011a02c16c02e408184c90001dc80a60804e91004920800819e23000220316d400082b951c009a0e3bf8001a0808c530028dc80363cb3f80088080137b12b6288012240d44004a0805c75009020821a080625300fd5c813410d4f400b4080052f008a2c8040080008b08002f50cac150002080360500975880040800d13030db0806608086b700189c803c06f5f4002c4cbcac006c14563c003a0801f1b019c0880187818a8011c0800b290ce600803408000b50800623017fe900d4807bf000b42042780010,
  0x80005303b07080064b632400081b08bc00040891bc1000024801208008dd7b5958800e1f6474004608005031cb540800e080269f000a1c8016418908001e08000a308001072bec25003c0801a6b00e4fc807a27a0700024080dcd50003c8803415a860000cc44628005a080654b005b448002216c10001e03105400f00815f6b00014c807c080009d0574d480aa055c78007c046cb00386081237300010c807e0804f75014f78842c08155b1000250800a0800641002a84801808020ab0010ec8050066a3c001c24dac400120800ad90581d080c0088f6950000f08068080141b001100803a08000c10ab27c803208011270013e880129eb04c0018080745d000f34802e08004fd004a88806e087ef55000154802808216490001a48044a2f2cc001008201670000fc803c08001b7b1ed3c80a8080062b002ebc80565bfe1001000800dff014bb080da99cd9c0346080092b25a2b080620bfef4024a,
  0x8020a1001bdc80224ff0500038080022d07286080d80800f2907db10820e04572c0144080006d1dc8bc835a0813b610004c88060080067f288e8880d20c7c44003e029518000c07b260001c0800061094ea8804408000fb0417a0803c0acea53000008800608001af0800277009c45006008033d301dc2c80580802113000a2c80380800ffd0fdb0480c60800a674720f080240800d3f00371880184ef0b800e40806193003110801c04561800aa08e86e500005c802e08000c508002c501ff0900326ba5a400f6088690b000028800a080008b080030504fac50018083a8bf00017480ba080001f08004a30cb7010002267374001602bb30013401b7a8001e082065100007481a4029e54000c080013357d9ac82da0597a800c208012730073ac803406561c002a319068001a06488c00240808c81002af48166dcf170000c0841e7b00022880300818d9d002718805a29fbd400560818e1d000358826409d5d00220,
  0x4b6000000c0800e9b0024188044823d200052081b0a10000b48018085ed110001bc80380806db70006a4800a3b49a800120800be9057a2c80ae080319100e238805a77736c0056082a71b00087880343a2b40002601b08c0006080658f002368803a083c3fd00006c80080800b230126c4800a0811a3b000e10808c02ba48008e410844005c08015c502131c80be08121c1000c788102080988100b1cc8660080452b0219cc801418016c01bc080a53b00da14807e1cc3d8001e0809409008144801008026c30035ac80080aa434005a01ca08000a0262d4003208011a505f510802e083f8290000fc801808001e701d76c801e080bd350029e88024080031d004da080680800aed00323080284afac00018499a70003208c01f900001c803a100006b05da98800c08b4a00026abd024003c08012b918617c802814f064003c080009708001fd02a9550032098ad00030080c325001af0801e,
  0x80474d002380802875cdb0003e45605c0010080002908954480448efc940034080015b080035901f735000e080074501c5c8802e044afc005c0833ffb00004c80b2080004704c770804e056274000e0804b0d00a838805a03b2fc0012080139110298080a2081d82d0000f4804208000f1080020b09dd09000c175160035a047a7402e62d636001400800ddb00bc2082200807ea70049e0802408014a1036fd8800c0801c8100090080320db58c001e02f86000062813a40082080030101be10802403fca80006080040916899c807a56e7c8003408094a5000c6080080801b25203290804e47476c0022359f1000080800b1129fd2080300800edb01fcc0801808006dfc80630800408005030050888018312198006616f6a4001416420402e208783cb000020838408002590122d881fcaacee0010404ddc80066080029500697480060800061080013905c141009008220e5000b608010,
  0x9fb380064874c20000c099c48001208010e7164de480389b764c00100803373009e6480621adef0003408014b1193218826a08002ef06ebbc830e08015d700cc68838208011391cfe248038080038f052dcc80a6080e131000228802408018d71189b0801808002b309dc808074092946f000028803c0801cb51d83a080300801c550010c0803c209c780034080013d08001fd00ea6100125cc3dc012205d9e80040080075722456880389ab63800180800871008f6880341458f0001a0800b51001f7c801e08001c1008480804e08115f9000de4803408c2440018a20504004a08096fb0016b8803c0800443006740800a1d9934000208040f702a8c8805208002832057dc829a084600d0001b0800609cb52d00000c85cc080010f43e9f48022029ef8004408003730173e08022080022d080042501e6e500140827e23000704803a0800a6301110080e4081aa5b0007f880021360e4004c080a7570017048002876c98000c,
  0x8005b300891c805005396c0016868de8009868e528024a0af9ec0032080abfd0029e0819e28b29c014e1ea9f8005a084ae0f00006c80fe08860ad000128804615a7dc007a0894e8003a08050fb01794c80440803af301769c809a52a0e8013e0783e4010a02ec88002e410184001e8e44c0003808005ab025490804e1ddc940034080d8a100012c80360800f250a12e0802698ee04000a18a08000320800b15002b3c80e204c78800c803053801c603732c0198080832d000a14800202fd98003401ae20000e080289f0007cc801602e3380020a009e8035408022210c9430818c01e57802584fad58001c0857919000150804208001f301a13c8026ad6d20001c045a38000e22bcd40006080016f02bac080780235f000cc0c7838001008011a50170e8801e0801ab90051cc807a,
  0x801d350028b0801a081574f0000dc80460287d0003203d9dc0028080876b00074480c608008bd001a10820c08037490008c883582c5b180272082cf750000bc801003ba2400026f8900000c11c9f800580323b800447917100096198994000a31e1b000900800665003e1080560a26d40036080061f007028805e031f44001499aaa40004034b2400565b78a000348b7dd8000c08003b900f66080780db630012008190d3000690815e0d44a401260217b804fc08068e10004b0800c852cd80020080d3a50005a8801c0817a4f00102080140b28a63000008801008000c107baf8800208016c301ae64800c08001b7010b5c8024080855d001f948004741b040008111d54007c0738e40012080030101b78080082c9890000c080015d00c158804e042a54006608004b1305ad0808e1d688c002408009352af774803c,
  0x81800d0004b4800408000ef08008a501595500c60844d89000078804e079c14050406ed3c01d6080d4690010888016080dcdf004be48006080014b00e6a08078080321700cf3080140b5dd800fc167db0006042fad0008e0219e4002a945ba00014040778001c031ec000d20802cff004e84802650381000060e9bfc00362c73680006080d0ab0014d48036080089b0188e0804202126c01d24a8f08006e1debc4001608001b104b8108008079220003a08006f7678ad4800c1124ac004a08085fd000b8081a4a6638800ea01d89c026e1ea938015e9625e4001c0be0440042080045d0057908044086e09f000038802a6669f4007c06a50c00ec1fcbdc009a0ea3f000ce31bb8c001208082b1001ed080100813e91000270817c0444380052080061f747c3c803608002230429a880327cbf5c000a,
  0x29847c00240801c190007ec801e0975780092b4e924024008057ef009e0c800a080036d0057308018081a6b3000660804a0800e3b027aac80180804a810032fc80300783d4008a090598004008004cd2b9ae8802608003cb009ac4800a675138002a0804b31003054802a02556000429db444004e08001334aff40809608001b105004c802402b59c004e08043eb0021f080120800761090dbc815808000e53bf9e481c2080240b04e75880600800fd1000ed885fa080050304f54c80820439e000020804633014df48028080089b0061d4800608018430caec0800201eb540064086cf730001a4808a04b8a0000652c914006010e7bc00320c0df000345e4b080038080139f311038800a0a0c03500000c801a01c6900004174e28001e313e840014273704019e0a9558001c08019b5000a50800e14957c005808032c90094ec80380e4ca4003c,
  0x80266904dcc4800e080092b008b28801c08002230954608062b5d20400780605cc011a08002b3025348801c080080515ea00806e080184d000b2c8058080161300194482b4b357540102820f8800406a3698002a081503500141c802608009a35bfdc880be01c5e4002608020a10fa4608124351c7803720897b2f00006c80500801bbf040da4801808c62400221a30a0000c0800821475d58803c08018ad0efe50800e21f7fc0036048ab80064db2a0000320802b6f00491c80c404a3c400b008079cd008dd480220807f39000f90801408012d10068988088080078b0148c88026080430f0016fc806c08045ef028ab4808a0808641004300801008039230004e080ea0daa6c010a08005512f9768832a085d7510000c48010110e2c0054080018d3a31ac80120812c1d00031880142925d000c6080091d00fd34824cd66f34004608000ad3ea42080d80481500006b34b4c000c,
  0x80394100681080080628a0002201a6c4002608004eb051c7080309c9a70009c0803481000ce880282cbd5800b4059700005409f28801b80800199081c38827a0299ac03de08007d3186a6880d41aedf000a8080010101fc4080640802c7701564880200804a3901767880241c2730000a080040702817c801e08001e708ade0800e9fd804008a080ea4d00031080ba08020ab069f2c8028081d453000264800c080033d08003970228e500360834c3f0004f88006158c0400f802979400066259600022080392905705480020800fbb00359880c0080079d01e77880100a09f8008608059bd004dcc812a08019490432d881520800fef058ec483bad4f5c002a008000e9024f80804c08000490e06288030080047f03c4c8802001b4b8001c4d5410002a080955f00acbc80480812dd3001d7c80600d8aec00020800a85001978803a080076d0480fc8038080d12f00019480760ab8e80012,
  0x8086170004d880ac2e8300000c08207bb0002b8804a0801b550312348034288e9403a412c464006002de0c0324a27b44001c08000c50e0c7c80260810729001c288022084d425000264801a0a2ca000040e590800120803d2d00111c802a0804e190003608008080120d003890801e08012b5353edc805803e964000e02e438003a0806fb501ad9c803c04545c0012080349d000888809c080006b0b4fc0801255ba14001a1b01d800180f7bf80088080010d590748808c559ff001d20a7c6402b228528800420802add01188c8500026e1c001610bf48000c082a400012080b3770005c4806c0801dd704374c8008080366b011b6c80ea080091d003a608048080238311011080220800745042b04802c087b5c00242a09ec000471b89c0020080172700e6e480600807a2d00472c80163aa358006c0801b9d0014a080440811cdb0038388034,
  0x4b3e40168079d7c00245b47cc003608036b906d4d080320e5c3c00401440840210057774030624a980034208000170de44480020804a8f016a08801e083b915000064802a08009ad004298801208002e308005f3005f3d0022101100002c933c2800040290a000300d2b400002132a4c002a1fc108009c0814be1000f508018080065b0338808096080062b02ca348006a1e708000c01da70000625847c00780801fd308f6d4811e080051b26989880a808001bb0169c88104096a64700002080b20382d4020a08c8d19000018836e15e1f40106845f40008c080c8b7005f6880463a0f4400500810edd000694801e08007bb1586c0802a08002a100efa48018020c54000a088c1850000488006d564ec000608014b7001b308008aa7700000c078028003008022bd004388801697791c003c3b9ebc00fe08040db00180881c8,
  0xab33800521f3734000c0812fe500444c8018081fa35000084801e2e74900018998340036608457ab00018c829631c708002e0801c131316f4801202df4800242169000038080b1f10007308118c8f0a0006c086dacb0001f8800201c534002a0904c330000108046080010d075984806007938c00680a23f4003029e6540058080030100de5480384448ec00280da43c0026090208003408000df01cb30805a081f9430000e480380800ab5285794800c0800a6701874c80ba0803c4f009e60823202385c002c05ce1c01e6080005902dde8855208011812287e4801e4ae28800160fd7f4001402dc4c0022696a20001e07caac005608001cd00887880240b2070000aa583f4005008003130088cc807c03263400180806b39009084802c1865ec0094080cd510023dc80184ae9d4000e11af3800fa,
  0x881dc004808000c504bdbc805a08019cf00850880c20802a13007edc802a080156b0052d0807001daf0001aa6a1d4001e08065930014c08016059fc40014090db9d00001480640a6b6c007808002655ba6948002080067f01ce50801e0801a7b06a00c803008003c745fca4802a0828a470007c0801608008ef0035dc801804854c001401c0e400a26c7b68000a3702e40012080020b845640807e08008bf006b4c817003ac9400420819787000b608178080154106fc30818e0806d310011fc85b204b7d0000a03c384001e08026d50b9820803267e4f400280800517593814805051769c005ac0852800123b0a7c008208005e700bb5080208867b00016080329900840c807a0633b0002e08028f701638c801e1fd538002008097b10037a880be0915e40014080bc03005bb4802e01a358002028bec80034080e045003db0806c08000a708001bb1660990050,
  0x80028701a31080500258500028080033b005be080485c8ef000960cfb1c0012080013d080041b02ae41002a0803001002acc809e604e10005ab18f8c000c081c30d0015ac80240326ec000a08002cf335fe880d8075108004408016b500755080b28186ac006c0c5de40018080111500a9d48006107f5800060828af300006c8036d5d9e0017601f1cc0660081debd00022c81b6080092f00a08880120805fcf00aa1480181ad4cc00220319b00020048cb0004608016af0013ec800e0801b9d059af8802e08002331d0a24800808002392c08dc8010bc3c4c001a08027170bc7288016c4a6c4000604737000060a1d0a500000c805a40f8f0007e08018d1002e2c803608297e5000888801a0800d851da3bc801e0893ac3000118802808000e90552a8803c847dd0006c02b008030e2707540096080075100aeb083720805fe7001d3c804e01cd900052,
  0x8029750d5174801e10bf30001427cba8005401afc0004c08df84700007880149b7d00002a31c94c000a876eb800bca4dee0003c04fd08002a035ca400d00800191011544810208caa41000030825a9c7fac042c0800f3109be6c801e047bb80090080425300518880100800c07004de8800e08011d100bcb4801e10db90001608001a5009dd4801e05bb7800180894757000018809c100001d08000952d9c0100149288880028080006b47ca78807208001cd080048101113d00980805d95004754805208001a3015d50812e080158309beb4804e080061100425881ce043afc0028142fd40008c3ccf4008e02c1c0001208053f30004bc800c08000bf080075701fced00720802e790004e080720df074008a0844d4100007880120692340042080021d0201008026080c9af00205c81ce1d115803e408000e908003b30194b1000a182b4400140890e400362e8db8004c,
  0x9843d800de080132d0034d4809c080228509992480f008020ff04a82c800e039ef800062948e400dc080102b51993c81a40a7e14000608085004aa08008c30063e4803850531c0154080c3250077948026083fe09000058801249681c00120845bab0001f0803c04cf58003c08005fb0060a0800c104708001e0821b4b0000dc801e0801ff3000eb0804e0800ce30059cc80700807b7100a26c8050134df400a0080079f03771c800208007c30046d0802a44169400461658d000060804ad503375c8032089e9b30000a08016080022d0abbac808012b614001e08011e7004268803606d30c005408ccd3300001c80ac,
]

theorem S0 : RSFrame.seg 52999619000000 52999619997424 0x410400000110500114000114100000414410014410104104000000110414010004514004504004504004510510400514414114104514004510514504104510514500510414114510410014500514514504104415555555145515545454514545514555515551155414415154555114545555515555545514455554514514555505554555550514514105555555514515555554545555554514555554515445555554504555555554514504514555515555554514515554555545115555555555514545555504514514515554514515554515555514545555515555544514545555555154555514555555514514514555555555555555545555554514514514555515555554514515555555504555514115551555555514514515554555555554514555515555554555555515555515555545514504515554555514455555550514555555555555555554555515155555514545555515555555515514555555155555555555555555554515555514554555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999618991808 0x0 D0 7532 = true := by decide +kernel

theorem F : RSFrame.finOK 52999619000000 52999620000000 52999619997424 0x410400000110500114000114100000414410014410104104000000110414010004514004504004504004510510400514414114104514004510514504104510514500510414114510410014500514514504104415555555145515545454514545514555515551155414415154555114545555515555545514455554514514555505554555550514514105555555514515555554545555554514555554515445555554504555555554514504514555515555554514515554555545115555555555514545555504514514515554514515554515555514545555515555544514545555555154555514555555514514514555555555555555545555554514514514555515555554514515555555504555514115551555555514514515554555555554514555515555554555555515555515555545514504515554555514455555550514555555555555555554555515155555514545555515555555515514555555155555555555555555554515555514554555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999619 * 1000000 ≤ n → n < 52999620 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999619000000 52999618991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999619 <= b) (hhi : b < 52999620) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999619 52999620 RSData.cov b hb hlo hhi
