-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999595
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:26:22.865593+00:00
-- url     : https://prove2.me/submissions/db37df1a-edfe-4b85-8dd9-58b34ed9bdba

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999595. Every even n in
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
  0x816b9b000ecc80760e93100006080999b002bec8002534940005a080017f011fbc80281a80ec005005a94c003c08003770746e480462eba0800480800cb56b167880920800c25002f2c803c08032e908188c808e0861ba90000f080860d64bc001c080b46500159c80b0080a0f300110c8034080976f0001a4807a059590035e2cae940150517584033208057af003fd0802208024df00069c80120f81d8003208ce13d00008c807c097e54000e09bfb000a00800d6903b6d0803608022e501161c80800a51cc000c080085d0ae50c802808007e10d22f480060818749000270808456c688003202ab8400780819b350010f48054080197900997480300234dc0066080047f619420803008034a5008780801217c35c0022041cb8001a080018d1c55fc80407435a4004edd04a800f2082a13f00007c8082080c775000120800653003400aa080004908000df1470811604,
  0x804ac300042880460800407003b6480505b73240006081b9470003b08034084ab07000168804a08004a3057ab4855608004cf012e58803e033a3400129ccea8001c080144d08be30807a28add4003a01e9180018080490d02269880380802b7b01002880360896341000034800626f3b00006a5557c000408c0c4001e08004bd003960800e1402840024588f740034080059900bb44806e024ce8001650f4e4018e08003738a9170802208008f5275214823608001d30364c08016080024100bd84803c0803145061644801408127d300034c80881c8e7c002a0df110002c466a48002408011ef0075d0804e080058f21ca7c80d22c15b004f00802add0c80d08008080009d035d40806c080e8e5006fc880040d9f20000c0419e8007ea40b8c003c07d3ac008c52150c00a008010850396fc800c08033d300a68c802463c7ec007e0307e00032,
  0x5e81c00280800cbb0747fc803208022750041f0801201ef4c001e0882289000110802a02858c001e15914000180815c65000890804e084689100005c803a080164f0430808020037540001e0caaec00060800b150033f880160804e5300074480143b126c005a52ec7001440800481012968828624131400800858b050002ec82460800cfb002d50814209e82c700000c8146080013d982cc0800a029ebc004a134968000a08044ad029c1c80060801a3f1ba0c8801e080040917e59c8038184bac002237eb58003c08000b301eed08072097ca40114080008b01e81c8002d87e80001c08173a70000a88066080326300a9ec80180883bc00620722c8008402978000dc0801b7f002f288086080a83b008a0480ac08003f1080059500b96502760800425340d28c06810b658005e08065710002dc805c044624001809f73c000a08003c7003b7080260823df5000434801e,
  0x8003d7051a0480220818589001530800608002394c415480021000013517e20802808bd901000090801e08043b5002f04800c06fec40026080051b0047b080820809f7d00036c80ce080020b6119f0807208001fd5dd0e485340f2b9c013c11810402062e9c000034568218008a34392c00720800a63005ca0807e08a9fc00061c5d98000e08141d9001d8480a20258280034080214100a470806c097338001ed0a28c004a08afb430000688060080755f0002a88040080654d0010c88032ceb6c4004c080332500279c801e080143b00ab90803208003291114e4802a0801c8006a100001d3eff048002087b5e70000a0801815f190001c08041ef00301886ea0aa9adf00000c8276055a58005608001a505671c800a0800a7b001818800208000c708001fd1bac9d000a08000a7080013904dee10002080fc41000164801008000d3571adc800602ceb0000e08002a188c2c4805408b8f4005a08030b9005968808a,
  0x8c5917000014832e08033350148b080246756d800089394b8008208001d30bc3c4802c3d57b4001208004636308f88058080041b3d3f08800e080189b0071e4800c0800313006a0c801e08002a1011db88096080b6d70004dc80f615d420023e08011ab002574804e08259cd000108817c080022309f31080fc0803821071d28800a0cc924002473161c001208016130069a8805408005c91402b0802a04e5c4000608000671dc130800818e3c000660801b73020cec801e080013708001bb018629001208005111b2c44800408000ad069ccc8134080085d00ba7c817a0800209080033b01ff7102f2067014006e5fcb900064080429d003cd8808402a0600072081436f003864803608014e30144908032659524002e080097100ab30807e080033500465c806c1e5d24011a08005031d99b880aa0315ac008a08036cd003fe0801008020b9066f008050061f60004608004cd1929b480ba29bb6000386b23d0001e,
  0x800115073de8801208008f505886c80020808369003f20800c08167cb000928801e0800527003cac8006026cc00010080002b08000c50b2aa1005606d63c001c080091d002c7c80980240f40118081576d000b7c823c82d6fc02b008003d100468c80021bca000010726f60002c17088800460802ed30008648042080c7f9001f08801e03066c0014049e8c0006080078d002ed8808a08207a9000bec80c408007cd00285c816a02da2800942c3910005c080010708001850428390064080110b0078f080480800dff04e1e0801e9ec57400b0080100f002f248006080a3870005a8802ecc56dc000e129a40000a0801223002334800e080016719d2d0802a08005b364067c80180415ac00581ad3b4000c0bad1402ae0807b7100633881ae2fe11c00484f4a9c00240812e270020ac80320802d4901fbb0801e086ca19000164802a0800ae567e9408004c7183800e436ab300152,
  0xa7343300000c806c0800ad90a01f4800e080d549000ef0804601cb84001e08006f1008088805a029fc4004a0b582000520829611000744803c08200f50000b4800ed96f7800e20804b65001284800c08005d178b51480f80800c2502d6a4817e080028100dfe08168497f100080a45c9000480ba380003408000e522de08802c08006cd83fb40843c07480800840808441000240806801e31000b8080df09001200801a080108507f034802884bb44000c0800083080017b0a38cd0002088158f000020801024a74000d40801e8908a598800a924a14002c214ffc0006081286b0012208030caffc0002e020de400d20593400168080016700b0d0815ca112280002068ddc002808000c701302c80bc09e6bc017e080238f003bd081028feeb402d608018d702ba40803808000e5015d9080180802ac5016d208040081374d001620802608028c10006048012b7a4900034,
  0x319808001e026d44002439de0400400800151013194801a0803bb90020508178080013d16a6a0802c08000c5080074f01ef89000c0800cbb0631f08070080107b2d789080d407265802380800b99018a9880660847d3700024c8054107cac003e0816949000b18800c02b870002a0800829c08d8c81980806ee3010d6c829e0802f570a6d70800206cea400586bf1e4014a2995980024080e351006d20801e080078b0db7ec80200806caf0024048076a5e1180038047d68000a080b1e50014948050080067f05182c80240803599002f6c805e33a9b000da080a06100075480580807c070173048206080032bb9d0a0802a085ec0300006480340808b5700660c801403f4dc004c9660b4001a0803fd3029410804e080a22900079c867e023188000a080010f015d5c800e1191880096080030100622c80a244d9c80030080062303d6b8800c8ca500000a080207d070134802a08025b101d3e8805a,
  0x8001df0387ac804e0804e53000a18802a0800f59001a2c8012128660002a080044317672c813808002bd008f9c810c6c17f40044080079d00a96c80960841e7b00017080e8080052f010a408336cc13bc005a0801ec1059ee080500f4b80001c08008e10af2a880aa09276f7000014804808000c101c84c8094607b9c01fe05514000668e30bc0092080142f00d0d0800c694fd800580837867000198801a01bd5400ba08004c75947a0803008001d3030280802208004fd0275f48002080013301f23880281a4a98006808803f3000178801e0802e0700217480f631fed000be0830efb00039c82300819dc0064080384b00249c802408020e701872c813e0802ddf00a5a880b60807eeb001dec80120b76f210000088078080f7a5000f0880640aefc000660800f7f009e34813e1230d80086065a4c001e08070e50073d0800c0295480018021c38005a1e1594001007e7a40026,
  0x9a259700001c801c080315d010eb480441824f400282b2abc00964521d800ec080cef5000200815c23f4e800285c0fe8003c080112d051a808006080321d06fccc808c12c94400d632a390002a24276c000608012b30197d08066259c4402c60800cc7004058800c10c8a0002814a2700060080121f004830800208c874d00007c800c0802065005534802825e5c4006e98ce58015a10890c00180801db70064d48042079c20005c0350680088080110504e648802c080022d0800239014b010052080129700ba3c80321364a8001c08003fd00d8c0814a0802173008574800c028ac4000e082ef3d000068806acf218402fc01fe5c01ea08000c501cf38818004dfb800080800925004268800c08012bf0021d08010621f30000e08006d304d264801607d6e800720262a4000602eb480014080001711d9d08036080545f0355cc8048,
  0x801f4b13b40c800408049d3001b9c8128cdbf1c007c0805243001e6c803e080618701f6d081d808007450136e0800c439bd800b40733e00026042a3c006010ef2c006404b15c010a0a08f8004c299820005008050ed001180802808001f71ebe50800808ebe0007e08007f700c43c808802fea400360ba408002c2852b0001e08013930011a48046080188f000f48807a16d9ec02143fc7d40012189d6800264d5dbc0052080023b04e31880140800f4d004ab08040b75eb0000608038dd04c89c80c60837831000108800e0804ecd000854804c89ccac0240046e54011408007d30ba324815608001cf02367080200722500006080146b2088d4802a01fab000462c20140038a1933c0040080091d72a5fc80200802063002dec811410c19c03ae0808a6d00a2b08034080215b01b6a880085b55f800121fa02c00c0,
  0x80ec290001dc80ee08000c1032340803008001cf2842e083320578d4008408017950625348072080146f00869083a04992f000080a30c0001808000ad031af0801032a2d0006254ff040010080026b080064700b99500500ef9440028080c7fd0024b4800e0800b5102dd0080ca09c7d400140918d4006408003591617b4801e080035b0155408002111f94004808004931a61048006080157f02792080220cdcec0036899f700098160e40002a08049e700185c803c080538f0177bc80160be0080038053098005a44d3ec00e803bab40138045c9c01ee0800833013318806a0800277029844805a0be80000ea89ace4002c8a5044008a103c40003008031c3001520802a03799c0046080316101158080080f3010003608039eb019354800c0809d61004bbc80420282f800220800c2f002c7c80c608001b10262f8838684b5940078,
  0x802d7100c834804209fa38004e080025f017c04801e5e6260001e3af56c002a5d2eb0001e0369fc00c0081855300071480321b199000460677f400060894793000018800c080045d005280802c0834b230000588058088f49100010882f40868fe900003080ba1943340044785a340292080f5db001590819eba9aa40006080169703b8f8807a08853bb00001c8114080661d0017e480d603dda000143cc268001256ea8c000a07f8000032080061f006cd4809031673c000a1d80c80026080076d008fa4802a082d9370001a8800465bd40000e08013ff000de4800c1496fc0036080052f5273208034080083fd3d44880084fbd18000c086b3b1000050809008065a5000470800a17a2040108080028109bed4800208000c1326338800408000f102d0c080620691e4003c3610e400be08020c3087cd8801a1ff85c005a2bffa00042,
  0x800c6d002dd8802c025100004e0801cf304153c83b808005bf3564cc803c23540400420807ead000378800c04f560001e06156c000208002cf015620800a0800059080008308b97500020801307001348806a080048b0482c4802a080474d001560800c08ff12b0000188030283b4800120801319001be4800e08025d9000818804c0800049085890809808061cd0030a0805a0813df90001fc8046029e2000429000e4000c7b5b74001e516648000e0803dab00199c807608065f300c3c08032056e1c007808072fd00b1f4808403cd4c00400800269022104802c0800a130039ec80340801b73002ebc804a08255f1000670818c0801885177098814a08003ad00dd44830008004e100772c803008003df010054807c08004250cc1a4801a0c9ba8004608005f300e40c801e1ac2500098080009708faa081020800281080035b00bc85022e083b915000100807c7cd088000c01e1b00044083fcb50003f880060802c87043eac8010,
  0xbfe4c4017c080094d03d66c8028427d04000e0601c0001c0801f750051d8800c083f11b00033080260662a4003a08000a32e5f90800c34bb58005c0ce660001246793c00a8c8ebdc030c08029f30006f480fc1008dc0334080006b08003df07866d0164080179b01835c80043180fc00122bae80002008004a30ac040802408012d10aa30880108c80680030cc6b28004271a8dc003808016970c6ca4803cc4c5f4000a08021f10008b8814a722f1c0078080026528ab7480440804cf1003d1c80420e54f800040820cd10008a080504dd5c0001c0bf1a8001e080002b0738fc804807863c0008080121d001aa48058080012509e96480960805fbd0005108048080002506cfc080122c8b2400b60800283009790807001df70004e09bba4003e23d6c8001216957c0090082101d00034481500800257080071f007275039009aaa4002e,
  0x8dfce4001e1d3070001e2b889400320896d03000070802808002770186c08024042dc800540819783000750800c08eeda10000188030a8b5f8003c3694e0002a03e13c001e7ba1d0002c08008590040e8815a01debc006231a480002808005fb02aa5081861be18402760800e9501a3b8805c080606b000880807e080e1b5003c64800a08018fd006f90801e080348b013344804e03907805242d78700006083444b00026c80120802add00fd60800c08003970047688016081227100149480aa08008dd0049b8803008003a10101a880281d1e88001e080006d080037707487500180800fa10a5aa4808c0a1d1400420800133076b10800c4beae8001c245b80005008003a9046820800a08021c70006cc807802772c003038364c0078645a44005c3be0fc001e305bd8000a0800101661d7c802a13c0b0005601bf34002a08000717a20108046,
  0x999f64001608001f708ee60807462eaa8000a0803d73000b7c80140801159381bd480281511ac00304e279c00186edec40026048ad000340801813000e58804e03968400b608010510089e080be611094001e04411802ae080edd90050e480ac085e3af00003c801408009e3003d04805a100010f1227f880309feee8000408000a7080018d0a8e710006081ad5900011480865f06f800286b0e0800600806b0f00f678804808004b101a568802a2f9754000201b4a00010080108700f78080540358c8005006365801265ab60c04920883b8040808166c100296880520866b450000548012026610000e3d2fbc005a1456a0000a08077d5015264800857d79c001003c68400a22231e800145c431000280800d03131fa080540806d730019988072b8269c001a0e3fe00028267d500006088a7c000c,
  0x1c51c40040085cec00060800e5d009510801e02c8bc00265a3fc8000a08175330024848006081fdf9000e28804e08a1575000024804e08011ab0b5d10800808817750000e0807008000d368970080800803ba50052008028087a79b00015080480328200066080799100192c804e46bd3800120806023001134802c08002f51b12d4805a08003f5083c7880700803517006b2880aa080452b00e24c807c046b6c00062908500024145398004e3c7ca400185577cc00e40801a2f1584fc81620596d005b80800313080038f01c441016e080020b016dac804408002a102089c80060955d000180800377060ee0800c080a04f00116880780800a49062858807c06e9a0010a020074000608003e5010b80801e0810a110001cc80340581f4000c080e01700071480240802027016b0c80680807d8d0148cc8024081b0b900017c80a299cfe000d0d108800098080562f022570804808002f5015640853a,
  0x40614004a08a6280054033f8000540800419020668803c543ce00012080134505c8b480540801849020a64803a0464a0003008004ff054240801e080005910a5a4800808007f700418480342d8fac006208000712f06a8801008008e9004ed880140800c0b0d8a00802208013c30010ec80c808f8abf00001c839c0dd68c019c01c074003027b13c00020800d2b001bc8805821ebc8002417e860009002fc4000080800049080038f035111001e1a1a9400a808af94900002c802403e3ec007c08005930dd1fc801a9db5b0004e0800a8b31c90c800a080143312b280801201a9dc00801a4aac004608ab45b000030800c0802d6504cba8801e4509fc0078b8697401b2080006514a608807e18e584047442944c037857a43c007c4f12d400120803ebf010c98805a080008908003c702c2a50002080957500188080060801c8100675480060802b3f0015088006,
  0x17221c0022080172700330080620809275009cac800a0808f7100a278802408026f50019208014042788000a0826c5300009c801a085f5670000d080123bc7dc001c080002508000a71809fd008a080549100120080243e67480038083df7b0002a880c03b6a680012080011506688c8192080e34d00088085261914b4006c0800119023754805608409990000b080049065b80024081df270002a0807401c1380022b63fac000e0814077000248803405ea100030080044901af708006047a6c004e0801aa70066488030080048b09d1e8804808003df04db3880a201b174001408011a110d0cc80cc0bd284000c080025f0180c480280800eed00792c802c5a0a5400280802e03039e1c801208007c34f488080440805999004df880e4080036d135eb081a803f8a0046808033eb0013b0800c3be8a8000209b166100001c801209aa251000010801e0800abd04e1dc80120baef000760803e5703c4d48264,
  0x80971500cb98804808000c509fc8880880db888005008056750017c88022293e7400146148fc001008006492c580c80320800a8b2b1288803408004e100465080080800fd300fda08034080014b2cb1b8802a0811e6f004c74817c03cb0c05bc080004f1cdf04804a0801d4b0ed32080400800529009a20803e0803ebd002f4480f00921c3f0000148070080012501ddfc801a0805ced01bd30806a0803bb70005ac8044080e6ab000ca48010080175d00b19c800c6d86fc000808271c900005c8064a66af400860803a1f001e6880ac08451210000608038080207d0340d08034081b7af00088880128ad02c001408008ef00427c805e0815d570002408024080968f00589880e60454fc00360801d5300b24081360800257080040900f87d010208012df00141083a808167d700210080a2085990b00003c803e0802ce300494080300804ded03d36080902329c00018394d300004769e480246080002908850c806208015c50eb9b88114080025f08002a50146310066,
  0x4345800240800469661e3080300995d00002c6df54003435439c00b608001fd0540f8804c2d8ca000c063bca001e20800b15002e94845c52eaf4000422583400080800a938784648010080364d000ad480540800841764124805a0806ef300c2d080300870f0011008050350004f0800608008711a252c80040816f390008dc8030082f54f00030c804e080001708002810ccc01003c08001e72c67188018080782b000c78801e04145400200818ad90001948046080048b433530800e080737f019e5c80a062d5dc0020090b4f100001480340811563000354800c053c940074127e4c003c0d0a8400460803d1905f208801808000a3027408818c08000ef3bf100808a0a4013300000c816276f2d8023001f208048a08000a702163c800810b04c0034074514007408000ef08003b304aaed00580800fa700321c80020800557173c2080580bec50004808000ad06d920806e08001370f8d7c801e,
  0x8043af0052b08002081ffcf000f0480dc1b6234008c05f9a4007208001f305be38800402e0b00030080041b1e0a508018080037300f480801a08001df080057701246d001c0800ad9033aec80ce5573a80186080156701cb14803a2b32780002080107b00394c800403192c000c086acdb0000b4801e080118306b0588054080188f0010b080183fc0c0001e11a924021c35658c0446080052fa847c0802a09412c00460803cf101faa08014080b4dd00180880060802e6f0161848016da4480003e037cfc001008003a904743c803008018eb203ae480861b6a28000a93726c00da7bc41000341b1008001406fe200070084886b0000c0809209fc1d500001481a808005db01d3dc80e08cd79c0234080016704906481e0080582d00398c80300ba644001274326002801cc62000722ddb3c004494f5ac00040800b51001df48014aa785c0046,
  0xd7f38c00400b157c00145b0f9c003c080361102c92c802208000c50aa16080120803cdf0388ec80020806079006808830479a49002ee2a6f3c038a0800089123180803216455400a283fe58002e080013913605c801a08031270008188006088859b0000648016080044f0e34f0803895ea60002a083367d00008c8004080018d080027704f0a5000831fb340012955f100058033de000680835c93000830800608013d501ae6c800a0804c67002370801a02d59c00548d7f54000408cf04002674d4c000540802969012f3880280c38880006080359b003da480020813c870001e8802a085c7430000ec804e0800fd90040a88028082155900058880300226c80008024ad8001e0801349003f14807e041770019008008830880b0843403e0a8026a7aa32c004016790400120815df70000f0800e0487f400302ffdf4001e048e780064,
  0x801d950074a8801232e25c000a083d3a30003608012533964000e0801a93170920801c08ecc870000188024080120d00162080180815ed100093080922137040192080062b00aa7882dc164c50001221db1c00b275e08800140801367003500807008000952ede208014080006d1e6dd8805ebac8ac001a11aff8003608029ab009224800608026cb0093d0800a03087c002c04012c0058b5530c002408003350100148054394c44006e036f680016303444006c9ceb5c000c09f65d900000c802404b3fc02c0034c6c028e0605c8031c0e2650004208002091103dc80722040d80018080027708003fb01bd090002080050300c10c801e080019900d95880d0080247f004cc880180802b6f0069d88012a259f400a40807883019bdc803a07963800440800611008de0800a082a94d0000b480120329b8001408005810107008024021cb8005a,
  0x1124b001f808019a9001460801608000291af2d480260803401004148800603771400240800209030bec8040081439f0000cc804e01e498005c080033d8021808022080001d08000430860650006a2447000cc0897c3f000108801e0801e9500135c801808034af000504802a08437770004c880320800551006b2c802266ab90002c1921d800a008018a713a3e880480899e4d00004880f60e2eb400a464430c010e1384e801bc051d4000b80858ebf00003080f210e694000a45fdc8001e22056c001e2be7e000120801fa500138c800c0a706a100000c8014080059f039b6c803a080003d44d498802408010b105094080a4080911300281880701610b800540b7e7000720800d0326444481ec08005cb00b13c81582efc4c0004081da070001d480082e1b840066093ca000c6080556f01bb5c805e0d03c80080081c5dd000178804233c59c01540800f0b043c1482ea,
  0x8009c798ba6081d404b8d800ac0803865005ee080b008003010302008018036d10005808004fd00fea0803c17131800380800851044df8806a0264fc008a080033d109950806c17c3e800981ca6a8003a9966b4003608006a301bf18801ea0256400180324fc00542316fc002408013930066cc8054080169325224c80060803e2f0012d8800e045cac00280800815001e84803821888400903bde240010587d240054090b4c00f20311b0015a359454022a0801ff3004d38812a080abb900042c82c4080d7b100210c800c157be40006080016f01282880d208000bf122904800e2c39a80024080074b039fe0801e080079f0127c4807c080032b02723480060800b7b002d60800208008bf02b96c8018080a349007a9c80180bd29c7000004801008009a90703ec80360807063014c70800630381c006c081cab70000cc81d60e76e0049808030370005908150,
  0x10000475209e08008064f10001608019b102286c80082236dc00360800e7500f238801608005ab0069e480600854e6300030c8014080c8f90001cc80120803ebf0075b0801816c900002405a748002a17fee4005a7ddc50001e0812d2d0029a4800408000d308001eb014785001a08004cd03fa488054080020b097bb0806005ee7000d008010e7001050803e3db8b4005ed79868005618d9cc00228c26f800c80505b8012603ca84004c080719501920c822a0868f3900004083884d13f000020d25bc002204ccc800720800133012ce480a8080e4710001a48144231d44007208002390800241006cd9000e17623c00160800419018c008062080051501ffe4802883f0ac007e0802273002310800e02c37400300800fd9013664800c08385ab0000c48028080260b000c8480320802d4900675881422b3c14008c2b0d14002408018b912686c82d007619c0162,
  0x4b80fc002a0829719000068804c08000bf0462f08002089ac430001048016080058f5f54a0806208052450024a4801e0d2fa000700800b5d01bcc080240422280032a27624055e02594801480815797000e888212854684004e141578000a08000b501ed2c8050080497300038c802e080032b56104880300575b80032094ffc500001c800c0c463330000048010080181d00c9cc800c31b1d400060320b8002aae92dc00e01381e40024b3bc1c002212e17800140ace70001008001bb0112b080300f54300036081f9090001ec8024383c4c00740800aed0085c480100336e4002c08d4ecd0000448022080433700c4088050080349d008c4880e85a1e7800660801087010524812008009d9c84e3481560800de5003c30801a0802b3f000904809c4b1a840030080810500396480840f36a400180fbc8c004861c2a4008e08012b314ade084e0,
  0x80032b01038080440804a0f00cf5880ae082d7bd000274806456e9a400ec0b61ac007204d60800222f46b400380801139064a44801c08035c300066c800808004430077748046081133b0000f08084080063d033d68811408000590800101183de100200818247000320802a0802543082c9c804808266e3000074824c15a2bc00480839ae500016c80dc08001f301551c80ae4f2300024008044bf000d8081aa0803091002cc480082089f4004c1b50c4004a080520900953081060ea9fc0002c6c4a00016081fb5f00008480600882c9100003c801408002cf01fc84801ebdac90003a0667a4002cbbc25c00160806ceb000df880e4080479900b910829c06d768007008002e30318788008080f4030003e88034081806b00054080d4080116907f088844208016eb006174805008026b3001abc80240803ff10039bc800a08023030009d8801819a50800149d63c0000a080341b0008948030080021d01599c8008,
  0x8001f335c358800806db28004e08000ad269104800a1ffd58008404e0c00012089c94001e02cbe0000202383400360977ddb000010801095385000720800827002784808608027b906d0a085be0806fbf00034481e08e267c005408006417c8dc480463c34b000440800a6703f68880301fa7880018080022358a788808e082458900006c808a0805273000888802a21987c000608000df038388808a080080f010e6c801808079f7005454801e080011b080031304105900600809215001c3880020d843c001224e66000065dc95c004c080016703267c800c01ec3c003c7710e400da0807ce5009c6880580802a2500cf4880ce08070ff000f3480580800d8b0db5348078089adc9000024810406145c002e084207f000288801808008710023588062080c4870001548226c73c3802ee082d3dd0000b480320802c9305f84880760800b23b956448002090f18100002880300800269007718816c,
  0x8006dfae2ec880a2080243d05d3e4808c08077710066c486429b946800540593c0002208001b70201548044b87b94006406e7e40036080012505ae4080141497c8001c0a57e0005a0abbc400320811bd50001a88034080162504d2208060080156b2b6ce0800e2acc34004c86e3a4000cd1747400260800b652c95488052080022d0eac24802a08004fd073a10801ea68ce400ea080002539f18080060225fc000e75c5c800360811c9b00349c80340800b890023f4801802c454003813d104007c81a74c005608004ff2b60c087ba08011fb04bb64801e080026b02a09080440802cdb002288800a0800139045dbc80180800a6f0584dc801804f4640048036a7400020806fb500020080420358240028b98824002c0b10c40024080b3f900028c8016029d6000500797c0003c257fd800126d89dc00f004f634005e,
  0x803b230024ac802808009d9155d848252080056503a590801287f7bc001e080417b00a05080480805deb003f00801407b6b8005a03caf4001008010690016a480480d857c0026cc92680004080011905ca6080080252b0004601ae14002008006f7003464800a08001d31161f08122a5623c00420800f43021ed880542512c0007e0c1a53300000480044bf09c002439c594016a069e60000453bd280144080004f0cd59080d40800bc3024f688192025a24035a080224b030a70802201f77c00c604b240000c080069d1208e88036080079f0076ec81820cfd18001e084544900004c803608001c1010eb08006080654b003c34800408001a508007c300c7d500568c3b70002e080009d0267b480d222b4b000f2080044f086cd480700e061c00128adb1800aa025b44005208000a308000c534da91001a080173300689c803a080018d080043f00a60900480642a80078,
  0x8c9b5100001480042710ec00060801c81000e10803606d6a400300a1d6c001238dba0002c10ae88001c08018371aceb0802020ddd00042084867300049c802808004c7041514803e01d780004e099c6400360aef849000008802408068c500aaf082a6080359903314c843e081417d0000b881141dc2c0000c0803d91011c98812c08000470800083088991000a08065b901242c808a08000b3227dd88002080fbb1000afc80420800de700d76080225cf16c0042375fa800fc08000471282208030050700002a0800c89002364802a08000c55b0698806033c9d80036080008b03471c8066083a24f000660801805b5f0000c30211800180819097001bd8800601d484001207edf8000e031ffc0052080d4810002e880240e5dd0001e371bbc003c080065523a834800c0b7924001a79c370001825678000b208018d1010374803e0807f7900b960825e,
  0x80079d070ad48066180478004208385eb00008c800a0d3c200018089f0f50000908086080055d00c1b4811808192b50010bc80b60804919035638800a0800a676d0fec807a080016f027e008016154dc400aa757e80002e0802e0d0452f4801208011ab001800804a0814615000134803408010a351e61c80560daf98019806d018017e2ffe2c01ca09dc28011808009f70076c88156376464001421dc34000c8f6b84001676b5700030080008908006ad02f371004208016a900213c8068174284003030f0ac001e08000a3080028101e50100a0080017f310ec080a20801eef161b5c80600800527b6811c805608019ab0837508060080010f038450806408079d9019758802008020ab0019d880d8080092f0761f885fe08bc44016e0e70c0003c08003b9004ab880200800c07a17bd8804e081f58500104c80060212600088080353b01ac70800231e58c01741491d4004c07d58c0014,
  0x82a6fb00015c80380c711400585c957400680808231001604809408001af019bcc8002080d829000340800c0822ab7000ce8804c043350008a080007f080010d082ced001a03f5f80112253c14000208005150035208040057ba0003c12d8a80198acf998000602affc00140458fc00e20800d8516680080240800e9b12df6880f8080139f0180e880ac063c9004683c8760004a178954000608010bb00bb00803c0803929009f08805208000a7057594800e02b2680024082c40500028080660f36d400f00c88c40058080317f0294b480a202c0a0013408000f101b788801603051c003e0942ca3000010805e156e1c003208004cf00cef08084080612d010a688076b7ede400362e4490007a405a3c001c075d440006a97f58003267e31c0024085ce2b0000c481d408001e700c4ac835a08037c906bcb0803408430b10000d88032,
  0xe76dc006c080002f080003d056be5005208026cb008640813408001a3036cb8803a080469d0009e480740817c630000bc8010053034012e080554f000d00802a080025108a01480a80c6966f00000480120802983003958821008566e70003288052061bfc000e43cc78004c0801247067d4080082d92b0000a225234000c08001cd00d50c801e08006f7da1d08803e080dbcb00010c837014723400a208121eb0000d880140803d7b01e080803a0806db10004bc8228081ea4300026480147c375400220800065035550800e080046900727c8010093bc0500000c8072973d7000020820c8f0008ec80601787d4011a06ffe800a255af2c003a080359b03108080c60800a632ae7fc80a8081a459000c2480060804bd900b68880141543300004080831b002ce8804a74d4f400881c97ac0218022cb403d00800fa709d74c806208000fb01589080280815eef0002a0800e128d2c002812e9c4000c,
  0x8008cb003b70801a068894000c0800a1f02260c802a08002ab06d9f0805808121e10006c080980800167080025f01fc3100247c742801429ab9e40272031ca0005206228c002603131003b80c198001b2090134700001c800a08011d702c838809204a09c002808001a3030b4c800c08005e704307480026befd8002808001c108004a301c6990036080026b1dcc1c809607b5d0003e8d7444001208095570105b0806008008290051d0803c08030ef000b4880420801529004aec800c080149902720c8030236144014a041de802b608266a5000dec803208006a300b4e8803a0802fb30313a4801e0802ecd03b9588014180008b05f680803a0250bc005c2c4284003c080170f000b8c82620800665033fd881d6081984f0018dc80ac0c8ae400240800f0701e1a480680800a81018eec805802517c002408009e302c46c8048083134b00012c80180800c41a3020c80084850540034080037102a2ac8008,
  0x8007f716b774809201d950007808030d10281208022080355103d65c805a08034370253988062080592100139c80a2098ba89000020802403e248000647dd9c000a48ac08004403b81000f6029894009a08018f5007b908032092c2db00001c80ac01b2ac004281fe70006831034003b41d46080012080015b988f3c80348846ac001a08006a1016298802808000a7b99ef88084199ec000260822ae900091480de0801a87001ec880ee080708701701c80064bca50006008009490a5e1080540800e5706ba18805008094e10004b88076080207d000a44828208003b3028bd8804408024d70d46f0802809c480004e08004e1144b6480089f7b2c005a0801511006e60808801c710022e0800b510016a4830c08383a70006fc8006080fed70010b080fe0801505001cb4803408001510ab624805608018d71623808040080001f33c000803807823000180802ea307be208006080856300fadc8022,
  0x80003d08002871284c1001e251d2400720838573000120801a09fe6c001e1037300042087d6d500008c800c08000b30399348082080585d00819080b40800751010f0880d40800cb5017900842a08054f70033cc800c081c1b3000d44801e131e980062185e0c00220853335000030801e080219504adb4803208003a9080040f00c4d10004dbe62800c86698a8025c35b3e0003808006cd0529f080ba04b3c400300a520c000c2614e40022042b40002c0a31a51000008800a08002e303f834800c0801a5100aa94800e080594d000ca08004052098001e0801b5500132c80481727040090081138100032481fe0819585000090800e080064d1e69ac800c080025903101c802e080095f509e20851c082dd030001c8816e0800dbd1c42bc80629dcc48004808001e70110c880300ca988000a10000a757bcf480500805219001f1c807601e708002a0800e4b003c9c80260718b80018080193300b2a8803a,
  0x8028ed00989c80fa080023901d3408080270440023a0801e2b03ebcc803a08002ab212208807202546400960808ac1000d688006080e8a9004d94802a13a748000204a5940028082563f000aa4804e0801df50111d8801a0803a27000574805e08001c1051ac8808a080058facb69c806208013f3002870804c6c238800e4081045d00309080de08148ff0001bc801a0813751000be080901be24000ea08000e9103ab4825e0b137000c607a84c00ac0800c070088748042081e1ab0012488032080485900152c806401b8640224080033d0800493005bfd00520807973000c3080324d11c40052080398b0119e880565b737401269d9ed0000a02a4bc001e0bbf2000c6080142128178480a208001a302c0d080bc08001cd27e138803c0800cb33b1820800a08006df004614803c0802b270259a48080b40fec013840fe3401ec081f97b000ff4804e0800511012c50801608075eb019efc807e0704580024,
  0x2d7d4000cbd9c5400da1c42d0002a08015490840f48022020118005a080771d000b4c8020080007137f67c80588fbcbc001808000251000047c9aadd003008005810864848020081bddf0001ac801608015832e2fd8800e0802a83001174803408002650449948066081c7cf0003d88008088dacf0000c88076099ac6300000c808cacc3fc002829721c00780800a9700294c81560800065bfffb884f408006b9003a00832e0802abb059ebc803006db3c006c0650ac002c0800971001c7c8010183da4000e085c5cd0000e88048653ba80030080233300cce880100445f80006033a5c00680801ae301ab0c801e0800185177590800a0fb304000e02b280001c069078001208022310032348036080051592ef3880b04f8a78000609ac0c001001dd6c001e080341b0130b081d005515003782fcaa0004811c9500006b31e74000c94228c00fc,
  0x2969001de01a43c00dac43f00002a08002f50967e4805e351f90000e0daf6c000a275340000c08001cd01ace880a4863320000608081590003ac80ee080808d000a38805008088510001e883301e2428006a080040703b2a481c4058a1400a605c4f0001e08012cd000cfc800208008a5248c90802824fcc0000e089653b000044806a5cc01000c6080b01b00024c82d608003a90058f8802c16c1c0000c2b3f18001608011470af9d480322092180006570b74010608000e5080021d0c6c01004eb609dc00020800071084ee080040801c2700ae78804e0805b790191ac801e226380001e087c8400260444f800667e6334027c0807e7300034481ce023fc8044a0c116e30000048006083f2030003f8809a04a3f40006057858000608001c108e7c4808c02e16c00640801cc901e4ec800c0afdf400120800b1b080430802a,
  0x80d84d00175c8004080052901ef848036082f4170000a8802c0e77a0037003a1400114358a58002c2c02c0001edd5c9c013e082192300066880306f0fe8002402c260000a0815db70000cc804e08003b30131d0801a5cd4b400223277c8000210571c0060081101500139c801e02c308004008018552296c880180800fd9033618800e08069f70034cc80127276a800181cd2d8001c02e260034e037e54004a4206b00078080197900e8c0801e01e5a4001e08001f35e8bc8801c08053b901e2d08026c08134001e19a7e8001640617c0068086ed8f000094801e10fd9000300802beb00d550805a0a7614000a1588c8005a0d0d1c002a080ecd70016208026080e8a50001dc80069f3cc800c4a740c000260802ed30020a480a89afdbc0052080011908001bb088801002a08166db0000fc80140800cb314a344808a,
  0x831e290001d48108181464004e082a209000168800e08043bd000b9c84de080011b080016f022ce1032c084c8070000f8803c0800a7f039c70805a2a73c4000c221ddc00be09d06cf000018804e298be4005c1786f400049d46f4001a0828fe70006888012080dcdf000944804cbfa0e4001e664b00000e083b54000a33db90004208007c903cffc800c08038b7000dd4800e1fafd80018080679100026880c43ec3a0001e02151c002403c3fc00020f2c0800e20858f5b0000548036080118100fe288020080566b00086880b40800f7f03800081000801d89014a0080a408003ad0063f881f80875a5b00003881541894e0003e08021d7000cbc80580846ff30000fc801a30efc000540511e8014211d99c01200802db501fe54805408006c50038dc8012080003520203880da070e34008408014cb0e176c803c7d7ae40046080017b03dba88066bc50a40008,
  0x4103000c409369e10000188078d3f578002401e4b0003218615400762bbea0002c1c1ba8001c0802b33051810801808001c9199260806004902000962728ec00840e3cdc00120800b935901788020083d517000158804c055bf0001e17f1cc001a0d79c0010c31cde8001e2a2db4006e0800685024a708046081387300015c80301494fc0068080a1c3006e4480c40800175080020b00e04d0050078334005a080430702bb38827008147e300017882a62654d40246022b400010080008b3823e0802608003ad0af774806a080230904c800800e08017e10033d4800a0800175080052900c39100fc08011c3062a48801808089230001c88026100001d9efb7c80d01f1b5c000e0801a6b004a20800605dfac008e0800dc73f505880240802da90046b0802a08019cf000dd4805008005e700c4cc803a0800fa3003108803e08033790036748016081ee09000360800c08028d90011888072,
  0x7a9814001208002c501a8e0809803a8b0005a08001d3080028104f18501c80958940228224b5400761398900012247344002c08007730d197480240916a850000348016080002f0fdd4080908452e0026008000e51387a0833c08003c7012a48802a0800313018bcc8052080085901245080120801b8300f60c8006080059f00c84080780db4b0000c08000bf08000fb10ed9900300844257000048805a023ebc006e10e328003401de20001e0800e2756bc7480026d4f60000c080061f1ba02880ae1b9ea4005e080296508841080b401d1a800300802e790039a88014080013900d700803408004c7101e38800c03dc80001802c8b0000c080207d0016088036084fdfb0000cc80804835840010d6c104003e08002e318c770805a0800f5941e5c48030081f10f0000f480a01b666c00aa0800e71033e188010080007f08002e710c9c9005410000892a78c080f008096fd00b76081d6080096b26cb0c83a2,
  0x46e9c00320800f0b003d90804e080c13700013480600228f4002e189318001e0520bc005401d37c0006080022d080026904909900f214ec3400ac0800de700528c81f404ec1c001e9ad22801da0c995c048a0806b27000d20800e08130ff00021480180800b570237ac800a08000c70d8b4080ba0800e710134948012041bf800020807f6d000fec803a22deb000600802275048630807408088190009f8802408001eb02b340800c224468001c0e3c1000083a18a0000c08022a301b5f8804e0802a2500925c800c0443540016080023b050fb8806c02b11000801113700214682ba8006c0804ab1022d1080f603eb4400263928280028716298005a080079d11c73c8032080621d021550800c0328a800060e0704000c0806db700ffa480100873cc00480800b11006cfc802601e1d8002ac9ef3c00a20d63a0008e,
  0x8002b307806480d20bc638002808009852c7978804a09bbddd00001c807643f12801ac08002651a167080540b3018001208005abc63cf4804c06ea5400ba189768004401b590003c0802089003a188046080005303bba4804270a958069c0800199587eb0800e080028d08007c300707d002e0802f75004b78802cae3100006a06039c001808001f30bb7ac800e1abde0001801b4d0000a78e63400081b4c0c0030baf574000408007c9005364805c139d74004e080037308b7f08078a05ce0000cd500c8001208004430427e480b272b640005a01d57400027f7198002808075d1002b08806e092166700001c80de08008ef281f20807e08008e100643c80480802ce900461c83ca88ed8000ce276134007c08488770000e480620e5bc800e40548e0004008008bf211320804e081acb7000a14800e2fc5e8005e8b5d5c000c,
  0x4b83ac0054080015d01fb248084081258d00036c80061e8688005408002f92cf250802401b0a8003c080036d455b5080f808001cd19850082980803fad0213308002183a9c004c048a44005c073c9c036c08007cd003f8c8144080089f0025b4801c7e912c000c080e56d0000fc806c0b5734003260abd0014a0856eb70000648028440f3400180809e6f0032f4800e4d6960004001a160001e02a0240002080045d0c26e0801e080130d010a84800402775c0048068574000c0e4204001208000df0220b080d20800841017afc80360800f6b0c5b80821608008f551c36c80200800d8d42b15c807208039a1019f10819608000bf08002f903000d021c02153401d003e5cc000a0c42a800360844c350000cc8002d40c380012585a64003c080085d14624c80840810a830024f4804804288c000a08061c70019e08006080062b00417c809808020b9008fd480b4,
  0x8002ab408ac0806a08010f30181148002080038f019a4880525d13d400b008266f500067c80640803d9d00ea9c80180737f4001808000d30159e4800c080ce8f000d5c80025eee2000460804fcf00a5848236555b4800fa05ceec0014080030126ea0c800404887c0012080009d04ea208180080a0bd00dda080740825d81000b688018028c28000408022db0018c0802a080032b00fce48030080077900fcb480140802195000f4c8078320b3c01ce080009716bf9882e85a2f18006c0a8b300064113b98006208e1bf3000014802293ff6000060800511011e2c80120801ad71b1dd0805408011d1004248816e08000c77d29d481d60800b6f001a0080c0080015b0d2c80807059fee00006080aa95009f84804a080161500350080428b68ec00100800d2d3f969c8036080020b047c1081b8072e8000180814ae9000310801002b0b0003c0802969000a68805c08003f5018100807057cde00006,
  0x80c2a70002e4802a01ceb00070316c50001808007e1001da080a408079d5001438803c08003a1007ba080760800d4f087ce4804412ad740018080233502be34811408073f3000afc816c085215300018c8218080db3b000d6483a80802c410c338c800608083ff0007d0800a0800b230083f480304518b400560f15d0005e080329f05a44480240a2834001e080448f00e4f08032c53fec007e0d10b0001c386b68002a0801b310acc74805408011a70019448030080004317b104800c080078b00573c8036081b1c900037880b408001b108002d702307100200800d0f00c170801c08001eb020928802a0800a9f0553d48030080023900e6c4807408cb79500001c803609284d900001080ba080b6090094f480940801115144da48066083bdb90000a8815e08187af000214808a1ae8c8003cc26f800580add180000808034e10030d080240b095e3000008801202109400160800a210016c88038084058001c378c300038,
  0xa036d000240809f370001b8803a029c6400060800a93162c488036025a34005a0e3358004a080bf8d001b04808a080096b001f40800c06c32800b20800c6d0024cc83007a2e6c0036083958001e042dbc001a08057d1004b98814406e7a001a2080d5c7000744808c0802911003afc814222cc8001e008046450197408006714a2c00149537f4004208004a30034b8801c080425b0178b08026946c0400480802221108884802e08018eb001038805c08027ef0134208030076280004008000890b1600802617d5cc00220b3a9000540804f49000858810a39f89c01f00801a510ae63c81169c386801f60b2b9c0102081d9b70015d8812e2db234002201db98003603c2dc001e081a1cd001ad0803e0e62e4004608003d717815880720840a27000054806807364c000a08032cb0440a080786cd350001e8747940098,
  0x11ebe00018080028d006890800a17ff1c00081805ec00a8080d9250003a482760869f00070080c2ff000ff082f00d6f30006c08c97c1000028804e08020a1081aac80c42e034400cc0810549001a1c803615a35000060815aab00033c80240d110c000e08006490862a080220800653012c0c801e080335f0049e080445dc1b800d008556750000a880ae06e18400120800445012f48800e04f14400181c9114000a271968003c0413a0004208003f50051fc801e576ae00008122cf00076516b3400301006ec003c0800167080019917967d002c0800a310f827c80b2080025135511080f008bdd0002c0800de75ab1388622511e3c0180080025f015024800e0725a800240802eeb0011b0800679cf04004e080129727e2b8804c080a699008af0804a0801df515df0480060800cc701f690803c080c4f70001a8801008004630f0c7880060800493010a7c800e,
  0x8013ed049080803c08000a38b180880260853f6900007481680869b9b00003482c802ea6401bc22b05400c80588d4000408100c30019ec80380800e6b001864800a13a50801760805a95000f1c800a08015c50015d880126f25d4009e2c5198007008008716e04d8805008034bb04a6c881ba0801b0500767480122cac9000626f7504000a08000f1394bd8807e81d4c4001a0800265182f68802a08148a300013c80480402440058069abc002a08001f70344a080680873500162080696b018b9c82cea243b0003608024790037a4804a0c86f0008803b160002408016750057a88008080030100fef881920809bdd000c9480962359880084081e8870004f080e8080671300042080ea0801c19001e5480360800af1191820801408028210054e8801001fed8002c0628c0000a0803b8902e044804e0818629000e108158080fef30003e08136021b1c002608037a3000c288024,
  0x80062f0037188028080017508002a50258d900060800e570055d480680d8efc0010080eabb0001bc804208001670109c88050813b980004080090523c7f080aa04c114015a0f1ba8000c0830265000090804e0800cf101f194801e4c6d28000808059d100bb78800a062ba4003e080069d057c38802a04d90c0034080044f10c5cc83320267b800480800d03022c2884980539f800120801a3f000c8c8088063264003c08007b500f96c8030080517903ae9c801a0823a2f000508809613abcc001002a9b40012210af800620800293005b04802a080135d08f0b0803a0803ab7004c2c800805bebc006608231d90000a080120802c230020a4803c081187f0007ac806a108210004246b504001e08000b308001df04e7510066080007108004cd06882d006008f07c001e0468a8000c0801127001590800c0803c110011e88012088a16d00003c800c172c8c001a08005e7110678806408006531d9c408060,
  0x71180003419f1b80156132bac001208390dd00016880a40802c59016f00803c2342a80018083e30900005880f6080268f0c30d485280800805002744801c12afbc00e40800287087924805a090ee8004eb1c87c00fc1d478c000808aabb700005c802e288a08001e0553ec001a08011630011a8802a159ff4008a080abf50002308048476600004830d850004c08000f108003d102c719002cc29a80001005ffa00014239128005808000650800101041c29002a08004270b03c480bc40ae24000c0ea074000a37a550002608261f7000d2480700817317000ce480840804bf10028bc803c08001cf189d8c81c208008f90020a082b89996900500d8871000180932d21000040806608002f901eb9c80040800bb90062948002080100f54a0d880480391b8003008001a50800259012ea9003c51158000300800ce3001be0800c08706a30001188012080166f018e24801e,
  0xa3232c007e0802717000a00806658d2540082022c500288029d60005a080090525f1ac80180804fdb00032482720800e21501fb882440805d5b003ed080fe080029308006410060bd004243a530001203e66c000a0801541005328805607cdcc000a0808eaf0005e88012153dd4006e08666a300009880426205640036ca89c800a25f875c016e081c7d1000a288004082126b0000c0805609836530000148142080177b022e90801e0808ef700fbac809e080008911fbe8800a08c94c0066ba87a80312033ce402b8080480103d40480a80cb15400f60806bdb000678801e65073c000e080041b004030801e6765f4003c082410f00007c8016080018500e8b080140826c1b0001e8804c282210004a0800277007c9480e4080a24d0048ac8006082f04500059881680809c5f00f238804c080010f16476080080805e39001cf080344c16b800381177b800ee0800ae506d26c806e,
  0x55fc4002a9e36b0006a4c55f400a8080137b0370d4818c9dd5bc00e408023f303e25c803008000e9618924c08008094010007548070135c540096080015b070bc080d2082da4f000a8c804a35efb8001e0800125068dac802e59aab0000ead4bcc004c0f9f24003608002930bad50800e65a3ac0034080172700146480320811ae5000118804808015911f2cf880fc2994a005a0081b3ef0000e080fa0683c400680820897000afc804c0800aa902604c8018080074b024d14802a0e844000323cbb1c00460800b990089d080504a6d700022082b0e50001748012029f2800a81f9de80032198afc000a08000fb08001f70e100100320a4d1c0156080698900ad30807e08002958d4d5480101208c40030ab05ac007a080a033000380805e04dd9c000e22a96800c4080071f023a60802a08020ff001644803c08046c701d6dc80121496d0001a,
  0x574d600012033bd4006a624d6800267369ac00249261f4003c819464001604119000a20401ac002a4260d8000e0801d5d0dfe2c805a08014b701e038801011bf38018608039dd0141fc808008cd84100001c8042895c58003c4450a0005a080025906dcdc800c02c074004608b2180036022134002cd4058400ca669630004a01c1a400a0080048b06ebec82060776b00370080d43b002430811053cab0003cb004f8000608274c90000dc80580800dc901ce84800273cf58007c08188a5000120808608088430015bc81ce0804ed1000758801c0800581006fc080060801b41008b5c80140804511007c54802e08020650011d08054038f5800421776cc003211fc6000344b2bc8003e02fc2c0024080066500355c8012064930001008004c100a4d0808c0c50480046080d44b0003248404,
  0x51e3c4010a04449800a60807741004a4c80181e489c002c0805b870008248042a430b00064080095506616880260801ea100c734804c080156506b9948038c3f3f4009c08006cd0074cc805a023bb800cc08016f9016450806ab0db64014a0801f990ee728806208005db005c5c800a0800dd5001dd080d20944bb700000c80567bda0001ea080006d089c6480bc220384003c080016f95f80c801c280000554aaf480120825b8500012081740801e8f125c2880cc0805f7b00ed60810808b05430000308108080a23100354080c0080085d020c408038032230005a080f5b1002e04800a0805fbd000348800e046d74003044ed44004e048df0003602fa4c0028581a84001208000a708002a1144c3100020805297008594808a2c6f3800c608b3acd00001486161427400018080016f0800185022ef1001e0801a6b001bb4802a0783000038087b185000050800a3dd9ac002608000df08b8508048,
  0x6ac4ac03140801c45050c6c801808040b100be54807208001c1080049d0112a900160c4be4003e0800d03083e30801c0290b80018080006b7dfcb8800e080015107974480060800b15146660801c08002690088f8806c08005e702a03080e4045258001a3a814c00640551dc001408014450032fc80100800d5500120c80140520e400123945880004293c700038028cc0004608000110fe274806e273f9801f6080033512896480fe0803bc300533081501ad01000120816055001bd484c60800fbb001860800808140930004d0807c0803b5900b4488048387498001408038c901af208040080029325362080020318bc001801a9d40004080096b00432c80601f17fc002c042104005e0800653004a708002080374907a7ac801e08027190680f08046031f2c00120800e2f0022e08014080eb3f001ee880a80b565800360801c33003874803c080112d00bb24800634730800ee,
  0x8019b10036f8804e08000ad09b654801c08f459d00002480420800e6b0122108068080038f01fe40808208505cf00009c80b011f44c00d050d99c0026080289f046cd080480801393000b60800a13256400128c494800300528d8007a08010870c0f4480a208001f701661082ce0803e09057abc84da082112d0006c08030020ee0002a0808f530020c4804208c38e1000018801a01ec340006092c457000028801619d61c0002081a0c50000b8801c02fa60004e08002c502b14c801804ac9400420800dbd13fa1080f00800097088950800c43a3580002080b9f900055c802edc48f800267e9c140048303004008e080121f01c2c0809808003fd00da9080602f2010003404bb580008080033b0483c880160b8d0400240741540006020e38000e08835d9000034801e062e000084081c27f000d4880b207de1400320800463024010841224c2dc00fc,
  0x8bbe5300009c8050080c96b00021480e2b5ddf000747b608803dc196cb000c8088a559000100802208053b90063b48012080bac10009d88002080ae7100098c80d0616494001e08a261d0000788008105038009a0235a40012080425503903080f201bff400de093227d00001080408df6f0000e06724c0006080009723307880e808006850084a8808475a95000ec0800e2f005908804603e91c0006c1134000060804465041334802c0805e0d01774480a0080035f05bf14848e08006530e6500825204d44c010008a3a170000b4806e08063e900a280801c08011a1012d9880a408002a5a57c00801008001af124ce0800c08001f70251e8802008001b1040888812c064510003008015291aaa908018080050921722080041538e80036080a7d10002f48062080004fae58a88052080da2300033c801e08a45df0000a8802614ce7c0004100009d02b7f48006081cc0d0007f8800e2ae1d40012,
  0xa7ff40048774cb40026080c65900016080400800823001e60803247c44c004e0801ef71352e0807c080036d00c258800819005800241663f0007e263ef4007e08087cb00048880fc29332000be082fc0f00096c80c003225c001a0877d000120ada2c000c1d56dc001838f33c007808079cf0154ac804c09b6f4009e0284c00048080024b0082f080d20800329080035f00abf5005a0800679006428809a2693f4016e0802a55003b8880140825a45000320814a080025923959c80720804e79025258802e0f42cc000e080ace1004bd0804e08103c3000164800c080203304b40c801c080dd3500177c8008081cb730002448028d1d95400c2b8ab60006408006530120d883560802bfd00361c800c84821c007608370130002288054081b9f70000c0803cc3f3d800620804dd70149ec804e0345c80064080013308a060804a25c9dc012c32368c0010,
  0xb052ac00a2088fe8b0000e08228080159b0bbc70818401f30800440800c5b788480800a0910de900003c80a2414d9800da0b9c6c020a0941e0018c08087c7013ca8804c0c87f0008a080144d31a0f480063251d0000204be74000a0e5128007a3853fc000ab53ef000380e0f00000a16d13c0018081c019000804802aa019e801700803c2900e938816008f8f4100001881f44e42e000a828c2d000960801ec700a534804ebe15180016080d177001134805a3931c80050080050b0c9a58801c080e1c1000690803c0803325052f088018080150b0ff918800e1004240046080103d06bf408018080262902e710800808002b300c580802212506400564ffab00022c6a4f400f00dc644014a0cbb98045c10e1e0002a03e0f40092050bd80072983fcc008a080010f054970800a01c7dc0030,
  0x138100003a08030cb003f848188aeff9401720800301180648833c56b6200008099e5a7000010802a0806421003994802804d724003609d500000817371000100628b0001e0f575400421cdbb00014023318001e08174370001e48072080ba29000148804c08169b1001d70800622923c006e7e4f28003c05b8b0005a7600340118084bc290000b482d22a4b38004e081cd9b00008c8012137858008808030a30538c8801a081485b0000dc80580800e6b00c57c845c0c926401269bcf10008608178bb00056c80288b290c001e08004c10aa86880140808ab3000490801e0918c1f00001c8006080152b001088805a01e694001e6b8828000a05835c005a08003730271b0800c08009771a56f8802613111c002e0816949000150801a08039af00f3d4802a02f158006061e2f8004cc762f000e007cb100066,
  0x1d1c40010080247f002ebc805c05182402a020d584014a75061001c017d4500102080716300999c800c08011d70b546480080801a350791ec801e9e16e80016041eec000c41f97c006202ecc00036532b1c00120803f590004d08046093834006208004cf016b20801c08165890000a880020800751500a14808e12e6b8004260bfdc0006099fbdf00001880b408023f305a450803204deb400d208006c50376e880c408009eb05a780853608037a907a7dc809608c303d00006880240806d5d002120801695d96c0014081c5850015bc804c05de34001e12d6c8001e080036d08e1c4809c092ae2900000c8014081a759000d9c80300802e6f06f2bc8010a36e6c00aa49a0c8001612177c008a7f9de8000c0766b000021999b4005802e644000e11cb60003cc9720800240800133090a60813008001eb086ac08260,
  0x8694c100002880165ce5e4003208000f1080025706389900160a6b540018084a3b100015c803208023f90029a880180801307347708803008392ff0000c8800c0801faf067f008030063e20001ea96e74002a080013900f010801e0878e2f000134802a08114a7000380803c08009a302093880180800649243dd88064081ffa500009081260807c9300087c832608059e3000d28809a081a1a9000a5c8026ad5868000ac22a7c006c03006c00380806d25003c3480222a6cd800b60a07c25000014804e028f1000f4093618039008862d50000488024d269000012087da4001a080fc9b002428801202b454005808004c70569648020080011b13fcac8058044afc0026100001d4318e880845c0b70000c0802ff5001918804642d0a400240800cf101581c801a08107ab004990801c1499280008022a38001c0801e2f01023080981e2bc00108080074fcaf970823e083e9b90000fc802c,
  0x3745100052080062b30210c801e592110000c0801f0f0034988036082616b0000fc801a08005570177888010979758002a0269dc0050089824004e9e2e38007810ce58006408000ad13ddf0803002d270003c08003f507cde8802423c3700008080002f09be0080a00800f070234c082f00800dc7001420813608000d328b6fc835a081d64d001740800c08077ad001f08801ea9d37c0050020ca4007c077604000c8ccf1c017042319c0016346110003c08001cd08002a1007ff9002615d18400ae08027b902353080481000011a28200802408e5e730000288004080102b062c10802408008f90a76e8803208024cb020ef4806c5ab54c000c0b25ac000c1ef28c00347ad42c0024517fd400140ec324014a163e10000a6771cc003e080015101d8008058080061f023370859a080092f00315c803083b17c001e0801c730172808044,
  0x65e8000600821c83000240804208007d36f9444803c08000e30183fc80ae0800449054f78805c3c127000400811407001410801e08004eb00aa4c80440807f5b0003bc816e0800ad908489080289b01c0000c0803d3f0055c8801e08007cf00a9ec802c085c50f00016c80220884d000380800ceb23a3e08018080062f005d5081d208070cf0178ec8164038af400520819f7b00246080ce065224007c08001cd06530483e008170db00023c809a080008308a618803c0247e000500a3d000040b40d80003e0363c4007c0949ec000c736b6c00361f8a68001e03a29c0108080116f009ef4803e080553d000640801e065e6400160803c01013cc8805c0803fad02456080540805f6501f08880ae0800059080011505000d01240817aa300108c809e08005b30053c8800c163300003a0804a230043ec80d20d89a80050956498044a080006b08001e7054fed01440802b3f050f9c804c08060110008ac8032,
  0x802ff500077482a042f32401bc2ac57c001a0809b93000460800c0800dab001f58800c01ed90001c080109d24eb38805c01d1400060057f8000c0099d0000240805d67000388802a100007f117ac4805a08006490028f08012080f2b900098c8096080013308004cd00bba10006024ba40120081878d000d1c8010c3ca14003609cbcf70000188008096e475000028800408005c9818910804e02700c001408002d706148c825081d2cc0410081ea570000bc80240e2234003a080004308006fd06fcf10002055154001e0801615002170802808000c5080042702fb210012080e455001494818809007510000148076117780000e10002cf0232dc801c5b0be4003e07d09000640794e8016a089c69d0000f4801c1fc1dc008a21a728001e080038f4b387c802608021590476c080060801e710276ac8030d611dc010e01cbf802944b96d001c802e700000401f638003c,
  0x800943004158801abeb3dc000c088af650000dc8028080134903d2fc80200802cb3059374802a080086932f9f880580839f010004f8803e08000b5019db48030080571f00f5d480460803841000ba080380d99d00028080914f006660808408022b706d30881b807262802500f33d8001e08001c1143544801a08319c70009b8800a08023ef00a0a480320909a0003603f884003415c684005003c0ac009a080096b018c488104043eb00432dc0dec007e0ddf30000a080106904dff4803e08000c108002d7086ec10034c9a21800140800283028930800c08030910007d880040802f4d007590803603792c000c07a3c4001849d19c001e0800d2d002ca0802c0801949029c6880a80966207000028800c368360001e100002525b6bc806a01e93001500812c1f0002708162b722d400840800949030da4806209284d300002080041717080008080037102604880ca0804db100087c8114,
  0x14110c00ca0fab18000e747bfc00460e2ad0001283d054000802af44003c0801105001cfc8012080081500b4e08028081c94f0016b0800e0802ce30032fc803a0800013080035f4bb40100982f437000280800647248b8080c60d71cc0764080094979ebfc801e08371f3000110808211dabc00c6080803f001c2080080800161146350800401acb8005009a8c80012405254002a0810bbf004250801c08001eb0877088008081624f00054880460b7774009608051a7000930801853640000800b2700008abf3314000a0b2c680038080230906bea880460415ec007e4804e0006808021dd011cf0809456e6c8002408003ad1430a080501d3500002e1a22240038c9773c02200806b270110c485f6029a680054724ae000040811080066048fe401045d2104001c7e53ac0018045fb4005a,
  0x4fd080076278c64002a080009710114883c20800c11001d0c80347f09bc01327d2ff8000e080442300311c801803b284002408063c100247480e2080238f0af9b080f80800b47001460802a1a552c0028080001f0ce9dc803e080d117001f00804c0801b6b0202f8807e08010a308ae0480120801279007e48801a0800b230069c480b4092684009008000c703caac801e0b5cd00094080155f05f4d880b627fb5400281ad96c00320803833014ea8804e080156b001b1c8048056e7c00c408000c108000c709030d006eaecb68011a01f8c4001c08012b900fcfc810e0805e13000ab082d608006792d786c843408120950030ac806401f2fc000c080cac9000f6c801a0670a80022080009d17c724805a07d2b00002568ef4009c08008a50d717c801c080098500732c80680800185293a2c8046080005308000f120e201000608091c90049448074080026b0133dc80101c320c004404517c003c,
  0x8034c902680c8028abb25c005608043690003588046080114700162c80147d420c00a208004eb05e3d0812a080b50100219c804204a988001a10e1cc003adbff900002080026908007cd00a15500b8033a44001e76c0800006080800300c24c804ab432e00004022db800720e693400120f3b10003002ba1000200faa50001826d800007897ab9000b8080003508001613f3de101dc324c0800100c16380096080006508000c1696e65000e080128f0d5f80804c0cc3a8006c080240501b330819402718801ba08393e300015c82b820270400300801e0b00222c800c0b6184007a08016d3001a08800c08003cb399880801e087ac40088080762100db9c807a08002690115c0800608000bf080010103053d00240802b8d00ab8c8042252d58005808042970024d880540283500062084ddc70002e48046080007108000ef03bc41006e038a0400ee8b4f880188,
  0xd8abf400340551f400540803bff00360c80304b5994005603ab50009c03402800608117a802a63415f400ca094cc8002c08002e3418be0802e1b411c00480800cf71c5234802a0c61e0003c0803b9f006b8880ce8d2d0403fa0805999000a0881a001f1d8001c0f1e6000140800bcf0043d880a20b9c24004c0840b8500003c800cd2f35400560805a95003d28801e166edc002e0819e8b000e408006ac50e400660808e01000d6880120806a2b0024cc804e6de6a8002a0810391000654807a3baca00088043ef000ba0800b65731bec812c045234000e1160c80006080033d005e04800608008f901fc70801801fc60001c2bde680062089b69900008c8052387d80001e0aae440050193e2c004c0800e8f0f465c80ea07fbd8003c08019fd000cc08038037f1005c2084278d0000cc8014,
  0x2bd570000c08642770000588004080079f221070800e0322cc003a0800a49005a008126080607901e7a4820c080aa71000734801824076c003c084d47300018480e801ce8400c608030bf0607c8803c08976e500006080381e3a30011411b088004c10e87000c608198950006e481444dc5d4021008000df0170ac80120800347004878802c08093c7002b4080060a3edc0064098fd0700000c80200432ec003c41071c00544a713400360434600348059e9001800800557003c708034708fa800740dffc0003a0800269008064804a0800b23001948803a0ccccc00a208000b3184500806608001a501f08c801a08000497436008070080031d03cde0801aa9831c03ac74751c00200805a3b01668480480801bc507fbbc804c08000a7080017f07a91d000c06aa7c001e081ab33000258802a08a5e1b000024803e0801357001c888040080163900c5b8801a08040f901d6bc8054,
  0x802da1000da4806e5ff1c800dc0801edd04050080562c7b0c006a245e8001a00801f4b15f040805e0819f7f0005f480900ec5bc00b60802c2f000f28800a080003b051dec801208008bd00f540804a04156c004e080139d012f70801c0801b4102f0e880020dac3c0012045e30000a08000e30a78a4802a080574d000438803e06733402b00800043b8f614801e0e3df0023c080dae7006548815c67b8800048080033d0210108084080030504eba8800408003b900f8a0801e06a65c000c08005ad0f1f2c80200807ebb007f3480420822829000308802a08000431d423c83164837f800320943e6d000014805e0742c8008a080069d15a0ec800c082ce4500015c8008021874007008421e500014480080800a57003de48060080049d02e27c822c08007c900213c825e080021d094ea8806208010910040ac8052080001d09bdc080c808013690052d0804008805d500009080306fedf0001e0563940032,
  0x8002dd875d4881520800be99901cc857a080114715f6308002036ee400240800101080021d01399500043e41d4000c0c789c00780815aa50032f48032067e700030020650001641475c00600800517007a94800c080975b00039c802608058d3007300802a03d714003008186e500017c800c0800cb300190c80068d1f780018076298001608032590035dc80a8080051b30c5c4812808003fb05eebc86f601d740004860997000420ba37c00c402b89c00060801f0d07b9a88098a6b338000a0802fcf00063c800c474aec004408013df00500c800a0ff120000809bb9000040803079000f488054080020b080036d00ed61000c08065ff014028801208004cf9bd7a480743896b400ae0648a002c80800167031a1082a2c41d7c0036082371900062080180800c41002e70808208692e3000054801e0829b8700009080240800b5790ad88800291cb5c0022080326b002be080c6,
  0x83958c0008082bf67000674805e0800517004db880120802ccb01fe3c8018080023900669c80263da9480030080102500b4c880042fdb10008008041cb003eb080480982a250000208024080011b00ed58801e08439d90001f4803a08007570c03a880d2080095527632480240804a7d0008c4801e03a140001808015d7014bb080844d7ee80078081b4ff0007f88086080040792770c813e08004a913e790848a0fcccc03800c261400765bf5f0000c0801039283cc88018081c9f9000738805608010c11a999c80540808bd5007f24800408004a900315c801408000596a6bdc80220800d0f1c440080480819a4d0014d0803c0245880018036b58001408e4b1b000020800c02979800480ae076500000880100800b8d001ed880de27063c00481d1c0c00203fe854003a9783d8005a1d50140014164ccc009608060e90080308006057d4c00221f0080017c4f104801c0,
  0x1327ac003c08e274000c0a820c003c080560f0016b481900893df700006c818c080022313566c801a085962f000040806a0800e95032a3c804a2e839800d60ed21c00020337e80012064b64004c08002f9113844854c0800b65002814803c05af3c0030080065561e3cc801408049ab001c3c802a080024102d50080907af560001c514338007401bc40002a0a2e54003c0800685178b44803a080adcb000180804a08028bb01d6cc806a080019101ad48800208000e501dd44805a60dba0001608003fd02721c800208001b1215030801e08061b50078f48132080263b0387708022bbf86c00083c3dc4003cdc0ebc000a081fc4f001650800c7432c8003808008050686c8803c08033b90019f080180801e4d003f80800408096a9000d08807408000b3017f9081e63508f404e601b8a8003008004c1280aa880100472c80078479418009cdb1ef00006,
  0xa3e468005a17cfdc001837f5e4000e471428000c08003df00cf8080968d016c00360562280046031b24006c0802f4103b73c800c01b66c004410fe74002473f6c400700823e8b00056481100800c0716f65480ba08d1b800280823917000c188002080ded100071c80660805b8700399883d63a1bec0300065394000208006df195d78802e08006cd003da4800e0981a000ae0bce7ad000004802a35f930005408022390048988028080716901a89880720800c1100276c802a08002570fa500800e90d87c001c0816381001efc8062080010f080015d11271901360676740078084227d00012c803c080008b169194801e0851151000078806c0ce100000e4442bc000a08334d3000510802008dad71000070803613cd5402e608000bf42c4f880f008220f700034880300802ecd004698803208001cd29076480600c2f01f00000480220800a6709831080020803a67005b7c803c,
  0x8047a5008e2c80600805c470008c480500818449001b74807e081ec55000428801e02e2a40024080344505d37c806608000c11a0bb880ca0801ab9052a7c80a40800a8b002884808e08000bf08000ef328b6101bc080016708001b70301c9002606cefc01ba0821b5d0002b882c60800595156794803cb29b4c004608040b7000a98802c0800923003040800402f29800060302040074092dedd00002c8082080f21b000240802c349af80022080766f0037bc803e08d2155000068800a0800683038fc48018080020900fb34807a0804121001450805a080041b030b9c808e0801f850b6220807a081b6350006c4813003e69400980802c9302344c80300803e0501a71c8052080002b0aad488018d70b08011c08015051b09b0806002cb3001c6841e0c001e08161d7000558802a1104cc000809291f100001c80065b4038000a07799400a808001cd01e08484260801e711010b882360b974400540804bb5001724800401c98c002a,
  0x8000a3027f60800808004eb2fc5308042080014b01498c802e100003b267e108008b3cc60001e0808f53002dd480f419d13c008c1377ec013cb3949c020c08009070a429c8006bc055800100801c99001848809009f2311000018803602c42400123ebbd8013a1c1fb400f0227a74004c03530400084243f40034c2a894004801b654025a080614b001250821a635a54000c0801c8d0f57cc801a08001cf984310800a080011908001253df89d00140800cbb04f13c804608000430628688062041a3400280891cb1000054801889cacc0026080010708001751b299900580baa08002c0231d000a608003a1037a7c8002021b600022080597b0004bc812c0631a4027e080293f0016d880244ac080034c08029d700097880203b9ee8000a08000710daed480420458d000a80800061080025f058741006642b10c0048054bac002608008e901407880ca,
  0x8518a50003848018dc830c002c0800fad00146c801608002813426f080b4080045d025e1881bcd64490008c085068300005880285198580036080058f00d65c8002081c17b0000c880163cda0400380ba0ec01800e6114011e030d80030208017d514642c815a367908018208000e5097edc800416a34c003201fa9800240f4150001c0801733025f6880545dfbd000140806f4d000238802a965624002e082c23d000168807203e70c013201c2f0004e0f417c00480800a810148d4801e026598005a5bec6c001401fd9c001c04463400141985ec007e081b515000bf0801e08030a30016f484021e7990005e080008b036264804208016550a41f080480801d8700ace08030080013702c100802008002570158c080280800511066870808401b138000808007ed002498804c147fc00204292fc8031408029f3009d708058,
  0x15fe7c00381ab69c0022031848000c0c83d00050031f30000a080250100b064809e080031d11f240803c0800977276f8880484330a8005e02c37c01440f42fc001208186590002d0802ad263b4003808004fd015014807e0ce710005a08218690000ec800ad34c88008c080037710caf0800acd0be4002c05a28400160812e39000168803e10a2b400fa080234500e59880120801fe1015f54804a9973f0000608175490001cc800c8ba9ec01d40800e7532d28c8342080cfa9001960847a0842bab00015480220800959001e48801e08001610902ac8054080913d000b94806808074b700098c8024080c4990001e480280250d4000c0ad91c002c0800fe9013c3c801026d0cc004e08005510cef70803ca08978002a0814603001914802606f238005e080b0e1007f8c800808019cf00da5c80341a35d4001203a200000e06c2fc0010,
  0x80078b17d80080120800e1d06cfd480165001300020049d300018080149f0064c0804008021c7002c408008074590000c0816d7b000458801268ab8c00124004300052083c36d0002948026080012500ed2080180847d430002b080300809c01002cb08066081d2cf00057480d0085ee400a20dc3e0000c08002bd0099a880780272e8008039b038004229b1b4019008003d70054cc856a3398a0000e89980c000408000a708000c506144d001a09cd4c5000008804853db080048ad19280024075820000608040db0068cc801e85d578000a02c5bc003c080438b003e34801a337c28003c0800c6d035a2080220800b6f028284800808131570003dc8016080075502e1a080c2a4d7ac0024c62114001c08004e105844c80440800f6b000f648016ddaf780002080cdd90063a480a804de1c010c0807c67004ac48578082441500042480e406835c0004,
  0x98784100000c804e1bbfa0003c41c2c801140807187004200817c09c0a21000008802229dcb4005a08003770207f0801e0800419826f448002033fb0003a08011c5007614803c9eff1c00204bfb3c001208004b1092c8080342683f80008080080f196e58805208a655f0000cc802c080059500551c804655b78000c00800047a05f0080960802f7d0008ac818e032c78014412803000e20801a2123988c8098080238f005ce480ee080700f000c60833808050ed010670814a0ee424000601bbb000040800223006ac8803e080319108c2dc807608055a90004e0803008009770c5580805a080142101773c80c002402400020801a93002c688030083767f0001e8800601e78400280800239009a5c8246081f9bd000f008018080022db6e4d0805a08003c701e984804a08012af024218804c0801c8100f45080545c0388001a01a1ec01960800083080032902ce9902e8019ea8035a080263501abec8032,
  0x8a94e40016080096b0019c8808cb48d40007c8f98f80024080080f00258080a20804f810006b481f4045a8400a211047000f001fed001362db3f4005a0800a974f2870806e427ea40028080064905ed7c818c080048b00837c8008080027701475c808496a3ac00340803ea100291c806e0805c0b002d1080a8022ba0026e3e2e6c00840812d9100408c8140080352d0008ec804c0801c2701e5dc804e238668002a078ec4009e0800aa9002798800a08080f5003ce48006080166f0bab88800e799e34001ec9758000ae08058d500079c80060800b99014558806a08009490bf334804a0af930005e080330700258c80e408023ef0277a4806e3efd50003a97484400180803847046e0c807a08020fb05058880467390440026087a7e3000020800c0800b2908aba880181c17f8001e029524049e04132000b41fa018022607128c0018,
  0x80079d1917f8803495f1000044050158001820c618003c08004bd06a33080a808000970219808310080d04b00072082cc0346480052080326b0074ac80260219580018080163905a47880b411ffc00012080fa51000274801e01a9e00028072a50003008000fb080023b0a9dd10012080095f1292dc8006080002f1c17008006084583900003c81980807b19011e74801a080236b00185080040ae8280060174f48005608026dd002594806c081228d00446c804608008290030d8802a08004c7037c44801e080028d073758800c0871555000030806629918400c20804207009bc086a801a750006a024f6c001e07b4200024080037104507880300800f1700556880200b64841000008801c0800a1f04b84080080802fe7000d70801e0a149a3000014817208001c12c7f9080804da79000640812811000a08800c15eaf0000c2e39380002080032b00b344802e080010d080019906e119008a087e5290000248050,
  0x8dabb7000024803008006d90022ec803c159a140008048eec002802a65400060802ae3006738808a0ab474000811f864002a080a17d000790805808000ad0fca808036080009d1d145c801a225a60001208010c901af0c80060800443035d10800a1f326c001a6489080066080002f31957c800685c4f000e8061bc00014080363b0006688022654ad400181cf65c00060800cfb009918802c0800f2909e2c080fc0ccf380016080526100270c848008008a5391a94801e0846cf100036083f608000f102f40c803c08018130013a480246d6a940056080078b2490c880120800359007a8c801e08039fb0004b8804208004cf0059cc802209a0200078606ed0002a08036e9021534805a080395b06079880320800e270110e48036080399500071880240801d89046a50800a01c41c0002377e8800300fd9a8008e08039ef005ebc805c08002b395c41c8268166b9c0026,
  0x8009f7005000802201c4340024468804003020091c005c3a2a6400a008d0540026026a10001808017770031a0806608006f107a54c8022776250001a01f744006c77578c00160800d4f16741884d69f8174035408048070075dc8042080003508001b10ca581009a04146c0060080b07b000f3c802c29cd5c000a08015250011a0807847da50000808000b308000c5142de100585d7f5000480801a93000de08030080142f01248080121bb274005001a47c001802a6bc0024081848d00047c800a0804e1d000390805c3968180030080075702a988801008004097672688056080048128003c808408005270067c48034080620901530c8056021250037808010c13913c0818a080060d3ffc24820608007cf00b720801208005990064e4809a074778001a080028d0397f480100af7ac0086372208008807d268007849b3d800600800bb91a911880de,
  0x800199022fb0803c080321d0007f8804a0802bbd00258480180805cc90004dc800a08023290134a0801a2f4ecc00547b2b34004c09bdf5b00000c802c0bcb34004004ffbc003e0809401000ef8801c0869493000060802a0800f170ed50480680807cd5000c64815a081be990005e8821804643800fc080033d4a06208006d24f04000a0800f4d026a008054080035b004758809208224a1000694802280931000480800821c3eca0804410e6c800b402c110002e084b55d0000e480a2080006b504330809008016070019b080fe901dcc00660813aed000a78800a0806c3500e5ec800c82674c034a2207f800300801f5109fef8804c08005c909837080142d9868005e02f76c01d608003550ba1a080e20801ca301adb48360080026901329c8008954c640036080112707b460806a080007f08000c72356a500120824cf10002e88042bab6c400565ee778002a14f4f40006080003d0e5958800c,
  0x8017bf00146480080803d730003a4800a0801a7d00c5708024022c980074080004719f5a0807c080107b007cf88006080327700cbac808403e2a4005c394b04004c7436dc0032056c20000c1133f8006c2657f000a2080006b080018d04d615000c17ae140024a289240022033138005608031c3077204837e041ea000cc0b0af9f000008805a08009fd00227c814208008291f8ab080020800cf10a0ebc80160800745079e60801e082bcc100006c803208042c5028c40800608008e900a94c801208022f70015d0802e0d29e400780800265d6eaa4804e3318d8004e745d4c004e414030002014bc7000b808002c500eac080cc08002abd211b880fe3b062c026208017a5245c28808c0800df32e429084a80803b23048c0080141a2d78005a028d8c0030044cd4000c080ad5f0070fc801c0800773002ba4805a08048ef0008408012080da0500074480800c9a840016,
  0x803805006c58803c05018000720807a9f0006948030ad20dc001e08002f50800337019a010160080008b0dadc0805008019ed007160805a0800b9b02203c801e379df0001c247278003008018ad106ed88126080d93900072c80b010cbd4011a080013908fcc883e2080211300b5bc814a374760001e0803ba700a37480320802263000ac08004a18ae8000c0800329089ee080200830ddf0005e080120805c8900247c800c080683b00b7c4c0160802e93001098808008002330324c880642ac570005c08029a1000da8802208007b502d75c806e01d378000408126670001b0809c5cc1d800200e5448003c61a260002808132cd0002d0811c05a26800d20566cc04c0080015125e5048338080033b0655c4801e13fd38006408004ff00fe40805008171410003a080100800b6501a4008044025318001e1217b4000413b9b400440801583224c8c805e7592d0006e223ad40010,
  0x800241597f60801e08213af0000cc8036197bf8001e36bdb4006c080136700227480120800089078a8080140c25b8001e0800a8114eb5c80f031166c0022080032920e7288030086f2fb000078803e081d5210000f4813608014750056d0813208002954c218c81740800e2100cb34818e08003c70ba5788412320e7401f208031c7000cc08038204bb00018021860000c0801ec5002c38800413ab8000243cef880014080245f02ec70801e09c5a400180815b150004b4801e5b9b580040081a2510004f8800e08007eb645b5c80782c0b7c001e08043ed00662080be08056750012b480421a706000144aa4180118043098001e0801ddb1ab23c808c09f7dc010608006bb0137b8813a080155f01f714815a0801da7000b40817a067a1c02400821cfd000144809c0801faf0022ec802a2b2e40003005802000200a4e60008a080009d01cf348084080521b00be9c8006,
  0xaf524c001e7d5e30006806e4a000820ff77401560805bb100fe108104080009708002a1053bd9005e0801e490053948006080135d2a26a08066354aa4005008084a901351c8016080e61b0003a8818c08000e51b4d1081382dc48000427857fc00382570a400ae08063ef000b508130080062f04f1d081e60800035080033704e57d00ae0800455a9f66880081d20b8000c04b8800016080a9bb00015c8018114abc002c081264900013c809c0800c9118349c805a080358f0006a08070080010d0ba90080180800161010410801a457f54001e0adde0000408012470066188086ce677c009c085510500011c8018080220900286c800c080c3010002bc88400571b400485aa04c00180800ec30aa3148070080d45900021c808609ba0af0000208054acf4980022080083f006b04802605b4c8000408292a90004e08032125e04005415c0bc003443425c004a523eb8007c,
  0x8014b10013f8800c3144c0008016e640000c08014b715e4c8807c080028d008c70801e08e524005436d884001208009ad08f958802abdc1a40038080fe95001f4c801808003050066f4806a080144d000de0812203c82c0060080037700a7d4805e875220002c08004d502696882e6080d40f004e24826a08004630075d8801408004cd012b00802e080045501bd448054423354000c08043bd000e7c80307ead340026080ba610005788084240d70008a08a8a210000dc801808017bf07ea64800628a960003c0802be701b50880040811c0f0007e0806c02eb4802a0080f06b001cc880326fac7c025c0863dc00960800065080024b0c0601001a2697f4000409462e700000c803e02c858007226399c000607d618000c08424bd000040803401c398002c574480001808190f300049080f008098f50054d08064080004f08000f10d4bf9023ca23e30007e082c69f0004248004,
  0x8001b701825880362c844c001e080059f142020806008030c7001da08012081e3050000cc8006b6637000065946fc001808000ef23c64c802a0800a9700c4e080ea08021590c33b4800e0800bcb00d3108016080031d051b1c80ae051a38004ea06df4006c080074b5e12bc80840341dc018c081466500113480f008001f708002dd01155d009c0804faf0069fc8050614b9c000416e3fc0048080080f1e549c8054327ad4009e08010b119c06080585dc2d0003c080049d0de828800206e8f40034ba107400123441d8023c3a13900030080247f03a73080120801159003b24801e08088cf002f3080780800463159dc0801608000e56bd62480383fa42c006608ba5ab000028812408552b3000030801a080020b080031d038985002a080068302cc68801c0800fb504e030803e09c080500001480ac51d1ac015208001a333c778816202b2a401320800db74620d0802803b2e0001408008bf04b4888070,
  0x2234d400ba05ff000012082789b000a54805a08003d1051e08806a0802d8901d70c801e0702a800b408012531b573081d01c3c30007c0801459283488803c452ee0017c45fcc80468080860f00d13880be05ca6c002a0801d7d0023e88014080f2810003a0807002be0000064dba34002008029d70006bc80060800d55002548802208002d7004fd48006059b68009201aeac003a08000e507a34080625ad46c00340800cbb0030e480e60edc08006c19f550000a080224b017a0c800e0499400064035088005408001cf499b9080180801e4d075360815e080836900082c8264064db401f21cb0f803ae0e4b5400420804be9000578803c080e83d000820800c10f4f80028063b580002d00fdc001e832c48002408000ef19c0d0801608a3aef0000e48038a8ddfc000408148f30016d480300828835000294804808060bf00444c802a,
  0x2cc0000aeae0cd400100807bd300075c8018080007f2f9fc48098180d7c00040800c5b3ea894801e080890b013b60801408017a51b420880160818f25000474802a080052900a7e880d2628ac400140800ae501a4748012037a78008a025ba400660eb8e8001c0805cd700045080360438e4002a0806d5d00b3708012080042701ddb48014080b1f1000ea480760800d79001158800c08c68d5000060800808087b3010f90800408003c7013cf8805008050290004488046080065300606c8024067c8c00b45738ac00c809155010000148156081a6d70001f0833c08008db001b5882ac0802ea50008e08180080092521fd60800a0807c7300063c80021f04c8004008006ad00e2f8805408024cd0065a0804808022e1006bd08030080066501a730801808038e30059408048080099b3d863080420710ac002a1fb798000c165840002641528c0028080f44500086480020538a00076074d6c0020,
  0x8000532be06c8014c560d400309074bc0040080d3c001437ba6c00e8c6b79c000608006a10304808002c30a340030081949500035c80226bb008006208035bf03b95480940800f25001a04806208125ad00189881140801df5001c00800401e498022ab4fdf4007604279801b870523800ac0b439000380800529075e80823429723801f208000492b57b480d6996708000e0803af305cf0c8004080629500144c80420d0e60001808001d3034050804849f62000380450b0000c4ad75800580800c115250a8801e031344001e08175f3000a50808a161784005606c73000b20892fe7000114814a0800b8d0070c880bc27a2400036080017f0dc2a4800a080023336d5c0801808015c100aad0800c08004ff033f1880080276e8059a083e29f0000ec80160801d6900235881822a90f4001602ab2800d20800a130027b4801a,
  0x800493010098806808018a7002c7880d0027ee800080807e7d003268800c0890901000050804008a122100003082303dd6b00244080c3110006d8800e08040f700322c80040850f11000054801208016e10ba180808405d49800240804859000ab0800208121a5000e748552061748000a074e5c00120801ddb01e4b08008bf4f40006a24a434004e01b1b0004e0260ac0002080033b011b30801e0800c95084194806008012bf039bb48004080015b46946480240dbfcc00c83d856c006a08011450b41808044081ab55000a18800a1219bc003c080332b000e94803807f30c00481206740012127d78007c0800407009c30813e11d834024e080ec1b0013888378080b6b3001448807c0803335028ad08066c6425400303036b400b479cd4c00086f106c00a80958c4002208693650000488030080046300ab18800e08020b1048d24805e08012af01c920802a,
  0xb5a41400040802851074a0c801ab0ee10002808002c504d580801e080b6390014dc808a08010b1121f5080747a91b80096080030102941c800604afb000340286380074051140000c2afe68000c6f65b0003a4a10b40054a21a4c00f84aa0d400341581cc03d2080017b04c578821c1527c000320d6d8400b40c2a1c013cc9c57c009c08029ed00cfb4806e084d94d0000e880364e4e14000a186fa8001a3355dc00060802e8500183880480807879003bc8800c08017ff016b80806c1419e8000c0398b00006080018d0521d4800407698c00720814a01000108808c09ab80003608047b1003c7c8076039be80026083c9070002cc80dc0808e15012b7c80a2aea1a000e0080015b03f1a081aa3dd524020808014a100e40c802a0854c3d0000a880380f4d98005408037ab00245080b208001c966e0048012,
  0x8defa900001c80524c4ac00030080705100036080480800e9517b17080240800455080048b00ceb9002a42bc7c005008001250b213c805a0801e0b00fd60804e080cac9000154800408006fd026e7480120ac308004208001752bd2ec81380802f11016d64815202998003701538a0001408299ad000218800a0811c5d001cec800e6d3588001208024f501e4248288080312705b9f4828e080fe4d001448801e04fb74001208031b1016b988004086fd0005008042550042b08028082f0110002a0801e15e37c000e176ea80004080003d048b408014363f88004c080009d031680801e046e6c000c23cb5c00a2080006108a28880385e3ef8002205da4400440817fdd000f8c807c080d95700621c8036095550f000018834a080280d000a64809008012310121dc81c05f0c7c001e03bb38002a0800fd30038ac81f204d9a000c60c3744008c0afb2c0064ae90840014,
  0x8000fb149ad8802c08007b5163bd080040a4e080020485fa8005202aeac00a8080109d02682c804402cb2400282c952c004a080dd2300036880949f1e600032aa5c1c00520800035080007105f539011008039af059ae884c808002bd078e48802409b8a0004649218c0006d9b4f8000208035ef00623c80c60908f8003c04e200000a080048101451480cc3e232c001e08002d70800509007cc9001a08002b300eccc804608012310702d8815e1cb68c018403f15c00f2080c7c1000230807233d94c002e0802263037b90800c0800c070021d88006a5b0dc002c08002698d62a480162a21d8005a1571f400ae080064702761881b804a4580112080003d07d88c81ca080018d1b215080ee3362dc00060804855039a38800e03c30400703db7ec004403a2d4006a0805f5701fd708032082c3470002d480e40809ce900278c81d4115bac000c,
  0xaba14000c0dac6400080820f230001b48174080146b001cfc8048081ad310013f481f6080059f004e188380080000b92dda880760c735c007a87e7b800cc0246a000e202f094002008000433a772c802e0cfcc0003c0806ff10016c88014052e20000a0830f790000cc8024080024b0243b4804e080010f021588807e100004711a354802c08591dd00002c804608018b9002f28805002340800e20801d7d0aaa54800208005773d95a0801208003df04076c80049639840032440f900028080016f06f000809e080a351002c9c80528dc5a0003001af4000c00546c003b6080082702b42c80f6080021d040f58825c0800da3002610803e04a284000a08002ef00e820804208218b10000b48014080007108000c70a92a5005e05323800740b4cd0001c049c3800d20801a7b00dfbc800c0811449002bd4803c08003cb062d54803208000b37a91808018061cd000a00800a492ca5708024,
  0x8031210110648006085a13d0000f0801e080006702ee3c80320a019000b40800a31002198801602685c0014cf145c01ba084c7a10000c080060273e401ec080745d0004448236082091b0002b08006069e44002eb90e380020085e4ff00006880240800043046a8080361f637c01c0080183700111c802a7fa6400080d9c240001c1b51a800d259ac9c00ce0802fc3023ba8800408049630024c0800e13114c004c08015830082bc803e03cb90006401c818003003f258013808005d111050880c805bf18007c180c3001b808011d704090082d077b420001208000b3ccc9bc808e080006b7321e0802c3ea958002209f178b00000c801208058df005be080260b12cc004c086005f00015c803c080068513e2c480ba080010f03507080780800a93006ae08026072afc00480803bb90017fc803612d0a8007c485d600014504008000a,
  0x9c358900001c802a072c6800700803571003bb880380803a27007b288060284788001c3c93f0000214e684003c080050300b61480f602bb8800aec30cac00fa08001cd031338801e0b0c7c00aa79b8a8001c45ce70004208028df00113480a408099950002cc8138020b9c01de02a9a8007e080c8110008f4812c08008bd0818ac82340800035065bd4809e080210d00c800801c08064ab00ee08802c1b04d00016080316709a71c801e08000bf012f78801a08000e30800419018705005a06e1e000540800641005d3880ee03d3a4008c0806c9b011c6c8228080173308192c803a08001fd012b4080120811cbd0012fc800824aba40028080121f0036e4801408005090224a480e208016af002310810a0800a6100431c825608666d10001508038926de001f0080002b08000a749df41008ab9640c001a081ca0b001d7880120a52b4006607ddf8006c139f3000ba12209c0010,
  0x16f71c001e091391b000018800848b138005817023800380bf0a8003c080dff3006190808247fcf40024087429100003c8002080a9bb00bb40803c0801dc5001cb881b0300ce800040580e0030e080f67f000154801e7f16d8000a03a9440012aab890009808230cf00032083f00482c00006053b0400e4080066500369480341142c4003c080019124a0d4801408020e30036a4806c062f2c00fa0802a6b01cd58800c132c00001e02d57c001201dbe0004e06bf1c0002080028104f300800c021e180012080048b08f08c82c8a2d2b400420800133a1cd90809004a6700018186ae000f608020ef06e70c80260805aa100ad0880a6151b54040a01f868000a04dd0c004408025f90067ac80d008002ab080074b0058750018250e3c009296f4b80046087a65d00009c8024080103f0212f48006083132d0002588026,
  0x18306c004e0804a0f0216c0805008276f700026080ca0801a870fe93480440805d0500527c809a0801df5000f90800608024dd04a3ac804808016bd00201c8002080065b004090801c10df88001808026dd0006488018080ab710044588038080229f0099b880f0084e8cf000038831202b0fc000a08062830011d0800c0814bd3000378802a39624c00780801867000d2c83380da18c002e08003b905f6288006080011b024f5480306f467400cc08006070026f480324a4100006a0804ac5003f54803e080811d00415080ae8dcf8c00720e60b000660803c35003a3480340ae21c008c08003ad0066ec806c03244c002a0801a8900b548801008018430184c8806008001bb07297880ae08043a5005e4480f008010a5454e3c8038080044901748c80cc2fba1400ac0803df3003bc4838c0803925002eb4828266d82000e808002dd08005d1008d3100120801cf904bce48054a55754004208005cf4db5c0806201a7ec0004,
  0x1220ec010001ad84003c0800cfb3299f4800c080bdeb000474804e0f3b400002080102105af64801e0800d0f184480810608021b3006c54801208041bf004830800e08023e3072eec80540d45f40004082772100014483480800d870015e4834e080686b00358880d4080037700e0b0805a082b31f0000dc807808011450869fc80125f7a280010077b08010801e7c8006e0802b4f0178948010082caef00036c802c75433400460839b8d0000d88068080cb710039c8801208071e1014564802208062ff004620806808023f30137b0803608069b50012948042021d6000181c933000160c2334000808f4c400b405f2340058080428300d50c8008083829f0000c480040a1ae2900000c80da33f4f0007608016931286c480b44f4ea40072a0d8c800aa024a4c005a0804045000ad083840801b47054c88816808001d3131f38821408001eb359310800e080279500937c80a20801d09001450800a,
  0x30660008401f03800120802a550059c4803c0800779002c4c80f80816d7500052c83120800751002c488082056dfc0008080032b0285ac801c080029302ac9c803c0800d8b005d848018088c2c00420806367000870810208491ed000084802454bae4010a0842bd700005080d208042b50008fc80be08003a90220b0808c08006f700566880fa08002ab022ac480120803001006780803c0800125080021d044569005c08000430ea790803408036230009788002080751f0077bc802225272000382e5790001e0802f5100ba4c807c080132d00744c80600800e4b001c2c800e080016fca9e2080e205532c0006080199300f4b080480802d1d001d4080b60bee6401cc03cbac031a080009da77b98818c08a89e50000b081de080144d063edc819a96c88000700801d530011a0801e29eee40030032e2c0014082f0a50002b480120804021003818801c080004f0800065d0c381000e0800e7d009d04800c174aac00240800c0b00bfcc800c,
  0x802c8100fb1c8008206b7c0060080c46f003a1c800608000c1061f28807e3e48ec0016080007f080009d36c5d1000c3a0ed8002c08026c9007d8080a201d43401f20809947006a88800cd69fc0000c080134502c28880341d0dc00018080001f08003770e1511005408002f5037f98805c7252d000ae08002510134e4803406c4440054080115f01895480721099e0004a673e3401a24a6f28009863d61804f604f734001e8298f0000808015410597e0801c31c008000e080e8a9000254805a04ab48001c18cae000720800d1f00246c80ae05aae000ec4822d8002201bdbc008c19b72400a21fa8d800460804333000b0480cc08008832c56bc80c27ead000034080001f368c88803e0da8b40016080cd81001050801a08004550f11e4801e08003fb005c80803c080042506e2a8802a3be83400d2080ff1d00013080425526440016,
  0x81b383000088806ab0715c00360be1e80002081c06f0002848012080037704e800809c080089b0030f88006090dac0024080e61b00161c80765c0fb8005c27cd10008a080118d0362e4801e30398000060804b4301b4b48022b7ad1000360804f070028a4802a08aed55000030801860fe40002a0800425157584803e080042d793ed0808808006070191a080e60b16ec02021da87000b608257690000bc802eb806c8003008001990337f880240800557002a6080120802afb0346bc809e378ac001de7964dc020031eebc001e996e98000408001bb15f3c0809602139c00cc080944f006bdc802a080010f01e618804e0807ced000c248014714704002e08011a5005628801e0800a9304a4b48024046cbc000808007550020b4803c136edc0036082c4a10004f080664b0f2c00b4080166d0214b480f403defc002a08131390001e080c00424e00516,
  0x80122b2d76e480240811389002264809007ffc400642070cc00061e53100024080235900bdd88008080260f002b7880220804219000ef4807e080028d012258801e0a53540024045564002c080d26500025c81ce0811e1b00398082026ad81400120800b6f9239b880020800581c397248006b7bd580034081210f0001208020bf6f60006a057fe400480800e5d36b7b48030086471100003c81020217f8020c3a054000c42e465802400392b800aa27e90c003c0bbb67300000481720fc4c8002608002ef006e848070027cb4007401a0a400120d7470005a54f0d400280800191063b1c808c16027c0034080059314696480b40800c11001c5c8012080dd35004d40808c080121f3e0168809c080074bb834b0800a080630d007fa4804a0346a800520806ca9000a1480de0801db3008e688404080021d04ff608076041c64007208001670e15708014,
  0x804b1f00b958807e0de174019a08000c5020d3880a00812227000108802a08804550000b4801893fa7400620800c9501282081cc08005ab0069a884a4080134f0c12008014081a1cd0002a8807608004a300570c8006080399103e9a0803808004bd04df30801208005e7002834802a091ddd30000288036aca86c006a0281b8006e08006793194e480460828a090000f08020080006508000a749b4f100e2080043f12972c816e081447700021080084b6b60006a08346e7000234806608001d30765c0805a16eedc00620a705a7000008801608a5af70000b4800e10000174bc100802e080014b0fc594803c01f5cc00080e9554011e084855f0001208056081ae0300010480a20805b2b003170801265bc4c000a080033d0072d8800c080009508001011438210078080321d0013508092086d35b000034800612878001780800cc736e610817c08001019250b8858e08076550167548010081708d0000fc805408976c000c096a6b300000c8038097e6f10000148030,
  0x7de710001208cb2c00261c38e0008e22752c008c08001b708005510166850016080013d05ebc08002211b1c001206086800946ec0d0015237aee4007008003ad4708ec80bc5b137400160800dff01e438806662dc3c00f008006fd008c0480080803c5b0218a4804805209c001e08040f700dc40803421a8d801b808029e902337884682d0bc80012099cddd00001480360800f67002a38804c080071f03b9708036080002f08bc5c8006080015d08002a10234d9001258bfb40050027cc40016a8be9800480343980156080acbd002b74802c08007134976ec82b81302bc00d8080c88f000794803a08001070151e0802c08087350079e88046082cee70005ac8012673c9800620525f4005a080357101556080640800755031d888018034c98003c0800727015ab08008080247d0d2aa0801606213c001208000c50278d0805a0804a570007bc80020801f0d000d7880a0,
  0x8005272273b0803c08f2bdf00002880e40804bd90002f080e80ea9c00284057ec800585bbc780002107ccc00a008043e7003654808a0ac5f000082f62a0007208011f500d3648022080164f0082f88056080275f001b04801812cebc000a0a42c800380a38f80024054a10003c080496300075881c6163e0c00960829b6300006081200807fb50002a080380800f47067b7080ae01b494008a039d000028080285b00573080a20802ab9037e84811a08009050024a8804a05ef34003c0800a1f08b03480660c922000c0080a58b000e2080060801a05001ed4806a0802a8b02e50081821b5cec0030030cc40006282c70002e3e01fc005c24b50c0096081e4610000d0808204a00400126d44a8002a0b23140030080247f0044ac8086350d8800f495ce80025a08000b308002e701642d02bc0847b7500003c802a08006cd0048008078,
  0x20d51000d408f531d00002880160de30c003c08006f70038948066d3c038007e080040f08004cd00396d006c224fc400187bdfd400083ba0ec0028080136d26c51480b418b514002c0801aab00c1dc801c0800ad9036d8c800c080312702de34802608020e7077ac880344b08d000740801b2f0193e8809417d9c0008408000fb08002a500eda9003c080074f39e7c082700262e0005a08841c005603ca00007c15e538000e5fe42c005440a414003c0228ac004c0824cb30001bc800e08091bb000328800601a4940036080047f05fae0806c080031d15a1f880ee08035a106dcd483c608bb8650000608018203010005c0b5b08002208422d100045c802c080100f00169c802a085d85d000028800c09320f5000010801e0829717000cf4802a0805e270034a0802408045a3024bf8807209b5c4003a0820281000240801e12d8e400260f4cb8005408019ed0021b08060,
  0x17587c00040800fd1002f34800e089cf53000020802e08039bb00072c8026070528001008007eb003018807208003a149be94805c0805d0b0107b4802e01de2001083971d003560804ad50173d4814a0a25b00004080b107003bb8807e08000973163a4804a08004d527c7b88070080406100715880060a440c015608004fd00f2a080c008281c3000c60805a529494000ecbebb00006080013308002c5090d0d006c9816dc0028093b64000802d42400160365a000380822645000a90810001a61000860875a570000348016080286103d428804808002837f939880203b055804b03b87a801800801e7101fa3880466b4e7c000c080217312fc3c807a08032f3005470801208031a9000ba480782b2ba400280800455003a5c801208002a1026058800e08022a3000754815608047b10012e0808a080a1ed0005fc801c08000c537422c801e4efb880050080035bd9334880040800dab037a108090,
  0x8010f307d28c800e080adc300050880700800a7b042bb8801a080007f08000ef41b48d001e0873225000118801c6ad4900048080059303f84080b4080016f03adb88072238914001243bbd001f4084362b0005188198080442302037880ae0801a51062d8c80466a9c50001e09b2d4006004241400200831bf70001dc828808d53f500001482820b5600000c093ab80064200be000180800d870012f08048080035508007c3005be1002a1ae1c400380800af3035114800c03f05c00400478bc00545f4a5c003e08005579f862080520847c350004a48066100005316e990801e02a504005408001d32117ac80182e62fc003008000830cacec803e080f9fd000b8081980527b002440df63800de0aceb4002608002c500a3c08036300a4c0010125cdc002a08006410487e080020800b1101325c80467f665000624b2fb4015c1adb8c014a08003b3c6aac081fe,
  0x82de2f000280814408011a120139881c20803bff01e5bc822c0800737049b2480960828ad10000f08020107810002e89e74c007e134658001405441000461b854400122209800020080009508000a30293c100d60ef07c002402777401aa080275500124880fe080077900221c804203df180090086b773000158801c0803a1500cd20801202b584001209e47800022e767400280801ea10025bc802624b94800823c96cc002045acf40078080016f08004a9015f2d01ba0800ab50b0cd084ac15a9a80064080032b040b9080148076c80004080004708000892c2441007a0805ad3004b4c802808058a901af34803824bb0c003002462c00420805957000328804c080009d08000e50a8ed1020a08a921900006c8066084b743000030803c0ad718004a5eab34000a08002c508006ad007a71000201d09c0004028dc4000e5328b80018656d0800de0800907060de48004,
  0x803c85000c908008045140001208020330b6f6c803a0804b31005a1880de55c134001452501c0058080023900dcbc801eb4b418000608017cb015954803808002e306136480b2a5451800b60807cdb00bb9480120803ebd01bba880840800d2b06b260829208000fb08005290157ed01e2c01b8800169db99c00080ef3e4000a080009d08003d701dbc9007a2f3a74000a5e956000205f81e0003a061cbc0030199c2c00cc0a6434041480dad40018209cf4006008c0e6900005480900800b5700170480381acc6c001e080097100a51080340823783000528800eb6edfc00180344740048080019100ae748034080089f00513c81280801c1300568c802225821001ca08302b300008c80840802b990a07ec800c08082090125a480d208036590053188088080afa3000348802a48ea0c003ebbd60800220800f250011dc803c08009ad6d10c4804a3e129800e4,
  0x8162c700018c801e080588d027558802aa8bf4c000eccad68001c08000ef01db20822208000e501413c80d408004a3085a5c801c08001a5080025f00984d004808097f700d7dc802c041cb400069022e8004e7d1b5c023e080008908000950c933100e4080024103f6d88264960a2001020828d650007bc80083bc594002e08000ad080022304c531002c01ac0800460462b400680d22ec0016080046308008590043b10080019e5000ac1a04d801e6080062f0b708480b64831c000481869500072080013700d1fc802408202af0004ac804c0813e9b001284806206dcd8002408164ed000160807803cef0004008001c90094508038080009d0173008072080f3af0057ac812498ac9c003e0d29f8004208048e500039480dc9e9ab4000e02770001f0080042d0aeae080601e94e0002417ec3800da07c23401c208013870113e0805205e8e4000c0804b6d02bdc4802a,
  0x4d404005e0801bd90149e88044080159b002ec0823a0274cc0028080763d0016d4802a080750700a5a8801a07e34c00ae080009d0191c880400800aab0037988048049458001405ae60001c080018501a0288114080033b08003d101e301001a10fa54001e0800301615e90801c0fa7b8000608031f702a0b4805a08069170004688014354a70009a0305c4001e16020000140cd53800f6714aac00ae08011c31769b0807008001b71036508104080635f00278886600800463005e48802e046bfc0036080c5770040e0805c0800a130026a8801047f92800a824f6d8002c28b4600010080011597668080601a79c0005a1997c4004a029a28002e08001b703a62c80062a8eb0005408003b300a3f88006025134003c08001510302dc80b47d83a40020080204705e634805208c6e800380809bcb000488805208000d30800191088b9d001a080c77f0002b08046,
  0x8001f7232f08802a0800bb913c35c800208002a5034de0806408005ad005ad88018078df8003601ec3c006009e7a0900000c80c8313cb4005208039fb00dea8804a080109d00220c800408001b7219c3c801a080657d00d8f8800a08000f101a1b4812608027950015a880d405e1f000ac08035dd016fc8820a09fb19100000c8018082224000e0814e430001e88012080416b000dfc802a01f700004249c1ec006008016a9007fb4801013c3ec03a40800125162e6c82bc0800c315192dc80386d0da40006080004708000670da361000a080b07d00090c80260869f59000200807e28d83c000c0800c8304edcc80300800c91013c0c802808003770800599008acd00140913b400160804109001068806c04b27000060802fc3000abc80080811b2100014c804608006fd5dc198805a089ed4001e08eea800840df47000fe33b6ec004c08a700500009c8008b4f74c003c0828c370002fc841802e3ec0050,
  0x88c644043404e09400121d6750006608aca9300005c809a080021d080028700e25100384e60e0000a0f3d5c00925d5408005803bd180024083ab5f00009080a808030fb00e160803008013d50b2980806e08017cb072664801ca89f24005008006f700ac8480220568980008080023300a8e8803a08054350044f480560806a8d016fb8800a08041bf01aa848030bb63bc003208006a3002c8080ee6e62d4003c052bfc01e205ac2800de01f9ac003008011e7001624804e080135d06ef508034080031d01b318801e08037a900294c801247e2a800202fccd801720a8abc01ca276b90007238c17c015c087a4490000d481603ce43c006e08000f12c22888060089d8430000c8800408001af22eb7080601ccd70000208022730068e48010080206500ebbc805610a3200040082afb300012080ba17a4d4045e080015d080045d00df910012096420f000014800a,
  0x80013300eda8801822b768013a0a97ec016e080624102024880a6910dac019808001a301380c801e08387a300057081820f64cc006a1cfcc8020608b4d690000a4806012356c005815ceac0024086be930000fc803808169df0004b480a80840ee90002848006080c6cd00059880180800b1501f8e8803a0800199080028d06a5cd009805a11c001e08002e30366f880460fba0c001404dd34004208012790015a080900812bd5000200806c03725800040803e41002fa0803008002b309c3c0809c746ad80264080003b0fe4c08242d2c07401b408005f30be5cc808c080ce4d0002d4811e0802af1000780806608161a5002acc806c080015100bf048048080035b04647c807a0805c3900053880cc080124710bf40802806f2d0002a082a4fd0006548002080460900a0e8802804f7580032028de4007e2424c8002e022d7c00560801f1b0258a0809a0803d9700060c80fe4e91f001ea,
  0xbca7a40024080006166a9bc816e0800d0106d218802a0800065029afc802a038430001e08003d7012e348018080286100fc0c802c5601dc020e080025900cb1081f8080013d04faa080b4080011504924880440635b0001e08007cd02c614800c06899c000c08016d9006094800a0803145018f308056085e279000104801226bfa0005e882d8c003e08012df000ec8801c23ac9000c01e9f90000e08005cf0608b4804c080074b00a41c807e08011d702f1c081c42f8c18026e05075400e00803a790006dc80182ad63400600800b9904415c80543e381c0016080463d0060d8801a377a4400289f91ec00f81d3984027049d34400be67d50800d401d7a0000a55850400060a53c0000c495e88002608007611db12c802a03a988001008000f10800119065719001aba6c6400420808a770081b0800453d348009e080060d0089b480b2,
  0x8006cd0210608038080143b02d9b08028082d74f0001e08050116480026a081449d0007c480fc080014b03b704803408015c50061a481288ce88c00900800f9500299c802e7be280005408002cf005f58800c08008dd0afbc08036081dcc500048c800e1384580028080006708000c58b996900122334e4003e2eed2800880af9c8006008000c1012828813208007c3016a1c806c083a240006080029300f9f0806e0d768c022c080060708006fb0047f500020801357004be8806608006410127c4804c0801b2f000e4c807208000611181d0807201c5cc003e0800d3f72bd70801608069b300a9a4806c21f53400e017b3ac007e0806745000cd0819808002cf01ab60802208013c30abe4c802a0801ee3001098805408007cf014ca0801e0806b05007c44806008001fd0435fc8044644abc011409062c100002c80060800925003628807e097324008408008f50542fc82680800af300afd4804808016a904545c80980803b03005704804c,
  0x8013ff00141c8024290acc002c0730ac001c0811e2b0000fc80421945c80084100006b3a4df08008907a00006a0801025002c1c80560800a31001b80811808000c5098850802608029210006d481cc06de6c00502ea08c02640800ef9001f7c800408018771423bc8008a0d27c01aa0f29a8000402ddb0005ac49bb400666e81d0000e080033d0c6c9480160800a1308b4e8800c0805b1f0005d0800c24ba18001e081108300347480320800cfb0035f8802408000c1074f9081800810ab9000170813c7a203801f40c5d5000280800737a1c700803c08208b700043880020802c6901006480609f265c0088080009d0414b48062b19710008e08e5027000054801408018fd0096a4831e11c89000a608003e50800557004ee5005a0800283080035902caf1003808001190308008010da62e000200cd2e000be53bd34000608015b50040088048080001f081df880363ca8e4001e,
  0x80a0330001a8802a5f768c000647d4e8008e0800509060c2480321ae888001008006231f5be880060801aff00084c80420800551071868800c08023590031e0801214616c001e20d3c0005c0bd658000a43b6e4000601c878006008003fb021438809c0accb00072080044300879c808a0800ad9042fd881162c8d140076080094d152d60839804ae3000640801073015318800624bdfc0008081a02d0005a4803408044ad01992c80360ca6680054117e10000618e4cc001a080e357001af08012459c44003c08075b9003b3c813ec0ad780054080038f04a7b0801c092d48001208001c90928ec802a080006b08001374729e1007a080223100d90481c808000a3080065502b82d01f80a8de4016e08003fb071390819208047cb00980c801008000c5080013702aa2d007208943bb000018807e080061137a7cc801808018df000ffc800614ea70000c2369280048080008b08001390e89f9002a,
  0x8003cb0715e080e607e59c01f2081b953000850801e085ce7500025c80642b88ac023656c9c0014402a3f8000608bb0eb00004c806402c94c002496c5ac00601f7afc00c6029430003603c894004e1b136800321c285c003c0bf324000a0800cb512c7088018080033b080059f009ca9000e1077f400400800ec300483c805a23a558001208381b50001a480122df450002c23f3a8060c6e1c2000186ee310002e100013d53657480120bbe3000021c5f5c00040938f2300002480240827827000384800ca276bc0026080005368f8a8c01c080044f012300803c0802659002a4880243cf9c0004e081099300107480022d53e000ba08005930795a48034080e5cf000864806c079a7c002a136b4800080801105178b58800408022e1000a80803c13d92800d808000df02a3788030080023b016278809c080c5fb00024080bc,
  0x80004921f1b081ce08006650a302c801e080b8d5007e78805c08003770375208024080095f0ab0b880660e014c00c639d640000c0f951800a211b6fc0046084f8e5000048802c082aec3000100804616f9bc000e08072d900077880249830b000340225d800e0898868033408005150ce2808114053e080050507b48003ab143440188067f34009415d014005c03f674006401a70c030e0bb010006008058ff00053080240a4624d000008801808001610cd6d8800c08017a5081e20801c080018d012168804208012234421ac8008060d1c0010080686300219c8066d7dc78000208024fb0320cc809402e2fc03020845a430002f88052080055d0034a4807e080155f001b1880a2387cb40068080120d18224c81c60801139008e388006075714007e0663f00044090364500003880600814c9b0001288022082430500020480021941a00040,
  0x82f3e9000050801c4c9908003c07a2e00024080026503bce88074091e1000340800805c033788066080d64300039c82220800f4701c188837808447dd00004880180368e8000808579d30000c8801c7da5d000200800529344950805e08106c00780422c400080902d25000034801e0d5218006c0800427074180804802fbd000060802573007264800c0f337c01080802f4500282480f00802a8b02ed4483120cd5280046839dfc000801d87c00160807e67003390804a02ba44000a0c8c28004a0390c400640801645003f9c805c08008290098bc8004080052f4de314801e080055dba4e9080f03c1fb000680298400088080150500d950804e0841a1700048c8032090c9f100001080341f2ca8012c4b4b30003808012412de600805808006f101c950800e5840fc006a080faab000660828e0800611026d24805008021b5024344806a087a7c700003081b0,
  0x8039b30006bc80de0800a3d6a44b0824608000bf03b2c4804c08580c000e5c4f7000100805f09000510808c08014cb208b088006082dbd500027481ae08003730355508032625b8c0012643f5800240796a0002e06ccfc007e08037f1028fc8806c080018508001eb02ec5101440803d19000c78802a067fec00420800115080025702751100300800fe9066f90806e08011150ef1d48006019e2800f608299c007006f02400420802ff907dbc880d20801db306f90c802a25ecc000aa08009d91331848016080144d05f4c0808c5b4908028206a38403000800a7b01d044807e03f4e8002a048e2c00280865db30001a4800c08070ab00045c8066080011b045de0801a0805f99010a54801208054e90081988034080001161f9e0c0c80801da50358908198080550d01d4e080cc0ec58800461b1adc003808003c73b5a44802e0ab570001808005ab005e80802a0d320c00300806d4f000e7c803e,
  0x800d3d3f3ce08046080652f0002dc8020080228500095c80760802287003b5885788b51b8000c0801c55009e6080060800a8b0054ec8036081c9af001138804213e0ac00706c9cfc0002080468d00a880801005b86000260582d4004608005571b211880201eb6a8001e086a4c00300812f2b000ff4809c0800b510016dc800408000a701afc48038abadcc0064080326b01347c8024036dbc00840b057402d60802f7509d84880a2080013704da6c80680807895012d4c800a080061f06ea90814608030590132048036080e8330015f88064a8e37001e60805d3101712481441b933c0038080e8af000d0c803608022ed0062e080422c598400181151a4000a08003350051a880080800907adcbe8802a02be8c0046103b1801980801835021858803e0801bd9035324802401f1bc00820828c8b000a5080020801cf300353c8006080045500d1e0805a020c1400cc22ab540024,
  0x801b0511144c8010346adc002408011e700df74801a080230302690880a008009f50056b8807808020770787f881a4080082100ac8080b60794240064080016f0378e4800c02f1240032041ef000a00800f591e1dd08030428eb0000c08c981100001880080800779177d8880be028a7c0038833924000a0801f97000f18803e0803a6306881c803c0803ad500097485460804561000398819e08000e5025154802e0800017296670800c152fb800025019f400460801ad702f7488056080187d199f9c826a0805ea5004e28801008032590010f8801208010f300368480420828000036080413f0017c48008100009506fcac8046080036d006798803008001f7007e48800c080026b04c68080483d56f00060080009508007d3023f71002a0652d4012e111680004809de31b00001082da05ac9c001801b6e40002086bbaf0000288004080002b1a3400803608457cf00005480ce045cc8001205c5c4005a,
  0x806ddb004164802a593f88001a034a840022080599f001ad080c0080a693006570802408003ad00e4488012c74c7c001808022ed0018b4802a295c800038ce18f0003c084d4f5000118809008016c300312881c6080094f2c26a4808608fc043000020801608cb74004a39a1e0007c08a42430000a882063aae1c01ce03d78000c608001eb0800293017b9d01120725d0018e084a54000a08006a10199e0802008016690012a08064d60728000e6658940088088dbe100005480120d2048004215506400de0801bc5100d88800208019310d12fc806c3157f4000a0800511007a5880780323e800620800a31007214814208000bf05136080500800b89017d4080180800233008630801c10309800ec080069d012e0085d62e9f1c000c0803e2f03d01c8012080ae9b0003c88132080136705b6ac8046263aa8001808004ff31df28800655f2b4002a080010d080042700fe890002,
  0x884e800247ecf60001a080b0e10006d4803608001911d78c0801608002390aa0dc800c0a3a940020037abc005408462250003c48046080115900a338803e0800fbb09478c80a030546c00540bcd840006080061700ca08802c080374f007240804604ce5400301b930c003816750c013608037a9001a2881be0836de700016483120800373009a888148080e72f00010880320805d3d001ea4803408001bb062e44800c0800c9d151944801a0801145003c70807e080077903c4fc808208005ad0499b0801e1054bc003648bb68000c08075a700b130802a03d61400264855d0001608006df00ba24800608000c70870d8800208004cf005c448016080259f00bb3880c0080321d05a04880080ec1c8011a081f73300007c80640808df700231c808008992406c4bf18c4005617f908000c0806da5011ab0800c08043af000f588006146fa4001e03ccd000163cd98c00e4,
  0x189b6c0084035aac00ea02f9b000ee080033b0054fc80060803ca7000e58812e08200e70002bc805e62091000140502e8001004a178002a09e01c013e08019330009d88176080b663002adc83be1037d000420800dd5011c1c803c08eeb8b000024802c976e4400340801297011154800e22aa08002e0804bb5001494805a43bf7800d2078cb400e60800dbd02dcc88058cd39c80006048b0400140802fc30a92c4804002e4f4001e08299950000a880440801e6d02d230800c0874a650000588010084effb0000d8817c080067f1379c0811e08001bb00a58480243aa8a40002082459b000088801c08040310294008020089b1fd000040801202a094012a3c8418000e08001c906cfc484d408011a500164c80c0bdfe84001e0802d43006ec88066080038b0083e4802408009ef0046fc804208006bb041b30801008001f700bc7080c6080002910a55c80368f3ad80078,
  0x82bb8008e910b3c00080800b51001a548066080056504f040801e97e574017a0800425027bf0833441c238001487b680003a0806b0f01955480960772200020279160005a08d6a9b00001480220400f800a445b920000a892cbc0078a2db0c002a08012b30c0648801408a61870000a0803c249a28009608227a500123481922b4908005a0801697001c2481720800665bb6080800c32bcc800320b78f6700000480580800047080006103fccd001e2d8a78005c080006d08001a30639a1001005e74001ac026c4801cc080c96b000cf080c208911870000f4809c08032b305c0cc800aa18f80000c084384900052880f008005d500589880547c44600074080351d0049e880720899edd0000f480eeb4604800123c297c00ae03b6b8000863791800340801f0f001ec0800608000c508002770142bd006602626800ba0801a1701e504800e0980d80006,
  0x805597016e3c801e08001f3026a6080320808acb00055480780801567058de4804208489a10000f880e40801d21000d0082ee0800b29013f7c81ec080059309efa4801208003b9080049d01296900160801693001fd4804205af780072a62bac00aa0254c0014808009f5015570804408000c508004fd01a889000a080029507cfec800e0800e1d006bd880040804e950121508042081ec590000fc804441faa400ac2a0c54001808008cb0057fc800c30d6bc003e1ad59800160965f4004e0d2300009605424c007408000e92791ac817208012790067688278020af800fa1ee6640048080e17f0004bc80ec02201c0088081676900011482c008041ab04dfcc802a08015c5021ae8801e059ac4005401c79c00100800101080031d00dd7d008a080a8050027c08032065cbc000a08020ff0013f880900801a350030a8800c080d951000390804401ff580052db98ac0012080040904cec0804208038350526bc8002,
  0xbd45c001256adc8000608036590008f480180800be901350c8018b348340008122cbc000a028848002008001e7007978800601db9c008e08000430800089131281000c08ae880074d01f80000401bbb8008acfb19c003208001b71df600832408b02800ae5705cc000a0800175231288801808056e7000828800c080102b012600800608004250119f480ae01c33800c602dffc009e1ebd1000166481d404340801ef7001b5c805a080020908003350252f900280800841243198800c08005030131a0806e3d41f400540800a99010bf4800672af10002a07c12400100800a6f0024e4802c086804000a033d50000c08a71050000a8805a080032b2466e4807e01ee8800de0807a05000b9480240ab3a7d00000c800c0800757b397b480aa0806f110002a8803c08003c703200081060800e2f0162e480d808135c50037bc806802ba3c00060801169001d988046,
  0x803b53000438805408002c5038e80801e2348f400120802a650220e0800c0800097080013d0375a900a432ecc000ca22da6c01d0080a5a7000fac80820801ebb00ffd8802401d4c0003208005db0b0fa481b6b3f0f001740ffed8002218ed6c008c01a9fc023a080d1990001d8815c08000430800469036a0100300801b4f000fa080360eefdc0012066b30008eb481fc003c2f8f440006083ed490002d08044ae0908000a02f754003c05352c000223c558006420cf10006c080076d227358802a873e1c0012081fd7700114080421c87bc001e080274d01098080360805e2100db84803c09b123b00000c802a08000b3035fe8803e080068504c97c8046080017506c6c080660810499001944814602172801f80800293010f5884e00b0a9800e808004b10274088006080cfb5000b04802001d05400460800427013cb08020186a900150080091d598f30800a,
  0x84348f0004c8800608059d100909c807ac490a8002e87e1e401ee0802e0d00229080300812413001e50801c08088d30006d8805c6018a0002a0802ccf01f4d480282d51b400480809ac30002f480060803db501a9a0831a08001af2969b480240fc83c002235aae0002c18000112561788016080151f0d7fdc80aa081245b000118818a094cfab00000c8072082a0f7000810800c087c4030000788002075dac000c3cc41c00b40335840090931a1401da081b29500152081c27079e4004c080016f018bac802039e2ac003405ef5c002a0830e2300019880420800841040d94803c08004c700855c801e023eb00008093980002808009430e3b50816408003fd00ee188234080599900070081f808000710a5ad080282474400030080062b080089f0032a10062080125f001184800a08005cf00b718801a084754009a08000c50e71e0802a080074f007fbc803201e20800280802c810014288078,
  0x2dea60004e081c175000084802a0800611015f9080780808f8d00078081920ec97c01c2084c81d00004884f401cf70003006b1d000183089e00028b527b0001205aa140020080a9b1003484801c15255c003208001b1009290800408055c900526880860800a610356cc800c0809bc50003ac809a08155c30004508032c6ded4000a080128f03c2b8802c0801139369920802a086968f00017c80180803167000cec80e2065ec800fc1e08a00278080358f000f10803608008f5005d14803410b59402645a6084044a0805273029b80803209d290d000014802a01e788000c6ddc90003608049e500cf64800a4b47d0000208008dd079d9c803c06697c00189751ac000458eb1c00560800ed100f1d0800608016bd005cbc80160aa14800a2080075500cc6c80260579e80264081365b0002c0807c0909b11000018807a0800761012b2480523831900084,
  0x80bc3b0010d480683331e4000c045a94001c0864b9b0000cc8026784e980016080399b00decc800203c538001084b778004e08000c705ed7c80540801a2d1bd134803e034b68007e08bdbc001821781c00280800e171780bc807e08003ad00ce40801e1000025bb902c80480e2d94006027119403e032288c032a08008514aea20802208063c50020ac8008034f340042077fc8000a08142c90002dc801a5cdf8000760ccce4005a0803dbb002460801208a2ead00003c8066080038f45d5f0806c0801e95004a88801e0855fd900003c80fe0805803009c20801c4a0ce8004208361a30001d48056d3e4e8000a02c46c00922cccc0003420f208004ed2f30c0066080082717a15080140800d850065f880b40814f15000220802808003b31c7c70802a0509f400240ff1a4000824611c008e0800e1d002c88803656d144007e,
  0x807063005a2880046880b0001e11d17400860802e2d001ac880480cec4801f86f3ef800720800d010018d4865e0801633008808800c080006702463080500804289008570800c098c78006a0800e75014b74802409cf24002c0814287000994802a08000c708002e70d859100160e75ac00260800aed00a7a8805a59b99c001c53badc0024999564001a080045503ab1080300a6c1000340834867000258806c08157e5000330800e026ca4002a08000ad01dc6080dc0cbf5800802cf668000c0800a1319aed0801201b554006493edb4006209682000160800b1b2e79dc801e08002ef018e58800c0c95a0003c1462f800240b3e20000e0800833017104800a08000fb01287080d8811c80003605d3e4015008005d50170ac85005a28b4020a44ff60006c08068090002a880480411f8008801cff8003808076c300e8188022,
  0x802c2f01b2b4809002803401aa085972f000110805e0800b2374532c84f20806a2b005c7080b694756400220680a0003c104538001408000d30991008054080a20700045880221fbb1c001a08038ff00b9e0804201f4cc004c080095519c65c8084082ce15000264817437bc240006080bd5f000168807a08003f107e604805a091e235000020800a317c4c00b00a34d4002208be24f0000488024080025f031fe080200800347056ae080fc86c5e8049c080268f00ee508084054828001e4f57140036081023b0030008032080386f0018948010080d7ad00041480ea08a30b5000048806e080427d003464800c05c59400307a6e3c0006080267b02d568802e01d6dc000e0813c2500103080420833b0b00015481840cfe1c0050082f36b00005c802e08001cf159228817018c41800100803d1b0045a8800608024f700e0dc800608006490799508012080071f0ed414802c083a565000074804e,
  0x802d430782fc80220800fa1062dd880120800fd91c68e4803c9765e4007231051800060806839002b5c803608001b702c070806208002bd012bfc80c60800c773d8920810e2635cc003a52a3100072080358f001c148006c0ca20004a080843b0014a4800a08185ef0006d8800c0801c2b042960800e7318ac00100a5eb2900000c804408b0b5b0000a4803a0800665002c88801e08001a500f4748090100003b3215dc804e080b5bb001fb0801202bd7c001808000e3010d94800828170400a27ff448017a0800e9b52a9fc80280b86ec010e080187f001f088122039d2402a0146c9c03640800fd101e6e480e4080045507317c8012276ab0000c080078d004038804e080aeb900933c809020b4ac001a19e9280004044ee00044080107900bc98800a0777cc005c0804d050228c480a8a0263400cc080fd1900119c8010057d1400e00800623057df480180829d4d0000bc8078,
  0x1cb6c4001c3f51b40006404100003c0801051011778806608003fb02bc8c8012080019900f3a880840752100078080016f222360803208029e3010b1c813603345000c808001f32f0bc080640800d3d01042880447e9130001e03f97c00401926cc0084026ba4005a0821a630010c880380aff28003c08100150001908012080102500574c83600801ac900149c815a19cae80024db6510001255afac003e5422f00036080003506fadc802e01c998001808000a712ea78800e1ba39401960841ba300015080e65243a4000608004818a31488064080f6cb0018f08026080006b080010f02f12d00760800d2d0052f8809808aa6a1000038802a0803d730007fc802e080683b005c58800e12cddc011808041770015b480080809a8b0069ec80460803929002d908012394d4c00327e34e8005e080006707c6d4807808009ef0054fc804a0800d1f5d30e884f2085d80300005c80cc,
  0x183538003c0801a23000980802e349fec014a040e3000c20800de502ad7c831608010791b0de08048083cfd3000330806008002dd03147080f80803aeb0054e0808e08006d30183e48050080138110b6d480301565b40006089879d0000988082080059f28adb480d208006b90035d0817c0801625003a7881a8500da80014145660000c088b08001e0801edd00d304803c0801297013114800a080015d02d780801e0800fbb00882c80de08074390002e8803c029bb0004e080062b02ef2c800e08001fd080028d013169002e04af4c00720801c3d177858812608013ed01a0c4802c98c834022c975e94015e01f8e000b408000e502007880f602f2b4018408720e300009c800802acec005a0800fb5023140802a080045d01040c805808000c102349c805a080009d24aab8808008000ad01d848802a080037301965480300901a2500002c8052080075707e450802c03f6b800a0080024b00bcb880240591f00086,
  0x8000bf96e2c4804208a790006408009c7001e48800c08540ad0000f0801403c2a80046080426100db24802a6c505800786df638001e3352bc005a01f458004233abb4002a08000a70213908090209d30000e0c4b615000004806a08159070026a0801e08008590de534801e02db880062080023302216c806c080792b006284801608002b30064e0800608034e1026c04800e0800b99117ea8801c0528000068bc1e5000100807c070002d082480804423007e808196080033b0090248390080570b01a8a48008080768500673480fa080011b01fd1081680805efd022ce080440801b651274788006081d7010005ec8012107fd8003008010b100ae88802202516400560fdd180018107ba8008208158c50000fc804a043b1000640804aed0009188014066ca0001008000fb08002810367810044,
]

theorem S0 : RSFrame.seg 52999595000000 52999595997422 0x410400000110500114410114104414414510014515145155510451551454554554555445555155451555550555514554551555455551551551555551515551551551555415555550555455551555555551551555055554555455455451555555555551555451555555555551551555555555555555455555555555555555455551551555455455555551555555551555555555555455455555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555551555555555555555555555555555551455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999594991808 0x0 D0 7639 = true := by decide +kernel

theorem F : RSFrame.finOK 52999595000000 52999596000000 52999595997422 0x410400000110500114410114104414414510014515145155510451551454554554555445555155451555550555514554551555455551551551555551515551551551555415555550555455551555555551551555055554555455455451555555555551555451555555555551551555555555555555455555555555555555455551551555455455555551555555551555555555555455455555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555551555555555555555555555555555551455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999595 * 1000000 ≤ n → n < 52999596 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999595000000 52999594991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999595 <= b) (hhi : b < 52999596) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999595 52999596 RSData.cov b hb hlo hhi
