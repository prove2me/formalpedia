-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065012
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:14:29.42955+00:00
-- url     : https://prove2.me/submissions/a8a360a0-7dc1-4573-ab70-8afa9aa03069

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065012. Every even n in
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
  0x46ca40003c08024bb00cfd880600841e1b000498802a080648500d6ec80208fbacc002813ab4400a84e654c000cc0dfec005007f99c000abf2b480140080222b00fab880420811e5d0010848106aa6bf800020800e1700505c800c08677fb0000748040080144d009804805a08004491545d8800608016eb040a1c80381487b40004080244d002754801808000ad059ba4800208026590131f0805e05ddd4014416a21402160806c91000480847a0801183024114801e0800f07002cd080320b044c001601c5c0009608000899b490c802a0938400024080015d00e4a88020080127d02285880a803c328007e089853900001c8004037b3c003e0398c80016080461301071c8014112c940066080368f038c78803c080ffd90001f080280800b4760d80080080659b0005a8f165c000a080020b00da588002081228d0004b4801808220310003a480840802ec100418c95fa,
  0x288910002832ce80003c0800ab50799f8801a08019cf00d4bc80f408085fd00153c80380b809c000a1b55f8001e08001bb24417c805a0829eed0000788008181e5800483c34580022063f84030809518c032408ce5a3000034818c0800b2d1abc24801c69318c001e0801e01170f108024080028308005d5006a3900180803a03000a68804208003a901ce9c8012080c96b00027080120800fe9002a6c801e08000d375c15080720824fcb00024c804a07ffd80016728634001216dfe800547cfbc0003808007b5004850802408137c30008a88166082ae4b000204801a026b28000c080bf33004c9080527575e400060803a2b044dc0800c8773c8003c081359b0000f080bc100000dd2b8b880040c18f0009808020e700b600816208005d1106304832a0b68a801da26e28c003a042cc000540301f8000806f1e800340403200006080bb4b004c2c802a,
  0x26b1a404ec0800eef04192c802a1939a8000a08001e725902c800c08004ff71f0dc800602b1d0003c0fac38005c059b000028080002b07d550800e08b0c1d00004480300803daf01fd1480100cc93c0032080193300af70800a02115c00481485fc0030080bfb900264c800208011a70015b8801c08004d500cf908018080137b027fc0800c080049d00af3880380df0e800120d4924005e0801a6b004f6880300822ed7000168800c082207b0008a0803008041ef04740080320800e2f25c40c8094233d9c00de0801ebb0ac698802635bd3c00782046f4011e08009c7006240831e08072a3003ccc810452a2fc00640801f1b00a0a4801a0808015013400802a09c8240090457034000a1fbd08003c08004251d160080087a54500006115bec000c08066eb00148c8004037fa40012080026500ff60800601bcb4004a080017f00f700802490482802f4,
  0x4babd80060885fa8002406b2b00054c13668002408023bf000d20808008240bf0003e0800a3dd064006e080a6cf00a8b08022a3f47c001a146e8800ca0800ef92c3c4c80c20800685013ca0801e081cd930001248004080006508000e30322750050061a5400a00eae940006979d10005a0dcaac00ea0800577057d6886420ee7dc011a026cd0001408006076306088016080009d0800295035b5d003608060ad001cb08032080155f00216480280801ab9000e7c801a080842300bc68803682be9c001e0d69a00100080060d005a608014062fa8001e080040f0200a480ba0907bcd0000288072088778d00002c80120d16c00006022f54000c0e61040070082452d000ccc800238850800880dc1b800080801b2302a0e880360bb56400960800083a472008064083a1c300028880480876c6700004880540cb40000aa08006a1006a0c82520dd5a800ba,
  0x817983001554812208000e90ba9508048ae3d4002580800e9b061250807e0801b050086fc809c08001e70db3dc8010244e24000e01d2600030043840004e0803455004aec803a22f5300024046998001e01d9dc01ee080de7d004df0806035861000e2080003b0657fc800c0800337056e4480b424f8dc00240800ab500534c80fcc4d8bc00a208667750000a883fc08003b901d130805c07e8c80004028dd0001e0801cc9001b248024080093563b4fc807802298c0038080032b6c1de4803a087f22b000048800c08005b3283f20803608041f3003f9c8008080035b15d42c803c0801945004e048042834328000615e504008a050818003c08000b30800313094491003c10280801840804a8700f2d080a4080202d0025b882b81039e80040089e9f50000a8805608d2fc03ea035938005a088dc3700004480100805a9d0002ac802cad552c002e03f510003c,
  0x4f638002a080059517631c801e083ca450000788014934bd000841617680166082da930000b480080805a170008148016099660008001c1200028532a1000ce0800fa7024574802e08001c116b9a880502ea0680022080240b00090c801a0801ba702878082b2970ff4026a0b5258013c080413f00a95080baa943040086080cb09001670803ab855f4000c080edd900438c8006080c8dd003f48800c0802ae302c460801e080a5d300822c807e8187480054080cabb00024080441a3a3801360801505006a2c80aa08043a90003e8801834035800040800e8f06bdc0801a083cf79000374801e082a935000170803c0211e80090080089b006938805202c574003008017d500252c805ab36880005c0816b95000a2884540800dcd0fd4a080922252bc002803099c0068081f7c90001fc8028080035f00786c802a06e208000c457e60007e2bc9d40048,
  0x800f4302ac84801467f5a4002e08007ed00a4b8801801df5800020c70f2900000480122aef00001226113c00520323b800080800287005e88807c08000df00ff908072080471700045c80b608002ef00cee08172080b26d00030c82b408af55300004481fc0849f970001a480a40801837002bf480f60379d8001608093dd008904802a080bce10017b88006081afed0015cc80de0800e4b025b60802a22ab5c00440817e8b000754802a02e9100064080080f932dd8801e06a9a4006e0800097080009d01ed91019608733bd00003c8018080247f00114c804a049ae0000c137608002822b348001208086c500026480360801d89013518801a080092301d53c80100800bcb009dd4803c02ee0c00a402fdf4001e080224f06f9f880c00376b800940ea210000608044530029dc84fe2dd488018c03015000240741d800260ac054002a04ae28002208005d101233c801e,
  0x2f4a400408addf4001e685f9800900802a89051048803c0801a4d0558f080380bf920000a08008e900fa748008084699100011c80ca06289803260f5e9c00ee1c4dc0004834e45000262049ec0070734844004405ef1c00700801b47003624803e09628c500002080a20808a85003f1c8046080028313edb0801e080ce7b004794803c0800c5b00167480b00f3aac0084024c7c000c01dc44003a0bd97800061df64c000c08002b300e9348048080060d02e794804e0bc3b8000c08005ad2eddc080ce0807dbf0008a4804c0803e0f026c948044029a4c004608014e700f5b88030269d78002c080030101ea40810ca8fa08025e15b2a40168080f26500024c80388a96bc009008045af0098a4808e08047bf01e2d0802a081e9ef000bc480ce19c280017405d548001808657801900688c8002c69dc30018a,
  0xaab12800c0d686480068028448000a4dba640008080038f0800469004b2d001608043f100b178804439c1900024087d84b000058801e4e1ff400602789440018c715e40106020fd0026c4d3258030a08007bb20058c800e08063050059788030448ec800b41c5ca000ca0465fc00e6080067f2d74c080fc0bb6280018024b48008e0802f05025d64801808009ef00183c800e0800565197d7080100805e070005108024080006108000e50f499900120806ccb00057c8054158c34002034c6c4001808390c000a0802a5f0005b8805008005e7004f2882141fd79000f80801ecb000ec0818001fb400370080060700dce0802403cd08001e7dbf740020082a28900015480360800c310d6910801c0800dc910819880140800fd90093b0806a0b0d6c000699ad10006c20365800420800e1d00bd0c80020800d018a6290800a081ede10000b4808c,
  0x804ab1000480800c373728006e080a1e300017c80706f8ff40020859f4c00769c588000080807a93000410803008012410046908016080013d0272f480360801d870d411880c608002d7055344802a1c60f800e408001990f0e7080ce196a2400baaec440013c0800119021228804e0800d3d01f7f4803e02639005ee3eefe4004c097c35900000c80540845b1100045c806008018130113f48042080007108000d36191d100020806e0300074c807e080cbff0001708028084a65900018080020800a31aa8ad4802808006c59fb3ac80e07e4984005a01d2d8001e08005290afeac8028024384001808aa06b0000cc80146c8fbc001071610c0030080142f004f2c81380ec094010a0873637000050809a031f44004e2ff4000096714a8c006e082f4470005f8822c0470a000180a19100024080042d96e1d880ae0800a67b9eeb481aa0800bb700175880900276d80060,
  0x80214111ad20806008009710025e08050682d80005a08120e90000ec80420800f6b006388800408000df1dbbc0816e08006d394c80c82d26b43400348080eee10012d082da028524001a08005b300b558800c08000ef08001190151d1001c0801a690b8548801e0800ad95d050480389bf0e400122cbb28004e12a084003a08020e307a448802c1757c0001608009f777d93c801e060858000e0883f1500002c806008095350004548054080198107ecdc800a08027c5000cc0803c0800df336ecb880060a4db4007822556400260dab00001c03ee68003c08041e7003ed0802c07efc804ae080d8bf0003e48026080063d0025d08016019d040006072558003641172c006e080d745000e5084c6080844700321c8056085843b00002880400800d2b47ed888008080582b002278800c089e300018080076d03c7c08034b1d1b80012342ef400140822bef0005d4802a080015b033a18801c,
  0x803d3301c1c08066080103f001d24802819e204000808410770003f480cc080e08f001b4c811e08002b3459e4085480802d49077c9080b208002830082ec801a0800e9b09a478802e100004715444c802c3a69b400180802ddf0070c480221ef9300030087c8fb0000f0802a11199c00120802185009df8800208003b9049874804609c9d8001e21ae5400780814bf30008dc80d40c7f42b00000480a804895c006c2bf26400902b70e403ba05492804a2080033b05d15c803602077800061b4d0400360801ee3002d3080600814669000150803608029a100312c80140805315002174801802eea4006605dd00001c088b18000c080160f001050806c08006230107888024b93a3000500800f0d6895d08036d921cc0012080024b0069a0801c04510800f00802c0f012a38800e08046b1004714800c0801aff0813d4800a080009708001510e1c01000e044e6400340807aed009e34804e,
  0x8004810058c08094099cefb000018805a01abd4007208006a302928080129019ec00aa080146f115918812c081529500041080181c348000180c089000221e0eac00b40c5b740030d3764c000e08002771230c8800a20e71c008a9b880002422a6bec00be1b8a000246080106900e3ac80420800191080051701a25100481400a0004e0900f75000024805664aff8008a0817ef90003dc80a8080016700aa8c80a80800ce5010bd4806a080862100c570809608006794925f4816e080325d001f68805c075bf000240802419000e48804208077b300a6fc801208000d308004270556a10024080011b7a56a8808201d514005448da7c00383c2d440036080069d0028d0802e0800751080078d0024b500142c2ea400060834007000080803099d2e0006c0800a57001d3880820800b5d01e384813e0802527039fd880200faa780012ca438c0022034c2000120801b4100d5fc809e,
  0x3d590020007f0f000e25f8014018206dc58001e111bcc005801e78c00bc6891ec00e80800c41001a34803001b4a4000c083d6c0066080713300fd508006439dc4001808002a500806480780800b4701695c836c25eb1c000c080b6330005c4800871da5400302111ec00cc1ced34006622a260000401ad18001e472f2c001a0208180030098b78007808038d7000b08804208071f501118c81aa0800a9300a240805e4b05f40176080079d0ae248806008000bf08001fd01dea9002e08000ad02b7f4811c6660dc004807709c007025a9ac00060800d8d0673f8800c08329cb0002d080082ffba000520bcbec004e0839803000060802cad4158057008080bd000e688064080360500b6a0809205aab4004608004638a9030805a08091f30022ec80bc080648d000ddc800608041ef0151e88088072b280014,
  0x1b57800e2081039100144c8020067714001608003e50052388014671480001c1b6d6800a208082cf0001d48174075a14054c089f0ef0000b4802a0b7a5000500cfd3000be08005cb08007f70040a5001e0279a80020081afa50009e880180800607002f98803c4409f0000403bb38003e04765c0024080290309847c80040ff7740018080a6c10008c4803c87806400020804a6b0264d080b408000c10800185079109003608073030030ec80240801ebb0648ac81b60803b5900e75880c0804aa8003610ed9400106b7f9c00a20801a17084c48802a08008efaf22048036080100f0fc9a8816e1037c4011608008e100871080a69c257400fe080872f00068881ce18dfcc0030080a27d00a15c80a80813bd100085c812c05c0e400300801b4f00be4c8034080023b00792c8066080205113f770801e0800d8700816c800608003c706be088018080340f02257880983ac738004c,
  0x8005994a1290807c0806949000fd8800604cd6400fe1f84f000340801bef048be8809e0582f4000408003fd00c894800672d998000e069f7c002e0803bf5031c208020421c6000300816471000740809608005d5009554800408023e3000b4c80120806e17000258802a062904002a0800f0d0014408090080058131f86080ba08001af0518f4801aadbda8034808079f300246883a00801ddb004c38800e3aef640016da7de0001208093ef0006e4803c08001df0425ac8002348ec00384aa6fd800883b62f800362293140006020c100020088b4150000708058080006b03d2c08048080144d1a091080a2080a187000ad480620447b8000c033dd000040802195002358803813790800a808001fd07a63880c050d118001c088b48300009080660aa82c007405b48c000a08016e1000ac8801e080d27f00030c80f0080043f02b58480300800edb007b24813a,
  0x8068110032c480503607e400ea0804fa500d460813808020ff000af0815c8a2e28003602f9e40010080025908706c807e05b5f0002c7aeee800186b2c88003401fbc000120800b571923548006080022d518c10809808000950800151018e2100180801bbf02e55080ba08000650d0534800a08016bd006b588066080299b007c5c81aa0a2d3803e003e2d800760833c9b000174804208008150758888038080612d002d28804e030db40022090caff000018800c0800fa3002d308006af251c00b60801c2b000aa88016080042728ecfc807837e8c400f6206250003004e4b0003808008510089208010775b000002080166d01404480101bbae4003e021b60001c08169e7002208800e080949f00dc1c805801f46401680364d400860803eb9000e808006189df40040080544100423c84406c886c003c080594d000d2480300c400401ce08007d320ba008138,
  0x29928000e2f075c007e3236b000a8a532e001e4081d4d1001bd8805608000c108001010582bd019c0800c83028f14803c01d0c4004408000d30b03cc800a1aad20003c7d59f8000608018850018e4806c080024117964c801208004fd01f4a08068080112d0128b08010080049d2af030800c09d595100001880060800dff00168c801a0824ac9000068805e08137110007d480a2080003d056478803208005c91c50d4849e0eeaf80042028bac004608002c508002e7005e6900b6080009d05585c8166080245f029f70812c0804d1b007f68802c41e840004208000832d0fac803c2c138c00160837fdf00025880d40800989016c70800a080010701233c801e08043af003420805a08735f100015c80260622a000640800cb995242880a27746cc002008155150025f4801e0800509074ed880124caac400280800161ba7b8482a008c445700008481fa08002e7006a908034186a9800203659a800ae080029504acb4804c,
  0x802e8503d428801804a1a800788c69b800ba080050305a74481d4d7d234001820580c004e08003378778f08018490b00001e02bc2c003008036f700deb48038ab30d4008e08006d306dd5880201711d8000c3e7080003c08031c7001528801e0805b79000d1c800604c7c000408178c0006808000df08001070e2971007801e88000ead6fd8c000c08005f33e7994800a3271800006080002f080015d090895001e0893a73000078807a08a0b6700001c804802b364017a25ce4001f2cba7b4017e55722000805a3ca003d6c80cf4002a080041b07d760804230b31c00300343440018080035909fcfc801a08020ed002b88804202695400060800eb71c16788036027dfc0058301fa4011401e7ec003c080244100a8e480020bb238000402c7c00014080fd0f001948808a080033b25061c803c0800503004ba48562,
  0x8101110004ec80a46c1b9400a00802135001a4c8168081edbd0001d4803808001b100f26c801209c4a730000088040058d58002621477400360802b69044150801808021b300c6a0808204c1c40036051030000808002bd066260804e02a0d400100e7204004e07b018001e08008ad3e633481a008339e30000a483b21d94480230210ce80030080d1690005f8801008002f91d45b8800e2a7c9400a81abd3c00183fc68c009408000493dcb5480300649ec0032082b0af000280805233276c004e080153d021fc081520a4f8400660cb89000b20804a570025a4800e0808fd5012b30802e080598902d45c8002143390002221abe400c8081195300016c80060627500034076de80048067d28000816a038007e0805437000a1c80044dae34013408000590cfa6c816008001cf00c9fc829c081948100060480840800ce304b3a480b2,
  0x80661d003300810a085025b00011c80166785400078080003b08000470ca351005a0829e090005dc800e0801ec100e50081d213cfa4017a0803e81005778802c1b86f000a808094670024408048026170005215ffb40014082fb630004fc802408005db9c50a4800c7f42e4000a080022d006750801a03467c00a00802b6f0cb09483f2027568019e08023dd00428c80dc08001fd070854802a0807e29000330802608024b5000614801c08004e100bf7c804e080184d000d50800c01ba08000e080030500ba348006049570000a0800869001b6c802a080366d0058c88008080021d01cc78806c0fbce000d60800aed0066b480ce0800b65023f9880dc080010701fce080b008037df009140803c024878002802afd804f4025690001005e1d0002a2aeacc000c9d99bc01640537a400104411ec00382b9ae40072080615700149880040800133029dc0802008002a50471808046,
  0x80016f6153dc8016080007f08000b5640801006611894400084f27e4001c08058df0193d4800c080006b08001750a77e500620801afb115990811a31b3c400a60857d2100003080180802fd10107a0806e0e2d3c00168bcc38000e1e8774000c04b104001e0802eb7008408801808001671a2208801c080303b019980809c0849e770001388002059074003408850c011a28d7d8024e3e368c02220b51080094043aa0002408000fb0596588006186ce4001e080035f0df89080de083a27f00006c802a0801aff00300080120801d3f014694805008011a10046e4835808018d1048dd4805002cf440018081f5550000d4800a0a5198005c97b89000061e08fc00360e55f8001c0800a7b025140802a0800b652288ac800e0eacd000700289b0017c4ad7d8000a0884d6d00003c817c08001eb08002a102eff500529138d8000c08008c30102308038080d8e90006408160,
  0x8005e7c7321880240800aed1dae7080a80817ed90000c0800c08079cf00214880501eea88009a08007370076bc801e080006d08002a50ec209003c040aa000180800101014970800e8cb06c001e080abd30020c88028147d6800060800f2500422480c20afc251000008809c0800551006f8080341b4e78001e08000c5196dc48054138ad400321339f000e20801d09018b64806c412af40020080016116cde4806c550a9c0414100002b256c1c8136082a63d00046880da245c5c0064070d640032161408004004bc4800cc7a8b30007e87969c0054080763f00023480aa08013ed111f88802881baa8000c2d7e9000260cbcbef00000480060803533001fa88006143804001e0800cf70021708028080312d0012c08096380b4401223e6e3003b40961880178b26ed800060802e37001e3c80300800fef008fc4802c087824700003481e6080010f6ce15880de,
  0x154f90002408043250004a88030080356f00bd08801e98f09c001c08019a300ab548036bb027800e408003e5644d00814c5c1878007e1ffbbc0018080160701b3048004080807700a0bc80500801471007bc480060800949002ab8801865f0a8012c08017e1039a008034080022d010d888122080836f00148c819c04b2dc031e0dbba0003e2b1954006c0802cef02dcbc80520800c8905f4a880240a98600056080a7b1001ebc801c0809b1d002124801e08000170800059242881006c0809b8d001ab8811a0891769000054801a0800eed001c40802208005bf0072e4801e08213830000c081346c8ba800580ac848002003cc58002810ebb8000c08020ed007b00802079f2400042080014b0a891c802a08009055441f8801e34d13401ce04f250001e1a5714002e0811e5d0048a8802a08016c3005094804e414858004eb391b402ae01ba10049808006070029e08004,
  0x80161b0022ec800c08003fd03bb2c8020819e0c002203b928002c0847a53000260807608001cf0100a48126080050908007cf003af900300835f030003a880141865600028081c5a300093080560807b170079dc800408054fd0007d480060800acf03b9108054591fa80366143f64006e5dcb80003008022e50006e0800a57ebbc000e080184301caf08184080092500b98882000fede8003037c7a80016ce2344002608000ad02df7081d80800599136b60800801f370004e95ba1400700806053000bac808c21d3cc00600809ebd00ba8c802a08002e3077588801e0803b3900c38c80223f16380068068638000a04013400180d8e4c000c10f17c001a08005d148f4188082083f2330000b480fc08f50f3000024804408007db245d74809a0802737036390805403118802160872905000114824e03bae001360801d7d00095481f2070cb0003608007573675e4804a,
  0x79795c0010080aced000f3c808a080763d001a70803e0823e67000064801c0805e0d000f0c8090080082700359480440800e59002b0c803006268c001e0a07d19000008803c101740001e0898e930000bc80060800565077e8880941d18d0015204c70c049c412c74001401cafc003acaef48008c0800347008440801008003970071a080181a2830002c080328d009d2880a0080201b0424388032080a1a500018480240821c610000ac8006080066555826080960808335000d04801c08034690014048030080263f06bae48012080067f0052c880680804f2d0008d880ac083577900027080c808cf5c500008080241d99f8001c085375b000300800c080037702b548806ea9da94002a080092300c6688064083f85f0005108060380d90028a08116b90002a48258081da6700050c8204080263b00140c80d2080a535000340807e080a0b50002e48066d67af80028080079d005ec88060080062f077d188002080217d0012348028,
  0x2ebe9400248e9464002a03fd80008a0802b6d0069b4800e08318c50006b0802808004fd14850080aa0923e4025608004eb01e300801e0803929026784802a08001c908002230127b1000808000490ec120807602f18400020806647000350809408004434550888036080164f08c52c800838dd4c00420d1318001e505e9400400800137080016103b16d0056d716a0004076c4a0002623a71c000a74310001da080298f00216c8344048bd4007c3c6fe40008080cd57004724802e08018f5008220804a03a2a4004e23d430000c057da8000c0614000120119b4000340803c0d06b808804a04125400460800e4b008898802a0806e030016bc8030047c4c006601f60801080b00e801460800eb1056b1c80ee08613c100024080a2080073700902480fe08006d308870082f809b43000cc04ab38007e08002e3788a24804e080021d28bba0803e,
  0x800089082bcc800203aa60004205bf4c000c0b0e64004608006b9040038802c2024e000460a70c4000603c0780054080305b00ada080a408330af00050884980826017000d5883460838d77000354801208006070027d8807a1b5cd4001272c9a0001c0800a13003d98807433854000042c37480054084d7d7000030805008002ab30f2b0804e080266900f24481240ced84004e0800329076110801215cc84002c0802b6f027ee480160813931000c488024423d80001e84f9cc00260824d31000088800c080050b04e52080040b5008001817e038003c080744100d35081d00ed6b0001e3e43f4000a08368cf000540806e08042070019c480d0080d0ff001a7c8122080023901ce8085040412180012080686300b2e4800a0da4c0002a02fd9c000e0964651000010800408001010a73e8806e082dd4900007480d09e8c5c000c08044ab0147cc800c,
  0x800043080025f29b22500a20820e5500063082884bc8a0001217b89c001a080d76b001f8880240801e6d0026c0801c080151708a5b8804a080327500493c82d02a532401600801723008e5c803805f564001e0800425003cc8802827fdf8007a0801c8d01e194802e03cb2800020800757595c04802208005ad045780805404fe18005c2d2da0007608002bd00672c800208015c500857080183aff00004c08013ed000ca88020085a1ed000088805826a5e800140872c47000050802a03d39401e6081737d00013085c254fec4000204b548004e09ef9c00100800029230d3c80e6080a5c50002e0802e08000df0acf8c80320801337002aa0801c12db18000c339f30000817a800001008019cf0058e08048080263b003b10803e085084b0001e480787adcdc0058af1e8c00142489fc0084143a74000a08007d3004f5080480802a5f00b520805a0445ec0024,
  0x80130705cdb080720545d400168d2160005c08009a302b0d88076087b0a100012c80b608007db1051f0808808008dba620008078086df630001b08006080055103decc80360276a8005408003c7005a90807e08002dd00a85481e60804a7d001bd8817007d9a8019c3a3a7001821eda8402ec28a3c40060828ef4000808068bd00046c800606af8800a208067910004c480ac0841503000414803808001b1075e6c80040276840006080e08f000228801a0ab84400069d48d8003a0805035000d2c80140b959c000408000a3086ebc8044080275f00213480160875cd7000120801a08005d5144a0c807e722870003a08000c1016fa4814c0801d7503ee64818a080015d275f70800209682d1000014801c1bbcc400360fed180008027e4800120ca64c00c401b4ec00c209c1780114428e4000583b91f0003c172cc8001a7fa25401d8,
  0x334a1c001808104290002f4801a0801b7f01a29080060809e2d000d0c800a7ab6b0000c0800e1d0534488024080177b026910803805522004922e82740292a47af8004215eb8c005c02b264001808052970004b480a6080031d0e9160803e02725c009402e554003c0800dab122f64800207a7400046195a440048080139d005ea4804a0801105000d10801608010c9002bd4818e0802737002fd8802e0801e4f0d91dc801208002f500d57880260800d0300bdc48030083047f00004c80040a31dc003808005b3234a64811408029830019c480d067db8c00aa3abb18002e0801d53004d7c802008036cd0671ec86c00800cb916b9a4801615d740001e7305b4005c08000a706f7e480160800293080048b00a0e10032089640300004c802e08090df0001e0801208000ef0457748042030a380018080cbb3007a888002080060794df2c801209672370000208052019f8c0036080143302e8308050,
  0x8002330800463007011000408167810001c8807808015c507f488804abe33ac00ca08003f10fb490816202ff64030c080cc1d00051c819a01d5a00024021e18004c0bf7c0003e15aa2400100807fc9000ef4802c03a8340046031a40000c0800d69166128808a0800067143e8c80ce08025d90dbe1880644d9df0007a075a94004808046330063648024612b5400060800abd0017c8802e2e3a4c0140080b3e10027ec802808db94001e080025104e57080200801b25003290807808045770011c08024d29758039c03e0c0000a0801525015e4c806c06c264006608004c71a8ae8805608018ad0356cc800a080006d03e628802a080204700290480fc3d5a5c03806d8afc004c08111e50006fc80180346ec001e196db8002c10ba6000160b0634005641dfe800c008076f100b73880245d0b800028082a70000c080015b08001af013a890072,
  0x1d13a0007605d1ec002a0803209000720800c08006bb5edd18803606b40c002003b27c002208016130331388068080157d001c7880060809497001ad4822c21d5540338d3791401366c08880158080051508ebf881681ab258005a08033a300316c80422c9ef0001008001674908908012080019925c944800c066864007817febc00b6080107b001598801208003b900b504801e08103f9001888803a080631d005a84800c08010f3022e0c801270c0c8003c0800071074250803e080009704e0d4809a727560001e02e05c003607d658000e02d4f400460c47d0015209289c01a4882854028e084ce850002d881840801e8f157440801408016f7009ce880660800611647e1c802e0800b47925590805a076c14008a080098fb819e8800c0199b00012080da1d0005f4803808050ed01095480400801f99020d0c800e080b5e7000260801e04aef4002a,
  0x1f2544001edacdc8019808008a500d3b883102e7aa802583ed6a800b422053000061a83bc001e7926d800180239b80024033f900020080055d01de30800608168e30000a480420964a0000425be2800201eaf78001e0800c317c7194804e020240001808011390a241080480a3400003602b40c00240e3f2c001202e4080088081124f0004c8802c26dc40004e08012b9032f8c800a0801dd7174b708008080ff5b0001008078080063d11fb10802aa51f7c003608030a9002b1080129d7674004e08028c1007850805a0800fad09a72c81380282ec03ca0801e07078228815e033e0c01b408016250266ac800e08031f7000728804808058c700047880300a767800ba080044f015f34807008002ef7a1ad4819408009350b617c801e0393b000105f2cb0004e0800755016f5c802a0801a510bb9e0800208022e50081bc801e,
  0x80c27d0001648024080018d0120348048063334015408002ab08603481b608009eb21e5f880260801ead0015348016080004f20a21080bc03260801267581dc00e408003a904eafc819e080c1730006f8804007cfc80024080045d02cd00804e080041b01bb4c800202bbe0006a080087100846c8080bf32fc011e88407000380803a1f00136080f00bcc0000460802b4f0015cc8018896cac002c05c63c004008001fd06ebec80b4080164503057c8026028d4800181134c800d0081e761000498809c06def002dc0ff07802d20814cff000b44800c021fbc001c0800a39036c3c805a01e570001a0cd7cc003403b0c4002a0800647012ba08002080034700cf7c812a1f1bc8008a6116c4015c073464004208000a70fde188014927c7000180800e95035060805a08038ff001b5c800608002e35142a0805808005ad004050803e1643540030,
  0x8001fd90ba0080bc081b90d000418807ca885500012098ae4008c2531a4002a0801a35000e00800c0bbd4800040a4460003205c08c001e08016152b1a40800c09f4e80040081834d0001c883e4080088318c720802608091f300043c80188af104000602a448002a0804a0f0003ac80c622c168002a080755f000424809a92a8d00014080393d02c7e8801c1cdf10005c183068005e08005774c64ac802008002a500814c81920b634b1000008831c07038000726999240002080c3cb000178800a080013d080014b19893d000e08000b51a0bb880700c7f3800961711140002080a355000cb88058080011b28b4c8805c08005c90aadb0801c08006d9020c8881565e2f24007e07197001be08039ef02df1c802e0809d3100caf881040d16f0000401be580086160aec003c155f0c0022d23ba0008a080b963000f3c800c08009fd7c4d9c8020,
  0x800f5b29f7e48102020490003c01c278002c089e59f00002082100806ac1003b8084c208000d311edec807c4ccdc40006160788002a080139f0b463c800208ed34700002080400805617004c2080487d1090003c0800989003b888062564ac402fa0802303000aa0809024cec0001c080023bb366288026066cec0028080174100de6c80180801cf91c388480361dcfd0007801dee000203cdca00016080605f00ddac804e08060370132188014080010f08001390c0fd1000a96c864004407f40c00100432cc006c0812b6b0020c48038080cb5300811c804639d620006605f064002008000c7080017b022325004645b0e80366b297ac02ee01a0a000b60580cc00ba081a6930005008048080028d015190801c080045500700880900809a9100064880120802443011f7c8042088a70003c08005950800641003349008c7e6860000a1267bc0038bb2ea4002e,
  0x3c1a7000420815fa30001d4808001f76c001c16dd0c002a53b86000d202253c000808162c70001048018042274000a0821a3f0002888030080040f292788805c0802e0700e7b08040caf3b000680802f7502dac0816614132400180800c25031b9c80b00817f4008e089aea300004880126beeb4002a0802803006990801a080043f08005fb004815003418dc7400c80800be10033f48034080d60f0003e486600801f0f00d0bc801e04af4000380801eef046730800c0800b110688d8805a079bac000608045e3006a58800c08098fb00046081260b69bc0010084e0d3000384802a080388f000720804212ba54001427aabc002808018fd10578c80a47bc6dc010c080065b04d6ac8012d0f320002c0815eb3000148800c0833a57000530800a080083f01d97c81340801d95002fcc800c0802a9d00abbc8022180001717bb18803eb4b0a40018080025716b5bc8004578d540018,
  0x80006708003df066085001808dc54003cd36a4c00cc04085400060634680038080205f004888805e0800259266a3c8014080368f04ef4c81003acb3c0176080058f068168804c0802b7b000ea08008080220904163081200809c01000af080460804f63000b7c8044031bf4002e08002dd6f42608038083a279000050803a022b0c00360800cf7053fd08038219a6002ee0806c5b000a6c82bc0932b9b00000c801876218c001a308d0800280283f8002c08067e5007b8080ee0b0d2401400800f0b0873ac810e080041b01713880221008b40006045678002a1a3d24000c035eec00628af3080016080047f00768c80780a53de900000c809c8752bc0014129404002a08012af006b988010083f28002a08018431ae5b4801e0208c8008008019a30b2168804c0801e95000ab0818206e2e40126a9a620026a126f5c0120080021d0357dc80ee,
  0x1d244c01a401cf74041402246400321efa90001e1f9c84008a081495d000460816232db540144080049d029df4802a08022a3064780804e02a524005e0800883016f988012080011502fae4804808008c3026274801a08034130104c080360806e9f007acc80120778d00018086ed490000808010080002b0800233105ae1006c0801387000eb8804214d4d4004e9d8c780012080e369001284802a74373001dc09df480466080109d0e319c801208008a50619388084081223500204080c8029a700006083d74001c47c93400600810049004734801808015c101a1cc8002080008315b4b8c01608002a100816c80f8087727300006480dc08005f3099624800208146cf0000e0801c26a4f800540805d41004440801a08001eb08004fd00b7d500480805c7500047c806008004cf008ac480242581fc001c080071f05e98c806649029003bc1d33c801da0878671000074809c085170d00008c8004,
  0x8009770036f080080800301004c00804c3a828800020801433002d64803404e24c00420888dff000138812e42d4fc005808003a10fab8480d4080375d00076c80e40f7d5c0174080011b01048c825208024d700269081c214cadc002e0800de5004bf080180c0a2000080800757003b30804e0310c400849824a400e811a89400300800a1f08c79c8014cef8f4004648cc7800480801b2f0baa98800608004cf006c0c8036080999b003e40800608003f5c8a7448084d8db84024222ce2804860c446c01740801b3b007abc802208000671f5b70804e0807b01017e8c8092080333502f090801863fd0000480801777025b50802216a4e400541c1f1c00a808044c9031d1c802601dcc80028080175d0054a88006080031d004fd4808c1da3dc003c7392d400100805f470022ec804808bc009000054803c0804be90122048030534ef40068b633e40130,
  0x800fa12c817c8074080158f002d74807c08051f70174fc80600846c330000fc807e080001139a7b880680813f250001e8809a08015290029dc84a608972a1000058831c0800a7f053df0807238730c002a02af78001a08e3a79000014800a081de550006908026445f4c0066357ed8007c08004cf008a60801405e65800060219bc00a0a1a75c002a148f38004e080052f093e04802c0802a650079fc8030a5433400060801b55003dd880540d2e3000641c7fb800124c3fec003c0e9d54011c08061c900043c80d8080312d0005b4801e08e2ed900002881a408000e30107c08018080045d2c3690801008003051df0108090081c1350000908038080012502b2a0802216e36c010e08000c501440083020a93b402ac08001c108e354800408002ab0089f4800c4ef1bc0012080285b001b6080f669039c0006ba7c08002408000611b53a080a4079288002208044a502382c8042,
  0x8285a7000990802a11dc5400c6149490005c0816411000b7880240826dcb000410800a03cf3c000817b274006608001c9389140800a08009f70282e4800887a73c003608083002fe0801e2500e97c84b608a907b0000a880301180f800080803d3f001b58802a08302ad00016c801e326b18000c0802fdd002d10803a0ad13c0026c3857000360458b40046055d280030080085f007f3880da03032c001c0bc9f40006079620002608001c9008954807608005d101eac880980801b730013b880962341fc004808000e9026d5c801c0800f4302022c80e40dde14022a08098c900051884721c341c00380df6e400100800eef03216c80186da424000e08011f5010f78802a08c0ecb00001c805e0800557008448800e0faafc001c080052908006cd00648d000208070bb000800806a080890900b39480145e9f240036073328002a0269840058,
  0x293b58001e081663700029c80a20800ceb002dc8803c08001cd0ad5c080dc08073c9001518802008001b10341a8802a08551f5000284825208235970001f082ac1d8c1800600838dbb000278802e01f2cc0024080d8290004ec802a10000493c2640806621b2ec0008080015d080042d00d4fd001602854800361134b400540801727000d2c80420c65a0004a0800313394364802a47c1b8001801ded802e6083d1a70004ec800c06e13c0030080002f30a32c800c080fdf3000dec80603cad1c000e08000e5129790802eaacfac0096080055100af38807203df14000213a7a000246be3d80004080024100969080624e74bc0048080061f89efdc805e08008290073808386080022d01778c80fa0813dbf00078080f80802903055c7080d60800b570027cc8008080651100975480522f5290006208000c508004250163b5004805d3bc00a6080d6c30005d08086082380f00068c8034431c4c00c6,
  0x8057070045e480120812c1300163880aa44c86c01961a6ce8000ea3f7fc00520801ec1013f6880141f5700005a21da5c0126086d31b00020081860eb2640034080cc0d00012c808403264c0060ba0ef4001e0800a8b001de880f6080568f0060fc805608009854bd25080400800265641eb0800e08039290006448024b92d6c00c60804465032a80802e080e71700192c803208004cf004b40804682ca34006e080059900d888803608380170004848066080006b08003a10549a1000408043a50096d8805008008bd0078888066080080502231c804832d9d403f02072a401420800e750019f88042080061105d8c4802a081b5d70014a0801e2608a40036080051b005958807803ebc8001408327d70002e0805e0f06e401040800ad9001b64831660fcf000241e72a80024080f4c3005be0802008005e710a4e0801c080efdb0017e8802c0edbb0006a0800af1904df4802a0b66580038,
  0x633cc001a03acf0002ac4811c0120086447b00010481300a94a9900000c819e080329907c260807208009c71adf3c80020cc7d800300beeb8000c08003a95eee00801c35b2a8001408a274b000020801c0806607007b488002176c8400480806187018464815a0811b6f0010e081260800be9008f1c806c372aa4027c08013d90253a4800e080625f01e868800c24533000c60803c4f000d9c806005059c000401acdc0062818968008ec93cb4004203796800fe08002f5051f4c80580ba39c00320e1e38001216f6e4008e2179380008080163309992881444365b0000601de9c00367a5f18000a0804ed70079bc803e08055b10002988058080312d00ae1880bc080003d093d008246082f36b00027480820800acf002370800608051a1000c0c806633b23800e00822f9d0012b881840800283078e7080060800175117c0c803c08a2040060,
  0xb919300042080403f03d3bc8008080019101792c800c08c7e7d00002c801008008cb00bd24804e08006b9006498807e01fdf400b408001df09cf3c806208009232645e0801e759d9400060800ef900135880282495e80140080d65d0085a8832e0803b1b009144814609e7200036082db23000b3c801e0354880088082d6290001c880720820cc50000e480c60802195000ac8819e08001a301173c80120800bcf001f0880f647c3dc001411bd8400180805029009eb480120800059080043f0b8ab1002a08017b9042bb4805a08044a5000388803c07a6b0002e08083b9000bac80320800e1d3fbe9080540802c57043fe8801c080179b0456f080a8324540003e080015b080015d011955001c0800185a8c354802a080330702a558801408297df0003708054d56c5800a80aa1980198022b2802daaf79f400200e90e4003a080294707e90080360801357041a0c806c08001070441b4806e08043f90003a0803c0285b80052,
  0x80079f015e2880a2b0901c014008003472e6e74805a15da900058080023b02ce208018a0e750001872708000480568b0001202d684001405ec64002e080240b0040f88036080349705976c841c081b4b70002bc81cc1b5904000e0490d0006a02d3fc0044375f94017409f884d000014800c08103630002cc807015d0a4004e0802bbd02e81880300371b800320800a7f1271548030080370300083c80162ce72800264c6d540090080020900815c807e2ac76000360802fe7001594801e08242b7000f08800a086c43d0000fc8048050ebc006c06597c005a0815dff0003188006080279501f1dc80680801a9320683c80ac08006470dc4f4804e0801ff3040d88846a03674c003a081a9a70002d0805a0f9d44000e085504f000220802808098b900a3b08032b0063c03300764bc003606e8a000821b4e84001e080016708d8a08018,
  0x8000890302b080109c31500026083c8e1000574802408002e708003a1008925005e8621a0001e08014b7001614803230bf80002a044cb400a201e8d8015608039bb05506c81684b63d4000402facc015618148803c808071050109d881d808008bf038ce8800e080001f08004550cdcf5001c054ad400260803df301af68805e080733d0017c4801a08007b5003ef88030102928000408000b508002a109108100600da7c0009008002e30053a0801a10f30400fc0800a57052e2c803a08049ab016b00804208000f1080030101f9d50158087bc1f000044800c080049d1b763c805e0806d4f001998801e08007d351f4ec80860846dab0003d081c80805ad3000560808a09d85c00a20516280022d29a5c0002019780006c0800fa3015d58800a93474c003c080041b00cdbc800608045e3000b7080240800b8d005208807201f0bc006c6815f40060080489700b0c480180811b3700294c803ec43d60004c,
  0x13a2b000382d454000168e998c00660801ac900e568804e0bca84034802801400de0800d03004b60802008001c1da9de0803650342c042608000e9027cb88082037adc002a459e70000c080057700c408802c080120d002e608010c09000004e0800e8f0049bc8030088d7ab00003c8032080118d092360801e4cf84c00b80801ec70059948062080064d4a03b08012030764000c080010f041ecc804235c9f0000603f7ac00b40cc4afd000004816608233d500009082068c4e0c000469fa5c00060a32f0001805832000603c23a0017c0afbb802887333d802d61c3c54001821367c000429a21c000602dc4800242d5160004408000a30169a88028080008b072258801e0805e13000da4802403aaf4005a08000710800595039e7100a2080690d00c42c801e08003379894f0800c0246d80032063f1c00a2,
  0x4561bc004208000f1046a40805a083ed0d0001ec800e08004813a3790801e0854b7b000044804e08016e10010b88012081d8a9000094803c080860f00040480b40940b21000034802a0884935000140803a055ee4008608000671e4dc0804c08013570e1d08808c53729000a04dc0700068245c8000c40804b77020388800c0803067079860800c08000c708006490259c900f8080071300af7880760244bc002c0814741000184801c080040900b8748168080022308002e3009f25001408001cd159bcc805a091a50001e0800dbd0a783c802a564ce0000a0380640032182cf8008a0802b690006a480c002bae401cc081b80300018c83f8118324000c0803d03005f3c802ad9a3200012528eec001c080470f00408c8014084d6530002a48046088630b00009080860806ac90011a4801c0b5e3c003c08013ff1d202c804a08000e904424080543629080042888c1400640a4fdc004474f2b4000a,
  0x8742010000cc8042080013d020580802008006d3005bc0802e781a34000e901138000a080040700e4e480424fe150005c0801c4b09daf8817e086b3830000548042615ac800b6aa63ec020a0800049033728801073dbf8000c0800a7f3f0fc08018380490002408005956d891880f80800bc300233881e092c0d801500806f9d00819881fe08043e700efbc801004cd4c0044a7068c004c384a74001e080187d03ae0080242d2aa800140b94b00070481590000808000bf6654e0801e080071f1cf19c80b2052500001808002f50054f0802482de380048080012501399880440803871004bb0813616203c002a0d8db002a80803b7b005e60803c0295b8012408000ad080025119056100b0773740001808014a101ae90800c080144502e168801c080045d4ecfc08026080079f027c2c818a08009e304d6a0833c0807dd50001f8803008031db029b0880662fc28c003c,
  0xac638001e09597c002a08003290ebb48803291c84c0018080335f00097c801808245bf001174800a080d2e90027f0800208016750033bc80541a865400880813e370005ac801208012af153b10801e0b469c002601b3c80028024f18003c0800655111fc080960e81340512c3dc300004080577d000588809222d744005e2712d8000602fe440002080630d004c1880700802351002358810401fa3003780800503004ba08034254f880002068d4c0006080198104d198801802c248003006116800760804bd900102c804e08b8837000030800c0801f3900df988030449ef8001e080013d2ab2bc801a149158003608004a908cc24804c78966c021208d70000f0033be002200801b651210e0803e0800b9b00aeec80040877bf100005480361251f000240800f67009078801a08003fd004934806c08001c90376b480462650500006,
  0x2305c002208000530be818805606e87c00360800cfb6479208048c235f0001014c0d0009808008710afc40807008002391c2ae0810a04f31c0382080b041008b9882160802e3304cee480fc08081530002ac815802d20c000608018a7004dd880640801c990019e0800608000bf221c9480c60800509367de880140802bcd0038608016071ebc001e09e5980026080be5d00029c802e08003d100aef08018a2d62000140ca8380036404c24004e020170000a0801ab90012848044080155f005cec800a4800c000d40802ba908ddd8800c03b480006c08004a93c7418803c02b9d00004080aee3000768804e0810bbf00072c807e2ac750000e910cdc003a0801d95089d00801e1af78400020802069002b408094055b1800c2080576101ec7c838a023f0002b2080efc30001cc827a475578003008032b70010c880421f7d9c002a0820e0d000ff0800c,
  0x9e9f8001c080055700b2e080020acc9c00763f70b000a2217cbc008608039a70151a0823e1425b401b8c9a24c009a0800065080015b0c30c100027a9e0c00360802a6b000710801e08006bb00614c80ac080c6cd00614483200c7894003a0800b6f2081e88060080006508000ef02f809000808195800425d0f04001ea8a108002a1120c4003a0914fdf0000308020080750000a076df4005454cf6c0012024ed0000808003b964ac80801643a67c00b01d011c02040807bb3002f84828608027af0014a080da08405c002a951cf800221fe8c400a8034d1c0012131460000e0805a3b01012c804602f4d8002614ce340024080ea6d00013480360800d811741a8801608002870ccfb48114080037704d2ec810e02b728010201f3a4001e0800e27022698800e08002bd01789480301b7e34000c083119300005c809c,
  0x833c8008e04833c003c7f1c64001802b2240366080017f1847e8805601d81c002808009ad0f14dc8026080019945c790805a1ac1f400180800737002944821009ecb40016139620000c08169f1000198801e0800bb900c45c801435318c00402a20ac002a0802cb7000a50803608000c702007c820c224834019e0805215013850801c0812815000708800c08007551e12008056082d3ef00057480280802ce900113480208d93ac001c3000003cab16c80ea0806065000318823c080009d04964083700801bef064ce0806e0abe2c0010c220a4003c08066b5006a2c800803ebdc000a116ce8002a0499440032080f95f001c70800a08003fd0209f4804a0809f6d0001888004083d279000120807a080002f080010f05f1f500fa08016d900142880aac77414010808004cf00617c80540420d400160288c0006e080d0c1000ab4800a589170011a7718c40062,
  0x8006f10037bc801257bb2000620800d8d057a6c804e130b80001e08004c14e7e6480700749dc007808075fb016044805005e54c00041ff434003c08410ab0000fc8210080663b0181d4800209edcdb0000108022278a3c00060800377080051b004321000808082070079f0800acc911400c80832b2500031c812008004b10091b480640800133080015101b2c500309deeac05280801a210025a480328076b0003608036cd0007b4802a0804bbb000490807e0454ac002a06ad0000100a5420005008006f122bf40803c058f58005a0826ad30006dc800608058c1001b388018245458001e080b819001ebc800a3a9ae8001808c32800140e7b90000c08001e7080026b07c919000608000d3080015d022de50004264c3c004a080017500a4508048080135d07846081260220040030223e5c00421d7a70002e054c6c006208005b300e0f0802805cf4000c60806b8700891c8026,
  0x82bca90000a480041eb82c0060080115900dc44808c08032cb03eb3c805a08000ad1c19f0800c553228000428d7300036080de9d00026480540816d3f0000e4806e06a9c00046815e44020608059990002a8807c08007d3207570803608001df0194f480020800649006040800408043e100aae880a82e4958001a08092150001e48034080db43001eb4802c03377c005408410a100052481fe0800a7b006a10844e01cdf4004808127fd002e8c806c08091bb0004ec804a0805a95018c58805e058bcc001e0801639018e4080422ec884001a0813bdf000de88030080275f031e8880b8081fd77001368803e0801ec1068654802e080062b0427208020080083f0aafe0802a0800119167adc809408843400440800cb39232cc81300800083059ba4801408666170001ac804e0a9b3800a601989c003e0800c890257b0819c0263280584080004308003f1083711001212d28c0030080127909b99c80820803bad014b688072,
  0x800469043bd880421b891c0018080052f03f03c815662f178001e08004cf465414809c9927e400c2b6d11000420888abf00008c801e22c270001608058150019bc806608003710babe8800666939c004e08009d99ba8d0803805e1e00178368a3002de3eb48c004608008210030a8801e0801607015654801813cbb400b6084456f00005080e80800713165c0081640810525000148800aa06164005a0808b2100b55080c2060d94003a08007db021b88801808051df004398804a080129700218c802a080020b054e20805a048ecc0016081f901000180801e0883c3f000024802a08041f90015308038080006d08000e3032c810034cba8e800201242f8006c084aee7000200800c0801f1b05c22881d401c6c001560ca25c05b03bff4c0030087db2b00015c80061ec018007808001cf119fe8803208025bd007024805a35564000240804eb50027388076080040f4a69ac8014,
  0x801273000fe8804691a97c00b6082ae210004108342085c57500021480040807f8d001ee48054080281b00114c8030cfb124000808007571d5f64800a020868006608028bd04149c802c1c0664002432ae9c006c080877f0001fc808e11ce9800860e2114042008fa03d00001480fa0803b2300061881760801499018ea4804618000170a7700801208362b10001bc802402f7fc0014059fa4004008276b300033c800608002e300f36080a208c461300003c8054080268301527c8072787e3001be0800fa300177481144199fc000c025c9400100801b250012b480d4080dc510017d4801848215c008a182f98003a08835550000b480d4080082100fa9480c608c3be10000a0826a0815a0f001dd4819e376ab00066316bec003608029a7045938807ca97fa0006027cd2000060573cc000e0833d03000448801008000ef08c778801e08001fd01e75c807e08013eb0f14a0800c,
  0x800a610029b880260801df90801648088080064d07d43c805008067130007dc8006038d10001608aa2b10000cc802a17277001988f2f8000c80904de500001082320804a2301d3ac80741affa400ac144d2c049a089878000c661a00002808100f1001290802008028bb001b70801008000830285f0802a150114001e0818f6d0000c0809208002e300c3d4802806a17c004a0803d4300a448806001f6b8005421b3b000a608025cd002de4803c080179503a0ec801a492aa8004c08038650056408036431244013e080ad81001908815caa56e000c60807a69001c74801e0ebe18002028e308001c080026b00846080147bacd80024061e10004e0803c97007afc809cb45b3c04c0082249b00057c80320802f75007ec8805814194800121793dc004a0c401000067de31c005408011e7002644804c079c5c006e080df3d0021e88030,
  0x8055e70095d8801808008db075ed8805a02fcbc001e024f3800280804627010e1880380816307001748801e065d4c000a0803ae50016f8802c0707f0002805cdc00068080087104a1b080540803623023db8804c93ef70003e50f44c00280803cf70010a480f0aca9f400084d07440006082641f000458801e08093ef000c3480060b37e000ae0804c33000c2c81deb08ed800985515e8001872cd4801080c16480154080161b09e1f082720d7b64003624ac60002e0833b63000054805008026cb00464c806a52761000b41f30f80194080127d00bb4080360d80440012019af0000a0800fd909afec801e0f5460001e4a50ec005008d75fd00006480941bfb040042109b4800f8059db802dc0fe5f00010080089f0cf990808c2c7608001e08a124001c148e54000c599ebc005a,
  0x101c1c049208000bf162f4881ce191de4003806db8c00366f07600024080290308ad1880362ec144005a08072d9004b888012080e9b9001fe4805a095382f0000208006080191500f4f48006080129700df28802e0800bf57cfd1c801e387ed0000c887628000c08006a3006c00804a061f64002abfc7c8002a080224f004ba4804e05f758019c0414900288b9d2a0003651e28c0008080475d00d2a4804e08000fb08001011ee7b9001c080067904893081b00812cdf0000f08068057f20001091c440000209799c0010274c2c001a08003fd2f3318805407754002bc080178d02da6880680856dc7000238800c080015d9b2d208024025f580048107e1800823e90ac00240801d6900243c8014024b5c00186c2fd400d2080100f0fb740807608118c700236480260801d9f004c788262c4298401fe02761800204bf1b80078,
  0x8b53d000581828e001b008002930dae8083e00f3ec0030a080afb7004f74805a08024d9069e88803608001bb009a8c804a08005e7b72a688010072e8800363d994400140803ae10070cc8138d785ac0004a60ac400080803481008b848006096b5d700001080224508ac0012080004935626880184a5ed8002c0800407331540804c20bc080050084178b000038803008077b9001078801607b504001a08063b300b5b8804e075f4c004008031190631d4853c08000a3072ddc834e03aaf8001008e83310000188092080075700328c80188b6db4000a080044f519570804e0811f7500071480120800277121fb0804a080a9bb00019c80280804c610003cc8054080f93b0007ec800c080060740c284804a08048470004b8808a110a14000a08006cd004b9080800a36100012151984001008003b30093b48006bd402000a2081095b0001448032073d08011e080c3b5009e1c8180,
  0x397c30000a080a12f003b7c801e08045f501caa0800608166190024fc807205dff00008019fa0045602c3e400a010000f11ce33c81b20e50d000e45e38e801b0023218006a10db1400260800869009c28803c39d210002a11065c0022033438001e08001150800223100f15001823ed7c0042c621a8004a06c8d40096837a28002408012bf000c40800a080017f00a044804e180000d250290801a817b5c0052080039703dba880120c1614007208256bd0001b08030ae399001800801c130d1910835601c20400fc080119b4aa4ac813608002510371408084080017f0b0e38801a02aa8400705270c4000208003fd010c6080240801645003668800c080152b0b6bc0801e0807de90008fc8004080020902cdb48030080177700b9c4801e08017f51a78a08006145f5c001413d4c40070088028500003c801e0800151c40d1080f8159ca00048,
  0x800e3b0f071c807808006fb00571c810cb03d840330bbf85401c80884bc900003c818e02fed8001e17ca5c000c08014cb0e47b480e8080741b003cfc801208000df01bb70806e083374003a0849bad00012080c23ce474001c0ab8c4000c0c9114000c0801727101a0c804a05c420003608019970b0e6c80109e7bac00aa26b400002a08001a3009efc807807ad14001e0714800004080007f696ac8805661b91c00407a1b040024111cb4006e0801247021bd8805411e280069a0803bd700342c80a81995b400c0080be15008b14800e3c72e0001606fedc005c559ec400d20804b850026c8801628e17400500800851001cf48010080512500030c802608005271dc620801808001f78850d08042025e8c00181afe4c0042033d58000c0f5960001e0266740070080029501e1ec8098c2b54c0012,
  0x8e3da8003c08acdd10000b08004080b1190001f8804208001c900aa1c80ba1a60d000200827b330000d08064023bf800380805f0900aa38802217862c0062073910001c05422800560c979c003a5c5b780024080109d002af0803c08002f5004e18800c032820003e080050b176944804208001c963a160800417e488004806b3880018080157d01c3f881320b19e4013e06511806ba0801a6901320c804a081d327001ab0800c1efde8000c08005bf06b7808006080501d00b50c80041b8ff4002001b4c40012109628001204098400220800b3f069ae080740e87d8005e0803541016344802409a2cc006e08036f70004d8804e25b9dc0054080835d0148cc800a08010a3004f808042a9da3c001a0809ff5003448803c579b50003a1bcd2c01644e4a2400160800fd14b133880145dbec0002808436d50000f08032,
  0x80360501165c800a08007cd00f4b0809075087000540801147001c3880720bc694001e0800fa318778880ce148a6c05160be0a0009a0801f75002a548012083128f0000d880023da63c004c0800a670094d480f008007db1569548054083cc2f00063c801a041b9000280800a9709dda0804e0821187000b4c807e636678009c080230b01b3f080de081640500105c8096080006108001616e38c9000c08014cb1e14d0801a0829b6300017c800a080051700b748803c080157f0069f0803e0e56c400120ddb3000a20800fd1383234800608029230ccf20802208009e303e424800208003590ae008801c08012b900a56080c00801c2d09f1208032066e24002401f0cc00b42391dc001e0800cc70012708028080018d01158080120dbfcc0042080075700dd58802c08001b108002cf04dd810010080166d21f8a0802c086e563000088802408079250003408030621460009c01a9d80276080246b006b8c85f48a78ec0066,
  0x253ec00381a730400780ea2a400dc0803c0d000e4c80b603d3c005dc080064700dcd880ac9cbf70005055cd30002408271a90001b880580800f1720cd78803c08042d30007e080900808fc9004c80806c3b8ff8000e02f41c007c08037df002a24806608008e9290568801e0801a211ee2a4803e08005a72f243080102aa0b0001a0804c1b005b34805ab6d998007c03e6d0002a0a3584006c080008b0234e4801e01b8e800aa0800da30131ec801e084458d000248816017806804dc611c20002e08000290aad0c805001f93c003c0806917000eec80ea064288019808006d30021c8804c138c30006608003370a2864800e08002e3004e8880542fcc00002a08330e300008c801e08d065d0000508070848f1000083d298000300645e0000c08016cf2c5e98803c2e6f30003a0ac16400180a7604002a02fb08001a,
  0x2abf4000808004a98247a480ac081a23d000b9480300c04a400f21694e000120800427012d7c808e102720009873e3b0002e4e555c00e409c24c003631f4a0002007cd2000b20825f6d0002ac8038054c4400360945e000a68712540006143658000e7f282c004808007ed008d2c800a081c4bd000708803608010b107437c801e0803e650016e080601f392003e0087065b000020849804c610000c080041900b1f8800408001c100c630801a100003b4876b4801e0800a6110e6e0800c073f88004608035e7006b0480060808491000b10800c229728007207ce3c004e0800cf701d9b8800c080c98f000600800e080118343372c803c085d1eb00016c80542b3ae4000ad17ed000060ae1a400a201c7a0009008187af000fc0809c08003b90a8f48800e08082090034c4801c08005cb0030cc806608047dd000a38804a0801c190030f48088,
  0x78dce80028080158f0d4028805a09354c006e2d83a8006a0805b870070ec803208038cf005fe0802202064c024e0803f41005b0082d0029d20002e0802e2d08cc64804208006d979a5808068081f1ab0000d0802a081201d00053c812024fb5c002e0804ea1022d408024080649f0053e88072080045d06564c801a0808d5f000be0804e08c724700005c8108049b7c017e0e8068007e081b90d0001a4801e080007f023280807808144e90028508048060f0000ba0d281c001a080042d021c8881fc08121b1000ae0820008086d1005c20805a896bfc01480801b3b0047ac806202627800780800397005488804001e6d80032bea674001c047d84000808006550312f480460800be10096f0808a0e8674000e08bf6bd000080802e169d9400021205200040022fe000121d223c004213eb58006008030950005b8813a0801849002174816e0f69e804ae,
  0x8001af66184080340800b11034ea8804808029a7000a088080d303a800e408032e90109008232085734004201e7c8002a09203d700003c809e0801e89006e18805a28270c0144082f3d5000364803408050290029dc80560803631008278820a167924000a4a0910000808005095bea00800a0dd694004e0ef1900002080d68500107c80160802f270059a0801209dddc004e08016d30146a0802c080024108002ab013319004608009a300234c8012830ce800c801bf5800ac21177000a8cbd72005c0080b08d008e608030530fc0001c149778005408007eb015f608014080035b045aa880423481dc0022089295300003080200802605007e5080120802329000b0c807608000a7065d608008282550007008004451932f0808a0800f950132b4806e0800b9b19844080d608020771289ac80200e1bfc00220d50f000ae0801c130096fc80260801229042428802a093f42900002c810e,
  0x8005810255c480a0080189b02850c819e1180080138080061f0024188186046e2400a24c1ef8001a43ca5400a2033e00000408005ab018828822e08004a909edfc82ae02744000360808a85000db480120803f65025a30805817e5000018056070001a08008a500cc34802a01f3d800040800af1004a4080440803847008a6880480802519005e788042d4768c003a367890000e0800e8f34f07c80121436b0005e0800ed1100b0c80900800301390804803c080314b020c64803e082960006c05afb8019c019b900068080014b8af7408040080041b0b88c0802c0a166801a208549ef00003c8188081a1c00460e6ec8004408000a30c1c00809a317cf401b60802f810007208038782b3000240805fe30003b88064bc082000560800dc700b0548036080139f03f058808a0c2e9c001203f7f0003a114b040114080a4c300081c801a,
  0x805a1f024990805c6ee1a800ae353a1c000419f0bc00120801c2b039d50802a0830b4d000054800c08006fb06e5d480147e6fc40024081126100305c8016080303700355880600bdcd8004808013ff0018d8800c08001e73cd800804208004636200c480063f1d10001208000650744fc802a08048070180a880ba080108528512c806e0800b7b00791880520ae1bc0024471a2c001e08000b308000d30b2f81005a08002950374dc80240803feb005d24801a3a967003dc3ee2d800c2082f8a900005c8012080036d256250819808008c3016f4083420805a7f00bc548048080222b0027d4802e025710000c56a73800020c70ab9000004806a441ba00014048ff8001c08110930003008038080026b03d490800a2faeac0024080013700f6cc8036080074b0149e88042080577d0029048048037dc4001208842ff0000f08008080074f19018080d2223784008208c530900004880420800a7b001ddc8050,
  0x80f9710004c481bc01e3a4032a0802cad02f92080100806a670021c0801e03744c001e1ca0e8000208294d900005c800c0800bfb033dfc802408001c904110480589b3e2c009c0800af30343ec801a428d58000a080006b080010103d19500a2080067901d6708008080025f080042700bea102ce080092b6a6dac80d20802a55007020802408012b501a7a880180804c1b000318807824787800200800c730058e880fa7caf4c00de037e7800d40cbc200004081a5c30001c8803e0811ccb000b2c805a0802f83007fa88040080591b0036a880c208001c100f134816e17f288001008005f30151f88054080013330f3c0800e0800517020a7c80880230340018083f04f0001d4801a08615770000d080300801247002c9081020800137085cb484f82c67ac00820801073002118806e0c42ec01200800c2509f434800a08041b7001ab880780801271002aa8803c03bc40000c080023368f118801e894cb4000c08074b10077f48012,
  0x40bfc001a990c20004001ce6001100800493018b00808e03e214006608007d30117a880921fef8c02be46de48027408002a101a4f080a407b6f8008208018e502580c800e104ff8033608067310021d4804808025bd001d6c800a08054410004c88048080128f01a2c8802408044ab000b40800e080025705912c802808088fd0002ac8018745ecc003e08009f50017488040169788000608093c7000564808608021d7085150804642a43400b408016bd000b1c800e45b38000781b03b00028292140007808011e7011910827828ee20001808011c3000fd0820e080217300821482460578b8003219cad4000618eb280010080102107c3c880620800b2d5c1d9481000994171000024801e08016cf15b8f8802a08022db0007bc80260297b8013c0819db90004e0811c201488005208006d303807c8036a638d800388b17f8003c0800a631a4af081c2,
  0x4c2d80002080035b0174048006032258004e080cd49006b748048080b3f900157c801608022850867308012152fac002cd350dc008805445c000e2b9838004608005950063b4804408e0a6700001c80100801a9300147c801e081e6d900010880aa080401b00596c800605939800062e1ddc003608007c30050c08036080006708000b37f4bf50010ae837c0042080314507a8508020081bb0001213d3b4001608000ad080010f2d20a1002601cfac002a08003054f6580809c11e3a8001e4058a4002a0800061080008b2e1649006c037760004808008690356b083422b6f540280a21d6400ec080e0f90019b48216082d0fb000068807c080002f080042510f9b100020802ff902c9d4801e0802821052850802a080ce15003c04801c08058f90286a48002032900004c1e0978000e0801e25000b74801c08000d308001cf0543e5002a0800167025a4080dad4c074000a080036d01b288800c47c9a00006,
  0x80026909fc4c801c0816a5f0019a4807e5f77980002080003d0a6c3480182e7734002e0801c13003e58802c1a3cc000d6080009708001b707ae15003e083cd6f0004d8801209e7ec0066080070910d1c8803c0800233401050804008013eb06ec708042080006b02952c81d406c47403840800a6707f764807254b5380062086dfb7000064803602184800220ab5b7b00000c802a083a7950000f080a8080275300ab00801a080f5630040348096051260002e0800e3b00b96480200823d590002a48048a166e4004e50adb8000608000e305573c80340af014003c0c6ad4006c01bb64005c0800199cb98dc807208001f771bce88030080c30100636880420cabf4017e10000c11df9e8825208790eb00006c838408079cd0088d480381d7eb4001e08001cf15be4080a801bb5000240800805271a088030080170f004d78801c26e53000620202ac006008000a701c94c801808125c90004648022,
  0x80ed950047c880280ac54800321455ac007c085f740002383068003a291d44000614cc5800d808a342900004880080802b6f001ef8804c08065710096608048027c90008c2d5398025c12c60002b808004a300429080c2228dc401f0042aa4000c083e2c002010af8c005e730548000e082218f0004b4803a08010a501402880c24c8c640076080bf3900a5a880260e03bc0048080629500160c802809a597900000c80da0a9ee8010634514400600a0b24001401f94c0090080556f00a23480100807e2b0002c4801e082b00100031880605078e8005608000e3011d14800c08003f1066b6c800c080e4d3000674807608002591fa1c0852e08001cf080028d073a9500741497d400300f862c0012380c98001808011fb0666c8801c0801fe10050d0805c01feb800460765e400320808441003b4881084f51d8007e,
  0x8001b100e0b88006081f8fd00012c803e080150b0097f0809c080034700ef48802a0800e750081c4808e08001eb01900880980804555000458800a08b2dd700005485f6020e18011a04378c001e082a65b000068806408007bb001da08008080876b002530805a08007eb00d994800a083e57500061880200803e65004b988030558db8001c080d1b10023d0801e0800527046134800208000652691708016076dc40002032d4000a68b6dac006c097a83300000c803c1a7f9c000ec5b8f8006a08011fb01761c80780353940020080101f1c50ac808a836fb0004857742000280800a75003b10800c750078002408cbef10000308024080022d03c018800e1e19240036080035b0043a08678081363f000610806a1341fc00386254440154080040f02f45480020800407c82c008010072360002a080293f099bc480aa08001850520a8807c08001eb1586408024871d88000207e6740006,
  0x58f368012e080279b0005cc851402067c000808095350005b4805465f44c0006806ec0005a1f30c400780800f5322fa9c80160808ee7000570803e02fcfc00a60802c87017a4880e608098cf0001f4801e08023e301b760807c09de46b000018802c07717000160800f5b1a8fec803c08000710574a4805c0227e4008e08001d30997f8803c1316a0006c08127790003d8800208001af09895c8252080366d001be0800a0800d550767ac800cce01e4001204dbb0009853eee0001c5e9ab8001893994800f697cefc00d8598adc003c08002a17d8f8c826ccde5bc00d2427dd8012c01f75001d42b7b48004c080427d000570802a0821b57000294801e100003da59240800c3bc0580008081bdc10006b880400904fe7000048804e4844940008080b2f900071c80460268e0006608001af08001f70378cd006e048608008e0d3e2400d2,
  0xcfc59c001e1fdb7800400804c0100808880180863f05000108800622197c00d210a32800326ff614004e079cd800423282ec000465b8fc007a0800b030254c8809408030df01b8408024082154b000a3880481c0ea8000e08006c50ae334800aa84ae8009e08011d1001f64800c08011a70483f480240800a61078e2480ee080059303c840810801af7000a20f61a4059a682668016ebbd2ec000e083d18d00034080060810cd5002c6c80123280f000a8081056b0001408036093d44d00001c802e0824c3b000168801e186ec400087af4ec000c080050b2f4e3c805208040610072f08056224024005408004ff015adc80101d8b9c000626127000080801549000b60800cba686800060824b9b0001cc800a0d0908000227137c006c082751d0009c4805a08015f7004e988036079714010c219b9400067eb1a800c0,
  0x800ae52371d480304506fc00860800481004f2883b88b45c8000e1ef23c0036083a643000220801c27a998004808020c507ee88801a3e0f840004087cd410000fc8002042538003c6aa7a0000a0800c830041ac802408001b70b886c80fe0803e2301b748801e08037f300047c8042080224b0109788030080df6700618883ca07c13400e0082650f0001ac801c0eb3d4006c095ef47000024800c021f0c033e01f45000a007797001680800e8700c8a0804a080568901dabc803c0800185080033b0209d5001e08363d300021880124a17f4002e08052c30003d88002a1fc84003608011c50e82b8801202e6fc0058055adc001408001fd05689c80160800097615c008006db6e340020080096b0119a480040561fc006c080009d031284801a585260004005c2e0002408279d10001f881c40804be9000550808aab2d4c03222de44801882d1e5801f2,
  0x57cdc000a081090d00064880d4042250025c084a7c50003a883ba0804bb500114c8062080085f008b60800c08137c90005688012080448f01db648012427f4000220800acf0ccc6c80080ceb94000406eb8c0014082f5370000ec80e4019d9c007607ea6802100800a5701bc7881fa646ffc00460800595014238802c25e4d0000c0882f67000118800c080891b0021e08012063efc0034148044002003bdf400040801a6b029d848024c42bdc0062080e995000700811817b3b0006206232c03160803899061260801808000ef028cb0815217108c000c1e87040064380d6c0044080dcf9000124802a08003553b675080240806b930025a88012082ead50001dc804602d138000c08000d3080010d0acbc1008660df6c030a2483a000d4080124700a0e880640801583011130806827b4a000220801dd7006a74803c080f7690012cc800608000497abf08802a,
  0x801a7b0044d0809c080033b460cf8801808052610032b8801ed315a4005605faa000580803daf02e290826c0e7ff8005a0800287029f0c8040080ab19001c8c80a899780c003e26c5d80034085b495000030809c08b1280104081e9a900163080840809a910003688060080754d002048805e0800449008a548002428f1800d206a82c035a041510008a74d4fc000a080095f00f708801e87378c00540801b83001fd4801208a64330000608326080930b0005a480047fff5c00020800ed5009b08806a08003c702dfb4802010ebbc00d0080010100dd7c80c00c22ec0084080085304f05c8072080c4f1002478802c340f7000700806631021030801404518800d20800dd3217a448028080011b03c9e4808028649c001e080022d017f08801c080020b4d2920804808669c5000030800c080274d0011b8803c08039dd0008408276060e04001a4f9a20000c022c48001e,
  0x80100304090c800408000251cda3c847a08018d1001ef08054096ed7f000018801801e9a80054080217d0864f0800c092e777000018802c08435cd000220802824ab9000486d9980003208053fb0173a4814281c7080038080ed5b002668800c08466ed000050805208000fb01dd24806c0807a5f001734800808109e700398c800a08022b700321080180802065000e4080022ae4ec007e13b8c0000a08a7af50000b48080080207d01d2fc802e02151000081d6ec0003a1e42cc00da1d11d800340800f070af7d081260d7fc40086080d2c7002df880cc06a3c002140eca780128081248b000848808a0d01bc0034080110b00ac44800c02085c003008004bd0035ac81263a35d8006c08003cb00a6b0825a0c3a3400a00800373024d5c800e08044f9000b20800c031da8008e08003290188f48024248544000e080c937002b88803c0d5d30002422db28004c,
  0x8098f500212c81803920cc004809070401206dca7400040800d552d02ac80120800cfb00c4e0800c080668901ce48800c0800f0d0cdbf08038082fd59000280803a080195b00f594805a8d83e80014308e30004005a9f0000608077d50030b480140eefcc0070da56ec008602f270050a080019900da7481c2455c980022080012501d4b480060800503031518801a2d53d40058092e5c003608003fd020bc8801e0fa224002008364d30007b4802203ddb8001e0800dcd00534c8024086c2530001ec80ba08002510346208032028564002862bb3c00181a91fc000808015f7017e3c802e059490001e028674001e0836eff0000a8802a08002830549848030021edc00a40acc540094080346d011f94802008001f7a533ec80a004a724001a216d00001608016930013ec802010ea4c00f0a11b54004e0805bf30011f88366,
  0x803857021708806e01ac2c0046080018d056e2080660a5654003c08034a5000a14804e0822d110006c08036080064900e5148066080411100073880e008002870a9148800c0870500166080083f04449c804a1a4590009637ba9c04ea080061f00b6d0804408004fd03d5c882a008019db17c2a880280ed468001418df30000a25f04400540800f7f3dccec802451bb5c006608000a713aac08012080016f00d8cc8032084717f0000c8800c024f20006a0806367007aac80360818199000de0800c0935e8003c08004eb371bb0801408020a10300b880a001b498001e5cab640008080040f052a1480124cd858009419f83001a4080551b004518808c1699d0004008716cb000030823aa0668c00aa0801b9d07cd7880940807b77002d008096080355100111c8032080518900811081ea080183b00120c802611c5f0005a14f20c005e081a197000660800821c91001da,
  0x8002e70800373007275003602c2280018acb9e80004080214f122f40801e08002b3012c24807e0800565758298803c08023d500ebb0800e081390d003ac480100802ea5001e54800208000a70171b080460816cf300083483a20800833016080828e08001670800665009f8500b008009fd9568ac80160811f0b001d2880260877e7900008c801c31182c001e0800233036708805608001610dcd1480186493dc001e0816dc5001700800c080023b009178803c0ecdb000340801381012be880fc0800a57066750803606e9ac003c080114700408c802a08023a70a7b98800201e55c00100801ae3093dd4804a88f820001e138f7c010c4527fc00e69c9a00010610e984002a08031f7000720802cab9b780064080010708001e70d5a81004a0973dc0136915a80056c080f4df000e3880120887bc000609b91f70000088004080021d0c8e5080660807ce5007cec80024e2ba0000a08b49c100006c801a0803f5f0010d88028,
  0xdbcaec0024080076d003204801e921f48004a0d8f44002a08000f10eb0f0808a8d8ffc0028080f9b90043748072674658007e04946405ca055668001432c170004013bab0002c0805047000a48804c08005d101db8080080800137083e10803008002090ff190800c25f778000c0be6a00012aa76ec000a0982d6100001880420826b57000c54805408363af0004a4805608050ed001f108006b482fc002e13a80800bc3b519000366e7854005a080c905003c708124097136b000018804e041a240014080179b00394c806a0802fab0084f080380811183001a808060080c1ff002440803a0808a5b00dd9480f20802e03066148806608389f30001248030065fcc004e08000b30afc608202115b9c003c08027730011ac801402e5bc036c08002f5925c04810e0c71180022080b41700060c800c04131c0072048708005609637c009c,
  0xc452c40012080152b080a008020081cd1b000740803014f060044a0803b450439cc803a0800b1b0015d88284080b38100347080c0052550003608a7b8d00004480040820dbf00141c80483126b400782019cc0078080739f00363c8024324d44002a08002870410d0801a080082300920c8010080051100c3e480303dde8c005c2f980c006c043f04004808041ef000a94802251ba18003606cc5402640801b2300341481d4083d93100048c807e080756b00042080500843ab10001c080100505e000320254e4001e08015c5002c00801e023e1c007c0800293acad0c80c2080028d03e16884680803c35007eb8800c058b2000100801345002ac0802cbf5a08000c048010004c0800b937ccba8802a1c1ae400780c7e24015208005a70230f0804e66322c00060800517015688802e12d7ac005a4ff30800fe0800e1d003b8c818608f4db3000010809a,
  0x80541901539c800c076af4005c080013308002b30140450078c4855400580800eef007adc8026080093500604080841744d800060800dc70082f4804c080bb3d00123c803608049b50022f8803608072ef017a54800c0a29fc000608002513ef5f88050a779e800540803143000d90800a080e1310003cc806c9342540050080103d002c6c806a080075700b1f080d408a9855000028817e080015b020e44801e01a0d00174080170f08b278815c08a330005a08219b500006c84e02c2464000832743c00600b13ec002e022dd0001405fde8000c45d6900048080035903dd008024080118d00359880122836fc00360818da50000f8802e08002510ec0c481f44ee6540046080704f002268805c08006230055a0800a04e624000e1ff570002e01c5fc003269ae10008a03fcc400b864acdc000208004a301fa788012080025f0e392480100807807002acc8060,
  0x801e25002c58803c073260001e29a5ac009208009d904b2808004086a78009c9faec0006c80917800aa03c7dc005ac1c16001680203b0020e01b2ac000e080017b0b814880845b9cd0000404e0a80008082d1ff00018880281f93f80212080b915000f7c80c00800c830888ac80c4080e2fd000654802645ca7000100813f250001b0808a06261c009e093800001c3f3498003c37725000502a7a5000f40801c4f001b1880240800e75225a80805ad1a06c00143bd60400de03081800f040d9680108080059501206880c6080263500178c80c4294c3c007e08006cd002b3880380800463019898800a02fe2c0002080b3cb000560801c0802f090163c8804a0802975001b7c802e0801b370c451880483280f8002a0851acd00006c801a08017951979e0803a08004ff0fee2c826cc0adbc042a08006110085808042,
  0x8003e50464108096247b9c009e0801a6b001028803c08006f7022a5080880521a0005608009071c27e4801ecfccb800180b4fcff000008802233f6540002473d80008a083c0890002b480400803ffd006ffc80e408001991769348050056b94001e080f5db0013d8806406c480006e0800905060f2c8250080187f00096c805c091b95100004c80100806ffd01782c8066115e600008023b900126176cbc000612ab88001208001e70770448004080107300354c802445ef1c021208099950005e081e45a50880062033dc4000408008410ce0ac800608011390a1f4080da080015b0e8e1480fc080161500411481260801d4b1b8548800408004190330c080240844a65000048802408012791b03f0802608003054651ac807c584c34000c08000ef05f13c80d8080552b0194c4800e080045d034108807c080012508003d7028111012808dbc002f48dbdc8001808032c9009028801c048450000c,
  0x81e2c9000c0080920800b2902098c8004080faed0011048086437c38000c11bb50004e080254300415c803c080c3c70021ec818c269c8c00a601b9480036080aee3002a9c8162b7175801d422722000140807f330005c8802a117e6c00100813f990000fc80920d5da0000a8b251c00620802fcf0007788184080001f302dc0804a08000f108007e101013d0028080179f06f8ac8018080083300f06c80780801ac90029348032084861d000058802402ce90007c96a4e800a410a150004c08005ab0032e8801a67edc40024080025f08002b301d615005408001a307508c80d808003ad02ed748030088e103000034801608003470cd3988014024950000a0801a1700f0b4802a085635d0000d880a2080024101cfa481ca07561004ba0800d8505aaec80ba0801511040518813a08006f100a9fc80280a48fe100000c80780877d6b00015c804e0a3cc8003227354400180778ac00121e92800058,
  0x1ae960001c0c0b580018080017502209880d4118d900046081b9050006e4804a08001cf0e0cf08052080017f0c5ea480500801d2306953c8028085dd6700003c80028e69780604080022300855080780ca0e0005008005fb480400800a0810c1f0008f480620517480004083e6ab000060802c0800b7b0082188060081a561000088800a0760ec00ba0801b6b036d80804a9e920c00a0b6ca8400144c91e400100800e9b136bcc8050048814009a081032b0027f0801208000970356948032080060d1334d8802e2f537400d26b78b8003e117164015401e3fc01bc0198cc00300a4184001e081608700021080027559d4010802002403100811a550001bc815604923000140804a89000e7880040801ad71dcdc08006080057700375c80aa08049ab003e20807c080977f002628804a0800d3d0c9dfc800c4318940012023cd8004808007278f99a88004,
  0x8040430008e0802408134270000f8809a08026810018e48014685ec40064c9759c007a467780000a080019103626480120819edf0020e88012080096b03e88c808c10fc0c0112aba09800bc08047000426aefd4006a0800167011a1881341a4c700046322e3c01c2081c079001e6084d00801733002f0080b80812adf001650800605102400320800be10079a0801202b9fc0024080015b01b964800c08155b9000e7480fc08034bb00334480766022c8001208003fb019d94804a02e70000c61fd164003008011a100403c800a07f50000180801db7020250804e100000d08000895f724d00300a0351f00000c807808e35c00060800eed008b688038080027700bab880d6082961500024c841011df2c025608051cb016110801a0813f87000b24802e080134f3c1260808031846001a20462e4002635ac10009c211868000a08001a5009324801e0fdb480074,
  0x8021a107aec8801a20b28c00220872b590001808050080006102bea08088080010d02049080960802a8b028c44805c5b429c00ee0289b000ea020c1c002c0857ec009c17125c006c080069d01270480160217980042080fa9d00189c838608016250e6ab881840864a8f0000f081a408002f501afb8804e082926f0002048038080163924252480242e840c00180802e7900158c8022080042d0045008006080078d29ced4801403cb0c00545e501c0060080012502ed148010a3c53c0030080026b08002dd00fd2d000e0800b2900389880165f4a2c004e08001c12688008024080658f00d84880c208002e3018f5c80de070898009c3a3040012c74a38801180814a4700016880aa2342a40072080044f038a80807c3923e8008408000f10800115120481000c099d2f7000018806008324170001f881502cc178021808023510011a88016023e140056081663f000e00808e0283d40002,
  0x8297b9000af8801e080043f00402c803008053830170ac804476ce1400ca100001f080002f17a841008c0813af3000fc88208080a69300c3788102080302900c99c8092080319f016c90800408002330b7c4880540bde4000500a06a003ea0800679114e2480be084594f000090804e081f3130000848008184534003401f17c003c02c964001a08089c30004f0809a22739400301a016c005009999400a0095b8c005c02f7a4006c0a501400160886fc3000060820085102000a6081091b000d5c802016ddf40052080a65d0043b08018080094f1ae80080aab7740c003408005ab00740480a20802f4104f500804e08002e33f4c74814002f86403ae08003059c95d8801e08007cf1359a480960802a4f0674e08064886d580042080020b080052f006ccd007208001cf0671d0802040af30001c0801d2300397880060808ad7004914805a8ef2a8003808026c3002458801c374cd0000c,
  0x8002773d922480060ff570005c01d768001c0800ad921b1c0801e080037700c41482ae080158301a54880040a8360001a08144670026e4801024b6ac00320806a3d002f0880a80800a570151888042080045508006a1006405002408001df047c84802808056150099fc805008043ed01b5e480be080001308000adb3196100200288e000100800463004680800c363a08008c080312d072dd080580813c990007e080ea080fe8f003dbc810a080a70f00b8e881964b4d3401e6a6914001400b20c002ac0ee32801b61f6964001208062a5022588805a12b90c000408000970800283027fe500086658ac003c13d0a400880aeaa4001a080074523d5308028080121d009180802cba88d8000408020290034208048731670000e1985cc000a3cfae000480a8cf00054838ea80062294574002a08005b30039708046080074b01319480242b904400800919f40022,
  0x8000a77e4dd883300a223800b2080467902610c80420d4e200050080195b17f900805808008a5009090803808002330321a0804008059db00102080487bd110006e56a4c4000402f304004808000e3058d04800e49244000400805a29000cc080420800e2f00ba9c8024080001d08000f112a14d00660800373114378804e03d6440014b8432c000c051044003a08096a7009c1880b6041c8c0016089c36d0000c0806218aae4001e08156770001c080b408043e10048c8805218e97c00180410ac003608002bd04b288805a1de20c001401aa1c00dc40170c006213a24001b00b1d6003cc025e38003c035470002e3b71bc00300808b07000714800c2857bc00bc0805e0d01a1d4804c14519400123d0578002a29a6fc004408091130092e4802eb18790003608001a3042a44800c080033700d83c802c01aa34007c,
  0xb6fb800060800e2100f99c801e08027d100b8b081eeb26bd4001808025f905dbb4802e0809ac3006588809679143c00ec0805aa9001144812613cc18004e080139d003e9c81e60800119080013d01c151005408092c50008188076049a34003013341c002a080008b080017b0d2169005402c040003c080d973004ff8800808007ed003e38806a02c5a400560878d8013e5538dc025e0800c41018c808082083cf470001d4802408012df05550c802407f38c002a2e65d800240801ba7012e70803c09737590000188018080025faa3ad8802a7855ec001408018ad000fbc8010080178d00155483b4080043f00408c8020081dfa50010f480700801357000ccc8012080035f04f1a08072065994013405a1b400ba65afa00004275238002a2711940026080013d00e6d8800a0804ecd001c44801a08051f5000df08048080427d0060e08070080101f044640804404ad08007808000f1305c788270,
  0x124ddc000c080056502d57c802001a9fc000a08002d700a9f880060ffc6c001202ba2800ae6eea1c004808065710015b48036080076100cb40800c080011901312881b2085b7c00ba08002dd45be108028080037100f000802008006231396c0818c0361a80034080016f0981c082d8086b50f000170808206759c002a0800df302c9e880301af7d801dc0800e7100f22080ea08d5c7f0000348022080341901bb28803ec15904003a0a4568000c080006d151e008054a7ae28003c080067f010e60801e44a864002c037abc00b408005cf601dcc80fa01f17000c808038050664608078080553d0006708052080289f000b64801e080bb61008a30804a083f1a50000a4807003e9f400320805fb3000a28812006a7a8013608001eb04386c80f2025b9801bc0806f110062b08058025b000008080440b004e70800a0841ff30004ec802a0801279000c78801e65fe44011a,
  0x3cae9800720800fa3001594808808001a501041c80248c2b0c00500dfdcc0036089f600018081250003408000c70153d88096080068301449c802a08003470418c883d2080008b02925c800e071d98003a343464000808035c3000dac801c02022c0002d963b8008a0812d9d000b4480065d13b80004080015b0b376080060a53e4004a0801723062c8080d2170704024a080125f00b2688014080064d0043a080128d00ec005a080224f018ab8836c0801a2f16f790802e0977de500000c801a08036e3001d608034080a349001368802a080011508001750fbd85004e08055b700f828805c08019b10090d081860805f3b013174806408c754000603bb5000145258c8001603c53400840800281080036d011f050012080377f013950802608004a9034364803c080049d08006a1006c5d01a809c59400322237680010495d6800260810da5000464807206f2a8003408007f743a6408006,
  0x23ef1c009a08088030040c8800201a8b40088080101f04f524801208000c503e430803e08019a301331c80160800a8b001848803804bba80064213150028e0802a5505f3dc81c2355dd0003008152470000f0802a08013930068648020080124740091c801864795c00882422a400f808000ef01748c804e0806673002030803c17fa980046080021d5c4edc801808b92f700002480bc09a32402824d75e000cc069e98008408001f7122000800408000530ced78803808003970b6dc880c6080ff4d00020c8142080da7d007a58820a3b77a4012007533c00ae0286f800083044f80030094443700002880167048bc00480805dc7003edc8008091921f00002c801e0803f910003b0804e08004eb66dd0c80040801f390dacac801456eb1c0024080c437000334803a0802ec300433880981c41e8003c0800257011c60805e0800e09070e0c80c8080103f004ab4837008211c00e6,
  0x89653300006480960856600078220150002a0456a4030c1e985c0012083e7850000a080760eef74006e083c7b10002c88004030510001a02e364005a08001a301743880060d17c4001208119330002688028080078b388278801a3e20cc002e080003b153a6880540814f950003f0806e1ec32c0028b26a7c006601f608003c08000c5053e808014617df8003049ece8006408001fd03879083720866df100003c8174623c040014080e879005c5480340801d1b13305c800e4002c800ac422160001e08001a505c5bc847c9d16cc00048dc3fc00665b4b080006bc5944004e0ee230000c082235b000bb880320802ba90216c4802a01d3e0004e027f4c00184b4724003024eca40024083cb7d0000ac801e080177b002230807208024fb025a5480ac0801cf9001b0c805006064c016ea9ec28013e,
  0x807be9000e4480065be17800340ba9f0000c089a1b700001880bc969c4000480800c6d001970804208008cb0e0b1c805e08006a302d39080140800c5f0ac9a8802814f1780066a500fc000608001cd9191a080f0080008301be4080500e92a0009408000f110a778801a1a6ffc06124a3ea000c0280fa000a803a63000240858541000058808204ba5c003c0801915083ed480300620f40020376de4002e01df10000c085216f000048804e080047f299b2c802014cec4002e080002508001c90b0dc1001827f7500006306444002402d78c009e08007c328400080d232f9a4024c0815f9700238c83700800b6f01629c8036080a3af0002b8803c0afe00000e28471c000a080bee7000ab08018080013d05a060802a03ad1c00ba0800b5d1451b88030080181307ac588020080038b3df298801c080485b015f00803c080079f1a1e588032157544000c,
  0x952734004e080a021000c788192081739b0002948050082287f000bcc80120a8d6000485ccdd000a03a20f0002c080652f01161880f4086746b0001b08024183438001408033c103ae2080100800067022740800c08002cf07a1188074081bddf0007c0861e724cc4006c080095f9e901480f03f5dd400060801d09016b40800c080349100b108803a6dff1400420806bbd019ad08030080005902ba1080e40264a800a8074e980048080026b0317b8805a0800cb3033cfc803612e1d8002605536c00a20825abf00012880a0076878000688c5fc00080857d4300004480460900373000030808408003a102dca880a862acd8043e11f73c023010efac001e08005fb077620801c08000132cd7c88026061e04001853bff40024080002f12a5ac803a286b90006e08001cd00fb74803c0804c5500b1ec804609d1d0003e0804e53000d3480181c885c0030,
  0x156bf80060bafbd800762417dc002008f677b00001c80280800a7f03ac448014086b6c900002c80f6081fb310004888094095af000b008012b92b6570805808004bd0509a0845e080009d08001c901b27502dc08008e12203b4801223084800041f5b40005408034d3000dc88050080275300f1d8801608038e3002d3c80720806a8d0032e88024080159105ffa0800208363c500038c800a0801b6b028c98800c9907b000320d670c003008196400ac65760c001208011a54c9e9080481e2160001a02d44c00b2080201d000738814608ccb47000044806c1a896400fc08031a900705480300feb7c000a080008b029a4880b008050530055b8805e66fbf4008c08034f1003f2c80340814cd100168c80120893109000018809e080340f00125c854a0802c350012188014080098579ef808060080132704bdc080160801ec7001cec80300800905997f8c80780567840044084d7eb0004048018636ca40094,
  0x29f5900036080009708d94486ee0811d53001f98804a0805a5b010dd48042575810002202df0c001e0806ef90008d0800cd50be80074ba9f50000a0699240086565d50004c032028004a02e87c001259ea60010e080074f00346480484ef8d400640a8774003007617c0006049c8000245f6f28001e08000950484d4809c0a7a6c00180815fe90000cc8092080f9b9002cb0800a08008cb1fdcf4800c0800a210265148008080127d1426348028080276d007ecc80720806d31000600803221ebcc001c28be4c0048080002b8eaf34807e2869c8068416fa7000423f1a6400600d96d4003e0b6c90006406964800301e06180270080004308005bf089dd900261465e400d00800b29012e9480023d0138000c102d000006038b1c00840803463006f9480242564b4000c09ab8fd0000148012,
  0x8444590003fc803608017f302a180801e1428e4000e6844d8006008679ed00005880880801aff10c548804e6ea81c00660801093002fd080aa0800161013d6c81380804a4100472480160800c6d003600802661df6c00341b7884003c88ceb4003008ad77f000024801208000f1080011901491100a208006df0404f480bc1eebb40012080906d002750806a080191b0138b4807e085b60008a0823bcf000534800e8eab9002c4080240501e20882380800035080008b046ea9001e08011a102058c8048048864000803e7a4002a477278002220508c00320c50e0000408009f501f2a8805003d16800460803ae10006b4801e08090410003f0800e080061f0451ac803a24ac2000669a367400ce09d140700000880e208005d1011fac81a40514ec0024080109d0a2d1480b6080189b024e48801e7f95ac0028094b7870000248024080a00100e9dc800e0822db30001d88024080138100fa408048,
  0x22e80031c08000df01012880863fe0240006019c10001c086c58005a02be24006c02ee3c002010c064001608004e10a4d00800891d35000780803e05004a008084080c3110029a880041939500048100006704cc20803008001f39b7c00804a08aec230000c4803a081b98300061880020fe83c0024085099b0000bc80a008005c901c0ec80544417ec006e083ac9d00027881420b1ad400624b3c20004e94ce4c0054083b30f000194800451de54003e08014d51339b885823b0c5400660a313590000088016080085d187a34800601a310001214a5ac0002084af93000208804e2beb2c00460aff80006002a240003608024850078e480cc445a6400120800151b67498800208016d900974c800a080033b0193808044080643900c9b880783393e802a6082a7ff00025c800608003c7094bd0804605334c00600826c1d000834803c,
  0x7f9a0001c0a7c8800a40813a8f0000e0803c08028490005f88018080037302ad58809a0800071114a148014080d2fb00030480d2105308002808000b308db88800243c00c004c07f29c00020380a8001c08002330800313018331011008001c9031cd08120080005902c6f080ae080443f000c34802406eb54000408018df028e3c804e97b168001e081116d001404805a08000fb08004cf02968900060804d9b005a0c80142531b4007e01bcc800461e5bbc004e29d9600006033bac000c080862f00102c80aa0808a4f000898825608020c30076748264ab2c6400020806da50104b080a203b64401d20a1b08000e95c6cc002e080002b1a8830800c0618d800740d6eb0000408031f7005238803203808c000a08df81f000030803c080e1350001f8801a080444b00c10480100800959b4c5c4801a0800b659023b0803008004c7011e108106be206c006e19aac802c4,
  0x2e597000d2080097721ff14805a1d9438001234286c008e0804a23025e788056093f3401fe08003590b8e10827658471c000456a06c010a493f4800d25390cc003408f1f3700003c80508848840016080185506f0f080240c121800422158d4001210f500001a19d684002e0bb0b000260915f400f04854940030080283d00256c8004080002f08002b30da97d003c0c9954005a08023270187b0807202d15c00f00ea96c000608002690092a0803601eb4c000c33f0cc006c4cb39c005608004ff028c18803c08020630080608036026bb40028080074b00530480361f624800ba02f874020a08002ef03a4d08414c929e8001408001f33047e080b408005b3005218803a080f8d100057c80085f13c400c60800959002df8802e0800bfb001f5c808c0801a6b008d5c8042080032b006d10803a143bd4000e,
  0x5da680016e13d3940048081ed8d0000b480e40803c2901c164803e025030005e7d4d1400540dadfc0002080152b006a18805a0803e8100f15480123fa730003c0e129800de0e56640016080015d08002cf0147f1000808001150b5d6080b205fde4003e08067ab0049c0803608002930068e480f00a3424003c145f0c00060800c9d01dc90801608010f100536480080800377028fb4808a0810601000ca0802e081da8f00054c80b0047dc4019e039c6801a2080015b012dbc821ece5598011e080e66300012c81040803611004de48016021a68000c0814ab300012080540800239080094d00706900b00800b23002d08801208002f901973c80700c548400360f8d7800de185ed4000e1f39f0001226b654002e080065b004c5080e60b9e533000004806408024bb001944800208001a542060880040811b15001050803008099ad000270804e159a14003c08029c304068c8296,
  0x8000a706019880066c3f840024082c1170001a4801208085d3001380806008291650000c0800e2fbe7c002e080098502d798819a08047b1005434829a080e963003ca0839a090f0d500002480624ef72800400848e6900031880d8296f58002a082f47100009c801a15157000220802ec3004974802a049e18002408017e900d8908012080497300057c801ab22c88001c0800935028ec0801205bcd4005a08054b30133f88098598a38011408008c30394f080280805585025d408006080cf4d00048c80140809ce300146c8010160b0c00442c24ec0040083f9730003b480147f6e8c002e08001fd06c420809008036050009c0804887d8f000320800fb302279c80d20809c35003808804c072c90001e72c5f400184feb6400088b02ec006008052c3002c548010d30b0c051edb2558001208001b7013e74800a0829cc3000240805a08bee40060384ffc0126,
  0x8001eb289a74801c0800823011b2c801e462540003608000c5030c9c805a0e496000140a0064b000008803a085ca790001a4800e080008308001610a023900d807b188009408000970521d080960b80a40020080017b9dc45c800c07a024004c08029210481ec80e00801c2b00d30c804c20025c002001eeec0036080ddf50012108030029fb000280813e31001bc0808a6067ec00b6080003b04ff40800a097eec100002480920806c5901c6e88024086e4001f028000059313e0810408024b5000fc88486080276d00475c802808024af0009e480180801fe10341c4800602a3c0002a08004b100a1f48068083565d0000ac8004080531d036474800e1bcfb8000c08000f104a8a080220803aa50444cc80b0a204340004080004908000ad3e6065000e09ea5800dc08005571190a080e4080033b007698802c814dc0002e08003a95e53e480d40800b0300245c804801a3e4003c19ca5c004608164a10009a88018,
  0x19a70c005a0e3d9000ae3ed33c00720204f000080800125080031306f401003cba7c7800dc0483f001ac080854b00050880540804ac3005c508006331624007c0800b8997f3bc80e608008f904370080ee0800cbb0521ac802608004639a3e28805a11367400f0080012508004fd031ec50324085dd3d00010c804e08009ef21692080040222d8006e0839b0500025480040f3c0c003c1ce81c00140833bc009c040594006405dd4400360aa9e8000c0801dc500a5f0800c0822ce7000498800cd3d82000a80809815005f708074081005d001d7880242daba00030080138b03e540809446327800120801a7d0f4104806801b12400120803001003200830a036c84011408023dd04ec5480d20532e0040a094c840046029280001a6ab95c005e0801c27020610808c0800f170776688004080d7210038d0802608005ab00418c803406d26c0044,
  0x8025f7001414803a5d97080036080042701f584803208207e90000b8804c5bd610005403f3a800200585880064080008308001a30d1dc1006e3793fc003a1bad700024167c28011c0b17f000704cb75002660803b7103bc44845095530c015c05cd8c002a0817959000218802a262d5400060800b3f037a78801609000c00020843bb5000178801e03473c001c0f9b94003003492c00360800989002b68806208c7f570000348046854a18004e01ebf400a8080ba250012cc801a0803c5b005338801e0a9a6c001008215f30001a4802c4d7d0c00240800151049714805e0800a6311fe2080240800611002aa8802c378b8001300813e910013e08056034dcc04ba08000d33f8d008032375c7c000408027a700108c801e080388f001938807408f0a39000010804008001df235830806e083226f0002ec800a03a80000380cf1100046,
  0x80276b000a1c806002483c01a8095a5403c20804f910105c880761e09b4006e080566b0075b0801e08136f10027bc8016099d527000018800604914c0090080019105435480680804a03001eac801e080016700cd3080b808003c77479c0806c2025d8016208000a306f3fc816e0824e330007f8802c080133702b2b0801803cd40000c080ba17001fb8802a0298e400285372f400e4a7ebe4002c0813b2b002534800a0800949007f5080148ea3f80100080029309d8788012080151105ddd4805a080011908008dd00ee51023c718fb800de080d5ef000af480fa084eea10000a88470080186721ffb8808e050ab40026478c60002808001f7043770801a08d77e300002c800a08008f9002b088014023360000608008db11ca4c803a08131a1000de0801408151a90001d881001da108001250e49400ba0824463001020805003e140017e280104008c080003b0b093c804e0827d8b0000b080a2,
  0x8010c9013a3c802a0800d1300cda081860797fc00362c2618005808002770800595007c09001e08080db00027c8012080db67000528805a080016700a9ec805c1854bc0292080013300c738809e079444006408dbf4007e02d2b8000657d53c0014cc7234004608001d38c5de8848605e17c001a089278006009d19800160401c4003c080c8d50064bc8006086c04700004880ba080925700942c802c0a1684005a2d797800160800b2301a7fc805c0522d4002e08022030741488056080014b0cde8c80101ce24c028218595801c4045280000a08008ef0cc4a48044a6369c001201acc0002208097870103d48026024d30009c080044f01ca1881e6b7674c01c608087a900f7e0800e081ad590000ec80420801d6300da00801004c3e000180800577003330803608037f700f4d4801a085943b000170800403a488000c8cc9d00062,
  0xc3d20003e0d487c004e16e158006c0809b27005590807e0806d7f0092bc800405c15400a40e7b24006c69d73c0144100009d0ce26c8198161ccc000a080a0e5004080808a100001fa651bc802c01eb0c004c26b2cc00a20802a2f001728801a0d77a400100800355008e2c801a080010d38ce30862208000ef02583c800c09c7a400140deac40010032f4c00240338f4001e080026b03d278800608034d3008cdc80503178c4001808a90cf00004c801c08019a3002c648062080009d01f130801208a11c00160b8560006c08002e3006b8880604cac5801863bf7b4000e0803f79044ce080460bf10c00ea5becc0001a081eb5d00012480d608004e1039420802602a04400e82e6e24007a08034f1009df0801c080125f043f68806e269a2c004e08009ad0074e081f24080740118093e1c002c0803d750652cc8060,
  0x804c2d021c78802c080283d0a18c080120800595073874801e28d1a00142574e0c009208050b70002f8801c080024108005b3012181001410dab80024081c5bf001c9080cc080016708002e70255c900be112ddc00481363d400cc081d861001ac4802408000430f2094801e151e90004408042970005f8805421f760001008009fd0d9500817408005154fe408809e0815ad90005e483c692acd001e6050f8c015c0809e230001c4806003f61c000408009f5004c74805401bb4c002608016cf001090801608006adbc7864802408002ab97dc4c8014083ca03000094805a04b440003401beb8000c08333050000c0809c08022ed00bd488054081e7eb000ae0803c01d95801348a0980000408046e50259c8806c0359a00002080a2d100bbfc80640380c40108082bf1f0004bc8024023634042c080083300609c80d80800b9b06137481a40818f61000dbc802002d244002a468b68001c,
  0x810181000810804224e994007e543ed000080804e3d0015a08096080146f020fd4803a044340004804ad9000ec08021dd011b2882700802ee7003a1884802299280024080085f0f1450801207434400220fe38800240800191039c00801e396bdc00667d04d8002a08002ab1eee8c800c08002dd1155248078080047fb6e9ec807e080941300366080020802e5700055c800a0805701003df8803087c0a8001808083410001c8809e08009d9009d048052083a9910000a8813a0801a170abd1c800c0810b2500035c80360801a05006260800ad2411c0030080015108002bd02105500600801393000cfc80425704f8002401c7a000c00801ff30035a0807e0803cdd00042c801a08006d3004bb080060c4234019076b54c00f8081533b0021ec8048080241900463c82448797a400720c5c58003c08011a10e50e08018093c900186080099b00a05c81b202d94000880804ed1010fb0800c,
  0x80024106513080200695b000107ea2f000020800259152a5c801cb7837c001a080079d03f920819e0804fbb00037483ac6a388400e01866c4001008005570330b480b6080157d24a40080183e18f0000a0820e150002c481020800b9b02e0c880120525e400121e0090008407c30800321bce8400120801297014ae0806602199401b60dd1b8000c08a4d00054b2cb880046087144d000024801e14e3e0003003d44000203e3180002808002f501cb3080060801b7f001eb480b62fe858011a07c0dc018c04dd64023a0804a5d00fc5880c008022b70008c8805846228800a808003d100bf888024042330006e04c1a402d00648bc007c0800ef900feac800c080061f00396c804a1bce3000220802f7500566480240f753c00140c1c7eb000004800a0800a6f2d66488024bd150000440801b590d30888004,
  0x800c738fcce880424e50f4001a4a95d00012023bdc000c06ef54002e08000df1746488068028c480004080085359f940805c0803745049b3880341e4aa0001408009eb1342b8808405ae3000461036ec000e0800b2d01ac38800a61ebc40084080009505a7bc80186303b400ce037960003610cd0c004208022f7004b5084360828535000324833e0801475075f88820a024f2c003a1d8e0000180822e1300009080aac8758c002813746c0032098258000a72b694006c0b6f1c0008097b64000a321558007e08000df0229ec8018080103d01c7f4803e64e0b00022421cbc009c2f58b4001403505c002808003df08004c100bb45006e08000df08003b9017841001208a30990000a4802808008f9008a3c802a0800029726ca880e0080eaad001bb88088080028338b00880fe0800047080025119f90500c608024f700812080d001d8800168,
  0x80103902452c80300800d8b00d0c48048080096b024d4c81c60a3d280032088365700005c8022898b30001e7742ac00e61f458800dc0aa0d0028a08000a3019fc4802e5395200030ae8c4000244260180074080004904463081500dd59000fa0806c05002d3c800e080728f0035e080580c63f00182080055d01beb4801e0801e25005bf0801e181a2c004234fb100010367d100012106e9c000c08000b31283c4802a080003b08001fd03db01001a35840c009c08069e501afec801c02244c006e025480008e15a8fc00423d22a00048ab8cd0000802ecc000544162b8005aac93dc002e24925800fc080172700ae3084860803f7900099c80bc0815ddf0001e48318082d70700044c805a0801b830168c8803a0806283016b6c8036025de8004208001157fed2c80063c82980078b6bb780012035d0c001e,
  0xa99e88005a0800815024344800a087ae5d000030802c0802a9d02bf88804609ee8c0032080017b02234880720805eaf00da6c804608003df008e6880c60805083019e9c805488ad84027e4e0c380150023978004008125ad000b88804e108f9c000e08022ed00107080040801e4d01fc6880b0080249b0033e880240797c000520804c2101521c8024323f4c012e0846e801bc086500013e0800d8d034ad4806a155190010a083cfe9000184800a0801a2304de388060080015b046de88066224b5c000208131cb002978803609c5b4002a02f5a8000a081e15d0000b480121bbd000036080007108000ad15429d0150080031d050bd480060800c8310edc882188388f801360805873000654802041de0c00160211e0004a02b90c000c08005c900599c820808005db002f9481760271180118be60f8004232b7ac002626dcb8005e9a191c0044,
  0x80083f3fd87881162d931c001e08218ab000280803c6ad21800ae0a009c004e0902d9d00001080160d0ddc0086080006d13d638803c1fb6a0002408031ed015308800ad55de4001a0ddef0000a0800577039ef4802c08029830012f48012022cc0003c082a7ed00005880b2081d4d10013ec80b607bc08042c6b62a0001e0800119050c6c803608065b9000418802e9898ec001213baf8000208053ab00319c8166080008b080018d090d3900c20806c35010214833002309c000a07c5f0003c08383f9000048806001ac88003032ccb80012080011b2274b4803e080091d0021c880ac0515a000080295100010080100f100a10800202687c003608d72430000808078241ab00022080120d458fc4802477673c0012021f60006c2102280018080103901210881500801bd90dbd08847c080397d05f740800604558c0004766584001a,
  0xa7db300016080026b080044f005fc50096302478000e080309100a1e480340800851222b948012104e50005409ac38003c2c361000500d4230003c0805e69001a38800a1405740078080139f007efc804408d7fc002a071258004cd6794000241682b800305681e800023ef53c01fe01b2c80090027bd8015008016e51192a880400801ecb0e2ff8803c080050b80dc60800e0230fc001003114c00720800191014f40801a242d5c0040089133f00006c800208000e308001cf05b619002e02e7ac00361173c0005a708b940086080162502c6808064d6d838011a30350403ea080098501797082820d9494001830839400860aeb30000624777400048ff9ac0008093b035000014803a080049d00d9c88032080164f166bac8060256924004c080015b02835c806808134d700088c8012a2add800a0,
  0x808587008d8c80641612a4000609b71800140854649000100804c08026d501d2f88008080751f000b388010143a78000202c86c001c0800829040fbc800c0801855012c3c80bc08007270035148052749d48032c6bb010004607cbe400060822921000198803c52d22000140800223007ee88018976f28001208099c700157c80040800f95022b24803c0819eb300024c83e67d1a58000a8ef17c0002080028d023d80801e0818a2b000124805e01d3e800060800b29106d1c805a9d7f28001a08002e7083c0c801e085eddd0000c8800c0801b6b002b4080c441380800321170f40006080636d002ea8802e08001750b4c6c808a08192b50003a8800608011390358748026080018d7a528080dc08056890011e881ac035570010c0801b4701918880e60a486400cc08005cf015f74801210001b1053570800a1b222c00960801ec707e27080a82d0cc0019a08021f5001724828e,
  0x303280003a1b8b2c001212145800560807969000b9c8040140a0c00680802e9309666480f003155c00289b465400020235e8002208001fd026ed4802a080c8ed0001e0803c0c154800540800059036c0080420d884c005409834c0026205028000a0b865c002a0800db70133e08006030354000c3c31a4000c49449c00420d8ea000660800cb3189bac805a08076df000720803e940574014823fd3c027808012df001b4c8090895934020a07c010001809d180003a085d4c000c0808fef000324803c2e800c003608002650227d0803208325ab0000f480344589f4003c08017a50038f4804e40b270025a080125f001acc80d608021730208b08014138db800460800745018bac806832f7ec00040f842400ec2d55f4001603d2c0000c620f2800b638bb8c04e0,
  0xadc58c012c080ef710005dc8008080003b0643c4802a0800239042fe0805e080b5e700519c810e6218b80132080279d00bb448404080283d001444804808022b7016454805a0801271028028802a082baf5000304803c06067c00522be1080050082d56b0000688094ac146000320801d530029fc801208030d705f1b8803c0818a3100226080ae08000957c9334801c081c67f000bc48006080010108aa8080240800049060a98804e0800ce50054b48062169658000408000f12c29b0810408009f700f4e8801e08007eb00a82c803674b9a00034080004fd32408802c01aaa00010080044503b4c08026080259f00430c811eb8ddd801820800347018934800c76715c05168c65d0006aa9ebc4000e0f9f80002408010f100fed8809a08000fb2b2d8c801e0384180024676380003c41caa8001263d3a4001844405400420800151080024b028531008c29be0800be07cdc4000e,
  0x210b0c000c087d3f900008c805408003fb0bc21c800608003ad004f108040080008908005f30392d100aa08002330113748118080124700363c832608000476a220080840802cb7005f3880be1f964400fc0800c8907b27c822a04f0900018080025f026f00804208013810038848016080017b972570800c0801ad7066c7880121545b400321f7cf0000408006ad1d0d18802c0802f570030b0813808015f70177a080820800f0d0be6a4801e080036d02ce20800ea2dfc4000408007510034ec804a0825505000a88800a05fbbc01e206817002d60801645308be4828e35a218021a05e914003217e63000160800b9b005844801208012df05f1608006a5c5ac002a080134f2c5b00800808043e100a5b0800a08000892981ac800c081b4d90007bc801408011d708140c801e080430f01b7608058351f300020080009d0171b0803c080d217001bf880a8082b380060421078004008001f701a9888024080058f11bda08042,
  0x803bff060964828e5125400030080010d0800191010ee100460805cc30010ec80240800aa90185048020080319f00107c803a08115cf00085880840456f0000c08014b10097388078975588004e07245c000c1ad9cc00201e5c2c0004080263f0192fc80022cf1c8000c01b9b000340860f470000488012064df4001208001cf162600800e0816b1d00190c801c080023b19704c804805ccf4004a33a628002a63b5dc003c05e754005808011c527c954803c080a4ff002e148072080a7bf0021908012090eac003c08047390004ec806218d390016c0800b932847a8830002bea8010e08117130033cc833c06c15c001419ec6400420810d21000148804602f73c004e08006411624b0802a24150c000e08001bbd7a2e0800a08003f1008d9c80560803cf10003e080240800133080022d078c59001208113e30001c4808208357710003f0801e026e5c007e08016f701b528800e,
  0x802a1d0046dc804608036110129a8806c08004250052e0800c080170f014b6880140802fa500dca08034080d06f003ee880203db8d800280808d010060488078030648003602c8d4000e17ccb00046492d2c0026080bb1f0004d880220801115112c74805408098f50008f4800e0801387010690803a08031450191f4808008001d301334c85a0080005908000b534370d004c080153d000eac80080809c4900052480527d00700012044ff4001e0c5b50007e235bb40006090fda500001880f808153c5000698801608070c7000984801a2c2d38003a080062f008e148054080002539930c802a0bccb8000e54d02400b8041f4c00b0285bbc005e1d418000ce08034ff000cd480360804a1d00225880760800b5733633c803e08000430cfa70802a0294340022080018508004b10098b900c00b29f800a432eb10004633468c0024080021d608664809608167890013b080f0086fcfb0000f0837a,
  0x105074000c0803a13001b1c801e10fd38013808010a5194698844a0800269030d5481422bbae0006e080043f25e92c814279728000540a4d7800180cfb88000207aadc0006144e48002214262c000e03d23800061388d4008808014452a37bc801e08053f50041a0800c0815f7f0002288024082b01f00018080b0080004907bc208088235050001208ac6c00961a7240000608096ef000ffc800e080016704d588803c01a3e005be0800ef9043f7c81147ac65c00423dfb58005a08001070800313021e6d0022080247f001200809208012cd004754803468f5a400120803b5f057b70800c0800295834dc880300540d8002a08072cd0002dc8008080069d178b1c801c078714000c08003f106b79c803c43ec84002a1275d8000808001c100eb78804008002a50368b8813426e2a002d0272b4000a8084517f000050801601b7140080,
  0x80038b01e0d8807ab97acc00400801181001044824e01f5f800164b33cc005c3aa86c000c080157f00176c805a10d228006c086212b0000e0806470e7c800120802ae300821480500801e8900ec2c800a46b540001204c314000c08000df3b6a3c800208005b302780080f6080031d6c8adc80040809e87004e6c800208024cd003398803c080011b05e0f0800408003770b4fd8800608000671dcd8480fe29668000fa08334210000cc825a08039a70016a880b208e9abf00002482a017c7e4002c0800b6f03251c803603c310008e069ec400120800949003e10801a0810efb004c6480d20198580028b21658006e0803f8b00209c805a0885880064080087106ec1080e017fd500054084a429000218802e080aaab00081c800e300c10008209830400260800133ce0680801c081374b0000d8801e04413c01b00801b47000c6c803c0284c4001e955998009e,
  0x8038c5038240801e080191b01e04480c40880fc9000054816e08000ad26bce0823c0703b8000c08090730086f0801c08001f70800647008e99000605220c001a080233508f3388064d6b9f00036080359900ce1c801a0800a61031310803008000a3031b70805804452000800800e750287e0800c6b019800120cfd1c002808003f502118c80060800d2130fe8880b4080157d0391e0808a047244003808fa84f00001c80c008000ad08000fb0c004505d403bf3400a212add0007808018fd145740800ea145bc00042629d400063283500032121d5c00180757840066402f50009c09749f7000028805a064b040018085a0c1000134804c048d14000c4e5f7c0024068694000e23f6000118100000b080009598bd11000808016af229ac0806c0d370800181737f8005803d068008a08e1ccd0000548090080007f01bd74801a5436e0014ad8dd0c054a,
  0x8002e3013e588040080101f0030a8801a7cc8a40016080024b00caf8800e080b345005d048022632268004208298ff000a4480d2611a60005a0811eed0005f4806c13eabc0030086492500003c800c082a3ef000b6480304e2eec00120800f4f000f18803c080a80500be208072092cc4012c0273540056314a28003619363c00120800bcb0301d8809408002f900a44080c821c8f00114082841d000478802e081ca210004ec800e252eb000a60801afb0087b4805408068870082d480303efd6c01140811baf003b6482b80980b0300000c817a08074ab000570805a6fa34400080820ee700125c8046195d200002080305b000f1c801608003770e25f0800818a760003008001f301bbc08084092f7801d408027e300433080a01b9db0006c2db8980050080684d001238802a0801459003f34806c080b48b00817c80780800e870423a4816c08007db300a14807a080417b0054508018,
  0x801cc9011dcc805008004c701982c80c08737dc002a9bf810003008006790121108052080addb001a4c808008008ad00544c8004d0dcc40074494c240070118e3c004e0807a1b000d208014080074b00d598800c08008e10536e080280800dff0e481081920805dd30067448410080e837004304814e0800053080013933c991002008004b198b750800a043c7400726d4ad8006c8aa1a000061866fc0014080023b08002e702822d0004080015b720264803eaef7d8005826d8e800504e1fe800ca0803eb90309b48006080032900a668802c08cf200024060518001808103210004a8802e2000005462bdc80360800a9f0915608024789768005a08023f908316c80980826ccb000c2c806c025a6c002a08012b516ac6880120800d8b029234823a08003c70126b08030031090055e08067810005cc812c080124700fe54800a3c6a9800020802141000a34804c0624e4004e0800281005d908014,
  0x38218001c0801bd90097b080840800b6f0652c880269f5474001c83f61c00687b942400060801319048e688048080010f080030501239900100800d2d003948811c08017f300acc080d002fee0005a3c873c020a08531e50000a8823c081227500052080a00a0260000e08004496f988c8028080067f3c67ec807a080029500b54080d608b08c008a08019fd06120081500800a21233e20808c08007cd907a788054323f6000300802b33000dc0808208000c103924c80140bcffc004e080345500954880220802d6100620480620800745012c50801e080ecd7003d54801c03975c00600800b2d13971c8050053b6c0004080012502568c8078080071302921486140802cdb04214c80120832987000178803a0462e400029b5a600012082329f000154806420f88c002c04678c003c08002c513d92480940802dc7039c6c8030366e4c00180516fc003c07c9a4000608005e700ddb88012,
  0x814bf3001628802a080178d03e9748046088308001ed13ff4008c422ac400400800b9300132c806e35a7b80022d67afc03cc093a1d900000c812862956c001c08000df230b14802a01d01000500979f000d208038ff00ebb480180800cf70c27dc80be0801e4d0afda080088c54f0005208000652d27cc805608002cf005b40810e0ddf2c01d81ff83c00a8080007f01e6cc801e08005bfbc2578801e20ae04002a031c380020080229d007fb8801208002d7cb402c80240798bc004208001192f6c68801c08a8d0003808008db02a38080360beabc015cd282dc02620846480152080510d0146bc802e0991305000018807e2cfc04000e080298f0498808004108978001808052970043c8801e02d2c400ec080904300135480a00a48edf00000c806608319d50000788078367c980026080f1e70009dc80188052a402d608b437d0000b08024,
  0x802ce10029e880120800283007ac480560800773012d78804208093a700086c822e08003d106ae5881b622586c064e0ae7700006080da7b00076c8030080314505275c80100806727013af4800616b4f8005c080062b006b608034080011500d42880240801229003cf08018080c59b0033c0803c08130190013c880180802d0700b4a8801a08055fd00a084805e08254170000a8803808009a90341a88022026cac0014183f4c007008077ef003264801e3893700018083ae19000180800638ef14002a080026b270d2080789e1bd000240800097278a78808c09911bb0000108060a95c7001660800af100dca4801e1036080242132b44038e082e39900007881ec01cb30017a0761c4000e08001af030280800a0800c0b001c8c801408089810107248004080421f000bc48002536a380070a30f0800480802e3709f2e88026bea74c001626f13000620809ac700419c801e107ef0003c,
  0x5850000044801d7801f608005c90097d4815e08011a7047a1085107e6710013604b3fc005c06d9b4000602ee800010524460000e0802573020bcc8096080cb17008738800408000ad3a6e908014368e78002e85ca9400846f23f4002a024c30001e077b2c002408049550055ec80209d777c000a080001d08000a70ec929008408004e10034b080501934b000101000013368d3080563712f4004208003cbc70ba0812a27ec7c090c0817a0b000864803002bfbc001a6d892000060802b6d003efc80240804423000604803021194c0022080046300b3e8803208c545300002c802a0809445006230801c08001eb019ab88078080103902af1880300248880032055244002a08024c504a4b0800a1c78ec0020098c6c000a0800167080019117f11900120812211001014801408083b100028c80120e8af8001c0802e2500a1a0802c1a77880070,
  0x800151046f34801008001b10800301021625000c08009eb0034d4800209cc4000821f4e8c003c08008210087fc801e88b97800085cbd0800fa0801d63053ff480a2083131900024080121c0be4006008004e109ff0c80200804253012cdc80220800071080017b1add69002c88d0000024081d86d000f98801c208980005c05b5e800060805d170223e48040082cc9b0002f4805401e4a4002a080001f080027710eb4100480810e4900075083a8080010d013320804a080abc10022dc804808021f104d614807e08004eb00334080120809de70042dc801e0cda2000a00df0e00168908b5003209e09f0000acdc35c00f0080004364b1d480a4080049d0d02a4800a080031313494080084d2b5000520800bb907485c800601bd800018080002f15ed9080120808911009114802c0802ff9002e6480300800cb915fb54801204e2f0000a08001339b1054806847bd54005a1176e8009c01ec800040,
  0x802329001c288312064afc001802539c006a080170f0015f0805a02b68c00240b4ec40030080d1ff00023480a4080043f63eefc8012babfa801c608204400cc07ac04004a0853d2500007082b0057f3000360520d40012080035f020dc08048080090705d8708062026e54003008024290030d480a00801ff306e49c806c08007db0bff94803e0bdad800280801f67011f588032097b440004080079d3a9ee4804e064b600038080265901c4b080820800ec301302c804a083eb210000f8808408000a72dbdd080f00803c4f0124908378080352d018440801c01b648047c080011b08001e708659100101848f0003807558000540808acd008eb8800a137c4c0008292b04006c33aaa4004608000973e20b08050565e50001c2c5398003822f7d8001e0802275007fb4807803e11c003a08810af0000a8802a0b766c000608562330000788086,
  0x573a4400c00801ba70466a48096080017b080032900e97100440803c350008f88006080afcf0082ac811403b54c047e2a46f8006808008f9565e68801c08000ef03e0108014c2b0180034080358100e5e0805a088e5400067afb20008c033068003c01a1d0000c737f38001ea20a54006609c33a300001081a2171834013e046d700036080811d010f8c803c15d79400060806da50007808086080952100032c80b85ba124001a08003c71a0e90800408000950670f8801a08eae03000034804008018e5038664822208000ad080033503963100300238b000440824d690007a881d8080b33f000288814a02e9a4001e45be08002608032a7006acc8016080041b10b33080740515c8006008040b10003f8802204a5d40002080004f080013917a201001208008f5003b8c8018080490300682c800c7eeaf400060b0248004e0802b9700068c803608067bd002c80807808086d70003d0809c,
  0x803f370468308006081e2570005dc80d4b79cdc00480801a9311cce4804698c5e000c8136070001c089090b0000d8802607579c04b40302c400420809829001860805a8b815c002025eefc00f608006b901618080ac080510d01ff68800e1a53ac000a0800e270021788074080135d301f1080f01ba5d0023a2641840004080107915065480a808011e739ad34801a08005570057b0803603ba7c003a082f7a7000a50805c6d0bf801560800b8d00169c81020801343001558801e0930b530000348016080629f0082808018055e90001e2c814c00240803b2d00624c803607dee00006080bea9000234802408015410e7c0c8020080006703a70c801c0b7da4017a47f8e0002a172adc000c0ae69c008a0800ae5002ee0801206d4940056642250006a0804465006a2c833c4bcf3c002c08040a30025f4800c080763d005d8c803608330430000888046,
  0x6a01800480f8018000a080006d08004eb0446f5006608017e90a4b08801e0b88540054080026908003b300a37500203f6524004e082d275000058807808030c7000568802802b4e80038080520900ff8880222602a4007ac97d9000041497d80018080b7cb003108802c0800c0b09b26080660583e4003a2bafa00008023f500036cf202c00303c5af4013e08035d50012988070487f680056080051b0090d48082087828003e080854b009f4c8054082ed3b00005c802208001d300bfd081923cc95400fe08002e700f8b0818c08000bf03e28880840815c73002330806008085cd00461080e23d27440140080653f000c348126080c6410035808024080f7e70014f88010126fd8003c0800377020b20804e080023300669c80060815bfb000138801208007d30744cc80b4308f4c00bc07687c00f0ca2c2c02c80800f3100261c801a080759d0002f08004063348000c,
  0xb6951c003a08000131ccd70804401d098001649203c008a080012537e4c88020080365300dd688018019fa8001e080bbb1004c34802480c4740072080160f0d5790801c06c6780002080895700419c80400805deb0046d480ce04559800a603afd4001e08040eb000870805c08099bf00440880a808005ab00d778819219f364003c0805213000b0c82741949ac00622b6cc0013c0418380030080015107bd0880240805a010004e0808c054488014e0800aed00408c810408042850035cc802e08022db003e288074080406701bce0805e432ad4002c4bcefc003033a93c001e080489b0028f080040cc5b80018088884900004880386c35c80010080009703310882ac8ae4300054864f7805060279a4003c5893f400880806d390092f4805c08332290003ec8046038b50000808058ff0058c0801e0800859035494801c08001e7080026b085a650002,
  0x800233068684807e08000ef015d7880d2080a223001d3c800a0883dd7000030808665529400101117440024083137f0002ac8038020a94000a08007e1005c5880540804261004a708008028660007602f63400960807d33015d3884884589680034267d5000140850a1f0000f88060080006d08000e50211b900420801ff31178b4811215ccc000542b59d8023003e7e8002a080062311358480360c17980052081a1cd0000b4803e180002b0797088010081ab3700085880d80a0d5800680802bf30015e8801808008531be6c880780805227004b68804202003c000c0803dc900060480280842ab100012c800c135dd400c004b15c006808111eb0001648082080013d0273c0805c08001510213b8803008006fb015538808213988401f80800a97274644829c13a074037008002f50cbf348014802d5c0022087213d0001b0800804c160002808046b1000330801e08026c300066c80c8,
  0x868e00024c5c3e800084545c8001c51513000320a8944003a08049e1002e98802c6435e0007026a18000321deae400e22a84d8019e0800ef901deec80380803a87012fac804e03fa10002e0800cf7003414801ed87d58006e080527300490480ee08003fb01a640823c471998006a08018ad009d448014053a5c008a380ea800908c8438028601f1ac00ec7c62640024081a9750004c480280af44c004a599438001e0cb044007c0800e170016a48048080b76d001fa4802a0800b7b087210802a08017cb00726c8008094a1400b27faaa8003c080013d0112b0803208178bb001d7481180807e410075e4800c12ea9c02cc21aa5402d40802a83001d34802006cb3c007e08066e30002a8808a08019330016248034b577b4001e08095f900069080e0442630006c08c87af00009882140801471109a108026,
  0x80132d015c0880489213c80004080f02f000750805a08001b7739bcc801e3e946000900808dad002c40801a197eac009c080c12b002bfc80180841e4045c0801fff162434805e08005d547c6d0809608060bf0003e480daab4e5000100a9710008408008e95deaa880300922047000018803c0800d2b0403b0800c0234d8004a08108c100079c80402ee77403187fa63400180800355952c2c803008001750fec648012083e8930003c0801208049690004448002080137b02faf8801808032b3001b388004080279b03cf60804a1a071c006008017bf014894805e080079f26d0f08206080018501ff54805a01b8500004046878001e0800dc700168c804408125050002fc803020dbcc02200800c25067e9c8074080008908001071b56d503e8080017b6b367c803208017f300a7f881020804207001ce48006056578003c71f180001c308e3800a208002f9043734804a180af000240801a7d0300f88004,
  0x80d1c30001548198080161b0326b481901f3eb4008c38a704018a1a088000423cee74000c0a47540072080044306f000801e22edbc0090d2507c001403430400400804adb00069c80329375f800d008013d9038bf880020800e3b20381c8048080538701000c801e040778006a0800eb100102c809610d9e8005c12ffb0015a05d05402b8080c3670010ec80420cc858002c08fe237000010804c080403f04a8f8805c0c8ce0008ad4231c001e0808333007d50804e080096b00241481c634ec78007a0800b23496ae4804c08c65bd00003c80a408002c50c94f4801808455630001b4801e,
]

theorem S0 : RSFrame.seg 52065012000000 52065012997634 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110414500000110510514104514110100514414014510514104500410114504110414104004504404000014514400504514010151144104415050511500115410414155541415455510510514514511114515510414414054514514504455004554544515015514514514415041554510544515414115155505511451510455541554551155551555555455554551455555555555551555451555415555551451455555551555555455455555555555555555551555555455555555555555455555555555515455555455555555555555551551555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065011991808 0x0 D0 7581 = true := by decide +kernel

theorem F : RSFrame.finOK 52065012000000 52065013000000 52065012997634 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110414500000110510514104514110100514414014510514104500410114504110414104004504404000014514400504514010151144104415050511500115410414155541415455510510514514511114515510414414054514514504455004554544515015514514514415041554510544515414115155505511451510455541554551155551555555455554551455555555555551555451555415555551451455555551555555455455555555555555555551555555455555555555555455555555555515455555455555555555555551551555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065012 * 1000000 ≤ n → n < 52065013 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065012000000 52065011991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065012 <= b) (hhi : b < 52065013) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065012 52065013 RSData.cov b hb hlo hhi
