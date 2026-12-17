-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065295
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:51:06.575609+00:00
-- url     : https://prove2.me/submissions/5c41d956-9755-475f-857d-fa2d2530c646

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065295. Every even n in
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
  0x80079d05ff94802c1da82400060800101120158805e0802a5500318c805a0295f8006608086c30092f4807208013071327c881340800509033890804808001af08e5a080360800a1f0100dc807272df7000609a301000400829b930005d080380805c750003a08028080033d2d09908002363814000a04a26800200ec408000a08fa3db000024804808000e93b439c8008080acbd00b3e480760800f6705d9a880a813bb58002a08e22400a40805a6700052483fa0960e35000018813808eb1803080803e290085e880b2081f5550005ac801a0800e75008ce0802808004090afb3080ba08ac04300003c80080a077400781093540070080229d0d0854802a08017b9002ad8805608073f3000f7c802412800c00120800833002150801c0801a930fc4688002080587b00b86c8016080009d08001070c18d90012084eeab00006c80147d360c00420863adb0000688006091657b00002c803a2ba208005a041dcc1616,
  0x801e4d00129c8062082707d0005c8809a11190c0012080e6d50028b0800c0800269018198801a080e74900206c8034081dee500108c8084095848300000c80300314dc006c080010f01d6dc80360aa7f000060d302c00180803e110012b4808a0832a830000c080b60fc3f40072832b70004608098830006e4800c01aa5400540484bc00061c0728000e080ebdf00068c803a01c8d80026027cf4010608017cb005d9081ec08050d500073882160fa4640002080157d0ec1088094080004f08000ad141a81002c0806629023d5881b40804c1501bcc0803c047ef801dc0802e7f01b7908024389f78001208114c50044b480221e61200012ba96cc00980801369004124808e0802861001e3080060801d750625d4800c080162500fffc805c45d4740030080cb05001e5c805a0800a85011d80800a9141fc0062089738010e1582f405e0444da4004e04e6f0002a,
  0x1a37400820807853004f3880c6080028305ae64832c082a33b00006480581824fc00481dc43c001e080008b588e28800ea204dc00a608000c7bcca00802c0802665055d18804c5a5550006c080fb1700091880780196c80020080009d018448810e08013af02dd0c829811c16c00aa0f0a4800361189fc00180805705001aec803c080277f0008e4800a08054e901ee40800c0800139011298808008339e3000058828894f7780012080071f003bd48010023ff400c6d1a55801aa080023b01fd34802008040870019b480b804587c00a808117ad0004bc804e08914c30000788012080128f2dc1bc80f0b5afdc016e08012b900802880aa0801a9300128c80540807ed3002734802a18f9e8000493eca0002c61529800480827ad5000578811a08093c7007e4c827607cf180318113378001808c96a9000088802a080686300033480120286c0008208000df0426248018,
  0x36a07000a0080156b00f8d08044080862f0002188118064ba80182724f1c00160d9d28002c35947000220f09cc001a0834fe1000788807e081be1b000104804e7e95c00052390c9c001e0808981001fe080140801fb501d5d88094cd977000a405514802f805d1f802a81a291800240914cfb0000408022082e1ff0001448098b7f724000a8ada5800240800cbb6c831080a40800a7b002df8808808008830034f8803cc031e0000204eeb400600bbdfc00548a568c001604ef78002c080041b003fb0808208000b30efab4802a137b0800080becb800160fe7cc004e081e8bf00060080366b6db4000c0424bc006e081d63f0000e08006080732100431c807c0800de723f754801eb84d60026c0800b11017348801239007c011e0800c2529cc588092080254b073a44804c0f30840032bc0db8001e,
  0x80079f26db6c8040080118100306c800609786000180409b00024080013d08001cf1015f9001e081f2400aa0800d210018388028080021d0ae3a8819a0a9c04005e0804f4900e32880180835d1f0000d88056080e29d0001dc81860803a13008830812696748c00220800685017ee08006019eb40072080031301c3508012074bbc0066080191b064440807a08039dd0006448010160134002a08003a15778d880300807e71000d9880840800209018ff0812e2acf6402e20c54d000d81d58e0004808026c9000af080286f5040002a080100354e07c8104d99934006a08014e710a5b0801a08287b30003f4809c08399bf0003d4803a08079250054f0803c145038003c08014331bfcc08014aa0f08016c0d1f4001ec4a1be801280800047064ac8804e18fd040034100824001867602c00540a191c00360802d1d026c7080607d40f000902a96900110,
  0x34e38c004e0800a990491e0801e082ea030004fc80341b3f24008a08007b5009348800802690801ec127a800016cfa3ec0006080124700d9f8804e08016cf00de24800c02ea04000c080dfab0007a4803c2b9bcc0006330d9800240a44f0004206cda40062081f7cb000a88827010697802aa08000d3059a3c809e08012b3000da88028080065b0819a880b00a19f80138082de1b000118800a08fb9db00003c8014112ccc001616d85000120800a7f2d8bec806e0497500040043ef0002408d4c8000c0802363000b1080b60622cc008a161350017a193bc4001c08020c300132c802c084e9290001ac8094080490301cfd4803008010b1104574800e081c6130000e880f60fd544052e3652a0004209955c0174080469d005f6c8034080276d01080c8026039e8000281600b00012080127100b964803681e220001a,
  0x813427001ce0802a0bd2f400b602a460033a0800059120bac808c07063c01b42884ec010a09d5f8002a0802f4b003cbc802a080cd150015b08012b9588c003008741f5000064801608009230204c08024023f8800b608054df007d3c8064080008309c0cc807a08001a3031c10816e0821ca300016c804804b44c000a08065a5000ff080b4091b18003208bd6c000a0800de700627080180802b3f010ec0809c0803b800ae428634010237897801d666282400301fef8c001e08001f709dee0801c0832f8009808002f90068d8821628fa2c0126123e80002804b8100048080772d0001e080d2080022317db1c801e08000df90e340801808033f1004350800e0e3c8c006aa3e06000782a225000e40802335001ff880ce16e64c007e333f70001c080e9a100556880320899d99000034802e0800a8b002118801803eb3800b6,
  0x1849c801a445e2e0019a768d54030a0800d81001d8881a6294af40042167f4800641b1740002a0807a650004ec805447e044005013195c0046688428000e67594c002e1b9d2000740800fd106029880dc18000178f59808072d9f91400740800269017b2480540bdffb70000048022080130d0e13d880d208b91bb00002480380820363000b74801e083572b0005088114080008b0800283135831003408000e3345f788006019cd4006030a44c00fe080c95f00056082c808027350022b08206080008301bb6c80467d56f800020831c870000dc80ae0801b3b000bf880400b7ee8000608012af01d7b48018080007f02634c80020800377089a08805208013f907346480980804bcb03abf480300804555013b74804e080064100840880fc08012cd001ed08244082548000c08385d9000630800805ba20001608f94c00360807e9d00f6d8802a081cc9d0000b48050a61404003a,
  0x5d5968038839a7280102051c0c0012080065300984080503cf620002aa8253c003a0807f790141d8800c1ded4001220691f40076167eb0002cd396a80042076ba40006080273704c768804208011ab0169cc80783c529400ae080697100033880120801ff3001a848016103e78000608003f1c2946c804e0801b7f000c60805c08000d30dcc5880a0080026900778882300398780102075f4c03760805ba3001d58801a080115f0144ec802a08001c10865d0801c08000c708001d3032899000c74994000024d519c0018a18b040066026fc0004610feb4005c08003e56f14e480240800aed1416f4800c06d1b4001c080227300192c800c0eac54009608047290005a0804a08001e70362bc80540801949000c8c805e5d5c58001e0f9ce4000c0803d33001a64800eb4a8b8004c01bde0007e0805035000ce480320839f1300064080ac,
  0x800503002f5480360800859001ff08052080bee70007bc804871ec14011015995c0100036c5400145c64bc000a36a560000c16a7780006080322900ec1c800c3ff084000e23ad780018080958f0003f8802e080478300525c801a625318003a080a6f700c7d4801a4bb7a0004e05824401480800137019e248054080e96900027c802c03c7dc00100804067000da4802c08331cd0000ac80720800649003e3880ac0845c0d0000c084101533a002f808002ef0b9fd080300819d210007508066080006b08000716936cd000608026ef0055c8803005b7b80020080003b080004704daf9004e08006230032bc800a02e7280038023cd800600d0c7800280800df31cc75880080814f470007488004080fbf300093080c808019a30df400812001d240011a0800aab007a9c80060c3080002208058c100129c801e080186701650080a80df8900048283ce001921d879400c2,
  0xa657800fc08002a1072f6081d008014990023c08012086c31f000124802820b614016a7667d8022e3e12d400c6084793b0000508094080c51d000768805408004ff146640809e08268c1000064814a080031d00505080b2025194000c0800d8503f714801408001bb210304800a080163900106880b608aa04000a0810d21000558801e01e48c003c08000e308001750b41d500440326a4003a341538019a37a704020e080011500d698813208016b5090ccc8002080036d007150800a08000ad080013d065f350032082ce8d00068880d03f469801b2082c70d0002b480a808019fd003b54800a0800b6f002250803c029d48001a74aa0c00c008069e300058c801628aa48012e12c3c4002e08002ab15bb20802608762fb00007c80ca080e101000f008002352c0400067ee3b000480803a31011c608030080028d44a40080040800277025188809233bdbc030613ef28017e08005a74761cc81b8,
  0x68f9403fe0bb22802561e0e1c00060800aa95b21508048080002b080008b05f281003c08000c108000c519cff90044084b8000100f486000140802417011948801005d318004406a55000180b56a000760801bbf024d74802c080762d000c5c805808002a1077334800808008cb0217dc8004080a04f00159c804408006b9080074b0033bd007609e160003eb3ea54000609578800160ed7ec003c080550700146480260800d3d004198801008008f503d668804a095321b00002c801024c30c00ce0800e5d010c48808a36b6e403a20203e0001803e330004627d3bc010a0aa33001080800355b162c0807e0802b4b00d1e4801e08032d1000d88803408009f50ddd6080840800e8721175880420820c2f0002f4800c0809bdd00029480662800b00042080011500e7e480fc0817ffb001b6c80120c86d00060019ad0001208114eb00032480500801d6901604c8066080021d006d4080f4,
  0x800b1549eaa48042bcd510002c08001f708003590086c9000402d6f000480811ba5000720800810f210001c081e3b9000078804e085a8c30000e4807e0831241000300802408017cb0016f88066734274002a080047f0e9ec88086084d4dd00004480160812725001860804a08094a500767c80223844f800200806085001ce88022082299700033c80c80800557049b7c8120080060700842c804807d1ec001e02024800b408010a500130080587bcd50011608b36c03fc21c8fc0012b81a08006a0800dc7105b7c80240c61ec001808000c5080036d011e75000e02bb2000282d39f0003e7b2dac002208002e3d16a90c00e0808b130002a480340800025c97c8c808a080074b0e4348800e0800a13002cd48016080038b2de3108086080050301f97c8004080df370011ac8078030c0c002440593c0014ab17bc005e02e98000842af31800f808035b700c36880f00402f80172,
  0x801931109df4806c0800727003174804a0222b0033a24561c013a08000c703c548806030d2e80138080159721fa28805208001b10800251050f4d010208002d7010890823008001a513d090803408004b14ad348801a1b51ac004644c6b800725c793c00440819f2500089c8066075dd00004080085d03dc38805a080253d004b54803808d064000624fba80040080062f015b8880801d2be802be08002579b0f2c83340f5cac00140819397000a84806c78e55400240814d7100083c80400810bbb00285c806e0800593180b90801e086ba9b0001dc80820800445034c50801e0801525001e6c80061b715800a2080457d00146480180807db70052a4808608006cd00546881c607ab8c007408085db001024800a080017b05f580800e6326840016088351b0000488062376c64003a887700006804271000061d194c06900f14b40016080055d0034c8801a08053ef009d4c8028,
  0xee2cc023a188c2800aa43616c0010082ce0100006c81be080e03500057883e808006790027d881ce6390b400260827fe300064080040fb208001403e810003a0e06ac00260813927003c508012080ef9b00047c801007a9c40018080029564410c802004a6b4000a08000e5022d58800805b1d8003c0832ee100008080ae132ee4001c0802e2500279c802608003fd007ca0804808042c50036b0805e81698400d21bc3f0003893094000e4064cd800045e8ed00092029c2402940800443168c34858e081a47f000de880a2843c8c00340802f450016ec80060cd050000c248d78003c681cc000140c8ae8002a0ef8cc00040800223281c0480062042d000060803a5b003f84803c1a4c6c000e080035f00d33080420801bd70214e480040800bcf00213c801a0801949016490802801e780006e08019c700242c8034,
  0x47bbd00024089e465000038805408002a505c50080420618c4007e08000b505698081f85e7ed00330080079d005710801008021c10028508018080177b00462080b008049b5012e80805a034db4002a080017f01739880a00303a8004e02781c0084b054f4004e08000c718b02880f208020c3021b6c80940805d1900f8ac80ae6a2db000260801d35042124801c68e854007215fca80012080009708000c13776c5000608016090c13f8804a01a9cc002e76204800360800ec3005afc8024080058f0036fc80383537bc010e0ad2e8000a0800905019a1c807405cef400c008001e702c0bc82a6080ecc30005008018030af000100820f4d000690800e01981400642d9bf40062394918001005206800029114dc005a0800335b0a1308016080014b44d5ac8012080150b033720802c08795d9000068800407fc80000c0800c83462cd88072080022303e6c4c054,
  0x2b0f74001e09ee50000c080019901d6588062084dcb100034c803a08006854c4a00802a02688c00c6080008b0299a0803c08001d323df48844c080230300181080349632b8001e39288c000808000710800097107d7d00040800469013104805601cd68001c113a30004a0800d0f1b53a4829a080328d00ef088270195748007e080d3690009d4804208002a1016f48801c0893d00062080751f00f8d4803004c9ac003c0807ebb00209c80160803455065b08802a0808b2100e8ec800c09542a1000024801807863c002408001df1ce8c48006080005302f5088198024f4800c2435ba400a0080017f5d0fb482e208011ef00c4e0800c0895057000108800642e7b4002a0805461001ba88002080244d00146c804e08002694a76f8809a03e5d4002c080023300fbb48036080bb61001730804c080b28b005ec8810e08003f1006dd48042b42ec80012c2f3c4001413860400340a30a400da,
  0x141ec400420800065b86c08805c2cc060003c08005d1005d38804c0802e5704d430800e080020b08004b100a96500343553ec005001d2dc0024080438b005b7c811a096759f00001082ce12e544011c084515d00003484020800e1d012fe88012ab55ac000c0809ab7008174801638343000240800f53011598801e0801951002b4480a408002b316ab9c8046081a2af000fd8801e80edc400420804723000ee880320801e07115024807008149590000b4800e0803d8500a478807c08003b9005b80802a08003d10c2fc480360809343002f408036082fb6300057c806e08005db0ff328809a02304c002008161d7002fcc802208202c10000c0808408009ad7b9eb880120c8de4003c033a74000608043a503e010815809fb6000160800d1f001be4803c05157c0008082358500050c805a0800815005998811408944bd000070801008096a100f0f0807a46d24c002e084d20007e0807cf7015c9c8060080264b01e3fc800c,
  0x67444000963fe29c003608016d90017a88030080181d188b58802e08007d303b544802a0805fc50009d880c00801993017ce880060801d5d001d1c800208000a30552f880cc41aad0003c02c318001e08029d70bfc44802430f5fc001c080121d016aac806608005f371ee908086cd212401448eae8400c433fc9c017008006bb17eacc801053c28c007a08051d3022ba0810c07bfa8030e0800a3d00e1dc801851983c00c4080025144f3048002084650004e1ba184000414613c005a02dbe8001e08019c7015d2c806005cf9400121a1e58006e08046d3002944808e080002b51ae0085229a719c000e0803821002360801e080436900b7bc800a01d610000e03d864006c080071303f6ec80ac7924ec00320297e000580805047000690803c045768000e080037708004c10083e5001e080038b00ce208046080031d11846480060802fa50154c88036,
  0x265c10001c8d2f58000c01b0c00080085776300004080300801f1b00cb2080d60800b47ab81cc802c080080f00c86c80220800d4f00af988170081df77000118800a4ff43400cc08019ed0013a4802c17873c00520b71b0007a28faec0076080029305811080a408bc45b00006880f00800199a2c1e881780800fd30ecce880d208010790473c48066047cb800a20800ed1010a1c802c080341b0024948042080a05b004dd880be102dbc0032643f88000a0b355c002c086dac00f60807621002b308210081b6a30003b0818c08003290800481004b690028867a080068080010f050018802e080001d08004070985a50084538554002a08000830276c080a808001b103d3b080de08044a10005c4829a081b487000900802a0801741002cc4801e080003b08000591c60b10018081ad17000cc0804a15fb3c003c158abc0006709d6800120803afd000e54806440d37c00960b8ad0002a097e2e500000c81be,
  0xcade9c02281f984c026808045f500248480aa08000df0196108036036604000c116a74000a0d9e4800560800a9306e26c80460b18a000c2080b657000b9c800401db74000c085e63100003c8086d0445000060f116c00040a3986f00000c80127c9488000808025f909b6188028080f80b001c98806808001af0180f880ee06fcb4027e0813bc10011308160080006d080015b08109100c80802fed00e960806c0a32c8000a0a58ac01440800773004cec80140852aff0002248022080037359d78080200800035078dc0805e08001cd038b74801e080116900355880066e5dac004841fd2403620814fe70023d880180800823016928801c080000b2e248080620a871c0036083e1af000350801c080007102ed88804457a9d000720c4fe400a6080118d276de0812e0800e954e32fc82da080021d034ad0804a080187d01d33c804608145d9000450803808009072312c080160800cf700330c8002,
  0x185e64002a0800259021d40800a082d17f0004ec803008000c723c2a4805a52fe48002a080011b0c015c80680812c130025ac801e16c3d800120810b550000f4804608b3b930000188024080004714fc40803208214970008ec806a08003475e9758801208000ad0193bc813e084319f000078800e04f06c00580a5b78500000c806c0a57bc02b408028bd00077c83666c097000523100d4002c4f972400a639e778002c06e8d001a40800af10fc11880d80800665ae2a3880280800133019f988006080078d089cc4802601d5900018082d41b00026080e40815493000ed8803001acc8002e0800cb900857480180b29740084080037332c2ec80440804d830004cc8016080ec290000f08030080762d003e10804275dfbc003008012370011348060080834d00165c803c142f5c00183e0ebc001e08d3a80024082daf300060080a208091c90014dc807809bf6401b0080032b00f4448044,
  0x801e2f027ee8802635d3d40084080230902eb1c800a1761f000f8020d80002a0449e4003608002a10058408094043ae8003e08006fb566ad48012200000751d4c880640800907050df0802002f87000040cf7c8001808005b34582f8800601efe400743a0924004e0715d8006a08003a10642b4801808436df00024c85a60800107035f888024840510025e08000ad08000fb093955000c03108c0042297af800560804789009b0c80600512fc00040800b6524945c800e08052450003b88018080051b02e8e8801e0ca51b7000004804e08015372207e080de05164c0060163f04002a080055d1e8b10800a080405d02b9bc80080802d3b0007b4800c08017cb04568c800c08018df1c4a7480160815b0b0009f0802c1aa2680294080f043001570810808003b9100e4080acc72c18001a0800071080013d02d49d00820803ee1002670803208005d15e310c81d49fc4c4025203e48000f6,
  0x8004eb057bf48006082c09b00019880240800a1f130b00805a0800481353acc802001fb74005253bc08000e0a4b0400be08000ad024a5080840805a4d00d63880540803af30004e08068080c313002150803c0803ba70017d885b001b5b8001208257f500009c800808085a900148c80121e5c60006408012410022688042b7444c007e0309a8001e0e0664002c0808df700097c801e635008001c034290002a084f37900023480080238dc001008002c512fc6c807e080143301143080d2083a11b00015c801a286bf8006c84f1a00016c0f9cc00c6080010101c9c8806635424c00f20804307001e68808212cf84003e10cdc80022183ec4007a080007f0a0780803082606000a603ff3c0080060434003408010e7064c14801e0800a630059d085a6080277700e13c80b6a07fc8004c08000a308003010b6e21000208001851c74ec80180803ffd01fa0c806a,
  0x8569bf00014c81782102dc000c20a8c4006682f2d8000e28357400360755c006780801675001fd081240802ae300a938800c0800607070f50802603f0d4000a080038f0285f0803e02dbbc0012080009d08004a901f271003408003f129f028800608001250872c480480f5eec006c080047f022a04800208007e101b170801c0ffe28001408002c578607080160806b8900030c803057ab5401c4046c94001ed76720008208004bd003354811c025f3c0072032bc00174080017f1ffbf880ac0f24000006080bfe1006aec810e0802149003b2880b008109670013e882a6089af40156b24380003a100002927330c80b608000ad026fe0802e080013d02b764800c0866f400600800b1b015b7c802a08001a31e28c88018080b65f0006a8804a01f7e4001008002871d8e6c800e080242900650880be0800fd900609c814c08040f7010504801608008bd069888802a0802267036f0c8018,
  0x8c44a700001c80046f990c001a080138b001840800a04209c000c01d0c4004a08002f500b9808100080224f06798080480800da300aa10800624b04c0014080d0c1000614802a03e878008a093b1402ca0800083080029507004100121c7a8c00220779b8001206c48c000c47cd3c00360815a21000ab0803e4060b40016080047f243fa8805a046fec00320800c6d001e108030065b30002283a8dc007e086d30003008021130023d083600800f47002cd080620a1408b0000148076612180000e054afc003a08003f50069f0808642641c0148025fd401c408034e10420948166080157d00db00804e08001b102934c803e31169800647ef4e0006008150f7000ea0808c080025100c458800c0841d1d0000508028080023b4de0e08014096ed8001208008c32437c480168223780080384a48014e14da2c002a0881fd7000048806e,
  0xd1eec0000c1e6b580048022d8800025349d400580800a994c305c800808003cb00e9d4801812e89c0028080189b001b54808a030cc0007a07569403ca08004e11fe4c8802c03dba000840800f0d489068802a083a8890001b480301b920c00460809f43009b28801208002e7005304807e08242ef000498841608028df01c35480460800095080011501af410072070a7c000e088dc00040656f40002605fcbc00dc1a9514001401a11c006c08111c0052080010704e7c8803e06736c002a5f1b480040d35ac80014080148d31bb20800a08064850080f4801e52acd000b40804f9100dfc8805008049e1003398805a080095500316480fa6830a0010803b5500186033b640566601978005a231f440022bc7fc0002a075864002609c3e0000c1cb44800488b41e8000a0868ef90001bc8074,
  0x8008dd024cf080ec0802875010aa88052211704002a0800a7f63c4e0801416c13800340699300044081f8ef0000e8802a0968f2b00002c840c28f26c013a08052c701df68804008035bd000588801439a4c0000c0289d80066517eac003c47ebbc007606f018005408000e908004d5017fd1004408053ab007ce8801ed5e81c004808005d10247dc80b4081c58b000c2c804e080017b12a3a881a40afb7000060870a63000044800c08006170076ac80460800283006900800c74af78007408038cf006a008028080024b032f1080486994200066082f8d300009c808408011c300600c8054080095902964c81380800935076c8c81ec0804aef000e648116080023324eb90801c0f3fa800180808951008ec880a202103c0008080155f012fbc80588ceca400aa080008308001d3038db102108e0e1000960823f3f000a2480a0a8257400600d6cd4002608163f70000f8803c1ecbe00010,
  0x80021d4606c880923272d4003c0883c3f000094808401c9e4000a08001af00fa50804e904e3c000e8de738001c0803a03018060841008007370bcc0081660817bbd0003548036080ba7d002748806c08022390c63908030307a700036080007107f26c806e080134f0b8aa8802a09179df00001c802e083f46900043881267e0dd4001808579f7000054809652d7f000740808f2d005588801e089abcb0000348012080016f0800305019fb90006080d7150080a480060b14f0003635fa44004808013bb002fbc802204b51001aa080004314bf2c8008086e7f50000348016d3af400050080045505366082f8080042d01581081568d3954025a1553f0000a099bd2b00000c803602bbf00032080047f03aa2c803658918000060bf3b4001831948c00840800fad0056e480184c5154007cc6db240080081e13700143c8022080085300a770803204bcdc003c08003f1124e1c81a2,
  0x9b90fd0000188380080402100045880106f32b800cc07d97000443907e8000ca0a830001e13ce0400d8080076d00314c802263eb80000808095090102b0803a03bb8c003c0812b8100012c80120800f59013da0803e082f9a100035c805a87d75002b206a69403482df53c00ac529a94002a080044505b2f080121424c40006080906d00036080b0080074f00260080900800b5108b820801e080621d00046480f616bb48002e436674000c041f7c005608002390211288028509e3800840800119397ec0800c082fb730009a88140081a6050003b8802e080092f046c8c809c0810be5002acc81040819dc0532195468001808005d5010ae880146da6300040020b5000aa080103d02752c80100800f4f0012b4807a0778580018080085f3232188022080017b110304800208088eb004c90801808008db0c20c0803c01bcb8014e0a104c0072,
  0x80156b15fdf0800a88e09c000e08014b1130fa0800602c56c002e0807a0500a5a880242ff49000320802be7000514801ea66d5000040800577078318803c080016f0d16d0801a080064d3fb024801e0800dbd006d6080180800b990019908078080009701dfc080720418dc00d686eef0075807540001de08009eb888c54800c590f1c00021642d80046053784009c0800dab3a0c14801808008510090b4800613e04800140c76000012080609d002e3480280800a6f007bb480508d90ac0024081a5f70007b480281bc0b4002409c8c400200800517455e3c804208416150000e88048081f1bf00075880403726d80026080046300d90c807e0800757062810801e0805d1900619c80700800a7f001914841c01d8dc000a08000890ba8b880ba645cb4000c0801db702f1fc800e4e29e00030080002f0800061343a81006c080128f0205a88016af9b6c009cc7cf8c001e,
  0xd33f5c001e080d2fb00015080605b0410006e080153d0bd7b4808804beac003c0805c470076ec80cc08050a10003cc80061c372800140213a00058080107300ad10818c0801fbb0012a880140800aab1d6b1080700800641039b7083c058575001580800557011ce08072a7d2840082081396f0002b8800e08000ef03d2ec80781cd0e400d80a5904006a09a098008c45d190006a080166d0032648002434cf8000c1c48600040488ca0003209ccc3300001c802ab569b8003a0280ec002038a2fc00b4081484f0003ac803a0807bd3004a58802a0800151080022305175d00209979ac007601c098020008003e515cec88046080253d039e1c81fe080055119cf5080128bcbe400b6080227f037940805208016ed05304c80eca3198402b002696401082b45a400d20809f3700507080200804bdf006fb0807808000ef080065501570100040c5f880014,
  0x130380002a8d27fc007a0884c8b0000b881807768b803b2080035b0969cc80426de750012e06dafc01c232533000123299840052b514d800261608dc00a008001cf1023cc8036080184d00a6b080141000049211a78807604cb54007e60ea60001e08111a30012b480f0080033708beb4802008011a109be248004080018d1fa0dc800e17f720009a080707500d9a4803e08003f103bcf0805e0801625005b748002080008908000e3045dd1000a02eb6c00bc060e5400341296840014080120d0017d482440c489c001e043e90013458907802dc08000a3022ab0822e08e77db00001c8132ac50500006080038b4e104c8046080048b00f7f880080802c9f000f5880780fd8e80060055508000a08002a503bf1c80540b58e4003c08a0ae9000084801a2d8ef0001c0803f3b008c88800c83a12000060c66240068080075708007b5002915001c,
  0x8004bd0098cc800a8763f00050066190004e0985e6f00001c808408be3b5000094814a01e1780028080181d000a68804a0800089087c048046080120d00cf4881941a50a0000c4c7d8800fa099af21000024807e080003514d8b880fc0800683005d608008081082f0005508054080438b000b38800a0808867000984809e15ff58000a0f56ac01023c9d8000cc080153d143a78804a0d5a040042080044301ce7080420801bbf00184c8022211a58000e082eead00070480600c9b8c009608008591c280080540753e80478022f98003e532f0c001e080d5130005b0801c081eab50000a8828a0836bb1000434802e084024d00004880cc2230b0001a080044903f1f4802a08001bb083e2880642efc200026080042704480c801e0825105000098803c0806661013760801608030a30049d4803e0b33845000008801208979e7000104805a08018b9069be080ea0619e400460800eef01e0c08060,
  0x430ec000808015c12ae284803c080028d006374801612e43000446f9b18001e080032b081344808a0fd838009a01c6a400964432f80066080009708000d302fa55001201cab8004454af60018a08001bb08001c1058d1d00920c4a1801180800089080009732d4f9008c0814035000be08034085bc9f000048801a08033b9002c8480060800ac1004bb881020811923000344806a0808df70029a0803206e68400720800a6303b4c88028080109d0036788048089fb80024080002f08001190e8ad104d01b19900034116658002627e954001002ed94005468bca4001e08002811ea8d880240801159002370800c077e98004808022db014e088038081ab430010d882be0833535000154801c080175d000aa48002083b9d100014080541c38c8001089fb98002a08008bd0029648026262f78001601f58400660292e0004a0800aed006f4c80fc080d2170063ec800a080002b0675c0800e,
  0x2ff8c8001401f36000d0080064744b9808050230860002e080058102daec80080973640138080074b0072bc80300a9ab4001c080009d0182f4812208000fb08004eb00e1c902509aeee800ec086c43d0000d08010133d70000e0806b41000a04800437317c002a08003f1007398800e08011fb020c14805a1893f8002e08037ab0352448108080617900428480060581d001f86139e0006808000e90b7cd0808a19ea24000c08020e30026ec80a808004e14971f480520800493005e5080f00c9ff000020812dcf0027448054284834003c08007ed1afb648028082156f0011dc802c05d1f400280820dbf0008648012080195100537081100a2015d0000108498242080001e1bee9c0052080009d0f10e08014cf2c68005a792cdc001cba9f840038d967d40006080006704c310800408000c501603880185706a800ec06c1000046082293d0002f48378,
  0x800097080037107280500ea089ffe90000a880ce24aa44021408019150b520c80501850240004a6af94008608004c725784080246d3a4800a008004ff005178818e080393d00049481aa08254d7000088802a0801b05027ca480360c9278004c03705000080805053002920800602c7c4000408000fb11517c803e13ca9000160800083080041b033e950008080285100062c826a67bdc0001608011ab3fd644804a0804205003e008072082eac002208019c70be248800c08003f5008c4080180808ee7006150804a152abc001c08005650073148030032e8c000207de6000d00800ad90165c08660831300002c08e5c8001e633994001c0805ddd00decc800c08016f7000f5480320800dff27b0a880180800493006a58808228b53401aa08000e9018ff080b40803cc700715880080800a7f05d0c880100800577004ff8808c08002a500d180809a0804ed101a7cc803203ec4800600808ddf0110188070,
  0x264d90002e08003770092c480140802485018e2480f60800a9f10d260819e02f7d400ca0800167080079f00cf310062080107b000dcc8028099f207000024801a080aed10087e8822c080180700159080320803659034ef48028080067902dfb481d608051a7013c90804e0800e750031348046080387100d0c88060349f0800d208005c9267a2c800802653c00640812d61000e1c810230e50800300801a89000978803c08001330131708032027004002a08099cd0001b8817e19185c00144e786401c80aeadc01c6788dd800120800373168a8c80a8082a6830001ec805081968c001610000fb067f98802a080040901023c800c0800577013584809e082249b0008b0801e43438c000c0280540108080419303a3fc80ea080ff2f000608813c080588d00864080b0023c600030080006d0653808010026fa000a41ffa08008849480800720802c3506053480120800269009600800cb45dd8016e,
  0x80038b0f267080c20808ab3000544801e0800e2f0058d080280226e000440b136800b24c190400204a323400700af89c0008080010105599481f66d5048003808019cf014ca8800a08145c00c20851ec50000b081960800043573c6c805c0215240070525624000e285a70003408000a301c81880200813f270020c88010080096b002928800c64c710000e09f8cc006c0481cc01060801fb5005c7081623c870c026406686400bc0f0d9400c0044714001ecf535000120802113026224800a080010f0198d8803c080026b02d660837e08039230006fc80f806f3ec00160800e7100bf2880240800959007380802c033f8800429cf364002e01a62800440801091072f40802808000df09d650803e0803071000694805a1171c0003c091b5bf000038805e0801ead01d2bc807e089b3a100009081ac08051a301dbe880640800c73091e308050,
  0xf1824002606f610000c0808c390042b880220a4e1400ce02dd480070080009d08000d3024c1900262d7a44001c080317301053c82d625363801c801c9f8001406e2d0005808c1c000200803f3d02120080ca08066d100dd4c803e2e4b10001847b4c0002408080d7000688807831afa800100800c0b0241088018091d229000048811c5b300000d609c7bc00449a4ee4000a080107322a538800c08009a36baf60808c26a3f80084128080009c08034ff016af880400801ec70050b880aa080e6e9000f9480c40a4844004aa9590802b20817a3b00027482e0080161522509c8014080074b0109dc80180892fe1000044802e080006d0ecb80803c0800c5b3ba3a8805403ae6000140801f7b0048e88024080061f028550801e080d2830004c480040888139000114801208980800243c8040005408002ab2ce2a8815e61e6ec001e0d35a00238,
  0x8072170071048012080229d008958800c0ed2d0000c080146f00c138801e080f04300171c8036080305500d9508002080040f004a24803a01efd8000c08016071e23a08032080079f045fec8052122b08007a080cee300041c804e01ba180034044220018c080010708004cd01e259006c0819c5500009080140807e9b0078688054080012500e6608066b9452c010808013eb0020cc8016058188003e0800ae54b21148076081192f00375080f2060f4400dc2b371c0062080013303a75080344551180476080062f07b3ec803a04d4a80024816fc00020071c00000c3c31180060210fb80064080047f0052e0803ca635a8002a76d4b40072080083f0a7b50808010265000de01b4e4038a639520001c0800eef396df8801e08059d1000d8c8002024ba8001c0800595005f1080020ef72c0030144a34003699302000700800139043c808042,
  0x8007550032dc801e100000d080001118a74100360c7854000601e078001428aaa000ca0801297008ae4800cbb70dc002420324400322d89a8000a0b14a4002ccca7b40060080030501165c801c08017f300c3e4804208006fb11d7e0804e0802abb093bc48096076d2803e6080011b059e0c802201bd68001210a9f400060591a8000c08029d7013740802a7404fc0042080002f11c32880c006709803480bac48004e081851b001c14802401b834004496da9c00a0080036d005094801e10719000021e844c007e08013571c0bb08030d06d900006177704003a919110005a081a8a300018c80206480dc001c0800be9003d8c80740800d0f00e51c802408acb4f00001c809a0309000020080004308000590d034101f256849c018603bb9000c4861798023008002d7006b18836047252800462ec8240018,
  0x320838001a081495f0005b4802a08003370f5a408042154054002408003b300691c800608080a5000488801c01e090004208000e30163448056206480019c080011b07c9c8810408008510095c080960f9d540030122adc0022080191510d070800e52dfec0064084510100024c802c08039cd0019fc804ea767c80030080013d033d28805e277d94006208008f5006658805a02a3dc0274680b2c02a054b3ac004804b54c001a08e748002e025df4000e01bc20001601e7440050080004f0a247c803c711704002208006fd0aac28801408010c90010d0801e08003775e18dc802212ef70003676a4cc000208030fb041600830c080c83f000e088036472d8c00de080315d0224c081442591c803000830f800947e1710006e58abc4005475b774000a08002f504f728805408004cf0146d0800608000e502559c8024,
  0x801e8900f3b0811405bc8800400372180128898a48004602f91c00064c9320003e0232cc000c0800161057584805e059c7000ae071514001a080106907820080160274d4007a087eacf000020805808014e702dff0802608002cf014f9c80240534f4004c082589d00012c84880815740036081dba30000e880b2080002f080016734b24d0024096b4c00504af21c00d218fc98000c080c773001180803c0804f2d000cf880521a577c00120201c0002602e36c000a0e6160002a08000a7098634801e9f37b0002c2d7988004e08009a30154c48064080671f00966c80d40801aff001ebc81b608026f5005980808e08758a70000cc804218bfa0005c0a316b3000008806608009070063dc805e4c00200174081916b00070884da08013af05b9bc803e037dd800040800233065580801e06108c0066092838000208c742300004c8016,
  0xcfd2ec00a626eed8000208012df004bdc801c08007571f1cdc803608d78000240800685ccb088801e08010b12115e4802008003b30153ec805202fef800240cae300024080628d0003a88018080009d080018d044209001a0801f99007c7c804608030a3059148808a25b24c00a8083d09700012c80185b6bcc00120805c0b002be0802008005d50062e0802e0802221005e7480c00800a570e277c801207e3600002082544100050c80d013fac4001e13ac40000c08001d309d848801ab31cdc007008004a3009d44806e0803821000c08803c0427c000c624f9ec01560800fd342b19880461e9c5401d41343940326553e9800fa080c70d005c7c800808011fb007c1c8094106e54004408075eb01b1f48016913278004e2b2b340104654efc0052180000b26e62080260e1b3c0004081efcb000264803208376070001a8807e08014330600748004ae4c2c001a,
  0x124794001a08346670003e880400800a8b011ce880240800b8d007e9080e00804297027610801016ca100030080062f06b1f080fc0f4f38019e080add1009a8c848c0802e07003e7c82f0080006b080014b03749d00120800607002d40801012b8e0003808043e700dd90803403e0e8007408008270049608046092929300000c805c043634001e080095f3b5a60800c082f749000568801c080026b0800313006631004403c1880022080568902363480020416c0001815fe300004080085d005268800208010af00a5f48036183ad80016080230b00ec04805a01f6f800a86129a8001a080823f0073c480040803d9d056dfc80660802eeb0005a081520b8e7400f002156c028e080403f0187c08058080001f0f1950801208002dd015174807e080476f01a490802c032ab8021c01fe20034e0d3304001c0ec9ac00300850dd10000b4800c1fd6ac001208329ef0006908014450178002a,
  0x80033b19910080d00545a000060422f4000e0801cb50035388096141794000430000038cae54c03277d56000d0212a00004a08006f103680c80ee08000df08001c90392d1001a1e64ac000408105bb0028d480740bed5400180807eb9005a94808e21d320000608037df013e0c805c08010c9000ebc8048193b7c00280800b473f2a84812219efb805b210ac3c00f60223b800100800e6b001548804e080040f015954800c133d340006365f88004810cb48002a0747b4005608063c5000578801268c4bc002808001851bbf1c802a84f3f00018080b393003d8080900806b7501a0a08024236c2800120800c772a45e48026414da8003a080023901f35c809c081443b001d3480600800eb1003a5c801434aa940018ab091c00b8030e7c001a08010bb004b4080181cf8b0007e04efc400061328d8001e5873d40040,
  0x6aa45400ba0f775801bc08025cf001e30819801bc6000b60322c4001e08024d7036c3880600a4b8f7000008801831b158000c0294b000422b1984004046fb3c007e076890002608009c704750c80400800971004554801a16933000721c768c0016c036600074080122901cfe8814e4ddaa4030001baec000208286800600802ec1002468804008260050004f8806208007d31e6164800608038d70019a8802208039bb00348c804208000fb014ac0806008004495e7d008068060430000c1b6a4800781f5158002a08006cd055a84802e08046d5001ae8802007406800300800aed016f2880ae048fac0120080f077005f3c834c0854dbb000054803c94761c000808001a501495c801e0813c690000e0802e08029f3000714801a08333ad0004f08004080074b013a2882de02656c00103b625c0038080e449004a0c802e1732200050,
  0x716fdc004e3b37d8002a81618c0030087474005a02b020000c080328d012018802006d89800600609c800660cf4c4000602eaf000547e38d80012345cc400289d2f9c00020245f0006cc4f978009a083aa8700033c8162499680027208040a3001e1c80a802237c001e0837aed00007084e40800059056148801408002c5b0dd60800602b0ac0016d3b4f80060a35ac800020809cd90001cc800c7b499c00120800e7510f0b8801c080034700ae908042088b31b000024800e08000d302a7f0801626e224003210838000820bbb0c006e080074b001ea08030080099b0d7ec0802a0800c9d20024c800408003770a482c80380245cc005a08000e501e8c080ac08004bd1652b8800c0801777074b50801acf1a8400de08006a138906080a603774c0194080106903cfd481d8080082305394c803204967800ee,
  0x7a0fe0000a08018670e3154800c2a6c3c001e080132d2c48b88030080092b159fd880500801669000f0880040fdfb000080803637003020800a04662c006608001b108004a900c7810066034fd4015e0812bad0004a8807c075600003c0804a8901dd7880060804ab10109ec8092083313d0006688028080007f080059f050d49002608002efd24a14801e03de80002a0255bc001c15de2400540806e8900024c82300803b59000b0c814803143402000801d9509ece4804c0e936400b604e368004e47d43c016c08c073f0000548002066e20005e081325b000174805404f65c00320708580262080001f09b784803e080068505058880280960180006080682d0011948002d7de78006602a41c0018080083f03d5bc8016080013d08003ad01c6b100180371a00018080172312d2f0809808006110332c0818008012c10217c081c008005110d26c0822e58965c00b6135d88000a,
  0xd6056c000608003ad180f1880360882427000024803e03982000100801afb01ba80801408755470000288018080510700da0880360c968970000048070080663b002db4818608000a702e77083d408017cb24a1f8803408029470114c0801418525800280877719000138801a08003f10109e4800a2d930000fc029478008608de3c700002c8394080015108001df0a986d003c291fe4000e4097c00010083a8790001e0804808001a501335080260800e57014794802a08000a708002ef034b1100100887de7000090802c1924580016080293f00d92c80082436ac005a04eb98002417fe4000603f9c80000a0801105473d848038080035500e984800402517c00a8080da3f0006848002075820002408012af0a8818807c1073a000140800407093a288064080881b012450810808001bb018660806e080ae8b0056ec807e188de80726aa55c4002808a7ba500002480560a4740001264c084001e,
  0x1666f8003808061e101ed48800a0803aeb0008ac8054224db40008069c7c01fe097bb95000020810c0801a17000f7881d408111e500036080ec20bb980018060368000c080056519af0080041a2128001e08005c9013c4482904db5ac007677d1b000b6d9a6fc00280802c870027248096862f6800660800dd5063e648120080ca010002948008080057700a87c805e080035b0cf090803802408000180807c9300e030804e0802e250005b48018080f29300037481620a6e4000780849dab000310804c080120d001f98803c0701400024298e4801580830f7d0001d881f8049348037e0801e010008b481380802e370022ac805e08d25ad000030802c8845b8001c060360004e0982d4005c0d924c004609f240000c027198000c0c6ab00006083b5d900003c803c02e11c0030097c90500000c8066060ae000360ce0ac0030,
  0x802aeb0026f480122b0c80009208dec43000074808208247f3000378809c0803c0d011a608018080187d0ebad083bc0805585015c68804616a2d400e60807807018b20844801c4d000c6b8bdbc00200800119080023b0f72ed0028081842b0007bc8008080cfb3000694800c0800175019eec80160835a77000060805a080332b00606c8030023334006629b5c00020088a00d000100803c080001d08000a710a579003a19ca7c00260809e51002a58800c080667d000830801202768c003608bfc8d00002080540802a6500068880827aa324000c07fddc002601bd9005a608001a305654c80306c29840082023d600024080042500da5880960804b13009e7c823a80638801261be82c00060cdfe0003608004eb87fb1c800c035454000e0800049080025704b98100220808f9900581480bc03256400040802fa504ba74806014ed9400025aaf48000c0801525000d608012070fcc0052,
  0x8097a50007c0802808054df001e30808c08171bb001a08801c0db060008a0bba64003c022be4001814e5fc00742bccdc00240801b911ea324804201f130000c082245d000418802408235f90001308010080c9970081f080800801d41105110800a080127d001aac800803aad4008a019778000a080059f0ff2dc802008008f5196ff4801e041c08002a063cec003c0e88ac003417b0d4019a080017f118e80824008023ad00370080a008016af23e740805007ac60023a0800097219f1c801c080977f0004bc8104c925c402160c244000f60800c950c87dc802206a5f000060800e09005bec802c0800b110276c480640800c730f255c800257be60004c2e2318003008008bf006138802076d1f8001601efcc008416fefc00367071a80084080020b02c1008012025c14000e0277c0004608016c325f0d480200808cc500046c8028,
  0x8022e5002acc81203a4c0400ce1764e0008ea0cb84005a0546f0005008033cb0007d0809408032750059e8830e2cafc40004089f241000024800e08000bf08002410dbe79000c3867b0000a080008903be5c804a02aea801f8080df4b0010d882bc080003508000e35b45210014080c9cb0008c8800c09d8a000a23bd3a4003a080007f4bf168801808008f507ed08800e08001cd82c49c80420800137235a98802e100004960b634801802a8ac00120801145118d28805c48b5f0002408003d7021fe8802839c858003c0619e00126080062b0034d48006080001f490db880b615bd04029ecc8be00440080051b023d20800c0800ae5001988802408950ed000100807808030ef000d90802a1d250400040a0083f00000c80140c4aee7000004804201fd3800220800ce306456c800e08007cf220e8880aed5844c0078080107b1660e4801e07b6e00034091be6b00004880ae077874000e,
  0x1b7540046374c28009608001193414b4803801ab1c005408005ad0077fc80640800773001ee480560800751003e30802a32ad6c01ce0800d1f0848e080180820e150000708462081d839000794800a0825cfd00025880fc06d620000c080033501e94881a008088fd003688805208042f100089480061386d8003e0805ca700a06480162cc3d0003801e400005a1dca94000c0800ec300c56c801c08047dd03354c80428abd1800680f933800ac08010873e49f080a2080014b025cbc809208004c1014558805e09ff12300000c80262f846000040800251056a48800e081ed0f0010dc800a0a2f1800e00804fdb000c9880b408059e300128085467fd60c00d2080017f08001fd01cd51002e08cedad000024800c02c0c4004e02b2c000380407b00058080032b016fe080080800a3d0e33f080221184dc001e08004bd007590800ed97714005e08651910001f8804204dc7c009c,
  0x47c02802de080bcf300065c805208001a3a54908809203dc84005a080022d0595108022116db400b02cd18400c6080007112892081860800f310022fc8010080175d039b04801285b3f0003e08046c900038c801047a39c00e405ddec002a9dab98000ec96ed400a8291304002a0804a0f0010e8800a08030a90290dc80300805ffb0020ac801a09318c70000108028080b8b700126080a402093800d80800ab503ff3881cc08002e3362fd082a2081354d001de4803a08000fb01cf9880ae30a10402ca0848a9100004880b607448c001c08017d500f78c802008006d300f2448072410ea0001c0800bb9010bd8808008000bf080025108775900be085da630000b480720802149006af8801e08c007900002480360800aedb6046080020c2aec003407b48c0030080014b08006cd00c51d003008009550d46f4800607bdc8004208005e71dbe9c800e08001fd00b1888010080fbc3005898803e08004eb055ae4800c,
  0x35cf4001e0c4fb0000c0800f31100c9880140800985046e108238080229d003300820c21c9e8003a039774001e08038e3057288800e080157d00587c804208001c104b7a8813008006f754c408801211cc94002408150610004d4801816baa40026080f6df0007d0803408004d5d99938800c07533000080801d99094cc0801c08000e95ef7b88008080011b1091a8806608014450a8994808401f24400880804f3f00150c80ae080422300838883b60c9b09100000480fa080188500af38801a031a14002ad37c50002a081fc4f0001248024080320900ac348066080480b003458806c0801fbb00a15080be083dd3f00024c81dc08044d702ff0c802802a1bc00382873b4000408100330005f480aa03d3c0007608055270049a480303c9d44009008045310070a4800608011c32517788008071cf8000610ef9400240800823007094809a080065b03ae90803c08828590000d8805608726c01a2,
  0x80a3e500c368801e0804f6700a8048022081534d000228801408002696838c0800c08002e70ef158808a3b8ec4005208d0f000540800125038448800e08524210000f4800c04c04c00584ec78c00e60800e590035d881a208a58f500003c80961e151800300800e4b008b98805a0b4c0c00360803bcb04cb7880200a3d48003c039950004e0805e270060ac801203d09000180801297000d0080040804c1b0017b8800e47260c000c12c52c010808070a5001e34807004697401a4081f6270003848366080015108001671af7c1002a0c4bb40042080ca5b002e388002080017f05977c801e0b39480046080015d0249b480e0080025703c22c80064fe43000d0080014b08001f711223100140802717002138806a08031d503743480fe08001b710415880360801acf000b7480c00801d1b01945c821a087558003c080142130efa0805c0b0c680024080975100e56081380804c55026a108010084d47300003080d2,
  0x80375d00159c801208005a700645080500800fb303bab0803608000b308000e90327f500120926ead000040806a08019ab04b81c809c08000ad068f048054080298307293c802c86dcdc001008004fd06957c80320800b930072508048027a600030080952100bd4080360eb27c005a080038f01e0208042961afc077a019b3800f6080055d0180f4809a08004e1003468807a0800db7146cbc802208023f3011d3080061177d400422673c0001208006a3002b2c801a0370d80012080026b03dc6480283e945400380800b4700307c80160779e800200363b800d236edbc000a08002e71ab4a0800808020e3000cd0807609f75c0002080598900d66080460805e4900bff4805a0801af3012a20803e0802b33050f6c808a0800e3b6112f080400e28f00038c95c2001360803eb901e8ac86f20800935024a308028080011903be80803e0801c0902132c8022092940001a0803c1100ae7480042ae73c000e,
  0x800b574272b480080c156c3000004804c080481302de94802430aa34030e08005bf0242b080c422ca580146046e8c014e34f50002a8080007f08003f501fc9100181000e5701c280807003f1200012887ab400085dabec00460802ab90041a08044046388004c529d400062080136700100c803a0805e13014a7880ae0e331c001a08245830000c8803c0814b7900118080300800371004ea0800404066800200b6f1800a00801ab1000b888038080283f00246880b2080061f03f9fc8108084ad9b00005480602e503c00aa2ff1a001f00984c003d40cea88000408000472ebff0805c0975680018080a9d900065880427207f4000408053db001e84801808000ad02424c80200b6f6c00120800607017398803408047fb00762081e20c2b0c009408007db003624806e30c6b801e41289d00006049fd4002a242190010a026e840004,
  0x80a0f100092480b408956210000b4852a4d13380100027b88002a675b4c00140dc744008e08017d5051b40806205f53c000a08015290017e8803c08020290b8fb0800e0800e950993348046cd1c88003008089b9000d68808a5946240050080f8270003d48072347cb000401719300084975d3800f8083ce4b00045880820811c3f000c3c80f20803f59000eb080ea3cd70c0082080090701a9b88008051638012c080b2bd001e1082100804bcb016a308348080161b103100801e0a21d95000014800a0800a8b0375f0803608129dd002b7480300816e5b000114801e0801693000a088066acdfac0026068ed00058080007108003df03b6a10014081bdf10001b8803a0371c4007202226000320cd15c0030080a223001edc801606dd700084080c461002b388014080c72d001940800608135d700193c801c388a0400a4af0ad4000a080280700a4a081ca5c50e40028,
  0x80179f00dd00805808003f553caf0805a0808bff009e348080439714009cd62aac00ee0273780282084e5470001ec803612d0c8019203ee2c00a20828693000510815c2424a80068080351700191882388b4328002408010930109b0800c0800061080019104549900080ac554d000008800c0801025028a5080540805671006d18801803c778007808108f5000958807e08005ab0053b4803608000650800133207401000a088cbd500005480560e7140006008000710408808310080c59f0002a0803808010fd002530812c1293c8019c0804333018ae08008080131917381080120802cef000c648004080476f002514809c030ec40036159d80000c046a58000e081b46900010c801e08016ed02aaf0802208fff400b6203b6000180236f0004002e4700032123fac01aa0801d9f00240881728a996c00200384640040276054004a0802329023cc0800c031c18000a,
  0x80242903fb708224080124100539880180801fb5000ff8807c080b5bb0062a0800c08005c93938e88050b1d078000c0a6150002819128000260801b230012d480480800115692cbc80fa080ae8b004b90818c02d6d8001e0800e1739468c800e08040a30005c08076080031306c87c84bc95271c0050602224003a3767e800260cd2dc000c65723c000a0fcb7000a4080319f013fb8801208000bf080024b037665004e0ecba8003605284c001e023b60004661c31400ea1e8dc00042080392900419480260801dd701a15081d80860c950000c0808a01c98c001408002c5baf4fc80dc08084f10003548182028ef802260832d3d0004d481e208054a901f888806c08001c9029560809c424e580012080040905f644809601f058006c0863800004051408001ea8abcc00120808dd3001ff880080800b29716df8803c08007370027108046080042d011f948002,
  0x1e61e4027408038350029ac82180800649004364802208023f90029d080c008001bb0f5910800801e3e0000c811078008408096a10088c0802a3415f400280803841000c3c800808019150010ac806a19acb8000621beec009c093953700003c8062da2db000a6083ac9d00006c81203dadcc006208017f50037a0803002cf80002e035ea401e80805d790071bc806a08005932fe38081e6080019901b3fc8360080377f00bc7c8020080028100d99480340a1248900000c8024082bd87000234800e5f3e7800280816ab90022f88056021c7c0024083b07700016c80720802507001e40802a081b2a700134c8070080092f0c9c5480020800a6300230880300804fff014068805a1f880c00661ae868008808070c30090d8826610000432b00b4801e4d0ef0007c059dd8004a0804115009ecc800a08001af080021d010531001a0be214001e0800029104180808208004a901431c800208006d3002e188034,
  0x800be926a39480180803f670010848034080060701dc7c8066080056500295880a8080078d0079688392080c307002a4c80ee4a7948015e0800bcb002e3c801e04d1a0000aa5dcbc0078019f5c009e08005f30053208004020b38001808121210001f8800608002cf3859a480620808023002e48802abe2b2c001c069c54003eb94a70009a024594000c14f514005a08002950a6b308080080783d001ed080524ade7c013408003e501933c811414f5840028080083313d55c80680800b6fae9ab4826208007c300ea788158080128f000d78807008016cf005b98800e0817035000d6c800c03eb3400123b2ed0010630771c009009325b700000c81400812c8f001eac809a08007d3009750805c044bd8008ecf83c4001a08047b100ef9880540801597000f8080a0080033da6d340801e080690100105c8020b4ad8c00d839713c014a2a7d80002202a3cc0038,
  0x1b7080006a3aea40018080bd0d000edc800c080161900120c802a05f1300098080065b16ffa080c40828fed00016880620800dbd0255648004080b4f700023480480858c450001bc8054080f59500093c806808023c5003554806a0752d000480800083080018504db21001408002b30e3c3880300800c8300239880220d220401c811d2040032ad22a00070055140006e08047dd00044c80a00bd5c400080c4964b00000480549440a4004e2ccef0001e854b8401d80802e5b000cb48056054d18005a0b64dc00f0080e34d00010c81c2080023963dea080c0080064929e0a0801c080060d0673f88066080d9b50032dc81220800e7d016738805e01989c0068ae6bec002a2f2bc8001c0800095035c40802a0a4e5c003c26990400800829083000484800c2e8ca40058085423f0002c4804208006d30d04e8812221791c007608043ed0003a8808a0803ed7001c5c802c,
  0x801609004ad08042080026b02363480f60b0040009854f61000662b264c004c080025116dd0c808008471dd0000c4805a0e4e98002808002870081a880a20a8b4c0012080016f08001c101bb41018275b6fc01200215bc053808003df1dcfac805c08002dd08968480765f33e800181536480012254cac000e1f3198000a1ba41c003c03a65c00120800209008148806c0801159059f108018080003b08000a7872c41003008000df1b23a08066087fa4d000024800e59fc38003c08002cf15c880806618e69c004e081a6b3000e48801808002bd020d388076080013900bbbc80080806c91004d8c802208067ab023e6880321a3adc003002e324001608036af015c788042090ffc000610fea80074c358c00012d645b4022808031c30004c4805406032c03e24476600020080cf610003208016080e8750002f4805a0804c4b00f540800cad22180018,
  0x8000b50f66488002047404001840dccc013c29d354037a0804ac50042f883c0080385f059138801808004eb004b3880340bf130003c08015830080e8800208661e1000124801e7f8518008808c1aff000018801838c238002a0391bc000e0afbd4b000008802e0696fc0044085b4b10001dc800a03c1500080080229d0007d0808e080094304cb84801a0800359038d8080361c99dc002a0800761006dc080a806ad3000ee08029a700111c8096192828001808003473ee93880aa0823add001274800a15651000260856ad700002c8066021cf8011e08003b300e93481580801e2f0299fc8148048f54012008009f71da09c83061ecff000380800af1001b80801cc8050800140800d0116336080ca0881e3b0000b480aa4f1258004e4af47c0024084e3c1000194804c08000255a1a04802c022414002e080083f002b988032562ffc0016300b580024,
  0x34a70001a137f84008208088a50005e881080e713800ec1912100090080a153003e90801202065c005e091710008a8301b400bc54e0d400f4033da40456081a6e70001508014d04f78000a0803a5b010494808a26472000560800ae700178c802408009fd12f634803c1accfc000a08017090067e080180355b0001808000fb051fc080de0819fd300024c80500cf91c012a085a6df0001508092b0009c00460818e830004e08086cf95ec003c02950c000c2a37240096782f78039cb2efa002464354cc00a25411f0002a0800443004964800a08000d35e9038802402bb600072d7c8bc001208329a500004880420800cf70ed264804a0575c0001202308c0046080024109687080b6080b80f000b0c80640801d390007d48122081ec91000fe880c408b0a6b00003080140814d790035a880220a8e34001e,
  0x1e3258000c080069d00a500806629049c0038a339cc000c091b379000014801836e26c000602657000700820b4b000810801a184244000c080157f002684800a0800c2f12c4b0802c218e180018083c2ef00023880062460ac002e068c40003e049d840010080f66700024c805008033a1007b94805411363c0042044a8802a002b9a80028080fa3f00061880140802a4f089da08034c03dc8000c0bb6e0001a0801543065edc80cc199bec01b4080024b16899c84820801ad7008b1880060800047080008374221500b204ced8000e4beadc002a08011ef003068802e05e254000e0a50bc7000010800a080103d0e4ccc804a08000530623c88004100001fc3bca080620800b3f026854806c021a4c001608006a30081d8800c08016d3052380800c02c6b800180ee6f8003c081d633000540801e080092500a68c800e08019a3005b288070909198006c,
  0x816987000bc880460803c5302c60480182fe68c018608018c7029f108006080035519650c800208013c3000fa080640801c19003138805a080564d000bf480140810be5000104800c39296c0012080121d2ee500810c0c187801d0484e5800a01b53580008080a8a900ad98805408005bf004850801805d92000180832fa70000b08034080177b00526883920800de708e0c482f41bf95c000ad61a1800083f7738003a082068d000924801e06c408002c091425f000010806c08047fb000478808284d76400060816d170001c8801a3d92f400069fd238003a045edc003802720c004c0818ead0000b4805c034c540048478d0c001c05dcfc0030080090500c60c8078080124100e8bc803e08008ad5ac0a0804ec62b7c0262034800000c0803d21006d0880020953540010080025907416c801e0225d8007211055c064808018131c14cc807e,
  0x80017520dbc485c0039acc000a04cce000061c76f400200dcf9400240800fad011b648138080062b0e0e34801608002e305df9080025c0dd4002808006a100cccc814008005a700384481bc08040db000a0c802805694c00600437f400cc0801147092fdc803c1800007d2c87c80201e0d340018080094900c374802201c2900036a4619c00083c2684000c081abff0000a4800a09360fd000018801422df0000700833ac900036080060800dcd17eb0c806c08002f9063a5c80ae08025130530a084f4028ac80036080772d005ef4802e0800815009ab0801e2db7fc002a025560003804a5f000340800871086bc8803c0e41b000aabde2b4004e6d20200084080011b080022d0544e900180803599001f28809a080a3a500042c814407a6dc006ec7c250024608010a50317b4805e0800515006e888066335cac002c085cb1f0001fc801e080a09d0017d88018,
  0x80161928b65c804e4385d80046af90440038859514007e08003b30198a08076051ccc009808010f3027d048144080094f86ac5c83c4080189b00609c80423fc63000025792fc0064080215b00855c801808c49d50000548054c2d0b400140c8d7400700800a8b06aa048122080002b08000970ac30101a2520b9c00f0082093f0000cc8024080a2bb000ffc800e619e6800728ac0d4000c083f29300005c806402c10c00060830253000168800c0800cb500afb0805c080356f02def8807e0802b400840804d59000b3c8192d9bb3000064dd1cc01da05d050001c57b148002008a78800220800d0100eebc8054486d4401106ed88c003a08007eb002928800808021b30139e8802808002cf01df88805a0800ae754db0c80540802905005b5c801e07e6000068080293f047a10811208250a5000714804e0d40d0006c173088002c1482400046,
  0x2a0f0017a36ea9c00060804a450090f0802a8a81e400020844acb000458803008c1f690000288004257df0010e080468d00d1f4806e0b7c88015a08027af0707c483562aa1a801e62ec3f4011a063a480046082e44d00008480142c9fa40060081574900257c800c081958500166c801c08009710043ec8006548b380060085fbc3000078802c11633001902aabf000360801537009a148002080db310071c080640800f0d01a1a8801808070330074588060343cf80026c02b7c022808002dd029234807c8eeffc006c080166d02184c800601b15000020808f3f0026d4802808101c90007bc800225cd48005210392c00fe0800a63002798802e080c0b50013a48024080003d041d84802a08009d99431a080d408000a708002f906020900720f9e2c000cbfcc14000a083738700016880d408222d30005c0804c0801f1b0068e8817408009590d8cc0803e2f80240048,
  0x4a750000c08633800100821dbb000348805419d5b0000e0800fbb00108480066d5bf800061bb2dc01fe080016705e4c0816c0500b800500cebb80102080063d155ce4822e08007bb02e3d8800a080201d0025bc800c0811b130001bc80840811fa500195c80260fbd2800462348f40038168ee400900821d010008bc80060801079111a40805e04babc002a18c69000060d965c009008004a3003114804a0800761005330803602fcbc024002f7ac009601d728001608000c1014ab480666be6e000420800e4b0b288480060803e11030c90806c1f85b8002408010e7002a9081a0115eb004ce870814009c0800acf0017d4802a023c98001e029f0c001c08002330b93ac80260ec6d80070080036d08e87880721816ec003808081a701232c80581c653c0018080010d08efd4804208016eb0646b080b002f65000a0,
  0x8000f1020490803008004438a87f0802c0800c9111130880121aa02c005419e514004013aea400cc08038cf0185ac803245113000120803ad5003e6c8046d39c80003e1f17bc001e08235970000688010244128052849d0e80042080028d0170f48050080061700c8e4801c0c20f4000208001af164368804c0b45a0007aa37ef40024081485d0015c4802a024c70001e0bf75c00640801bef16a5bc81080801fb500bd6c807e8da2c000025bfe34009c2040c4000c08007270193848018681644001ebff80000183e7070005a0803f5902a14c805e28a2e0014608015c10010fc809a0820593000f6083f0080028710a040827e06dd84002e21541800380800d2d01a3d880341670700014080049d1e6538802409b77f3000020801617604c004e080ac5b000b28803c08228a9000720819210000a3092bbc803e0804067039ac08078,
  0x37ae98000c0fe610003008003f57055708014080033d79d2e8801c72e250006e0402a401ba080017b01122080ce1547a402ac08005fb1ae8dc803a08005ad005f28800208018491395f480100800c07001c2c807a100000d08000a355b4a1001c080010d0e03b880140809809001e80809a985c5c003e08029030008b08270db977001b0080010108001fd013511007005061000b60a9dcc0022080033d117c008042080036d03153c80380800757031d6c80040320ac0042092b80006e08006650cf404803a0806b9f0058b08006080068500222c807e647c880030080016704ad78802c53c4d0001608056330017f480443e6e8400287d9a8400260800049033c20849604128c00264bea68003c0805a3b003850803a080fc97000b04802003247c008e050ca0004490b1080100082fb4f0005e8824e4227940034cea0540066041b380066080016f04e4d48006,
  0x800e9504e140804c03cac800180803e29008e98804408002a5051010801e82dcbc002a08942000100800053080014b3951c1003e0213bc008a080003b08001852cb1910036216b2c00ba227270000408010870310c8802409f6000072080266508e1f4803042330c003e0fb0c000280877b99000090802408002f5083658801e0800eed02a4a483f015378c001408007cd3168ec801e0d3868002e0a895400420803481081ee88020092d6800340a4460006008000a708004c101da6101803589e0041458f6c800023d447400180803e57009c34803c03e67400460800035080006d0e3e810026080141b16a4dc8024081b9c500014c80420801ba70d41c88006b5d704003a0387a8003808019fd0069388012be91fc02e60eb608017c0804b07003590805e01a394001a0801d35092ba0801e032aec003a42d5900030080139f3754b080500800b7b0221508034,
  0x2173800240800fa306159080066a890c000208060e900134080340800859090d988078085152900004880723dd73c00fc03c5dc07ce1381b0003c08004bd02a79880140807121006d70807e6999c4002208154d30007b080240f95b80030098d1800441589200004024d68000e150cdc002a08015d7005fc8803008003e5038bd88004080199301020080262049dc001e1675d8000408012b5002e5080b03fc190001277c94400ea09de0450000088012090a89300001480181030f4001e0856cb9000038802e025e5400506e4a9c001e0802ce10061d080540591e801180822b6d0008b880360c4d04003e065450002a0800bf50078d482dc080017b08004bd0142cd020829826c0006080a2a90056b8800e0806a070041a4805408001394eb96c80a0080440b00045c812e08013071a8498827404ad60004808017b9004290805c319eb8000c,
  0x80569b011960804e66f8b4006402b5fc003e080baaf000880800c5a374800722c573c0034080061f0a5dd4801e08000df081ba0800c0829f9900046880260af8ac002254bf88002cb56ae0002808e81d7000030802a8f9f94000c01a424003c0566ac005a08008f900451880b4080da9f000b70833e0363040096089c4802f4c5c800002e08064db000c24801408002570800277014315003c1842f400a00811d25004794804a080005908001bb047a71000c0801a0500089880160800a851751648030255d8c0122080191b14aed8801e034d1400c60800dcd00ad8080103a54e0003814b130001c597ca8001809f53e3000018803c08001af1363508044080132d0248d8800a85866c005a080019900bf40804e0446f4009808038e30047cc8058080138b00147c802a0800161408b70802a08049b5003a448012238f980008525ae80022080843b000c9c8006,
  0x80180703815c807e083372b000208801c1f7c40000608006c5049adc800e080004f0bea988090087ceeb000098804802f308009413d640001e08016cf0903b4801a08001c10362f0807e03f6a4001e14c8a80004252e10000c080013308002f9049f9900080802af1000a188084121f60003a080020b14103c82460259e0000e0800e877244148012080035f004d20809c08d0e8001e0806227021cec8444080010f080011b0e473d01f6080015102b87880920dd90c001e080132700fef8800608013ed00278c8010097e3c00122d307800f2080e7df0002bc802208001f310632080eaaa9784001808000c50800259014c7d00060800a8b00dcb0800236b8fc001808054fd00061c80100805c7500adac801e97464000082955d00006081612300019480120ee600001c0aefd8005a0807885013a4c802608003fd05e0b880d202749c02a40b9d5405f00803e2301ab0c80240bdb8c002a,
  0x8005cb08bdec807e08002811d4a188028b74398003808011fb01326880d005ce98003c080006d168090801a0e436401901a6ff4004a08006a12b2548843e094f3c007608039dd001800803e0f596c00600800049080014b3a3e8d001e080011908001851a18c9003c0334f000d214305c0022080594d0042a8808a084dcbd00009c804e0336a80030051fa800ba08002f939093c809202828000340801597002448803c0800e1d088620806c0804d0f03dab8801208d5dc005c08019990082b4801c21eb2c003c08001071b834c80147e8d1400460609d8001408030d100b26080b408054550336b8805a0809f7700188c80820a7640049e080042704ade480360a459800360d008c0090084441f0002dc800c0d6494000e04848800280320b80020082126b0006b8801e03a5ac001808001f3024b7482bc080508300039c818008004b101d5d480320800ab50245008006,
  0x810f3f00050080b4080a3ff001108801e080314b021b7480160801951008d30801e0800161080033504f195002a392fa00222080c4a500954c80123482b80002071764002a1d1ca000301a6a80000c0802573009f58801c080006b080011b0e4931002c08039e501aee8809c0805aef0004608090080043f974d80806008002510193c080e80e205000060a7fdc003208006ad00458080dc08013190038e880f60e7c24006e0869ed500010082740808e730081a8806c268a4000bc0803635001b9882140801b55001c2081b6080031d0b2a1c801a080214f000e0080a0080101f1a4cc0800808000710537b0801e3eb564003c01d9bc001c08015490314ac801208001bb0424208006080048b05f79c809665f4180014043340005a08013df000db480a0039bdc000862440c001e0807fcf0004008030080cfcd0078a080785548d0001e04027c0004af4ba400080859c5f00004c8010080300d000ccc808c,
  0x80102101e91c80be2d66f0010a30cc64015a0800fbb4edd8881b20800c73003a4c80060802c59095d0880fc08068c5000ce0802808000c1066ff0801a076c4c00100800665002a9c80080829c7b000d6c806a0803b2d008bf88006081c2e5001044808a8b1aa8006208000ef0800481012c1500845468140120959aac028e023d50000a08145df00234c800e080114524cc20802e1e3924003c082268b00129c8014080137b02ca94805e080032908003cb005389000e08004e1002d4c809433c96c01080e540400e602a1d8005a39b62c009008003e501100c812408049e70006cc828a87f6b800160811fb300026480243217bc0020080a7c900367480540258ec000419019400a208003ad080085900555100c00800449014850808c46148801d20802e3900207c80d805ef2c00bc0802b8d00ac2480120803eb9000cf88036349d6c012a08005f3c8bed881040815515000160802e080063d0070a48002,
  0x8000ef030e1080420801e3d01faf4813ac4f178008a080c3010048c4806a08006790d6c5080140800bb9003128801002e1280024080000d213900806203c03400220a5b880024072990001801d28000069222e4008caad2fc00b40880ac00904fbdf4059408043570079cc8034d2270c007e03ab18000e544cac00a6080082981dce0809008069f7001440801a0802c9f02d464800abd6d68001408004ff003d70802e080f0770012cc80d240c9b000140a1b4770000088010080021d0899b880300808f53000a6880ae093564001e085f641000150817c08002ef05d058804852b7580042080bfe1001e14800a080044317caf0801487cd78001e082379b00010481921cdd98036424c2a00014080129701eb688052169f740042080061708008f9003091003e8e060c001c0805b9700785480240800a39ab2c1c800608002230387488018080433700f1988086,
  0x8006d30a385080240f05d8007234406c016008015b50a6794800801d6ec002a022960000608bac2b00001480220801d7d16fc5080300801087000ed080440802b270a4d0880641ddc60000c080d535001ae880fc086158b00015084107f2890001808002a50d67c0807e0a61ec000411c364000c080d973005424808a080038b085cb0800c044d18003208133bb000d34803c08d52c001c2049e4008407de7402300846c2d0001048108a16024006c075e0c00c646df98001e041974002238b90800060800107046adc802019348c001645f750000602630400262b1ea8004c0804c7900822080380800bb700131080d0081eb6b00009080b60800409053cb4800a0800d0f731c708140084047d00019083900268f00052b7cdec003c5b4ff401620809a5500057080a4080336b000968801c080076d0020d0805408008a501c6c8803c,
  0x8007db426990801803df8000300871915000120802408058ff000288809225ff24001e6bf998001c6d44c000c0179dc0029008003590984e081a80802f7d02877080b40802333002ef880360800af3382cbc805608018c7001850801e1da12400400800755105534811c080955f00194c812a3ebea80170297938001608020c50481d4801416736c002a9e4100001c080013300e538801208377d10002f48018096f0c00d20347d0005008024f7001870802a08026c90126dc8004080005316599c80243cd3440008b3920c00e403271c0364080139d001044802408009eb195864807476b9ac00120800b93a612a8800a0800067023754801a0e2f1000060801f4b0008d48036080045d17e1f8857c1c25e0007c080007108000e908e6f900485e57c8004e484e840006080055d4b9a50803c080007f06e448802408025cd035d308024080064701e7f8805a5dcf3c0002,
  0x8019970085988020081ae030000b8804e08005a7052454803a0803f8b026e9880b008016e503a7f881123198fc00140831ced0000ac80060800b570020e0807208009eb617624803408000c795a2f480900803bb701b57c80300813ddd000b3480841e0d7401201fee64043e0801a93191010800608020510007a4803208033f10081e0807608008ad13929c810208103ed0000f0812603a2540024bfa50400081e7e9400ea08016d30320d8800608013eb03ec0c8034a441ec00024e3a00004e080081501d9d481a208000b50920a080740800371102388800614729c0036080d04b0034c0807249bd7c006a08150a70011b8805008007550ffae8819eb5888c007209b5e8002a061dd4000a3b74e00018b71f5000320800eb7003f048024086206f00016c80220801813005f4080c29c7844003014cc7402640806809003cd4807e4af39800064b164c00286b63dc0006,
  0x97245c010a02b13800660a417c0078073094022208012bf093d8881aa134e4c00040804fcf0095dc8024080668900024c801208030cb006000800802bcf00046080006508000a31b222d001403505c001e03bb00005a080c03b00026c837e03d790001c0801f910832f880244b1410000c0800a3107ca8880620d1e640052130bf00014b2383800340b31c0001e067194005a05c0700192d5d524006e08009ad0e315081780800b150104a080c808046b10018b0800408000c102dc1880300800bcb4d11988044080016700e7e08004a9e3d8001a0800e5908aebc80e80804a87013c44807e03b388000601a0dc001a25a9680012019cc4004208011a500769080fa0804339007b3c81d0b5c7e4015a09c1e4f000018800e05867c003c080af7500533c81da0800af101166081186ed030008008001a54db75080580831511000600800c,
  0x800b890736c4805808005f30035c4801e2e78200048091470009c080010d08001150b49d9000e8d2efc0058bcb2fc00140815c190000d4804e08007eb02fff8803009f9cf900000880b808003055043d880380802a4f02f7b8800c0801229005f50805805b14001c4034558002808017a5068ad881081576f800f818000174bcb08806008093190006e88316173574020045dabc0004080119b02688c801408028ed01d9148006081541f00334080cc080024b00c308806049d888005e078da400141fe29c003008029750626d4801e080029303bfa880300426580016082b2b30000fc802a08037c9063228802c0809743000ad0800402362800e466a6200156088135500015c83120800b1bbd00f080240812f9b001968801a08054e900247c8004d2cc6c008c08000e9097114809608002b3006d7880960431a4000a36ae18002c081ab6f001e10801808009ef0447808046080073700f27c800c,
  0x16e17c00300277540094080062313ab748006c9ebf800140800ef905540080ea080010f32446c800a08120d7000fa8802c080085dc78d40803408006fbbfc028852408001f301f0908076c9d35c00200f7cc4001e0416180016045d8c002008414950001b4800a0b17f8003c080078b007d10800e08140110000ec804808000290c978480129c21a000b808000a70581d0803004af1000aa0800259009fec801c081551b0001bc803239da60003408000ef040c68811c08004c701088080ae08c76402f23fdbc000b62122f4006a099c0000a42ab4e8001c78b5800044083addd0001b8810c080078d010920801403bb18007c08002bd09cfc08030026ca0005c05c908024c0813d81000eb080dc08060bb0016f8833211da5400c408042cb001efc80385b10e4003c0b10bc004e081565b00053880e83bd288003008003d13bcf888056,
  0x4523c00340679440030803514000e08003df027340801e35d1ac001c07f6d400668dcf00001e080d54900014481c208004eb17eec0838a1a27c4007e080092f0231308008056320001008165b300030080060800b5d03c9e4800608007ed014028806e0800d03001c84800c3c329c004208003f100431080664ff09c000c086c28900002c801e0646f000c404f728011408003a10247e0806233433c0084080844f0030dc80240e6c6c001e0fd250003008002f96690b0807c08072d90023b8805c0ebc40003c080004904688880a8a4d2780006c320140054310714056e08006d32783b8806c0800b47014910806e08008690021d4800a08002d7414420802c080051700cfc880284fb0d8000e0285a4001808004a9019094801e13675000100802f51011f70801a08005bf006d34804642a5f0015c363a980242949d8c000c,
  0x1f0bac009a05bc800032b626c400229aca8805840709f000240801f1b01ede8810c080353b000ed08006080b3030002ac801a0802803002ad0800c08000ad0385e8800a9aa28c00c609cc48007208272990002f4802c080637f0004e4804602e410006e0800fa3005bc48022030f3000923b8f0c00041cf104003cdbd20c01140818cb9000504800e0ad60800b40801183040340806008001a5042380804c080cb9f000a388008080358100c718800c0800d3d02c6c0810c08068bd00937880ba080078b03fd14802c0800e2700803c800c08009fd00514c80b845bc0402be082a353000078803ea748b4005a178498019c0805363000d5080aa05bf6400fa398958000e1e9b5c01e608017e10babc0800603a0fc00c608013d514eeb8802808050fb00a27880240801723008cd08014046dd800ba1a31dc000c6fcaf4000a4191d80092,
  0x8000890a9df8809608009070074cc8004082e0010005948092080263b078cd0804002235000420801a6b00cef4803202b3b800360fad3c001c0ad784010e08361ed0000d8809205b36c011e0800407007db881140801795017ca080a4058e38010c080110501f50080e42696e800e003345800b2080017f08001d3009e95002ad905c000382998700052060fe400500ae7dc004c98919c0002096410003c08019a306ae28802a0828ca50002b480c608001c90565b880de080025f0092448196d6fc5000980ce900000a08008830259a480300800469461e74800208577800cc08226df0005b0811406ace8005a01d45c00c01acd8c025e080661d00d588804008c207700004880129005c4002077a8d400ca995fa0003c27e928007e08054490029048096071ac0002608009c7028f4c805208001a5010950800c45e5680002,
  0x39da000a00801df508a2a0805c1c59c8002e66af140006080040900990080140805c09000c68803a080003512f8948066057b28003608002090efea48056085cc090000808064485b3800ba0802d9d00ed6c80140802a890b377c8040081bd930005f4802c01b1b4003631394801360c08f400f21772780388023f5802fa08006f701ff2c802c05c61400061962200094080032b15d42880de080002b08000530950c5400808001a501c67c80400803d3300147c801e1053f000e43e9ec8000e0820dbb0000ac8012080349102ac08800614ec0c0070080307d007c748054081117300129c8038573f14000c080963d00635c8030080004908000a70986d50096080026b0067c0805a11c9fc01420691c800a227096c00860837ffd0003b883700802c230031988002080aceb004e3480121212b0000c6e52f800120807bfd0152ec80161215d80020039bf80210,
  0x97a93400300ebcbc002008004fd03e174804608051490007e0801474f498001608002a17940f480180800a3108b14c800e08005cf06a4808016b30d3c0026080c6cd0011488064080094f02a2408048186c90003008002830087908032080030502abcc803402aad4004443d434005a0800409050ff88010ca9de8000c08003fb00735080decc6dec006c08003fd0102fc8066080268100099081400990b000301123d0001c081a8e10000d8806620ae040018043c1400080942b1d00001c810c08000d30ed3b4800e1e28d8002e080475100542480120809199004878805408000ef0b4db080300408300036080115f0047dc80808856dc002a085eb002020816171002154806826a4c4002a0807589000308839c3969700114080033500c278802e0679bc002cb0a68c002e0804e3500142880320704a4003608002ab2f9728800a08008a5001e54801a,
  0x80110b4887e881003510d801c40996bf50000108174020ee8000a17841c001808003cb0070148150032a0c00126d21e0004803387000322cec1c005407d144008208001af00a80080b604df6c001e080010f06a01881da057b2c00280801ee304212c801208006850055b080780800f530087c0800202956c0090080060d00dd8c801ea4ab6004de6c1f440042080002574bda080fc041958001e60878400e408103c300012c805a2c3fd0000e424634009a08008271e5d60801ebf784c000c0800071043e5480126416b800862c1b5c002a79cda8002215945c007408384a10000a48004c5a0b4002003e4f400286194640002080031380bc00804208007cd00976c824612bc9000540813561000598834e2561ec012c0296e40186080a3310007a881080805d190161a8804608001f7080025901848d0030,
  0x1be6c002408f2315000044801c083e5ff0002dc8032066f8800ba03a2d4000406123c00140801dd7000afc80f68f4b08010603861c000ec3d6c000d008210f10002a08006080266f0006fc805401abd40014081852700037c808e0801aa70da92880b408029ed000840801495a008013e08009c700c614801c0803307006dec815608001c11704d880d21749fc002a08023ad0809408008080072703bdb08132150d94008406ea64001e0804a390003e880940800d0f01776080360434dc0048a4a93c02ba139eb00274479a78006608002953a1f7c80060f82b0005a084fba300018c80484acf0400303c719400320805d4f01ebf88036080016752e184803cb8a50c00280bec8c004808155f30004a4800e0d778800540802b55050f60800c080016108001f30977190004d21080035611bd74008a0800a7b0b4dc0801608000d30800101014ebd003e,
  0x801f9905c5a4808406cf0c00020825b0002e1088dc0038112f040018581bac00100841b7f0000fc8044080ef6300038c80240b1d6c00660906cfd000028803c05cf80006cb241b8004070720801fa08276b50003948052083def10002d08098083934f0005208046080a8970095ac800c0800151b98efc80562c9e30001204ba340052080485b00a2a881f408003710136a08160080e7df000de083300bae4000202e720000220800f0d01afc480560800577008b10808a0800f17026f2480720801675001988804e05c56c001c080110b000edc801e080222508191880b60800065034e04800c09919400300806421000f64806408196370000b4805a08000df393bb8809e080a2bb00859c804608008530800977001f2100020800f4700aab48054042e5c001c04110c00020803b5f0337888042090bcb300001480be0800e4b14836884ee550ad4001e1394e0002a30bfcc0018,
  0x804d2903e718808456a180004808000b508000d303f9f100d82d3540003203ab2c00060800a13001e7080129b2424001e080079f04edd0801e3009d4007608001b70145c8810285f38c016e7a5ea800140f70c000100809bcf002b20803e029474011e06679804e8cb1a58013c08000530c26a0803608001b7008574804e081500100013880080800455024d88801208000df0291ec801e0335f800363fd01c005a090c38000624f58c002e19602000320809715010b34800a080125302a6d880380817eb50004d8801e081230b0044fc823e02b6800014081b3e9001d9880460809b9f0004d4808a090f27300004880320813363000be4800a0f6e400006080492b00071480560800f071bd9488010080044f4bb1a8809808006fd003d7880e2062a54036c5d9984009e10e1a0009c08001e7080029300c48900460a54d4002cd9e094000a21009000ba,
  0x8b8d8000c44c46000500804c0d00118080127a70a400dc080f42500063c802001d704021619346800780fa04801de08020ef06f6fc801e108a500024080152b00286880480e29c8005a4df01c00307993ec000e0800815002df8808e08012230012b4805a08016c308c53880a4081116d00503080ea083a751000044816e08000c101ca80811a02e874002a02c918002e0821adb000144804208aec97000018804e08115c0008843794001c03eebc012c0a61efb00000c8006080003d080005304221100420800e210069b4813a21bfa801c2080120d03e2b483dc0800c5b0c8c04801e18d4a0006008008f5ba52e08018080033b0eb530803c080a231007d58807a0323b40010080e705000474803c08000ad08001e7040e0d007a0acf480060083784f0001488004140a90001a01d95400400448740014064b440058ae3abc00200835b0d000094802e,
  0x8015370b67208018a6acf000045a1d58006250ed6c0070080003d08001fd13377d001e080189b00d1e880b0cab9c8004808809bd0000c88174080020b00e450800a22e83400fc0a7241f00000c8018027e0400a20801c7300ab90802c019a4800b81bf5b8030604ec9c00cebfc30000f4080062b0039d88078080170901bd9881ca0801d4b0062d48016163338005030e5180048087260b000068800a0808105009804803c068544007208007c300b508805602aba400120380d80102c85c1c0072ccfd70009a46a3dc01100800e8700781483180e363c00280801d87003c9c801e080184d202e00800c084fe5f000108800e0804997000874800a070a280140241568009c08000ef016600806408005650067088054121d10000606bb74006052029c00140800eb76f16348016080b381002bb0801e08000c7148cec802411568c005a,
  0x84ae8b000168813873d658003808007db0291b8802e0800e1703c3b480c208010210ef6a8802a07e694003618b5a800222d44c40042080028d0678c08074085ffe30001b880a8a684b80004080325d003000804203f0e401380805da9002bd48030ccf4ec019e0800527d77570805080ed3000160800a570027cc803809ed040048080018db5670c801c01eb04006808047c30009dc81bc08948a700001c846e086604d00003880060b6104004047a3e400660808be1000210813a0813d93000acc805a102a28007e082556d0010b4803a08102290014b8800640ef3c002a0804a0f0063d880300348d80042cce94c0038080895100035c8022080187f02dba080060800bb900d1c48054080235105ce5c805603110000a00802e2d03e940803e231c140214133e8401e009025630000548272104a28003009fd34500000880103e6f28003808001c91640188054,
  0x98dc8003402118000320886dd100001c80300801e25063de48036080011900f850801808006f74a31a0800c086883d000028801e08006bb319d2c800a080052f62e1e880020800805052b1480300542a4001e08005950072888120080636d00fc38800a08076df009ec4803c08075e5001ddc802c826e5c0012092d10000c08028750005d880d00802fcf00df9881b0081244f0005e881b6080115f000ce4815c2b185c0588082a99b000cfc801808000fb1b7224800e08474fd0000388012543d64002208059d100c150800e3ea3ec005a030d0000420802ce300598c801e0800aed107ec0800a0804ea100033c80420802e0102e338804401eee0000c03a5e8001e080834d001dec802208008712b6578800e080015b03d8ac80240956a40022080002f0b3760803808156910003b080ba08001af01bdb480f4080166f0081b4814605b3d80034037b600038042fd000180266800024081d65d00021881d8,
  0x800e2141ac5c801008010930669cc80320e8dc800760800cb9003c8480de0496b0000208010030e1754800c08f8cef00001c806c31e24400c608023530390d0805808000670800335046b01006008000971448408096202224004ea1b90802e45bc970010637d9c40374080009708002410c11bd000c04485400720800f0d006740802e080a52900029480440b760330000048046081b0dd000390800210d344001ec17690000c0cdb38005208371a1000084801e2ee918005a2a5424008012ca7c001201f7c0007c08045a3003d08801e08025e100108c801a56b7d8005a04fe3400660800335172f8880300807381013d088028097248006c08408a7000570802a049df4005a08020110017e880080817f21000418803408168fd0000f0820aa4279400e4081fe850004ec814c08000df09463c80880800ef9007d4c8054080546d0023ac8008080024b068f74805a06dba0003c,
  0x8003ada0d3e480342c8c14003c08026ad08ac54807e05c7600480021ae0003208002cf0b399c800c0be8a40012080102b184540808e082f2db000204801a03c37000a808001c100a9a0800a0800107080058100de850048080008b080017f03609d0084080286104398c80120dda90002c0855a2f0000b88010080024106a0688048080297500157883a40802441015100801208071210028cc805208000fb04a748802c08028d50025a080044d83680038076d0800160806c730008ac802c0800f4d011b6480d0080b4dd0014c48024080090702651480741584a4015a08003a1065d60814c0801bbf006c0882fe178d64006e28b250000a22b444000c0800cf7057594802ac9663000080802e2500e92080b4a91ed8013e08141c50030ec80ac05894400620fa520000608058b5004b4c80d65a24780086092e0dd00001c81ae080005902d0c08032032bc400300800a39003494802208006c500efe8806e,
  0x80bb9100019c8058080170902dce480a208b8b2f000030802a08003df00768c800608019a90c3870801208003fd0119dc80de0377d0000c0805cc30119e88014097e17100001080dc080e6f3000408836228fa2400108ff004003608007ed94d98881102655e801fc06b43000360806b930100148008038a7c001c0803bad00bb74801a02d7d8003c689230016c06c288005408010e700d3508002081eb0f000cd48012019d08000c867ad001860804eaf006afc801c0f2dcc000c089a23d00005480060802027002238801408000b508003c7064f01001e084d0c500008c80360801c19000f98842a08195590001a4803c080023b0146f480021d4b4800300802a8b0011f8800408000950e25608078080130d004e90800804c7e00070961d4000060829bff000ce4803c080316701bfe4808407d97c01dc18207401b008115b10037dc80700800133080026b0486e500260800653015310809a0800d5502412c8080,
  0x80da71001914800c088a4a90000548002056dd000280357c0000e08cefc002209732000e60c39f4009c1174f4002a080050303afe8800a08002bdc8643c834208009e3021ff080061d0394001208006bb004440806003af8000ae0800c5f001bcc818201ba6000b408017bf01938880e208100c3000474803008001d30183fc8050b276ec0046084262f0000a8803c0800035132330801808003ad006e40800208185950010ac80180813f99002f0c804801fd24002a0896959000038800a16be3400244157ac0032daf9980046183f54012808002bd02bc1c81bc163ccc00640800821001f748078020d9c003c901a340024055bfc0096080258100f030801e08002650e6d6c80181302e4018802d014005a0800d0306d240801e7fe11c00ea07d57000fa0832c3b000054804408086b300088c801608006530062888042080027700cc9c8020,
  0x80107b0369008390396660046808003d70083d0803608f85c0008204e3c000a080004308000a7086881009e0801cb70cc1e480225421000030210de000200885f4f000020802e091b6c002a13cd100002193e2c001e0806b23000a10800a01da3c0048080153d00d134801a0807be900bc98801e1d432c008a0801a931159288024aa77000006085b3fd00026c8084045ee4001608069c1012cc0805405c9e8002013a3f8002808029d500d9f8800c147c9000240800269007e78805c865d300052a49c34004808049030009e48104080024b080025100ab450060080042d01462c80a208024dd006550804808008e108a32080304b9dc002f808002ab00dd10805a0800db700d47c800c0800841032d6c815c02c72400ec778bec01ba0805e0700078081f40803d6f019168800c04b380003a080001d08000e3126985004a09beb8007c35208000020263a40028,
  0x810ff700210c80260801b3b004468801803ff28002808019a30141d8802a4296fc00f808035bf003434810e01a368039403ec70004a080b5fd004874806c080503f0006a4801e08016e50027388022080da7b00402c8024080004303d98c806c080097700a704800608053f3003078804a081172f00073c803c0539fc000613e6a0005e0801c9909cec4802008e594004608003c701f7e88054080008b05e9b080240800ffd2a2e9880840b75a003fe0bafbd100000481a408001fd019954839c080457f003eb48022175320006e364f4c003a080159b125610800c084c421000108801e080e25b00051c802056396c002e0860cef0001e0800c08007bb02b21880300801e2b177bb88012a21a4c000e0800bfb0083788010d1a888001a09d6240030080079f4ab2148088081ad07001254800e08229510003c88016086aa0300008480080cc9940010ac09740018083247d0002ac805c0371ec0022,
  0x3f485400320802807008ea080040800bb93fdc0880240806f850005708032080221b00178c8016080001118d080801808010690b637080240800bcb566f58802c09a62a9000010806008121210009b0801c02137800c010a658002c02096000c405f118007208044d701c1ac81143b4624015e082a7fd00023080640800af1039eb88048033d6800800800407033f68804e0199640006080075100c590801c033678001435ecf0003c05f1c800420801a89012614805a134f8000961380340082ccb8b003260800647af17648024080c905007bac80400805a110068ac803c08269a100023480360806295004668811c0318e00028080f2ef0062d0802a08016390dd79c800808092cb001444805210594800f0080003d08000590575e90012046c14003801a7c4000c0b5f04001e08003e515c700801666ce64003e20cf1800902cfab8047808007eb09fa988012,
  0x63c480005c2bfef8008408001df0291408010055fe0009808019db0cab70801c088f4a7000048807a0fcb0c0022080097103bd008008080062f6cc8308012100dec0022a78ff80006080042d003b4c8002253978000c0817d2b000220801810c8d00370095975700003081eed44c8c02ec073d340032080051101c3b88036080653900abc481f80928fb1000044800c45ead4000a532410005ac0a65c001e08001f7104dc080262ce204001858bf2c000c348724001c0810a33000dbc802a10e7e00054080135700d2d8803e08182a5000bcc808e8234a0003006ea00006c0a5948000615cabc00300b649c00140370e4029408004190083e481ea0801a4d00a4e8842e0373240010123aec0050080159b004784806608002dd03d630801e080282100f51480160800493068d18801e08003d100e15480060800b6506ed00801e,
  0x8016130018c080de0a1994006001f4dc017a081040b000450800c080184d02fc88800e145b6400420782a8001e080305b00049c80160f7230003cace1c800080800acf657908800a05fab4005a080010f045f6081385db91005fc080678100adf8803c08003fd0e5c008022080a10b0008f4803eac42c00048080007f0aaa10804c080263f00e9588024134730008606a97c00224cc0800074080031300e078802e0800d2b0d8d44803008cc0400500567bc00103532bc003e08034e100ef60803c08007cfaecec880120d2afc00240801ab1010fdc803003f7cc000608014a10030508066371644008e336ac8000c0a37d0003c080af33001e18801e0b2f2c006e080166f000f40838e080024b0800373009cfd03de082bfd30000a8809c02a5d0000c08017b900757880480800e4b00319880cc0801a2d00d410803801ca00001208005d56360bc802e,
  0x11e41400900c33140024080c4d3000154800c0800295005b24809608000ad014e90800c3542a801c627303c01f424ab0400240830443000284801008001610b08748062080cd51000fe88078140cd8000a064c74004208f287500003080420806737002544800e0c8a70006a1f1b5c000e272d800040080001d08001a50fc001000c08266800200801979011c0880de0ed484008891e45c00486ac2cc001e08008ef115d70809803ef60002e0a7ea4005c3a441402be08018b3036e5083a8080383501450082700800dab001ba080222af5ac002a08002b308004eb00cbe9000e08746bf0000ec80064c6c600012082678b0006c48070025ddc000e3817c00042080491900edbc803c080be2700024480520ce6a0001a080262901f1d4800408007cf070a04800c0800c911596fc802408004450430448048045954003c0a5e60100000c800c0802b3301e6248012,
  0x87074b000024804403b3440084953a74000a08007b50030d8803c0803e2f03a80080800800623153b00808e1c90ec003ec1935800b2080b6a5001ee482ea0802cef000bb080ac08198e9001158817412441001340800c5f001748800a9c32f4003005f3c40032bcf35000360806ca1000c4c801609aba80006080050b189ad480b608006a3037ea0803c029a2800700854f53000138832603c1cc001ccfd5fc0014080329f00f2a480240c23749000004806a080003d9d2d80804e080049dab045c800c08098cf0003fc804a0ade48010e08000a303e17c806408012293dcadc80e64898f803100802cb7024468819a08156c7000ebc800c080082300350c8004081a005000174804e4dc02801040238f0016637bc840048080022303d68c809c09d4a1500000c80240ce6c4000608001dfbf49d8800e08002cf080038b01471500181c20ec0048080025f057ddc812ad90a88012e,
  0x8005290b38d481da0801f01003798802c080159b0208c08042080058f00d0cc800a023088002408000ef01b7e080086be1b0001207876c0048053e64000c05c02401446429dc019208007f700d9a88148bdb268012e0811525001324801c47181c00480685ec004e12f1f800c00800c410017e8809e080188f000f4481bc0840d5f00005c817e08020e3008208800e03e1ec00a003a2fc0018300b94001e080b7350018f0808c0801f9d052f288012180000bb7e954c0a806d9c400a055a43c000608009d9568a288024080061105a6908078080046388e00080020838e990002748042080102508cdb8805204fe0c00260bfe48016e080a72900c22c827c0800a1f00876480b8080c0ef00a6bc80ae4fca2801d608017f5032b6c8016080017b4364d0802c0800599121a188220032e6800382d00e8000a1220c4004e08332bd0001c8801a08001e70e8cdc8004,
  0x811507001f4c805e10f050009208001f702d22480340802669050e74824c08027d101356c810e094a4a900003082c6080230b000d3c81060fe088003e0e33a4003c0801d090043fc80587a30dc0032080390001e01be540022058f50001e080109d26403c801284c390003857c58000a208037070008848036080078d003af0800a0ad2bc004a08092ad00d208800677f9a4009c080098900a9c480b2254880008c0805d05000b9880048c54a0000608023830037bc805608021c100e618809c0802c57000af08064080094971a9a881d0353c38011e3f3d740392080460300c9e8800a3738b400120801fd3004d7080fc0800b656304f88242370b64001005dccc000c01e8ac00485a512400b4082124d000144801a08000f108001a501cc71000c080e621000118801e081ec0b0009ec8018cfa0cc0028081dc4100027c8024080135d004bb480321177900022,
  0x80065b013cd4800601ac28004a06cca4002803180c0044019c6c00520800293084858804866d15800240800067501720809608003e500cabc805c14fc2c008a0800223b894f880d059a168002408635b90000c0801a080023308005cb01304d0040082dcef00048c804e07a1900080080844700ec90806c0800a670117f880e83dd628012e0c926c000a4d176805460805db901371c8024081ede100135c804a0823b730000d0800a080006108000830bcf050012038dd8004e0800e6b0157ec801aada24800540a8440001008000ad08001f303d92100080806b8900143080a00800dab0044d0807408018490082e8800c08010f302369080280800aed04d5808054080060d00cbb88044092bf95000010808808024fb003cc0805a08024cd00e1fc805618ca60000601a414012a113880003c0800bcf00646880e00ee73800e202b13400385fd61400180a99cc00161386480026,
  0x803775015358803c1608b0004273016c000407701c000e082e16b0002d88012a1f02c00180ebd8c001208883270000b0801608064ab0009cc801208b35a300006081f2080629f00030c854e080170f0c48e0800412bdd8022808019fd000d088074080251300c9e0800a6c4ecc005a3659e8005c0800c610017e080160805123009c84809e08062d70028d8805a2739c4000a0816baf001530800c080022312d45880080807c07000f088048b36dc8009008079670004a8800a08003130c4b0c802011f5e40018080da3f00032c804c3c378c013e0800035071580800c410c58002c0801aab0018708042c174c4003a080085f0040f8800608001250baffc8036054a2000ce0801cf3003b2c807c080294701ef548230081286b00037c81f80802ea5001b64812a08005c908005e70029b902fc040db00012020e6c000a08276f7000228802008010fd041f08806c086b4350001608012080033700c10c8034,
  0x8003550055b8806a08000ad0a7cdc800e0373d8001e0805e85000764802a081402f003188801603ce94002608163c70000a0806601d41400340ba6cc00540807063002994800c0804ab10428c48080082091b000964809a081d9ff00067880441cce100034082100d00091880ba08000a30c74648150022104007208000b30800463024751001a0807f3100119c8006081685300091080e4080fed7001448803408002232142608020ca18a00006080a2470087ac80d6112368005aa9890c069208c27a700007080060801565009a2480180827d8b0000d4804001a88c003e08064f7000b1880120801d3902d4dc8016080b65900034880145699600028080098f54f5108096482b140002035960001240d38c001808024f5000b2480127149f8001608065210002f480680e52dc003608006cd0988c0804e0800ad900175c8058c3711c009c21632400cc080118300153c802a02a2100044,
  0x80c83f00789c80123c0d500044080017b0bd17880543d41800100080002928578081a6080037708007d3005a2d013e08017f51b479881a803d1b800080802e9300a8c880e2080169f04a2d4800c0806781003534800c0807dfb00845480b00800ae71d425c800c080ae4f000c448004080031d0069cc805408008bd014fc483180804cf1000834804a0800bfb001948806c1c682000460804ee9027d8c80120801b9106d0b080aa30ea9400900634cc0072027e78002e08005950040bc80860521500040080010d07ad3080327c86dc009c073dcc005437216c008408a2ddf0000a481d2080076d028140806808090c10001d0808803c960004888d2b0002a080094f005e2c80a40800397007a5c80100809b45000d2c800e08112f90007e88036038954001608001df10a3a080f60dcadc00d43868ac04ea080044f017a4880b6137f9c001008000fb029e5c801e2376f000500819775000ef0803c,
  0x8001df16b994800a23b15800301229e8002cd6cba0001c0b0928002009f0f8015a08017e9053db4806608015b50026e8816856605800e62efe140162080265900425883d808009d900eab88052589404000e08037f10040b8800606fd9c007608005cf029fa080060800a1f022d6480080800b230025dc80d80800a132ece148090082d96d00084480160800abd01351880060801a2102baac80e436957c0042083649f000450800e08007f70d630480c4074934008a0800c830790f880060a7304004a0852357000038801c0800b2d002760803e0806e17019b34804608002ef0139f88060080254301cde880e6bc3a34008e031470001203f564009c080156707a994823a0229e00398080044912d2b0805e8003ac005c31b4240034080010f080017b0ce185002008004072d86e480124d059000460d4d24007ed1f5c800a408005ad1236e080421bd90400c4,
  0x83fa01000220807cc6d2a800602190d8008c98b790001208014bd001dd4801c082048900012c80840864ce500006c8006021120007a41a94c00220801bbf0013688044091e2002d00801951095c8080c0081012f002f008190029820001e0800f4f00336c82180800d0300e89481660800511019b78801a01d79400220803b7b00057080420800b1502928c8014892e940024051ff4000c069d9c0016100458000608002c50800611006b1d000c03defc00bc0366640016082e4270008108050080076d05173080a801b440001612a1f4001a2559a000a008001f700c2a081e20800e590573dc86fc21ccac002e080018d01a8c88042080002f06a734808a080250700201080240800fd106dab8801408004cf0446808006081a81b00024480ca08eb60001e4a637c003e08010b1000f08801e26629c003c083bff300019c800406fb3400060800b8d01b2a0801a,
  0x85b6c002a9c42300098ac2fa000280ceb5000b008010a30148f081740862ff3000028802208bf2c003004cdac00560e69c800424588e402d00805b0f01148c800a0d2d80001e08015c109cb4c8006035a48003c080f1a5004ec0803608044f9008d0c800e056398004017abe8018c3a23600074080277f000ce88004552e700036038274002408070f90003cc80240869c3100018c804203aa70001209b5e3700000c8018080025f01929c8048080080f001df480320802add010348811808001b100cf188086080006d052ebc80ea0801357082da880c44c62f000023c562c0034080b23f000624801a335050008408000714666a885340802e39035740827c1d8a3800040800c6d032340800661f1f4000623857800448a0ee0000a09447c000c01d88c006c083da75000054803008009770022ec80080815db700016c8006,
  0x804133000ad480440684ac00163175500008080032900af00800c0806e45012118803c0800b2d020bf080424a28dc004026bb6c001208048f703757880620813f2b00142c82e608119a50007f882fc083adab000040809a082d64005408018d103279c80262981c8000c2afb800030039ee000304e38c0000408139d5000738801423ba50001c080586f0155b880306c57a8002c0806f9b000ee0803a263d240062080c9af000dd8800c1c4ad0001c0843e2f0001f88084081057f001b30805c0940e9f00003880a6064c5c00c8080298300084482b25f77a801da0800bc3002b2480480369f4002e0800029080033711aeb900f202ae8c02e24e6010002201d904003208164a70000b8801008003fb1f64b8802a080058111622c803c36fe9400120802eb7009b28808a11766c002406cf6c00a80808cdd0015e480121233d8000e0815af30001648004,
  0x889ea300004c800608c932300002080700806947003c00805402575800da08005cb22c8648010039984006808022e1000c04808e08008a5009078800e70528c00a60326d005940809b2f00a998816a081008d003a04807808bd20500009480120800185013a20807e08170650009f48168080404300168480a021e754006608004271182a88012098c7f900000c801e034ae8002a2734a4002c08009eb9c693480060801b5500edd08016020034000c0c15540036098280000e29878c00120804799041140808408062db0065f8804e747fd40004095e0a700000c803604e0a8025a1ec56c016c0812d250012cc8062b7ecf800521065b40050080801d005554803a08005f301ede080a208f52c004a13ece80004cf30c000920800f4f00160c80700803cdf0289ec813e080081571fdc0802c080230b013a48804cc23d900078083f56500006081aa27860400e4,
  0x518ae400140c91e97000004806a290b98000804466800e2abc18c002a080094300f780805c0806983002bb88048065848001c08003710a0b0081a408004eb00406881b00650e8029a08000e908001c9160a95031802607c00029eb2b0007216393c0040080232701260c8002080247d0007e8803008cf577000068800617281c000a08008e100d038806e8db0740006080025705a5e08004c136380038080d8bf0016188090083a7db000098814e080267b0025d4800272888800060801c190051a480ee10d4000002080092b00f62c8012080019901ea588052080050b003cb4800e04ff78009a02e29c0056053f08005852f4880236332d9403cc08119a7003d7c811208000e9080052f01506100080800209022990808a06ece400160802669080850802008395750001f080b80800a810053a0807219c77c00060854acf0001b08084080028d00d27880301c0a58000e,
  0x80082300dac4806e09c253900000880180804c93000d58803412ed300326080354100058c829259694002460803a27047ff48002032570008401dfc800be0777fc00140806f3d00133c804c080051babbb5c800c08171df0000cc807a08001af2ad42080180800fad001550800a3f9b64000e46ca0000b403fbf8003a067d7c000208004070620e0805204a94c002c2eca6c000a080438d00153080660800f4305f76c80123172e0002c0807e61000448800608011390721e480220807baf00a908804e0800641004fec802a090eb170000188242080a79500026c83f40800bdd0175a4814008001df0800455026b05010206f6f8009608024c5000adc80ea0863dbd000098809408001af00c27080300801c4b0091508002084fdd700009480a20f9388000408a6c270000c0805c0803dab009d58801c080634f0017d080320c4ed1b0000048010077b2c0006080014b47f7c08030080be000144e7b58000a,
  0x800dab7ba1fc80223087f000140804723007d088022080061f0395dc819a039730025008034e1074df082d00f41100086080049d009884801601aec800140803a5b00c1708028080004f08000bf0c4c2101920800ffb01aa84812c0a6e4cb00000c803e080269f004d98809c080144522ac9080365eda8c00060800d210c177880123143d4004c663b64005601b350000a699c54002608000b508000fb01c0d1000641c2940046a45fc8007209e22c008c0893b8f00001c801008038330345fc801a025cd80054082f1c10000e080040800edb005058823c080013d034120812608020e30019fc80124f25b000424375dc00ac0801b6b0010a4822a0801a1113304081800800977051dc080e814f190000c0801cc90036a880126160d401080c4524000e0564f8002a080063d1b7dbc802a08005110327a0803408010f1000fd880060801ac9010cd480483d61f4006e76f280002e,
  0x809d27000b04801208197e1000150806603c2940062281a2000180801733052d308052084bb0300011480080430ac0024056044000408000ef019efc804e08018fd020c10803c262a2800320811ecd00489480b208057010051f0805c501658000a10d13c001208233830007e08018022ef000060801fff003bdc801e084654d000138805408047ed0006c080060800f4703dadc808c367da4001608001bb00e1f0803e72d57400060554f800ac01e4b00036760a4c006c2b90a4075e0803e05004a508048080003d04e2008162ce7acc003a09f1c41000018800c081e00b000090801208031c300222c8008080009d08001cf24dc550072087d1410000588012080152b003554802401a2940004081013b00045c802408007090c8bbc80600800d3d00519c803c08009431c0a64805026bdb40004080020b06fb4c80744ad3bc004c01cdf4009e06adc0000408005993f4a888002,
  0x80006b0d583880345a8e50002c0549c8004c6731a00026080019100ae048046049de80132082069900008480840800ab57701b4801408080d7003aac80180800115080040f039b25000608002931a77788012080612d00398c80480a319c000a270ab0005a0d3a7c0014a40704032e021ac80302b6086c00907350440096080059f0a5248811e080014b02040c809e071770004c22465800020807c49014ec4800a080030108004bd006901002c04f0e8004006fb88004a14f3a4000685cf48008203aa640042092a0000620e546c002e0801d71003f6080060804bbf03677480a8080134300ceac80020801e890cdb80800613739c00160801aff02ec68800c08022850006f0801814490000840800209046de880300801b370c1b188126080f8a100167480149ccbcc059408080f500076c82ee080141b0028a080222655b4001e3ce7600006,
  0xa7ef4010c08029030028bc80ec081d80f000394801e08449f90001e8802231c9d4006875f6dc002a08006cd0279a0811223586c000e01a060012a52ef5405ae08036610298d0802e080033b022ac48002399e3000281000223030780802a08160090021b4802c08146c002208052e5001cb0805c6d9ee8007802d7880004100006704c260804208024050039b4800e08d46d1000040810808020c303bbd081365d46140080081c46f00008c800a080002f08000b35765710018176280003208032ed005d1480d608295670001b08060026c1000740803ebf00a3488004080c7e10006c0801205088c0050081cf690000ac80120f4858001c080079f00666080ea08001b707016486920893f800220803a6d05bac48014080e4eb00013c80100800ad9003e6480060dfe30001408003f10800493003fe90012080260b019cac80660803b11002698801808016f9192c28807e08052b1002d64801272c4d80018,
  0xae9af800180800f5301f27880c6080b3e10025bc80960824cb30008708224081cf2b00068880542d5380055218812c007c080156500135c802021b2cc00e80800337148cbc800ccc61140026591a70003c429d580012082f85d00094c80180808771003fa4804c0804c0100102c80020531b8004210b7f4002a0809e47001c70800a0de4a400183e21f4001808025f7000684802c01ea7c001c080015b20fae4803005bd1c00380803d1b00433c8018117a940052be82280086080c9970001c4816c0802ba90015b480020a4560010614fb8c0296080502900654882b0d26a08004802e0380050ab1f18008a1f509400160806280042abe58c001e24c6d800360803c85001bb4803608000d307a100800608001b7008f1c802666c0f80042bd7c3c006a0803055002c70804208008a509333c802a080067f011a188062,
  0x439554005c08024790033bc8102075ff80034466080000808018c7159b9080780800f43176d8080280816fc7002a3080020801387026ac4802a630b68002408001070426d080220806631003c84802c33b32c0052080568d006630801802736000060800503880be48030080a3090006248048418df4001e07e2e8003608494cf000054805a08038050007c880740800fa32d31608288080026b0247308250080009702dc3082b40814f57002ed8802a08006df113a4c801c080d2fd000264803e08000df0800335010e41001c0801f4b0013f8803c1f87b0003808004258d51a080040815e030001c880c002ed58001450f1d0001c0800a49025cf8801408008691bebf0800a03ddf400800804f6700229c80040801afb001584803008008bf08376c802008000290bd4cc80f0c1cea400400801d630009e4801a04e440003a08002691414d480246b84ac0038084a2f3000164800421ab3c00380c00fa30000048022,
  0x80047f005ef0804820eca0004e081643f0000d482a4080030563555c801409c49401da21b7200114086e003000038802e2853e400180805ae50034d480929b0c780024988b40000a09b49c001e2255100108b821e000f00809cf1000d80810272afbc007e0843673000180802c11de68003003941800be085245d0000b480440800f4d001e94804c0800eed0a1d0c852408017cb0013c4803408574af0002ac803803740c00540802897003dfc800a09163830000308002ba3f0401260800593019100803601a4d40052c4b9f0000e0d57040066080285b024388803019fcb800400808d41000828809c1deb300098080f51700064080160802b4f007a0480b4064b8400660800c610056a080140800137096818809a08018070049ec8084080022d15b09481940800c410784b486ae085db17000058800408064390048f08002080014b08001cd0191a5005a087848000a,
  0x80bbb10005048084096018f00000c805408021f500081c80360800fbb16ed80835c13b0680058080dbf7002e68805a02295c003c08080230067d4806608009e309db6080562f0d740252174010022c0800241080039701327900a4082fe690000d080120804ffd0003d4802808033670015cc800e0800b93008e608010080006d03e5808012293dcc00360809145002bb0800c1509d8000608242ab00012c803608368d1000060806e049604002808362f50000fc80aa080a3e50031a0805420481801d2080090795901c81321b03f000985000002ce41a2c016a447ec00500801df5001ae48094827e14017c08189550002b48048080220f004bc48064028b84004e08001a52d3ae0806e0842ab10004fc80e4411c5c02b03b1bc4002408007cf003b048008081bc13000854800a65ead000241d4588004a06c3bc002a080003b07f880802803b070001a6f8704001c040c44004a,
  0x80006138a67880de080031d5691cc80145c2bdc000a70ebd0006e080189d075ddc80040800167045cfc80320b0f57d00000880ae0801795000f0480340eaaec003c081b1c90005dc80362e41600026300f1c003439d02c003c080c401003e4c810a0281e000400801a2d05c82081281445b0018003a2b0007c08e3080050064c1800ac08000e9080035b0578a101b808002b32f3e1082945b4c0800180800b292a6cb8801208047bf000c64802a0d48600040bb6fe0008408004eb005a78802cdbc580000a08077c50002c4802408001f308003e503177d003c08001e7028e9c801e08019b5004fb0804408019cf045f588022081f325000a5c80068aa8a8000601d73c005a0565c800063890640036038460002c3c819801180bfa480042080003504fa7c80120801ebb0172b0808c08003b94790d8800a080058f3dfcec803c09000c0074028d3c0004,
  0x572034004264c968002a6d4de4000c18fbf4005406b91c002c080269f05dd1c814202d6a800085b4948003a13c73400080800313005944800a08008530450308018110e80006c5e07b800020801ad50383d480fa08013450024f0826c199e080592080011b08001cd0102e5003c08009590136d48042080058f0115988014040eb00022080125f005e14800c08006170e658c804a080266f00e2a0800a0807885003d44801484ff6400185bb49c0160080198101c67480840808939004224802601fd60000408061c90003a88024080008b02139080501f1030000a0800a39b30c048044080020b08002bd008ced0046080b5e7001b1880cc0800013080049d12f031025a0809ba7001744824a0802029000ca880660846b4002a0803cb500d69880622a269c00a0335d0c00f80803631023f3c8004080acc006e080a2bb00d45080180d8200000a0805d5500bd0c802c10e0740286,
  0x802225009834807a080206900a64081cc145488001408001d3013600804e0803bf5007f3c8022b378a0000619f7f40018080496d00e2d48092080066518d4c08010130aa0036208000fb39b9e482a60810639001850808e08016c300164480120e4e10002005da70000c0a9ac8006406e2b000ba4769ac005c6da63c005a0aaa50000c0199280066080230900754c802808919750000e480240930b7100003c802a080006705da808006100000bc8a2f48006080052f0133988026345c5c005a0caac8060c0800551097db0832a18d54400160833d000120802e57000a8c800e0808eff000350805e06d58400320adbf000046086e80008080037708004cf005de9000a08001a5414f9c800e0800c5f95e5c8800a88e84c002408009c70c7524807208f92800120800097080035f02e70500b00c505c001808003fd0a0c64801c1ecb34000e07dba0000a,
  0xa4d3cf00000c80140812a87002dec800a094d88005408000ef080010f026a31001a05b1cc01fe2309200036080dfa3000b9c803a080015d080022309b641001e0668dc00300804c79000e04807e082c20f000198803604a1240024080a5cb008bd480423bc130005408002f5006af88072867f9c02b80a182c001408003cb0fdbdc803006ca6c002402cf54004608002e7752bf88024091110014a9e34e400925431e80292080f731005a54802008036b9001504804602e7e800800802f7d056f48802433a42000109f09c0005a0800a850061bc826c08002090dfda4800495730c0068220b740006c1717000240800161019bb88028080c811000168801408004074ad67080640812fe900061880f073eee8011004c208004c706bf0008607526c0028081e0b300018c803e0853deb0000b8800a0806e3b000c3c809e1087a80006080ab9d00487c8064,
  0x1d990000c080002b08005090844b9001c072180006808a790003408012b312fa0880320801951002d2c805e3616c800722d054c0078080247f00153c80e6081091b000538801c0217500030080004707f830806808010390295608066057a8402863d7e080134b0f62003ca082c42300035480682e2c94004e0276a0005202dc840050066dfc002a0803d9701a128800408016cf254ac0802408009230f5dd8801aae7c8400644712c400680361c400060804d9b000320801cbb39080048080de6d000258804e08008a518a44c800c0800551011ae48002087c2dd00002080ee08022a30079a480900807019000c8480807e3604002e01ed68002cce5930005208000e9080013d2e76650152080076d8aa268827c07fa5001742078a800160277bc003c02df0c000216cea000401061a00086084d2c1000044806c080016708004a901eb550184,
  0x5dfbc0006a26871c006c0a2f1e700000c806c59273400960800061080006d05a0f1003c08004bd02230880780699d800122b50e4000e0800dc90033588024023f60014404833801a21109f4000c1b4404003c0a03a4001a0800f6b0278f0802e58cd640044d4d65c002a080002f080079d05fcc9000a239874006808000e3012a94804651fa9800242fcee00012031a6400842d00e400d2080708d01287080500800fd30084b081bc0317f802201907880006080358d0131f4802a08000bf1e2418804a08006a3014344800aa78ad0002c03caa80312129914029a08001a32ce0c080c0080fda90019c080164a7c3c00300845f7f0000cc80241d583c004208004eb051948801e08175330001148036080020913f440807a080392f000e24800a606378004e0e517c002a0800df35994a880020800d2d0132ec808808001a30acd4c8032,
  0xdb9d80044080006508000830494310036081e611000b8c80360802f8300305880ba9d96f400060800eed006bf880181212980030080325d003b18806a0800a8b1b153c82842075a4011e07a55001380800aa90924008032080060d18a22c8012080033b00ffb880ba0800a31002bf480060800017322fa880300a4f2c3000008809c39572000304800002a79800c42a0800e4b03b9f48072a8073800060801ca5001a1c801460eccc002201e270001a080050305aacc800a025278002a0893c3100003c815c040d64002008018a71230a481a80803b53009d8c826a538908003c0833a2d0003608014034778000c0800e170077e0801c081d2ff0000a8801a06be64000c08021730017d48018080042d009d0c800a07051800a867579800080800ec30015b880301b5ab80004020f10000662e77c00b004c49c05ee08001a500f8c880061da0f400060802e3f0163308018,
  0x8015f700510c801a02cb0000120800a3d028afc8060080092b00b5e4803a099c2610000188044080144d005320801239bc7400360805f5d006a70803c08001b1021988812a021e1c0270080069d0030b4804208000830320a0816208037f706bb148062080481d00cea880e20800955005bd48090886f740062080ddbf00019080e4080003b2ee99880dc1dddb0022a08002ef4d20fc804808068590005e4803002336c00240d600c0036080157d0deec8809403db300014922138003408000a7080049301f801001a0831b470003148078080bd590023a4803c08008831bed3480040801541001404800233e7e8004206949c00a004421400d22670f000ae18960c05be080040900991880380861aed000028801e6f7b4c00460803acd003de0803c0800a490034f8800c080002f0800059107911000208bb25f00005c803c080138710207c8012ad8690005a080013d31288480460bed10001a0660dc0022,
  0x32f50001203928c005e10000897d0bb080240804cf3000588804808005f30026e880480506e8003e338884039603df600058661e30003608003736dfbcc811c08007b50061b48342080006d084bd88082080189d013494804e1d3f58001e08002f53c2bd48066080011b0cd62080060801d1b0412148020080a279000dac804608002950244c8808408001bb99cc0080740802867000728803c2a7ee00006080390100074c802e52f6980008092998004c081ad490004508062037e2c00a835cb54005802c85c000208005bf0548a881a8080010f08001c101bb8900f60831cdf0001a4803e06eb10005208281ab000084808c246d7c00100804613019104822e0802519000df8820c08022750e75c0802a08006fd1b42f4802e080092f034170801804bae002340800025080013d09e5c900500ac58fb000008803c4dafe000b8704df000441166d8001e045164002803bc7c0054,
  0x32f1c008a10000c74ed3b080300800c6100b07080425683140026087fb5500004080068b752400180f475c0060087b0ef00004c80820800eef0027c0801e05fc3400022fdc8000660800fd1025fc4803a080079f868bc0813a1ffb2c003a022c9800ce0de5d403540803ee10410b4805a063560002a02dafc00348f379c002c074fd4009c0809fe5000ff480220805077016d1081a40826f800d8b25618006c0801bc501e300800c080028d0326e88074580000279da2ec00a0800529003084802c08a11830000c4800603527800c008079b700cf8880b29c075c000c03420c0008439dec00160801d41006c3080308a2eb000de064efc000202fa5000fa05cf7c03600800be110a9ac811008003f1011d8c805208099290010c88032080078b04aaa4801e13e35800604b644800100809ba100d0f8806209fcbc0012,
  0x80025927fe0880100811ef3002e688054080057712baf080804f7710002408f91800640802fdb03dd40800e0346f40010080121d17e4c4800e86ae0800b2080099b047e14801806c2f400180871ec001801d51400380800c5f40b61c8010568cd400060800a9702b548800e25abcc00820807807003528846402119004ba080651100f84c80420800af3004ab8803c0801fd3032400801e08415c10004bc801a080157f08287080220957a2d00000c80502c2ebc000408001b1393234804806a5cc000e08027c5000fb88006c5e66c000a080155f00fbb8800c080044f240e408006080166900f954804a080017f00dba0800a080219500f33c800268f7980006080887b0025e480a208000d308008dd014429001662f94c000e0805705000ef082620800edb076cd4802c08005110a7a0480d20800db70c4750807808029a10056c0828c0cb38800e60800257006a3c801c035a6c00c0080025900a77c8210,
  0x80078b2119b0803884014000040f2958003c0636c000420e010c016e2375a0008c0a8100f000008804e0803235039bec80be307470017c080152900213881200800737050398837808024190019b881da080c3e300055c8012071cf0005408f33d7000068804c08173f30000f0804e484f8c003608008bd08a8e880747ca18000520530ac002c080188508a9a4802e08020fb007b488018080002b080004f2684e900120f9f3c000608889a300010880244dc28000302078a00098658d90004c04567800128c88b4002408023450aeda4804e0806b75000750804808000c11770c0805601a84c002860cda4000c0269f4004e51f810004a08020ab01454c803a086936d000228805c08002e73d30708028047d0000180801c2b031f50802c3723580052080293f000ccc81e612bf8801fe283494028408332a10004f4825e088163b0000c88018,
  0x81a2af00009881140fa5e000360801dc5002f5c8022080319f02e71080780802e5700f6c0804887d7d0001e08025f9004df480ce0801021043be8805e02b9a4057e0802e3700f460800c09dbb8002a29b9e4000a080011b02cfa08018061c50000c08002a50091c8804e09876c02ae08054f7002f20804c080188f05575880080800ddb00f3b88040080283f006558803e393694006001cd5400840910cc000c0801ec506dea4802827ac8c003608009a90024608032ba6f04002a08039290011a88034a9848000a8080095f4b3cf080120e0dfc01d0080253d057a5481780a7507b00000c813a0800c2507887880e42cf2400234052fb801a4080016f0800287010f7100a60800d3d105d74804408001af0d6ea4802208006490023b8802608df265000014809a08198e50008588012021a1400240424d4000c7c89540036080017b2784a8800608011c50093e48008080102b03191c805e,
  0xa0b8b0002a0b6834005810ed5c003e0468b0000602ecf40010641db4002c01db2400b4d518d4004208004a3037ba0805a04864c005e054c3000868f1004001c08042f10007bc80e0080462700a9cc800a020bf800ea0418ec005402b7340044aee1ec0028080003b080004f054ead00440800cc771ae24804608ab06b000030801410c5280028080009508000ad372f190098080e40b0002f8805a0800805002864808a0804f6d0050c0800a080146b001e9c800e0817dc1001e108006081692d0007dc802403d9fc005a0803b9f000b08808a0216a4055c080f4bd0008c481ac312e54004e081a3090001b8805e080258d09030c80600e5f7400e408027af007824807809693c00560ac1a800360800bb714fe548096032cb000520818c01000384801408d32c7000014801608962800500800d3d014c4880346ce55000567d666c004e,
  0x801a2d08ff0c811223b5a8015e084a9ad0000d48012082768002e1788fc014a0800a81003528802c0823371000e80816004f2c0036008002c5007e00804a4a703400240800c61309464801e0d76d8004846d908005208e8777000054801e080051b080062300418900027f1d14001008000c5287454804a191d4000220884c6d00002481d003770c00d0081c64500030c8032080f02b0011a8801e08f5281000064802a01dab8001c03f570010402645801e4080f4000b44bb418010208005b330504c80c60250f8000e029a1c0054177044002a080057733e7d0807c080015108001851c1f29006286da9c000603c26800060815893002704806c08004bd84019c804c08077f90002dc80ea1019e800020812cf70008b4801808020ff024d7c80900f30f400be6f6a3801020800fd324d344850a02ba70000e053fb4002405db9c001e,
  0x2d72c0026176bf000ca080026b118c7480120e3418004e0e5194005a08002ef4baab88072080052f063f0c805a080008308000e3023c11027e060eb4003a080009708004cd032881002c4217080118405a68018602412c0062284b28004608006ad049ee4808a2ff1a80246080031d074bbc801801a724001a0800397017db88030088fbeb000098803604f1d4000cd24c84001208008050661f0802408001c109e1688084039440006c08070ed003ab880a608000df080049d021dbd00ba03f4f8030c7be49001920988b7900000c8020a1e594001e080201b1030908018080009d0800409034cc10054c043580066080026b02d70c801e08034d3000a308006080abd7007abc8012080135d01bf20809608271400962671d800040800ce505bc8080320dd87c0024080bd5f001bec800c08042b500076c8012080037703fb98804c08010bb447c00800601dcf40008080051b003acc800c,
  0x8004a3ba18a4802a08d0b8003a0891921000054805408200950014ac81dc0802443000674800608051110118b8806c031b80000c73d128010c08002330eedd080667f62840030080016f080038f01c98d006e23e868003408000250a0c2080681f7b700216080232900200c81840803c11000474801207ac28002008016f9140848805e0800581008c1c801808006a30220a4804a25827800700da14802c002c138008808001391a7678812c08000ad6143d08126080037707376480ae205c080006152244001408014bd0051c4800a08008c3b085c0800c885c480096080edf100120c802c0289dc003c0d10fc0196b31f00020c08079d90014f880a80809221005138800c08002956b2780800615dbdc0066079bb8013808023dd0011188100080008315ee38800c0824b81000060800820ee5000ca08050c9004ee4803e08005fb01820081f83ceef000600b7df0003a,
  0x1d316c041608003f500c0a0802e180001716b72c80140800d1313f2148036086f65b00013080be0800a6f8ab28c80420c1830001408003f10344a88004080565f006300806606f75c003c080927d00bd2481560617d0000208000b30800199053225000608005270217008036082b1110004ac806c3545cc005a08051a700051880d06e2d28000e080a793003f4480ee080ca5b0001b081ca08002c5080059f008c3d001e2643a00070080166d014040800c035ce8000e,
]

theorem S0 : RSFrame.seg 52065295000000 52065295997482 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114510004054550545114555555115105154105155555455154555144505145545555115155055514441544515554555555555555455554555155554145555514555555555555555555155555554555554555555515555555515555554555555555554555515554515555514555555555554555555555555555555555555555555555555555515555555555555555555555555555515555555555155555555555555555555555555555555555555155555555555555555555555555555555555555555555545555545555555555555155555555555555555555555555555555555555554555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065294991808 0x0 D0 7571 = true := by decide +kernel

theorem F : RSFrame.finOK 52065295000000 52065296000000 52065295997482 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114510004054550545114555555115105154105155555455154555144505145545555115155055514441544515554555555555555455554555155554145555514555555555555555555155555554555554555555515555555515555554555555555554555515554515555514555555555554555555555555555555555555555555555555555515555555555555555555555555555515555555555155555555555555555555555555555555555555155555555555555555555555555555555555555555555545555545555555555555155555555555555555555555555555555555555554555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065295 * 1000000 ≤ n → n < 52065296 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065295000000 52065294991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065295 <= b) (hhi : b < 52065296) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065295 52065296 RSData.cov b hb hlo hhi
