-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999780
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:55:13.402481+00:00
-- url     : https://prove2.me/submissions/7d73fbab-ade9-4adb-8a58-c7683dd73ede

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999780. Every even n in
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
  0x8002c508004090107d1007e08036af0008dc806643a148007a081909700055c83cc3abbcc00600801c2d0037648034068334001a0806a67001240800408002330c9b88808a090e34000e0933b80004b51b80005c08016eb0041c880520800599d185cc80bc50a88400a8106bdc00700c8244000c0800137080025901563d000c36219c00360801e95061ce0803808001610a879080223c80dc00cc28ec8402d208043a500595085100800167014d70803a0802a6d00063c8018486a74003208004fd08005d50066c9001c0803b450022b0800810000352cac80804608001af00e3c4802a080ea6d0005a0801e0803833004344806c0812ff50006b4808608022ed00b48080460839ca30003cc80082f8514004808001bb695df4801e294448000a56a6cc0006046f6800020800b513309dc8034c2d66c000c08001fd0333548026080033b02b9b8802a056b4c001208042910005b080c613261c1596,
  0x529a6800400800737033bb8801208000b50385d4816e056628014a0f6eac00900806d0d01617c8032080582d023c50808408029d5020578805402e480002a030a0c00126ef308002a08096cb000c4480040d680c005a080b1d30006a8802c0a44a0007c08003ad1a8a58800c0800a990016508014047c180012039dcc002e4ca68801920805435003c3c840e08002ef51ab48803e08cd97f0000148096032500000c0806c1900dbb8802846bca8002608031610222f4802aa7907800ba83b12400840800fe90087dc80362a83b0009a8f943c00540800a6f01bbf4800208309ef0000d0805e08005270033b4801e01ea38000208055390011bc80fa249b40008a04944c00fc0801a352005448032080006d0f217080300802b7b00bdd080240800e212697b8805a02dd1c00120c1270002a04ca8c001c089748900002481040803af30050548226,
  0x1f5174020a0816f9f0000d880f00800709005e988060250008004408040df000d9080060800b6f01f7248036131e58001e08d02bf00005c802a08048b90046288082190bcc001808008a50057cc806e02ef28000601cb4c005408d352900004c8012080008b28a4a0802a08037a3007c9480dc080e2cd00203481a4050a9c008c0d270c00540311e400160809af30032a080020fcab4004e1000007080009ddc9d8100900802bbd0268a0802420ffa8008e08084cd001164801408010e747605c80d0080015b00ecf484a601ede80048019fa8002a01e2b40096083263f000068800408a45f700009080600808e010010b0801422d04800220804f670004d4802c08016a901e3dc800a080002508001c11c5c19001e81387c00260802329001db0801250cb6c00103ffbdc0060081d20f000a1482581db794001e08000173a2b408002021694004808004cf0047fc800a080065500ae188128,
  0x80279b000ccc801e080050385963880182c6bc8005c2b14a00046b225ac009008029e900a92c80501d19040006081bd2b000608806a083d4bf00003c804e080006b04a328800c08002e71424408048080017b6dc890805a4d301c00c03f7d7c00560800c835139708040196530008a1696d4016e080094901c26080660c3b7c000e0802e57034ee8806401de5000f63e090403740800089080025912b0d5003609c8d31000010801608011c534731c805c21cacc001c306aec003608018fd0217f88090110fb800ce1cca54001208002e7012dd8807e0800cfb0011fc80360da260003c08005cb0077488024779d20000c1e7148001208000c10940f4804c08008277e28ec8360080c91f00744c80720802da9000f4880021a341c003005fabc0016080014b08001c90a8e290024943ef0000e080026b02e7a48012080f5830052f0802a081ac150012dc814ea55ca000ea,
  0x1c66680078a8a4b800141d689001b65b765401c81e66dc000c08044f90062d4801c08005d10077f480907dd0e400140816b41001ccc80be0802fc3008760801208acb40246080010f22fb90824608006fb04d49c801e080c10300199880d808002a5006f18806c081724500012080561f1aec00181cc304000c16a6fc008a0208180004082a9470001508170081331f00019080e8083617f00012081be26e0fc004009c72c0032080047f0a8400800604eeb4000608004b10570b880060f3b240034080654d0238448060403a640014402f340040081c36100041480560418600006080013900e1d48024580034003c9db8cc0300466d4400de089022f00002880fa080044300e66480180836e71000684803612cfa800240800269013e00800e0800aa900b7bc8082dcffe002000800709037fa080483ecd50028204106c0004,
  0x80810d0003ac800404461c0044084cb2f0001dc8010785454015e237520000a081c70b0005c48036034ce000300802e930007808018080ed550044108044080109d000e988084153440018641c69c0088080006b028c44803c0acc74002a2cb068001e08001b1016764803c4199dc0024054d74001e01f620002c08032b70194488042080205f0039dc80b408012310019ac808e025bc001ee08229130000d4813e08001912842d883d0033198003e02a634001608001e7024060803008001df08002230684c1000c6b5db80014048b000052080226700e19c8072242b98005003b1e8000c080015b080024b019b4100ac08003a10102d8805a081c53b0000cc802402820c0072082c7550000d880387cb6e800cc08065ad00d580808a08116bf00233c80160800bdd1a7540800802c2900052225864003208005a7028378803408004eb004140803608023290010bc8006,
  0x818f0500048c801e09ec58006e0808b0d002504804e0800925228d0080363296d40006080010f02f6488040080009701d118801404f46000824cd0dc005021a12c00a86c19b4015608080bd00044081d205cd3c0018a59aa40104080c179000a54800a080022d04659080380807f79000aa0805e08012b9010ca48054080eb8100053480480800c5b01269c8014bcb40c00166bd378006e028bec009c081f97b00025c837e123878025802b2980012dac35c0040044964000e1cbc08004c0802da1005b8080180800239c63690805a156ec4002a08000290f589881a40e2e00003c0ac2d800020b9a440058080059909c0cc801840e45c005453d4ec002002e8ec00820800209080020b009679012008002cfd64358802c0800133080017b0b6c2100700801f39059f40806e08003130800359004c3d00360800f5b005a98820a4c1c7401ae0803af3062ef8815e,
  0x8001a508b000806a080c15b00014480200800095080014b1d9265000a08003cb061b488020064108003419563000504e277000300816543000790801c0804fa900679880a261dafc032a0814b79000ba0802a0801aad00315c805608551290000a0800c0802f4d0025188078046088019c08bfe0023a7a8e5400620800373006bd880060ba77c0054a914ac00424dc030000c080006b02dde881b613bed4000a062e380014093250003c080391d0680c8800a7d820c000e086a43f0001a88042080170f0010fc806417228400720298f80006bc097c002c1dfaf400e40800c07210944807208652bd0000e88348080033d00e3d880220808d0b0070a4802a50b86000080820d000a00800209072d50806003dd7000420daf340018a401fc0018080152b000d8c80a205ec68001208024f7000edc803c08069e50021cc805a0804ac50033a88252,
  0xd28d400be03b26800ae08008410092dc80e42f133c002a0801b4f001920800e081d9c00a6098fb4d0000188026080028d08002c5036375004606c1e00210080243d09948081c208001198fc244801e08019b107e540800e080044008a0e0c30004e0870c990000648066080008908e9e88228026a08001c082c773000060801e110664002408007f71a0394801a0801bc500fe78800a08005f300b6f480ae0801855187ae880020800ddb0131b480221a99d0004e080159b0e99ac80140812adb000a1c80d893898c0078084a1890000348246713cc000540814ea3001148805a0823a43000094816807834c03009cfbfc000a08000a7044a0080240800035080004f325f09004808000e3075af880780805a3b001068801408001f7144010805e08000893168cc80360b2c98000608014cb26cfc480300841bc000241ce28014808000e995d798804e2126f400a408084f70007b4804c08006fb9da81480b6,
  0x10f8500054052ca80108080dee300630880f66cadec0082b1d9f8003608011590175748044080189d0011bc804808007791ff46c802e0806ef9007158802a0806c8f0003fc807a03e36000462f445c020054da3c01d208304930000f0804e08006f1003fcc8050080450500269c805a03cf800046080187716796480cc5974d401b02dcda4020cd76b640022080254f001b6080120800071080037310424500200800ae5ad44c480845a33c4001208029e3000cb0800a08003b9007b548038084915f000034803c080269f0f0824801008001b73eef1480260802ccf003d4880600809bb7004fa883ea15787c01980f2b54005e4587480012080b9d10006cc80140801bf701cf0c8048080f5fb000e54805a3d1998008208093970001ec803008de7df00003c801e080013902c088803e02590c0010bd1e540002024298002203cf9c00120803469005c70810e08095090034d48080,
  0x1dec8000603150c005408000831923548122077620003a080283d0007bc808a02a1f8001a080380b00078480100801b9d0efa2480c8080406700067c83480809ff500035c82a6080083f03a74881ba08039dd0100a4801e0804fb70007f880180800107014e68803608032d107437c801e08004fd04a310803808612000c6080194500122c80e20804fa502fe508042080150520787c8032080c635003ce88030cf19e80012088f0400900be84c002e0800821001d88801e8ff73c0002080026b270a28804801e358002806c70800300801c09000a0880a20563dc00aa242b30002e080283f01c23c80a218d89002540800a8b0040a8814e0800ceb003c848398ce770c013c155e2c013208001b1666ea08014197018002208053e902043c800e1691c8000603259c0070094a340026049be0002819251000144a4398008808b13f70000188014,
  0x81b09d000370801c08004cd03a1b88072a5306c002a08000a7220da0800e080003d08001bb290615000a0aa6d0000e0806ebf001814801c0808ac7001dc4801208019a31b2e38800c9c2160001e0484a400022e3ee0007e080650b004454800a080079d183a5080560801639189e148010081a7af002184801803e514001e080029501438880aa08028ed028db481a40ac534045cc37db402b22810e0000a08127b7000384803608018490022e080087dafd0003a032424005c0803bd7002354801c080048b1a0694800c08008591fa544802a080006108002ef0907810030083d1e7000120800c080a7b90023e8807e0801669017214805409996f700000c801a23be5000220f5e5c005a08007db014e98806208033b90004e480060804511002fc880464bf42c0018080cb5900024c8038096e8f500001c80040800175402d5c80482c37e4007e0801b05059e98806e11473400de36467000640801e2b0022988078,
  0xbf66b8009608008e93df1f4802c0225f400722293d000341c30c800425b4154000208007f72f9c6080060c9b251000004802a1511c0002203f6fc00060817e5b0002d080788d1f80008408053630003a880c628baa4005007bb240144081834d00082c8004080006708003550ef46d008419305c023c1413f400ac0806ae1000444847002ed24000c0800d0f1ae54480602b10d400100800f2502b89c802c423994007c5937cc001293e568009807eb380028046ea800060806b11001434804a08134ef00069880c601d86c001c08082b5000684802402777400060800407044520802039c9e0000a080071fd09d04801e0800e5d123f3080200802ecd02d4d0805a083ed9d0000bc804039e2a40386111f7005d60809f890018a480d803e0e4003a0800ac17c3c808048080275f003750802a10dc640024080144d3bbf448002,
  0x803acd00411880c60ea844004608011a5033cc0804a0803a13012524803a080074504f938806e02f17401020803ed7000f2880640850b6f0002d080364e0c24010a591370015402d078006604827c003008000fb153a7480480801a3500474c807a080064701b38880180a1b180006088fae90000f4806c08164e9000e6c809c05f5ac00ac089342500003c825208202a5000f9080cc0853acd0000488122080269b04807c80040800053080010f03c1d5012c0a88c400b6259918008808005510062e8801408229c70009b080b8a59720000e13acd4000c17b31c0016080232901fbc080b6023df4013cbbbad400260a72300048080438d008980807c080166d1bc9788026080a6ff002564803c08011d11fbd34807008890d700002480e6081619b0000e8834608002ab0054fc80f20812d910009e88036080023b1a1f2c800c08016a90059248058080817f0001ec801aa59a4000580800fbb51d170800c,
  0xb251c004c3d23b4005a0800581005fe88024080602f027f90803608254bf00006c811a08000fb01ee1080861db23400280353940042081a1e30002d0804e080199908d47480b60800115022ee880a008001390967088008080038f039bc88142080c0f1000b7c82280833b63000084822e082f0e1000078802c080008b131bd0804e08395c008a05cc60004e0ba0ac0024050234001e1a8000008a2765cc000a028f08002608000a308000df1e7f95001208032b3007958800ad198d400f24efc50004608000bf064adc803208003df011a808076bb3944001e4af3b8006808021c101a768801e0800c5b0a06c4804e0666700018054f80001c5f374801aa08023dd0009cc802408094e1000234802c01e734000608002e702138880f6080078b024c5c803a08018b90011b8801a41e0fc03ac0f86940198080958100cbdc80980ab3f40006091a50000c,
  0x80240b0b0404802a0800a31086998800a03c5640090270a5c0006030b88008637a864002208150b5000198805a1f15a4007e08002f9019ab8801a0e8a44004001e3b4002c26bf0c029e080121f030030803802924004420803ca70017c4828e02202000061f5f6c002614a998002e080029300af2c80060440a00056080326b002e548036038b18000403d5c0002a0800043143ebc80263e29600004080fdf3002fe8801208012474201bc80325893f0005a022894001e048620000c0805f57001528802a0f9d9c004e08851f3000148800c05d100003008002390827208016021c0c00f00f6a14001208093ef0015f08224033a1803968ef03c007e0816b1d000200803a0b3424007416078c01442f5f34008a10fb08004008001754cb618804408004630338008012042af4000c,
  0x954661000018805a06bc64005a2a5460001808012bf00237080380800aa909418080227c3ac4000c01c6bc00560819bbf00039880520800b5d0127bc80920801979000bb080ac08025d905db8880360822b6d0001bc80365b6980000e0d9004002e080006d08001bb1014a9000c080e97b000a50803207b1c40022080094f00d6c8801a08000df26fda4803c0808c9f00143c80b4080a6d50005b4804813ae9402d004dcd4004606f768045801bc68007608008f903975c80440867951000064805208e29000300fc03000260800191b161ac80826d8600007843a3d0000e037484002e0802aeb037c388078033828000c8fab1000120f2d540048104d0c006c078114003e0800d791fa42880460809c2b00576c8014080038b10a2ac803c0802fa5005c6c801c080061f00270c8002162e20001650979c00060805c4b002688801e0807d590005f48050,
  0x800bb7008ea4803812054400420352a000be08003730d749c80129e4cc0001808038990017d08012080133700120c8030080d71100818480980801ae3000cbc800c2b50bc00241009f4002208003b332047880660c03fc0006088c2000360325a40030080036d121f2c802a08010bb20eec0804e37818c00ba2c42d00050080dc510010f08010083c85d0000908044993b4802fa171f14002808011f5003eac8042080002908000a3098ee100180810ec1004350801809b94000a408025cf019aa880163ffd4400ae034d10012c09a278047008000bf080011b0135b900283a50d8004e080051b04ac948014080366b01b7ac800a0806449003db0801a08071d10005ec801e0800ae70690e080040800c0b1b3888804e0802047065acc80b6080124701fc9080b40836f7d00063881c80806fd7007d68800622459c001c27b52c007e0800191181a8880f6080230b011b8c804402d914002e,
  0x801541051160800a08001af00d1ac80020bfd680028021ac800a8080025700bc5881aa27b91c01c40801b73081a2480660804337055c00800c080083f97b0c8806a08000e92ddd04802003ad0c001cc194f400da0832855000178809a0a49f8f00000c803836fd64030403ef1c003008034570008f4807232a978003e0800a6103a604800406873c0048080006d047f7c804a156d3000a80816a41000100836c02c608001e08004630caa2c801026c96400140446cc002251dda0001e0803d3f00cf0c800c08001510547a4801e33e91000663c134400420a9f8000180805597005c10808008756a10000508016080017f14a0e48008523bf400520808d9b00fb70810a7f26a400b83140dc00bc2664d4021a41b8c00182034a8c03600bc8b400be66870000381bb270001c08a438d0000d88014083143b0008f0802e,
  0x804c2d0239a880ca47462400320803925000d3081300826b5700009082cc080071f1d975880364563c4001808025d901d2fc804c080223100867c800c0800edb2b2c6c800e02e610009409277b10000488170779098030013851800520803b2d001d4c802015036400d008034c9001e3c800c080183500eb2c806621c180000608008cbd2e6648014085c3750000dc8028879e34001226e7e800b40d6b30001a30530c001e0802a9d017000801005ffa0004808b1a9f00009080122e6314000c925bcc003006bd3c004a0425600004d5ad5800e00c1d7800d808003c7006218811e1da56401f40513ac00be080b6390003d881d60800fd9087664824a0800869079068805a0800f0704fd9480020801ad7188dd080b2164e14009072ab9c0068080d6bd0001b4802a0805d19003778802208022f7004674802c082161d00007c800c021fac002a,
  0x80065308b7b4801208004e106b26080721c92dc00280e0e14001e088f98700009080144e5cf8000604289c00120801087034e58802a08003350296448022083f46f000180806008081c7014640809608427870001a480445985a4007227f0980066080092f15718c801808001e70081648036449fc001cc1090680020080b54b004168805a0802531006cdc8006080c509008cc883ea2e247c004e08003e551696880042ed0d0007806834000300820f57000420802a3ec2d40042080154902d528801808007bb0516788054100002f81a950803805e3c0006409cd399000018822208032f305544c809803797c0066080471700d8c880300825e800240800d8b002ed0801808008330fe8a08058080214106bdf0802a08388870002f4806c080035b12096c80ae08120d3002988802611e1fc000c0369c400220802f45037380806608030d1001194808c08c85610000148018377f8c0012,
  0x2e3d400d808001cf0d215c80060807a7d000258801208004c13151ec800e0800dcd02bca8808a46643c004615ff18002c026e90005808d300000209f034002808256c04281493b4007c08042610007d48002080123703ad608028080041b207e10801e0800b9b0b3fac8068c18b7400400801cb50008c480020e6980002252c5e4007208005f32e030880ba08015671b3d8c81761149f80082084364f0000e4804e0800469176088810e08087bb002184811a38e4e80008d2903800a80800fef0edc98800633fab4001008011a70035ac8008258304000408004e12fcd0c805a0803e290198f08030d359f0002c08560ed0001a880b80800b570e164880920ad834003602c0c8004219333c000608002ab00d5e880122e9a44002e0800c250acbd881321a1e0401ce080a5fb004d88831e083441b0000b4808458cfa400381eb03c0018,
  0x361258000ad7bbe4003003a08c002c0d3c1c003a024f1800720846be300006c802c0815f290004e480460805471009b1080600807019000d508056b3e96c03ae08002bd6b61b8838408528e90000e0801c0800bdd0cad28801208087cb0016d4800c08000ef012ad480320801b9d000898800408001190246c0803008004551042e08020080298f00b12080245a08480054081832f0001f0805405f198004059a0480012082f38f00030c801e080040700bdd88048c09258008a080095f12ad7c80301f96bc000601efa800240801b3102d690801e105504000cb977a40026080008b080059502c83100400800ed1008c70802c2acd180052089b5c008a081da9d001920806e4e16e400100a0515300000c80303b118c0030080240b00df5c806c08006bb06432c80fc0803c850041dc80da08002cf671c2080364604cc001658c428004e0953c40134080085333bddc80d0,
  0x800283016404814c08002570950e48016027f4800b00800c9d2cbc588004080615b006030809006b550001a08053e901874c8030033bec002e081505f002a008050624e60003c05e7c80046d1bb6c019a085ac9100014882320bf87401ac0960740142080007f08001372769d9000cb045d0003c0d3d58003c54846000420800455009da4822a0f6988006acc960c002a0806c9b001c2080442d1288000c0800071030ac0800c0801aab0127488082093e85d00000c800c080043f004dc480140800a6301ed6c805408007e100482c800c08011ab03befc8040272d3c003c5e287c003208005fb018668861c0ddcd00126082863d0000cc80320bc9e00012080684d0006a480540800107080020b035e4d001008382f900012c80503a52b4000a034440000808030a3006cb0805e1c641c005622f89800104e721801580803103049ec8802a080e447006f048096,
  0x38800002a0c6ad2300000480040973ffb00000c8108080bb2d00041480c608004e10052f8800e0816f4005e2ad4d0000c08002e7080049d0065b900682c54d80018045a78006608003cb0ae61480580800fb3014c3482c601b3b0005408041090003f880dcb294d0013208dfd23000054801888392c001239a3c800140804be30007308012025e8c004206eb580006045fec00a206f4a800ca080026914da14829a06a1d0009803fda000a80453d00070180750001a489f44015427d98c003c022f8c000208065b9002be880787dddb800180b040250000088276084ad2900031c810008029e90021848020423cec003a083a29d00007880080b60eef00000880ba0ca7305000004804cb4f21c005008029110013c4803c1020ac001626ca48003808a95730000b8805488336000e4080375d0014c881fe053ffc0190,
  0x5b5d2800480801247002848802208304430002ac804812e4cc0086578b78005e08341db000114815e611ae000540800a3d0096e8800a080467f000d44805c091d1fd00004c802ea52850006601aed4052a0820cc3000290804e06415c00060a3526b000008801608002693b9ebc803c08001df73f1f48036ceb098000808090fd0026388024080078d02782080160b55cc00300801e170a84a480aa02db00011803e4f000c010000258f6f1080cc0806f79003a0880720f39fc0086080079d1a48c88012877fe4003c0800065055244803c02678c017a3b5fc00034046c080108081a4ad001938837401fc600082085ae9900006c80ae856e00003eb11d24003c067b7c0018356104001e0c39a000280803f67027930801e08028ed000edc800e081002d0003c880dc080007f2451c08134080d159000c0881a2d88a5400480450240002,
  0x80035509f6a080dc0e9a48011001b458004e0800bdd0111d4801e0720b0004e08054fd0003a481aa0807d0301628081980544d000b20805b79001914802a0524580066080c2cf000d74801e3aeed00032080052f0899e4805e45d4d000a403c8780046080d709000e3481880802f830024c48100d77fe400a208000711b99d880140800611954620803408001fd08003ad009dc900b4181a10008008013ed000fd0803a3f9ef4008a01ed0800aa08019db006ee4807208015170c7c70806608006df00db1c800438ec5c00c0c00774008c080e7f1000104807808013d924b864804e18f938002a0c0d64008408000a301d11c801c08086a500074480722aae6003a832c0d00230080080532eab080168b5dd4000801d54c00465fe5d800180800191011298801a0800409338614806c049d9c00840233fc00660b3c4800e894a2080080,
  0x1e70c03040a4f4c0026165ef0000406afc80024082204b0000c0802a080006509450c802608044ab0014e080040801f0d0071b8801e01e0cc001204acb80048082001d0002888024080055d0a3c20806e06989c0018090f69700003480f6115868004808010790024b880a20800dd516789c81ba080b66f0028e08006080014b00daac805009bb40700001480120945dbf0000108040180000b281490806c08000530d3068809008003fd006e88800608076330016bc800e027c70004e04da8c00a201ff3000f408002a508002e70220c9048c080007f482070801a03635c002a2cd328001808003a109683880120f06940010080085f0235a4808c082d7310003dc801608008150ea3308066082abdd00008481a4080538300050481740800b3f003834807e0f63d8000208007cd045d7c801cb55c0c00680826f33000184802e9f0e7000123badd40068080135700227c80120aa168003c,
  0x804a8f00296c81b60a0258005208017f300f2648092098bd2300001080780800f590cc580801e344bfc0022080103d048900806008000950372c080020801549000d8480644c002c0048bdaf14001e08410fb000138807802b488007808022e5000798801274c55c001808040db00630c801408001df32e5ac83c67f094000288852700026951ee4000408086c3000f24801e08000472398208084080332505d438802c083866b000580804202eeec017846cbfc008a18301800060444b400541041b40180ae45cc018e08004692aaaa8801c0808c39010830801e080245f042d2c800689fce8004a0800493007e8c806608006d30dc7f88046080044f1c5a5c800828e08c0046369060003c031c98002c080028301e970810603bf1c009e2be83801c20807b170010b48102080012508001f301a681008a0806ccb0087ec80101c443c005a193758031a,
  0x80059f127e3c80060800cb90151208012080a13500d344806e3f15e00030208000005e0a9c2e500000c807805426400a803faa4002a080013d080048b02e1710042149c7c004a10e778003a0800a490ca23c800208013ff000b60802e080098f03f174842808005d50197b4824a08047b10131a0803202c4ac001e08004d50e0240801608007b5005c64803c080334100ac5c802008099e5000e8c836a0800ae5001e4880180781c80012034c74000c02285400309c4f140066080002f0ccff08038080253101df80800a1e1f8c002408012410038948008080b5ff00022c8066080179f001a3880120801ab91a252c80120801aa7000a0080e4080b1dd0003b8812c417020006010d620009408000490800425042d6900840801b6b09ef10804204950c00261c7c60005a08420f10003ec80340804db1009a748084080baaf005d3c810a09ff6cd00000881b40800907920580804403eb1801de080055d010f2c814c,
  0x8067e500bd60807208002090602dc801a08019fd021ea8803408000fb1a922081dc08003cb01aed881ba080990d008b7480444a10940082047808009cd057b00206082959100013c80e2080017b0107a08032080042700365c80220800fe9596b3881040807211000310807008047ed0018f080540807d53000498800606413400360801ddb0742b0803804d24000240800a39077b7880520812c250001ec80140bb334002408012b900ca54804808013672c4f5c80543580fc00940807af9001ca480244f9adc001a28a0d8004058dd4800ce080027701109c8702d54f2801e608006b900a7748028206c4c00060800373007bc080440800b510109d880040802fcf00075080120806d7300a6a4802c53ecb400400800a61d95474803c01b054000608003b30105f08008176ae0005808009f5012750804a09b374006027bd5c00120800d1f001fe8802809f8cf1000018800c20d8700012,
  0xb9df8001c080136d03bca0804e0800aed013e8480683ea674051401a574003802669c00480800a7b0095e4824c2db9140012363070002808014e323ee0080485a1ef0000c080078b0e41688030080153d01bbe8803608002a50ae33c808c6f8714018a77ec2000200805f2701e6e0801206ba8c0084080c829004e5c805808004450c981c80920808617000b20803a6b10240008080296f00a2bc80520816f610001c880240a63500032080316d07f1b480525b3e480288080069d003bb88458b88148000a05cae4003c6d266c000c08008ef061a7c8002080065300784080180801a2d00b03080420c6abf1000004818c02fc9c00d008001e7080090700915d005017ae0c00cc01ed4c003a0807b4f001158802a038d6c001a080195100c520802a080003b080011b109425005e08004d50203d080681718c00024080249b1075588010052c3801620802ecd01350c80ba,
  0x93cb29000024809268e7000054081fce70001788472052974010e08004c7529ed8802a23d5c400320812dbb000620802ebe3b9c004e1645c8002a080c51d00030c8002029350003a08001012262e4800c080f8cb00063c802a08014cb001650806803f1a00018087cb000b4080fe630038a8806057b9c800a201c4bc01680800b57001d7481e0083794f0000dc83f60807d0900311880ae022afc00a2d25c08000c17a650002e08002bd01d19c802a0619e0007a08069170048a48058081c94f00189c802a43d50800060a1934001808018f520238c801e088346700003080060226d4001825a0dc00c05f4b3400b40e93c400804c84e40100097e0c010a0abfe8002211046c002c0801c730011d480884201a4001e4a1090001408054a900fe48804c0802527031410809c14e218001e0801bd7001f2c80c2,
  0x892ccb000060800608021350b208c802c0b27a400060e3c90030a08003fd00894c80440cf79c001c0210540018168f24001415ce5c0042080009723d74080a6101424002c119b04007c080cf3b00081c8044080ece700319c804e08016db2284008022080b5af0006b48254692a7c016e080246b0a72588078494c98002808005510e07d8800e0801e0b186d94804c08002f900f63c80547847c4005a08081b30017b881ce08003d1011904814a08000b501abf8806c01f56001920801bd90ad5d4803e1660400012064a3c004001f50c0018cd3d640042220698009208000d30800469026c8d000408099c70001ec8032096ae800a008010b103895880800211b800600824cd700029880dc080032b028c20820008000174371a0804e0a6cdc000601d438001208093b500b78c807e020978001e0800b65003acc80e8083c385000474804e086f1ff0001508006,
  0x8003050069c080245930b80030080a97f0021d8802608002a108002a5006965001c059c6400aa08007db7f714080d227a96401000255b4002c37e674062e080d721000438800c079c50003208004930c08d4800608005a708007270043a1002a080cf6100053c804e08097eb0001d0800408009f500d998800218eb940022354360002c0802ecd001088802e031644001e06813000aa08013190ba6dc80040615b400500800101080013921914d00060890235000088800602196400060803f7d001270806608117df00016c803c0801633002f3c801e85e550002808002d7006b40801a080468d00098c8018085f56700004c80303ee1e400725bef980006052d3c005a09c83800768decdc002c0802fab001cf480580803ae5001824804e08006f1080085100226900ce08006a115402482800800d790011ac83d80800d210535bc80140800b23001f1c80240800bc300a864803001fbc4007608000711638c08030,
  0x8003b300daac805c046b140136754db80212aee44c0006081432900012880480831f610001b880182ab55802e8302878036009e4c25000008800c08001c9076130800408020b1000c7880420801ab100276c801872336c0032061970002e080026902d5c480060802f2702b18880188fda380006080b91b00459c80120801ca5008aa8802408000350d140080060801b6b03ca14809ea19498002a0937431000014800a080031307f1708050081a10005a080028d01061c805e0801025165fc0806008000a3017e8080a20801183010b9c80a82d549c019408030d1000c34806c0818efb00016c83f03ed76c008e90f2d002d2223d7400463a92c0001208002f906c0e4801208003b9009b288008080d3690006f880369649c4004608c87af00009080322d3a3c0010083fbed00054c8054080113900822c80065fdfa8000208012412db464801206b1d00016080164f040bb48012,
  0x8011ef001adc8042080771d00061880140801fe101ecd0801e12131c000a208500006c0480d80024080595d022f208056263cd4000c080c7bd001f9c80280802ce100051c8020081a6a1000e0c80e208009f70039a880320802a89008b2480783bd92c00040805b9700299480120832f110000a8801a06de640010a1d564000e08002f9ddb208801e0c320c003c3a9a5c00240c90640004080153d021d8c80a208001cd0ac170803e080023300b9ec813e04b66800040800eb10056d0811608296330000ec8070081855f0001448330087c6c046a0811975004330806602999c003008051c1008d04800c8501fc0010080a1870009fc802c04e7840010081dd6b0013bc803622c758002a0805b2500584480120800551162cf080480801297049e00806803c970005a0238e4004824b38c005221b988000c080258100219080d2094853500000c80560800d1f0d5ca080fa,
  0x8003ad00b558800401e7b000240800067102e8880060801edd0029f48018651d740006080010f0ba540806e2509f4001617dcd800b42ee3f000bc08722e90000c880520e2044000c080ff7100060c804e08072fd000600802408273ef0000a88002080e621000154801c08000e3080013902793d003c0807f5b00986480780803a87003a148056699ec800ee288f5400500801e07003cd481540802327000d8c808a08008bdba7e308030080067f4f7430818c0817d710002e882b80be5780044d894c0005205b644006e08000ad03ee40807c080ab010015d880a80696a8000607c10400b0085e2cb00014c80580803acd004c5c8032080181300e248801c080035501374081381844100050d2c7d000302d9790001608d8d6100006c80026771a000240801b4709afd8800a9458f40008080051100a45480660803085072e988108ce6a6801ea08096a700035483380401bc040c,
  0xa498e900000880a0049c68001e08010932f0e448012084339d00022880d205ab3400ba2086800020d7bf400040080e2bb003cc0802408024dd00070880662290bc051012978c0204081307f0008f480080801d69001e44803006a48c000404afdc003c02553c001481a9cc002e08001fd0075308008080011b1c1c00809608087a10006448006080f9b9003f68802e080541900b004805a08002d70056b880e614146400300800b1103b8048024080e807000b9c808836f45c008a08007e1be1160800c0dd5680020080545f01d848801c08000bf080019101c4d10050057710000ab1867c0014087a191000104801e0bc548005e082eead00018c81ee40f1e000fc080112d10349881d40801693008cc084ce0a10bc002208012af1574a080020800b573aaaa480040803d9d03fb1c80023e43b00070090221b00003080a2071604001a0e07b8000a08028bb0469748086,
  0x8038d700567086920803bd700ac8480a0bc838c00060800737004b00806e0807859000c448052080283d001f80800208018b9000c8c8004905e44003c10ec540018081600f00018c803c080a057000e04800803ae94003401cefc008c080da510003648042080028124d9408046080aac900018c802c0801ec70f52b4802a08002590800a210061b9002816561800d208008ef0089dc801e0800e750031f880060de4a4001e01c890013408001153358b8800a066dbc003608000f15d5e988066080ae2300b79c80243e7f24003e080c5d7000ba8804e0816d7b00067c80e801d0dc008a08083e9003f4880e60805ced0011e4810c095554300000c812e08015b503752883a66e38ec0050080149f0c7acc80240801d3500170c817a01eef00096080b8c10003048052080102113a2e0801e03a6ec0062b48aa0007e033404000434e53400540800617d82f94800808001a30e158c80180c5059f000004801e,
  0x1f57f400283292d4001e0800a81007ef0804e1275e40134086a77100006484140815557000904804c082cb1b0000b4802008000ad03d72c8076080393d05226080120d77cc00240b1f0c0054080977f0027cc800208001f708003c702b4a90018084f4410001d88082bcc7fc00260802e0300b8a88034080030500af20808c1d61f801a208095bd00095481507afba400900801d23054a2c80023fb68000120801d3f0875a4802403ef3c00700818f6b0001a48054080015b00c87c80ba08007610207d881b207eae40358515c3400300802e2d0259bc8002330c2000181f55f0001208004450303348042080075701269880040802987048840801404019800580839293000078804a128e7c00a608061cd000528803ca9c590000808000c7021b80808208001c10148748002084206b0004d8801e08018f5009614802a081cc8b000458803a08001151861a481083671dc0158080068501bfec8022,
  0x80346d006dd4802a082071d0001e0818001f9e00006325794002608002e300e61880ac02c01001382298000044081ce7f001a68801e1d61040076080213500add0800e0ce602b000004801e08a709f000038800614ab0c00cc080065b0059cc803a083a08b0001e0807a3715dc01d408002f5ac20c4814a080067f029ef0822610ea8c006c080082902418c8074080402502a064800a34c6b000240800161067188807a02d944002e0847da90001c8801a080015b08001cf04c3b5000a08002e3009c30804a8610c4004808089ef0094fc805208000c75b96f8805a080156702739c804e080e1d1002238804e08016330045fc8020080f7690065a48216080010108001330a3c11010c086d78004e08019310463d481100808b1300019c81180800e1725ff74801a0801c2b04974880100815589000fa8801a080109d1df89480d0023db4015e0ad01800900590f800880819d8021201b5d400880628ec0014,
  0x800137028320804808017e108163080600be8f0012808008ef6a4d40809c08116f30003e882ec05dff00002080022d00a604801e084a1070002308004080269f007de881140801f510ea9c0802a080a3ff002e448012080d3210025f8800202aff400605e9c840024080cd2500214480220e1738014008000e9032588809c6cadc00244b24ce8001208130eb0002f48014080175d02c57c8082080041b3b42b8803e089d7401da0810e17003d7883f602f734004c065fdc00020d10b00048b8f5e0000a31979400380800df30019348022022cc8002a08042dd00c00c800608002810800377008b39003c0800071690000800c080017b4abae8800c08002950299d0805008008590086f0804c080473500d098808608009850ee77483760804e5f008160805c08ee58015c03e5d000342527c8006221776c00045ad284001e02754000365446a400860802737001268806a,
  0x136acc0018080b07b000ff480240801d3910ea848024133a6c00220802231005cb880307119d8001a292574001e081ea970000e8809a7c58c400c608003cb013e4880200802d1d002ab8801c624300003e080eb81000634803a08079ff00d4d080900800ce39346508074045f88000a1e9f9c002a08004fd192f60803c095c580026d0f0ac0034080139f1cf5b4802a08037f10004e0800608000130ef4848062080006b080011b034a91004608d45c009608113e300145881a608006f100c04480720800c7769c09881980802cef05c21880fa08004eb002fac813408029870081748048080004315bdd48058513dbc0068181bd4003a08017090013f8804e08038650016bc803c01c1c400320822d410000a080ca01c794001208000c142b238800c08006832525d08042059c3400380803c43007984810c080015d067e0c81a626e4c800100800a75488a7881ce080102b030c548014385f24003a,
  0x8001d300b8c4803008008e1001b6480047d691c0006080009517a1e08038b7319000d04fd1f0001e16d07c001a516ce000820800905027d8c804a080c2b300518880e81a46d800aea5c7a4005a080062b009dc8805a0800cb505787c801a080232f017680809a5f694c0054033b3401a061354401d21d4e40033e0a70b4006c080029501b67c801e08019c70333d0802e1b2ae4003c080147501014c800e024ac000460817a530027848008065c5c00640801acf003a5c8008081464001e08028490021d080b408274e50003b880640a36e001b210ed9400124292f80004080074f2145f0801e04917c008c0a73e40004080020b01d3f482820801003475770803c080101f05953880080814d730001e880100801e950148c88006080015b01aa548008080540d01ac6c8090080ac9d0001e4822c027c3c0038a6486c001e111fb805be,
  0x6b30340066055c8000782e2570000c082cff50006a880424c61c4000c905c7c0084bfe89c007e0803b810176e88032046f24015616e51801aea0e27c002c0818011000674806408004eb00a164801e08000a708000d3138631007808004cf0139e0809202cfec005e0c09c0011c0805fd5003ff880f405706001340804553000398801e080b61b005384801c28000030800043808495403209bc600006080158f00af6c80100801aad05c97c801e1e796800082cd4a8004c0804fa90316b0806c081c2310001388006083ddc500008480324d1e18005a19532c001003a80c00e408026650022bc80660800463020a6081bcb81088041c08c18250000508066086d98b00011c800c0934b400280937e9d00000c809257a73800b21b8c6401262045880074080badd009280806008010f11105408024cef068000a08262bb00038480120800a970045c080b6,
  0x8007f76dbb18805808003df42b38880568d3c5c004c0800ce3003a5c8080080382100d85c802a0800d03021ac08028080003b0800043327211014a07dba4000c0832a790000e4805c0800fe90010248046080008908000ad2d2a010026080a98b0039dc808a08006d93defa0804e080933d001b348018b99a6400100800fd3225e7c805008c5cc00460800acf05b038800e60d2ac005a32f4f8002e08213e30008f48002892f88000c08cb693000040802a0800257d4908c80041b94ec0054080002955faf480421840f8004a04dfa4015408007cf007d1c80aa080035900f2c8827408077a7005640842e586d4400180a12cc000a08000a30cd62080720200ac01a608a9223000050800c5bdea8000a21d58400560800f070343e8805e08023f9002934800c08085f9009504803208001e7080031301f82100880d2690000e290aac003a05bd4000480801543004410801a1583e4002a082c6dd000b78802e,
  0x80045d0090d4801019089c001e08045d9007248801a06160c000a080035b2429d0800e828fa4000605eee8001e0a58d40022080d069001878803c0819e77000e708012020bbc00083bbdfc0028080100f10584c805036b5b4000a4994b800123befbc000c083f04001e08000a7385e008044aca098011a080c0b50005b48408261f4400c6170728001c09175c5000030804217e884003c0515dc001e0802d6500139880540800a7b00acb0803e0800fef004ed48028064bcc002a15aad0001208001df0184d4805a080003b049908803008002b30213a880e605bcdc000c080035901c714800cc1ba0402680269340096080b82b005f4080a2080198100c774805c080089f18c80c80160802f4b00d8788038035bd800300342c800040324c000021164ac00188762a402761473200340080b8b7000960808c,
  0x27be0006a50c3340042c0ee0801280800b6f009f38809012ea38005a0524b4016e0801693000c08802a082fbd50001dc8042947c5000227f27d4004e080085f03fcf0819a0802267019dfc800a08039bb0056b880480803c6b0043688312080ace100342c81a40a1d3c00ba058c68024c080325d037e008042080008903c5ac802cda137c000a080223903cdb080140d6028001e0a2c94010608000670cf06080080805435036890805808006070320a08014081e8350000c8800c08006cd009160800c053c680018080027748eae8803c08576a30001a080360af78c007008017bf06087c801a1171a0003c01dfd80012080730d0030dc80064ee278005ad576c40036023278001e17f75c001606789001ce74a4d402584e3ec400d80814a1d002bbc804a08002f50166608060081482b002020800c37ad980282080023b0b6fa483a8,
  0x8bf4b000b850f3a0002c052708006c033ef00028ccd26000180800bfb03a770809c135948000e6973e40004080065b00252c802a08000e9173f4080260805c7d00028c8036080bd6700a04880d801d9c800280800aab13f638808c3cf61000ac0cbc2800cc08000e302ac00808c02d14801989dac68015630a0b4018c08021a10008d4800408000611fd25c801a0805efd0060b8831808001c10093b8812c080566b0011908024080943f00063880160800151b179d4806601a19000084101e0002808006fb003ed08018ad7420008a227b140006653340000206809c003c0815677002a94803c0be9c4000a1a3538001205e62c0014090d9c00ac25e8c403fe080cc23001598802e080033b00be448042080186715c7f8806c0800fad3eb620802a0803191090924805a081a7d70014888032080d15d0002cc80060938fa90000288084,
  0x5674000120818ebd0008bc800c08004cd0048f480640801f850008f480aa09203802200800b3f001938803862b4f800400800139116e988002080574d000adc803008014cb00263c801e4b7b58005e081eaf30001bc80d40bac24f000004801c44a654011a16648800ae032a9c00200801003059e3480040d1c340032080075701d6c0804c0811ba900142880bc08008dd07cc108204080a8d70001d882880802f27005eb8807043b198000e0804787007214800c082775b00006480280800107013e0c80504a089400160803d7505d2588074080007f048400802208150790000cc813e2ba34000200801ab1003d00803c01c88801ce084e4010000c4802808010c9002ed48012080092f01e5b88012a24284002a0801877216c008024030af8001808003a90051a88008024158001c08005fb007d408024100001149c45880da08552c00280ed2340486071688002a080003b0516fc8002,
  0x8034550101f88046080118311a60c80960800a61007620804403cc3800160826e690003848110cfbcbc01320801fe1000fb881b408066eb023d0080140a82ee1000008807c0c32a000b6080881b00139c80660f504800280dd688013209680400020804d6b00055080180800d21002840804c16d5c800de088674011a08087f70062b88032b54e7c001e0806d930010e88060080013908006cd00d9a9005a50fb5400040b57c400cc0801619042e1c83ea08000df0800161011c11017425f9c8004408151130035c0805a080015d00add4801e24d010008a0800d8712377c802a0804603001568801e080f563002fe480820217c800661262ac0008080010708001c914edbd0054080dcd500013480108f63940032080004f08003df09b1e100a8baf4d0000608016c3000fc4806c137e9c002e879d50002c0815f2b0000b8808455ca90004224271400040800b030038dc82c4082a2d7000d8c812e,
  0xb674800300800923622ed8803e9b090c02dab1af980050264c28002e01dab400540311f400380f628c00b4080692900179c800c0801a69007364802a082fa05000380810c0804723000f78802c080015b08005bf00c971000a0800ffd0f6e4c80a4290e04007e08008510cda68817207949401708ddd0c004e082830d0005788018085e24700008881540d3f80003c08025d9014b088014080110b028ca0802e80172c001e08b963f000078800205e6ac00282a2034002608003a9060248803a08007137109ac80380e8e4c02220800c31628180801c0800a2111aa3881440a89c0008a0ef6dc004a01aa3800a6080098f00210c800e08fe9a1000010805802cd00006008007ed002ac0802403dc0800e008013910014f880a008005c9427ba8811a08002dd0190148282080782500324080bc08015290043a8802208005cf0039848008980b6c001e08006f7014a688030,
  0x25666000402f54a0007404a2b80058aa4318000c08018ad0cdf50805408018d10064f88044080012509df00800c2adad8005a08c281500002c8108080063d94dfbc81f608024c50c57d8817a08009c7006174800608003a94e3d08801208004a905220c80321c3f100028b9c5e0006e08020b10014e4804c0a27a4003608000c503e880803209f5e4030a080c07f000ac8819a09b566f00001480943e53ec000e079f70000a080061703f6e4806c29a14400021f26a0000c081093d000e6880720d43d4001019950c007eacc3f800505f1d88001808065ad0057288004080038b044cd0806608000e308000fb031bb5004a080b3450092b080100cd9b0009805b100006a080801d0009b4822a08005270a2ba8805a0800c8911cdf480c408218b100009c814a081d111000b888086082c3c000a0805035001c68801208030710004ec80020800035080018d0bf8c100101213200054,
  0x80316d0029b48058080119b025fbc805c1f49d4004e080748900a2808046080003b08001f307e2ad006646ed68001a0802d0702419c8022a9bb700060a5b9d0002a0b5af40062080062b306f28800c0800a9f06374080cc081199b0004e8801071ae58002c30127000040801afb17d318806e08005a70048ec813006653400f208007e101fa98808a02d73c001e059b58004208092ad000854821c0bf71400a00c834c00d40800445091c6c800431cd7c002601e4c000340808189000318805408017090012f080206e3cf00036082b1ad00005c812026549c02269ac63800140816255000130804602cbec00607f299c001e0804813002718802003c4d800a008087cb0007f8804810e2b8000c1787a000060800101038c34803e041548001208003c7004114801c030dec003651c5d001320c35940326089f200060,
  0x80028d047e80805417f028000e087a491000094800608031ed0362f080660800ed16e62fc800a080150b0636f0802a08005770191ac803e063700001808010c1001f108064028968001e0801a23003d44800e08040a9001bb08064081b877000318807e0c6384019408002ef0062ec802a1d9e7000240800047042e78808408223270002e0821a06f23405e8084150300006c800808065210042f4801c6b6fdc001a08003e50081a0801809e71b3000010802aa22fec000c0845f9b00010c8010498024003602a9480020080193103d198803a1485cc0026081e9bb0002f8802808003fb00e80880140803a2b024e00801203dcc4000608002651290b0802e080013d0ca314800e09f60a5000008806401fc50003632fcc4019a09d36830000108052081aa5b00012c809608003a13cc12080623ddd2c002a0817d0b0001188340136cc8008a15ffcc023c0802e390015ac8010029214002c,
  0x1ac280008080ffa70007a880300808f9f00bee880340800359285000800c08052db005c88802a080048b00cb1c801a080254f006c20811808000a3032eb080080807b2b0003a0805207a6ac0030081da3b0002648024080f8e70030cc80080824df3000074807608005ad00eda8801808001750d70b880360800083080b14801408c81c00ae1b78c8008e0607ec00680e5624014e0801367001350801e080f88100014481220800a7f088a30802e080563900d1dc806e08006bb011cf8803c20c000002e080008908006170211d500505ec87c0238080010f07794c8030080058f00b7fc84f4658c94002a03e6980018081fa3900030880100218b8000808050a1002d88800c0804c2d01a1808064247548000801f988007e0803fdd04ea9480a608005d10d0b60801e080065b17ae1c802011c65c004e022fd8008201acac002a080025f36d0b0803808128000ac02bf9800320800d0f003dcc8022,
  0x8000b308002bd0e2639006e10780c001e1111a0004e0800f6b012244802e0812d2d000198801e08023b100267c807a08020fb0007a8803ab0351400b48ebc54001e080074b10c6208048837930003e52c60c00240807db700b3fc800a061158002a08029bf091b54806808213f100079c8096081ea01000098802e1f74e4003608019b1002e2080bc080608500ae2883f4080112d00f6c0800edc80c40054b3feb4000a0936a650000188008080003d04391880728a45ec00240801b6b0062fc81ec12f0a40094cadc1c00e002488400c60807663000ce0800c08006854ccbf880100800a8b0c84d880a808004a9383d48802a8a28d40080044ca4007008006fd0b043c8014089ff730000648018080700f00b56c801c080195102df9c801a07a560000408011c30090a88024082e759000270808408000b505af7880302010a80020080f1ed001298866c1ee7b0000aac8f540012,
  0x8003cb80665c8058080275f000d5c801870403400120825bf500006080020802e5707c234807e08001370800259033fe1005e961104001208004250270008008080010127d3f08004080015d00c6788054080d483000240800c7ee988002003cec8007808006f101cf88813608009a300e784803c9a83540296c4b8f8007808007273ef7688064080337f0006f0838a080102100648c800826cad400181156dc000c05164c000a08001eb07077080f00800ad901d310800e0803509031f0c80540cbdcd9000004803a080139d02afa8817a3a6a34001807f554002a772e60002c0821c53000a888004135b400044200a58000a080032b021f0c80020800b99215aa0800c08001a308002a1029a89001804032800660818a3f0002bc81ae0800bf50377d08428080050b005de0810001cb60007a0e323c000609022000e80818c2b0000f08020080010d074f3080340800f4d0025c8801408011050144408064,
  0x220390007c080095f1534c88008080052f018538801c08610cf000030805a080071f2ac084808403b8440084065fac00bc0e9264007c080087101077c810e729360003628a904001a052e80000a080d50b0006848056055640005a131fb4028c2ee02401be1bdeb800d634935c016a56bc780012b2e46400881d8cd4002a08004e109975080686ab9a000462a4ac4001805906400ba0800c830311708008081014b000da0806a0b157c00860804339008180801008011150412e0800e7e508c0010080037100fc0c812e08001610c2df8804606dac400c20800fa14e2d6880c6291dfc00580800a13034f44804809460ed000024800608061f10008a08020074c2000ac1bee68012808d0e8007843ba580462a7ed2400160e0058001e080013901403480f609c390007808050d5001500800e,
  0x8630ad000068804c0800755004dd0800c0800cf700187880120800cbb00729c80080801a7d12039480607308440064510b04000608009f717d810804e2184cc0002082c419000b90801c0283f800424176cc00060802f1100fd98806c521910000c3b5308001e12177c006c43f64400240800d032fe41c807e08003e50e15a0804e0804dcf00b91c802a039b70003008000c1810e10802a2167a4003285185800e4551650001808b88a7000020804e08006f100312480547add9401d20dae08002c01d2a001c808013c3004f1081b0080020993c110801c24ae78003008070c70007c8801e04053c003808000b50400e480040800a7b09fc3c803c35c274003c03d68c001801c17c004201fec00066080634300c1d480a408001cd0bd88482340f98fc005207fda0006c130de800560cca6400040801615006a148032,
  0x51c7c800c20836e030000c48546080a1c3000308801c0331e0000c080413f0003788044080933b000ec08042080958100031c80043f1c5c00440801ca300422c806c080050389abec8006023fa8001808041bf0053f8801e08002f9c02fd4807001a5a400360802e3f000b108012ca28c400661601a001200c7020014c0e289800b8785b3800c80804fb7027658804008003970a18c8801208000b5080013d3daf0500c0082f29f00032484bc100004933a07480060800e2703cd208008080d2830017b0800c08011ef0020a88078080041b741148806c0801675002bf0807e080d38700056c80300800e4b004cc480105b5924003e03ba38000430c030007234910400480824a4900083480360d1cd0001478546800420801aa70078dc805a0b8330009408005f30f1f3880740989337000020807e0404fc003427273c0092080c3e300033884bc0801147026020828808045a3005ab08024,
  0x804ce100419880f00830aeb000098853a1a004400483bce3400300807c9300052c8012082e34300019080640801541010428802a0806b9f01b93c8002123670008201e24c00062e842001200800061080022d047ee1003e08009071109cc80f008109db0015a48036080263500bdc880880800347010e78804e0320f40054080121d2387f480420812db7000480804a080cf790092748082095fb80006080259d051a5c805a0800c110078d8806608003f508b0ec81b60802975001d70826c08010030025d88408080019100f5c8804803d268001e0800fe90178248048080071f056f3c80044a799c0038021394002208009254f1430801a083d5c0010324a740032080092f00e3f88036080041b03913c8018120a24004214ad78001008004cf0242e88084d11330005c0da6c800040804a57007590801808023ad025500808a080007108001c103e45500780810c8d0014dc82c408014d5003f6c80061fd2c80060,
  0x12df44007e9b7288001208383a700039c80568b5e68014a0803ca7000f5c80b89c371401940a58e400b20800d550048a880a802f1180066080101f0021848002affdc8010c33a0e00026046d2c001e08026ef004988800c0c698000300eb5e000100bca00002c08024cb001cb8802808035510166088006080ef9f00105c807296472804461ce674008a2acd58001c08056e700081080060803ebd005e148006c607c800a408207170000d081c6080004308005cf071155001a0803a670103f0805808004551f50c080442380e8004e081f79b00007c801808007791c2bbc8256080026b03804080905f6760001a54bf1400040800f433b55cc800e02211800100800191089f88806208022310115ac80880800241006abc808c08007db017bfc80362dde10002808005cb010980805a0849ab700006c8092080008b0740a8802208198d3000534801e0b7d380098,
  0x8008510386808036bfb084002e080035908cf28800c0805efd0047a0800808000fb09c130800a362b440078d9d9c4008a3413e800201844a800520801a6b006564802008a974001008005a72469cc801408000a706b56c80040800e2f02426480180adfdc000e06969800be32477400da0800ceb041258829208d27c00c20800a39371e6080b403d4480046080c09b0018548062391a48043c0800c89406dd080600f9c90004430e8d8003c0800883003590801608001f329cafc800e0c845800042c1a2000c008019ab083d60800808003c702a190801e0a441c0036080d8a10005688034080011500fc008014be220800a00cf9d80006080f755002d3c80680757b40064080016f053e2c800e026c3800600f3398009401d7f00378080052f007800803008000530800065175261000e08040b102ac7c80a209c440003c0806673001a78800a,
  0x4446c002c08027950041fc814a0676a8023408120d3001ac08010353160007e11fea400120802441004080809c08df78000804d9980010081267f000f1880d81ecc78004a080368b05496481a4080062f0aee1482e808000b3922abc80100bf31c00ba081169f000228803208008f5001b4c80220802417001080805a08008cb003ccc8042046c980038075878001808163150018f880a601edd4005008015672d170c80184ba3f4006a080002f4b4d5880360deb6401aa080d7b3000438800203902c00461ba75801220800509018c8c82401ce6f401a40800cfb516164807c94dd54001e25a2c8003ed2862c000610fea00004080d69d00067880120449dc00120eff10000c1b21d80012327d1400180800239068dcc802405bcd403a408001e7007b4481d2031a7000060800fb501aba480240800cf12953ec806e,
  0x8009eb04a7c081aa08028f7004fec8336080454900a6808210080016f14cb20801408002f506245880ae0804cfd00307c803a08032170033a8809c080006b08000a3057db1001a0804e7900290c807608ac20700009080240824f2f0003a880140ca0a00018bcc09000120803b2d0007e48040033d8c001a03bd58005a0802cb300814c801c082626300096c80b60a6f40004822d470000cd616f8003a04713c00141077ec00880800d1f72591c800e303890002a080020b14c944803c02a4640040096d48b00000c80020832aa3000280800a13ffec004a9e1ab800420800511012c14800c080497300923c80060800119013030801808001afb4d400800a081f501000c84808c08001bb3402a4801c087259300003c81f2131748021c0800071319680825825aa9000200805035002f30800a41aa14000e08005ab0d2b20801e095927700001c80068ea878000c08011451f930080420800709009c148034,
  0x80058f05532480420803bb7001d38800408003e50078c08054080002f0b4048805a0e58fc023a0800e59732f908032080bae30033ac802a08002ef020968802204dff4013e0e7918026c702ee001142b4c78013c05c10000ba0882fc001825637400b47fd31c002c302c8c0036080899b0008b080780801d5d0133c080120805c4b01a57c80580f6cb40020080228701ccb480460b0d60002c0800821016e08808a09f284006a0800827144a20814a0802cad015d8c83d406743c0052080501b000780801408082070006b88052528b94002a1d856001b601bb7c00322b7210005808008c3333060802c08020ef0007288024080091d0710c08004134d4800080808639000a18801608021950018fc80681ec9dc00220a73b8006208032f9003c6480183e4cc400e2080051b00cb7080b608014e704097c808a082ad9f000410804e53c27c006a,
  0x80668b019024800c031de40028050fdc00b404158c00960769f800ea09351b500000c801e03a21803de0801b2512a92c818c13743c00620802fab0098e0802208009d900276c807a0243f800280801f750017b880c60800aed0c62948008304904001c1f641c002008005d5031ed4802a055e500006080201d0007dc8022080103f2636a0801a048434006008082fd000bbc809c0863c7300008c80221a45d000ec0804b31001ec882be08003f101369c80be08018370292e0800c08004bd0119e8805a08032e9000c54801a080006b08000951e87a1003408f7a8001e21af74008c0802363001da4804808096e500c43c83c008464810000ec806c2b4dc40028080283f0011ac800608054eb00036080c808002ab3f6c10800a081ed03000a74803c080023b10fdf4807e778068005a4388040024080005308000e527eebd001e0ca8f0000e0552c4002e081a57f0001688044dd13b00042,
  0x25848c006e08011fb036f5081b60802e2d07df0c81140233140082045d6800ba080013303a1dc81b80402bc010e152398001cc25e600062083d399000424800a082d0fb0008e8803cc5067000182c48a0003812acf0003c0409480082095ed400126add90001808000c7152d60807e03e3c40006080326f000d08807208033c1000f6c8036080500303afc8800c080063d03dad0800808100a5000c20804e270ca40072080031d0702a0866660777400104458e4001e06a27800b0aba538001c08003d1007560802a0803cc7057aa480560800115118d20801c158a780018080076d1efcd880120800869002f9480180e904c002408001b708002590345e500360613b00050090ca5d000010801c0801ec5001e4880922a3e8c0052080010700e790802003391000060811a3b0006d4804c08000fb1244ac8006080571f0032a0817c0800509003b388012,
  0x80c9eb0005b480e81c250400bac1d0d00318080177b0f03c081ec080002b145098817a4738bc002c0d73e4007257aa48001008001910286f8801850e938003e080186701bc4c8036950c0000645f3dd80008080b91d0002d88048080121f3c54f880120800581219dfc800a5197e001d608038d5006dac801208007b5003250802a08047ed013534802e0800ec343ed20808c0e9888006a992454000e2939f8000c083818300014080541d28e800d601ad84036008038e300777c812e081fff30000b0803a080102501e6e4808c08cf2c002e152da8001408325610002c08018058330004e3ada7c01ba080368b002a0080300853e0010e0803c8901cb2480aa0800cf100f2308022080c98f0007a48024080062300288c8030c9216c00561e49d80018080e5370007d880544867400052080481900efdc809e0824445000160803008002cf034580827a,
  0x8000c70a1af08012080268f0024fc803008be84001208030950061c88048081e94d0005288002080015d08002590322cd0034293e1400362a1800002a0802309016e548032020a580016080017f3dc01480c6768810000c08036d1007ea8803008344750002588012132084000e18baf8007008028df000e28802c0801993002320804008014e30242a0800c0809dc30006788024138e400054926fe800086843e8000a9bc6c40114080043f00ec1c83740800cfb0025848358074c940032262b70001e13b41c00520800a13038e5080966b79fc00320804fa9000460801c0c9198002a14fd0c001e0800b9904cc98804a09592c0082080013d016b0080500801bd90012e080ba125944003c331ae4005a2bf8400004080210d0498788006080090536a2cc800c0809ce90014ac8002530b90007c78f28800480801ae3003408804a0800fa34a8ff48060,
  0xefb58008808845a7000138801e03414c00d4a0b70c0034376794004e08001a508003d7008ac1001808001b70800373044551010203cbdc001248730800020582a4003c0807187002a7c80340800c5f98c544815802db2401ba0800a990113a081560815073001b24802a1a4a2000140808f2300276880040804be3027990805c56d8f8012a0819f75000c248156080883d0029b8820008001c90196a8807e0813e9b000c5c800c04b53c005a080052f2e8d30800a080033d0a2bac81a69677f000340b0628002c080010111fa10803c0a5602b00000880340802225003b10800c01be8801507750f8004a9cb8c4008a01c07000041c7aa8004e08236a70001ec800801acd400ea3c7c2802040800f5b048bc0800402db88005a08076b700077480ce76fd18028e08142b50029ec81da0800ac109509880520801e4d002454805a08197690003c080027d3a040016,
  0x80075700e584803aa5ed300008c0c44000d20803067008ddc800c82eefc00821000011080003d4a8801004808016f907e99082106b7c9000d2d428e4000e076f90001801bbe0000608011ab04affc800a0817ee100024080742011d800de0edd7c0066080c6b3005990804c9d6bd805ee080254b015a5c805408f67c000208002bd17d8508018080ff2f00038080541ee0f800340860dbd000030805001a930002e0802a2f002184802a080098fd49a60803c5d98580030ab8358003e96277c003a3ff8b8001408000a30bf1d0802a0800617013774812a01d088000208013571111b4801c0800f7f00acbc803208a7f6900002880520ce79c001e08011a50028f880120769440026080003d08004cd03a899005e289044002a0786d800a808054130004f8803c1907400024080031d03d908801808006fb02adf8801403866000642829480050,
  0x80374501a6f081f008007550258308014028478009c080c88d0025d08016080009d109f74800208089ef00614080dc0801cc90010c8801e0811d3b000ccc80060800053159b4080140800581014b18817e0822b6700008485c0083e4110000ac805a04be7800044c9b60001a25be24002e4df0d0000c0808a7900a608801202d1a4002a2eac40001e0bdfcc00088e5904007208112e5000430803608030fb0005cc8088a41894004ac1e500008eca11240026a015580048081113500011881020ef08c00de025b98004808004a3007b088012355bc40096080021d0320c880a0058bd802280800ad9004cf8849233a3a400140800f4d02528c8016080c86b0006608036084709b0003e4802c3d97cc0006080017540aa50801e0804c010013b480240802fed01d66c800a080047f08f298807e08004d5097284800e08004630a4f20800608010f14fb44c80460803c0d00b1a88002,
  0x802cff0a4dd88006080010701734c802c08017b300127c8054738e8c00120802ea3005de8800a08000c701f11c80aa08004d508b6a0801816e910002408018c1000a7880121e24c400540e69bc004608001750260d0823001a1b0060a023874001a08c056900003880061748b400045f5914000e080c8270087588006ca09e40004085c7730001bc80b408022bd000a5c802c08e40c003c08025f901466c803033a8ec00401291a40026080138b0038808028365cd00038080042701afc080520802db5000a14804e24c18000380831ee50001d0804c08207a90000788078080281f0174a8807a08001a32b11d48046097098002a084dc0900006c80184f9a7c004a08036af01e5b0844208012530b345481a00820f4d00016c802e08006bb334b30805401f278001801dfb800020264040024080013715366480180817f83000584800404b80400f208000e9017ed08030,
  0xd9c670006a0a925400720800f290076c88026842cb4006619ac2000100803a6302e6808018080051b005c10806808024d9049280805408b2fd5000068803a12e904002a080b7d3000390810a080055d76b764805201f428024e025d3c00ee38c2e0028a22c6ac036c08e3baf00002c8030053dc40028080914f005d548006080560b00fc18800e08f59400460804a23005130803c247d88002408006fb0645308038080c3130009a0800a08003352f7324801e080035f0a7bb0802c080698900042880180b2eb71000008801e08020e300395c8082080033793cc78800c08006410045908038080258d0008c080843d1c98012a0801cb500209481580803e1101810c809402e9a4000608029a10a0980811ab92c74022e04797002d60bd69c003c080109d003c6c805401ab5c0068081565b0010c48048027ea400d00ad1fc00086eacbc006c0886da100005c8082,
  0xe6088000e0800409080041b0046cd0042491668004e08395270001c481660e2c2004ee01ddc4006008000e502dff480401c28dc0032039be0001207187c01020d8688000c080004322556080340800ce5007098801e08194810001ec807e08205390000c0820a1f7cdc00360805da90024c0804a0804e67009a0c80100801ea1002dcc801a0296f8001e01aeb4006608003df02f2d08006080513500e99c801605f3e80012080002b08002a10a4a8500426ef850000e08042d300154480061e2528001801b728001ea952840006082630000612014c00580806493005d3c807ea5655802c00813b1d000a8883ae02b62402a60801933000ad0805e08028c106969c801e0800035371628800c08250f700006080140805d310018e88046118eb4003003dc140002027008002209c774009c041a0c00080800a39037aa4803c08006490a9804802a,
  0x8053f5000bd8811208002874de1648008180000582226c837813ba04041a0800ef9138e808042082b495000074805408007eb00eaf4800a08001850f4440805601aaac003c08009ef0093f4804208015c501b8c8800c037d80001e080a8c0010080a24d005e14801808019fd0807fc804e020d78000c081ee4d000cc080620d3aa400340803df30269dc800c081b94700027c80b41374e4002408d873f00003c80b40819b2f00047480200fada400be0800443005b38801239b19c00c0080006708000a304ca35010e76c6f801c8627d6801b20802e19000d7c8226183b28007e03180c0024080160706fcb480683a5dc4000c0802fb3007d3c801e080040f560540803408000d3080010f01fc69008408000470567f0808a0b82fc000c0580a4000e0307e80006090eb400060804eb50327d0800408c6a0900001880e0cf7ce8000a0a0c78300000c80600355bc007802832c001e,
  0xb641801fe08003772f27f48002532cb80058080346d02b54880184f1328000e7447fc005a086929f000058802e0800dcd0070d483ce03ec90003468c658000c0800233140e50804202b7f4002a3bd19800026910b4012008008ef0042f482a60a7df8008215894c006e08098cf009508801808000673911a8800a080058104dba480300800119057ef480501638ac000c6e6ccc0042080078d0b3d888040be7d4800060836dc00de0718e0008c3fb5880438709018016c08000df08001a501128101345afa5800280805a6700be38802608002696b57ec80284e6eac00360f57c0001208000f11d604c80300801945002454800c0812f9b00072c807a080007106a490804c2331d801801a2fc8001215adf4006002be840014521eb4000608000d313228080220804357000dec8014081b3ad0003a4800408001196209f4801a,
  0x3296000a86556700006080031d00719c80605720ec0016080044f0414488012082d06100021c802a080aac9003d20804eb4111c001208002390118e0800c31e4080036abe01c001208500390000a8801a0801d7100088c8028081eeb100060c807e0ee068000801bd88000a01ed2c005a080010f0800137124b61007e080065b00776480540244bc002a08009770337c880da08133bd00016c83e8080080f0c8c34803008054e9001af480020800c95002680801290f52400b208061e1001ed8801a167794005a0808c5d000250801c0815841000588802a080158f09558c80bc67c91c002e40e990005408320b70000a880442ff08002b2080062b03e29c8160b372f400262d9650000a0968ac002607e830004266266c004e08069c1014bd0802e0800fe9001b3c8038026abc001808015910df99c800a0800455012a808014080c09b0001a88028080017f0150788048,
  0x82c98300007c804e08007612747508078081a53d000140803a0808735007dac800e01b5f00058080010d09ab00808c0804a5d01c8b8802808009552504b8802a0421d400420801393132fc080480213900020080683b01cfd08034537828012c3e16f005ae04455400426e9ef0001008863650000f08018080004308002e70c570100300232e0003e0864bc00420826b85000e6080fc086178700009880701264f8013e080295d00252c8024ac653c000208000e5413c00807808038ff0037f0801802dce0003a327294001a04d9a80064080127305c3708060078f30006e0800209255cf4802e026ef8005006fa18008a9f767c00400801b370020f485f008392402d0080ffc700013c80580820e9700102c80120800dff050790802a08002ef008b74803e0800e17034ae0802e080642b00035480140800067504fdc8016080008b08001a53763b100301423b000365be4440062,
  0x803029000800801608023dd00111c80320800407a5b630808e08054710366248020080cc6100469480fa080114707d3a08056918b9c041e327ac801580800653046108809c0802429002db0802202b2e4000608001f3bb5f008024080004908003ad0fe0890068080028d02d868803622835c000a19eeb8003821a61801a2080017f08002f50169d5008008044ad001c0c802a08012b30094a0802407ff2800c40804ffd00057080ae080429d000c3c80784628ac000e758a88000a08e6dc1000024802408009430038648038021a6c003a2ac0a8006e080d69d000814819203119803101c9de8020006c368000a16c254001e080010108004550125e900a2b41df400a808000a30bd54c806804742c00ae0801421001f788016c441cc0012088dbe1000048805408080ad001ec0805c3ff878008212ea24001e04f63800440800d3d001dc0802e379644012e1da53800de,
  0x8013c3004204809608007c30b17d880040800923007470818c08000a708446880124c664400920806511001cd0825e084610b0003d480545392f4016c0800175021dbc8056042b7800281f8888005616588c001e08025cd010bd08018075160007208140db000c34802a08031090838d8802808012b525fa5880020ce4769000004803a1b8fa000c608343f300042c8122080249b005cb080700467d0005c0811eab00284882280801b9100d838808a08004cd06319c80520270f000302fb1d00048080035b6b7a8080244846f8002a4288a4001ebe6008009c1c3e3002306b90f001ce0800e570033a48030151994002216e870000c4b5298000e5d6d24002ea4c1c0001a0808dad00033481a265881800e0080727f010808815a6a66ec00141b5c3c000c087ceeb00008c80220850c57000210804208004c10636b4801e0446100008,
  0x8020e7002528800a52cd7c000e065a880016058b2400261e6110003408016f92125c880360ffdec00080801c4515ed1c803a01f60800500985a8003017cba8002e023afc00500887821000094801208043af02add880ee0801f99013ac4802008177b30009dc801c4ecb04001802477400380800c4100328c8018344f440036080062b02e86881682c7a4800480800337014bb8801608057010005ac8026020d50000a10a52c00020801df5001e68803c0800137025fc081480483f0014c08149db00186883ca080900d0006fc81f208003fb0508208044080006708000bf043df900280800925001998802c07cf30006a080fb8f00147c800e080024b600d00801208001010206fc800408028810014c4801eb820a800620802287000fac800a0819fc9000240802061fe8000060253b40022081c3000380801613018740809a0800805003654813a0840b250001a8802a,
  0x5abdc01880801f7b123d8480d60801a7b0043c880020801ac901c87c801208014750233b0803ca61ed800a0080060dca15c8807801c1b80084080094d044ca0809856f5d001e6080bb690006d48246080610f0063888144080ba0d0007f08010081c4a50002d08008d686a0001608010b100f03c80a208613b5000150801408270a7000338801c080035500717080180283e000540800f535888288060080a12f00d7e8800e0907dc001003cc54004a0804253001448801608002950f945c801402bffc0076080156b001668801e598d1c004a94bf98004201afec001e08022730106d8801008005bf02305880060813b2900012c804808065a10046d4800608001cf08002ab00edf100720ce22c002608003d700a820800a2d0384006e08000c5023a50819038d15001d409d1c7d00001884e6080188518ed6c808a1000017d45008802c080854b0076f08036080028125b44c80540821fe900007c808e0800cb500c0008014,
  0x728e48004208005270ffdf48042326db00018b3438000240800c2508e558822608003d711457c80e0082a523000214810e0806209000c5082ec5b03f8002408020470019b0803e5c006c005a032b40003a02ddec00aa193628001803e108002408baeb700008080100805e0d0043208032080531d016dfc80240dada4005a0800529074900805808000610800199084e110006080036d03c804803c1b2fac00120801ad50037f8808c080ee0f001c308030a356b00070080103901b0f0806c08003f5006b58806205ee7c006408d08400ae080095500c87081a008689002aa08019a9004fec82de2efac000d008a97b90000608032080030500c23c802e07f7a00002ae88dc007c0bd6e40060080043f067854801208000e5d8e70080020800be10214e4801808013f30f42c480300800a219879048012039f08003c08013492eb71080585a2fa0005c0802f5103b2b881ba,
  0x37034002a080003b080043f07c1f1001808005570d31e0800a080310900a23c8132080309104b9d8808401fce000240800d8104b6788002080015d0191cc8082080621d000870801e62ac3c001808006d3691fd4805a4707f0001459bc8800402989f8003e1fa054003a0820c7d0000a8800c08000490d67408036080035b00bb7480300535bc006e08c0541000038800a1a4b340026db33c800767f782c000cc2874c004e080f4db0049f88018537048003c0800d2b0109b080f6083b5d9000174800c08005db266a9c800e07d3b0007208007b5001d3c81540806689001974823c0816b77000dac8118080cb3b0001a483c80800107015f8c800430cbac00080800eb900ae74808e8e1838001e080017b04164c802a87427800065f238c011a233b9800481651f80042080035f6c20dc8012147e10000203857c00360800137080024100c6a100300802ac50358008024,
  0x2d90c800a20800bb700526c80a20800d850075e080280265b0006e08014d500956c807010122c006008000f101da2480261e726800427ef55c014a10fb7005a40351a80074080078b00ec80804c03919801020817c5d000e3480c00800871002f94803c080125f011cc4803201e848000c0af7b0001618eb5c0008080139d00131c800c16b79c00060801091005b9080644e08b8003001b528009008002390071888006542c04005c653f24001e04b6b800160806db1004f44808c2e503400340833a5700009c800808a2cc004605dd80001a089a0b700003480782e6bbc003604be90003a080036d00567c807a87b6380060084214b000038805e080361100a74c809e241a30003408004090800949003e29012820e1c801440b34b004da0a613c0168d85bf400400800fb50337ec800c080acf9007d648008,
  0x80dbcb000e208058080017501deb0805a0805dd700165c8056278290000c1d1ed8009a07313400d808023f3074c34800c080661d0013a480380290ec006001d20c001039b3f4001208001851de7e8800e0801f0d0049c4800c0800b7b23831c80220c7f50005c48573800a8080050b946388807c043c500254081589f000aa8816208051b9000bb480fa0806bbf00027080380c970000b4140d08002408043250081708022080098f03fce480d4080704f00399482da23a870009608001990281f480120800049080008903c8a1000cb07318004a080b7a9000a4c800a046c20002c4a08b8000a0226bc003208000a302dfb080601721500058082934d00006080840807f4b000768827c080002f08002590ea7e1006c084d15b0001f881f4088aea70000208082080d6ed0002f48042131778000602916c000e080080f0035b08054a9bd58000c43049000ac09c5be30000188038,
  0x8004ff0047a080380800c07007e5080120cafac002e080006b047f70800c080188501ff68804a03f40400d202b72001aa04063c017a1186e805a6089183b00002c80041a4bc4006e143798001808077590004288052080082100816c804a0801fff0ade4080160805e1b00092480120803497013ef080202404f00046063114000201e260002808019810038d0805a0801e4f005cf480245ffdcc000627adb8003c0529b0000e08145d90029e480ac4a0fc400020811ff90007e8802e08005ab00597c8048039abc003c0254f4002608065c50008c880361396fc00780801993073b9480a86054dc005201f78800320801b91001ffc80c40810d2d0001ec84801c311c023010000c502515c801ea1d470001c08007cd048498802a080046906075c800e080bd190009b8803c08004a37a1bf0807e1fc2dc00b20831a9b000090802009e1100018,
  0x800e270c2364800cbf7e1c006e7198a000f4068aa8001404b670002e0ae3e4010e08003df038dd8831a082482f0004f4819e08012b300195881e408008f99a6260806e0808641000394802a0806e93000d10801050f730000c08000a308000ad1aa40900780801c81132498802a080c4eb000804808c0bb8c4001c2825640062080f911000be080a00801ef7010c20806608046d5004be4806e0b4ea8004e08f5257000014801c023a54001401ae0400a008042c500105c8002080268102cc18804e082825b00014c81e4084b64100005480e604b26800e808006bb0a6908826008e493d00006882bc08021f1004140802608d869b000064801c745d1c002008001b100907480402efa1c003c080240b0f90fc80140801dc501abb48006080ced7003a7080cc085b580058081a0230001f880500f8a08003c01a8d0000a6b0a2400060800251016c50802a08009255fc97c803c0803001097f2c8012,
  0x80fbc30001b4802408447b300004c807208034690004c0801608091bb000ccc80122cb770007808000df09a980801a0801231010834801608212b30001e080f0194c4000321b2bb401540804b590248c48008080037300a0cc801e081e5bd000658800a0800dd30136a480480aad0c004e66d3c800380812a8013e0e393c00b408008cb4cad34807002b16400360813c0f001578801e08000b5050a848036082aaed000360800808036110048d08028080045d15ae00804e0325ec00320800bfb26b900800c1dd5f8007608013f3012fe4819ed55f40036e08002a5029dec805e080013d08001df00d7b9009203e684001e029ba8000c080970d0007f080481bb860005e080010102cc4c816404a40400e4150f4400060800fad01166881148b90a0002207bf24002c08006d301cc048070088c2c0060088e86d00012c8036080020901b7f8802c0800eef0018a0802221ed6c0024,
  0x642af8006c082ce87000090802c08052c3026fd880941157100284086978000a0800f590215f48026080011507ac4880480235e8005e08016e504cf5c8084080274d00828c800205b2b0019608024d7014c7c80020801c730316a0809a0256a40014aaba6c001009c93c000c08016d90064a4800c11abf4005a0808f1d000300801ed0790400508b36dc020208004b100306082ca08032f3001e248050286934002a0459b8004204e764004e08255a1000bd88040be73880102da0d54001e080059f0bb788802c20c660001c05aaf800c60215ac031ab2f5c80022080083f0b148c8006092a75d00001880080800c910019d880a808004cf0033b8801e080075500643c8028086888d00021c800e032cb0001e2f695400120800e2710b37080121be7d4018008002650132bc81e698ddc003c40804aed000498801ed854cc0008,
  0xa4f3940026075e3000065082ec003073aef4007008005d500a0d480bcb03384012a080594d00034880b6080337900406c80460800329429420870e080a9d9009b34801e0b5b780002080060717f9bc8022080060d042000800e08139db00041c8006080050b004738803c08019db006e20803c11f588002e0800137072f24801e0d6650004a080074f18f65c8024082d70700008c80180800335011ad4801c2d6f9c002008000e30c512c801008069b300f6cc802a08017f5001788808c0820ec900034080245c41d80196081ac0b00009c8182080ee63000668801e449b340066080136d0697c08024663f380036a2502c05ca080ab9d0038a8808216d9dc0006081fc1f0000788030542898002a08004a3076c14802a08fca1f00006080120f57e4003c080023b404cdc80620803b8100940080105669a000300801e8f100380800262369c0006ac2010004608005933e47d4801e,
  0x26fc4006287dc280030080ddcf007108805208035b700173480180806d3f000c2481aa08003f50586b0830e0800b9310c22c80fc080277f000aac8114080083fce935c807c08011c304d58c80e0080050b01173481a80802f4100456c8074c30d7c00ae0803d2d0624b880460802d4d00093c806008034010005c4800e2b03a0003c327fe800060461fc000cc0a184001c0284ac000208000ef015338800a080cf190016bc800c08008efa29e3480146d907c0046116aa800321dad4c01a246500002b2080061f3a5f0c806c0809a750049bc84500819eb300051c80200dad34002208003d70052e08024660df80072589adc0098080062b003a84801e6273e8001e56e514005a1646a8001801f1c8001896fdd800420b1fdc009a56790000560802b7b009afc808a6112c000a00800d1f06a8008006080e2c100096c803e080588d009bc880be,
  0x53e55400245a441c003e093158d0000288054144310000a080976f004884809c22502400360846b290001f88018dcbdc8001870c428015008075770045a8805c395a800030bcf1e0005e08002f50566f4818634612803444ee110002e080be9f0006e48026b2e848002e0800e95002eec801a241f7800a60800823356a248018195cb4004a022bf8004008051a10005b8801475236000160a893c00300810e49000204804e070878011695a10401b008024a1001e148234247f04006a08010850f3ed0802a1a4d140032042e3804c008031ed016cc8802a09058e900003c801e2800005080003d3deee9000e9dc16c005a0a05c7b0000088006a7ee14003a3c790800200800455006c988022bfefa40036080380b02de58803c0ad1f000860dd08c000c2c45cc001c4071fc002a08000df127ec08012,
  0x80d1e3004e78800204157c0058084855700041480b0086b80d00010c80460aa5f80054081f303000ed08002033094007c9ea83400d20e7b7000320df064004608a02590000c080480814be7001770804a04df5c04d47a4d2402164f844802b20802da105069c8030be649c00100803929000ad4805a500c70006e40885c0016080136d0689e8801e103efc002a08007611a1a98801408000d32ae5f0800a0801edd07cf8c806c18da94000808001a308ee74800a08003a13646e080360e39340006080138b321d6880142da0400010080003508004a30937e100383207d000340801645008c88802a09418ff00000c8042080135d00645080200cb8f000100803d91015570804808001eb076200804878db3000200a1b9000c408015d70018d88084080020b2903a0804e1378ec014c0800cf700a054816e092650001008016c30212708086080098f0173fc8004,
  0x45f35c0004080070902568c805a08031190034b0800c0e7df8009c0801ff30014a08002080285d0a6c6c808a13d0a80102af243c00c008002f500b1bc80c60851e63000298827a1398fc003008003972d765c803008001190599f480360801183046d288134d24d3002ca08059d100043c801201de1800160800a3d743cac803c08038410046ec808c0c40105000004806001e884000a080238f080c2880320802d070043948004080024b0582e4801e08002a1005700803608233710001bc80060805a13007548804e09fc76b00000c80bc1b4ff400040802a0103f414800e080122b009e30806a08055d902e68c808a1d9d7800b40800e351b1500821eb5c75400540803ba5063ea483b80804dcf000d5c800801adf400040cec040002226310005e55b35400181d32d400083b67bc00120803275006530800a2b1e44011c5b3e440006239fc800100443280030,
  0x803f0b058cac80100800b51001eb480025f73b8001c175890004e08033d302ef448066907c9800c0036108002a102d8c001a080184d07af80800a0800805006cfc8014080061700bc0c80720802c570620e0811808283130003f0805008021b3000f10805408086a70001e88022027d740038150cdc007017997c003603cd380036080170f0104c4801e0800a1f43dc40817c080189b006db880ba14a01c0262081668500015080f808008410032208010027f00005408016e5004c988002081ad590001348004080094fa5d404803608007d3001e60800202f90c000a0800377008538800e08292090004b48028080a9430006fc801e0a09e000022d3764005e262da0001208005ad005544804808001f32c36f4808021c7c400fa080546d022b188332081843f0015f4801c2a147c004a08000c708003c7083f99004608009350ab0e4800c0808ebd004b0c8044b084540046080cac30025b08092,
  0x8002b3006f8c8108080198101316c807e01aa08008408001752c87608040080e1cb002160808003af6000461250f400120803847002c10801e080044f0e1f3c806e214c88039c081ae670002208018035b7000f40800d0100feb880020805bb10016ac804608067030180188026027224005808001512e93d4806c8af5f400320800cf7062300800483b038000c0773a00008a04090002805da800006259074003e0818f550011a8808a080f7bd0028cc8052068c400072082a68b00098480260804ce100035080300835f8d00005084b00cbc500064a05528002c84e8300058182580003202959c035a031448000a080006b0800125108a75002a08000e515a800806008018df02f7c08048080033d995f70802c106778000a3ddf1c00320800b116c1be0800a0a7aba300000c801804a2bc006e08005930edd408016148b9c008a432180001a,
  0x4df4fc000eb46ef800600cffb80064080775f005d60802cb2e0e8003085ef58019008000ef01add8835c093a30000a08147a100012c800208044450402e8800c0b3e6000600800335cab3e0801c063b5800180495d80006080017500af5c803211b8f800240801933001580801808274730000708018080095501322080120801537104d3480180800d011c9d84809a25b3d8009c0807027003ba080320802ab90058f4804208004ff007fa8804e03dc9403ea0809a4f0016a8803a0594b4005006f3040010080ff4d00069c8018080051579049480380fa8ec0004080698300d71c80020c08c800229328ec00600be97404380800029080010d06c53500ae0802af10437588032023dbc001c19ae5c010e08027d10020a080382c25d0002808000d301a6a0802008016150510e080280894d3f0000f0800e0805761001064803ca12f0401308b75ec01f4,
  0x4f212c01dc9f275c00168f379000020bfe0c001c95c5bc000608000ad08001f70196090014296d4000164869e4006e086a8ef00002880404d4df8004a05aaac00246cf10c004208007cf04d198803c080016104fba0812a080001d60b4b4c15e4652b0032203c0b400bc0b5cf40144374ef4003c080276b0d4d7c8058336f6c0018080746b001e9c803cbf102400120802047001de880840800e27220e30802c080151101cfb880180843a0b00003881b6ab3d94004608006170035708018080320902f6a0801e08002dd02f0c4801208216ef000480806241812401fe328840003a080135d041e44811008012c100312480b208002f50054188002bf8e340034459c24003008060d90051cc808408543590001d4809227b6b00142080178d0cd17c819e08018ad004530800808003f1003b00802801b690007e08264d70004bc8042488fd00036,
  0x803761000bf4800c08006551a9d9c804208533410000a8800e0800593431c8480580852a8d00021c80260d5e90007ca982e800aa0bd9bc00120814c45000a0080c0080063da7fc808046080132733603c8002080038b009310800a3889bc000606a59000483ec7c000ce0800371040a14814a12c79002fe1699a400da08104390000e0835408006550b3818802202a8940036081262b000fd8804408015290057808022364e24000e0cb3200016080018526997c800c08011810395dc8006080cfb50002708006080799300bb8c80420738c001da0e95a40056080009706982080125ef28c008450ff14003c0801433006554800c18ea74000a080075501f170804208e884003801b674002408f3c2b00001480283da0f40174c7020c00d8050724003c0288e40164095b54003a6bc6b800d408012cd00e21080d009705003ae,
  0x10e61400541dd5cc0016080c55f002d18806c0873867000030805005395002ce57a0bc017a0f80a0030608098c9008e5c80380800de700325c80701908fc000e27eff800220800bcf0073ec80145e9db4002a08000ef019118801ec7e23c015486a5c401bc08106750032f48008080534b00edac803c02969c004651136800320803ae10007348060348a6c003c375dcc00820901d470000188114080003508001a317cb51002c08003b9008a5880661e489400760469e0002c08874430000388084081a3cb001d00803c081f2ef0012688018025678007005eb78000c0800623013c2080068bbbac0014451b1c005488880c017a080024b0185b08046dc37dc01b2021b2004001f3020000e0808ad1000ed4804804ba9c001c080359900446480922a0fe80004080036d159510814a030d74002608001af08002c50562710046,
  0x3ca50004a080020b2a197c800433c51c003608008410f0a68802a092c1c001208003fd00801080060951fc00780952ec00ec0801e95000fd4801c60a0d400020805dc7017e408058add6900056082537b000b14818a0800eb7007230801a1575a400b80801633000a2c82d8080058f023a6481b608883250000d0814207ce0c014418eb44001a0801a11001db0801c08000e5033dc880480800251006e28805c08c993d000070802e0812e270043a4800c16371c0020085462f00010c80d20810769000718802808005ab052b78804808963a900001880140e7bf0002853ece000320800ceb002a14813c08005d100756c80e079970c02c20a5000002a0244a400aa37e3680016080954b003eac804a08b114500005880600cd6a8003c0819051000b20800408008db027288801e3165540068080564d0006bc80060e6cc000a0080769f00060080b6038324006c,
  0x4cde40468080024100ee0c844a4894580028258378000208006bb43a56c801e3536a80012020f24000a080009d08f640801e083bec00600596f4006c02289c001222774800122ccd54000e09f54ed000008800c08419750003b0802e08007cd0d95e4802628d3c800044fa340004e080179f05150480681ad374002e080150b000d9882b208008ad0249b481760800fd3441f58807608223ed000bdc81d611e3f0004806fe8000b408003290372c880ba080ac6300143c803a45cab0004208001cd06b2bc80ba082e64b00016880547d9c1000440800503002c68802805a64800f207240400040803835048d7481100800b7b47c2b4802208254150005b881be08000a301642c81e00805b870012d48046101760004e1000007a805f4802c065d3400820801ee30b1498813804b0a8008608e8ec021c1c64540024080018503a1b4802e,
  0x800dab011a9082ba28fa14001e080043f6c71e0802a080013302354c821a080a691000168812c0800821885540805008448690000a08070081e3d7000e40802045ae80007e08043390032b4801e4b2f08000a01f7ac001808001df00fb64805a08022a30060f0808a08012c10019ec80206178dc004e08126000a20863d2500004c80460800dff56feb080380202600036080101f00a5ac8120080031d01c2a4810c01da2400c604185000f2080290302506c8396080010d080030102894101b408025f71087f8800e0ba124007e08260b90002c08028098d300038042b80000a73800c009e084364f0004d0808808001e708003f501e72100260801a1703e464800a0546c0000c2125f800908e3998005608477650001c48082361818004a56ccbc000615378800040350d00018080602f0123008074082cc8f0008a8820214a3e40006147348000610b75c0008,
  0x80050b3a4ea483c008136c026a08013ed002ca080c008029650009608012080025702e494803c0812ed100066c800e0800517043b68804806a25800120802c230014fc8048083260500005c80d604c90800ea2ba5740032080fbe3005480802406d7f8000c6d952000364808ec0006ccf7b8002a08005db0c059c806a0809ce90001808056080d5b9000194802e08015b503a3688018044bf8006e0836a0d0001ac80d2081dc1b00150882a4080052703e580809e03ba34007c08002e710cd9480a208004fd0280f883304633680014033b80008208001a30140dc80725c1858004a8fb96400360800a1300398880c6081545100026c803c081ae03000adc800c080a4ff004694800a08008151d80c880b40a0b00016e71badc00aa080303b00f2f0806010ddb0000408000591456c88086080086901383480526ce658000e21c8e400480801ab1000ba481da0800407080079f0063c90094,
  0x804b070057248078080a27d000edc80504f79e4000c0d18ac0064080094d0b1714803c0802fcf011cac801208022090c81a8804e0801b230033cc802608000fbb7d57080700800eed141270801201ab14008c0802c570006d4802a1a7f20001808001af013fd08018081ec590012408034084ea1f00007880304a0dd8005a3aa67c009c0801fb500b0c4817608006ad026e6080460dee4c003c080006d08000df2dcbc50006080009708000b302bcb10446080092591fa44802a080002f148430805230135c000608004d5006a8083a206f27c003e08009ef024f40803c0bfd88002a0817077001e5c80161cf998001a0800b2d008df4801c371154001a02f57800b2081a5c3000dbc8014082e2df00020c809c358a8c0036080006d08001750788790012ca6174000a4833c0002c0801e6d08b0e88012080245f000b2480b2080008b03f2a080503e3b4001ec080384705033880709a6b780060931908014a,
  0x80033d007a948090080138b169e6c8050080028108005c90078ed001ccf0aec00202f8a0c00220831c5d0003a880b608025ab00d44483d8080043f00dd6c83840abf1c0076206a78000629e644000e0800acf0020e0801608009f700741c8054080015d1d3a24800c2541e400b40c40a4001e02af3000443145a800180802363004048808257831c0042100004f28fcb0802c0e09d801cc01bae0000814ec9000b40d2c58002a2ee3bc000a0800175a02540801a0803b530009dc80100808fef00660c8006080006d0695a0808a0800eb100681c80c2080065b049e2880fc0801147001330842ccca3d80094030cf0000c0800133039b28805a080043f00b1b4809c027c0c001a08065fb000a58803a080011b76f26c800c088c14001e0a803000301000d85006e7080782770800098158530001011391000b40e1078003214bd740070,
  0x1aa5c004c08016f914724c831a080049d004e5084480abae0013a08138b30006c480100ca044001423279c003a25da9000600807f15000270802c141538002201b4ec00060355f800365976b4000c0dc50c006086dc9c0054080010f1b8c7c804ea4ba40003201e58400420803e65015d788010081a771002118803c08000ad17f7c080380800377005870805e08002c505e97480627b48b0000608112b7004e1c80181977bc000608004e156be08804c0800e350590d0801e08d97b900005480180869ec30001d487ee4455280006081304b00371c801872b52400160800b932c04c0801408021c100a3e880900802e1900267880829955a400184a70b400660800071080043f06f889003201fd240036081f8c500080880100c85c800260809d150012a480720493a8010201ee24000a53fac0000c1e3558001e08008590667a4806c,
  0x800551120cdc80660b1178000c477dc0004c080024b08002bd015b590030080038b0576d88002372c74000c98580400109d6bcc007e0802d3b00327080bca00ef8001cda7d20007808083a7000e1080120800e5714b52480422befd8001a080006b08001a503ec750040bc3544001808006f74cb35480480800503c060fc80fc080715900114c80b00829807000184817412ed64009a0822967000a208036080028100717c802408012df011c3482180801a2d00132480302800fc002a0800ffb003fe8803401fe60005008081a7005740809c0803fd3001378837ed1846c00be08003358455b0803c080040f66d3f8801408024430431b0801008001610800269047b510006080389900048c8032080112d35c560800a0800059080025f02ae1d00aa085644f000088807208026f5000814805208000830f4fb080eab3e79400860336500036081f2130008ec804c0808e73006a74802408146a100141c8056082068d0002a8808208000ad032eec802c,
  0x800209080038f017221005a0800511008694802a05b608005a080a3e5001c5c808c0800b57007c4c81f608003f1010f20802608018e509c2fc803608062170126b880180800dcd00861880281cc6980024080101f0146a080a40285680010080a9df0005b8801a0801a05010edc80ee08013c3001788807ab3171c001c08063e900051c807208005653b746880148d6dd0007e06009401ae05569801760801ecb000c0480940804b770007bc82e4096d0c0034080186716f7ac80bad78ce0007a08002ef03c88480ac16389c008a0803e0903ed00806e08024bb000fdc81185526fc002a08313010002a08014080072703840880340825b9b000210801208005e702d93c8006d91be000560853ae50001348076080006102c23880380800d690926d88004080ac9d0029d08056080b8930084dc8046096a9800320e4a4c01560802ec1007328822801c6e80192039b74003a08008e98590208048080030508005cb009f310236,
  0x35f50011263ec7c00c0080224f0006fc801204dc580024053ee000428176ec008c080021d017c84801203e0e0002a0e467c00d20801073004ec8808a072a0400a81da4ac0142080014b0800577011e8100ce12656c0070081abcd0008ac804a08017d504f0f0847806fa80000208032b700071c800a1f52e800200807a9b00d078805805b068000c028020000c236f5800363b4c24002a080c3b500016880aa072cf400765bf18800200802077010d388090080058f00aa6880ba0800a1f002fe4804eab039800280800305080060d0093d900846df3800018080188f000b708116080277f0cc7ac802417d3ac004c081406500219c81ca08133330004f080240800e7139f83880963d487c00ba050e580186162c1c00461d74b000720893e710000fc801e067a10017c08001b702c4388040082c0ef0003788006080045d0c86948096,
  0x80280700586c80306e21240046080016f08002b308c5e10008080f827000410801c08023330007c8801a08009590199e48012bb5e00000c86cd08004e17cedc00840807973001f1c80b208003ada3aee0805a0810f3f0003cc804e0801cc9007cb0810823238002d6080562f01a07c82dc080011900f90c80060800bb73aef90801408311cb000098800c0801145002e908022028ee400080ce434008408c8273000034802406a07c001208b5339000038804215dbc40042080738d0019008016080180700b76c80020803c43016610805408000d308001990e9ba9007808001d300dfa8801e022b5c006008059b10009648252080e5a500021880cc080029309e800803c0802965022468801c08000e904899080480800137012240807e0801b41019b0c800c01c32c001e1232700050234d30002ac4a3cc04483899dc00020800779a340f88072095a8df00002c801852798c001612a908003c0741300080,
  0x80b43d0001cc802208002f5007a70800e08019b106236c80343278dc000e0496d000a8065a80014a3e477c006c0800fbb00d19c804ea38938004008007ed3f14b8812c0656a0002a0838c65000684803609e9a00098080009708000c7032b9104e0064a900010888b1000567c94bc0034080f84700026480620462f8003c085632d000280801c03f9780006080030508004e10154a5000608000f10be5f0801e08330af00012c800c1cc5fc00c6033630004405bd1800fc16d410001c093d9e300001880180829d770001f8800c02bef0001408002870394e8801c080106900d05080300800167109f508002080003b08e12c8024080ed41000314802e02341800ea6e334c00660800313016d28802c1cf8d000647052e8032a8a7a1c00e008005270a4f8480f0031e1c00c003541c00640800b113abe34830064af4c004a08018d721b1888066,
  0xc44b000784d27200042080002b0606bc80180302e4002e5677500002247ec4003408000d3168d44803008005db00264c8006082156f000918803cd19c40004808001f3093210802608020650019fc80c49697ec0032028e98009a08037a3000e64807808007b5001e84802a080000d120c008048080092b45d0b081a40dfc38032a0803d0d000984807a034fa0001e034124006a080463d006db080f2049acc001608023b10171c081a40804b25002208802c1a52e00016080568f00120c800208281000c04b3bf0003607e9d400180800fd9239b048058080006b07aae480140823cf90002e4803c0800977078e748018048254006a0800c070a2a80803007cf20001a2186fc014e136650036608001cd04fa1c82120423200064081a32d001ed8801a080507100721c8006262348001808001a50a92288028993168002408001390bfe50806e,
  0x80d6e10031cc80660cba70009408064a301df588042080013980de4c8054831dec002a6f3fd8008c08034810041f080a008000b31223708012154f44000e675130006409865800b036f51801240801d7b03f840825a022364035223faa8002408003b90d22a082182cf810000608001fd12db1c80660806ca101ce388006c07c94002208036af0089888006020f0400240802ff90024e48038803d4c002a03cfd000a0127770006c08017d50e3d78803605499c003c10062c0042232710000ed0f72400060801981046b6880480802fa50051588052080059f0a69bc807e0800b5700d81880080805f770028b880480806b75017b88800a080ce65002634805c0800257060b5c8088080061f446eec8060080280d00062481280a021c0726025a8000789de770003408aeb8009c080039702577080562164b400100800d7901de5c804a,
  0x80002909a7c4808c6ce174004c08000c70800593012535004a15b020009c080166f02523880480a36b800d0080035b00dae8803c021fc003e61767bc033408000c7d437fc80420eefc8006c07da300032717f9400307a380c00180808cab0093ac80360800e27007930805408000670ac7f880b4080215b004940810008022870512408018080121f00b1f08030130a10001808000b37f4580800e0800dff610ed480040802e01008bbc805c08070c30003dc800608001bb018128803006459800061013240012080a93900054880700806227000558801812ac9801761e004c00167356600042080c19700092486720806d5d005f2882882a5ce800180800acf08c2688014a60ff00024080012501da08801808000ad471bc8803c080017bd7c960800601ee3c000607f2b80010080026500c198805a02a42c00540800a3900330c800e02b370005208004279acdc48008,
  0x80023305049880780804e37011df882980214c801563a3eb4024608000b308000b5174ba101b00800d3f02dfc0801808024af01d2b0804ab611cc00340c117c001a08019b50128e080180801ecb00acf0800680b31c005a7b24b0007c761c28010a08006ad0e5e5c807203a400001008001911cf3e0800e080032b012cf48030126db40010092724000c0800dbd354bac800e35aaf000120802b97000ac4801cc1f14c003608002090e31a880bc0800529002e30800c62de48005e08004cd3338dc800e06b5a0003c080d8670009c8801613dfdc019418e81c07cc080083f0083dc80320801421004a788040080064d020928803691a3c4001a0a25c800340258f0003e0898fc50000d4800a080080534fe00801e0802737000c3c802012748400a6080005308000df8da159002608031450016dc80420801169014c6880421609cc000408022e500156c802608002bd0b4d908016,
  0x5644800a809efdaf000018802a08005d505273480321a9590000636e674035e09859800a208000c101dd2481800862be10001bc814626850802bc08131dd003c60802c71d86800180803b81000688801c0867a210001e0803c08000490541c88020c936e80046055e3c00300802a250070bc80d2030f480020269258002a091cc4009c2227ac008e08028bd0643508050081889f0001d080107e4d1000c00eca9000a409d55d7000008819008024f70e01a88068080d0cd002a8880780a5075d00000882800801de118532882120335d400c402373c00b00c1a84007c0800581003aec803008004c10a209c8002080018d00eea0804c63bd4800c0080c02f000b2880143fa4e0002a13954c002e7c47f000300eb77000568b822c00542305fc01b00b557c001e0806f8f000320800a8672ac002c08331c90000f4801e,
  0x97541b000010801e0872cd30000448076641b08000e0839ca9000164801e1e67f00018167a20009629491c00460808759009978802008003d10800529009d59000c08a6aff000070800c60594800241033d000180800a39271c00802408002c513440880725edd5c01f0087e4a90000b4802c080f87700041c80180554bc003c24e65c003622fb880142080067911154c801a3732500082080281f000fb4800e08008535039508060082c027000550821a21a80c01560830a990000f08002087844001e0f95f000460834e400841b417c004a080c137000358843e08037f3007cb4800a080281b0257b8800605c6ac0062082cea3000538802808005773c44b8805a03b3c4000c49a124013e08021fb03c8108024141198008a08002a1007a0480021ccd9000241d5fd800840c500000300800043da43a0809a1188240056080c371000dc08004,
  0x8819a9000064800401df34002c0853edb0002fc80160808be100db60802c080063d03651880283bc53800f60800cb5002b5c801212c948002a081c91900030c8032b6ff30000c08157870034e8800a18651c00200b21a400182f6b64006a080253111ac0080240db3a800360d8f84010401bc5c003008123c010c08000c50156e481762eda20010010de20003c0800c9d00afc881ec157fb0001a02177c005e08001010cd3e08006b0d6cc019e7e3fa8018c08001b701f4408024083bfd7000408808008009ef3dd108802e08106bd0053f480020fd7c800780800359013358801e0802419016684803c080629500283c81c608659db00004881aa01dc7c006e080007f0255f8802a08016f7242aa4805208000e503eac0801a422624001208298e5000d28801e08018a7004f6c80240a8694002e045d08000c077d900038080f17b0003808018,
  0x809e3b0038c48146080006132a2808016080637d0012e4801a956ae0002a4eb11400d208010a50113c88136080006d2ef7ac802a08025d9000df880bc083a837000050804008000590412b0801e08008ef01428c8014b48fa400be080129710a070802602cf6c0024082888b000bfc805212568800200803bb7004dd8803c080218502a32080fc0807c49008428811e0852bef00003c81981236cc001e080028324120085ba080127100bc8c803a0813f550007c8809608000bf01db748006084626d000060801412ad48001653fa84003008165c70011f4802a10e34800320810d11001054800a081767d0005a08020bb3360005a083bc69000554801e08002c50da810809c0fc0e8000a08043cf001e0c803e0801af3014ca8800c080b9cb002690805808008bf036ba08020993a6000b20ebd3400180808a770001ec80c8080048101526c81200801c55010a8c810c23481c011601eaa801b4c06e700272,
  0x3f779c035208000e50187c8800c08009c7003750800c78be9800620803ba5000514801208032c9054070801810c1c0017a096d3402ce08007c9002b50804211d8f400260801613006560801c080d2590057a88018080023b6be7b8800e199d9c000c082650d00008c80360800577066ed88040080063d006ca8803209ba940006080264b00231880049c4f2000480800c730753f080086adfc000a208004452d3afc802830339c009008000bf0212c4810808000e908003c70254dd04100802c350005548018080002b08001f716769d002e0800d03009e10800c080013900e71880fe8855b4012c08043e1001aec8216038be8007008084f100115880da3833b4000c71d98c0022085f6510000d8801e0808ad100ceac801e115050006211a07c0028080094f0072e48098024fac01840467f4021c0804f49006564802635c00000940210a8011003ba8800b2022fbc0024,
  0x801223045180801e228b64000c080220303db0c801208016d300862880620801cc9003a0c803c14c594004e08021c10010708036080663b010114805802943c002a08009f705cc4080660ba4440042046b90003664ad24000801a9d400700803577089ebc8090080b7d1001674802a0815da90001e08072080036d0089ac8042080018d2a2808802608058a3000e14801613e840018008005c9005f408122080e22b00012480600800f5b5e6f648094087400b00014480060808cad0002b880440803d21008300802e080006b15168c806034ebac00d81753a400f008061b5000294826608024af01b398807255a98c0100025b24001a080014b00b590800c08010bb001ac8802a08003f11cf6fc8076080da510012d880300809851000258807877125800440806ff1013b40807e08016f9002764805e08083e70002e880aa021ae4002a08004fd005320803008c9e5300008080823c6e94018c1a22cc011c,
  0x649b840038080bb5b001da4810e4ed76000d21c180402401090dc040608002cf0782d08090035b50000608015cd248f4c80f8046b34003c080040700c26c800a9d9278000c080bfe10004b0800c0821d4b0003188042051a1400b0249cdc0024037bf400900801ec706388c806c11338c002e081040b000e58802c0801a2f1a26c0804602d66c0012080031d00f69080483da880008408164a10002e88024138d500044374d980018080bd590009b8806c0801eef020c6080e8097f50004e0e94e400a4081afbf0020b4802e2375d001d6087975300006485f42b06b400300ba4ac0012080e4b5005f78806c080ea8500026080824004f4003614bdd00002606fa40046080047f0035a08030100005962b140804e30465c0020be570400164b1cf8003203286c00e40ba86d7000004802e1de0b00018,
  0x789ec00340801ba7016b24800608032f30008588066075864054008084cd00c66c828808052bb0004148096c89130004e02f4540002080014b039370800c3cf568003c3800002cd9000c040114d80003802e510004e091394003009b3d4008a9e6f000040aa328000bc038e2800341945e00008080017b05087080640800655009c1880620800ae503fcd4804813f484001623da68000c71d1b000ce08028ed006a7c800c4b7e64004e085d0f10000a080a008000a701cf20854e0974e40018080056557124c80ac1bb934022a0800301009d18802a080d757000154804608005150039a8804e093a74005a08278b9000198800601a544000808265eb00007c81c00800c2f002814806e06f680001608829c001ac9f2e00028055e3000020a2b1210000148016099ae0001229a324008c080001d080004f0fa065001c,
  0x10cfc0008209720c00800800a81027544816e46d9e004e001da2000100801391010c80802a080055707ef5480480811d350042848014084e0ef0001fc80280439bc005c0801183003484809c080bcab00399481420800ffb051870807a52f4d4004e0801ee307d5608058080236b0089d0803c08004090254b8802c0aa7a0004208007c3cb7334800a17a8b8001e08001919e77bc802619c280004c0800eb901b9d8806c08014b70b77b08048360480010208008830049748008100003b35f8cc800a17833800900805abb0059e8812208fe70700004480c608011fb248d9881fe08002b30a11c482b0234d4400180800c91010b2481be0b0ea000ea7ad7dc00f0080042d00e26c801e080059f0044b0800a080010711af0c803008046f90003e480080e890400182650c40004826bfc00cc12974400300801273001824804e272ee00002080005907600c806c01b944000c,
  0x10f02c01440800e3b558fe4815c0c32c4006e03a8f8019808012310197f8806403edf0005004ae7000520801e0106be14802008ed2c000608022b70249a08070080004f08fdc0802608063d9001f54804e0809f43000f58800a080d19500033c806008001f3064a7c803808000e5023744807c0802f8102fc64802c0803517000904800a085233f0001508006080888500627c80740800c952a0f44809a08001610311b880e40a50c0015c0800481004128809e02e51c00b40ad02c000685df48002e22a40c004ec023a000ec1d8888005e0d1f6402300801bd91129c480de08001a300aeb08058080008b159d8081a00840e4f0005c0803a18c4d4003008012cd2d4efc802608054b300e2a080340710e8005087f57801c608d082500002481b808010bb039c448010872b5c0066080307d05b5f0803c08007b50033d8801a04a374006a088477300003080240802e01029a188014,
  0x800cbb00221883ea03a2a400460800bf500871880080801a05002c68802e0800b2d0ae06c80061b615000060802443004ac48026080650b003b98804614f8bc00f2080091d0019788070634d58002698614c004608006fd2a5a30805a2bb7a4006c0801f9d016f2c8014274cfc0046080114700759081920802c4107281c803c080011b080012500db250054080943f00086480440802905002a5c804c03eed400905584d400266c05c002b2080146f001e14803a080132d028e7880600800745111dc8800608002e30058d4800e1dd38000120806bbf016ba480760a2f30017a10000299b3724809626af9000860853fbd000224800c0802e07013214801e0614b00054080035b013c7880182baf380052080a3d50025148006080006b080013362ac790078083b477000348800e0809cbf001f64802e1f1d00003204225c012601e71000040800f25003ee8804a44869c007e08049d3000e0881ba,
  0x4064a8004e54d34c01d80beddc001808003f10b0d8480ba87889800c80817267000148816c4c4d00001a0803dc10276ec801c01da840098080457d0007c480ee0824b6f0000a880920800463005e84805a0493f0007c083cec3000108809c0800a99005580800c084c8fd00007880d408002bd005ec08012059aec010615ae30008c2f3db8006603a51c011808007db045f84838c08000431d6324803a0800841005370801e080ea43003b4c8054080cd57000da4808608027e30ec0008040080107b0b0e80809e08728f90000dc803409d734015c024144006208001c903602080880c6990001208dd2bd000024815c18423c006e08000fb076318803c0b0fe000163bcfac0006090f28b000018801408bb141000040803c31bef8003c0801093001430809c08079250003888022089ad570000e48006085fa0d00004880440844ab9000040801244cd5c00e40802c1701271c8216,
  0x78a24c0016084498010e08005810221f4845c18eafc005a080074b117150801408002b3005fc8805427848000fa030504002408009490042cc80260800edb04e698801608007d308ea1c805008e1fc5000014801e0800bf5003110807208016f7000c5c822613d04000bc0800f670239f880120804aed00060480180801a2f0743548012055570001e08001991c11348028080024b05f2d48014022fcc00120d38880058418ba8005002e048023a05ea4400a2080004907a170803403c7c80080023ac8003c20887000122f5b1c006604d2600018080170f0017f0809026585000401197f000260800089739394800a0800dab0bd6f0805001b53000040809b45002b388008a637c800282a0588004262c91c00c80801f0d03d1a481742a18f40046080045d010c208018080092f0daa908222080002b0b47bc80140807d3f0049848036,
  0x8024af033d6480060782f0004c928128004e1678d40078080050b002d9c800c08001f708003f100b70d003c586c2c008c53b0240052080006702664080128f7924000208014cb002278804c078480000c037a280162080011b05c0f482222338e0018e0802ecd000b8c84302754840072080521f02010080081cbb90000671ae14002e088a88f0001388054080041b67e420810408000c704cd98802e0800c731ec564800808011c30033c48030092d32d00001480180809ce3003544800605023000120863dd3000034801608013f306f180807203d53c001408000652159248094677afc00121c81f801440800833004aa081040809e9500102880e4080080f01a5d0800a086f34100009c80382ff474001808012af043d2480100803dab00195c80f602d93001207d727000320801cf30024dc8048080157f0016848024d97fec000a08005ab048a80800c0802a9d00f4088032,
  0x807e6b000b908090023290001c0800a61005508807408003df4dabf08118080071f193c208410082ed75000100805e0801f0f01c1348002080018d08004930137c14090c98d20006a10554c002c115894000c08000bf08003b30154b50030081333d0009348042ce19f8002407bf70005a0801145001b44802a0a2c98007e08072cb013fcc801008026c9003864801a05acf8012a080031d3f699c8054089ce710000848006059f700066080392f00b16c80780ad55c003e08020ab0011d880282d6d6800020805d4701519c80c602141800100613080182080032b33ad3c82a6150788028009163e7000018824e356744001e0802d9d000b50802a603c4c001208331e50001288024089f0850000d0804802e7200028080069d0022b0807804a6a0000208003fd1cff9c800a084b26f000048804e05733c000887d9840022dd3c88005a08207df000204803c1d6b740038,
  0x8002cf080059301048903c608003b911702480180812e8700390c808011dff40012155b58000a080004908262c80080821bad0000748018080b8d5000a54803c01caec001c080201b006c84805a081a593000a50801408060bb019d48807002abb800060c5f340018082345f000aec80a23f53580074080012525c24080f40800d0100a8d8810a6460cc001207eee0002810be70001479c828000cd0e0d000c008192010000b080ba91699c003c086d1ab00018480f4087d7910001148198080036d0dfa348206080015107e700817e0800061080016f15a555007286dba000260800be1003dc480102b310401264ed9f80120080924700403880c60805eb702412c80140800e2700145c8052089dd0b0000f0804e0852f7f00008480680863abb0000ac80060e190800ba02f95c001e0805a67008bb880420c9dc4007608014d504d2f8805c4a8580000c0c14d800643700e00008,
  0x800061034044815808005c90d18fc8058d88a0c0030080014b1da63c81980800e4b05ec7480020800185010400803405cb3800241b8a90003c0b053801500806f85000c78822418935001ba0cdc5c00421d57b800c80d58680160080091d01bf78804808146f50029588014170b90002208c861b00006c803208002ab0a05f8802408176d5000e00801c0739f8001a1211840036030d78003c5d9eb00154c62568003808103e5005a88800c0810b55001b808136671ed4022e062628015e080793f006c9481140815f2300090480e2175a7000680800e0900ebc0806c0b708eb000008801e0802ac5003e2c800608020470026e08010672600003208053450021ec822e0800097080041b024641004c0805f27005d18802aa617240018ab164400120df80000841d9e380080036f68004608568c0044987e5c0040080615700048c810e,
  0x2ed5a4001a08016af006248801808002831d1ec8800a080615b022e9c801801bad4007a026fc0003608028d901906c80100822e19000294800e083548002808007ed00c048807208012df13ae7480ba080112d0503d080b0080226300ee7083843de89802be080545f002e24815c085b4c00340801b3b045e9480ce2fcbd000cc041bd8000a08009f7028df48002080057709a720803cc3b278002e08010a301fd4c80302e4e5c005c0805afd001cac8058080a5c5000e1c802a027c90004a0803d2d013364802208016150ab76880180800ce5001368807e027b7c004a157988001c08000f1460aa080860800b03ca86dc80b2442710026a080045511c664813425ef74000a0821d85000120804808012c10013b0800e01ed6400180802b9903e26c802402614402ee17e0a000a80800737532bb0808a0800bcb00139c8012080046373acd88028257b68000608002830090e48024,
  0x35238017608037450027dc80240ae97c00400800509019f2c81f408018c100300480040806d4f0003b480020900e00022087c96f000114800e080392f003dc08100080891b01134082a810309000700800047070e9081a408011a516096880f8080296f049268804008000610d9ea881a602093c000a08003974c9c6880083baf58003c08132b5002270804208004ff410c5480a60806ae1000ae0800803e8d00046080040722c134809c0a680c005a08002cf0191288054af64100014080474d0035d8801e0ed52c002a947b8800425e969c0048086e719000074804e0582c80028080004f080009552a059006808033ad001808812c03317005689bd6c001401e28c000d2080002b76024c802899200400240806b57021744801a1cfcf000700800329378990807808007f700cf00809607b024003282a2f0000c1562c8003ab5113c006e6eeeb80016,
  0x604780270080fe09003b088024113c80001cb27da8001a08027d10e384c800a08000613bf700c0e608084230009ac80240b9d5c01f839b254005a08032090051f8800608002d7660a6c80482fcddc002e9da1300002080085d05bb94807c0814ea300033c8026080900d00a1a8801e0bb56b7000004803abb906800140af2d00082080001719cb84810e0db51000de080121f00249c801e01de08000c889e0000427c266c00120800115020e9880f6080c9110001ec803c200e1400ba0acf80027614cb5c000c01eabc0138087fcc3000024828e080063d008a908002080672700503c800c378c4c0136020bc8000812d388002a0293bc0046080041b20437880089517a8003008036e3023908802a12dc0c000c3268dc005a0805cf900051880d0080d549008688802c3af8b000f00809bc5009a30804208092410003d48022,
  0x8008591d048482707c5fb402f40808d5b002bd480627767e0007225b784004c0ea5dc003208000fb2117c0801008000b508000f102a96100387855f0010c08008dd001d2880ea09aa640092082d5d5000a608084080220f002288803c080080f0029e080180803469029f5080042531e8002c0cb03000760800e8716b3cc803008143630002c48042122ac0002c080009732e2c880360833d4500010c817a0a5b18058c08030a9009330801e08006077be3dc80200800f0b016d74801008008ef00483c801403be64000a16702800ce76b7c4001008001cd038acc81c411d1fc004e08000470800071b7c5c9001208412a900047c802208044290015f0803c08002dd0082f880420e4744003c03914400060800b47134790802c081541f000ec880c008037f104fe98807608003f514bfec800c080033d0212dc806e0801ebb00ec1880a80339b80040086ca3300004880062be87c0108080095503a62c8242,
  0x23ff4c007a08026ad071110803652bf8c002e086a03d00007880862c98fc005805a2c400120a2468002a08001b700e0dc804808156f5002034810e0883be5000048803c08003b900849080445812e80012cccaf4003a0826c53000270802a08112b1001af4808608029d7094790814e036abc00fc2e818c005a04b8e8004407d4a0000a08012b3006204802008004c100a3848012080130d057ef880540801e01015a0080240533d8002a0801c8103814480d2080221b001040801208418cd00031c824003a9dc02040804d1b0021d48012515ed000360801915091034800a0802903044fd0801a0800af12f16a4802e0802ddf00552080560472fc0016080f5290004f880a808003c700cbe88110083d58009c7755a000be080032b037b84801a081cf850000d080220819b170002c4802a0817cad000438803607dcc40032080037701d978800a080715f00048c81dc0800dd3597d9c8028,
  0x80f4df005004813e63f87001fe0800301080061100cffd006e104888005a086ae4d00004c80240bd4a490000048018080025900d0cc80345b9e8400269340a8000697191400541328d400100ade2c000e13f9b800dc080580f00411080120fe9ac002069b4a4002401b2840024080123105d254800a080006521e358806009ce28007a0b285c001e01f85800de1854a401a80da2ec011008067190003ac8118080007108000d306f66d001404e14c002808129d9000474801e066eb800300800773002778803212a88c008408058ab00f71c81c6080263f05c5b080181ac0400090080002f0f7c20806c655ba801940ef8a000760800c77005f04803c08031f701193481340800de70405c4803a080002908000df084421003c0800af302bc688014081851b000ac0803ca97188001e0811ca700020c805a080d58b0082b880f444f2b00350082a6af0007d08166,
  0xb249010000088136202194006e104ed000220a8cfc00540806f2f00333c801208000e902832080c2080756b0129c4802208003ad084c78803608022db0be644800c0800ed10774b4801208024a1038010804e035124000808053870189ec804601c6f8003c080279b0006c0810e1b18e40002080177b00442080402317e0000e024f140246080092b005ca8805e080862f0032348038080035b03a7b482e204e32803d00800c5b003468804e0800e3b0ac7dc800c0fb6ac005a08000530cab00801e01f2cc000e07c98800344610400002080138b003c34800c080010709b0fc80120800517013c00801c0804997000438803c0822b4f0000f0801203caec001a05a148004c0801afb00f1e08054056d7800060800191080020b05f94d00fe076150001016d730003c080166905e1288122091a3c00f001c46c017e08016bd05128880d80803775018f18823c0e68700112,
  0x80039702bbec812c58e4540058080152523c5a4801e0800095080032b02c0e900540814def0008d080f2065534008215ed7800720803f37000ef48006a72278003608025cf0329f4802c051afc00422d647000040825339000828804e082bced00074480fe08002870b25d080282c61c00008078f700070080428300135081a0084b89b00005080b4080036d025cd8828008005c9a383d880ae0808bd5000e04806011dc6c0020080730300211480de08078ad001e7080940800eef07d9e8802a24b8bc004e080215b004608809263bb34002208005ad00e19080120815bd10003848014077024002a08015830135d08016080016773971c803602e938009c6343200008080a52b0060b0803c42c99800ca08400c100011480080801ab100980c82e208000a3674cb082580800f59383b008162080e2fd00407c800a08004270c355880901234680018093d359000018800c0438c0002620e10c00de,
  0x4143c000631632000260b170c0090080275300898c801e9ed0e8007e08009a30024ac802a0801a69006d8880160802b6f01ef24801228da48005c4677a00016080100f00633c80bc038b24001e081a1970001c08028080094d00a2f0831418a088001808048590162f8804e08dde40024104714000c0de36400360366d000580d5f000006a90ee400740839ca300012480b208019c71fd1a882ae02c6cc00040809fe50001bc80120b6ee0001e21e63401522724400022080cfd10074dc80ba080017b0cec28801e080008308001f3053d25011cd7e24c001c0803f8b004a4c824808006d3028ef4820e0806d610002d08020230cb0002a0802a2f09aad4801008000530f59c480080801c33001b8c800608001eb55d620801c4bb0e8001a01c2bc00d80800a7b35f70480040800d2b0096548038096454002e06e550004808018df0016e08152,
  0x8119e7000374801e080015d053e008004080040702eea8805c0afdc000540803eb9003c38801c080917b00066080d8395730000c0802fa5036c18815c0801a7b010020800e740e9400a807b8cc00cc03b8f40018259f4c011a0804c7f0051688142025c2c023008016db01af5c804c0800409009da4803e02c38000820869dff00003c8018094affb0000248038084986100044c80400a8468300000c827c030ffc00cc080029308006a3005acd009e26c750003c08004bd003d88804c080062b005b80800e109354002408114f50015ac801e080244d001de0803c12af18008808287b300094880366e232c00540803ab7004014804408298ff000244801c0991e5d00002480b40e2f5c003e0800125287da081da0808609006d1c805a7a885800225912f4021c0834d3b00009c84021213380006548c4c005c0800503007a9c80482081d40058088c1bf00002480440813a5900134c8040,
  0x16e4dc0058080006b99a2e480060809ba7000450801e031e3c009e08030a901b0988046069ef4001e08047a5003f3080620808b570089e4801c080044908004d5004eb5001a080138b01fdc080360a59d400646068c400fe074ed001f60410ac004407954c027c037fc402282ad0dc021c08031db01615c8162c539c80010080011b06df388048080064908007cf002d49000c08045a3006d50801a634ad40004080a5f7008c1c800603a2780008080010708002a50aa64900721a5f1c000a08013670ca5c0803c4832b8001e4c7f4c004809f6cc006e080003b0bdd6082860802ba90065f480ae0f37f800540852dad000030802408003cb018828800608000f1713f048020080029371dac48064080121d04f91484bc2007cc00325e45b8000a0ea7ec0032080139d16a6e08042080f697002abc801205378800180800cfb004048803c05e210001006c9f0001a,
  0xccb64001208000e9099a80800e08021e9001804800a08003cbaebbb08008080ba250006408030198b200028049e90003cb061a8000e080eb01001934801e0497c0008a0801f1b00463c81b00803ca700d27480d208001af00afd884260253fc0022169818001a0800b9b04888480542099ec002a06aa68005a0802849004484801e080042d05bdd88012b9027c0028088612f00005480065af4f80026db46f4003a08003fb0048a881a408227410000f080620671fc004604e8a0001a08004a30054bc800a080754d00055880380b2a480078362428002808015171a78b88030080064d061d58802a07eb1c01580801b3704ddec81a20801ad5064080847602e3cc001008002f9c6cd5c800208079a301a470805202960400320856f2f000298804e080fccd001f9c82080801d89000cb481820803b9f001268800a0800755061ca4803e053f480004a2bbe0001a,
  0xae9618001e080260505f7b480066b445001201a2170008c03e84805e808002d708006470066590048088958006c04d800004008000e308000f114b081004a826594000a08368690001c88006da3e74004e0809f89000d50801208002cf08003df00d05d007a3dfb2800162b56b4004234069800480807663008aa8800c0786c0005414b87800fc080006537032080021307140028081960f00039c803e7e8e9000125d80e4004c0963f2700000c802c08011fb0148c482b00804327026a0c8252080108507849880742f071000661e994400c00800b23025d8480122affe0005a08005950efee48070080064704ff4480720801df50198d881403a6318001e716bac0010024ffc0018d912a4003c08069650040bc802008cce4001c20595c000e08c350009608002838585d4808a0ca7b0006c0800c7700ef9880401ed1e8008a,
  0x8000b5026ff4808c03455c00e843cbb4019a0801e6d004510815441c5f80102b91fb402540821c010004648022080165500694880142838d0000c080dd89000b18801813b30800060a2413b000014805e080b85500054080ae08008710449dc802001d09c0022080a457000f60801e334cec000608da6ad0000788086080010d1bde5c803a0db1f80020080546d00213881c608005b33621fc80367bd620000208097b10036ac80240252ec021608020fb042b38844208035bd00f6e4802408000d3012444800c359ab4007a0801df9003ad0802208685fd00018c80060800223011ac0805608005d5192ecc80a808392e30000948006086aec1000068801c086764f0001808008080093500a550804006ef70007e08010790398dc802a8c5f20001a080020900734c804205315800542b43c0000408000a3167ec8808049a3680016080004308002810f0bdd00800801da500341c80820800049080008b0454990018,
  0x211980000c0254b800e40800b030179a0800e22f7ec00a2080011503014081b611c65402ce0801da70afcf8802608045ad00220480105ac48c000e08003fd1ad7308028da3be0001a080277300e804806408002871ab32c801208455bd0000c0800201ea4c001828d6e4001002807400260f75a00148111570001808003b308009ef003f6100e0081f18d00016080040296e8000634e3b4001a64e90800a081eec8010a0a1d4c047e221208024e0801fd317e33c8022595db800740803085000640805202b404006208000ef0800425014709001223dd1c000a1570e0008c713588000c08008337c4e308064080022d101c8880985a6aa8002e27c7a4008c043534000a080014b0de330806e08486cb00004c802406076c00b8081a9ed00081c803c080058100ac8c804a080074b0116b081321be9ec00700800e5d009eac8030,
  0x808851011da480061f8a60002808029ab000e10805008002ab0555508016083e4dd000174802a08001b708005c900cc31000e82ceac002e01fea800720800abd67f86c803e080238f0011a880460849781000384801e041730000808019a301a080800c062ae8003c1611b000041ff0f8001a081c637000154800a16d0a0000cc4c938000208010390040348054023a2c00fc2155fc0046080013d01c8188188080033b0800515007e3900308921c80034080049d07668083660629dc001e85ada80024080ad65001b9080143d3fa800c0c74db8005405eea0016c027ca8033e02d5cc000c0800175080032b02a29d003008001852aeda480160800517148ea880a4080100f42e6608054028eb8003608032cf002674808e08022db000bd080260800ddb001c7c80a8086e7a700015480160805d3d0073388006081249100018c802094e5bc002804941c005a174be8006c,
  0x183bc402fc080425b004634805208b1f6d0000188398080c2a7006d28812c081cfbd0015d0800a58a9c4004e0800b93093180805007f72000241ccc1801384ab988001608005170b7dbc8006de0570001808004eb00d74080060b96c4007466eac4000608013910e72c0801e0801c4f000884800a080001d0800943099cf10044083f8ad000098802a08657010001548016072ac800a8482bc800e0080074f692df880e408001fd3361f083d00800c83003690800604736405360819c130016d8800c0800161010ae0802a0803ba5011f54801c080006509845480140800b03024c5c8004080c3830003b4802401f5cc00aa090d4a1000028800a23cb5c009018c954001251c0900002,
]

theorem S0 : RSFrame.seg 52999780000000 52999780997806 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004404504510001115101144415551100104554114554115545440010511500550504545140115454444114445104114414154105104155404010514115415444104505101510554155114114545404101545515414504554051414514104110454105155514114105400154154115415115554104555540104514104115410504505110545554555450555455451105514545154551145554514054551114115545541555115550541554555545515055554555545555515514555555554554554555555555145544555545515555555555104555545555515555555555555555555555545154555555555154555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999779991808 0x0 D0 7584 = true := by decide +kernel

theorem F : RSFrame.finOK 52999780000000 52999781000000 52999780997806 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004404504510001115101144415551100104554114554115545440010511500550504545140115454444114445104114414154105104155404010514115415444104505101510554155114114545404101545515414504554051414514104110454105155514114105400154154115415115554104555540104514104115410504505110545554555450555455451105514545154551145554514054551114115545541555115550541554555545515055554555545555515514555555554554554555555555145544555545515555555555104555545555515555555555555555555555545154555555555154555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999780 * 1000000 ≤ n → n < 52999781 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999780000000 52999779991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999780 <= b) (hhi : b < 52999781) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999780 52999781 RSData.cov b hb hlo hhi
