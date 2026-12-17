-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065460
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:10:59.734071+00:00
-- url     : https://prove2.me/submissions/8be556ab-6005-4c52-8cb5-3a041c4e9a2e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065460. Every even n in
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
  0x80082724f03c805a237138007e08010030170ac80b4ac173c00806e438c002a50050000a202809c00700807a7d000ccc80441ae97c00d00800097029ff4807a04b4c00016080406d03cc3c80120d2090002608007bb0102ac801cb83284002008007790036c4806c10825c001e03a3e8007e08036050009a481780802fed00b964826c08000490800377055ab5008a0a5a4000289320d000d80aa7c0008604a84c002a080085f0038e0808a08af640100313524017a08036f704af5880ce05da04002e03f06000740801c4f004ad88034080dcf9000ed0801a09cafc002a082748b000118801899f748004c0801505000b4080024608bc00420332c800060d77ac002808001f329211c804e0832ea90000c0801208017f3034b84802c25186c004602bff80024080051529a090800e59a24400580808a2300093c9616,
  0x5277b8001c08713fb00003080140800df3003bf8801068fc2800f00800cfb001c388036122f7c000c05148c000e9d8698001808007db429a5880780800bc3009f08807c08006550049b081c405d8c80010089058001e080125f0e2d4c81ac14c8c405864830a8000608201bf000d2c8024085fc11000054802c080f96100148480101cdafc001e089d6e50000c080740800d13020198805e080823f001a4c8044080075108caa480100800ceb0bbadc806e0c36c8002a13a9d4017402190400a894da0400400800dcd0ebb3c8042083e3d1000078800c080013315b3d0806c41c23800320803d73000cbc80480800821001e4480b408082b1003be4801c0800a8b7a50bc8032086d1350000a084a80711f0001e324a5c0038080187f0088fc800a198270001a083e76b000044806403c41400a8080f48500045c801e0803db503811880060814e2d00347481beb6de80000a,
  0x8005d50031fc80643b820c002a01a490001808001a3008a00804828e330004408038ff00059880520800f671f5a2c805c0e28ac00be080161928599084b262edbc00220813dcf0022f88254038ec0011e080217d0086c480de0807991000738807438b0a000100806053004a4080080814077002c308034080382106016880063b39f400620313d8003601b3a4006c0e2f0400040800095080009d0c47c50018021d5c0002c47bd800369e5c24001c09a5f0100000c8008080215f00878c800a0805fb3000690803c0854719000078807a6cf40c003c34e1dc00160805f33000ea080686366b000d20800409666d6c81f830b084024c0800f7f02bd5481ce080817d0061888318024868001c34446000440287f8000a07f6d4000c08026dd020d6c801e3d7fd0000c08014d500247880060804e1d00eb8c8020091264f00001c800c084105d00013c8006,
  0x1edf8c00140801fff02df5c827008006a10e76048696081534900040080061210240030052024004808004eb020e7c802806e94c00303a5c0c00b0bba53400221ae4700018134580002a08005a70089dc80060800779d36620803c080341b00115880aa083c73900058c801c978ad4005408007c9004af4800c03318c001807440c002c0802b3f0009bc801c08031c305670c80d20f9948006601cf740006080327b02916080020801ab903ae1c8016075ab001a408006cd009f1880a20330b401bc0ed78c03860806f2f0019a0811201b00c0050b03a64001803222400360800d6900188080120802e8503802c8034080501d001c8c80020801af309f4f08072928e4c00600811c3b0002cc809c1a0c5c00ea080006705f0c0802e08000c5080017501728d000cb96814001a46892800600589d80072106234000a0359a0004a,
  0x1b4040012091b0ab00001080542d17d8001e0d9afc009c08036590036a483843d8f3403c6518b4000045ea56800148f5970008408007ed466dd88030080c27d0033288040281418000211babc002841898c0012080148d006c90802608017e100d12480520302400012080026b00a8fc801404b7e400940801df5026f1c800cd15b3c00360802bfd008208803208001b70086e4814e080023bc82db881448fc3400080080003b080009d288ac10004090f480012080157d181bb48006080188525c39880420800833014f7c800808031f70041e480880838de900009c806e11e86802a028cdc8021c080035b0e23108082080033d0107ac803c01a874007808022750b8434802a081af030001508042080010d83ea1c802c080457d0463cc802a02e42000040d8ca800de104f640012071f28000696b6ac0014277f4c001e0a8068000a,
  0x800de70b7ac0802a677dc4004201b1b8008251c66c00200278bc00463896b8006c080005908001010480c10018080438b00369081b608a7e1500003c8188088b54900010c814a0e750000d201a384001608005c90093908086080312d004ad4807005157c008c08004630125fc803008614890000348048166a5c0012080484701c828802409e090001014e47000141dd9b8006c0806da5000350806408027b3007b7880c02f488800e62650fc01c00801517026ea480b496587400ea025920001e17265c0066029bc8009009593470000188138080064d42547880c60804adb000fe4819208507cd000258801e08000bf080045d0284c5000c08042530005ac807408043ed0007cc801002e80c000808000d3091f948024080118300567480600805b3d000d54803a0802e79013b90805c084db4f0001888030426ed8006a65a15c00502e03b400065c98780042,
  0x870f4b00010c80061f0e38002208037f30006b4801a0800a576be76080700801541004b008194620ab8004c0ce040005c19ca1800c6665bac034c08022e100764480300811abf0001bc8152050aa0019203526c01d40977827000014804608992bf000078800c0801183004050803801f480000a14fe8c0014444df4002e08002c5073e7880087e03b8000a30693c003c0e56bc0002080191509bd28804006eec8007808030670009a8803e080097116fae4805808000df080011b03d615010808202bb00009c808008001af080044300c10d005208174ef0000d8802a5d3804000e088358004c080dabd0006f080a8025f2001f40800b29002b88805208001e7015d2c80d80cceac00aeb1ddb8003c0800c89921a5083080803fd300488080160800737009dd48012080067f003ed08054080029500db1880a40800c5f8015c08010895e600032080b1b90070ac80424c4c08003c,
  0x34ba00002204c0d4000e08026b3051e6080100800655357180800c0800cf1001f68801e0800115cb334c806208006fd00899880224aaaa400b40803373000e04807aacdea800e4080006d023800807682d64c002a080036d080040700ffc1005a2974a4003c080575f003edc801a08002dd02612080d80803ee7000bf081aa0920e1d00001480be0800e215fda20805008051cb000640800a0800d2b15b544803603384000060804e85002f1c801209a1700074080ba55000ea88072151f3c002e02cec8005a081bc550002c4818e2f7ba80136081378d003f9c806608000f106eca080d8080072700a230803204b5b4005a080c6dd002468801c0a6560008666d2c40016080043f02e9f881be080002910aeb480480802acd000554829a43ae58002808e102b00001880240802f050008108186080b1bf005cac8062080069d011180801c08001af10c5488062080e6cb00020c8060081205b00013480280358d40008,
  0x80e0b900055882be105f9c057876c69c0004080088311fa848042092070001a080074506fbe48048bec964001207fbe80072081d6f9000614801c1bb58c00d2582b88006e0814ce700061c801030c864002c038bb400120abef00028080017f5f2bc0808c082116d000208800408db58700006080082d3fb0003a98d99c00a802bca4000c08005cb00675c803e0a6a38002426203000b808008e100df80801a256d5c01560801079010d60827008016b5000c40809c08002c5020b4884c25160d4002e394d58004403bc2000240361e800166f4adc003008025cd007974809c3185c4001e0d97b800122309dc004207f0b00024022758001426a9400028d80390009607efe4008c08b8d400100c1b9c003608041ef029520802402bea800180354780014,
  0x7bc940004c080368f001908801202ea9400247de7640002300688001c080031d012180800c080040700e8f8800c0a1c10006e654d3c00c41c20fc00320816183000598802808000ad091f38809012862800f20800985042244807808000ef080017509f67d0276029ae802b808003d103a9588306080667301411c804c1133ac00260816711000638804c0afce0001209dadc0008b4ac94001c0800823001b9c804a035c20001c100000d080015d31cba900680800eb9002428801c068be0002413fe18001827b7d800060800f0d0173ac8048080130d24de0c8054080a1110049ec802408099f100030c8002080007f08002dd0b7a79005208007ed0897e4801e0800119080016700d2a9005a08007272f8c1480062f94780012080153d09e5bc800e41ccf8006434b630003218d1e4003c06b104001c080296500099c801e080007f08000ef1766a1002a1f89e4003e06bb900094,
  0x8011f500f0ec801c0807f3d00038480a2030cc0000821abb0000c06e548001c080013d150ae0802c03f7e8000408002ab0cfc008024080039700d5a880920497b4000a03f48000440c5d0800f66712fc006a080683f009df880b60800a9f58f594825807417405c408104bd000124800c7e56bc00222dc3d8001208018c7001f74800218d5b0006001f810000408007f70105d880300802773002868802a094f5ed000024806008049ab00aa6481101a5c7c0010065c1c004808041cb004344800c0ea0fc00e62d70a0000c083f5bd000058801844f5a8001608169ff001464803c082550500012c800e0802209010c8880040c9b70003c08003350e04a8800c1e6180008a08131e700342c8236080ec29000d00820e082efcd0001a480d40a8ac402a408005650030cc81320800239785c10801ab362e4003608881dd000070800601ee240012,
  0xcf0c70001208000a308001250cc075006c03b7ac002e14f5f8002c08005cf20ab8080700800c0b00a6e0820c024b7800300a2d7a9000008815607607c01aa0800d79005528830601bd9c0058082bc5700072c802608014750dd4a08004080b33f004fc8803c034fe0008a1143cc0006630a8000ae080408700ad7c807e080184300382880f0080015b42aa28807208006a10243cc8012080001118a74080140801f9d000ed88072dbe2c4001008037df00a8fc806208002e30154d0807e080013709aad4803a03d620000808001610f89308016084faa5000084803e027338004c0800aab3b2b30805403052800e0d3e218000c0f2ad0011a080e4e9005b3c80640e4684018615e59803621e9db40060251ec4009a0e0c100092080006b1425ac8114080c40100094c80a06c611400662ff44800620a70e400ac08001df08002a500771d000608001a308007790094b1004a,
  0x8017770032a4809a01d9d000541b3df80452035edc01560a05c801200804643000818802e0834ca90001ec800e0801c2b1003c080221000049084a74804e08037610018608062080051508006cd0046f5009c0af2a4004c085830300003c807208072430021788044080160f0180a080940803c7100b2988044080048b0176908016080014b015aa4803008001bb00b55c80060b4dc8008c080112d08b280803c1014380004080015116f200803202ad1c004c08002f5029574803608010252706a8802a0806c6500495c80de08002ef013cf8803c01eb7001100392f0000a0eb41c00440813b2b00037c84200938fc02aa0201c001f807e0f00038081966f000820803c0800313016058801c08006bb3fa590802c02c18800460800ce50064ec8038d596c4002e0801c8b06b100800e0c8bfc005e04c1e800300802a5f04b25880320834967000064807c0208d4002608006553e16e08078,
  0x5e7e38003e08024a104449480780806ddb0036c4801202aab8002e0ce9ac0050080d4330011d4803a46c99800260fbf54001608001cd080055701c3b1001208048a1002db4801e0801d2300f69080020813171000284804c0806f3d010efc801a08c02000780800a1f0937f08012055b94000a08008e900382881340800b990095b080360800fe9012454802208a3e3700006081c408036050005c8814a080049300517c828e0802e8001e2eac9c001006221400c608013af01d6408048313ad0000c081497b000a9880420849f0300015c80781390a4003e080295d0299c880ee558474006e0973abb0000108034094368003e08063c10004cc80f011323c023a08001f70b0e48804c7da66000360740dc00300d0584003208015671907308046ba9384000c08255010005ac80083dac840022159df8003008099e50006d8800c0802c23088f8080240800af1033c48804a,
  0x75565400120a0a00001e026df400400719f4000e0800407060a88803c08003d10165b0803402bf9800f20831c5d0006ec8096080048b00666884f20806a3700127480720807e9d007930823208006ad159cb4812008027c1000b94806203fe08001c645030000609fee7500000c8018165f8400069a96980036080160f002694803816b40c0004080011b011754805a08db02b0000308098080281b0b4dc0800406751800127462d4001e0800dc9455d48805a089fb8100006c800c08320b30006848014466b6400242e22b4002a01adb8002408005d1192980801818d55000120801c8b00dafc80b8081e60b0001ec803808018c70b06e4805a08492e50002f8801e0e6adc00720804e3d001118870c7b23a000600d0aa000380334f0004608001a5121d948032080101f012340800c19dc38004609fa1401520800059163b6880040800d792e65f08054,
  0x800653017e6c8058dba464002c08006c50f7cfc805a085da800e40800049033f4086ba085d82f0001dc808a081e3ad0001b88012080d8d700013c808808023b1092574802c033f5c000407baa4000c08001af01670480c608001bb06c9008006080004708001670595d5002a0808f990001e08014049b88002806a6f800185afeb80008080823300c5c8800c3afff0000a080358d07a82c8068084ddc5000044800a08817d50000a88072076f8c004831db2c00140800377005d2c80761e4d1000023ca5ec009a436398002c080d195002b40811808003d7152f108660081980b000e70820408000bf0129a88032080017b83a20c802208004d5aa6ca08044082aa9d0001e8802a01e034004611c4180054109cb0000202f0bc00662c0840001051a920000208000959586fc80283472a400780298ec000c2f2fd400240815a9900114c801a029d680012,
  0xa7574004a080361100074880340800fad0b43c083c24bcefc0052080f373000198801808005514fa6e8802a08001cd02ac9c804408061ff0064e480480800f5b005a64801208005a70b6768801e080399b006b8c801e080002b080002f0cc0a100ac08006236f40c8800e141ca401f00832ad10008ac80da21891800a603068400382dd7140016bed6d000500805a6700935081f60b11a401800812eed00051c80500801a2d0024ac809a19d130001452deb8000c0b6ff00022081e31d0009548048080e56d000474800c08025070012248024080f80b0004148074080028d0654d480181037ec00541bbf6c0066086278b000070859e0800683026c4c802a0800d1319bd8080f8c37330001c08001fd11e60880360511ec00063953a000120316740002131708002a08030010004fc802a08030fd013c70809c4ec2a800184447a8002e07650c0048080051501080c80bc,
  0x5d57800900709a800700800dcd001a8880548014b0000e086cc3b0000d480645c328c00f608002690595e080d212ab3c001a0805fb3005ee88144080041b00454080547cfb6801d4022010003a068a6c0054a0b0b4000c08011810a1afc803008005d1209ebc800c08023c5000f84809e080315d046f58802890fe58007e080d459000114800c33327c00a409836c0238080e1e500153c808c36fc34001639160800360800355080035b004945002c07499c000a083730007e080546d01fe0c802ad20780004e387024008c0816a59002e1c80ca080286100e62880c612d8540110627c1c00281cf23c00080ac03c00060794e000a60807af50004ec801419b3ec00ae0809ded008590821a08141ad0001ec804e063d80004409cc47b0000088010042a9800e40805fe3005f70801a0be04c000638cab0000a,
  0x80543702472c8036449f2800140800bc3007660805804191000320800935573e2480960c86e00154080020b080069d00eda9071411f910001e0a764c00300800515044c6480440800a610a93fc801e106450000c08000d30751e88028080008b023e38803e083a35100031c804202d268007c0800bb907cef080500808293008450802a080160700208c807608000fb01755080500aed10003a080050b119acc800e0811239000380805408009fd4385688018a7bf18004817924800460805c510013d48024091104005c097df8f00001c8010082e56700045c8032031408002e7ad48c0054080033d0cd0ec801a4cd0300010080619d00be508054d2b1d8000e5833b4001e080013303b8f0817808000470708c0809227770c022e08c0b7700004080e8080017b02ba7080fe091123500001c8018a61a64001608004bd836c8880020d28e40006080587300d0d880361afeac0042,
  0x8013eb0084e484f80800f95007d1c801e08004c10031e0811408008cb00e3e880202baf98001c62af000014cd4698003c17f720002e080148d10e84c80120800527351de0801a0800d0301bab480b40800a570024dc80725826a00028080002b080006d1be2b1003e2c0c9c00b4080183b00d924815c0b83a710000048016080080f08abe8801487022000101572000050080006708000ad0f65e10090034cc0004608033eb011ed4801403ee8400225ee558007216acf400560802cb707ce38802e23c94c001808029a7006774801a198ab800406d3db8005a0a1c8d700000c801808000591fdc348098080074500ab44818c0804f8100332c81080804f2500465481da080032b036fc880ae0861b6d00005c81960800d3d0027008024080eb390007c8801208016551b37ec801e082bd170000d880323528ec001008004a9010974807e0b5a880012080ca930007148026b583f800182c22280022,
  0x8009eb0b442480123494e0001608121c1001be48014439784002a249968015a04692c000c0d2b7c001895b3ec00a853fc7c003808737c0352cf7788000c08000b50f7080802604528c00a6022f68003808008536bf3788054081a0a10001d0802408007730048f88078088838008a05d8fc000610bf380042080006102650c823a079b8000300657e0018a04913400020805ad301b7a88012157064003a08010030233708008cc4c600124080138700133880540800f0d0255f080363cc5c400240555e4002c0813cc90001e480040801085002f7c8038080149900da2480400801ca5000aec803c0803d3701428c808c0803fbf00055c81c008000491613f4800cd6f7c4001208000c10d3fe0800e9c74fc004e08017bf00aaf8800608d67c001608432110004b080860800359147e2480c40803eb9000bf481040800a85007d148064,
  0x807a590011fc813c08024af03f7bc806677a600005c08054fd032fa8821c08369b30001d081f208012410014b4808408250db00083c801008015910049bc8054093de0d00000c800625d850005a252c240032074008007c08010a3288e408056043fcc004c0826f870004bc8024085617d00012c801489f24c00842580c400c00831c2d0003c483169dd8f800d808003470ac1e8804e05be0c00ba0800359544938808c081ec9b000200806008001751a7d408138080004911f27080160809cfd0002dc8092080033d1d1c808072794e6c005e08007610040e0803609dc440002ca62b000180800dbd0640c0802408021fb059b8880180bcbe800ea3e32f40172082c023000b7080381c2b600084600a18001c040620003c08000b318c168805408172790005408048d237b0041a0803c0103cc24818c40fb3c000c15dcec001411faf40006083bb0d0000f8802a,
  0x809deb000d3080ba1adba402ac0800269010d6c80a00800665135c9c82b4080005308001d31f822d003a08004bd00427880060800aa902c604800e03e860000a080071f25fd4c8002083fa730002f880400704e8004e081b26b0001ec80aa0800f0d2d4d48806008062ff0153c880cc080042d15088081e00805a9d006dc0804e080279b022754805e0800d8b0025c88012080032b03dc1480120800049080006d0ed1210084021b2800d80282180072080c4b7000984803008003554e4d64803c086837700003c80960800685005280806208004cf8ce564800c08002ef0402f480c606fa7800f608049ab02c35480220800151098a48807402e100013c08000ad020d7880de080cfc500051c800c08384400180a5a74001408479db00023c802acc44a8027a08002693bf454808608003e5011528806011cea800282758380006bf511c00120801181016f68800c2ae8b0006e0802b4f018b14800c03f7fc002e083590f000060800e,
  0x80215f0013d4800c080a80500a914810220000030800059c9a72902240804eb3036c40813e0c1964002e0cb71800323d561404980950ca100001480220490b000067f2b6400726d94a00008074d50001c0891dab000078800808003cb01c26880700f08e80002bbbe3c001c08000c5080033b03d5cd000c080257300a50c817c080098508083c800c27035c001201eb200010100001d07d4c08068080089b0e2010802472eeb800280800f950029e8800c081d0110003c0801e0800773020ae480481036a4004443966c002808257b300012c821208002f95a75f88142395e8c01a608023dd02cfc8804e0808f53000f5c805808005115e36d4803006e4b401040800a99267cd4806414af8403a84ac334009e24be60000acbb88400202bee6c0018080032b021c34803408556eb00003c80020d673000160802abb000a748038080023912490480040cfec4000e,
  0x6d82c001e042118000a08000e51a5fd4808c080abd700016c80d2080086902c488811a08001fd4376148444080051721e5048142499ea801140802513000e1080e6080341b002ddc80700801ac900a4f48006080478300f138804808073030011588020080e339002a28801208006bb01ab948012080051b021f40808261503c000c0800cbb009ccc8036080283f001098800e0805c870010ac806a12a60800080a9f1800be09631ed00000c80380800f4d0d66848006091d0bb000040803a8f457c00f208011c5012e3881120809acf0019bc81da11bdd00440080089f0275b080188a2c600018081e9230002b0803c08150e9001dc880160801b59032d8480720800a8b00e688808068ec88002803e4a8003c080090710b1e080c6080031d388e0c803608049e5006738800e22297c00c00339dc004019584c000608021af0477c0812e02743c000a2934f00020092adb90000108012080080f0381f48064,
  0x4e76a00060203b6002da0abf48100000c817c5d086c01120803b59000bd0808a0800c410f12fc800c0732b40002a8bda0004608030fb00c894801247f2b0010470b5080076080031300cbac80f208117f7004bf880600b65def000008807c080008908000c72f6be10056794c5c002a069fa000d008005810def00800c02dbb8002a092724002a0800133280d408068041a10009a0807c8b005fac8038082a6530000a4804c080481900066c802408001b108001d30175d5008608017b90023e0815c0bc2b801b40800641d82c40821608554bd000084816e08013bb00aff8801a0801b47056c4480d20815bfb0003e080780936500064080028700a1288024112920005c02d1a8001c080003d080008913f831002002b3100094080122b0b344880fe080159133ca1c80060197800004084ff31000138803c08000831650008044080014b2566b8805208051a102418c80240803b7b05913c801e08000e3028b908026,
  0x80010f080029505f505001009ba54008c0cada4003c0844beb000224807804402c00d208027770043288042080048b00c05c823e167d7801880812ed70004d88022080135d0824dc800808045310012f4803a08077f9009e7080360800191016fec821808008bd002e7c805408002e70063dc80120806a870016d8801e038974000c1d948c001063fa74005ca76e3400280800c3108427c803008003fd040fec81200801b2312386481940807b370005ec8016bbee8800600805e2100697881c20800167392b8c80f004a5ec00140737bc004e15f1700018080044f1b21e0809c226dc8016c048510018e081f73f000ab4803408025d9001c44804208000a3739fc881080801345027a98808a080887b012ad4800808039a106a064800c080102b009254804608092150002d0800e080100f004174803a0800359a61e20801413ee48003c08080bd009280808a0434cc00124aed08002831c5d8002c,
  0xdaeb4000a17d5a000145c00c8007c08001510422408050080046309ee6081860800fd10c1f94806c0800c2528ed94802808008e176e774802a0800209006e88802490453000208e7a10000a186dd400120946d6b0000188032087901f00002c811a08007798311c081da0803e65046e2c800a2872f800e0084e21b0002688124083953b0000f0801e355a34000e08006cd4a62d8807237ae54011a0817c2f000280814a6ffa54001608244390000c08012019974003c0800ad9001be4801e08057230026e880c622f4c4000c08007c3093c9c80723ac0e0004206048c002c27465400280821451000444805a080156b193c8080060826e010000b480660c0948000c0800035843810805408004c708971880900800829040ea880d2081cbf70000e482120805b3d000800804e0800151080092300aab5004e083c2e10000f8803408000ef085b60819213a1cc005c03ba340042080016f064a00802a,
  0x735c4c00246797b4002e08012410155408002080037323502480423d59e800b808001610b3ef880b608006413f58b480b80816f9300090c803c0807a270067a480540802b4f00cf84807a08004c794a1c880ea080181312dc7c841417680c003c081d02f0011ec81fe080015d00ee58801c080028d00663080362a5994005a36e0d0001208030590050f4803c01db74003c080036d040674803e08035dd00220080101816e0003c080366100070880c696144c015e0803e41030e2080a60805c3900e54480181bbf64000c12e6ac000208ca08002e080086902b26c801a08160690002d8800a057504003008017e906503480440800a6f8d10e4800a13b07800aa0801faf14a08c8064284de4046408214e500016482800bbdf4001e08005b3012288800e0fd41400de0800269152ed080820800dcd1c93148008080422300773c80220805e7300919880321e48140058080078d0ed06c8008,
  0x1abea0000a08050e301578c801802f574000603627000200800dc90377308016190404000c08004c1c7f80c801a01e8480016037b6c004e0237300014092ad29000028802201d604002408007c99ae534801e0800ed117e260805c080657d00096881b03ed1e802d608001cf08001fd062b25019808148e7000374800408011590327fc8008229c3c000a08011f5012c008086028f7c000441abdc00540806b750203c4800608003cb02d4c880480800fef1073b880e64c246c01d8a7bb6c00f80bbea40046080031308004bd015271007a0815d490000d48016080013900fd50805a0804d4100066c80363ecc7000fc05386801940824d690001f0806008019a9025df081cc0800407099b88817075d358005208011a517a0fc800e0801565218cc880300800a21003d5880d21225c4004c080042500e34c802c2780ec0082080144535e1a0809239895c002a08000614b57f88102,
  0x1b9cc00480332f4001e49560000200943c000103e7060006872503000a002d81000140804937001498804c080026b080037300ba91002608040b1000fd48028023724008608023c9004e08801cc96f300270085b9b7000030801a0201ac04d206868800080807835000778800c0802353011fb080300334300120080044f08d6d0800c08111bf0000f8800c0e0540000a0dbabc0032270938004031d74800200801d3900395880520800167a131fc803c0816bdf0001748014215074001e8832e8001289bb74001804cbac003608005cb1f3828803c100017b010c30816ec4f214001008000e33bce8c80306b10b4001e1874b8003e01b79c003a08d9e41000048802060cbd8005a123b44005208003350057f080205f9ff0007c56f1480362083268300040c842c4d1ca4002a0233180054,
  0x32dc0003e100003b08000590dbff5001608000fb01de68801a1412840048084900900040c80280801ad50852cc800c0b0bec00420798d800840227a00128067fd0002a0803835002044805ac41468017a1a0e7c005e080ddcb0005b880320803ca7052dd4801e3e0f18005209c1b9900000c804e066e58004e08028d903a674804e2aedc00384711e2802fa080c763000f3c804a057a1000420681dc004008031a9000804805a08018d7010938800808032ed000ad88012083525700008c808e0801e0b008568804e080027708002dd02aa45003ccfbcdc003e08025e1024128802424fbf00010080150b2b1d90803c0800053d07b98801a08009ef8045e480c60d07a801780c09a8012006f52800142d0860002408071050005d8804c080088305fac08026155dbc011e05071800982f6ae80096080bd17006cd483cc08050c9002c6c815c05cc9c00a0,
  0x48c0fc00ba08062db00151880300d2d38002c08008410509c080d80809e51000610829e08015cd012c6c85000f108400060afe18300000880100800a7b03a818807a0803a51046754800604e6e8003602122c014a1da7e8000c1191b000460800a5701116c80060801ead004218801809f22b100001880ba038004006608088eb000588805a1424c400482cc7b4001a08006851b797080460803373066e7c80322e7f20004008012fd03c8a0801408001d31b3c98802e04a75400c60801b6b029550801402cf1800d2b2c5bc0016079428000e0aa57c004c08011a1027a74806e080009d01f5b88016080123704080c82a805838403c6081d2fd00020082bc082b0e5000108800655ff2c0042080010f024888804e2c538c00020833ffb0000c8800c07a2c0002892c19000f0058d7000560693a400160255a80018080101f507e888024,
  0x548bac001c03633c006e020308004008008db00289880ce08030a3005174803c0801981001fdc8018082b17d0001b4802a06ac1000640801459002e088032bb4d2c003005053401369d2798000c36d3800050080065b00ac608004080d1b10002e8802c0801c4b009e80800a173e5c008a08016b5003e58803e080134502e1fc804e0831c870008c0800c08023330027c88016080673f002bbc803808005db1573cc803608063ef001c6080180d4d10007e0800233017204803a08004ff04c080805608052c300442c8060bf8f3400f60f70a801c629c01c023030998c04329f15380006158ad400400811ae50000e4801e8f5d700060cab27000f6080088301020c8032073f00000a0816c03002724800841f96c00226c8ad8003808175490000e88064080010d0161a0800621ca74006c12e4e4002608006f10045b08018c71200000a,
  0x80594d00389081180800ffb051ae0806208016f7000cdc8052080100f0218b8814c0808ebd0062e0807e0805bb100af548028080002f08b82480063aac5800180869b6b0000a88056033cec005408067bd0012048070080043f010f2c802a0800cb305dbd080420ba9240074085c5cd000224806c06013400d8080f5c90002fc86222128f8000e080143300b564801c066ef4002a0394b0006c432ee800181fab98007e0369fc004470685c00480826617000104801620e69800080800cb5001928803cdb1460007680b584000608001c1080056500aa590060080009d041d488030d708080006080025f0cb7e480d8083ead10000b480cc1b093c001a08001a52739408016083d9990001d48002081fc990003d0803c627ba80018022aa8000408001f300f66080260800ce3004c7c800a074400007a0804357001894837008011a74c16c4827c082f7ef00015c815008079f300186c80ec,
  0x6279380058080025f0f4ab8800c080019902b200803205367400b408000490bc8f4800a100001308000711ab26100a4080033b0051f880e2080006508003c702934d000c4d77740062080e053003458803c0800f170010408154b353080066b2f914000c0a7be4300000c80140be184003a10bc180074062a5000720bb5db10000048316c6df200050026f00000a0b901c005a08068c5008e3880620806785012854824c0943b3100003480dc314f64005c08001070ffdfc800a08000a708000e360cc790008080749b013b98801801fac80154268410004202814c00c2699688001c08000f102a5d0808c0806f830003e8802a080023b05311c80340812c710000fc801e081429f001b60803806559000180c77800082080075107b21c801870b024003e0800071067610800a0800287d2ac4480500813aed0011e4801e08350710000a0801c01f27804dc08001c906b6b0801c080031d08635881f4,
  0x80d96f00168080440802363061c5880780476d8002a08dbd810000148070233484001a0e536000f4080076d0376c8806637fa94001a0643e8003a080e83d0018cc801a080014b0305308010d3815000080800fd90019608028080032b006d5080020800989013a748052080010d019d28806608001cd00cdec80422406a8000c080023358c0808006835a4c00de820ed8000c080010f04fb6080e4bbf87800b44b7170003008066b500039080965363dc002a080a279006bd0804e0d4d540020082b9c300008c8012080017500cbf0808e0800acf0040ec80b4028cbc018808074e1001ce4814ac32128021c09a750001208001f700f85c80040806f7900024c800602a468000c0803631000420802a266bbc0042080263b003e58806c0804f6700e8b081a0098f90000601e0640052080095f6ae0c0801e01eb4c0048830154005409921c0002,
  0x5bf334005a05ba600078080115f08e57080ba08016eb0065d480ea081a25d000148810008002773049c880ec11aad00028080004f080089f03b4c1008c03b49800220809095000a44803808007bb0904fc80820800b2d001b308014800188002a5d2c54000c8cb754001010000133664ec80121bd54800380800b111f016880040800b6503d9e0801808709003360267fc019a3158b0014e08002a5009a8c80500804423008e34801608006df0167888186082887d00030c81b097b534007a3fbb5800180820aa900015880ba023b9400580800b030023c4801e08107e70002b8800c49eba0001408001070800191017b490012151bec0058080003505498480480800b6f0017c4801a080175d062d2080480805e4900997080160800b23005a0c80a2077ca000a824cd50005a0239ac00800867f490001cc804899821c010e0802e3301aa70857039f130006408006170724688024,
  0x80166901dfd0802a08030230005ac80140c3cc7b000004801208183b9000350802e01a49c00320802063046070802e29a8f4001a08002830e9660801608005a70098dc8014b4d06400105f991c0084080e9170002948014080c56b00058c802a08094e100029880460803335006594802a020a48008608009a90093a4805a138298007036a5d8002680b924000417c8ec001e0800071623c58808a08003df0830f4814a080045500393085fcafec3800341039b002360801a93003cdc80346bc124001a03d61800400804f8700067880060801093000e94802a151e1800d46dff40003c08007790f67a8808408153a7000340804008005e7046d40800c04297800320802221001504806c1266440016080006109f240800e08004a339d714809a081b3b300015080020f1e64001808000a33d453480304abd3c001c553a3401b20800b0300fc4080f41705080302,
  0x1ab15800cc1446c0000c08021af000a38802c082cc57000470812c01f6b80024081a16b001c308006031bdc000a080001717ddb0820a0800095018edc8696045450008c01d75800100835c1d000048801a0583cc000a080052f2ad050807a0804c61000ca48028668a54003c08088fd00147c800808000fb124f1c803c17cf8c00120803f0d002428800c0800347005410801811eba000101a478000320251fc0040080496302bbfc80320801c2708edd8801008072d700ceb88036378cfc00307bf72c0008041c44004008014b729814c804431d89c000c38ba7400280809bcb00024c8030089f571000024801aae749800c0080305b0021e88072039e3c00fa080058f35892084400809f910009e08012080be8b00071c83b408023090145fc8022080060d007650802a080173301194c803207e5a80058086d9f30000a8806c056c7000480852c690000c08078,
  0x80723b0059408020039d0000340818f6d000498803008004cf2d205880080803f0b0008f8801e04d36c00421ed418001208205af00009480281f266c003008007554a2f2c808c081e05b0009c482aa2b74a800420802d3b001df4826c08001cd018ff4811a0800c91065e7880dc0800751217aa0801e08043930003848062080cc2300272080180479b000304fb5f0000a080c311005d84802a04f728005a726c84007a3f4f40009c080023308003d70087c9005404e860002808cdec1000030804e343a7c000212a8b0001e080020907e71c805a39518000a8093efad000010801c0801343001c988360080109101e6a882c60806a3d001cf480f0086404001802e2f400180346f4009407af1c000e08002831abce8801c67bbd0001a081a95d00052c8024906eb4005e0800377005bc8802a0801f5103717c802a08537bb00009080240849efb0000d880200813bb30001188058,
  0x80015b00bf40803226e10c004001dafc002c021b5400660a3d1800be110544010208008ad0025c88092105e2405aa0803a150006c08026080037101b10480b26fa1d0002602db8c00a2080002b63f100803008022630abca080362a377c0094080018d08001a50676750012137e38003608028310278f480120800e21396e5880140802cdb0019f08142757404004e08008710031b080023ff2cc000a08002590345d8801a0993dc002a08000f10e91b0801208002b30155148046978fc0005c080b7290002a88040080836f0086e880120805cc300518480320805e210008008028085290010a043dd401b411c5bc01080bdf0c03c28e04e0007006f9c0001a01f45c002e080004f14ec50804406a2f800060812eb100010c802a080079f0033b88084080eb09004ac0806a1eeb44003e029450001e0806c5900080c800c0804043008fec802e,
  0x1a5c8004208002d7081324801e731268051c080098f0e4c608012080059f0c0e7c80501cfe1c003c080296f073bf4802a07ad7000342e4ec800680800ac19358b8803608001b100aedc801c0416f4000e080a53b002248803c0800347033e60805408037df0006c8800608003019f7114804e08000a35ba5d08042080008309c5e48016039c6000260fc0c400ca0800223099840805c5c6068000c33ecb00010080031d0f68108044081de510001288016650ff400360801b8302b77080420800b2300e754804a180000bd0154881660807ef100192c803c084c3a50000848326083a6fd0005188208080013d01cf38813808e1c4f0000788020084dd1f0001788012081544f00058c8058158b74000c080179b01d484802c8d99640036024c6801120828bfd000114802a10032001340802273000f98806007f028000a287b2c001405fac400ca0800c61002e6880320810003004b8c8082,
  0x800829019d30809a08012310072fc80c20d862803ae0803127001e7480f6082c67100005081c00fcf90012e080823100193c801c0a6ddc00849be8e40014cc266c00700756b4002a31fbd80008080112702d0388006080036d07139c80640801acf001074801a05b4e0008848acb0004a08005d1010f0c8010080364d006054803208005c9027da880a808004d5017798805e097535d00000c8042080206508a918808608157d300013480280a29ba300000c8024080289f01506c802408e31f10000548012080015100ce58801487dab0021a0801387195834800e0ade600258b9d71001da4f645400600eb8a400180245d4005e080038f0800623009cf1001e9e295c00067c73b800180d8d0800bc856e20017e33963c0210080064d6e0d0c8054087fa0b00006c801a08d6799000028804eb76224005403b84c000608045ef002f38802e080d4c5002d9c8072,
  0xf9d6c005e0800e6b03b07080420800a6105de1c803e080bbcf0003b08028196020009e08872ff000104803621cb78001e42c8e400062091d0000c1af5e8033015c7480010080153d172c68801a04ba3c000a080366b06f9f0801411a00800643d87e0005a08001330b1d14800208006830094d880460800e3b4a50a480120801ae301b64880200661a8003008069bb0158d88046022efc027e0801d890045d083f40800287714288802c08132f1000130803003a910003a0800029105414808a8bbd68007a6fbe7c003a08006bb32ac00801a080060d002584800408002770800397010e85011437ee64006c080224b08445c800608000a708002a1116e99010a0802a6500527c801213f7800028080010d1c4c7080c00800043080006b0d72b1409608033a302f22c80680801ec106b884800c064ba4006408001bb02d92480200dcb9400160a873800c608834f10001448008447a3c00ae,
  0x8025070030c480484af564000608000f10adf20804608154fd000a8c802c082309f0000d4809403bd240074220edc000c6b68cc001208001c100ac9080601128b0003a08007450809dc80ce045ee000420800af3005d7c8028621a2c00da6f1fd801ea9347640206035ae8007811e2e8000c0802f29005650806a01bb640024098051d000024804408229e10004e480dc0801e07000c3c800833110c000a08002b301815080080225a003360815c65000604805807f8540006082ce9700013880128487cc003e388898004208771c000a024900000208023a70012ec80e2081b6cb000648800e27bf740048080163d0757b4801e08458470000b0804008018070129f080b408006d3013d2880900802db50042d8805c0817f4b00017081d20800067599994816208074150041b881d60cc7dc014e0815d4500012080180e04f000320801f7b000fa48030,
  0x80ade7000e4481ba0e48e80080076c18021c0cdc4000b406c4e803180800bfb004918810e080969d00c824806c31b2a400d02e3bb400020800095080014b07f4f1001c08007133681488032175f0c00163be3f8000609a464003608003d1b099d08006080029308002f5018fe500200a346c0036080bd4100351880280803c1f0224588026082576300010c802a01d7e800460800c5f28e4748012080067f02ec388096088d6401020cf468000c160dd0000239080c001c085c98d00009c803005add40072094ce390000308006080044938340c801e0672780048d6dfe800420805d170005ac81c80800593016b5481fe47c8080252080615b001d1c829408033470017dc804269cb58001a06eb54001e2681a8004e01a1d400a001ba14002c082dec00b20800b1b054e708026080addb003a1c8018203b84000a080045d7c87208032,
  0x9c7d40012080013308001bb03f169005c080052f82b40080de0801b6b001d2c800c0809b95000ae481fe929450010837ebe0002e05dcfc00140801a7b00253c801808030790004fc805e08070ed008cd080aa0801051006014808e080005308001eb052ec100b408289d50003788030021a380002080046901caa4801c16e63c00241db49400ea0800ae700a7a080506a918000160802ccb00e07c805408038050004bc80180800a571e9f0c80560f7730001008054eb00039080360a1122b00000c8096080a229001308851602187c003c08001d309f024802a089e83d0000608024081b10f0001388038080acbd000b38809408027190077408038082bef10000d080220faa7c001a0801f9100ac18807248f0dc002a0250a0002408b561f000028800a049c1400080804ee90350248006255fc800600802b6d00822881920db44c001042d9a4000608016eb09cb2880600800557229368806c85bf00004a,
  0x80080f1376f0803c06fc08002a08016eb08c7448016080468b001188800608299090002ac80203b3ef4003c6073540058080155f03e3348014080087101d8c480fa6c7f6800561f03f4023e08ae7b1000060801a08003d100bc6c809608015bb068200801e5494840010080034708003b900443500a80eb4040036535b7801340800a31026980808a080775f0001dc81bc0b995c02320fe910002c0800119014318806008001c101bf68804c05d2a0004e1870ec000c5ec824001e372030003e040f54006c5dceec000a0800407010d888032080010d021dcc80b20805db9000540807e08007b52516f4807e080112d02e8d880d2080413f00713480f808c5cd100002c813c09c76c300000c801408032e90005fc801805f044003408026b300477c815e08104ad000640817e080010f8bf11c800601c8a8003c08024170018c081f40808ac100eb88816005728800023dc894001c,
  0x8013d918e9648026083d0af000398801e08762c007008021f104353c803008093a700173480180ebd94000808053ab000bd480881fe53400362057a0000603837c003804d59c002208f1e0d00006081323aa7fc040ad93a08005401d780002e080b7d10088ec803c08011d7007f5c80ce0818e45000470814a371744009408021d7006114805608000a70307d880403278e80084080282100312080360207b4002a08017630970e08002080045501f604800a07d14800a80800acf04b9d8802c08090c1006da0804204f894001c08014b7001404801a05cb30008a1b38bc000a0803f3b005f58804e216bdc0002080edd7001f7880640800cf70019e0802a21e9ac00261f2f800012bc0e9400e8a9b8f403b60805d6d00932082260800293015e1c813802894400c60d1c28004408001e700ac308076081e2bf0003e480420748200068,
  0x2eb1d400329ae18800ac08008e10642f080080800fd301aea08040080550d012ba080420800737161a0c800208013692672788006bc60440046080044304134080b0750c20008808000490800061644f110012080ff8b003d4480f00800c610066cc81e0089af19000084800602ef80000e0800139013f5480480448f400ea8f3300000a080be9f006ec48152362a38033c08001cd2a82d0813808238a90005e0804266b7d400b87b7bb4001e080132d002c70801435e438010c5c67f000c20faebc003a08010b100c0188008080204d003ef88016080943f001164806601a850001e3e26bc0012256ad000081e1b80003a08155c300090c802006edac003a15c1c8002c400000295fd22c0d85c8070048a08110810017ac8018080291100a02c800e1b0e5000dc0893efb0000488110080121f0198e880fc0a246001360807a050002c480ec0fb9d4007c,
  0x229ffc008e08003d7004590803c08001991138f880303d97580002065b3c00d80265c4000a070f5001b00801e01032190802c0274780010080067900e9e880500964f170000288028080009d080027701966902e8080902300af08810a01985c00640877440002080277f011d98802a08006ad2356c4813c08001fd00998480b608e1b15000020818408006650057a880682af628009078ce48006609ccac004660e55000081c850000220800b5d05403c802a0800a2134ebb8803609bc7c009216e12801aa0802c0901582480e4080026905b8f4802202f028001e03cedc003c54fe94000247a14000ee0802d49013b24806e23c188017a0876d0f00015480280daafc0066080030500a00880120b654400a803909c00180805dad00081c8012083f5b30004b0802008018c103f2308100275a3000c01d32b0035608016e500b06c804c,
  0x1fa2a401083f8bd4001408e3cd100002c80e202c3a000020802683000dac8036080ecf3005ab0805802b2c001040b5538012a080061f07982480263bc0080034169ef00026080050b32462c80101535ac006c08a5dc0030080014b0272f4809e0a445001440ea5a8029a080166f06b63c813226f530009ca48cd80030080296f0032388078109478001808023b10008c8803403df5000a8080683b00bac08006080c3170059348084080fe95002bd4801808013691f6b9c804e02f6a0003008001df08003fb008701005408c773300001880ec080035b090380812008054370019c0804608019cf009b9480380aa83c00a00a5647d00000c8078026094003c0800d5500c4d4803c0803259011964810413299401d40802cdb05e6c4800a0803e09019620803c45808800060801c4f029a3c80f6080da77001410804208003b300ce04800e0800fb50de650800a5e87140038,
  0x117f1c00062bc078003a0811f4b0001bc803e934ce802be080446500092c81f2080f503000e38847408008f94bca30803608159b300011c800a080001f0b9790802608c38bf00004c803c08005cb00cdf4802e03ef10000603c4bc002c0801433000e448028092e6dd00000c8018080817d0002c4803017bc2c0002b2eb68004608005e70075cc802a06ec88005a2117940006081b13d000438804445d54002c2080032943625481f24d75b8002408043bd0043b0802a0800035080010f0b25fd001e08103490007808014121948003a0800679006d448036080114500955881040207700028051ba0006208009071af02c80cc51fdb4009a4567b0023c08006fb627a2880b23afe54003261cb100006204bec001844b9e400a608043f900073880ba03f714006e095df0d000028803c08010a5276a00805e08006b9115af480320c05200120816c2000e2,
  0x80a32100c184808e080068308a978800208036230048648136080d7b1005cb8800e08008690028ac80840975a4005e08299170000d8804e07b84c008a08284800f008000c7080015d020329001e0ab84c0026082d0f70000b080065186bc002217bfe0004a4c73e400f0080476f010d6c80fa08b158053c08003a904bc408006080f4a3001dd480240802f8300089c8004080f2ff002cf4803e0800ddb013a3880340808b13000480803808008cb0e4f1080be08010a504098c801e08038e10010f882460801079005ba4805431917c006ea90c58001e08007b52c31648006080002b3a660080b808044bd001e3080382508a0006c0801b6b0c2cd880068862ac00040542ac00060a3ff8001e080025905e854800e3284f0004608064db007d048002ca7ec00012027d0400a008011a500330c800258275800121e3e3c002208199e5000510804809b2e000cc081095b000d68801a,
  0x800bfb0a446080320800029535934807e080020b080022302300100220802b2701014c827e3e2fc001420812173000f6c801a08001a300ae38809a08020c5000c9c80800800469037024801008061f1000dbc808639dd08004e53eef4007608004c100e220800e02d734000a080019900a8908006288834005c080033d080063d005655000a0808d29004c688002088de4d00010c804c0260dc007208a26410000d8820008018c7055b28810808002dd00c83881741f1120017a0806c0500074c800c080155f0acc9c803a08e5600060080030508005d500eb2100307eff000042080035902274c8132080e1ef00013881268ace340156080097100672080080a5490000608ccaeb000034801e03e3d800c608032cb010e04800a08003a101e5e88042080122b0096248036116e6800023a9ff400ee05821801880805e2b001088829a0a065400b4080260f0c70c480b8084b1c300027c80f8023854002e2000003885690803e,
  0x3114a800740fd2a000908bd2c0009408007db04651880f6822a5c0006be90e000080804a4500185080fc147a48002808006fd009708804a7505b4002a08044590064a0805eb86e84005a080143b16dc1080441c1ca8001c04b0f000300809c9d002790803e08007610097cc807c0801c09000b1c820608006532c4b308238605d6000300a2480003c0b31d80060080312d070a288012080677900255c811453b7ac0212080026b0655e882520805071001eac8060080303b00104c8006045598000608033790004c48082080098f002c8880120800b2d07992c801a08005cf00940080a00802fa50107408018900b70003c12baa8001e213eac00020826fd10001188072597f44001c0815cb900017480120bf388004e07587c003e309f80000a080018d00ab54806604e7e001d60801f0d14a164801001c11c00784463640042,
  0x80d4e70009e882b6080394100570c8104080b903006e0c800a08001c908001df00c0f100960915fc0008040844000a080408700df208002080008b08000f10b0f150046081b0310008d080a807a1c0002c49fdf80010201e58005408015c1014a60803c0689b8002689e7740016082aa15000150804203915c001ece1030005aca7cf400780801d1b0c6444800e035cb0001208000e91c1f4480120800301013f8881900bdb2802a2495d9c003a356550000c80d348002641c1a400160800095080015b04770100247dc6e8002c08089390049a0803c0800c950042588004b89e60003808039af01dad0804c08093950083b8802a0807edf0004bc804e080d15d003f4880a402b060002408000950eb7f8803c096be0004608000e5080045d02f09500020804bd9034b5080066d468c0024080142f03bdd485620801ab100442880800800125073528803016cc28007e08019b1006a64800a,
  0x13f14c00480804639009eac801e080007f08000e9053251004808021fb004b60803c08010250628c8801408be705000040806a08002c501e1bc833e0800335017450805208041f90192e481d008006830a99b480100800c77073dac801e08003137604d0807808000fb030de0801e08006fd06d9d4812c0801d5d181104801802c73c0086080017b08003fd00f6d1002408283e7000308800608004c11542bc802208193db0010f8803cb5db80000e1198940082276720000608012370108848026100af8005818652800900300a8000e033b24005a08031ed03e068802a74ba6c0078026c8c001c0805189000504821c08010bb0054fc800e08002391183b88048935d58003a080bcb9000714803008000c50330548014080b57300051480be080041b3e5710808c0726c8001c0467400042a42d640086085c725000070802810000c71958a081be01ffb400941cbd74001a086af7300008880d20800bcb00235c8276,
  0x1f44680330ab21f801ecb6bc000018080085d31a6b08004080017b080020b01a6290024027a80004e033b64000601a53800060800b110ee164804e02de7000b40801e2f010368801408010bb077aa080b40260c80160081682b000318801a080156b19567c803a020f700020080010d04ec5080040931e5d00001880241b0e4001fe080944f00cc9c8030237e4c000c08031270132cc803097236c00549f25140026080214f018128808a0962a4000a08003d772be50801e152de40014080044308cd8c802228588800e603f794000a630d38037a8b9c9c00a0081c2e5000324803809d00c007208004070067408010082b4690004e0803207cb9400d2080018d0092a881e608016d300425c821c08000e90b1cf4800a08134bf00060080387b499000300800aab211d908018080149f001d00802a080161b001264801c0810675000204803801eecc0064,
  0x8081590087b8802e059de4003e2b41d0008e22b53400060801c3d0007f880080808261000ba8802a0a751c013002b89c00688b4ec4000489aad4003c08015bb0011648074044eac004204acc80006080382100cbd4801c080003d04b8948024083c22f0000548038b83364005808374930000cc80c078e31c003e081c9310015a0862425e3f8001e08000c5a85f548082080316d038718801806f0d8009c08023c5005a908012080179519ab8c803008009a901f89c811c0801e7103ea34802e0804fd9000438817455bf300014026e28000c0800edb54151080040552d80024043c20000e08021d70089b4806401e624009801c8a40012337ce8007c03951000380de64000180800355049fd08024080143b002e4880340800c730023a08008672fb0014208042c5000654800802d82c01f60800e59011490800808007c30023c08144,
  0x801ee3000be880f232990c0256080031d0f37988048057198001e1fc2b400541e8184001408024bb002e3c80123570b800e2080100f3a64948050080119b01345485746291e4001208001336236e8804808fefe3000048807e116ebc00080f967c001803395c001208023ef0921f88018c76868007605769c006206876800b403fac000be31608c00306d11fc000e0800581079288801c40e7500008080034700f800804c07ebb80032080560b000bbc81c802128c00ee0800dd5003d38802c08001d3024dc0800608097d9003bfc8028d0128c001e08aca80042b4da64003608000b5024ca88068be7278000a0ffb1c00fc08004a924f54c80800d9d6c05205b7a9c00140840a23000544804c055c440090393dec0008a06994003a11df780090452208000e0801b4106ac3c80ba,
  0x2672a00006080085d0047c4809e0e2aa8008e0801c4b015e4c801808126a70000e4803801d60c001c0a7dcc001e080cde70089288012080bdeb00515480f008007b5002db481f408023950046b4809a0800c2f61597881be1704940082080035900bfb8808c0433f0014408022210de118821c08008f508ca10816c0227e800480b67d8002c0800233c6097080240801f01017c7880701ba098001a060e2400060812ea5000178802e987204002a51a818004208004550588fc8018b545ec00600d3674004a0801a2301a47080580a42e0007a13945400062084e000e8379a10001e3e93c4014c02e5640136080074b009ed08134080af27000c08839aadc09400b65f41d8004c358ef00072080138703138c8042080284907b4f880200804fa900bff8803001d12800122a982c001e08050e30100d8800a080010d080011b0171cd001e,
  0x8000c70699608198020790018c0800cfb00181881ca08002e70050a480d80816c6700022480ae6f9f38002e0828e0d0000fc802a08004cf01e8e880140800e3502f1208046086289700003c8032080cf6d000230814e08011ef00702c82ac0802ff900561c8024086e4400440800dbd00122c800c12107c003c1cc97c00060876d41000050800a089628d00003c80780800301038e8c800e083131b0000708022080362300048c8006080001f080038b1e1b61006e080021d010d0c805a080025f008f3081660800f17002ff4834e0804f810003a8801a08001a371b60c8046545208009c08003ad0f42908020080d0ab000b508034039678006008099bf00a758803c08077210004b0806e08018df016544803608004690514e880c4060cc0000222735400420810fd9000448807006ca98007808164fb00016880186830880080055fd801860d10fc01140801145002444806a08952210000308024084247b00034880e008009f702c6488004,
  0x24a2a8007e10b5040008080238f03044c801c046a640020080195b0675ec804e08269bd00039880ac110550007e3fa01400b6093148004e063a3c000a053aa8001811641800240800dbd012d20800608003f17c476c80540802a13008fc4804808072cd0067d480f055e7a4000801d014002208005ab21a8d8800c08018eb05d9f0804e02d7ec00a80800161080019904446d00bc080243d00084484320801bf701160881b60800e6b08a82c80f00800f6709fa4c80940395c400ae080bde3003f188024087625900015080361fd544002a27a8f0001e4f67040042080120d09f150802603cb740024080025707675c803a4f6ff80026054ed4001c0800b5702e9748038bf791400a80809bcb0005bc802a080017b0fdc108010080259308a390801208012cd00f114807e029fd0003008000df08000f13f4ef1001e07d64c0032035bf0002803edc00030,
  0x807f5b00028c80e208000950765f0806c7893780002080585b00430480464ef6480008020138001606549c0012080f8f9003198802a021eac0024c52704002a080395b01a4d8808c0802ba3017cc08150b5cee001a8080078d31fa7083447737b802500800af1017c28802c0802d1f00eb3080282aca800080be9e80003a08b8df900003c8012041bc8002a11c5ec0008383ad4001e0800c250051f8801608000d303c6548012045dc8000603024c00786db00c000e081bcef0011e08070080006b0800119a9ec01003ed350ec003c080bfb9008f9c8046080013d1c2d80800262125c000404bda4000e07ce68003c4c12a00034641fe8000e08016a9000fbc80040800313004eb4807a08206d10003a080a808018d100b7b0814a080033d080091d0058b5047401ae9400a80801b050122b4800a55d610002602372c006019f594005e,
  0x80b56f000f28800a080003b068cf4800e0695a8003c0800757017e7080a0027b100008080092b0090e08012080de5b0055dc801c10e26400844574640012c22c3800ae0f6b34003875253c03ca08077a700190881940c0f1001aa0e9384011801db4400660396c000900cf2a0006009fba000860800b9900241c807608a25b9000018807a09236550000348082082dd0001e053e2c001801a304000241d200001201c3dc002a0806c97000848801608002ab00b574800c0c52a4001a03cf500022081f2f5000684805417705401b2080103f00e6c0804608005bf0035dc81523c019005820233d40028a1949c0044080c2e3006274801008430e50004a4801a08286d50000a0800403ff180018843a68000608000fb040dc4801e022860000699f69c004a1b79400004080667d001db88032,
  0x801c4f00208080120800751bb8ed4801008002bd12fb04801a0834d650000c880040802d89006000808a41badc0002020e58010808bac807960800133311f648002084a4800340801499077f4080800fb74000060803b8100562480280806d6101431c8006322fc8002474dc90008a080517100f984809001a4840006578f1000140234c80042083663b000134802804eb9400f6057558000e02096c000a08270c1000678801a08003e50ba61c806608008a5011c0880340f3e10008c08001d300d1c880280e3208009275565c007c0800685008f04806ed02710066608a14fd0000c4804860193c00e40e45bc0028280ecc0006083250002a040ca4002a6e44c8003c1ef8d0006c08031210550c8800e0800abd81f974802e080177b04b780803c0441d800440c1a8000820810b830002ac80ba0804fb7001a588038,
  0x444f0800ae080016f1f834c801008479d10001a48026047050005403fb4802c20800ddb036954823a08002c53be8308104087695500012881060802203001c5c80aa0800a49004bc88070080038f004578803e0a771c00060803dc90026208028080006705271080a8080006117d480802a0801d6310593c814c08005d100aad4802e1a55a800680803d79007078800a080a20700069c80380ec6ec001601bfa8006606f6b400140c76ac00346c23dc002607fc90002a021adc00906ffe6c0096876b90000608116fb00022c8406080043f00aa5882cc080021d02e7c0821a080480700096c802436933c004208060230003c0802c08e408004635fa3c000e0800c731870c0802e4b2c7c00260827abd000358805802d2580036492324003603fc30009030e610000808003d7047ae080540800e75014e58801801e698002808003a90059b8805c,
  0x8034e1005090802807d9a000260800115bea3a481ba080044f1ce2a082c008c5491000020816e080043f006fec81fe0803749003f08827008019fd01d7c8800408095750059a08008080143b0013108070064a10001a30e1dc0088080047f003a2c801a482678001c0801b590861c080540d615800060849fe10001bc803608010730ab1e08006021384005408043bd0004d4800808001c104789c80540ef9ec00100804b850286a480fe0805bd501c918828008006230a20d882060803571004654851a0282d800020b8fc40090080166901a104801c0800ab50063fc80480e102400240800d130a3df480200815f79001db480060800fd102a33880100c72d8001e080cdfd0050ac8024080089b1e378c803c023a3c0026db95f0005208028130008ac8030080ea2f0001748054080085f00b0c48078101214004808000ef08002f502172d01d408010870018b4801a0c1b280018039068001e0ba09510000048012,
  0x804d510153f8802a080105103f5d4804e0801d6903a10880d81fed78015c0802b4b073520800c0b4483900000880107a3208002a0d5024001a14a9e000401331a0001e080009d023c7c803025506c001408022f712050c864e080033d0c898081bc07da3800347de1a000501d6000000a0805413017994800c08395ed0000cc802a08000f11b0d80803c08001eb5f6508801456cba0002808041090305d080440cd62800d22beb3c001c0851e4500003c800e081141f0013d0801210000610f700480160801273015fc08012045a5c00aa2248a8002e1ceda4000608006ad08bfe080420800a39055e24803c0b74bc0090080035b082ca4801a0cad50001c0384d80006297d5c001208006fd00ff4880140837c7500010080580801169232e90806c07174800540abab000120805a85000bf4803008008f90042e4805481f6cc0012107e800068,
  0x853e73000034801c01dc6400020800853120fe080e40a3e680012023a64000c0f287c01500800a7b239ad482be0b8d8002ac0808fb7000278802e080009d02a3b48018082fc0900009c8014080e135002f8c80400805b25007d94801e81f348002a0800011133ecc802ac5a6300006080157f0044f4802a13f650006602e3a400f602ed580204080059901b630803c086c3d300013880320584cc007c0288240020037c1c0082ad7d98000e080211300070c8012539708007803fe98001008003e5031d28802001dc68003408002c5007f2080bc08001f7044188805208629950001d4802a08000a39d41f0845208002c5008a3480120e09d800040803127065760807803f270001a0800dd300bda4801eac12c0005a08917a10000ac81722e261800aa0802573001eac8136080154303f9d880480800175080028d012319003606144c00f8080387103c4648042,
  0x800257add6c0800c080292100dbd88018084d1b5000048806c0800f4f0731a0805008000fbbc3200800a0802f1100060c804e080032b016710804e274a0401b80807597006214834c0800139080033b04350d00f809f79a7000014824673de10000c037fb80010080749b001068800c88db20002a9b0bbc00080800059080035904ed0d007e0807e7300068080162fafe4002a08011d106120080200800ffd0359c0801e08023530017ec800608009f704544880a01225c800261040840004087f18d0001148030233d5400140c298400ee080baa100018082720813e1f003b5c82e0080024152470c802601b310006408000a702a588808408053150029408018091650001208005cbbb68b480200bf6d4001025b4bc0048081d7910000cc802a08009f5002da8801808204370001f8807408060d901d39080300808bd9006a1082fe0806f4d007a4c80244f0f14003002d4bc0020080e869001654804208005177d35e88036,
  0x22dc4007a03dea0008a75c72400060800347ac1e40801008000c50800355013ce1003008003ad4791c080e0080074b00df0080482f1eb000405b287000320801e2b0008a4801e080030502df10800a022ddc003c06f69c00381f00ac00d0080008b06afd484740849141000114800c080f66700273c805008001cf9e889480600ab78402a608461530002788046227cf400320812d6f0006f8803c053260002808044ad0225f0807e080142f005c34805008008cb009874800487d4640002521f48004e080010f01548480540239fc00300802b33000d84800a0cb7f0004e08009f7010d04807408029e3007f9c8268ad1ccc00da18db2802b808052c7003ad8801c16f2c0001e085bd3f0001bc800208000e9019400800a25d2a4001404b6ec000a0800e573bf4f08038080b73500014080640c1db80054080a5350007b0801453aab8006c3b93f00088,
  0x80914500362c8006c40448002494e58000d00801bd7082f2081b803c6b0005e080d4a5000204842005021402f4c5d24c001a08a1f17000028809a08001b10ec274801408004d50717ec80420210980030080c3e9003a18801608020e3000ce4800e0e6470002e0802287004ca4800213769000a84645600028080061704eb1080180800c911175a0806e50432c00220800d55057780802a08001eb063204804a1f55f800dc08734c5000060810a0802e2500939480d0080074b003a1480202c3ddc002808007572fd384803608026830e49f080380800a7b00604080540800fad001768802e05d2dc00444fa714007c04907400c808000c5080044901e9450016084967b000180804e6594fc001a45cad0006a02be24013433077c03460800257036498816806268801fe0800bcf01863c803008136c7000f24805059f1bc004608009fd0033308002118a3c001c,
  0x8d4d8900001480120825add000cc8804c08006493f807080267bf964004c03ea0c008408005770893dc81b20f9340009602a8e400fa08489af0000608030080229111acc080480800cc71dc43080240800b650406c88008080040f080045d0041d900522a5c4c000c0c8de40006257a90007a080032904d77480a00218f400c2080188f1bf42880d01000017606a38805a08003cb0087fc800c0e8c5c0018447eac00140800251009adc802408038c500274482f2080010f035aa882000800445003e08803c08561000300802ea5002590801008037f10010b0802c080a153000ef8805e08004ff58be1c801e05d7e000ec0601e801300826c2700010882225a969c001435b9b4000a8a13980002081027100017c802808000e908001511da09d006608024790a68a88110043e580006082381900067c801c080169f001e54800c0a9e84000c08006ad00500480740c38a4001e026c30001e,
  0x800a571500fc8006080080f08fee080500800905095b408004080481901b40881040669100088089ca000920809f7d0029a48012080064901df6880703a57c8005a0801087165ef48422186880005e080099b8a468c800c08006f1007674804a04185800244cf73000100248100080067090001008000bf053a908008c54e80002808059f30005d0802647791c01921c99c0014208002a508c4e4816825eeac002c0907d8900001c802a08000c7080024b05b54100b40933c8001e0800067025c4c805e080125f039f60800613a22c000e08021b3000838807c0800d030ce6408090083e2f9000420802608004bd23362480520daa3000563b8604010608037450027d880e408040eb0003f080d46f7b88012614992c00a60c6ed000fe08015c50400948010019974006208006b9bb019080960814369000bec830c080eb31004274802e080003d08001011e97b100301050300062,
  0x14a508009c0801a350020008070089760005c08006655654d8818ca659b0014a08003f500649c8042085fcab00008880400800c7302a5e8800608003e503150c806e026290010808006dfaeafc0800a08815930000e4800c0aa604003002c6ac004208004a9007b908072080d2fd00039c81ee080249b001330801c08004190045d880b608005652fba1482444aa5f4000608004cf2b54688104080020b202b7080040818ba70001f8800235c6e4006c02627c013624bd6000e608115a90001ac805201b3900038024b8000d04742a00032080040701766c8084080039700c9a48004080013900cb0480180f6744002c080181d004e0483c0875aa400ee6acdb8000803f15800160477840018083a45100006c805608008837e17b0801e080010706bb34801e0808a23001d38804605dbc400180ab7b5100000c801208018df01ce48807e1eb85c00020800035080008304a1290256,
  0x2bbcc001a0801d350c60f88034080112700384080da20020c0046080005908004bd04cc81000cd2b568003e03a324005a06cc0800c4080040f0038d0809c1be05800561a3c2c0018084167500005c80225c87880002cbeea4007808c64b5000014803c08001618cd30481a2080038b056808802a080217300c684802030082400ee0801bc5002f58802a080253d0401c4801a08007cf004f9080102e9a100008548680004c336a9801260801231025fa4818608037490315f0827e080119b00c9f480540858745000034806c03edbc007e658ec800366a9724002a08099fb0068188022080025f48c66c80060800517059e6880ce08000f1080010137a5dd02b2119c9800b809ccf61000018800608001510d39148008671c8401060800139014190802c0805f330019e8802e0a60a4005a080398300322880080858c45000098807c080065b06390080780dd0d002241af2480048,
  0x2811c007e0801b9d003f4880140828b8f0005f0804e02cb540016035ef8000ea38bfc000a0800d3f049998800801f25800460258840110080c3b500131c801216f2f8012a0800c0701101c800e3f08c8004c01b3f0007a0806ef3000e84806608fa1ff00001080d222fc94009401c83c005c0805147005504801e08001a5046930802e0801c33049e6c80321bb11002ee080022d02ca7480be08029230016f880d20801b650e4264803008fd5ad0000248042080018d02f43080e408003d70103c880320599cc003015ecbc00407192d40062080064700380080640821cd30005b88002020a34000a0800167080022d0779a1003c080025901cde8808608101f900063482340800199011da4822603f258000608003730a31dc801e01d5e00056080a757008a6483fa08005cb0414008044151fa800221631940044a28774000a0803bd10491b8800608000c10800101037f2d0018,
  0x819489000118800cab0fb004ec08462310000b8805a0cbf2b30000048060080be9f00028c800408022a300c7a48006039a50002a08003c700567c803c080817f0005dc807a080032903c2b080c421a0c8000c1448d000322b7e9c001e0801709029bd0801c04cae8006604a04c00140800a491c7e4c800a80aed000cc080014b014d1880080806f4d000b988034622080000e78dabc006674c9a800b2080c0ef001d1c836c262cec013202947800800902f801b006bd28003c0be5a000120868afd00016480820800a2100b1d880200bbb98005e080008302f3ac801a0941d8001208045af02f64480b808006d9018b0480060934ef10000188038257378010c379260025ab9c104006a0f72d8006c08001af0800293041c410032080a71500030483ea080046908004eb004629009408005574ffaa080242cdb880096090cfc001a08135f50001188022,
  0x8032cf0034488006179ddc0012082376b0000b8804cca7b8000180818f05001d70816e41880c000e10104800ba57c62c00280800a5701c73480960d44d8000808015c1000e48808408007b50331908030083dd2d0000d0801c081b469000258800201e16c00460800653492018802607097c004e047ec00516081a4c7000154803a08c1207000060802c0800b8966dc7881b46a0da0001a097993300001c8030316c8400960b7920002808001d3d156b0806c4d71c80012492864000e0875745000038801e080c71900392c803408d65bb0000248006080029308002d70073c9000c080015d34c35080420a2f8400b0087f1fb00002c80880804a1d00092480622a1f58007e70a27c005e0807ba9002e80801e0809cf1003d5c805408180e50000fc803808004b100311c8022294f48003202f02c000ac72c9002a0ca02f000180802a65090000800e0800b2d06481c804e,
  0x78b4c008a02be30001408e278f00002881d8080025108007b5007e7900080820e1b000758801e1d90d400040c64ec024e03b318013e080033b41dbd4853267b1f8005002097800300800443309058806408009050f7260800e08017f5004444801008c0cd900003c800e08d4b8001c2fc8b00026102dcc00520d5720010226d57c0014050ec400220800f0705ed108042246864001e0800137080430800204196c00880e87f4007e61caa0007240cb540002080280d00ce18800a08005bf00675c808a2243d0005c0be4d80054080538100911080826ba0b400e4029db4013257cc0000aa40421c01f6080004308000710dd041000e0218bc007e07c088000c0800685006170803410e1f800240800191016260841a08000c50260ac801275af98001a0801849035a8c807c450b1c00140921dc00f6,
  0x50bf6800500821e8d00011882280817b930001d8805208020a100159c802c13a91400240809f950004b4801e0806371004658801c0809f77008d308020031430002e080247900369c8018081c50d00117c80420815b570003c08008035bd0003444860800120800223084234802a7a1cf000120803eef03f6e4803e083418700005080e88e3b600030080008905fa00806c080269b0dde3881be222b0c00d6343800007216f52400e608007cd0a07f0814808065a50038408018d69950001e08031730005c48032313970002431b3e8000a080001f54900c80960800de70f63d881380800b1100d69882a008072950127f8801e08002e36f65c48024080003b084ef48002049b70004e14648c0066033718003a08039b303b6dc803e02ac58000608004693e84d4801608009d905b860801408025d9022d08804e6bdc0400060803c5b009af0803008209470001d0803c080645d0006e8800a,
  0x5c28000b00370a0001c0eae88002a08001c100d67480c00801279001014800c08569b700015c80680802a010007dc801e661d50004c856368001a04adbc00843d19b4005808003df373e6c800e08032a70041908022080008b072c0c803c08002bd0178ec800208005bf2133b0802208542ad000234801e0800e2701d8508044829b6800060803b1b003734800c08014750010f480de401f180334031a400038352fd000fa08008f50c344481220800b93087568818608017e1002884802805f124020a20569800d208001e702a594802a0802cad002370808a0809e6f00a08c808408018b900cffc80020babf00028080030570df408026080732100c1b4803c080099b00b4d48016028650001408001cf0165c880881015f8004808185d1000e28800829cf48003c08002cf1eb1808072382784002408001670583f483ae08005650382d881e0080045d023bd8816e31916c0052,
  0x2ae53400240816ed90000c48034085796100003c80260821fbf00079080180855b79000040801e0812a8500041c806a080477d000b7080200806ca90124d0817a05374400cc02516c006a08036070798f083c229b7ec01ea08003711b7e4880140803b2d00d070800a1ec774004411b004001e085616b000238808293426c0024ae94ec006c0819bdd00042c80240809deb000b348002080064d00b10880040807b3b00174080180807e6b0015f0803c08000650800419040e7900020947b4002808f124002c041704005801ebc400a208006f748fa98806247c81c004c08024f50161c4803c570e1c004a085cd5b000290801204441c002208000970a1f2880320819e3100016c8082080015d1e0cc0801e080098567b48c809608044db0047288050b256c8011e0ac56c029c080062f0e04ec804608009f7728f28803e12a5d40046080055701365080860800e7500a2dc82b83fcba4009a,
  0xd5b10003022b9f00060080183b0532b0801a29f5540078cf407c006405067c0134046b1c001651bc100020080cb290036708024c96e780010080c203000138800808536ef000038801c0800e5701a40080205951c000b2180000b080006b49e2c50018080360500ea84845c0c07ec00180812a0f00312c80187e6714000e4ceae800100261a8000218086c010c063174008602af100006189694001e05b8e8002408023e30069e080720801709010ffc802a0743d8000c080080500df9080520800f3100366c80aa08a51800ee622eb403300808bff00c47480c00800de50c1b2480360800fd300435080440805bf3005e7880820e8c8c001a08001b7080045d0099d1000c080a8fd000b188078022f8800340800065069a80804208031d503054c807425d65c005a3793a000040813e370024a8802c6aa200001008002f9258f60813a,
  0x93f930003c08009d9017358803e1344bc001e080008bb58740802a0b572400c42524140036084cecb00004880fc03450000ba08a80401d608000170c68e08004082483b0000a880129bcb2c00260990e80028082f9a500043880727ceabc032003c6ac00782be1dc00780593fc007808f3240216516c08008e2720f4004408011a701333c800408039eb00ec4c804208002cf00c6d8800208009fd4409e48016080287503c2e880d408088610002508004081ab9d000108800e0800c1103181482620801f49001758802608366dd0002e4804002c70c000e0801327070d20800a081058500165c8048080001f08d1bc804e0d01a0000c080654d000438806e086b9ff0001cc80900800cbb2098b4806a18436801220827e090000dc8162081a70d001730818675751c0006a30c7802f20b8a7c001e0800d8b004ea88056084ce17000154800408000ef08000fb02c8ed00ba,
  0x80037300474c800808001a35f549c8364ceaf3c0050110dec00ba08010e7027320800a081c6690000fc801eccf3f0006cab9108002a0256ec002c53dd1c003408be8400262af9e8002808354050001988024022680007e045aec00d4080010d17386c82920800cfb532c08800c12cc60007e10bb1c011008006bb01e0dc80400f20c4007e080e1c10007f88044080002f0ef980807e11aff40018055ff4002218651000b657491c0112109680014c06aa18003c3b4d9001489eda2000240801e2f00d2d8804e08000c10ff234801a08002f90800463008f6900660803e0f01a66c803401c074019808210f10001a4804a090e89b000010815a10000114c002c81bc07c1ac0018080127d010f4481045c6b3c00184a767c001e08002e70ad30080280a5bd0007a60482c0162b015d800f09d14c80154,
  0x8002093eb04480d404093400be577560003c080006b12e7d880480800599032ce8804410d3300096080024b07a47c807232b6c0027c02a78801ea080128f03323480a40e9a8c00100800e5d00830480260800e171051c0803c03b6980082084d28500032480d2082136b00012080661f6cec00540800ed15a3924803014e5cc00320bd3380046080009d08000a742d0bd00480800e870045cc80d209b8c65000018823008672e300015880287e9a98002c129b6001180803f0d000390811c080015b1b84e88052080052702909480145d157c005e24bf10006608000950f78b4804444cd1404242e329c00203f4f6c009602cc68000a0800b6509dddc800808d7ba500002c80160803f9101c0988030080359b064038803e080032b3f87ac8016080005908000c5042a5100c0080975d0042f080262133ac004e768518001e0801f75001d9c8156080006d04798080f6b2655c0004,
  0x8009051463d081da0802e97019bb481820227f800b20801b41111b348240d10f34003608c778f0000488008080057700921880840800a1f005e3080100286b000560800869026ccc802208002a500bee0800e08015290325cc8066080125f1a0ae88012080f48b006674803c960184000a098f78d000018812e0802dc50063a48088080085d01809c82640800bcf00a734806e083cbdd00008880ee080001d4ad0e481680801f0d00d6ec80140801e9500076c803c019d5c0016080274d006300800808f45cb000050801c080201106721880900802c3500a99880320800f6b3a32ec80780a0f1c017808062e9002acc81dc0fa6b4005e08039fb06c7e0815e03018400fa0800a750d7bb0805c080075500ba68801e0fbfa4008a08051250005d8805e080022d08b3a48002082f1170000b880240800949a008208058080116f002b5080840800455023208805008019a91398b8803c0886f570000508028080186722380080aa03c3340022080035b04a7788072,
  0x280e60004801c9500012081f069000384806669e460002a1242cc001a01a24800580801cb70f3f188036080752500063c802a081ab6f000888804412bae00028084d039000330800608346c30004a480320899b05000020800a9985ec0024080094d2569a480606449ac00660803d33002478806e08e7ec900001c81a2080011504bca8802a08007095b6ee480020874c0002807ec90007215752402ca3d5f4800986af628003c08083b9001cd08222080d68500161c802a08043c7000c68806a14c07c00a27c81200008080085d1145b0804608008f91789ec80320929f290000208082080bb4f003ce4806608014d500555080185b3e6000c80db8b0000a08001fdc1ed2c8024080185502ab348080088df110000bc8090025bf4003449b0cc00247d3ebc001e0800611022128800e20ec04001e30ecf000364bb80c008e0801ee30008e881bc,
  0x8010910015e88006080160901511c805a08001bb080023300f029000a178af40020067dd4003a0801cb504dfd080080b83c0000676f74400643d7b2c0006080090700bd608014080d3a5005bb8803a080467b00039c804208001a50b91c08014019f480040080098f01a508802408835c300009080ae82f89c005a080179b000e408038080083f00289080781f1ba0003008003fd0f3f808048080b1f10017908136080181d0032048042080000b21c00082a80800d21005b90803006ecb00010080a0e5001d70800603fd2c00c6667698004a080125302daac806002b51c007008000fb40e00c80b601f598044a080654b005a64804e332d28003604af3c0006080052f67ad70800a080006b06d494801e0800059080011b0fe701002408026ef0a60c8801e080e71f002dfc803608014cb00bb50803c155208005007ca1800100802291018648805a0804d05002b1481280369ac00e40806c3500d1fc8016,
  0x800119080023b0115090054080b6db001bc0802c0838597000278805208003ad0bc99480a430e98c001c161ba4001e0800463042918804201d7b400060a0ae8001e080010702d75c800e0817551001a2083e40a2200100000881904bae78002601b5b400120806e29000c08801208032990558bc800c0f17d400160647a003440805d6d0083f880ea047e04002e040878001a0c14ec00880809a61002274801e5089f800963b7a2c008495ea04002408047a500195c800e162a3000062908840046080051b0050888002a68b3c00c008034a5037004800a0452a0007420b8c800400800f47023da88002080045d18a19c80a001d694005602f0a800ca05502c00140800083470f44802a0381e8006401bdb0001204faf402ea0969f803162cb31402463d1d000144080085d002a18801a080bfe10076ac8036,
  0x4f6b0000843a8c0002835a2d00008080048b556220808ec873e4006e0a4516d0000088064080409100f720815e0801d3f007bc4806408026d509228c802a0800151012558801a0801d2304a63c803a0a5360009c08007e1009228808c08014e7003dd08010080441700e3d0805408d099300001880960800607022a34819408007b50119bc829e0802d3b097f9882ae0808eab00043c8030338a64001e080010702998080461a5efc00020800c910b53908030080ecc90001708006080063d0be3048016450d08002054efd8003a080116f018c54813a08041f301e3b0801203752c002a08047350095688004025410009c080e917001908802408001a5074e508030080030102bef0811c29dfb800780d40d800f608032090007dc816c0800409040adc80480803b1b0010bc8026052c7800580800035911478c02008009d91bdcb88088080095f0c70c883620802b97032d7c80100801edd00819c800e1005c80010,
  0x747c4007208018d926b89880a2071084005408000e3080040f011c4500280801231003dec81e888b53c013c0804031000a7480aa0804dc900053080229dbcfc003803701c002808002f5c6a22480061d1360004420a8d8000aafde2c00740805b970235248142080009d2b7d4882120806e45005cbc80d635d3a801b208022e1000c04802408001e7345c5c809a0836a03000318805a1d835c002a08010911b26a080183a2090001e3f5a3c00e6ac48a8003c02eb1000a0050bb00042080c2d500038480140816465002e5480dc080047f0128f4800229535800160485ac000608005771b9090802a085e7d7000114805002be7c002a08041f9000448811e08009fd0079a4805c01cdec0048020c3c00580501840026080007108001250f606900700801c450092588084080009708000b30184e1035c211708002e08009a3006a2c815e0800abd1d0470803c080006d21f7788004,
  0x8728270001bc804408045c700f014810e0800a31580bb083cc04f378003a02b14c0008081006f00019c804054732c000cc4a1b4003c094cbf100000c800e080033553d3f8807e08dd1c008a080038f0403788012081ba25000104800a1667a000120442bc00180c36b40030088e24f00003c82ba08131990019e881c60800ec3010e9c801e036750000c08131a1000198800608000250608c480f077ce8c00cc080265902c55c803c08001df080038f00a4f50140080025104f0b480a879913c018408013df001374800e080c7e10014a880240220600036031564005e08021850020b88032080094f006f94800a0801bd1015f0080ea22035c002a76cae8001208aa0710000cc8008075ea400120800e9b049b8080100800751016c208060080000b14c3a080de38ce5c000808055ed003b248082051090009608837d300003c84744d4b1c002a0e8f680006080079f013f8c8038,
  0x800d130010fc81620805fbd003c1081e00803ba700173080e401f478001c080164515ce708032276f7c000c15ea8c0016073bd8006c08024670006908054080018d0aed9880362f61e4003c085d93b0002c480500808771000254807007d60400981e403c000a08002f502556080980836bd1000290801c363408000c15c960007e080e4cd0024548044081e263000b44809c147cbc001c2c3f04008a100003b330d3881400a6e2800b804e4c803c6080002f5ff51480263912d0006a086de9100006c818e080138b0080e0805808004a346d4308048080ed79000120801a74c6b4000608c31f3000020810208014b119336480ee080454100f00080080450d0003408012290133088012ad223c0006080142f01a59880620497d4003c7ae7a4001002a0cc016e08000f10985e080140da258009c080028d006040806c0811e6f003b0881bc0b05f001ae,
  0x1a85f000a40804f670009e8805e053c1c004403ffac003c08000c5169cac80900801a87001f3c8022081b9dd000138802c080094913be508046080543700b55c80b00c6e64f000004803c886424001618d44000148bfdf8000406a650007e080025103af5c808c080214f11a5bc8070019b24023a083e25d0003188002bc210c079e0808dcb005db8803c080763d003c708012062c2c004e258730003a1e52d4004a1769d8003408019fd007a408018c645900002082379700053c800a080013901fc9880120806d250037a4800c1a27dc007a081158001697596c003608001150ae2108002af66e40016261a800038080531500c9b0808429367800040800b99037b008014080033704af7880100301380062126d34001e08007bb0020c881320804fb70009a48120080175d081eb482e60e5f68007e09f2f4004408073f3005fbc8168,
  0x42764000408005110c34d4803208090fd0001d88088085d88006608001855da7dc80a8040c140408a534bc01d6036010006c7219480042027b440012119ad00042080315d00110c8028af9fd4016e0800d551ac820806c068a78006641b62c000803a7440010080393d01d3ac80180803b110319448038080040f00aafc800cd84064001208003a901b5f08006081210f0000f48004080429d00dcbc80aa0622e800040813c4300024082f403832800320801e13001dbc8006082bba7000088802e0849df500012c803608000fb038b20829c080439301ae488250080d0ff000198801a08024430475f4800c0800b2903f5248012099688000c0803f3b0004408052026d240060080146f003ad4800221b0a800127dc13401420800ae7630690829a096f0c003e08007ed01bd0080480807991005890801c0fab1800120808c1700159c802008000c10286f48022,
  0x11f16c002c08004250f2b1c80600310fc00040a927f900000c800e0827157000c98801008003f1004b1880429915b4003808ee0a300001480d20800f29001630808e318b7c0236080217d04e8f882aa080e77f00137482fa080015d080028703018100120800a97010a7c803608071fb0003f0800e04f07c001804df54001cbd1884012e0803f37000c70806c0802abb0054388058080b5ab00517880060804a870164dc801e05c0400008080129702a3d0800a087c240008080026b11ffe48004100001d17ba94808008058a30180f48078080006d02462c806c08023f90babe4814803885c015e08002930072d0816e080f2a7003d2480d608000e504432881fa19780c0012086b7000240803e05043f1880220a0cb4300000c802a4729b0018c0c92e80138539748003808329b700005880060b8ae40024080009d07630480b8080916700a194801201ef90000808003b901748080300db320001e,
  0x80092320eee48002080c3830008c0800a48a6d40020080e18900016c8006097c6000180801181000d10803402c3e8004a0801a690090d480be3412080162080494500251483da34dd4000545a9bd80012088b9400760800a63033d08823c0bae500046080041905bfa4806e0a03e800fa18306c0080055ad40028080187d000aec8038312e5c003a1d8b00003807da100016080003d080023b064dad00c237cfa000301d608000840df8e800a6360b6400660eb260004808000c708000e5047eb1010a1c387401ae0800b8905532085e40885c3d000098804c08000bf067500804e7d48f4001e080013306a1b8803e0800e5701568c801c34dfc4001a084939d00004080060859ce100014c8006d93348007c19d8500018b7240000c0067980002008000670e7440803408bdc6500004880c8082869d000b7880544c60a0002e,
  0x564ed8000a080011519b66c80f80801cb700f664800408001990162e4805680344000161bafbc03de0854c730002588486556e2400720394c800140801727000ec0807e1cf844000c080161500dda480700801bd100444c802a19f278001808027190011b8800e0802f2701873c800a08026ad001f08800208890dd00009480300ce254001c7bf4440008030244002433c74c00b208000a707d4c08042080040747f3ac806e8bec2000540812d9d003038800603829c0060080028306a58c80720810a75000548813008009c70096d8801a04b8e405c208037450657908044080017f02a058806613bb9c001e08013450021a0800a08061f1007284801408388b700050c804e18d198000406cd800014085899f000088802e080b7d3006414802c080685700403c802e08001f7091ed880205345980012674b0c0018080228502c3d4804c0844b130000b4804a3863480022,
  0x1433500012080374f0006348010080085115162c800c551964002cba0e5c001808005d100ac0c8054756974001208003d703a4808120080008b0a11408118080108703537081b20bcaab7000004810c08016af02880c84860e5848011a053bec002a0480000030047d6000082e6610000c0800d8b0638f880ac27db6000120801ebb011ae4802a0807d330002e880140804783002480802a080317f04b59c800609952000b80800dbd0c1ef0804e68ae7c000818fca4006c080327b00084480ba089d5d300009880ae56cf9c019609ea900602804884001c23382c004a08006230f26e080060cbc14001818ed1c00180221d40090085f1c00160802fed00b898801e080018d381eac807874724c003008349610000848002080064d012b788010065748006608034570009b4800605f76000b008004ff006c408004080312d0141d88020,
  0x3ddb28001e0a1a2c00d208042530007a880c661c52c002e0833e5d000600804a02f4ec03c001d1040016388740002019a0800082084095100051c8008c996f4008208010c9001248805454f54000860f7c3c000c4129cc001c08018130d3f14801e082326d000828801a603694002e0c1cc80044082aa2d000530802808005170057c0800208063ef001e64806608001b108004e1014771003a080102103e5bc801e07d640002003ce0000be0565ec049a0801b2f16e4f0802808019db1b030080182593500014083472f0000e880280e50c8008a08010fd0075fc84ec11bc5c001a0ffd78000a0801fbb0035dc80200505b4000a08023c90809d0802a117684002008016db0396dc80040815fa1000bc4802c08031ff0068a4800a390e88000c565290000e87ef84003c04a96c004839155c005802aa5c0056,
  0x812dd3000e0c802e176970004a08000fb1483648018152d5c002e15ed30003c6ca2a8007e0800ceb0169a4801e080001d0d23c0801206e97c000208024af052418809a081319500015c8006080017b01ace8805c0203e0001624828c00240818c7d00012c800808005e7656a04803c0800b6f00172c802a090d23d000050800a0806d5d0004ec81220e9188005a2ac8bc02083ae954018e080dea1007528808804db3800080803df3001a08800c3f48e00078137ab00118080006d08001af0330c10414021198004a08000c1a4435c800cc8bf9400100805bfd000564800c08030ef003c6c80620800c6d006d10800cc4bb78001cb37ea0002a832b54001ab4e70800165984f4006c2a2a3c021808041b700ed1481840800373060ffc800c08000fb080011502fcdd001a326090003c022c1800282b1ad8003e08056f30003f480ca08016c30a0f988038,
  0x8005990038ac809608006797052e88002089f41f00006481060801f7b03eb38800c0801dc501c2c0810a080044f02847480d208011e703513880580820f8000e080356f01de4c801e08d5df100008080460807e05001e2480b64198b8003a0810cd5000c0c800c0cb76c00184ca514004a08b3005000088811a01b754008808000b5053fac83021107b002dc08045a3009c38800a0802a9d00f51c800608026050049c880060802485004c44803c0802141002b2c80905ed67c002a01ed20001808637000cedb95fc001e08002f50800305005cf900180800fbb0209388018080224b04c3b8808401cb1000160800b990cd0a480d2080417700e820800c0b44f80006cd13c400ae0c1ce00024086535900007880023b0a7c003a08012973f5160809e0a7674001808009c7004b5c810605380802c408051d30133e08056cc4dd404e650d128003c02d6700052091fd530000248050,
  0xc0736803980802615000c2881ea08001b7080052901251d01400800e955636d4802408042cb03a2148012080703300e708808ebe0e24000208005f300468880585e2018003c080060d00f2d08030080058f016bf080240803edb0005e880ba042144001e0807af9000ca88012081212b0009fc801e0803bb9012d088072281c04001a08006b91e1100811a040f9c0064048abc019401a41c002e08001bb00ac808026047164014e0829f5d00040880aa085024f00032c8082080c70d0018c080140b08a8006a0801db7127c74805007656400100801871037be4803808001c914279c801e0800209019ac880760805b670078e4804a08000bf047ae88034080031d02db708014080bb4b0003c8800448da4000b67cb35c008a1202c00294084dfdd0003f8825807fc4800340800071596a008012aefd2c000208011fb0072888028567228004808e0d8300004880a808107fb0038b88062082701900041c8028,
  0x2c8a8001607f62c004251c288010e0800a39002e5c81ec055dac00140d91d4000c34d92c001208100010006e0803608001e701f60480060510b800c6084c7c002209124d500001880020807187000cec8006162e480048080565d000ce880120816ceb0011bc80707ec1bc000c081cb71000a44836608003a1031a70826a10acdc003208002e709fc88807e1ac1640042098798001008000650ca3c88032080131900d96c801c07f17c0020081c2c00342b30ec0012082029f0002d08008080031d006d40805a6e4874000a0801ca50008b880b0080029501bfc88054492c7000361314440016080152b1446a880080866047000188801e0da8c4001295e1380076b2404c00d41f48fc003c06631400ea33c338007e080004317a2148108080cd0900088c80361dadf0000408003712fb2d8807e080e879004c748042,
  0x1be87000280253e000380809caf00539080340801a4d019488801408072cd0019a08046080640300927c8002080080fcdfd5080280800d8d0027c08060054a80006604059c002c0392bc00244108840076b132280290038fa80588080025f090e9880280800745159d9880080803fad00060880040283b0002408007e100d998804208018d9014ea4804a034070004c029868001e01c44c000e08002810f1b4080700800727055e60804401d3d80078021e9800d808006a3054298801008016f70038b8801869f378002603b29c0034080015d1d225480a8080236b01f2e480ba5adfb000241a4a380030036a0800140930a00010080de29000180800208001df026ad4807c58b03c0158080285102027c821601a27803940800ceb0472808006099d7ad00000c802401b864002a0801391017b98801203d28400bc02e894002a,
  0x800d21008ab880041523d0001a01c56400b80806109005e44806e080961f00ec508070b19db000080e2480078a080030500fe3480204ac75c000c4a6c2c001c080011b00f0b4800c08015f70056ac80480a6a3400240810b790004748008b05984001e0806a7500bba080240fb198004e02f4bc0016bf4f30003608a6fc001808281d5000b34802610cb38007801ce0800760a7a9c001e0874c41000030801a0fc11c002e07ad0000201592c0004608011f5020c64805aaa86800276095b9ad0000248456722ef800c80800da30475d8801e07d164001209d828007203a0f4005e01ee2800561641dc0012354098006a0800e5d06dc7480380827d4b00086c811ed3de980030182268003e0800c110094ac801808313ed0007548004080413f007f7480420800083035670800e081127f0013cc8072,
  0x804adb00cb348080080011906e02c80060803d3700ca18808823c9b800660800f430017948032044cf8003c136bb006e208123fb001d7c803208033f10024388004079e6000ea0800751004b9c8026080295d07c9c0805a080078b1942f480302904d400240800f5b0bb654802e080416b01fe78806c08003d1007110802012fe30002808000a305622080fc08001d300fdf880120241440158357724002210d9d0007a08010c907024c8018080010d08005e70152e500940ff75c001408011fb002b048256512430001201ef0c011a113118004815a0c804ce27e4cc003808004a90124fc800c08006fb0032b480126531400022099f2ef00000c80324502080048083d7c300017880120800f1700fb8c802e2ee198001808023c50195d880140800bcb3c3d10809c025178003c0800cfb011000804c54d75800960802f4b0005048036080b893000570800648278400e6,
  0x81dd050011388166028d9400020800c0b26abf880d208016d30023548612840a9000d808008510026608012080475d00295c80580803c2902ea7c80120b3b68007208014e71fc824803c080299b00071480320d7e78005a28e644003a080006b1f9c80800c0842c770004c880061a8d04006008000a311048480420800f53009588800208014d50271048082080045543c3b0802008008e1002e70804c08062510007f88008080036d00cbf880040800fef00dce0800808005d50493908040030e1001440809739000b28812c030210018c8e0848000602736c0020080141b0ddb3c80247e95bc00ae08003f528676880820805fcf000a4480960e3028059c0802ba90bfbc08048080065b06bb70803c08084830015b8802808004091e8868806809d7023000008801036e3b800300805e0d00823880141429d000062fc9e400101d8224002a0812bad0010b080060861fff0001448002080510d0384a08046,
  0x80477d00290c807221feb0001208000f103d0f4804608320db0001e080de76d6c4013e080013d4fa358801e087b0970000b4800e04f850002208008ad0078fc805602f960004008000a7656be08002080004903ec74800c0800b1115bce4801208009ef001d60800c85bec800a2080cfef002b1c801808045ad00034c80180e08cc00e408051110050b4804e175300002808000c10268b080fc05e998010408036f7001a9080280b9fa000e0083152f00052083be080014b0120cc802a08001c1214ef0805a080e963005634800e08193fd00080080780a46d5b00001080845ba2e8004808000ad062ee88046081171d00491480b004c7bc002e0804a8f00075081ca0800b15001d8c8078042b3c00760800a9700b040800e0801615000a4c8046080039700da28803809326c5000028802208002bd007b3c800e080074f10ee48806408025070a7b80803e08000959ef96c803a2da53000541433e8000c0e13300014,
  0x806065001d3c80840656ec0396988af8004e08000df0800209066c75000a1adfd800cc0800bf501098080680809c4d0011b080220805b250023ac803c092034003c0dd844006c080035b0d8b94803216bac0000402fe98001e080f77900014480bc0800e5d00e5fc809c08009ad0092e48064674394010a08004d505f89080d60805633004b54802a08001df0114908044b147a80006082f8cf00005c802e04b780015c05e09800140202a00088063d500030080043f00f5d0803811b2400022080e339002a9c8012080002908554880180802e25000d088090080189d129b288060571d58000602f3dc0020080e2fd00022c805a0841c810000588012083c5bd00033480f40979ca700000c81c2c4b168004269ec04020a08000c748b0a0816e081227b0000e4816803ad94000e09e67bd000008801c034da0000e72285400600803b5300044c804808139130000ec8060,
  0x5781800069166c4003049bbec000c0854f4f00013480580805f6301d9dc800601cde80020d1a99800305c26e800340801ff30021c081e802ec90006408006df003ee88018080ade7003eb88030080a00100bfb88018080075506d2488056081900700017c805282c15800262bea94005e04431001e8d7c9c000d893a4b00082080087116250480020bee3800fc065a50017a0c6dcc0078080052f0c7cf4825630b5800110038720000c081a309001d4880820810ed90012b4801e080321705adf88024181d40002c0809043000628803001fe2800ae04d354002213aa480072080332506305480300801a2105436c8054080ca9300069c80120800c250305b880420a33d4900000c8056080043f3d31a8804c1e8f70002a080582d0177e480240801357013a9480726ebf50006ca0561800a407ef700022080070930222c8158,
  0x8002f90291f080080800ce302af20808e080184d03066c800808266f50000c480840eddcc0042082770700020880521013ac000c08004e108006650072cd0078080f6370002dc8054099736f00002480b61d7e7800e40801f9d00b1e0805407d0d8000a035f94003c0800257542e2c833e080007f0c9fd082b216aeac0046052980004408022a300bab8816c0e36a0000808197bd0001d0801c18f2b80030080164f1355e88038080170f000ad8805808070570015488008080011b030e08801c0c9e10002054e39000224014e40042080189b012f48800e080076100f8ec800448dbfc004808006a300533480d20d0890005a08007cf004074801e080015d0102c080900568e0002608009ef00b1ec8142080401b00711080121eb1b4003e0801a3f0ca6f080460806a910002c480424045200030039fc000240648d803da0801e3d00454c82d408004fd0e835c803c08b1001000024800e,
  0x803d3f008e20809003bac000f60802b690038c481e6b3512804a008017c9001598806c080160f007af0803c08014e30f0b98807e812d8c0006080149f020a70801c0800db70052c8800808049e501b9b88040080b875004ae880080857abd00012880302620280016080023300711c803008004493d5054802008057050004f480581ba92c00322dce18022eb03f84003c083f14000a08005cb651b10801a068a440018407f0c00040836d3900068480aa080015102edf080100c22b0005408005f303f0a8809c0800ab501f710800e03238c00fc08000dfb39b3c800a0802c59005718802c0a99d000222405c400b6080026b00b48080ee0800577012dbc8006390678062c08012b500344080340e1528008a082a2b10002ac80065688d800ae080016f080028702a00d000e08012730eecc080420608cc00240800c4101995480286d592400260802683005eb8800c05c7400028,
  0x6d7ca0043a0fd474003c080485900f3bc801e08003a908ab9880ae0c473c00700800751003b4c82d808042f1048bec802e08648af000030801a080247f0671ec801c080017f070bb480060b8908002681393400240303ec000a08403250005d0802a08034c90041dc8036080658d0003908024908058001e08038cf00882c802a08010510b4eb880800487d80036057c7c001e073450002408003ad0043a8848a5abb74002a08001a3b9e620803c1b2508001408007b50193008012255bcc00240807b1900df64802a08084f7000dc081202ea800016e080011b17a71c80bad6a150029e080205f001a0480721204500018245ee000680199300028027fc0001e01c404003008001bb014c9480025ae4e0000c0e1b08003a080060d03a044801a080ae8f000fe0802208018ad01455c801a08060d90162f880420806d7b00b9a48072a6d3000010,
  0x8bae8000749884d800700800269009918802a05a444002608001af5bf6d8801602fe44006e0809017000490800610000ef1118cc8004080155f00e604802c37a894005201a400001408014b7070148800a10c6ec001804e21c00861c4e58003c0803d1b00469081368001e400d20808e7900060080983d865000300801da5032c50870c080007f03421880b6080040703be04800a08009f5b0a2b88006080077902f5bc802608004cf00f380801608006d93ab54c800e08051d300f248803c08002a501d0c0802408d838001c0fccc00056164294000439abe4005a080cb65000a98802a080006b08000f1172c4500260807f6100c92880de14aa6400ee080018d0151208006054d2c0060324024003c06f57c00080690ac008e0800c730013b0802a080116f11ddbc8026c9437000040800985040ae8803c0801271022c5080800808dc5006110808408001910099888274,
  0x85d0400440808a49007e4c80ac14265c002644d118001e52cbac000442c234000201cb40001c08035e700268880f225d51c002412a174000a0800373007ff880020d952c003c084b33100004c81020818b65000d4882580971f8002a0882fd3000034867008010f30017348030081d3ab000174802408050c9009e0480440b31ec00163c931800080811a25004b38802e53dbc4001e07c0e0005c0958d77000028800c7364b0004c2016a8003e77bb7c001608d4b00008080085902b0c0801643d13c005a08011a104596080bc0800abdb66408806c080647500089080280801d4b012e408014d30988009a8de934001408057e50003c480d03db8dc001857a3bc0006071160002604280c040604f75804ac08007791eb17080100807fb50089d080480d26000024036708005c950b000040,
  0x8005fb00e810801854a22000540518f800b216e9b4032a04e840028a0800905001bbc800a01f06800903a13b800cc12a4a000200d2460001e080491900f0dc80181887f40022080156700dd10800e08335e300004c80880800a8b22fa3480d208030670007e080ea552ffc003808004c10f362c803c080436900f9448018080a5df00762480ee08000ad3258488012081a3710016a48054d7f81400e602b1c0004c080052907ebe8802a0e6eec0048082d2870000fc80b602fe4800b41cf7b001da0801025098cfc800a0a1088001a0903ff700002c800a080003b8c5da080600800b6f363c6080082676b00036023b1c00300801c810e69ec818a0659700326082a6d100058c8166080090502ab28812c727bc0003c080004314ad68802a0800679116f34804a080de3b001960807e03f8a400820800061080010d119d6100189668d0005402bd88002a,
  0x8001df0143dc82f44b13ec00180932640038080071fd8c28c8048080854f00b0ec802a08029e30099a0805849c350000801c8e0005a080d96f0001cc803a08001f701e3d88018080035f2cdd08804208016f90386dc802c080b63300275c80660804b6d0005208072020ee40006080012508001cf00d6310012080230b031b7c803009ead4005a0823c590000c881665e9b8400387276cc005410ccfc01720800b2d005850812802ce60002835ce5000120f46d4007a08001a504cbc881121cdbd4022a8559400048081975f000a9082080f2d60000607e75c00720802a6b0027f0801215ccfc00aa5690f8004c068ca00002030c14007c07d5440026ba8fc8009408052eb0013b080c07d3310005a080a2890001ec807a01cee80028080013d04ca58804a038524000a08011a70db930816e0a383c002c0801ac90c7d5c8006,
  0x80015d02772080080a2430008a08004cd0204f480340634a4003c080240b02946c801e080003d04ed2080440802965000c5880b203749400ae08122c90002e88056082110300011c80600802c2f000f7c800a08e5d8001477843000360801e17000c04805a90d2700048080014b00fc8081666d3c44003e0802fd1003098800c08022730035e0804c3d9db800240801c2d00e040818208266a5000a3c816c080042700b5d480d2192b4001800800d2b0180c080382d08b00058080067f0056a0807408008ef002d9882800615480098080134f0ce7e8808e08001fd019fbc806e1a3b90000670e5fc00183ee10c00480801ec7041ffc801c08017bf012c0c804e0800b3f01f1d0802a0800b570649a48032d0425800784007c8001c081930f0004b080080d6700000c0807759011828800a08006b90136148020053134005a08024f506e420810008011830017a0825208023e3004d348318,
  0x176e44001e080a55b000b70804e0803121000b7c8012081bbb7000330800608002f502c2ec805404d844006608001615c4f90806608016550b094c847a080179f00381081760897940084080217d00d7fc8184080051500a31481680821bff00093c8014080021d2550c480460f3f90001a8c2ba4002808064c7018b9480e6080158f01778080060800d03001ec48024918b74004608121730005a0800808001eb02371080540800c0b12e4388012080480b0053848028080c93d00819c800e0863a49000038805a77c6ec007ec787d8003017b028002e551d54008603a5e0000603f9dc0018080c57500019480160897fd300007880860c4de4002801fbb400c836742402da0807907007278805a08001fd22008c80560e9368003040d348005416499000602c0c30005208015112047d4800c04ad8401d611184801c00806ae701687882060352ac002e,
  0x8031a90193d4805a0800c5f016a5880620805a4d0009a4802222daf0000c03e388005a39f32400320831f7b0000e0803605d3ac00220a161000420800751038c948002080040f0849b88012080035545578c80162e7688005008020ed013bc8803c446d80014408006070439288276083e97100011c82160800949036c20801008258310000c080060800425446754806eb3a358000408632a1000150801e08016b5000f54812001a5bc005a08013ed056fa08074a431f8000c046820004e080eee100511c804c082687f0007ec805a0800b1116a62880381a637800040cdbc0002ca86a2800160a19dc0096080dc990040b08030076770004803a3e0005a40194c0008080100f0181c48010080b141002e8c80360806b9f00a17080060ab72e100000c80441e3e84003a086b255000078800c382a10002a020304003601ab50001808001cd14f4c0805a,
  0x8003b3064aa0802c08000bf0800377012bc900300801a4d0010a88030100004315641881ae53136c03020c4658000c08000a70231d080104e7fb0002a08004d50c563481020801db3056778801ab5d69c00b2039c00001a0806947008b7c800608033ad0007408036080008307121c802802298c01ec0896a4f00003c800e080269b002f9080240803ec901b3c8809a08000df08002bd03b28d000e082daf9000058801e13fcc4007e0a97c0002812177000261e51dc00060800bfb0a5728803608033eb0006dc801c0800223448af4802c0800119018304807208012b90343d8800422dc700006080074b09594c808c724b34007e5c3770001808003d700d360800408d678001e0804031000dec800830a73c005a500ac8003aa02b7c00020800bb902a2608072080e59300013c809a5e1478043e08007c9a0823481d008002bd5887b480360614c000640e75e80014080017f01321081a2,
  0x800773002910804e60e7e4000c08d2c43000024804e080006708001191629c1002a78f1ec006204788800a801e9f800781149f80336080585500f26c824c080034708004c70115cd0022031320001e09033c0002080098f03ba208094080dde70014588012033aa4001e0801f0d00124880120804e950028ec802c372e5c005a08011150160e880a0592ed8003c15a6b000e613366c002e023bc8002408029d70aab808018d92ed0009808003ad080052900ef6100486fb4500066025624004e040748005a512dd400a6080059975b83881fa0804ecd000554819608061130183a8805008006c5499a0881261ecba4018408004c101389c814c5aefa4001820f7bc0034cebbfc000808100c300023c80040800d1f1046ac807a0274d8005e080249b003834806619b810003c84604800080809749000bc8804c080033d135b10809025b2d00138,
  0x80017f027b948038080bea90002bc801204d7a000780a5a30001ed8ae4c00223f8c10003829ae80002a08004a3005bcc805a0b1e68000c126020003008009550064008004080006b08000710389590014246b300030080010706995080f003d5d0007e03e7040016080025f080076d00ade900e61cc654003408000ef0168248026031948001608017ff006e04808c3d9e44001c06a82400120729a800e603b64401c8080067921d33c80a80804a1d002bb485b20801139000ed8804008079d500c3d880380844ccf000208800a03788400660807225006df880265704cc000a08001df00a848805a0808cc5000564800208059f5000ad0803408067df0009a8805408003fd31a9408200036c400022080064100633c801a370898000a08071fb000e4c80c025f32c000c491acc00080814f5300025c803c08018d703325480163473b8001208002872e800c805a,
  0x7e8b5c01c40800eb700616484b47eb7cc00180801af31b84fc8014063fdc008e084dced000150804208011c304e174805a08055b70004388036080003d080036d0476dd00aa53c338001c08018f501cf808032081091b0003c48078080772100f8cc80420804087008b58805a5eaa44005a0e56c0001e165bec0048080601100a67c802808247a9000ec480620676a0000c080023b0b2ef880221b75fc00800a2fc4001c0801633002634803657bb20002408002a101f428803c099a20000c080078b02ff2880440802c93000a00801e0800bb7010fcc800a080058f102b108078024cc00032532c1c005208052ff002d18802442eb5000603222900216026ea4047406e19c03300800745007a64800e080082332ffe08010080d72100750080120cf2f40026658ab0003408909b500004880bc0807fcd0052d08018080001d08000e50cba81002229e6ec001a537368000a,
  0x746a00056080038b02b52c80a0062334033e6fe198007c08000610800095c135c1003008004258bd760800c098286300001880120804855000f3c80260b63c3b0000088064083256300009080d40801f99073618817a31d5ac006a080009d060a208050214900001c0800511227028801208003590060cc8084809ab4006c0807c7300b34c801808088eb001e5480140803ec3000454814e01d6d0007a082cf11000064801252ca68003c080a2c5002ec080360793e400480800a39001abc806c08006bb00d3ac8012082c23d000758801602688c002608008333f6fb080780801069036560804e12ecbc044212bac0019a0801543001c1c800c3b5f9c003c1c099400580801319001e248006080d9eb0072c0806008028c1043f80802a0800935001d94803008006c5014514800e222430001e080ab8900c98c8024080665b0013c48016080008b147f00800826c050000c01f49800e808221a1000798817a,
  0x8014cb000db0801820ca0000020444440070453c3c0042080346d0018488074080439300c41084ce08003130f3274807e0abfb8001c656520001e08046df00042c802c0c18c4001608001f76874e080540c6798003604f32c0048080004705d74480960800823019a708104067768002408064670091008028080be750002d08084080024bc85038801208155290008ac800c06ae2400300800e4b15345c80e00800d010162948030080d03300129480160802e37012240807e0801fa50015cc81040800d1f0371a480301dba84001608039a100b4f0805a351a7406920b0059900000880160d6be4001a04e5980016080d837003fe480382963d4003c44ae9c0070cb424c00cc01e9b400c80f929c00900802ea5005174800a080016700c048803603a1dc00062497b00014080029500ca788072080d4890015ac8048080899b000364803608001512652988004,
  0xc679c8002c0803d8500229080ba080017b02a6a481aa08005ad006dd880ea019bec01780a224c004e0657d800385422280036080258d03f53c80821b23b8000ed43bb4001209530e5000028800c0a0a3000582b9f80002a056394008a0802e850019c8805c88e3a00166080164f060504836e081265300224880100801d21003018805a8f1e4c00260c9998017a02185400de0c7b8800280803acd00118880f824777801ec080028300d6d0801ecc53ec00120c87d0004042dc50006009d71000085db3e0007e0800773790d44800a027cf000240800d0360bc8880800384080064080015d080022307a10100064b26dc019e038a48001a08000e508001610592ad002e0806f65000528803608088cf000c24800e38d4a001421b3474026016991c00188df4cc00f62683c00078b390300010,
  0x55d7a000640808e15001158800e6c4afc006a1124e800c60813f2b00057c802019e5740124024bac002008018eb004e14806c0336d4002a0326f8001003289800fc08002a512beb0807808eceb700006080080807fc300dd90808a08001d301d2fc80c008025b103517481669dfb90001a236a4c014836fcb4012e02a2f0000a01a1b400ae080c8e3000360816a080095922202c81ae0802395006270802081e290001e1e9d540028083918500015c800c2a5c6400322d5288004c08000a70a0f50813808017d5093420812e080078d575344809c05fd5c01e408006c5035c7c8080715d8400e80800ae7257c64804e08002f5004f688002080082147195c80122ef6900030080f121005c30802808000ad080015118d801004e04233c002a0801a3f0bdab0802a080545f000624822e0800233018ba080c00d48e000d408000e3080017504cd99001c08002ab035d00800c,
  0x8024c002a08000e308003e50456210004028c68003cd847a000660c3bf400260abd580118081bacf001008802a030f0c003e8783480048080908b00104880100801091004e4880360800355038fc480502d1d3c004208114df003688803ab41d6400780800595021c9c8174084c1390001a485b40808d5f0051f4809403d50c00ba08013192b102880a8085ddfd0001988038742b6800240800e7d006910805e6823a4000e0831e1f0000588012080050b2d4894800a048c60005c0ac018007e080eaad00036480360804609000740805a080cc19002c8c80340803c890345b480300801d9506aa64801a081d789000250803608012c1002bcc800ad21dd00038b319a000a21d162c014ec1fec0002409049801580bf708008a0875c5900002c80e212ab3000960801ad50369b480c806445c006606b9680022032fac0078088c8e50000e482ea,
  0x8108110004f880481242d80050111a48001e0f82b4000a039be8001209972c0002a51b80008408000b508006230255c90016080096b0bcf1c806203d258001c0800cf70022b080145f9b7800220802275000edc8042080006111b7a08012080079d0d1604805408013690062dc800208069430132d080100800115080018d0716110018080275503d8c0806008000670a0c808012ad265c002a0800ed111ec9880b402a8a00012047b14005a080819d00418880600803a79004cf88018295548003808107470008d886cc23e1b0030a08034a50057fc8042080074b012be88006082a84d0009e48012557ef800b60300c4002208d84c7000018802425e6f00006943dc40012711120005c0801acf0095d8800a080df0100549c803e055a3800160800a3104b054800e080010f08001b711f9b1003c081039f00050880045511f00026080027726f78c8022080059f076bc080145726980012,
  0x282580094080005904c5f0802c6cf06800c674f98c002a080020bd5368881740be2500240080003508000b3063f110048080141b21a760808853ff100032080220f088c4c8034080022308300480080800f5900130c800a0802e250020a081e20c119c04d80aad8400144f17bc000419047c004e0242a000201386e000280800d2b070470801a080004f080008b03bdbd0004097c74005a0804789000360800e08001f709d7d480405508240012721e60008c08016cf00a7f8805e4d7ec400a843c104002a88ca28000604ef0c002629a7d0000a0800c6d0024b480141b148c002a08402f500014080181bb2900018090b20006608006fd005b5480fa08000a302dd20804e08315410004a480c81a32ac003c080152500e594803406f6e4006220687005fa79d26c016208003710b31388114049db0004c6dbaf80018,
  0x802d6100d6f8806008a7f830000488036080007106f6248042ad96b8001408004d5080074f004a21003a0801fb50016ec804e031a10017c08171430025a881da081cd4d000d04810808358070000948004275bd4004410000c5335eb480040978e4008011203c004608002bd0800359022e31002a1cb7bc00780f5754006001c85400b603d6c0004e080467b0045ec810e0210980070080015103f3d8807808006fb00a458808c073ee000460800a991399ec80260339c800340800409d2cae0800220a5a4004c08000f10cac7480323934600046080024b2a9cfc803c07d85c007208043270033a8847a01f4dc0354080008b080033d0a641d00120f1338001408462a100005080a808017950089c0801008000fb080055d0284a1001408125470003c8801808001a30496e880b4076c6000100801f510d4f4080560800fef00fadc800a5ac300002c260468001803f8d80064301f50005c,
  0x804e1d002354800607374800240ba910002e085642500030c801801bf3c000e02efd80018080170f0090088010080119b00d2d880320800823001c04804006905400480802ccf000534802c0813523001664807008371a1000744804e08cdf00066093cce100003c8008c8ef0c001825d93c003406180c00120802221009ac880b007f688003408000c1020850829cd02238002a90667c003c80375c0016080b91b0022e0809610833c001411f824006c080179f01b6d4801c3690b4000c080003d08000e504815d007239c78000440436a800100800679003ca8801e082427b0000e4808c08016e50e15748088226c74004a080406700fee08018ce5bb000760fa974005c02eab4025e08000b30dad10807e0806bbd004dd481f20810e8f003b5080102515500036087774001a08039eb0267d0805e080848b00a9448008b2e0940076,
  0x26dcc00200d94d4006408028c1006f6c803235f878001c03ec1000680234a000400803ba5001260803c35f5f80036080ee09005acc8044084245b00008c807c03edfc00060801a510b9eb080364f73f40036038508000e0807169000e54800a08001250123a8801e05f9ac00f202439800101abc380078080003b08000bf083fb901100800bcb00fe7881d4085770900005080a0080033d5037f080660802513015d8c80420801acf0b2ce0817c14e13800e852e88801d40800859012bd081be0800737220e1c809c0801da701417c801e08266f900014080180803dc10583f08018087ff51000020804c080011b039e288050080036d5bece8807633e19c0038080063d0071ec805e080406d000b7080785899200006080607300cda4802c080137b01bb6c803a0f499800cc0816c8b0001508108b60d60012e080187100490c8066070978058808000d3027988800408000a30b1720806e,
  0x36cf4002a02b780000c286028001225a8940060022d24002a08028970118f0806408017bf00b388800808021b3001118800c312040003008001992610a080040801feb002778808a1d6e740054080134f00234c80500801b91026c4480100a62fc00d20800af36ebc98815c080070900e70083cc9c36780054080c22f0018c080740800503675098801821746800061c834c00301d4cac00060800dd3001610803007f1900016157c44001e3940f8000e02ab740022349008006e08006d90130e4801608000e500f900801e3cdf8c00fe2c1f98003c510d9000600802f7d0008b0811201bd2c007a05c4b800e41bf370006a31cac4002406282c006824ed74003668fd88001604f86c000e08044db0004f08600080064900d7f080780806fbf019fa0801c047bc8001408b616d0000408016,
  0x5d99000140801e9503a49880700879c330000d88168080215b017898802c039380018a60f12c025e080079f138ed080e6404b04002a080119b00f91080120808d7900264480243024440076245c5800120888240096027768000e0805ba300214c803608f9d19000020806a080127100d88480300ab51c0006046560001408061cd027b98801608001cd08003550092f50002554f08000608208cf0001fc814208015170038b881580800829004d9880c6279c440084036d3c004c66b3f4001406b42c0030729b54001608000e308003a9016699006e0800d87009fec80040a33ec006208005db0029008046082be0700008484ca8f4aa000484b2e900016080044f00f2dc802605c7380022080085f005754804a01a500007c0800b65009b8880d28c2434014001b974008e08017a500670880301d9ec800c009e7dab00001880ba08000834589048050,
  0x821c070001d881da0800043080028105011d01f0084ae7900006c8114d92aec0062080013900cfc88016089db4005047041400160801f0d000e708006080d4e700069c8042080016106048080600800e21004ec080d2036dbc006e0801f7b001040805a0801381000b5481ce080619d0002f080520800097080055101c225001a0800a6701aba880306103b8002a080150500139c800a40da30000c08b2fa90000a8809603495c003c080470500078c815e2b9168001c08004bd0090608018080a39f0043b0804e5e75bc0050080017f015d3c808e0803e1d00ef28806c0803023001ec0805a0930eb900000c832006feec010229ea78012627206c004e0808bfd00e7a0815419120800800f2738007808015bb014b18801208490370000748022080132d003f60802a08018ad0013bc8038080080500337c803c0351ec000a0803f8b0011d0801e080010f080092b00fb7d0008080079d01ced480d608004cf084e58804e0800d8b004f748066,
  0x1d9f0002e0c2cf4004a080958f00188080060822f370001f4814e531a080024824970000e93c7e4008208001df8e6290801a08012c10010f48082080004708004490a0de90054080963d000450802c0280d800281d9388000e080169f02230c800c08010bb008b7c80040594b4015e0800455005f90800aca6dac002c2c0f5400460800be9006b288110080089f0217e881c00709f802fa080015b08003ad0110c5004208017f30ccf6080440801b83026ee88010559ae8004402447001ba084c97f00018c80cc0801ca500087c80142ffdbc00368a9110006601b89c0078b3314c0022081030002a080031301aacc800e1c59e000060849fab000104800c04c5ac0042082314700095880345a98d00002080017b00e924802406cd0c000c14e5ec00826d10280014080061f080065b00550100e40800209080033500b459003c08055f300e8c0802a08002e70138448072,
  0x7f5d000404935300018080d6000b608007eb33566c80120be9d000465f52fc000e08021950024f8803408000b508004a901ad0100540bdca80024089a5910000908036080044900d55480b00803dab00103c803008010a52a23d480668f53d800040800f4700567080ae08031ff093ffc806c0b2a3400de08010c10049e080200216a0001e01be3c0004080ba5f000fe4800c04248c00de08004c14ab428807a080022300a31c81a20804787000630816402a27802bc1574700072080178d00c81c80240800edb0028ec803e04f1c8000a16dc1c00260452f800340801613020b20803608001cd07e024801e036348007e063a74002062e2dc0066100007105c810805808004e1018780800208215c006aa93a580014080042500a7808018081034f0002508042080009705614480580df7ac0246080011900c99084a643c45c005408004450109c48096,
  0x8023c506df08824e08022e100991c809c03828400220830689000090801808040250010808078052dd000540811a5f000228805c080044fa4b0708006080730d0009ec800a2a61b000180814707000120804e085627300015c80b0080028d008ecc805495bf0c0424080c27b001ddc801e0c0d3800263449b4003c03fa340034080025f012eac806208019ed001e28801c021bd0000608000bf1edefc80a426aba40028047d84001e08013930366308018341b800020035b400006091f86f00001480400800d694eb334813a121ac000342f07d8000e73bbec00a608011ef0933f080a802e6e000480801bc500b31080aaa7a92c005a0808021000de8805e080103f12db2480540a37c4004a0801d5d001bb0804e0632cc002a021a6000420800821025a8c81da0800f4d06b9a885e235c77c00041e0144001e08016d9022fe0800208047b10012ec8006,
  0xb8ad5400320747f800820800e3b00fc9c802408039a700054c8006c2778000329d2d7c002808003fb004674801e08000c7080020b014bb100560827af900008c801808005cf008c84804e49d758004e08e9455000014800c0e4d3400340332940012080001d08000350803290030080041b00c2888018245778001e0801bef078f9c800e76e550000a01dcdc001e080016f08001eb0163e10048024810037e02052c01d6081f73f0000988012081bf910002fc803c249d5400de08522cb0000b0802408078dd0006b88034080e2c9000c60802abeeec400805395b400420b8fe8004619e7bc00ae08259ab00006081220694e400dc05d1a4005a0a7f10000808000fb080051101efa100220801d2300fd2c806c0b1c8400060a3f6800660b403c008c2808ac011801b7ec008001c49c020a324470002808000c702c4c0814c0801ebb0145a88070,
  0x1e024006012c8ac0018050e440090082266d00135c801a080094f034c40802e080015d1de0d480020a49e0000a05e50c001276e9180026094fe4500001c803c080235912f7e48028082200900015c800e0a1374b00000880e4bd259002460812fd700119c82b008923e100003c83c0080035b0e3c4c80020810765000ec0803002cce0003408174190000a880060800c2f0240fc805c08001af0089448030024afc000a08003cb0066c080de080028d0dd61c801408005c90071fc80300807ba10002ec8046080006d08005bf045e110006149d24008008002e71ecc04802e0cdea8003c03fe70001a53cd64005408023f300074c80660803841022bc8801c81b8500036080021d280a4c803e04f16800405b2f78000e0332740030089426d0000dc8004022e5400b0080628d0012ac80fc08002570ceac4844408adac03462828e800240800161010e3080aa08006550727fc8040,
  0x4df5c004c080233300d854805010302400041f6434001201d778003831b548006a89505c030201a5c0006c293ab8006408f289d000060804408011a51561e88048490d4800468e2bac001e48c840006c0807255017d18802a08001f3008ab48006063198001e1b363c00b6089e6a70000a080ca080087101722c80b00c881c0006080a075002860804c97060800500800c2f0036888016226d0400060831e59000750804a080116325e65c801619be7000740aa8e8005e0811a40038080125f157a0c80ca121f6800ec0812b6b00173085521bad8c002808712c005c089b44d00002c801c08b83330000b4801808006650fca5c80120556c8002008002e700f0688012081e67f00185c806c08030df00a38481185499e4002aa17dc8003c458f40004208000ad080059902b405000c080118d01dfc4802c080058f02e0348064,
  0x800175d28f14802a32949804c80800dab1fbfb88028bc8a88003605ae1c002409a58e500000c8068065a74002a080217d0ae290801e280000561462c8022125b5000060b456400ae0802e3f0392b8809c08258d90002d0801808064c701f3e0800e080b4e3007a5480189cbf0c00281d55fc0048be437c00560801afb00129880d6055b2400f81178740006093915f000020802a08005d102dbcc801c0800985011424805a081136b003120801a080d829002d5c80242ca95c003408001af07529480060804db1001cb080540800e590076088026030f3400043f330c00780800e1d007fa480ae0800af10b10d882ea08003d10800503005555002e08000470416b880fc08001370718808074082c99900036882940198d000240800dc713fbe8801c0839c530003f080380f45800010050ca0001e6cba6c005408008698e7f94807e08036e9033480823a0802573002664801a5b1cd80036,
  0xdcee00046bfcea4002453f60400021d22980040019cc80018097b6630000188066a6af0400480ab0eeb00000c800802461c00340a3f38700000c804e0800241282eb880660a495f300000c80500460fc011408014cb00230c80c402ce1400140800ae5001c248004080095f00306c806e08072f5000680800608007db07d69c803a080022d010200803cc068e801fa32af1c04840822219000dec803c87942c005002601400062257b80018080017f08004090110c9007c0803d970009c0803208018ad0e645c800a9e0c8801140801b410130e08036080dee30001d4803c080ae2b005844801a081612300068880c40800f534eb10080860463e400d090b484001e0611b8001a08000d304525c802808007eb00374480321837f00064083afb50006a8803808004d500bee8808a0517f4000a0800d3f0530d080745ebba8000a71d024008455556401e8,
  0x46f960026a0804a6b000cc4806608001c12ef900805e3129cc002408053ff000924802c080fd2b00073c803a0817ce7000e7080020802eb1003844806a08009ad22477880120901d95000054805608015f72409b88088060c48002a080136d04c884801e3578b80044080051b04b0a08054088d58f000058816e0813d0500071c83d808027d1000a0c80220814ced000cd8800603828c003c082feaf0008048032224300001008011c310cb6080960802bf300524480480800c83013a04803e0335a8002243cfd4007e13f1e8001208002e300dfa4804e66ffa8008c0c7e70002a0800313204fdc801608005030030f0806808004cd1225408010b1db6000cc081091b0000d88140080020b0077f88072185e9400820805f5d0004e0803c042fa800420b44bc00381b217400100800cb5001af4802a8c37c00002080259d00aa8480460800641680a9081dc08004eb005ac885760816541001ba48036,
  0x64c894001890abac00660b8258005406b7d0002801c680001e080001d08000a721b55d00fe0805df10006288012080022d0177dc800a0813e910037508072080c6f10080dc80ae08006650143d080b04e217001080800493006ca0801608077a7001734800e54bdc800b20b9394008a08000fb08006df0187e102de04e8440076080236b0060a880ba08c12402a845aa5c003c3a5bbc005491771c000ca023ec003c1d0f8c00460800b650103c881400836e810001a880a808017e9191048801008092ad00d788802a36d47c003c0801c1905c90480300800b6f00a14c801a080007f02b768803a0a82abb00000c8050095714003a08000ef01e5a08044080064d0c7f4880160807087000294803e1d8ed00006080546d001e2c83c401cc2c002a0800d8b19285880080a0573f00000880ca069c3c00cc086e593000024803c08000fb01f26c806802b03c008405faa4016e,
  0x5315f00006a0bae4000408044090418a480026ca318001221265c029a025fa0014a0807ed3015934807c1120a4007208034010006f0803e08013450589fc80222abd30001e080229d00ec4c807e0768d8007e4dc75400b608126590000d0806010f910001008102f5004890803873bf4000dc08014b7243c18805a83087400266f801800fa855e640014570d5400ca0c8b680120026238000e07474c00a008001b101e68481ac1b6584023a08005e7015d1081e457d788001e08021350dca7c80060b9be0000c0a0218000c849930000e08013ed01f0e4800a0da280005602dc8c001ec5963800b408012370015d080a60800ed50314348068112544000a1b9c00007e08046d304581c804803f05400f801be54001802522c00760224b801700801cf9012908808a,
  0x80153d05efe4818c1507fc030608016f90523e882d608019c70017d4803605a350001214840c0078055f24001c08ffac001408bfc400525019a8004808032f900c1c88006086e55d00012c8018080d8230008f480ba080006517ca78801845190800425a2f1c003208003710730a0800a080038b01244480322c99a8002a6a07ec00c4080021d305d248002080006d08007eb02091900165d70440012885d38002a28cd3400740813b6b000124807e28034000600800443732800802864d25000a434d1f8006a081c4bd000654802a034140006008000830e2c808056083f5ff00004c8076105af80024080084101fda0811a1811f40008080083f0209d480100800ef900957c805408023bf000ffc81e00826263000114823402df840398080150b0216ac8028080925700096c8002080e93b002de880247f2a60000a2865cc005a080c51d0011588044,
  0xd470c0018083cffd000084803e080653f001cc080400812515000cc08032082bae900070c80ea123da8003c080013d0f26b086428cc7740012d27b2800280801021004d8880782e77a8003c09a8f000423bc31c000808019b10009f4804c077e44004a0800d55001a5080120b1d6400040808dcb003fcc8014065e6c000607ad5000fa080061f00920480aa0806ebd0005c880540a53e0013e0b7d411000004804608011630044b8801a0807eeb0052f480222f54a0004808092ab000270804e081a3f30022bc850c1afbfc01f29717e800160802867000cfc801e08005f313c0b0803c4a131800ba080008902673c801e0804fbb00e628800c88c590003c08001b72577a8801a0817bd90002b4800c0c4e8c003a081b0890000d88090082068f000d38804208012b5000e04800c1455b4003c0800b5d0017ac807a2cc7d0003008000bf197530814a08003979e7d348018,
  0x8e4dcd00001881384fd7d80036,
]

theorem S0 : RSFrame.seg 52065460000000 52065460997416 0x410400000110500114000114100000414410014410104104000000110004010004104000504004410404510110510514010514514104514414514514515515411550515555514514554504554555145554555555514545114555154555155454514555505514515555515555155515555555515555555545555455554154545515545155555555555551545555555155555154554145554555555555115545555554554515515555554555555155555155555555555555515555555145514544554555155555544554545555555555115155555554545555555555555154551545555505514515554554555545515555155555154555555114555555554555554555515155545555555145555555115554554555545555555515554555155555515554555555555555554515555555555555551554555155555555555555555555555515555555515555555455555555555515555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065459991808 0x0 D0 7647 = true := by decide +kernel

theorem F : RSFrame.finOK 52065460000000 52065461000000 52065460997416 0x410400000110500114000114100000414410014410104104000000110004010004104000504004410404510110510514010514514104514414514514515515411550515555514514554504554555145554555555514545114555154555155454514555505514515555515555155515555555515555555545555455554154545515545155555555555551545555555155555154554145554555555555115545555554554515515555554555555155555155555555555555515555555145514544554555155555544554545555555555115155555554545555555555555154551545555505514515554554555545515555155555154555555114555555554555554555515155545555555145555555115554554555545555555515554555155555515554555555555555554515555555555555551554555155555555555555555555555515555555515555555455555555555515555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065460 * 1000000 ≤ n → n < 52065461 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065460000000 52065459991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065460 <= b) (hhi : b < 52065461) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065460 52065461 RSData.cov b hb hlo hhi
