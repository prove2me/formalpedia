-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999620
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:29:33.969905+00:00
-- url     : https://prove2.me/submissions/905300a6-7cac-4a18-af59-b4448fa3ef74

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999620. Every even n in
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
  0x4a7d8c003c080276b005094801407465c002e0268500090787a1000500810fb5000a708024085f3bd0000388036081f547000094803c111f74000a820dd0000ca3b0a80008092c3800700803a1f016f68804e08005ab041ea480f00ac14c0738084c9c012c080086930e97c804a08003df009cb0800a093354001a1bc4e8003408009e300afe0802a223e84002c0813d1d003194800a080024b08002590161a1000e049724004e080008308005db0304a900542f5040000608001011da9ac800c9ce33c011a830bd800120ce684004e080465d008638802209bb11700000c801e080008b0ab558800814a21800a008031190006d8804205b3d40072080082703d050804e205ddc000e04cb98004e0c28ac000c02d79c006c0805ebb00dcfc807008006ad0022a4801409c44c000622ff880048058258001210bb841636,
  0x73218000c080313901c89080447c5dd8004808819050000c881240800ec3003bd0812e02069c000608005ad01d8a880700274c8003eb0c98c01869d1000046e0813f4006409cdf9900000c8048080029308002d702baad006c0d7cdc001e08018f504a29880420800dd50a2cb4800808219eb00022c8042080115f4056e0805e72de84004805459400360801a3f08fce880200801367003db880168ab9dc002a080024b024498800e0810d930001c480e2044328007409682000040806b0500a0688024080062b004830805a0434f4006e08004936f3380814e08007bb005e1480128af6c0005c08002e30acda88036080902500280480d67fe69000e40805261009858826c080162507f670841a05f4ec001842a06c005e08023350398d0806008003550074d0801a0802ab9012ee4804638f310000e15ccc4004e026018003c02b7800006080be8d00065c8004,
  0x80013d080057700ee5d000c6ce664001a080004708002950e4249005a0af08400060803bf50019b8804c08005d50e3580800204510c00520809e0b008cb880a4238ab00066081098b00076c83dc7db16400020f13d800040801ebb00180080300801ef7010ce0805a0803383043a64802407d7b4000e0801bc5004058806603bd5c003a080f773001db88042080c8cf003a2c800203a840000408009eb001de8800e064f54006a08001d3091ae8808c355db004c008003ad005370801432f398002808052730093a880800804ccd025718801e0811f7d0002ec801608005090154508044499c480006024844002806e844001801c5540096215130003208b60c0010028d04006e04eb90008a0c38e090000048066080d283000fd0807c0ba2b8019405dcd0005863e7000072080fa990035f4800608008e10ce3108054028008006c08012bf01bff08024,
  0x80003d08000e53f3c99000a048bac00085c9cb4007c08006bb06e2a480a8080061f0a053c800203a558005a0800eb1027cd48010557b8c006e08b82490000688010080259302b968807208000610b0c1c80060806b870090788342080187f03f63c827c0f593400b4059d540056080006b08004c108d0b9001208014a118b284804602341800242f7270000e08010bb02107c800a080a9b1000fc08036239034014008021d702615c801e0801b4700371882740d3b3000200b9090000c0808eff0029488012bab9bc000c027c7400040529d4001807e2f4009826835400400287040006081066d0005b880560800595bafd9c802808d5a1900003c808c06d484014809f133b00000c82720800fd30cb7e0802219677c007803315c00068caea0004a08005cf0082548006080036d014ec0802e029f7c005c0800a3901185482be476dd0015408017f500d6088132,
  0x800f430011e4800a08158b1001a4080142abbd8007c060120002687b7bc003c04d14c00a208003fb07752880060801867000c44860c08004c103039481fe1cde8800600816c450002c880280d4bf8002c9fc530005208181c002a0834ac90000a8801408001370915d0806c4223180018080012524b888801008001c90800503011059000c025230004e08043a50003fc803e02ada8001e08039dd03c61c8076099ed0001208091f3003054802a080033d0083b8802c08203450003e080e208178a3002904801802d72c0054312a7400420800029080008307920100a808ff09500003082220811da7000264802408002950108cc80560377a800360806065023c2480300802c230169ac8094080dd9b0001a48336080094f0b2ba88170080071303b218805e080067f61f464815e080073707c0c0804e5dc6dc004e43b598000459b080001a1d22d4002a08000fb02d598803008013eb0036888078,
  0x680c2c053a2731580246a7cca4000acd79b8000c1aa0c0003c0217f8005608043e104abc48028157ac4000e0800a57001750801e08000830dc804802404abf4002261849800609b1f7800740800f7f2135c0801c08181a90002288012080013708003b901098d00127c41c000de080143b006d7480360bc92800d226429400260edbc8004c0801069033e70801a7381fc00240800d790021ac80460813ab7000438822808006a1007368858e01c7940036080b2f9000390803608000a30800359062e8d0020080051b202ff4801c080820901233c805008012d10048f4804804db0400a809f14c001265e61800362c02ac01020807dad00a29880ac08000bf08000fb34782100068b8a4400320800577083ef0800aa0071c000e6fbb40000a0803853019a9480262e8b600024b35148001e0808bbb009f8c80286ec30400487d85fc0014,
  0xf0d70007004593000060c21cc005002b84401ea080011502c9d080e60803ae5004bec80421515e0001cda82180060398bc8000208000b50286f4804808254c001c08006b90ded8c80de08002a501faa08014080671f0033e88016031dac00142db05c007848d8c4005e080b8f9000138804808006d90631c8806e0abb44003c080010d018fc480b4080412100305c80a208006bba9b86883b4080042d010cc0813806f1f0004602d144003008000493c8214807808005d100371480ea080c8930006608044080f0f70028e880420800dab0039ec809a080025f080041b005ee100f815211000de04778c001e2dda18000a080f3d100051c800c08001eb01e4a4804228e2b800021be4bc004c0803b1b00fc0c801e0e5d10008c02dff800460e05d40032080283104ce08802808001f7162c48807208001b701f70480488db06400aa01a0b00132,
  0x8038d700983480260802659059b2881b0080036d05609880ee08001a308001fd0363e5001e3239d0000802534000dc080099b001a28802406b4c0001a08022e501fa2c803008027730bb2ac8142080003b08002090afde900840481e0000608202af000114803808024bb00626c80880810b790016bc804401a1ac0042083e60b0000e880f608098bf00094c80184ba6e400640804aed000dbc807208004b11062c0816202073c01501aa35401ce08001b110fa4081020800c6108cdcc80ba080413f001458800e08849b900001c807e08bf14300007080601d5b50001208091f900023c80880800da32b734c824e1819a0001e1c7b6400d217bfc000400800493584640800667ad6c004a18a0a000060be55bf000004807208003c7367a30800c668ac80030a29b48007c66a5c000624b6acc001c08001a301a334804208000d360e7c0803c08039fb006348809c080089f046b90801408005c903464884ec,
  0x246e70000206034c00400832c5f00005480bc081177f001de48120080016102d7e480d008045110046ec80ba08000b51c9200836e080468b001c9c821a49fc5000440802fcf0057c8802a02ee8c0018daab3c016603dcc800bc2bcfa0002208129730012248042318a080036078b6400b00801ee3001d2480160803f670031e0803e08106930001e4806a0800a93003b108018080018508001cf079aa1002608064a300c07c805a0396e000a808ba2d10000508028080027700bf40800e080293f0e109480c4080ca4b001dc481d0055e34032e080009db67d20805a0802a1d001f4480e00800283116e3c8016028080000e6f56cc002a41c990013002ccd001040619880054080013908001af09170100cc080beb5001948805a03ef84001e08005fb008a68802e080036d0699548048052d64002a090b64f000018812c032d6001a0080014b06f2e08160633c60004811b230001e,
  0x3e905800080801e2f021128802808000891b9a08805a0a7a94b00000c8002080097700c380802808115450001b08018114f00001808001750a0950800608003fb08005f300717d000c1f4e740018080305503231c8030332f7c00b008722a10000948270080094d0090ac80b408514f90001e482f476785403720804c2d0005c8801608f4b4001e0840c000022e934c00042397fc0006d6cde8000608000a705562c800e701300001809edd5f0000108016080385f001dc4804e08190070000a88072020eec0080080e36300067c8252d5b780002e08035dd02e3ec80180800053063a8c803c0805579001d3480a8189864005003fc040034097738b0000248122076a60013e0803a1300463481f24e9580000a4c85c40096080107b0029408084081dcc300010881a0033b18005208002ef08006410066e5006201ee9000520800ceb0116ac800e0800b5d01e8308004080006d030858803c,
  0x579740018395efc001e071ef0002492dbd80048ae7b58004e0f908c00180b8bd0b000004803c08004197dd60481483ff96c0422080be21003c8080060800bfb03f68c834e0640780052270b7c000c08046d300039c8014033fbc005477227c002e083b6dd0001b080140823765000bf88010353388002690b72c0028080281f0049bc80b425839c00500939687000034800a0c8610003682fa1c00aa0800065080010d032ef1001c0800e6b002c888044080100f0011f08046080074503c3b480966d024800320aaf540028086d8bf00011480de04ef480122080020b1c99f482a03dd57c0348088edab00005c800a0800f670b03a080ce081af6900019c803c080119b25dbfc807c08e8f97000024802408024dd004f2c807e08002d70d7c1080320802ac50019cc80360800cb3002000807c08401710001c8800c08018850f045080420d36bc008608003f50086e08064,
  0x866d5700002c80460800fe9045f18805006cb1800360b8fcc003a080006b03b088801208005c903639c807a0800f5b058e80808e08016cf00681c80a83615b4000e0ce038007c82fb00002c080040900b5888010080038b01096880320c026c000608057ef0083d8807e4c0b44010e09dd0000163196a4007eaffff8000c024cc00012080023921330c80783602dc009808000a708003fd017765000c0800c25057d34802a0803091016e1080785e8a6000180800347013b708060080cb6500583081de257dfc069008000f1023bec800604c638003c03be500018080002f080015b39a0210032080ed11002974804808088430037f480041f259400420802ea309bee08024580638000e08003d104238c8010080cb0500012c8062911ac8009c08020ef024260803c8d6088001001bcd800441b5180001e080108702c29c80420819859000bc0801e08063170007f48054,
  0xa4cb70001c0a6d88002c062380008a4faecc010208008bf005758800a08324a70008348012080062b115410801e3511bc000e0802c350011c8806c08009f7023500801808042190139d08006058804005e1a2ba800360831a0f00033c808c3cb90c003608066cd001cb880160c212400143d1f5c005a0800b29151f90805808079ab0019e0808a0800017080022d0c6ffd01f491256c041e08335b900004881d40804a5701ea8081024ba6a4002008005811b55048006080187d024710803c18ad3800420800871287fb480224aa990001808002230473408002444cdc001c3ded2c008a052710000c5846580032084a6e3000224808208033d300315080800800277005d70812608033c1001cdc8010080002508001eb2f95a500020801445099280804808439a50002508040673110003813dc0001ea22305c033c0801f7b063da482d054cf3c0030081012f001dc48008,
  0x80ab050018e48048080028108003a90247bd00060a8a20005a08010f10018248054d4550c000e04fe88005a1be60c005e08015c501294880fc0800083706740825e080803f0053348002a8ed80004eaecaf400640800c73001eb4806e1ae640004805b19000ee080016f0685ec800835af1c005408018a70045d4819c08013f300f3b48384080313900a734802608002e3095770801e08035510487f480243e6d94000c08008591458ac8016080033d2d4008806c05415000120808ad7000dbc80480636b40008080036d03e794801810396c001208000e90242988028c0f1980032024dc4002a3f1bd0000a081450700042c80e4080068501dc04800e08024790036b8804e50fd04003a0808b570007f886a80c33d8002c08305470000e08034894f180002081adc700136480060801d39001eb8805a08002690e526480060863ec9000088801e0800a8b00d514800a0912780044,
  0xb1b40000e08075d900c93480101f155c007408090df00030480be5054a002600800e9b2851a0801c0801f51006d3880540801e2f0d6200804208002090249b4800c080080f0153cc802008000c7080025f06a88d00420800c5f0105e080940803edb031c98800608020b1126864807e84585000c2080a51100070c83580804819030084810222f9f8004210000173d57bc80ea08084470020a0800226b90c001641397000120800815005ba480140b2c640066d057b8001c027f60006e080011b00dcdc8034080082307269c800208045d9000a88805808133e7002ad8809293ae8c00221ddf000008080003d0660d0803c1492b8002a080100f000ed4801e171ae800420820b5d00013482fa0581b000700e901000145b8898010e18b33c015c08000834d7bb48256080083300319880060802635013b84811c080006704282c802e08027c10029e880560800ffd0194ec8028080026b0060548048,
  0xd8ba3c0026080dd1700383080be5a45b400304688f4000c080064700564c801a0802a4f00bca88006089fa750000ac804c02a1d400e00802777000c1484e664af380078080a421001738802a08006c508007d3003945001608002e3080041b016609009225c3ac0064082a96b00059480060801a4d0290708026d27c7c001c933ce4020030ad5c001235b358005826ac48001a0806305000be48064080010108001330151150042080021d080048b01add900fc01fd40008a080010d01910480020800755012718802e1800540056081546f001060800a0800d03028fa4825e514410001406de9800460800853004e0c80720800dff3e4a38801a08b471f000014802241754000088395900030119bd0004e3857bc0100d4073c01402c6854030608013870c2ae88036080010f09668c824605f3f000060800647004b8c800a080084100eb508048081d1770015008030100025f0643208030,
  0x896a010000308038080590301e620802419b0880024080c93d000eb0805a08bd81b00001480040768e4001408005d50026cc81184117740024037e240002b41490002e082289500009c80741af224000608000d3029ea080122d8b3c00b4081732d0000d4800a0b574000d20a2c54008c0801625006794809046c78c008e0800a1f349f0880ce17f67400d6080017f064800804208027c500cf6c80d40801ab90008bc856a0824c05000100802a1111c400520801df50344e88038098b28001608004433e5c74805419f31400123d73a0002608002230800595008f85005a02ab20003a0849a5100006c80064487a0002c080683b017b288028c397c80078080103d0022f881e28ab4d4009408017e100f9848042080083f6a9b78801a080195101f4b4803c0801a6901dfec80360804577000700804610626c00a401c93400220ebea8000c0370b0005a,
  0x8006650099c8802a08004c100c2cc801808063d90007b48022081b54d0003308002080191b124034801e08016eb009a908046934b540014ae8d040028026904005a08f3dc90000188024182a90002c08000f1087ea8804c080035f4817a082002e1de001ce087c6a300004c8186080a5a700017884023da2fc005815bb14000e205d38000a08014e700579c801e02830800501c5508005801d1780054083e6ab0004e0801a18304400ac08004d501335c803808018c70071bc80160801583319638800c20802000420801c450a200c80740801aad14c71c804e08462d9000088800a59256c0042054b400002080501d000ba480c612c0b0004c0219d80132026124016802d03c009e08005ab007d48801e0de464004c1145c4005408005110032c4832a080069d006df8817408001c9100950808631871c003002b5ec004e248d5800ac,
  0x8008512bee7c8012025a28003e0800f0d03122c8102081ca8d0001e8806667882400780844f1700008c806c25909c01800745b404242454e4001e23da500006b4c174003e08031d50020f8801609640c3000024804e43440003ba07ad6c004e080018501089080427222bc0020232ae4006c0802231003814800a0877bdf0000c0801a08018eb00151c805e080041908931080aa0801a0300676c800c138d6400040803847007674800e029e40000c080253101f88880547a2300002e82b9b4002a08151e5000270808009547000840fbb28002e080220f0053048068080222b00854c80d008000c71f01948422024b1800160ae27c007a0800cb5002428800c080c8cf003800801859cc300010b2149001981a4a80022e0811b5500012c8032c1624000a2309fdc0034715164004a06fc80004c54aa580008,
  0x805cc30016bc805c17b4ec01502a95d4007c080022d08006c500ecdd002608017cb003c28800408278db00018080320802fcf00531480222115a8008cca5740000a10a2140054108d14004801a82c00180801d710071f4831808002650891fc803e080554f000388801e080003508002dd29431d01480807f3100daac821e0804751006cb0805208002c5005ed4801408b26a50000a4806a08000bf84b610802a08013c30c375c80985e9dd400121760a8004e0801145012764801c7990a4003e36e818003c0ff280005e0800511012b34803c08835c005a0e51e800860803ec3000dc4805401fe7c007807b96400520801b9d003690807e080c85700021c818e0a58180046035b1400500fbd44008e08003cb09fab080ea08053f500042c832023b22c01ae3fbe800008037a300028cb9d60001a0800b153db524800a2db7d80038028318002e,
  0x37494008c61a1ec00300c524c00a207c918002408013df0052a08006084075f00004480720801a9309ec90810808074a70027a0808215cbac00320800337027418811803e9880026080071f029edc8094082c4ad000984801a08005e70d33a0801214893c00640df74c002a0873c27000060802408009f70035e880022f4bec000608015c5000e78804008005ab0498a88188abab8801983c43e80286080025104c35c8068257d7400300801cb5000884807c0802cb300078c8012080033508004bd0097b1004214195400020800edb69fb18801c0800281bb81b081880800de50704e08096080040994ae1c80cc0807efb002e9c80060800ae50db65080580800191191be0801e08008c31c7a6c801a0805dc1000350801008023ef008bb08054080dc39001cf8801e9053c4004208002c5018c1880b40806631001a4080140800a21c8a1b882567bdfd40032c976b8017e080867500120c807205a5580042,
  0x800c31002b80807a080100f0015f48012083b1fd0000b8801e20eab4000643cae000420803c650010f480c0759eec010608089b900105081b83fbb600402080127d1b87bc81c20fc878005e08012df147a748036080824900033080245fd8e8000623bf2c003c08002d7084bac802c08008f500239c801c03c96c005a0802b69002a608012080174100120c801203b5f8006e082ce49000274802808397b100024c8002085e5800340803a5102f100804e0506040062107e6000f602e6c4013008b1c4100002480143f9d5400540800ef9093b6c8042d1c200001608001eb185a24800e08164a1000158804c080006d08004430866a1006208085fd000e6c862e0800233038400805c0a032800160352d40012523ba8001e080028109d9d4803c080085d0076ec8032080059f0495a080100800e950014408024153bb8001408002bd017710802205339400480800095029874800c,
  0x80789700c68882e2384a64035a080c4cf0006d080340b4618001208030a3018a44802a7dcdf0000e4cd1a4001e01f9a800281a8ba800180810639000288810e08023c5000f9c800603a350003c088b1800426b655c0086082f1410001d880c60800a93001fe480e4080480b01d894800408016cf004b9c8012080132d009c48804202e71c0006c3352800064fe534000c08128050001ec8002080083fb34f10801802fcc000280800409272910807e5fc94c015e08097eb002d58816e08004ff809b8480460800397c79110800e04e74c02c20800f2900357081b20800409178ba482ac08005e71d393c80460800d3d0392e880360802777041544801e08001d3027e4080b00eff20004c8e0e48002c08000ef08003d7013cd1004c080615b0043688062be123c0010080187d017ba480ce9c63b8004c08049450003c0801808074ab012db0804e4d5a6400b40828240006,
  0xe1334003c080018d25bfac800a21633000080809c4900464080240811fa5000ce88060080092f015ec880460800139018024801418653c002808008db006b94801e080d7ad003228800808359ed0004b8800403f1e00008080033b0063b080340634f8007a08086b70010c48036080060700bcc8801e03debc002e080136d0140708042080094f063aec800c080f2ed0002f4810e06bf28003e085a74001208343270003b8804c7b690000382a739001a408001b708002a50082a904200801069012d188048038dc800120802c350015a482ca049b400096b2a4a4002e080a2830008e8801e0801169055794803208000a708000f101b009000a94f23c007208001610226e0801208003fb05468480ba08d1963000048800e50e24c002808101c900311480320800e17038cd88010080006d06b958800c08000bf0b3100801e0803b2d06f0cc805001eadc00400225b4007208002ab55a7c080a208001bb080022d00882d007a,
  0xb0a4c00820a7400000608000ad08ae94802a08f70070000608006bdf8dc005c08287fb00017c80160800b6f07e1b0808a08004c7009aec80e008cd30900003480c60886100084085ca8b0001a8805843c368001e080198100327c80060f0750002a08014750609b4803e088fa5f000080832a095ece300001c81001e315c00ce0a67f000640806e45005178809c080001d08001f30aa55100540804db10013c881220800aab0044cc80540803a2b00ec5c805201ed98003c1e27600050080010f0f85c0802a082cccf0003dc801c8b275c002a0804fb70058e080064e864c005a0a8960007a0b4bcc0058158154002c08b350900002c801098df24000608002570bfe088014085d0a90001f0804c082996f000708800c089f4fd000060803208056f301fe94886208692800720b30ac0008bc41fc007008114dd001f8c8042093ae000141a4bd8006462e230016a,
  0xb26e600038080042dceab3080526487740240080065308f424807e0804327003ff08086080167502611480400dc134022e231a6800de081c48d001bb480320804c0f000a88803c051050019c08011d10016c8802608019fd115a9c80160eee6000e608457f1000224801e08911f5000098801e080472f002fb4805a30e1f800400800377021c4880180332880038295088002a08005150faec48078080446f00b4dc80841faa14005804ade4000e0800061080009d810c51408808001c925ba20801802aab000b4080017b06ae1880804a54f80030065b5800b4080468d00050080dc0912a8000c089b837000090800208003353976f48036080176300644080220800f3100be4480b465cb5c01640806a2b001b34810e08005db292db083ea0443a400d203509800de02111c002e4f99200060080238f0aeea08024042798000c01f380001e081bf730001ec8020,
  0x843b0d0002208030a7c6c0004c53f1480018054528043408025cf01463082460802d0700053c801608008410046f880200a7b15f00000880d2081c79f000a9480f6dc4a880048d2a768000608002c500bbc48036685300002e08021b50017f4800c06eb2c009e08002b315cf5080160800ffd02619c805c43a21c00dc0906753000054801e0800d69180a98802408001b701ff50806801cd6000160800e1d04a9c4801e080309500f6d880f00800185339468817608020c5003d0c83e8080f88d0002dc801805fa54000c082134d00090c80120801d5d0057f080140415b8000a081270700069c83980c7f6400280b103c00020bee500006216614000a0800347126e70804a08072a3000ebc801c080006d08000c706c6e500920803551000920801008007450048008006086098900012c801808001d3080021d0113f5002626b5b800488bbe78016c19107000840803ebf01cae8802608007db7f333c802e,
  0x5975a400340813607002484801a8c7af00022080085900669c800608001fd578580804a7901d400ee0800cb903615080cc081b911000978801410bd7000a63abc54003695b368003c08003a104a160801208028d50d9c2c8246787fb00026080059f3a7bb4804805dff4001c0a6627900000c801208030fd006b58814c0976d5b0000208288080015100b090806c15f278045a1a6004000808056b100cae4802a8d466000281401f0000271038c000a0803607004d888012080467b00fc54805006ef740016272c8800420804b0d029f0480bc0c0a675000004800c08015bb0b2cdc80280bfd240012080042d020340800c08058d502a288804e08eb9c000c2eb42c004a0800b110054e08060080afbb009e2080760801a2300402c80f008000130e5f2c80420800377201690811601f154001c0f00b4005408004c7004494815015aaf400a8085911d000054801a,
  0x8987110000a4827012bc8403e8d5bacc004e113dc0004a0803dcf004f54804008dbbc5000024800c080107b045894806e0883b6f00011880ca0807a1b001d6482300bfe1c00c008008151f26148040080020b08004a301209d002403882c00060803f5f000a508018122ac0000608047050147e4800c020d8400080800eed08744c80220802f110339a8800e0809809000eb48048469dbc00be18d26000080803e41004bb0808e08006fb0028148002b38e50000a080010d0800397040945003c022eb400240564cc003e08011d1031f60818008000c1be58e080120803109032ddc8010080015d0399e4801e0807d8f001020806e080417702655482081c5b6404ee080065b00a7f8800c08f9563000040800a083ad6500024c80560801369001480800a0457ec009c3e21340038b2bc7c0004bac84c00080b332c0070080018d180ce480361d7420003cc853f800180800e950ca6388026,
  0x7fab18005420e990002208018d91ea56c831e3ae030002a026874016e0800e8f0d68008032096641b00001c802e08002575abac0803207f78c0028080085f198d74811c02c69c002a08000c10c9400805a9a278401d40827431000634817803572400cc080377f073a94801a3b34e800183a665800240fcdd0001208000bf080085101ab4d005a080017500fb98802493f6100022080af3300018c8060086784004208002f501d83882600800a1f01949881cc29889001be08002f50077bc80ac0802d1d02e9148036080060d07c9b0801a08014cb056cd48054080085900a72c804002def4000e08265af000478802402e6700070081082f00069080ae67254c016206f5d001c2080c9b500195c803e788a700028080016708001cf037aa1004408014e7013ac8802a532ec4000c14791c00a6c70020002a08724a900003c80022b6828000c3835300072,
  0xa69eb700000c80ba1f34a00012081188d000414804e0800527041460801408000bf2ffd28803c0800dff00118080e40800bdd167b5880cc2c37a0007e111a3c002420dff400040800a5700f2dc8054080036d0156cc809c0802753004104803c12b00401385e3314006615f3c0000808001bb080025900a691000c0b9108000a0805c05005ebc80e4126d44041a08000a3024f1880020800f47002b24831e102638004e080758b0035bc801608013d5000f00800c1e8058008c0c15d00078071ae00006080d8910020cc80481179ac005e080570b000318802c080005904f730800a08007cd15858c80a408007ed004364800a08072710015c08042080001f09fec48024080146b06ef4c80260a8914d000008802404ac200010878640004a602c540084362eb40004080c1cd002bbc808a0802d61017d488020d96ac80022aca154001e080bd41000558800e0c4c473000004802a,
  0x8169e10001648036369e2000160802e37018f2480cc0800359070d34806e08024d9015d4083065689f401b001a32400280804c0f00030c8008a3cacc00040386ac003006525c00da08009850b2d7880ac080c437000780801e0801945084c2480da08050b7004670800c696dd80004080004908000ef8c3fd10042080058108b95c808008011c500430c828e08ebd51000010801c080e22b00223880120800fa10415bc800260e7d0000c0800ddb073918802e0806ddb016dc4805408007f7006ad4805c54c5b400401ae344002a08006a302b0988036080577d000edc804e08026c9054840801e0800b150258cc801e08001c9080060700b899008a080003b0800059097a7d013e0804be900d518801821fd08002add0bd4006c1a7834001208011a10146b8809004717800060811593002724809e0378d000883ec7c00380080ee2100014081ec2ef0e801680800ce500e1f8803c0512e0004c080586f002988805a,
  0x618100008432b1a8001208007bbd0555482fa0801df904592080fcd1de38008a0335a4000c0318ac00100807e3500036c80069cb010001802c160001a080156b071ac4800a022158005408ae1001560800c110345e48084080006716223480e412f8f4000e0801ddb0047d880183caa3800840307a0000c08005cb5e13d8801c0844c290000f080fc08037030006d883f008004ff080064700403902e20814d0b0001148006080004908001af5351590044080416504ae6080125ca88c00120800b1503b3c880241e3a90002808594650000c0801a08004cd00a03c80660801b6b003440801c08044230007f8802608004a303e2fc810e08010c90e82e08046c24b1c00061d95f8010a08e29a30000148166bd1f0800f008261df0001088074203620001012da400008398ed0000ca1c7c8001808017b3079aa880180c6d78002e0801ca50234b480c201f4d80006,
  0x8002230085c0861219f984003002cedc00580800ed1001464800807fc54000c65291c001601a6e8000c0c2d60001e0ed53400b00805a670003d4810208003350501808016080011b0800373010eb5000e08000bf1205a8800a087d80d0000cc80140809fa3000a7c806a0837e59000258807208269770000848012080092501026080480aa6d000cc1d3fb800860803f6700e8c4819608006d3034740805c025cd8006c080259f01f3d0807008519d90000f0805a454d0401628deef803b607df9c000608000b303e26080340840b2f000048805a0807079000d1480440804c150003ac800a01dad80014131780008a0746a4002a08018df01d2b88046035fac003c069ec4003c080caed005c1c800c080020908007c300a375002008035810216648006080485b001108801e08259ab0002bc80540b399c002e0800b230061f8806e08000290d0c64830a02146800fc08009230035708008,
  0xfabd800141cacc000660802bcd004a74800ad93e60001e09e19c00181ca694008c091f7c500001c803a08009a9210b28807805230800022fadf4001eae3068003617010400100262a400180928b6100000c80140802f4b02ce24800c080092f006bbc80120800a81003c6880241fe5b0009c0f06b800225bec9c005a08021b50073e0803c080014b0929888078c711a8031a09602c0412080568d0010e080e0132520000608018c106564480360d62380012047e1c010015ffe40068081e90d00019c80b20800d8700159080024909c4000658e5c0000a100001f10461c805c3e2bdc0054650a6400107e78540008084437d00050c800c08182210001cc8016080ac3900ca688024086af0d000210801808011c3009a20800808000b508001b702431100220800dd570c13480726904c800aa08374f500007c8016080033766316881f4,
  0x8069f700228c80b40a0bb4005c3ad7bc00a008006f700375c81e8080166f002434808e0800527046e30846e0ff9e401e00801c4f00c2dc800e041f68002e08006490044dc8024080071f009e4c8024080299b05c904800202bb58000cac0b1000789aa0c00004568578001808009710af1e8802a0801b2f01272c806e080007f06f1188042080371b0134fc803606f9980012084561f000044812a08619010000f0801408155f50002f8801204fffc0066147aa800f4085170004e022be400740807b1700929c801006a47c00560808d71006d60808a75deac00820acbd80032024934001008ef140024080456100279c800c09e544005c037bec004e08008051c37f0803051dab0000cbc2fe8004c08000292ef7408020029e00001208030fb00395c80160b60d000140849ff9000398863058584801c01d76780060,
  0x800851019d28803205ce34000408007c300e16c800630e640010208085a30054e4801208001a308329880da08b71fd00007480ac0801d6303c65480302f86bc004a33dce803dc0800529035160800e5a3c440064088004100009c80140809e8f00034c813c0877ec10000b4818808011fb006b74802a03401800240800de70d70f0805808000fb2772008048080106909f15080e4068ce800020a006400406036cc00120802f7502190080800afa00003a080385f0409ec80560800757032060807c05266800e6da101c005202389801da0805fbd01397482667079d80106080032b5771dc8008085d2a70000948022082ceeb000288800808006fd0f1fb8800c05b670000c03e858001008000e3080022d0a2919004a080534b0002d480460e4a080096025614003c1dbee4001a08141d9003340803a0800095028e54805c08005810105f4805a0800cf1001360800c080332f0087f88046,
  0xbbcf8010a4103b40036080096b134fa8846608000f1080065b01d0950128080051505c06c8012080285d05afb8802a135934000a0802fdd001680812cda3ec80002080088304c564800a054cf00008080010d07120080180800b1501eb50803a0800abd0060fc806e02b88000580800359011fd081020804f6700d65c800e0947383000010803c827df8001204d044005a0297200022082e13900032480e4080275f0038dc818c080659300eff48020c67654003624ded000a0db26100026c5093c001e0846efd000218803c23eed0000a088b0750000cc801a055d18000c08004270093d0808a02401c0040094827100002483c20a229801360800bf500152481520b73b7f00000880062438fc0022080025908002830425e9001a9459f4002a0801b9d002990800a082e9270000b4807808019a32291c480d4080077300205c80ba38f710000a080bb1f0001ec8032080031d02a4288010,
  0x2d736800923600d400280c70d4000608018d10009488036080ac370014ac807a081d34b0001b881481cd20800740a7690002e0803c8500e48480801c37ec009a0402c002120378bc0088085ac910001bc806608000ad4e2640803c0a3db8013e0a1183d00000c80180800f59004974801a0af598001608000ef29dccc8014100e14001801c16c007e080a6bb002f0880ca080018501fe0c8078080ad8100318c842c0842e2f00021c8050065e3c0036081ff2b0000808036080637d0080b4804c118494006202a338005820a288003e08003fd0f631c809c0803f410092e480427227500024894388008e12c68400bc08007570029a480782a2fec00400644dc002c08002a50333dc81000802eeb02195480060c576000c610404c00d802a654004e02e788006c080009d08001e701bd5100960801b59045a74803208004cf00f0a0801c,
  0x6990b0002a19c6dc000c082a631000124808808001cf0c3c6c803c38322c00f2080480b000ff880d0086db1f000078811c0800f59001d80813c1217b800c0080083f0074e880200816e050004588030080562f0080f88024080074b0183e080481a5130005a0800d870e2aa4801c08415510003548054081262b001dac8002176f78004003007800c83678e8040c08046f90009f080189c22e0000c0800283337548801404fe20000a174864001208015bb0067c8807a0801433000dac802808077030006548008077ce400e8080139d00882c80960801b73011148803285f6c4005402a0dc029a418598001e0390bc00fc08016a910fbc4805a3627500052adaccc0014080e4e9000584800a2c8050000608004251b0b34804e31348800d808318a9000108808a0801a7b0018b4803c08000fb073464809608002950057c080380977175000010825cbe8c180078,
  0x8434b90000b4802c02690c0040080464503cc24806608006f7108b28802c08c333700004080120b1c64006a070848022a0a61cc000c75105400100248c4001e080000d08001a3292201001405d368020808000fb0800199070969005008054710003e880300800b7b3d2418802e08141b900027c8038080129700cb84804e08e220028207411c00a015eb2c001808045050090b480063d662000120aa394000e08001b112b2a081d230312c0138230a3c01103f3e84004206bf18000aa30a1c0018080052902b7ac8014080041919077480100800ec30171b4807868beb400a415f77c0006d105780048296698002816ff0800e432ceb0049236b6ac00f0080020929dcb4802c301bd4001c03a2b40036081141f000ed0800808018d9059ea0803008000b30abe00803608000bf02bcfc80100801b470016bc809e08005814db6e88084,
  0x8001eb08004c700ca09006c0802bf3000b70801e02e9d400020828dd500019080041c8498003208027b90128848022c21540007808008290091b08186081683b00071485487b3b4400ae59da480036080684500347c8034080076d0d2b0480626e54c0001608008230735b48012080cce500477080060800f250771cc805627e5e800582934d8007e080137b00717c80540802e07000fcc800e0814ccf000c28804e41549c000a021138006608d8b77000024801208001370d3068800e0808fc900d52c806008064490035fc80780803a7902013480540801bd9002a7480a062eee4006843a3e400344a3184000e6f2d200058029a300044080121d004d0882da080006b0399cc80505045ec01260289e800c63eb8dc00dc0cbe140156080df99005bf8800608000353c9f24801e08024050078f0805c102208004608007eb00ce94809808078770196b481de080c9970001208012,
  0x80166f003bac802c6a6e8c01b6080265302c1c880780800b15015838817a080050352747c800a0efdc0006808036cd001e7080a00800067027690801208026d500092481d608001df6d1aa080640800fa1493f68803c080010705082080c00836e3f00006080ba08016550072e4807e0255f000420801bd70129e480303ddf7c005a60e47800140800305005e308036081c3930000c4800a60b1f000140238d800160350c4000e29d50000720824ef90006c4816e08001990c9940800408007c329a16883b6298d74000a0808ab30003d8800808001330ab0688034099cc000320801d3500295c80a80801073011a44823a155e2802bc041fa00012080658d015924803c0800259030f3c802c080176300821c8016080009d0c0d808026119cb400580803e810005dc807206f420000808029750070f0807eace77c00160801b2f002418800223192c00420801a2f00526080708d3600003c,
  0x803c53002eb080182b3da0002608007cd05350c801e0960edf000028801c667fe0003c10eee8000c08016f700cb7080f009add0000e080227f01244c808a080a60300038080fc08199450013e8809c080262710adb0803a0800e5d002d84834207ab08016e0808da70008dc8002080002f0ad7c8804609002400aa02249800348c8b9001b0730710020408000c7014d48800808089090003088010080051bcad628800e03f394002e080076d012ae0801205c43c001a0884a5100009880220801fb5001df480e608006d90049d8805a4cdeb400660b04e8000480e9b00002080030502a27480163fd800005c080a2a90077a8807e080046900ab2c804808010f3000fac80666d117000240800293028438804808009ef76113880280802c81030d98816408025bd09c70082ee10ec7400100811d650002dc801e0cff78001a08002dd0058fc80c0046d2c00461d08980006,
  0x1c57400024295a6803a608016d90011dc81200804e5f02774480c6111de0017a026c4c01c80803d21000c24800e04cac00066080004904a7f48028267b7c00d2080019900d980801208001f3080024100fe7d0074080eccf00034c803a0800d3f32ac00801a0802527055f348004143acc00980bdbbc00120800551021770809c050908005a08004250132c4800a0807f6d000330800e080158f2fcce4800a080009d07ac40807e080fbe900045c801a0860c05000070822e189154047aadd940014404ac98002e08041e700066c8024096bb8700000c800608005fb153588802c3e7c10000672d5bc003a080011b017850800209d88c003401aa84002608007b563738880284c3128009608002ef080065300954d00ae0800295bd94e08024ad824800300800047080022305d2e9000c080d5770014a080264125640022128bb0002a02b71c000608000897edfb0800c0803d1904b3788024,
  0x8002d7094588803008051110006b88022080742d01725c800601c3680008080041b116578802408044ad0013d0801e080062300269c80540c3f7401960803379026b80805a085ecc011cdced4c003402eb6c0008080817f00bd1c805408007d33c464c802e08004e100eb3880d402ce70005e15c21c02a801c03c0448080006d08000ef078b05003c6b8cbc006211d9b800220800ef902075480063b197800480aaa78004e0800df314a42c800e08006a350cb0080300800281078fa0800c08213c50001d880e208011630011ac80480848b7d00012c8050086b64003608203d1000f88800688bb5c007004ca9400c8080406d03e4ac804609e9a00006080010d766a0480021ac8900016080013d0281ac801a16cc30005404a8280030080d3210001b88034080004f097d4080626ed6c40016080b3cb000b10806c150108005008448070004d8807c08012b9007fe08050,
  0x80127d05bc50808608057d30058cc82a093b19402ee0d841800100809fa3000348801203b91c0018084a1110000fc802a0c3ba000e408012bf2f68c8806002c928000c08001cf053ac08044be37f8001e73c114001801ff84000a08017bf017c58801201e6cc00084069fc00f6a962c8003a0800095b08e3c80122ee7800018083e15b0003f0804224552c00480800af100150c80a208001a3076608802479ca70005402755800180800d8b015b8880028a104c000408010f1001c4480a406777400a250744000460800281008bec8012047c1000ae65c4fc00320805a8500071080ba08003ad052994810608001f708002ab02ed1101040967d910000288460080016729aa688048087c8fb0000d8800828ef3800c00801525001d988024032da000100800d69071a0080684f78700028080451300c9608018080127100b0d080420826d0500072c804a,
  0x805e490005dc806e080060d004e9880de080327700e054810e43b53001aa2036b400042dc264006e01f23800100dd868001e31d76c000c0800301029874801e134e080008085c98d0001e8809a0815a0d0013a48012080064700b7c080980959d3f00001080280801c09101640804208030cb008de4800c0800ec3001dc480320804e4f000dc080b82907f0024cb23b1800268662e4004860c07c017ea87560003c08002770805f8800e08001a3474f3480400805a5b000594807e0800b890210f080140804f0700086880be02aa2c01620819e230004f8816408dfcfd00002080880800d0f0db210803608008bf005afc803602a108001e080266900147c8056dd74f000fa080052f296cdc80564e6e9000180e6a800024080096b091658804204a95c000c27b96c00645c97b4003c088a6d70000cc80260f3bb0038408000a38a5e588004052b000018,
  0x6254c00660800301073b688184080006d076fb0804a08011c5000d2480060230300016080031d77d1d480540800e090052a480a41cb49c002e0802a73006e58800e080008308002e304ee0d0016080004904a790803e0809f5300064c801240817000702a3090005a0ab5c4008a034008001e100045d05904c8018080d58b00630c805608b5705000050858c069ca800022d8edc004c082c80700054c802c1ba8ec004201a1a0002e08024b50922ec800e7c0318003c01ec1000a008b43c7000030812e080080f6cb98480300833539000194805495b61c00247ea5dc010008023450b621480120802c35026a60802608035650024a4803609ecf97000008806a08001af010f2c800c041f0400a20800907003a0880549e5d1000ec0800a6700d478802e39f0e4003608018d9001a108024ae3be80062080fcc50003dc8078081f4990000c480f0080be5b005b6c8484096525700000c8024,
  0x5acf000d4080007104d9188034080082902358080d83cc390030e0800abd01fb44805e0c1b48001a5c5abc001c0614c4002a080033708003c70127c900140802a2f001bd080640800191905358800e0a96e4001e177530000a02532c00e404bf240170178dec03b4082683300013c8036095b335000020800a07f20c004808b5b400128e8fa8003824e738003605c834000a08029d5001ae88014094a8000280742b000422938d4005451f9e4008a08002813a22d081da0801c4f0a1574809e0800e7d105a008010173ca0006e07667c00280800a75009264801a0801885001580804cc4dda8006c0877b00024109e1800500804d2f000bd8807c0c7950010a434df4047208003590db2e8805a063534000808027c1002134802808008f90170ac80f025f044000229b6400016c2aaa40068,
  0x8002ef0109d8804e080002b080013d0577c502b013301400ec0803e1104576c80f40801b9101cfec81aa080285d007b1880e402ca9000200820e850000d080120bfe0c001008020e3067cec800201a6f800b408019cf023f00800a08fae0d00003c813808009fd005dcc8008021124008e096630007468eb58002e8be7440068088e8e500002c8060080035f01c66c8018080c551007934809a08010f100b2f880320800821001e4c80300801b7300b7d480580a9f14048208000653f0e20815078fe00005222653c005a080ba0d003408803c08005095c2290801208071fb00039c809c0800b0300abfc81d03313940018080034700af54802e08006d36a8d38803e570454009a0801cf903b118809eca6b5c004c08004cf04f5cc803624ea18003e1f564c001c58473c000608005d5a77738801a080022d080b348006082349d000c58801208031f7001ffc80480c3244002a09bb100010,
  0x8002a508005d100d2c1005008012b501f4e0802a06532400540800281b41e44801c08007c30d530c80260800a7b11a9e08078082253b000730802a0588c4013e080009708003290272e102aa08506ff0002ac829c0598e400400568d4004a08040b1000f408004080577700cac8801a0802849001a6c800602c07800240c69d0000c08001b70e15f8801005e9c8001e080032900f90c804a9fb858000a2da8cc007a04d7a0001009b280001e0800191082bcc81c4023e3c013c8236d400600803085006d8c806c08001f7080043f02b4dd02368590c0018608001a305497481f0080060d0d6a1c813e0801421007368805c51b7e000240800aa900638880120801b310dc33c802a080144500bfe0800a0871bb10001a4803c6c9abc0086220ec8000430abc0001e08014b10ef1fc805c0c3b2c003a5abaa800fc080021d23bc2080b683e34c005201a9d0002cd021280018,
  0x117d18000c081a605002350801e14026c009a08016ed00132080381224b000348fb338004208003cb0871bc806808007610dc48c809cbb879c04de3a71c000080803db50004d0802a0804327001cc4831c3d9f14001e080074b00ceb8803608011052f6a9c8030c5fdfc004e08001f339210080200606400024131498001e08014a1199f7c8064491fdc0036043f98011001f1d8001c64095000141bf6880012464344001c1308fc003808040610011d481320800b9b001dd880f4157830029c0217b8000a0807fc3009b04800647b4e800740851a5d0001108226470fac03cead0c48004607bd44002c210adc0028099d12300000c801a08001070584e080282576700018080156700462080080a811000163bdf9c001205eb0000720802abb01cb8480505bd174003a0303d80024,
  0x7b3e14000a0800425305fe880541f90e000621c4234008223af1800ec0804a03042d0080f6084007f0001fc8004081786100020481860800d3d00a80082489b7650021008012c1000cd080fc0801a35003cb8813e080016f033bbc80040a113c003608003e57329788024080119b00786080440800bdd0026d8807604bdd40078080001718c9b4803208011390d16c88018541bc8002810000b315337880061181f4001e080020b039b708030080247d0015f0803e5a00140054066b44002408029a700134c8016080139d002da880ec085ff3500004080f4b9b488004eb54a3c006808004631aeb5c810008009c7003cb483240959dc00ba08019ab0026708392097e10500001c801209cda8001601b98400806f76840058208f14002654604000360800577058a2c804c080077902a5c480024556c8000a08543b300003c802a9f90900024080197901b2b88050,
  0x4804c004815886400220800397b4b6e8804208002572fa834801e758f580168630cd8006c08e0e0300006080c60a3aac00021e1550061e08001a502eb34805a08017e900f620808e0800577046f14800e080712100ec48808a61cc3c0078080268f003f4480060800161091768805a440dac0042a0eb6000041022b8003c02a2a0000c080127113d0588002081458d00016c80100af6bc004208008ddb3b0e080060885b2b0000b4800e080018d08002f903453900426abecc00223e457000260806c5f019c6481ea03ebb002400969f0001a08000e3080025f04e9dd0238080357701eef484f4080008b6915a4802224774000260735c400060ca8e8001008001a307fae8801408017cb0099a08036039a8400222dc8700008080013731e520802208420bf00017480121944a800600396d80002021304007038c4fc000c0987fc00b0,
  0x7eaa200018058f90004c5af738003c08023950c7620805631865c02702d7c1c055e08f78ad00003880d80bb118001c01e2700008894860000a40b294001e08000dfc49050801e080013d0800295022255000c08001f300fb1c800208014750deb38802e087ce4005401ce84006809521c0066080015d080033d01614900283acfc8005408001a5080048101f3210102099859f00000c800819bbbc00a809c0c40010080a5f7000444806c08067030037bc80a8080042701e21c806208018b3000e9082b808008e10068c0846e233c240018082803d000aac800a067c200024080032932752880420802eb7003b1c8054053c4c00240afb3c001e08008f9dd5c0880120a57ec00247f107c004a08001f7080063d00cba9001c0800a63311730800e019f84000a08000b30b40c08024036fd80036133434002c654734000c08029a100067c8034095f04008c,
  0x8021d700093c804208000e92ecc80800c0b605800020800da300b1f4800605f5b800a2082519f00008c807008008150358bc803e0a64f800041760d0005453bc9800664a189400263d6f7000241d0f18017482fb4000540677f800f6038e3c001c080195b011d6c804261a070004e082746d0000e4807a08cac0d000020802e25b87c003e080dc3100032882e608006f11b01a484a0a975ac000410cb6c001208039a7008d908018080052902592080560800bdd004e5c8064092e8c0078a571ac001e080002b0aaa0080141c5a480046080a12f0043bc80f83cf3dc006a0802a2f02d558803801d6c8004e080020b009aac80520800223080059301042900320834cc30001f4805ed7e2780008113108002a0508c4001e08017ff006d48802e47c9940066080089f0058b080060807f19002034800e6b6c18013e085c70500026c8036,
  0x2487a0002e080d32b007e548050088112700006480225a042001b2289c64046c080001d0f387c817601d0c8000a0d3b84005a8af8700012080263f005afc8008080028d0b1db480160824b47000570806c0800905002418808a093a4af00000c80784cbd7400501545ec000a0826eab00024080561000013d4ac5c801808018430037c4802a08080cb00a5508040572af00008080033b00790080f6930b6c0006029e1800767b9f3c02100800a994b65f4810e08006f7006ea080c2080013301cd8c802e08000ef256200809e0d4984006a08032f902121080863690bc00f0080c22f0022e482be080cd6700377881ec0801f39003dd080349fddb800180800313005688802a0800cfb002814801214b3e00066080051749553480140961f40018036c94001c8f1b04005a088811100003080f20804333054c1483ee0800265023af08012054c9c001808006d9015c24803c,
  0x8001a50211ec800c08092b900ad64802a08524e1000030803008210df00099080ec0245f8001e3ca8dc018030976401f2bfef78015c080005308bfc080240573e800040bb1d0003805128000280bd0f000382425c000764eeacc00b008007cd291e848012d4179000160dffbc007208015c10bcf40802408005650c4c68803c080b647000d80804201f2fc00e408002bd12c69c805c0874d8b000154801602043002120800e7500c04c8064037914006001e08402ea06269000c43847f800180801583002e08800e17e664004602f4f0000e22a21c029a08008bd0545208010548400012c1e2ef8001402cc800018086127f00007080340374880018084247b00013880360807bd30006fc80481468740050099674008a2b0bf8005a01d65c005208081530002d08050080017b092f908018,
  0x5b7fc80012538a2c0036063d18006c3d77d000122e4c6c00d0082c8ed000144804803f0fc058a0b71e80018023d5800420809535010e2c8088080127d0013a4800629af1800300905433000018800608009fd0327cc80920807207000a28842c03571000220486e40002d35118003a01fbb4001e080015b00bb9880080850c9b0000c8803a4b264c000c080312d01665c802001aa4c0016411ab0004a081b5150006ac802a0800ab5006e78801c080002b63e0d080423b265c001205a318008a08013070db2f4802c0a537c01bc080472f000d24820a08000590da11080a0080e42b000c308018080580d01df40800e0268840130a2b18400622a170000580abab0000e132494001008053f5001aac802408016e50b799c803808001f7101e7c804e08001d303b84080d80800c61006f1082624e79d40170146ad40058,
  0xe0e6c002208005ab014b80802a08005b3032994805408026d501d454801802eb2401a019633c029808089b300366c829659c3f8000408009890029108020581fb000662ff174004e080128f21ab8880040802287000900804431a1380088023388001e0801c3301d6f480921d1ae800420820dc001c08003d1007284810e0800907002310800615d4c4000878407c001c42a02c001e0813fff0001e0808c080263f052e6880cc03797000b26cf7d40006906d80011c085bdb1000088824a08003f5033c6c81a6080045d00da488174080c0d3000380801c16d3e80020af1438000a25ece40038069c5c00180801a17002b4c804e10943801da080044f08fe2480dcb237c400060369c000300445e0001808006c526ef5080c008020c5013d10818c0c055800840802ea503a83080026406fc004622e7800044,
  0x834e1f00062480aa0818293001fc081060dd0ac00560800b65004858800c08025f70026b08094080007f0efad88072080d50d0001bc80c80c7cac003a15ff60007e0244bc0036080017500be988066080092501f7f4823a080045d362f888056082152300035c8018057c7c00060843b7300005080580248a00074020cc8003ab1df5c00201949b401d4080846501592c804c097932f000024802a080194500dc50801408775803de0801b4703c51480de0a03abf000010801608141d9000264801a423bf0002a0800fad00e42c801c07b69c0062081690f0002608016027dbc00860800355006ae8803a080016708002a101b8ad003c22ebf400561f5a700034080e327000d988054080121d028d408054080549d00190880200800d0f00179881b623c194000418297c00625cb66000040a37e80006153114000e0652f000b8022f80002a080394100927c8134,
  0x81a5610020c080240800f47008ed8800404e63000da0dc58c000ca62ddc002a0a32d00030415e70002e05d3e4001816562400aabb405000280808b1300d140806e5c4a3400340804b0d00531c80507ce74c00d6ba97b001c408003d11652d88066088989d0000ec81bab31c48006297036c03ea080193300139080221d7e34000202b8b80034081cb430004e0806c08024cd059ad8800808011ef010fe8801e083b7f7000044800a083cd09000138803208004091d728c8082080002907fe00802408355d30002b8802603ee94002a080930b010f7881c008001f31b0588803c0856b43000120800208000e99fefb4815a081cde90008e8806c56e4d0015e0800f9502fd5c82760e0bd80070080064700340880b4024360003e0abfd4004e0801087014f78803c08056d500a870800415dab8001426ba2000100803e630003c0808c08001b100840880ca,
  0xb19c4400461c3128003809fea800a0197178002a080cc890043bc802608005f302a728803408001194ecf0080cc05eae800680811ec90021b8806408016f90b0cd08018083686b0002a0805008010c9284300806c0cdca8002a0800dbd0046f481fc01b6fc039208006bb015188801218a6e4003a080095500726080140800883cadcf880403af9c80018080471700298880f2490f34034217c3e0000a21ae3c003c0629f4005a58e5a000180801a3f031d70800e0815f7f001384803408021c702ab4c804e08000ad08000bf22fd1100120800d81025134803008140750021e4801809e304100000c80140537c400300801a7d134714804e08233c30000e880240804c7900c2908082493a6400c60800295b98e6084ac0a41880034080065b1b44a08032080131900e1dc801208018070279c880160e71bc009e080273700485081ba1b5cc401e016524c003011e974000e,
  0x885355000030800201e814006c05c7f40030244a1400340830d1f0001148026080015d17692080127b2ddc000c08008510047a4803c080016740c5a4803a026808006e080032b08004bd008dc50714db3cec00ae0810b8b000b38804e1473ec0010024c24004806255c003e4e5290005202cd3c00180424d4002c0869a4003408001374071b4808c08008c3042484807208014591a7800807c08aabf300004880780804f3f000768803c4a0d600006570ad400721b3cf000021ad08c002801bf9c0018749dcc000e5b6cf000100227d0005408041770004f8803c08000b508001bb0616b10020099650002e1c9044000254be900016b44d6400060322f8008a08009a90a02fc82de07797803be08006d307ec0c819e08148a3001f508014026e8800120a977400240c4638700000480a20808cf3013858802a,
  0x8054b3000b3c80240b1c440046c5fb08001a0852c0f00019c803c080285d004b74804001a304007e08007c902bf80808ade13140020080cc610041a4833a083928009e03128c00be8c9a0001b80800c9100b3f082280802c5903aac080706404a000e6081676300046c8078022f5400480800133080014b01196d0088021354001e08011830026e880440818415001fc0803402d9d8000c08139670000c0801a082e5670001b480480800551080065b003d55009a08003130fcb58805a1bff54000e01dac80016b1f06c00ae0d7bb0016408015290131c8801e1aa7fc00ee11763001ceae19740102098f70034e0811ba9000f9c80f0c949d4007e0804f190007f880480292c8000c1ae5900008080059502adc0800c2d8678009607560400060805413002350804808024790009a080820409bc003e09a56bb000020801001d4c00138,
  0x808b9300585c80664bec2800bc080001d19d480802205b56c0044085967100025c8042080016f00d33080040844df50003d882ee080a0b70015848030080043f080050b00df5d00080803f5900131c80061ca9b0003c08022630cf5c8807c08061870049e0806e0610ac00ae035cd803360800e2f00163c824407535400685a27040046da26f8001e09314cb00000c802c0e0b0c003a08009a9002c10801208038410023ac80362b92c00024137e080002081230d002b3480183028c4000408000ef080019102d96d000cc6fa5c03c8080079d00fe14802a08004632f2240801e026f0c007c080edd90021cc801e0812ce500441080420eac540054080820900027c8038075ecc001609e3e801a09198e802a4080007f2100008168080e08f001fb0804e08000c102202c80260803eef000ed8801202a4640042ae96e000040800949002bc880020801ec50060a48004a0b87c0008,
  0x80275500112880742aa790008a025844001e0802f4b002060802e07e03c005c080010f02fd6482ee067570008a0820ed90007b4804008007371542b4806e3c6100000a0dd67c0006710d6000680804a0f03b4b0804836c980014a0a0c64025208061c700326880ae081321f003c0481740802bf9002f8c8024a2efcc00f4080084101fdac80140cbcd400640e4504001808041ef0005ac802a080015b0104a0802a080074b002a9c802008001193dbbb480541fbfc400220803f370281a0805a25f44c00060800e590a6ce08024025608020408017770b4c3080d409b3f800ca08001b7080022301175501fe080191b00178883660806df700080480060800fb50012c080440802ea503f66880340800bc30b48708002329fbc001208149db0015b8801608004e10da9ac8038080013701590480242faf4c000457fdec003e13f9c000125f4fa4007e080295d010120802e,
  0x375d0000ac283440030068b440050080035f005d7c803c08644d100003480523945c00038bfeeb0005a4a5c54003409fe25700000c80080800a7f00373c81021d85e00678123d90015008031c300091080340800fa700a4e8801408001f70170808024035288004c08029d5000a20810408137c900014880040802b31023a90800202038c003a0802c35009f78801834f3080012080179b118a64801e115d28000c08005110209108060113bb000060949cc300000c804223d66000141af068000a080cd31004c2c807a08008a5015e9080583b6dc0002aaef504001a0800737013f28803608002e7018bbc804c08293630000e48072080148d01d2b0803208002c500d3dc804608002ab0f9360806008011690bd720802a0800301009b64802ac9a75800da11e16c00dc8c760c04562855a00054080205f023aa8803008014752522588032048844002e,
  0x8003a10587f0832a10250c024c080031d0067c480d82a181c001c08008050201e4804e02a300000e036b2c001820591c0004178d1c002a085da790002b880420800161966144800c080188f0079ec806608000650fd9b080500800e17566a708040bc4b10000e082480f0000f4800a08003e508005270061e1008a672c6c005a080337904f7b8804e58035c008c3617a4002a080f847000230801c080003507d77880546323d0003808000c10800115018b81001008009890062a0811c0800eb100266880c008000bf498fb8808a0801cb7012cac80a008019a90182c4800c196734006c100001d58d6048054080417b04035c818608de7000c608006a12aba0c817a080c7a5000150836609aee4003c025a4c001a38cde80030080044f06212880100801c1315df68802a570f6c002a7358d00002991724006c08921e500002c804808016db2e6fac803a0811d770003f0801a081ed1300010c8006,
  0x23c50800cc10000477a6a908014081702d0004a8804e97c52c001e93b0b0000a0800bf549035c80920800047080008b493289000608266590000bc800601a900004e0ba7ee1000004807e08002cf00ab98800408375e50007e080021493440036381730002e08000290b3934815608005d1003078818e08a6d4d0000648012158978003c0815edd0015b080040349f800020809e6f000314803c0800a9f01c1848006080011b331c6081480812c6b0024f0810805f10002ea025d74003608088210007c08094085c83d00007880b4080230300e01080661754dc002a081d1cb00015080180800aed342d20801e03659400240982d400140800b7b0016fc800428725c030c0800955642324800e166ac800065c398c0010032a840104080b0e90030048082032c40000608014b10203dc800208001af0492d0805a0805f270016b48042818ea80010021e880038080017f053908803c,
  0x423c20006acf776400a45ebdc4002820a6b400d206d5f000320800829002444800608010930042a0800c0801d69020b4880660cd82c00a6096f30006008446210001b0801e08006650842ac800632d138009e21b8dc00b4080134303551c80660802ba5013df8840e080025100721c82e8dc2914000aceb72800080804be3025738804608002ef00bc34806808234c100029c807c32214c0014080d27f0024ec800a0804be5032748803c08002dd0193e0808410001911fbaf8801e1de584000c01f014003c0dc5e400a20801f4b01471880140812dcf000a6080940800f4d0e51b8803c08021c700c24080b40802b9903e958805c080051b0061608006080071f007ea4801c13f5b403242e4094013e0800f6b2a4248800e080041911a97480d208013f90168b88022080074b11f39480209b2c2400040800d7901563c801a130b280064080386500555081804f5d5002f4,
  0xc00ea000080fa0900024035f78005238a7d400260800dcd007888805a08079a3000434802a05fff00012092124900003480180805da90004fc805a61c19800c6082026700071c803c5952f400301a3d6403363194080076081434b00075c841408023bf0009e4805a0800b110155108030080115f070ad08032080e6ad0001cc801c09866400cc01f524003c084a21f00018c801403ed34000a080028375a8a8802a08cbbc100006c8056270bc800121b0af400060339b8006c30f32000241f4608000c081ada3000280802203a02c00180800053080056507bd8d00060bdf000060159b400050056ae00018080af75000250804c08007512e4028800804827800f606022c0208080db3b0078248104080008b01b91c82fedd86c800c0032b3800141d73a0008e01e5f4005abd0c3000cc0827deb0000a8802c,
  0x80f1af00025880080809e8f0033e8800408000bf16ae8080305816a000c00801a3508e4a0800c08044d7007188801a0485e4008e0800a6712b898821e080101f01ef4481020835adf0007788198159208006408001f70cc600815e03d5f4022603de78011a0c7a9400200803bf5000e2c8012033b60003c080b8d500056880161ac3c4004e0c642000060d293c001808000b308000e302ebcd000208013ff17d920805408002cf2662d8806ad3529400140802c7701ac248018b3839c0004192dec0066034188010e084be63000114861808022ed0058bc80cc080240b0155648024080028300eba480062a6c000020c535c0002edd1534000e0886d2f0000e8800a1e9fe40042a37f10001408006df01256880480800b7b009718804e475354000c0809df100a29480841be68c000c04b4fc001e080a111002408802e08003590c61ec800e08e0bf10000108028,
  0x8e9874005a08001b708001cf0506e1000a022fec0018da5a4c000803a5dc004c080038b104db4800608001f70800259011c5900240800e2f0e42a080300247800018080017f08002d70403b10042080d3c900588c8020901a8c000a96f7f8002a08df2400260800ed10011f8800a0800125078b7c80540800a61142b6c801237d0b8000c08a5a4f000060803203e054003a08060ad00145880c618dcec004819379400303e1d2c004a4a5d98000602a5440022054a0800121cef3c0078080016708001fd01b7bd00da080010f0b2de080a00807415005fa0804808070e501ac108044083d381000488816008046a900ec5880b408026590124e0809c5d2928051e08013d9152d9480340805c4701fbe4800e08028bb00fc2881a207e444001ea53ee8000239f034000608000610313a8803c08015cd074360802808000b3412cb0802050f39000120800959019eec80040c7f2c0006,
  0xb13774036c74c34c028e1240b00008075ee0001c08000717ce82880740802ecd021940802e0800b3f514a64804408002e3080047f00ff450024731f2400300803f6500068c809c080035f0194a4807008051f5002b5c804e08000499a69808002038fa40096080007f027b50800a0800623078294801808002ab0ebdf4804e08e02b1000030800608184eb0026dc815027573c029a0801bd701e2d0807a06fa1c003c027f9400ba084780f000070802a34c22c00ac08015bb007a4c80960801d8701390880260803e090046dc800a0800071395e68800808091ed001f48811e080040f264144808a08088f30002e8802602b3cc001226eac800240207a0005401f948003c080017f0126408192080a2430001f4809a0d87380008bed438008415d8b0001c0802203011e988012086a01900021c801808002f5092fdc8056386af8024c08008410d7b008186080673100077c836c4ab45c0024,
  0x1c2d800920a65bc000a80bc20002c081adf50015c880f008011830076d8815408000e31627808344080109d4803588022054b040012080017b00f690800808006d30348808042081a37100097c80420800e170010b880a223d014001c08009770bf61c803e0805ca7008780804808001bb0213d0804002bfb000480aeba000021648540034080358f002c048006080346300ac088096080018d08002f500c33d011c0726bc021608006a105177880527806cc0018080007f325674801a0800ec338293080e44f6be80088162bb8004a07873c00a28bbfa00058145e90003c08a1b0f000048805008004e10d8778803408009fd43d91080482efce000060bd7d40042080027702385080801ece300160088968f00009080800817f00046c1b4bc001a08004fd02039080601273d000820801eef002fac801202c118003008000d389023880620280e40130,
  0x81093d002c1c801a08011c5005f8080900801aff107c20800c0800c2505642880040803001001440801a0b1904002a080b629003ad8806408083650003908080171f1000b861218002906d0a60032e08009e328631480140800dfd006634807e087f1a10000a0808201eb04003602b3b000140803ba7007a3880064e1ccc005203721800c624c71400080c3dc40024080082378d0f4805e05d438002414ef5000600546f0002ad6224c0132097398000208feb6300001480b2080004707b5d0808c080797300051881804eb338000604acec00d80800f0700e714818c08000b305f3d4800a0809c5f001950801209188eb0000248054b2ea740066285af8009e8edc0c012428692c002c08008210487b4823e08001b708001fd01bba1001210f8240036414a50001a0800a976351dc807208003290345c88064080046907bdb0805008001193c1990801c,
  0x803cdd00053c81a822701c018608154ed00049881e60800d01352cbc800206b0480012a28c6c00a2b38bd000460803437000f2480320802e2d046f60806c0803f5f00750880a0080360707ed3880320800565dc067c80220815d49000f6080da75a48400420b18e8f00000880460800853031b9c814470767c0002086172d0000708006080a9c10098bc805a075a300094050fb8008408017e1013920820c080396b04aed88400c5ce08000c0816541001950805c085f1c1000058801c080016131128080781252500078080008b329a60806e2d463c004639f55800441b7910009004145000061e98b400180801a3f00f454804e081ea9d001798804608011590096b48012080041b02ac78804a473b9400fc0a7a7c0036080560f000890800c08174550007a880220801445001e5480ae01c5a8003608100150013448012080001f2b4238800c080055103ae9080565786740028,
  0x80028d28a49c807a6a2fa00010053f40005408030a9064a58803c0802011004fe08074080a793000d88800ad3fcbc02a007353c00620801ec70030a080424198dc0018080683f0005a4802e080165500f5108078040c20034e0800859004ca481c2cac38000300805945001020804a0ae334002a081aed3002098805a08051170059a480180809739002cfc80040680f40008083159100008c801208149e10004188142080cfcd000384802a057fc00038233f500046096bfe900000c800c08000df02cf4c803208d658003c0800e35001810801e02a6d4001e080657100345880180c3d2800063a4c74004e082734300070080060800db7021a54803c0802fdd03851c8286080c937001ef080e408057d1002ec881d0100004972a9b88016aa217c005408105bb00204c801e0802221025098801a0a2ca4000401c95c0074080031d0ac4ec800a0800eef0036c080b0080312d02a760801e,
  0x8026b3004a5883f81d2958001c0800b9910b480800c0b9568002cba3230007008063f50002d080484375e0002a100001d0800049932e4500e0060df404387d53b4001e16876000484c1030000408ab9c1000018801201c08c000208007c3303fa08004359a78001801d8980008080023904c798809408004c7027450802a080169f008c64802a03e208005c080220f0101508006080189d03f4e480c040441400702145cc0006080036d080044f0073c9004e29ce740018026a540012a4d828002c0843fbb000110805e76a934000608001b1060e888446080588d0052348004080151701dc4c8042089dc0f000030801a08153e30004dc82fe0800f472c808081c408047c300063880300800be903c6b8805404cb70005a0b4bec000a080206302ab88804408025cd111ce0802a0805455015b148022080068553b1b8800202d71c0078080671f0003ac80547b2b94004c,
  0xba18c0014079e340048080236300e024802817541c002c0a4c5c0040080011961be04800c080017f080050300b5a5002c0b938c001c14f01c0020660fa4001c0806a3d00204c803008004c70093e4801e053688003e08136db00076480100815af3000e048066081e5cb0005a0801e02e98c006203b7a0004c01a71800080895f21000058822c080587b0002a0805a36f924020c08006ad0054d483f4080173304fddc803608000df286bc0810808015cd000d5080780800481141840803c0847af5000408805c080006d0800083048a91001c048138005a09c2bed00000c8012080644900d20080488bd7f00008080b111000820802aba4edc000642fd00005e080288100d734800c84618c003208017c910983880060ae0c40018a205ec002202194800920dccac00366bf8d8001e080b11f002a7c805408001150839bc80240800c9100154480843e815400ee,
  0x8018b30a1b68810208174e5000e94830cd3e324000608000e5013ad0800e0800c8961ed1c80a808001f70374ec804e09c4b8001e08006850247f4805a080263b0de088802404c43000060805cf900f424805408060ad000d4c81cc0800f6b00ab6c802608d998000c0800ac1003ec080600800a1f433f0080ee08007eb0120cc810e080013d04b9788066080003b196464800808016e100bbb4801e23db300022080006b08000b51cc4ad00266ac8e00004080115934b2e88032080b599002fcc80049b718c002a0818e29000ac8800e080570100308c80b408005db079a0c80240801639001e8c80a008006f74522d4800e20347000ea08004fd0fa22c821c09b14c04ec3f9a34010809bd8c0028d3f17c00608694cc0020080328d014a8c802a081ad13001d688010814128003e0810489002cec803a081764500295880180801f39000a0880ba08011d73854c4807a0800eed0010908064081c39100043880900494880072,
  0x80194503b84c8042085c621000068805408e2e97000020818c02e648000408001a502a00080aa2c1c14027408019ab000b7c81ca1cbf70000a365cdc005c074734001c080043f00fa5c800e08001919e8df08124081239d003cd8801e03bbd4004a020ab8004048dd2801e008001cf02692880aa5b4b3c0064328e84005013f52c001208009e3001ec8801c0807bf1014ca080420b4fe401440805e2b000b1c803e1be8d800ca087e4d900009c80200800a61b617fc800a17ed1000421cfdf4001408000890207ec806c1a654c003c02fb3c009c08041ab002a4c831c0800107080037303d20d0002080dcb70002c0801c0807a9b002c88800c3b2c500014601dd8003c0800a2103bb10803a08000ef08001c101b06d000ec427400058080116f00f090803208008053e167c802a0802ec3005128804608caa9f00005480ce53e670002208000e5046ac4806cb3ab3400de,
  0x800c9d04e8f0800a1c0b3c00140801aff0030bc801e083e75f000058801c04a6a00044080175d1eddf880160fbe8c000e0f9c70007808000ad0e53a0800a08004251178ac8030080b587003fcc803008193bd00021c801408000d34f5e5c8028080010f01ec6c80200800dfd00fd24804e0809037003c2880d63bd21c0018080051508005a7004735001a01c9880028080038f1384388042081c24f00021c80c20801367000df0801e1f8df40006080062b7172f880de0802e3f021e54801208007c303d978801807188800a808b52190000b8802e08000175686bc8066080010d1d22c080620808dd300496c819013605c01805fd15c013e08000ef07a3a082c0a788e0001808001b10800641008651006402dc78008c0837b0007e0831f4f0000ec80820afdd000184d78a000420fdaf400380800281075a6c80404a007c00186f87fc003608007090035d0800208000e30174748046080629f00060080da,
  0x4d370001a10ac0c0012083990d00026880280800125080017501cf3900360e90f4002628307000160b02ec00920bdda000dc573b58000267a76401360f8d1800320800aed0030ac8048080082302334481200800e8714d5fc8168080078b95d0448004080115f00330c8042080050b0deaf880206e30d800d8080103f5aac48807c08005cf0270c0801e0e720400240ab89401e29dc76802ce20b8fc0074026f44003c0218ec00420802047000de88016081b9730000cc806e0c69b0001e080332b004084803a08008c39e19c08014080163d0016a8808e54bf4c0096080025f728370806637692c00180e0dfc002c080096b0156ec801c080013918b85c80029bcfc0001c08023e30024188044080086900638080040804897005c28806254473c016040797c06ce080076d2614888006081292f000f1480be84a3500002080033b01141c801e,
  0x35fb4c061008041bd00749480a20802f0500148880081ce30800600800a7b27971880361252540076080018504b000817404195800563dd7ac002e08e40b500003080303fa5f0000c058cf8006814715800ac1d90700036a357d4001464a9cc001e080189d001520801008015c5124080803e081db070003dc807e0804b650072b8800c083267d00037080180800aa91a72c0870635baf400062f743800021fb1fc00225c39a0001408000ad080010d01b8f900100465780012080013901bfcc802c02fa4c0084081b5e100027480f60800bb900db88801608027b9001e84805008041f900275c812007f42c00c603469000c4218b380024080026b1467c0800c08027b30013f88062081131d00049c80520800e2134d0408156080145900528c809c08000a3036f248036339990001e08146e90005048038036a9c00760803ebf005538822a28b16401ba,
  0x809b1d008f98802a08032ed0009ac80100809d2d00023485a008005e701806c81a05d673c0042080127d13a380811208016db009864800608001753cf690802615a8d40082062a00001408024af03b25880167caa9c0014925dec0048100001d36667480b2080107b0020d0800e082f78b0009148058025d9400260800047041b1880c60800c9d0a1c148034081258d00029480540802afb0965f48146cdfff0005402444800f615859c039608080ad000430805e0801b2f19af4c804808007cf00d71c809c3c9dbc0002080019108f128827408000bf04236081b20eb66400540801feb0960d4804608907d3000048801408002f90320e0802204002c001a11142800340ac080004e080007f151f14801e0804ffd004ea88042076c44004e08060530080288006389ed4001e080119b149ac0807a08000fb02a7c4809608004071dc3608076081b3b30001d4800c8b30bc002c03e00c009c,
  0x800d2d0516e4801e0803307000d20801e080436901f19480360800b11001ed88060080162521df68805408226450007b080720801933015444802c080055100307c8034a22d2400320800c610b6b1880040817671000d80802008001370132408030080080500f1a08022080064d01760480300b82cc0068376dcc00466aa2e0001e920f1c001e0802821002d488038080118d06f38880d00800d3f001218812e0813429002314841e0800251016ec0809008036ad0046e0804a08016e50017cc80782d589400482d92ec00060812f2b003e80802245735c0038080134505538481cc02ce5c011a08004bd553500801e080180700cbc4801e0807d8f0158b88002080ad650001848024080747b000f148036080c8810002b0806c08000890263a880240802d9d00fe308004080013900dde8807e243624002c24cab4008209e49000240800aa901a9b880781e9dc800140800aed064cf0802a3adeb4005e08002e708006b90066610074,
  0x11b3d400183ce27400b037153400d20800463047258804e5ba8b4004e0800a8103c46081fc03ba18038408012232960a0803c050568002a0804801002db4803c08263cb000b7c80480805e690015e4822408004cf08005ad00600500ae3ec4c8004c01b210004a83b8ac00540800b2d793cfc806a080011901308080128d4c5c004e080006502bd40802a6396e4000208005db0b61f880106c13f8000208003d100c8e480240800e5d00167c8028080cee70055d4809608004a33d2d8080b60803b71000794802808058a900b34c801806a164000e08004c1024ed8800cb20a2000c61826a400340801b41001d4c800e0806011001fd0804205e72c002208008c332998880060800959008034800e04f72007fe52fb34003008016eb00442c8160080052f003ffc8026080800f0001d8802e084353700024c8018214074000208000e501d2b8800c029f50001c08423a9000078801e,
  0x72b87c002e0800883b752c880201606180006080602f0002d480401c6854010e08176b9000150800265600c002808000955a795c804231684802f00806241002a288184021930001803f30000080813799003ad0802e2bb33c03a2033ff000ba030c8400b0080078d003ee48028080098900bd9c800208009ef001f4880cad8861c0074093f981000014806c0809b630019248040080121f00251480020800e7d002e308018081202b002b60805208001a5008f34802c107c9c00580800977080544800249b19001321debec008e08033c1002910823c214e88003a113094012240a5c0006012e90003720800709012e448040b2ead400243ad0040026080413f002ee880ae080c5770022fc801c1e29f4002c07198c002204780800420804be50098f4804a03eec000400800377013d40800c08000a301972880088283080106,
  0x806443001ee480141c921c00223036900240080049dd0acd080484192e0001e03530404bc09bb5c033c3fd374004407798c00240800a3d016f8480301999b4003059e0fc000c0802ac50016dc801e05f4500016b164ec004a08009a932fb10801e38051c000c16ea54001806e8dc00060535c0003a01bcb400020800301005168809a0af38c0024080dc490025bc801e080003b0df110811cdc84d8001c33b9a00132082c18f000204805c080010d2e82a4804848f4fc003c08029750019f4802a081b67100030881361676c4006808452990000ec82ac08016af2714b482e20500f000d09cfed0005a06696c003e6420800004027bb80014080025f040fd0805466f7e80010083923b0001f8801293b9dc000c02ec14001e08053db0005708026080307d003314800c2d0a9c003c,
  0x298b0004e0807ed300b5d480cc0800059158acc80060802b970006f08024080020900cd688036a1da44000c08009433fcec4802c3129d4007c080f5f9001b0c81640801021011bb4802e08004bd0073508018882e40000e080ae8f0009dc80821d976000200803b9b00262081120801bc500ef1c8042080002b067f98808008044bf0446a880043611d0003c080039700cb288042244a04000608d47c5000018804e0805b870005348032082315f000d58807e35086400ae02eff0003008007ed0d949080281b8460015603281402e40800e8704051c806008029d50007ac842a06edd8002c08011fb008540800408013eb1187288014022ff0002479b2c8002a0fa03c0018080232f003344808a0802773001ff08046cbb734000608f14b7000018803e08003a100475480400f761400680802f11009b548064044ae4003e080a83b0031d8801214ba14005e095deb90000188006,
  0xc3780004408005270686388016031704003c98c84400181ef08400c2085b2000e2036a440024bd180c005a558a20002a6e789400020365180022080050b07578c80b602c588003008a0a090000688016080131922752c80cc0801d41023d3c80960c89e8024213b01c00880800fef0010d4818c3f40a401fa14c64800340801e250cf18080480801e010504f0804408005fb002de8804e7b8fa4003608000e304e6208010080055100fb4081bc05bf9800860547e400040800ad90d89fc80300827ccb00012c80084ae784000c031844001c0d1004000c03618c005c040b2c009c08018d90026bc80064f3660003c12bc38000408001f3007e608068098d05500001082fa0800e0905a5fc814408029a700077c82581a6bcc0060080d4f500162480be080025f00727880080456e8000a0813c99002664808a,
  0x806ceb014ec8805008021c1002a988174202d3000a25b4864001e080075101bb90808a108e8400402285ac0078080128f0010448032083c649000188800a0506c403c824554c026e160cf8000608043cf0091148014069e74003431d85c004e08002571d7bd080120800f6702d684801438031400166e575800e408006f10a1070800c050a780020080010f01d578804608002930070a480200802e25033ebc805a31ecf801547d52f0022a08000bf03917c801e0800185080035b057501002e08004070049ec8090080df9900117c8006071898001408001a3828c708022a2dd7c00201fb544001e41a9100058080020b00702081a00801c8d0298a0801c2c662803022509c4014a0375b00048137840000402d6d8000c0800683afcda080f008009710030c0806c0802bcd012888802c01b0b0010208004ff009074801c0802e570011f4802a,
  0x802fcf00fa44801a1297d80028083397100034880300828313000558805a0806c290004a480e60803d7305c9f88696079114002e080007102ec20c01208060f500a5848042a8088800301f49e8006e09200c000a54b1d8006028f6c800b408010e700abc0804201cf140012080107b01ccf880060800d87156ffc801838439c003c0800443007be4806608051f5011bf880380801d7b02ece8803c08042cb000370801e080005903de14804008004c7010c8c80080b441c001c080e9030001a4802a43a8680030100000b1000013cc93190008188038002a08000dfac46bc801808034550006ec81aa080285d00b3b084fe080fa3f00048481e60c32d8001008000df047ce8801e08095b9000294802a17692800060802fc3001e0c802a5b4e38000c0800e7d033120803801c2b0001008046d3000b10804e2faccc000c08275b1000084805408005f39e0f04800c08004fd14373c80020ac73d10000088010,
  0x8013eb2bfa04800c32c9f400180a1334005a08001c97986c08036b0586c00920800cb511725080cc0e09d8022008000b5d00ab8828a1bd4d4003a08000472e21b080260cd87c00160246a80030265518003608020e701929c80d40800a6f091a54806a847a10015812326000062f371c003c080a4d5000c94809a08001af1f5a9880e4080159706d860818602a2ac00020962900006097f069000014805e0a0818003c083573d000390802608055e700093480280800223008d3c803008015bb01cc14802608017d508f3f88006080009d08004cf05953d026a0342f8037802dcf8008a0d129c00d2080059f00d9c0801613716c000c080026922578c806623769000aa081bf730000ac8090083b543000194800a08dde33000018801a087021d0000c4800a559620000ed9f2f4006a08041770111f0801a08009f702a2ec802808018fd00396c807208ce755000048801e,
  0x143e6800b4080023b03f4b0800e903e140052088ade7000030801e9fc29400141a33cc001e1a5910007e0a92a4003c280dd4009a080ceed000558806208011590151cc804c100008908000c501a04d007a32d95800460852b400302642f4003608010af0033c080440828ebb000578800433375000360803983008604803c02b3d4003c08001190121a480aa92678000460801ebb00455480f008006c52b60148018080033b154a0480ce3a1e180046080035f004cec8284080101f00146c8042154970007c0801c3d001ae880a80216d8002c08051c100df30805808320b700012080da17abec004601b12000663511d400840800c9101ec5480780895b5d00009c817c0800fd30026ec80540b2db400420800a1f21a5888018047ff800d808059e90088a8803076dac80012080366b00215c80ae0804dc9002ba8800608001c11f9eec80221e0d080036,
  0x1e73001a2082d2f50007a485ba08001cd41e6a8801008002a50341e8802008004c10145a8800627e63c001e0892af7000070801e0802507000d6c80ac0802ccf0932c4803e0897247000080805808220f70000f080440802627004478800606d1cc000a03a4e8001208019ed0063fc801ad1b9f00064395c5800600734e8001a2bf08400040221c4000e46c4500016516c24006e41ca0801740868fb9000100806008f169d000040800a08009590224f4802a2b07280080c7a2a800100a8a080024080003b046d70826c08000c572adf8826a0800cf70142ac80106dadcc003608024bb01882880ae0801021003ec480b6080005902ab50804c0800623154488804872cb280024048c00008406df38000c395e2000e408001c9a4c298800e143524001c0825caf00009c803c06b6dc00020af73050000088022082051f0004a48078474a5c001e,
  0x802bf9000cc8800c834f50005208600a7000144804406458c003a3d75b000fc0800397c0334880442e8c70030408024af09ae4881ec08000bf029970800c26cbf80008335fd8004c080013935bd70800c0800283024d388032080169300b05480360806c7300821880f65862a4000408003ad46812c800e088b987000038804808075d900b6f880161556c4002030940c001208018d901035880960801f4b01436c802a080067f0df23880ae01fef400ca0803c5b008868840e0801f6700f27c8020080049d0459d480720805bfd00044880289c4f6800600800eb900a3988080081be29000a188010019f98002666773c005208010790b5fc882f40800d87024ea080200d2920003a2217e4001808001df0425ac80180800e2f00c12c800c0800fbb004e84800e18a3d80012080236301888c801e185e2800427c6ed4000c4d9be400180c3e5400180814bb700052c8066,
  0x180d30012008004c18418b080de3a96840072363c50068222293c000c080930100b364806e08078e500383880700800e4b004638806208002390becc4803408002a5006bdc80180aab8c004208044ad00067880a4080352d04edf080040375d8005c02479000100801a2f0199b0805408003b9361008806245375400120618a000161b50640026080007108000c70386a90052080386f00348c801a026e700088082cedf00018080b04070e00066080015d0a064c8088082758f00036c81263eab2800140472900010082d917000150802033aa9000221394f400b00811ce300493480300806421000634802e30b8b00036171b4c03240a0fd400260800e950492508400af6c500026660eec00780a9304000c1e83d400540888ac50000d480341fe564007a63c2a8001c0805671000780801208069e500231c804a080ff0d0008788060,
  0x9ff3400420801bf70f31d0800a080821500663c808008004bd005c74804e080260f0157c080ca0810cd3000aa48006074820003206817c0010080004708003a1034075000608003590564f08008080003d14bd80805e206dfc00264712380004080103d063870804e05f304002a0806037002280809c080008914269880500414380064080002513e660808008026f504bd6080362e9b5c006a0800e71004860805408806450000488048080122b00da8880440800dfd080aa0820803afb00002080033d32eb2c81000bf78400f209d00a500000881de0800167051dec830002b59c002a6222a800180808b93002748802677a02c00247b151c001854708400460de1c8005a080085d029fdc800832bf7c00220644d0001a080061f11bc3c8048080167506e9bc805a080337f011848806008229e10003388078080413b0047c880821800cc000e6ac348001c08018350062708050,
  0x80062f013bc0801a08146b90000dc80166655e000d408004fd119ed881f0048fa8010486e1b000121a87e4004008169df0001ec802008019ed00173c80720800463020728804c0806cfd007290801e0a0136500000c805a08007bb74e80080422d5ab400a40809271007e9480100f1be4003204df30002224a164000e080011931f0708016056bbc005408006f71d1edc807409bec40238034bb401d016ae240354db422c024a08009890017e8800e8934bc001c04f41c000c0288b4002c207a0400101816ec001a080b91d002710803c08017ff0058e880124e5294000a080137b103f8080180b0070003c05d73800301632a8012e1c4b7c015a28d388005008409c3000088800c0805903002ad080180854275000080802808058ff001f5080300806a3700027080926b8804010002474404ac08001af07cc548030,
  0x806f11004aec800c8026c4001c0829dd900030c8036bf7fa80008080028132c248800c0670a000c632de74003a1e942001100d9f00010c08003c7090fd8837ea50ccc004e072bd000380378e00018315b90016e545044016e14fd5801fe2f9ccc00120800469109928801018aa58001e14466c005008023ef055274807c08008dd0cd8cc801e0810e8f000b5880120807af5019dac801409ea5fb000014802204c36800083f47a8002e111b94002015520c0052b3e78800fc0817e450027f0809c0800407d897f880681487f800126f579403ac08005c9847d6480e603f280004c0802da1085c68800c080a9070096f0806808000c70124008040080120d02e98080f20800f17001c3481060800923d17b708092080098903275c802e080a349000c9080f83b1ce0002409e6a8003c08002c55eb1a080061a15b4000a,
  0x2473c000fa03f93c046408000e5206ca480185b0d8400348c906400b00800f67008a3480220d05d800060803541000d5c8062080daf500717880640800239022e90805c0bd6c8001804d63800240da20000540800985004c28801c08002f50800665006061002a071e5c006c092db400440808fab006f2c80a808041330003a48040080035b0116c4803e131fe000f0080022d51ea40816e28427c00160804253000948802a080026902e7f48012080871f000540802632030c006408000bf014c9484829302a8023808023d5020bc8803c080004f06dd408012191f7c0008100d8c007c080116f008cac80028e6a300012081061f002adc8016081d15b00174080ba08003df011b5c804408202930002148052080134f12c5a080367fb30c0050812fbc004e0850c2300003880580807091009c188018080004710ebe88026080dff1000e14809408001eb011a6c8030081b92b000eac8020,
  0x8112610000e4802408000c50425f48050080833f000604801e01a18000640857b27000168812e092fd400b4cff4fc028808000e303b70480de078778003a0800e7d4624a480146bb2140052413bc8000c080089f01065080720801a05004314802c0c6ff6d00000481b60800c7736c15881e408035e70589e08024080bb3d000d98803609cc0c700000c800e7930d000160806a91000294801847eac4006c08006cd00d70480120801e89001d88804408163db00029080ca0809bc500021c809808032a70228ec816e04247001f60800df305904c81400a08ac00e408008710df4cc8060081371100011c805e08066c5000420801a080a8fd0050ec8012082643d0002688028139a8800080e5e9800040601e001dc0809b770001b880700802bf3000a38802a0801afb020c6480e496d95c0062080243d00264880040800727004620803608012fd00939c804825506c001808056830017f48054080008b08000a3026c7d0146,
  0x1eee0003c080044f0ed2a8800a08008530053dc8054084a6ad000324801811da5c001401ef04003c14dfc4000a09613ad000018809e04147400ac0d907400260803fbf013a38800c0800833007af0802e0806ef9000714802a0806983001fe0804e1fe3b40056037a1800dc2353e000381af1d0003a08003b902c3ac800608043930078308054080041917fd7882a208002510b06fc867e28dde800100803b450004388026080038b01fffc807c080067900aa048006080136702f3e880060aa9dc00545d0a74002a027510005a0807d59001914800801c70c00fc080061718c4b4801e02b4f8000c2db300002e080fed70006e4801404a0b40016080033b00a410802a080279d00897c802a0800b4703e628808c08001af08003050383f10010080007f47757080721602fc0176764ae0014469bc68001c08004b1b3e020804e165fb401220801a11001100802e,
  0x8310df00006080240af818003c505ce0007808009d90f34b0800228d35400b408001511c23d4802206a38006961d327400d4080051104331c8046080044f1189e0801a03fff4000402133c002a080040901a550803602e4ac004808027a7002c4c80c0621a2c0084048b1c00180800905008094802a080fbc50034f8803e1e0404001e080002f1958f08060359e1000425e7d44003aaf76b80008080010710c688805a7b0d54001808000fb05992c802208000bf03a62080064774ec003c1ca5ec00300260c40024233004019a0cad8001d813263002f608010af09ef4482ca082a08b0001d080820800a9307f14c80320465e800300800f29310628800408001b735dd8080a80800ffd2469308030320190005c0b2f83d000008802a0800b1b2cd5cc80227a1d8000240807c73017898805601c7b4000c080463d000a04802a,
  0xa8302c0064081d279000564802a08007610efa90802a034974000e030440002e080582b00e64c802c8688a4001e080f19300403080e8080004306f90080360bccac00082ba29c0028a62b94012e080041b00e618807e08f956b0000148052080099b03a788803c0811c9b000fc080200b9a80001005a1e000148471c8023e080078b002dcc807e19794000120824d3f00009c80a208002692cef98801422ed900018080004f08000831b6a01002e080010d08002f9027ead01f808030910047ac82ea23d3e000a2081b2ed00016c808803efc40146080198100850080f04fa4e0000a0802197001044806008036e30007bc803094340400386f2cfc0024055334000a08072b3001fe0800c0870480038a0251800700800053080009504bbb90018080011905b578801a097e14002a08016db00110080243b6e58005e17df9c0024087f8530001148090193f14005a,
  0x40a8800544cb8d000b008009890dd9f0803a080158f175e5481d06188a40124073494007e086483d000168800208af12300002c801c08001010f26ac80800804bad00106c80340e72ac04260823fdb0000a8815208064c1003f5c8028d2c33c008c0802239001acc802a051088001c0800a6774de7080121175ac000208001bb10b698800c080086904ae308094038ec800301190e8002a08e520b00003c802a080033b28b4208002083e40100010c800608002b30162108012021104001844422c004858231400101ced8c001208a29fd000018800c081604b0008708002040c840006478c000048081ac0f000af080d2080010f01b1ac806619490000dc912048011a0800fb5006f9c806e8496c80054298eb000ae0808c9f0005a480466c72780650080a2290014d8807c0801e490f1290803259f9b40006d2b7e00016082acc70009248014,
  0x80006708005e7067dc50012080a27900a320804e080c2d500063c801804f10400200c46ac002201eb70000c08022870a0668801e0800907014a3c800e08000e30800133029e610022080016700a67482ea080891b000f5880be0801da70d84d4801407b75400100800fa7015e64800208011e70037c0803c2e499800a2022c3400300b1e8c040e0807633000de8807c080860900c4508018080047f00966080060802b550009e48036239ec8004ac2359c0010088794000c080033500819c800c095a541000024800c08078e500b9f48018dafa5400360800a4900345080ce08953870000c480462274a800b6084e7a900008c803c0809fa300224c80700800ab502882482a80801c73000db481784fa34c00020800071080011906de210054419f9800100807a5f002aa8802601e254002a08013f90228f880e424d49000100a9d10001e6042b4007808256e70006248044080b107000454805808016db0491c4805a,
  0x7cb08004e0771a4011808001f302fc348242021098004008001330179e880aa08000d3072124800408005db00cffc80b4028cec00201a732c007c08013f9005f9480f610d0100258080189b14fa008152656ffc011208017f3000a98802a29442c002608004b100563880240855e430000b0802405ef58001001b558003c2e7d90005c080821f00a568801608099cb001ca4804a080085172c6e880045b9b3000201a83100090080062b018410806017b910004e09f9dc022e080900d000ed8806c0a3a000054083dda5000188815c080051b019be080760805c39000dec80420800e1d143f10800608000df02d21c8084080092f0024e480560e97d00438080062f003d00800a558ef4001e080018db37ff080666744cc000e0824623000e78804c0e8350005a080040f008214800c19eb04002608000a3122f78801808014e3001a98800404a46000ae,
  0x13480c002408df02100002c802a088b5800de08006530c0f648042080049303773880be3edabc00c8080793f001de4801e08010c90079d080b46d84580078080f6050006e880be08012530ad15480ae1ab7a0000808139510007d0801608260f5000dbc804e0803bd703031880480800a31003af8812804269800cc0803d3f001fd0803008003592f567082201e477003740e19580016080028111a60c800c080078b0189cc8006080cbb90005b8805cb99b00004008008e103b280803008000475369a08002080098903e624804c08008bd00df5c8032080139f007120809a7d5fa4000e4ac93000460822733000084801a023ef0009002d4f000600802da900e4b080be0319a400300319ec027c08000ef0289bc8014080013d289c2480101c79ac0008080139128d66c800c05e814006007da8c005e080187107677080620854c73000094804e0800455162470803c08015d7000b188018,
  0x828337000158807e0e0b3c0118080b1e5001af4801407a224012602b38800be08001910180b4804a080826f005d68804619bf0c000c080013300c42c800c7493c40032080d99f000aa883700802a8b0036a88186081e1510012b4800608025070b3b208024084b03d0000a8802c087ef2300004081ec0800ce30087c881c20456140052b454c000140800e1d00612880580cc76800b60800d3f004c3c80d272a118009c080d4c5000160802a080061100565480040816e73000aa4801807e3cc002c080038b01286c8094080185514f49c8020039cf4003c08917a50000348052080026908003d101711900a486531000466959940066080229d01b8288048035d7800140801223157b20810008001613f5e20802a035124000808069b50007cc80ac0800035080005904950d00fc570bf402e2080303b00052880fc084a4ad00003080302e8510009601bd8c00141b8b54001e0f37000066,
  0xc91f800180800c6d0086b880506faee80036194e5400061f3dc0000408008c3305238804a0b4cac0042c8cfe0007c26da08014c0800f47007690821008002b338c53080127cd044003a087f48007a02adb400401934dc00360810c690008288002080160f23c0e480160807d3f000498802a08008f5022cd4802c033bb4001008002ab9c3294801a02c4e800dc1fca70004a049b94006c0800e21040e74842601e47801d42a307000480800a5711d020803a088c8c000c0800f25009b7c801808000ef05e11c80200eb67c001608019970013f8800603165c001e54a530000c403ff800c008006a300a218806c08005d5725c4080bc043e0800be08021af018b1c808c083c26300009481060801fd3002d78801808023a70c80e8801a0bb9cc006601bda8003a8499b400de0813f25002bc880da08738670001cc8036,
  0x8052b10220ac82680e3dfc0042080061101da60802a87c114003013f95c006c08002cfd79e2c80602a02dc0024080346901a9648020080ed650013dc803c0801a2105c164803009b4c6300001481025643d0034003c870004807c260003c080065b27e328801e96cf24003c07d22c00aa08d820003a08011f50321548008080ba2b000e8c80220801a6b00193880080800097275a8880120800fd1002a1480160d0ae800140800851101f30801808012bf002060807e08017f50078dc813608028970c8d4881ec0802875027ae081140800751038e3880660802b69000564801489cb3c00160801d4100f01880ec08000c70d4900802808009fd00f030806e18adfc003601e158001e0801c990011fc81c0086cd9700003c833c0802f0b00c294804a023da00006217994004c6b3d9c003608001d3010a70800e10000430b87ec801e080092b0206188012080580f0009ec800408030c70203ac8042,
  0x16f39803440800727006df0801e0800edb2f401c802e58d298004e080472f00888c80f02af714001a08002dd056bb8801e0806e170011d4809a3470e8001401b01000780806d25000380802a080035b00e86c802808004c7007bfc8054381eac003c23d57c001a0a7698006408001bb0288c0800c0802807000dc8805a05d42c005a4bc540003e01a21c001808000972a31fc8022bf05b00044080079d3719c8805208006bb0cb63480240800b8902eecc853c417c1c014e0446e8005008036f7008c3880120800eb11c3b4480340362940038080d2c700104c800c59f86c001e0802ce103a4f88018091dc800040c4b60003e0a3264005e080539f01a2c88026040f0400460802291004410803e11d8e40022274050005a08003d10114248042abfd6800140802ddf01601081a22026740044080061f00ff64802a08000c70990b0816e,
  0x803d330048088180080223900230881e6080041bb8045c800ac7d508002608007ed10db948016bea55000020800b3f00316481320334180022025f14002a080079d9626108024220e4800a808014e304a9b880380800ce5003c98801c0812475000150801e0800493008a3c801e08016e10010f8801a084388f000044806608016690e148880820800a630034bc80680d93c400c4905664023c037c9c04da080288100583080a817e5a000340e59c8004235972400121674f00024080009d032e68800608006fd1232ac805a080118d0043f8802c08013f3002ed0801e07d4ac005e0800815001ea8811c08b09d5000080802e228cfc0006024498000608009a3002ae480543862d4000e308f48005a01dee4002408002c5043ffc805408188cf0000a4803408004d5008ebc80840805f5d0107dc800c0801ee3076d64801405ff2400f69c6e68024c080141b0129b081cc,
  0x80268104d16c816804a3040006dadc90004a502dfc004008009ef189b0480440a0b7c0030080093523fc74800c0ed88c003608002a502863080100dd4f0001e02e91400020804bb5010b10800c22595800421633ac0118039bac00f2091ac49000020828c08003d70a5d68838c05df5000d80830725000080804079f20000560a95ac005a0800407411a6080480800137014050803c0800097033ab8801c0806377001560805c946088002833da88000e06e8cc00b80805e13000c9c8002080e76b004768802808a5c3b000078800c08032d1000660802444a9180018020a78006205b9dc0004028d94001208006072360e8800c0f43200060080913d0001e080180888f000380806e0300208080e8041df000122a8d0c003e08004091dbab0804c49c308030608014990c9a8c81f208001b700f618811c083a3030001108024,
  0x800a9303dd40800808012730045b0800c0c0358003a0806b2d00f03c80260800557007b2880060807f6100133c80600967bbb00001481b03b76dc075608000d3023f00807008002e346e5a08014102308002a080137b000c2c802e080187704e228800e0253fc000a0a15c8002403ea30002a080037708005570079d5000208019150017a880e40800493039c50801208036ad00977c801c080008302bddc80360850b0d0000488060084b7910003d8803c0ca5f0001a08011d7003ae48058cae7a4003c04a0ac002408030ef01b4bc80540802267007efc801e030e8800480ab76800140316300010080062b002670808c08000e508001b102cb29001c08007b50dda0080846483180032080017f0800269094305002a0d06c000160800de500213c805a080007f030360811c5aba5801a808013070062b8839808013af000e188304080073701d9a0805608007cd005bf48016322a2800666eb104000602a5d00012,
  0x80138b0010d4801e0633180018c7a95800662b070400060806899000a50803e3d07ec006a080005902976081a6080201b00193c801e3850b8000a0eb794004e08018f5029e98800e0aea54013608000c50343208008080462500f73082bc21f408002c0800cfb075200823a17235402040810cb7002224803c040c5400040a634fb00000c800806ed640058102084002c080052900ab44808a08005ab6fc568800a094634500000c801408003a107310c802803b03400380801e2505013480040d9e3c00300800623106e5480300825ca3000a74802a0800db7013ec080980801093001bb0801008003d735b7708510583470036608049e50034d4809209cfe0000c48a318003008002a52230a8804608000c108005c9022b3d003e09940b300002080281596f0007408033d300b078800608006a149f27c805e08016e5030c60801808041bf00c93080021032ec0022081fcaf000b588054,
  0x6d7b1c026a52f3580060d8db38006a080044909d92c803206275000300801c55125d5081ce08002ab528104801c0a459f300000c80a22140f800780a3098001255cf740018c56d6c0012d7cfd0000e538ccc0022020f1000380800b57069560807e044d0403d80802141012d1c8082080043f1cbe1080240c118800c6312d2c006e067b4000400800089080011b4569c100240876c210000a88060237b8800440291500058020d00000c0930780056395dac0006025d30005808009253d3680811a45e81401280803f7d014e2481180aaba40018a14e940008080008906259c802a0806109000cb8808808023f9008d18816a080094d269a74804c2724cc00ec0800e750015dc808808015170021848488080dd3500026c8016080a0750067f88014083990000608012970015ec80160831679000708802cd5056000d6,
  0x2ec3d000244800f8008208005fb354e04806e06ae28003c080adcb001bd0813e12d13c020a080007108001611c4bc100580de870003c08115a90001f8809008001b707ad1880d83e08380014036e60002e022c5c001a7e3d30019c03a69800ce85d32c001608000df04f290800e1c2904004608312bb0000a880420473c4004e09361800780f61c8023c01df6000c0080138b007be080340800fb3002f288012026514007e865fc8000c08012970021c080500bcf2000640225d8000803fc580016080007f080024102ae7d00ea082ee070000a88122080048100b60c802e0801b41054b2880480800043049ed8801e0800dc700a1dc804e080868700c6c0803e089431b00007480b405b15c01244ac13c020c0816bd300023c803408000ad029b44801801d01c00120d68c000c017e14000628abfb4001217d478001e,
  0x98864004e08014bd07f5c88442080118100adf480ec2cc0b4011408006d900ed1c805e08005bf4764d8803c080b7ef00b7f0801e08013c3006c54803809dfb310000148022038a000014080267b000b488172b2d6ac00260807939000778802408e5153000020804c03625800300800595014a48806c0801b250cbd90807a0e493400060875c2b0001108048082677700050080e808bd7790000308006080024b0066fc80680803745001e44811848192c051661e6480014080340f00e6b08004080023300bfe8800e0b4db4004e0803e330032508048a17080001208017950d69fc80a0080754d0069b481ec080015b0b3184813e08026c3001608800e084742f00004c804e080017f6e7010801e59dca40058081169f000dd480180800bf505eeb4803265ff50005a0807bb3000aac802e08007e10acf80801805caf0001a0802da90045c4801808004ff080089f003e3d001008062950007bc80260802135011d80812637d7f400a2,
  0x8001f30800335007b6500280828169000954815804805c0046084951f0001988032080263f000afc80160817c030003488014023960005a08002a10157ac80660801aab0113e081e60ba8fc000608017b900356882f20800025080008908a9b50230080009708004190859650004080123105b38c802408017b300ed3c80367cffc8000c08000ad0800827016fb100124033740012529d8800aa08050c90004c4818420463c000c0800ce5009204800208f9799000010801c080009d1d67a8802caf63a0006c4c36880226066d2c005654005001aa080187f09ddd480e418e89c00e40d558400f402ed7c01ee3b0048003c08039cd007550802e0346a4006c080169f0050348014080064d009bec8084194c7400ee01ffb0001e0802b99004e54806c3dd574001e0800a7fc7ea20801e08c455f00003c802632a77800880801bf7005388801408257db0005208102080654d0022cc812a08008290044e88122,
  0x800eb7005e44858412104c03b87a5a04000c08002a578f2dc80a40836f6d0002cc80101c722c003c0ff36c002c4ee6b400180800b5d001c1c8006080115f00194880a0080022303c678806808062ad000c98801e0808db500554c800c081d587000c348028a2884400320802069003a60800403ab18000e16249400101f22f400aa080100f010d18800c0800035080011905c1710082080179b1a69f4805414e8cc01d406c564000202ec5800dc0803ba7052c20828808117910003f08114c8e1580144099f60024c08006fd05b518806e410104006c08021590e1434801608001012128988002020c84001e02ce58009c0822db3000e908034098f58000c039ab000203a6e50006c080010f0800119210839002a526ba40012480f20004e543db4007808011c5002bac8022080434f023610801a08005290db9d481540800133080085d00da35000e080cbe90003b8805a,
  0x639f0c0032088388001c06aad0001a0b813b3000004800408006830d7e2c800e2a8a08005a0802b3f001c6c80660801543021e6880e2ae0aec003c08001cd1670c4802a0800119015078805008011a10138e880a2189104004c100000d08000e953a80500480800f4d148adc803e08011fb007060803008000c7b61a00803a081dfcb0001a4800208060e900044880a608000e508b1ac803c06927c0050080f341002434806608020b100e998803408000b316dc70808c15d0e8000a0800d8d001c1480c60f8e0803325561a403d6a584a8000c080b0b10005d0803e080071f016214803c10000472455248036080503f0009d08090301210011808030c7003ea0803c08000bf04d5388008080022d15a8388052080a21300366c803e0808c27000d78801e447fec00120576880082c7ac4c00120800107039f3080540803cb50030a8806c08003e57ab95080260da6ec003a11bd7000240279780036,
  0x83365b000858801a59848c00420889a0000c8d0758001e0800565013f04804e9e2cd0000c08009550028d88238081c4bf0008e881400802ec3003bd883400804e3d0005b880420804bbb0007a480321b2e00000a080da5d0004d480244c8d8c004e0846b350000d881aa4b642c005608030910008a8803004a108001e1bc694002a029d9800ea0807c6900545c800a0805eaf006330807e081b181000b9480088545ac0010080009d03f84c8018080a039002c1c803e03858801120803901000f54802017cec400ee082f76d0004c88090080735b000558808a07cbb4004e080300d002838802c0805d190004d0803a080e80700056480260dd230006613649c002a09d639f00001080700802e5b00e4f0807e081e0c5000a8c86380805b3d000b3c801e0801387009958800a0beeb400f8080230b00b9148036080fd55002758805a0820d4700011c80b204500000080859300082,
  0x3dff0012008006b90f8b90801608005810b76e48036153438001e080311901c074805a08003df00ec88801a01fb8c000a5196c0000e08011a701a774800408016130025d480127fee280048097a5800260803f41008764834c19518c004e08009490373c880d808019c723ec3883849f651000a208022f70128f4815c0801b410c3354800208027e3001810802808080ad0032a0800e080546d00046c80220800dcd0f360080020801813006d9c800c08eb44000a08008bf1bab90808a0803a4b00fce4806608003a98323508074162ff80018083eba3000128801c080056500b220800e08057d100b6848012ac17e0009632fc74002e080048bb83a28801a08028c1021bcc82620801b3b0a94a080140812ed70006f8809c08003b90d4f8080ae3f02cc006406c42c0132080006d024888829408003cb007cb0806608191dd00057c80620f53c0001e03ac64003009a69400400851e450000e48006,
  0x1ec148000a12bed40018080045d00336c80960210d80036268f1400020d40a80022081aeb500042c800802d724003408003fbb27c04804208021d705f988800808041f3001528807c080235900ce70804208023d507b30c800608007790dcda0806c37927801280800b2d1083e881860b7eb40010080167500315c804e0637b0001e080083303d17c800c083dbd100023480383b9d2c000c0a2c7c004665a6d801820804bdd005e1c80fa067d700020080018d05753080540318b8008808001d301a8388054135090001a02ad3c00340812337001044801208000a30e5470803008003d1080043f013b3100060a53ee900000c808a0252f000200835779000310803007a5f002680802cff000d80800e7dc48c00ca080109101209080a80809ac700858081c4080a63d000628815c08037d500bec080066e60d4003c02871400640831b6100014480320688f00060,
  0x482b8003c0c039000025304940036079a6000dc080033d0800481008629003223822c024c049ce402ec3dd40c002a08008bd001ec08006080019103318c800cbddc7400805129fc00a00f1bb400f608000650470d0800e08006f104776480961fa48802d604067c002203b5680002086ffcd0000648004dbf9e40038246ecc005402242c00220661500036080005308002090683dd00b412432c00063216f0001e082c9db00075c807408034af05506c809a0804133002268829a234b1c00240801d9f01e4ec800812da0c003601de6000460800a1f170ae4802a080a175002ac0802c061ef800424ceb3c004e330c08001208004b1008084801808024cd001bdc8004026d2400ce0ddff001c265515400a6080003d03cf008048afde50012e081ab8d000184828810f54c027c250894011a,
  0x1a0c400d208038d5000ed0802a04346401500908fcd00003c804a7c08680040075ca8000e1bd2040084082930f0000ac811e2a1818004a04a2b40024080082100c224802809fc5401ce02a9c0016a063964001805db2c0006080028708002cf02621102e808006bb9e7ce0802e081573d000684806808021b3001e5c8090a4449c00ba080f65b000ca0800c028e88003a08004ff0ce9c48054080f961000354800c2817cc005008004c100b4f480463b87580008d7f5e8008802db2800980804de1022ee8804608000611406f4c1440bd7ec0198c76ac40092080539901f7f0804c08008c300385880a804c3c801b008003d101c2d881e621eae40014ce4c94003c0afba4005e0226800050080294701f0a08012080033b0175dc801608145e7002d30800e0801ead00eb248048080024101b184804817c9e4001216cab00094,
  0x9063740060c04504062a0801fff013208803484bf70004e08173210000cc8006137d48003c082a31d000bd0805008172070014b080640800abd095778801a080007106ffa4802a08089390009e0801c2768e800c6093f3eb00000c802408009eb012fb480b407a46c001801acdc00ce05bc60005408023f9024418801651bf1c001e081045d000ff0801808071e1004020803619758c000e080602300711880107b23b80018525fd8001408001c922d920807607632c001e080004908007f703fa99004808011591e1128800c080062f01f9b080302984d0000601e2c4004207d6a000080800133af7230803a0203dc001e080406d0005a08018086b8bb0001508018080073700dbc0804202badc00da08db749000038825608005f300a35c80200801583010bdc803004b76c005808128cb0004a4804a0d9f18009c080c013002240804008052c3001140808c83bac8000a,
  0x650fc006a0805c770010e080c009daa000b608e286700001c806c05d2a401ba080114500b4a8816408014bd00122080760806c350079d48032080052903b270804608012d1003b04807808002e3080052f0062dd002408007db01403480061e6cc0000e364e04001008018eb021cb4808608019ed0029c8803c1037800096089752300001c8072475550007e0202f4002e080211300778880080818b290002d880640818307000240808602e3fc01fe080055103ce08801cbf7c0003ec08002f50faa48821a08022db03dd048050c9ac6400640b6d24006c0dca64014a085918f0001e080180800b47039e10801a0803daf00e9848070080188500b76c800c01b2f400081eec24000608003590059c8800c08038c9039cb0809630a62400360814b79000e6880b408055d9001390806408006a30036a88014032c200004080cfa9000888800c080015b0800281016081400e124424001e0806cc700d85881fe,
  0xdaea8800304df1a8002a0249e402307b22fc003c09ed5c002e08000df1c1c4080260458fc002e08009710017b88030080463d02d79881be14fb8404f8081260500058c80121444780052847ca4000208068bd00340080c61b65840022080563f014490803008cf9a1000030800c49b5280006082794700099c80689ff05c00a6080420700ba90804a085639b0001dc80065d589000162779ec00d4020c0c00407b7f4400b608006ad003c5080460802dd302b50c804e166c98002c0801855149630804c0802875015d68801e0802d3b001164801a0814b490004b8804008019b10020b8813208004256ecb8c8212080bbf7000560802e08010fd0042548018720924001a9fc5e000d00890b990000c080320813d2d0037cc802808009a9001d04801e080008b0250b0815e0800c9503f48480a20804bf7000af0804808002d708008530073c100d204477c015ac4a7d8001a,
  0x809b35000414806c08019ed000bf4801408ae44000c2afc7c000a47c4d8003c991fe000242699580042a527cc0086099008000a01ef9c00200e74b4010208358d900017082f20800409003e7c806e0662900028187f20007a091d8c00040800b93002ba4800e6ee0580012080139f187e14803a0801e7100ae30802a0c36cc006c04161c00e0080020b025ffc80965be60800c6082548d00008c82ce08004cdda493080ce084de8d00016c801c0848f6500024c803808007270472b4805e0800251053490803c090e88000208002cf04ae7c80240765ac00480f42ec004c080184300e1e4800c080028d0d3b6c8012bc9898000e212e7c006a72eb0800064045ec0008076c9c0042080074f0029a88004080025701125080500a0db69000010807604a9ac003601a208002604a974004e08207cd0009b080f4,
  0x937cc0004083b58100063c80720800b510033a880aa0cc10690000048166135a380012a163c400660803551004e488096d22634002001a5c4002a0b55880018080033b2987a8806008007c3160d4880040d1c7000b0460bb0017201e5ac00260801da71b1040803ad811340054080055d00360c801a26cd70001c080539500c438804801d088000e0801fe7000fbc804208015b500e2b8801608017c92381dc803e0891a39000020809008007eb47c6c08186085d39d00021481b00803bd7054cf480f00801cf300701c8004381ec4006c08040f700039c810a08002a5149e0082dc0805e2b009cb8801608006474bba0c803c546eac00e408b1fa100003c8036157650000810d8a0001e026234002e49eac80024080009d1ff080806012cb40001e01d664000c08002a500c0fc800253b168006421756000bc0804f9100038883340b1840001e,
  0x801e49081240800211bf1c000a08107fb000c18801e080b50d0006b48012080006b0324d880020880de300005c801e818ee8003c080085d00f830800648ea64000c08015170d9f6c801cbb566c00ae35b188006c0fd20000320800c311496b480460c7fb000ea080e2d90005ac803209b6f8003a08060d90004d4807e55528801da0eb92c04440801183001d3480620808e630006c8800a0804c7f001a648024080092b004ecc805a095748000e08348d1000044801e0801003006d008024087d18008208048970009cc805c080158f00f3ac80300840bf70000f4801e02d16000a0080033701146080d80800f4301dbb0809208045ad046a8c803a0800d1305d498801408015cd00155080340804e5300340880a4080008b0eea0082e0080007f276b4081f40e0678010608001fd075f2482d60803c6b016ce08014081027d0007b8802404a750003003e810002e080771d003504803206d9d00006,
  0xa94f4002401d82c002c4d35f4006608013930f19608042098044004e5bf100009a08f844013808000e50930fc802c080055707dd94802456dc640058080127301992c8006057c00000c08002ef1a3f88805a0533f4002c0800359080066500791d009032ff44016c09834a300000c807e08006fd1ac9e880a4812de002260325a4001a082483b0000e083300aed40012608314650008448010141a74008a080009d965940801e0801a2d002c34800c58dba4000608001fd0ecd60807a0991640012303478002208001a3015c9c80360805d5b0050b880b4962af0003e08000b506e62c804008491ed00033c8038080980b0058348012080095f0030a0801e80953c0132080024115d78080d008044c90335a083ae05e6ec010a0804f63000cd083780800f67051380800408002413149b8806c101b20000e0800b03002a04801e5fa7d8004c08006170091508078,
  0x7df6ec009608004a303d660807808178ed000110801018a0b0013e080011901608c804ad4fb40007e080026901661c800a6cb610000208011fb0096dc806408038e30003fc802608032c907ab2880042bf65000500803209028790801c10aa1800080802c35002b288010080062b08206880780b974800265ff3a4000a0fd8d8004406a310007008187f7000210803c02716802ae986fcc00ba080276d002638800a080128f002d9c8030080d493001f7480ba08010f100432080ba0804d650014ac801806e3f4018c08003fb01896c8026174da8002a068e6c00a00800ae5034b6c806e760dd8000a080385300b48480680adc9c0192637360006408000fbdc85e8803e080062b87d5c4804c4c790400e00823dc001c03ca8c0054081f4ed0004d480b40801693141ad484a62f3fb0000608002dd0f869c80123e7bc0004033f240005a,
  0x4f4a4c00040803a5b002f34805c0804ed7001d2480185b3aa4005805604c006c081663f001a048084081348100017480320800509739dd8802408103390017308042080055d018a0480060800083282620c09a0229440042080a3db000528800e08000ef027514805a71997800760ba81c002463132c048c60d8b402d2328918004608001016605c480300800abd014c048006080089b33cd50803c08075a1003948801a0800047080041903ba15003608057a90018588036080767300082c80300f986c0012080f8c9000ef8800c0800a811e84d0802a080018d00b0148006041dd000180802add051b0080700f882000140800067049268802408003cb485e90800c080c803003328810c69f78000b41d93b8008008069b30009588040080470f03a338808aa35f8400a80800eef007d94800257521000360801813000cf4825e08005b30031d8803601ee0c006008006d900ccec802208009550835c882c6,
  0x9d5e4800420810f570001048054a3b41c002e180000d18d800807a5d9dac017a07a2d8000c11fc000034080017f0800209027379009e0460ac004667815000300802d650015908066035ba4004e037938002c3576b0006a0800e9b0ab32480c008268c100008481160800dfd02585085a00800a2125819080120c4f4c00040804f7b006204801411252c000a08017cb0068b8808c08002f908004bd00d151000c10590800220886345000024800c1eec040066080013d1be370805a080cbe90020dc801208046f900fca8802c0804787002c00800a08000f1015804806e0806a3d0179f080040809e17001c38808408015490e6a00814a08002ddb6c4fc80440858cab000034807808025e10007dc87662ab62800140802f0900a700801c85db08001e0bc994002a0212580032880b340016080d4ab0030788024080017b0c8fa08030080038f05790080600807b5500c9c0801a55a4ec0018,
  0x803143000618801e2c55240008764d7c006608006df008b10802808003973465c0811608018d70046cc80060742a8001e080bb090024c4805e080a7d1000f30802c08007f70021388016080048b01305c8090080139d0013bc8054266d9c006c083354700012c8002773678006689636c001e060820001c0803ae50182e880f60275040108080107900200482b2b395f8002a22b1d400900adbd4012c080018d271af480de08008f500294080203e3f80003408005f300f19882b208032e9062b44809649aa78006887f448003608007eb01e904800c1d0794000408003e500abe4801a188c08000605201c002a08461a5000458806605d58c0018085ec0d00002c80161000029080004734bb11001e080030500963c8008269584004808100e100044c815c080782b0002d4800a08019ed001668803e0803eef0009ec800c0800e2f028d9c801c080e84f00704480c808000d35818948072,
  0x22dda00064080e695000e88808a080819b0001ec800e0810be50003088046080b80f0001d48012034788003e080393d067d24807e0800e3b00a58081e00800161080030503acc1038e0349d4014076de6c01a808000df5ad044828a08003d701c3c080641bcf78000c01cfe00008094e93f000010800c01a99800100b08380002080073701384c800a1e88800012084c8fd0000b4806c08008054d7954800c080011536d38c802c08009430280ac801c4cb7a400d418ee04006a0800425915d20800ea241a400a608a5b7b00007880120800f4f07c0d4800e09327bd000038801c08001913fc780802008019ab006bc0803008000c79376a080c617e53400b81756d4002080ce3c0076080149f1a6b68807803fbb802f097f4f804d40ec5400070082701d000120800c3a7e680042032fdc00543cdbfc000e08092e7000400807012c960002c07c2080010,
  0x801ea10f2d70818a041ebc00b60f6b300028080024b06aa40828e0dc8b400f02aaa64001a08002416ecad08018080017b08e360803008010f3055e80800c081c6130014088024117ce0004617a08400540808f8300069c802603bfe0002e081b2a50007d4801408026c30044a480f6542a10029a080030501113480040a0c62900000c806c083ee0300023480b443c464001e22aaa8009202800c060a07df4000380406f0001c0f6258003c05bb60000c2483580008080244d03f298801608015410056f4801e080acf1000a50801e0802fed072a74800202b37000781bea20001c08001c1173ce88002080071300bda480341daa14001a2c2e2800ac0800313029c1081c203257400ce0266500024080341b060758800608071ad005e4c803608f9900058022f20001208010a3001a04804e0800607086460800c4813680014,
  0x80037316845880401aa168000808001df08001e703a2c9000a202b3c00c00802867024ad4814adbb9d0007408015c106b6a8800658fb1c0006080146f001630802a0800641014bc4802808077c500207c8056679fa00010b7b280003808dc729000050800c0805e27004b9880c02b2c38002408000530a07308058080006503be80802a080008b058c8c809e57c670002a0800f250436fc808208075890038b8803208031f7003cdc80228d53d0001a080fceb000b2c805e02eb00012008025d90e004085520823c6f0001ec801808006bb0043a4806608073570014a081d41873980060080299b00da88808c036be00004376b18000c08001c90b65808008080f2bd000890801ed5f2440108088772d0000a480480c5f54001e0bf8e8001808003b3008de8802a08f80400580801b9d00fda48002099ca000040800a3d001c688008080083f030e78800c080010f155870809c08000670318f88054,
  0xc0d2a8000808062db003f08800cc44f00010808003b373d0f0805a080f21b00031480064024f000be8792f4011008016131198548024080300d000f2c8052080006d07bc78802c0803f0002431f53800360edc8c00a01ff5fc002417bd1c001408dab4f000064807808024d902cbb4809411db94002a0800b8903b8808008080264b012ad0800c5b2f98004e56f7dc00365bdff0008e08004cf054a44866c6e778c001e0807bc70002a080200809da9003ca0807c0800ce30093d8809e08175810000f4802e03585000c8080dac3000c40800a082349b00009c802408026b3004f8c80540849f9700045c801a085628d0000e880361ef2cc00040825a2f000ef4801a0800eef0f27a08024082d77300027880300807807000ec8801cd69200004408039230363c8803c0801d9909eb0080ca067f5c004e0800259007110805c080003d0b7cc8823e08187b7000e7c84d60801cb700b0308024,
  0x8007cd0ea4808026080202702867c8054084be5300004c80126cb9f8005a31da4c004c080963b000264813828e3e402e208021b504f578814608017f301bd2482f8631aac0044b4f13c009671af2800100878f49000108800e0800139028e8c80161c3230000808000670e6d408070080a3f10047a080300806ceb014400805c0bc67800c4080023308004490102c1002610c74400221c35f0003208006d30067cc80124b58e80078080006d54b0c8803c081984f0006408046b51f1c000c534d2c005a08009778a93d8801a63de5c0006477d58001008030010028c880621e258403160802bf300f138805c080013702f120806408014750a930881bc0801e2b0049e0821c0800593016ab881a008000832052388046040b3c0018acf86c008608043f100aea0804c080047f011298803c080906d000bd080120801a6b099d1480300800371004614808602c6c0003008008c3d09720801c,
  0x258494002808001eb080033d0176f5001a08e0e8005211457c008057e044004204229002f208002e701346484bc926724000c080074f002d6c801a05f2b8001e03b69c003408082d500729c8030080a24d002b8c80320df7c0002408035e70004b8801c278ac000747adbf8013c0801da50202208018080008908000e90dd91100183edd80003817a910004808003a9079180800c37dee8008e0982def00000c81b20800dfd0b0d588022222bc4003e073328002e6a9f14000e0801bc5042f70808a4ecf4400760800b8d0825f08044bc4bc805ec158af0003825fee0000a0800fd13657548026028480002208001510800511025fa5004e0800ceb01932081020808a49000204804206a848001e298ddc00540b11ec005c082d98b00097480120f48c80046080017f02dcb4802c11faa400160801ab10172388054080018d05c2e08090,
  0x10a614035a0916e07000028811212dd9401a0080121d0010f48052080063d58e540801e07c374001a39a750000602d3040046084010b0001388060080003b3d795880c008000430b10d88014080002f05ae90800a0a5e3400201c2a04004c127e9c0168080006708001398e1fad004a01c8800030081cc13000da080460800a5719b3fc801e08008bf072c78810a08005fb0077a480343b11a400260811659000610804c0c26b800120e08140038b858d4023a08049d3015d3082e614b554000808000b3033e2c800a081c69300030080360800ce505af24800808018350472ac801c71aabc003e0801c2b005230822808023030e4680819ccad17800121b9e94002608005cb004cb8803c0806467001ae0804660345c001208007eb07dd30802c08089cf004228806a04dc34008c153014002a235b68007608011c301bc848024080143300c35481040998e40030,
  0x83cb800380800ddb001a6882be080099b0de41c800c0826fb30008248060080cb090002e48012041a70002e08092ab00018c805009bfa0100001c80b8080089b008ab480200800a3d011d648022080094f00b580802c0800d4f025258802a080721900445c80044f96a40042156af800481aa528001212cb7c000c77790c001e080501b0027c0801a087404700012480ca08033a1012318815814607802560800b6500863480c0044bd403480e5e3c010a0801a23000c5880a811df88006a0a6adc0018080005908004fd099bf500540801dd70b1d2c801a08011a7002c48800638ca7c001e080023300bf80808a08082f90004648010080c03700267c804a080b37d000f6880424254ac00460807e61001188801a01e754001c0a785c001e080009d0fb70080600805da3007d40803861217000dc08000ef0fffa8801a080191b018c0480d2080004903df40802208090c10084848032080089b3e26a8804e,
  0x80009d080010702e05100020b543c001e08026ef0032f0808a17e04c00240cf2fc00be08003cb013248817a0800dcd29450480b0080545f026ecc807209d100023a2cb79c00fc09fff4004c08002650399cc804e080d6d9000660812c080019100b3b8814c08c80bd00005080fc2be368011a08005650091cc801c080014b01413c80060800223080023b034e01000c08068bd01b73880140801aad01cac080180800185014090c01202366c004e0810ab7003070800a022c2c012c03096c0036080046901276880780a5a68003008059750075d880060dcefc007802b3bc00140aae04001008000fb045cfc800608029e307f4b880140a44700034083040f0001388060acc068005a09f0fc00027881b0000406a8a8001829701800cc0802467028f8080785bbc9001be0b014c01b4085471f00005480428239f80068080dd8700071882760ce41c000a,
  0x11bc2c015608006b90dfec0804e0818449000174803294b2c00010270120006038e0200008305d100294080051b292f8882fa2b72cc002824978c001a080357700221080640801df90126d8800823bfe80036085fc4001c08004931284b480305c0cac007e080146b043e788024080001308001337f4131001ed144bc00a2044eb0002a0833f830001d48030261ffc00b0081bcad000ca480aeddb5e001de081c97f000834802c1e84a400d005b32c00260801fb5185ce0800408001b706e5f88038051b08005208036cd00b40c80440829ec10000648004040944008a780420002008123eb0006a080100800293005a008084be1e68004208006d95d95dc810a080071f00202081302a900000a40803611001628801c027d8000540802d1f000ee880120831ddb00072c8044080153701b4f4807004d94c003e08064c900025080280835f2d0001808018,
  0x801525002928800c08015b5079590802a080e00500075c801e08017330009c0801a88d31400060800cb9008d80812c080025f080028d01df6900880802e33004308810208011a100f15c82f408003f5291dbc805008030df000e8c803c0809d15000a4c80b801bedc00240841c650000548218926d64000c08000d3080017f04bafd004e4e4be8000a0803a1f0344048078080a09d00a5b480bc08623c002a08124b10005c880460802e0303f1ec80a203fb280062080119b0d98dc80462035c8002601bd1c0222308f0800f608029a7031f9c80160284a0001204ecb40012080109100484881800803fe903529880da08024c500079482100801105489a94803601e808002e0805b9700d014800c08022210a341c801e082a815000078801806be98000e7936ac00480800a81017e948028080045d00bff480c208002e301b848825e08113bd0003ac8012080158f272ca880a00801bc500d308800c01a040001e1ca46c000c,
  0x80071f01422c802408006bb063ccc805a080065b6fc9308002080083f0042ac81c008000df2c9e4481ca2ebd880078d5429804bc08cd781000050801c080026b08ab588024080b6ed002910800608032d1004ac480300800ae7005484805454233400200d66c400421b0e18003c09e980005e0ca85401260800959013fc88002080ae4900745480280803bb7017ebc806c0801c8b007104804216c068002c0671f0004c0804b8501987880260831e4f00018480420800d8b011228800c08011270081108048460ea00028080002b0800059292a11002a3dcd3400600811b0d0012fc812c513b640026080427d01b548800c0a12c00138229cd0008802acc000cc119aa80332080380b00763481f2080445300916081320802b7b000e448028194604006e08ccc9d0000708042c63a540040097df40006100003535fac080141e845800187b81c8001e0802f750040348022,
  0x26db800540854e00004081bb590001f880180800de500172880020800dd54537cc80b402efc4003c0987e0700001c801e100003545f47880123a80c4001c173d2400440614b400520e1780016a083a6210001dc80060800737006fa080520802681001dc480780800ce500308480020f2f6802085c22780140674888001c0290400090027a20000e4338940034616b2400260800bcb0040d08016080563f0017ac804435ed84001601bb700014096f28004e0bcd1400240800c314400548064081802b00143482600801d5d0a5ebc80c6082d9af000af0823a0801f0f002b84807808013192e895c808ea8783000740804847001858802e0800443010f5c800608000b508000c10b92810026a8006400160236b800728c0bd40030480924001a08a95b90000b08036088a84000a0871d43000090803c08003a9006ee8803803deb8002e,
  0x8000d308000ef017c1d0092,
]

theorem S0 : RSFrame.seg 52999620000000 52999620998170 0x410400000110500114000114100000414410114510104144140045110155550014555554545515045545515555554415554555555505145155411505545545554155145155155154551555515555555555545555145555555555555555554545555555555555555555554555554555555555555555555545155555155555555555555554555555515155545555555555555555555555555555555555155555555555555555555555555555545555555555555555555555555555555555555555555555555555545555545155555555555555555555555555555155555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999619991808 0x0 D0 7646 = true := by decide +kernel

theorem F : RSFrame.finOK 52999620000000 52999621000000 52999620998170 0x410400000110500114000114100000414410114510104144140045110155550014555554545515045545515555554415554555555505145155411505545545554155145155155154551555515555555555545555145555555555555555554545555555555555555555554555554555555555555555555545155555155555555555555554555555515155545555555555555555555555555555555555155555555555555555555555555555545555555555555555555555555555555555555555555555555555545555545155555555555555555555555555555155555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999620 * 1000000 ≤ n → n < 52999621 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999620000000 52999619991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999620 <= b) (hhi : b < 52999621) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999620 52999621 RSData.cov b hb hlo hhi
