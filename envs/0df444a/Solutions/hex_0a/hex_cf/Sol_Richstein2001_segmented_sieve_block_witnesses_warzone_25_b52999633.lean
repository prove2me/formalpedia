-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999633
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:30:54.363812+00:00
-- url     : https://prove2.me/submissions/1a7d4567-4111-40c6-a75d-ea18f7f86e2c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999633. Every even n in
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
  0xb5af402161c8f0000120803a4b01e1448026080155f0cfe9080160800301011784800c490e3c0008080594b00ebc4800624a490001e080023b033dfc809a900540001208134d700012c80140800377022a74804e080510b00a79880040800bb915bbb080920805ed9001bd480a2080049d00c5f880546b974000540805b2b001e68807c082cccf0000608116080026b00cb0c8168080039702c7f483fc08005510049ac817a0800e711ec3988024084aecd000170801e08034190004b48004080120d00581480fc080c767001dc4803005c6f40048080010f091f14803c080dd7d001a7c800e080023b0150d0803c0805b250003f880960800ae5035bfc80b80f870c001e0808f8d0098a080140305a800060803f91007ab480181514740022080230b024738800606f204003208016f90067a8804c08099850012308032080a91b00ce8c801c05361c002408000c7080083301d19d000601f8c000240802327019a2880120a85c4162e,
  0x8000d30160c88012080c7c1005b2c803e1d1c88001c08042830004b0801208003d714e20c800608000a30445808072080446500270c802c0808995000ee4804e081997f0002f8805808000bf08003ad019789003c0800269239280801a08d4fc00100800329165a4480480822e130003b480665a12f0018e08025e10040048214483ffc0326074540004e1c5194002a443d10001c0800a7b0639d88018088f7d90000a8801e03a3140078a2f9840066081cc3100093080120800b89202ddc81e85d7834000a080004708df18801e08004bd020814800206ca780046158994001a098278002211154c005a10479000140be058001e04c22c00b276d9280044363820007c0809b17000fa881520ea934049608f00650000188044242ef0001c0801549074568802042149800fa081fa110007148008024fa400820800481181d70803025257000a2,
  0x76a6d000380ff920003613190c00900802327024c74800c041704011e0806179003840806208047e10082c4800a080a0d90094388050036188011204e5dc0012065b80004808000a70184508050095d813000010800c0806803000278801c0800257025e00801e68ccdc0102080004f0acbc082ee14dad40260038a9402460804a4500e998805a080210d02150c80703c41ac0008080481903e9a4801c0800443008ed4802a0800b3f10a4788020042178003c0800281439c30802e0807907000bc4803208000ad02edf08046082e3df00006c803e0801697004ee88004319920006008045ef03a020802c02b7680082c5cc4c001a080006710ecd080d208003a9155af48052080096b1b5448804408008e13abec080a2080887b0003ec83ae08012b31dd860831283c3a4000c087036300004c806444f40c004e0807aa50052808030bc7060000228f42400360904d370000108094,
  0xa2f400060080076d074900801c0800a81005cb8801e3d1c64002408001f7011a848062354e80001224e5dc000a91b1f800d40805a9d01b8e080520815cf10027b4832a0804a1d020e98815cc033300008080082170a8a0803008004272b2080802e08002f5008d6c802c05a6bc0046042240034448de0800300368d80010085e25f000228807e0805f57002f7c81f808005ad193c44801a0800aed3ff5f880b2041e4400020ac5b000581bb400000808012c1006b30806c0896780016080201d00c8dc802c080033b0800641007305004edc86c8003a080109149625480082b729c0016080da9f0006188014538ea0004e3bffd40016080b2bd000708802c0800907a918008036066c6400d808163810007cc859a0a03f000340800427014a788054080095f4328a08042a37b2c000e0801fd3020b0080429c6cc400283adcac0048080184302979c8006,
  0x267000002006244002c208098cf00d17c86d82ffc4c007208016db03a128800e08514e70000748046076b000006038574003229f390002408001af009c6880340800199065760800808033d3013e70800c08006790454188046080245f05cb2c801a0808f3f000d58800608011a1079c3c806008069290020e480222382d8002c08000c1bd9910800c08001b1b7b5d8801614c04c009c08002a103ab84802008413590002e4800408001192cd8c4804491775c006a08005bf0ed930802008023ad00efb081d4346a080480d1fc68024c08236150004308004080024b006a38806c081fd990000f080447e4c18005e08320b3000054803c1b020400300800a3d00b694801270bc90005a125c340018080a2bb002214802a061278001e06c5f4001e080d32b000de0800805f2f0003a08015110b32a48020080efc50002cc802e589b00003208008cb20ac8c80220802203023478814c,
  0x27ee80005a080011b048e04819e08018d703d17082b808019a30983a080cc080089b055ea88222080103f02eeb4802008006ad1244fc801e080a27d0009588048041ff8000a0612fc005a0aabb0003c084baa9000048807e0801d3f00e1b480088bbb0c0034080082702fe2c800e08036310460a88012286f3c002a080451100b0b0801880fcc0008411db68005a3eee14003c08016eb157804804e31e0d0001e0bf44c002a0800b51005d20821a09b55c700000c8348080166d008754800e0312800006080e8010006d4806a86946000ec080087109440880dc8da3b0016a080397902381c80a203d378015a080277f04223480a8080158312ef64800e0802e390118a8803c080028db047a0801c08000c70225d88008979228002e0808ee7003aec800e8e15a00010080018505e680803808003fd0c2dd08018080199906b5a081480811a95000210803c079278005a081732d000d2c8012,
  0x8095b7001464802a080006703b1c080600543000006029d84006c08976c900006c801208004bd003c78801e0805989000294802c1aae24002802dc2401202a3204002008002ab08002e701d30d009006a04c005408000fb02be1481aa6a72a80022080082900f3548084080131938721c81160800b29018e00802a0802c2300295c800a080817d001488802c08000a7135a4080280c5910000c229548002a0800a9f00e6f48020080156b001cc480360b72f89000008802e120ec4007e080014b025f808012080052f5d179480e6b6d3b00358080142f0325e082e401eda800d80802615000f2880de08008db66b36c80e407dcbc00160801b3101f3688002080214108dd54801c8da4ac00420800e570220c8805a178b0c001808017f300357c810a0800d69012d008036081a79700010c8046121758001a080384b000b8c804c0804fff000abc80ba08003b3080058f00d45900540800a670016e080c20800337014a1c808e,
  0xa1e5cc00260306b00012149fa4002e0802c59003b708050047650001e8e2214003a0751e0002633d4d400460813eef0016f8801e082fd9d0008ac80126dc8a8002a080860f0013ec80180800c9547f8d48588853824040a0805597000a40801805425000360803899045c44804e08004690c63b880220342cc00180801ad5000da4802a41e740003002c5e00068080bdcd000610802a03f094002208001070123a88018d4575800620801c270f9e5c8016080041904f1e880020629fc001e08087590007d88024080028d01b4908126080085312958c80109d18a4007a080710500cd7081ba227d5400180810805000f6c801a081ec9b0003c8800673dee4003a080242900f6488270081e4eb0000a882300f65a80006081bc5f000554800692704000d873811000c608058f100c43c82d60838053000088803a0d93a4005065eedc0058,
  0x1afe0003608a371700001c80060278a8007c08002e35ac450802c08033cb000928802a08000c7080017501b5e501ae0802c390192a883a40800737024da08304072f48000608032ad0170ac805a0800b5701b918805a0595ec005c080a0f100028c80580800161084c9c806603ec7000440801387003ea88018031af800468a411c003c01d2d40012080059502295080080cfd00000c0802069007ee880ee08014a123b11c800e02225000040288d80020863378005a0802209055744808a229ba000404d376000380fe23000245c7f58002e080091d0158c4807a08078530005d8817a033cd4001c0b090406aa08003971f1998801e088bf4f0000448022027f18005408001670b82f0801e0800277005ebc801a048d40001e080095f01b2d4800a279ff00018076bc001381ba290005404de9800180804541008d78801208012532db8ec800c,
  0x8013870030e4802602d48800dc09ee80021208006d30e9d7c81ccb4675c017c05899401f6bac5a00050027dc0002a0853c2f00002c8082083d37f000048801203cfcc003801b3d4001608001f3023e38800e08066d1000efc80880803347032064804e08001eb00c2a0803e080006d080016106034d001e0247e80090034e3800fa0800eb70047dc8144080069d0066cc805c03f46c00340800df30011048060080065503c81c809201ef5800540ef5a0029a8a375403600389bc001008024df00840c80aabad558001e080ec5d000c2c806ac8110800ae080de830001148042080033d00b9288012080e377000204802a0859bf30000f0805408332e70002e8800e080123113c13c802208006f70b69588092080cf61001514800a08023c501887080060e8b540006266268001e080155f084954805a0800241012b8880de0802f7d02cc64806008002950295748074081f3fd00038c8042,
  0xaae51001900800d03004bf0817c0819783000208824608f5ccf00001c800a0801a3f00aea8800808025970eee5880362970dc00b21b3798003808002090397288022080032b01adcc801408583690000bc8034081ff9900054c80183138e400a208011050a3f2080e40445f8007e134754001208001150d3788801a0800eed0cdf0c80dc080010f162c0c800201fa6800fa0800f290012fc804a0d5a4004de0800959034b84800807f5ec00400a263fd00000c80140804369013b94802a080132d022f28805e06f78c005c07059400fc0804dcf0412048012080006b351da880300b6204d000008800408002ab00fc008048472d1000125a92ac0044d4b124000a08025930096f080a4024f28000a156c8400240801085003624804433cadc00cc0807c930072dc80284e3c9c01020800373064578813e08008bf010b8480660800139080015103bf11003c0801693011058800e0800083080020b028cdd001c,
  0x800a1f042a9c80160800cb9127c80800c129f7801680800f6718d12883780d8f18000e08052ff00087480180c787c000c080003d080026b0585ad003aaa1a50003208034d30037fc800a11cb98007a080029501c5d4800c080285d0200a480301358bc00120814b4900024880ea25fa0c00b22faf30002c0a78d800a601d9ac00b4080039719e27c81760800a21003c588058080539f0005e881c40c1ba000640e43a80102122c0401b8080022d010abc82041d08f400104ad18c00e00ba562300000480648b05cc0020098fd2d0000148004080061f025f5c802c08691b50001c480047877ac009e02387000480801993085a00802e126c6c002c080191b016e44801c08693eb00021c802a0800773105e408122081e87d00119c81ae08002c5043560825a04d62c001e17a7d00004d13dd8002008013d90020088004aaeda000243b05380014,
  0x448c8003008001df0511f880128c430c02760434e801563fb39400860800f3102465080060213a400040800623008604802c04cda4006605b5b8000c0800e0947f1e08048080005308000670583f1004208001cf021f5c804803a1cc007e080247f010840807e0624ec0012083ac670005e08048093f23d00001081a2080012540e1bc803008005a71c094483a20a2dc8000223e66c00460800821002cb8801408003fd0283308010031530002c0869239000038803c0804ab1003a00800608035990016248064082d8c900023480d408009ef0131b480460800059080080f04378900681d65d8005a9da18c007e04a038002a080010751fadc803c54a5dc009c3ad8dc000a15bfa000980534d00054080025f1688c881e408024a10057c080a20800b8902d38480120806c290026888050a76a28004801d8a8003a08f5140050080156700e6e48066080150b005f78804e,
  0x805bb1000b88803e06532c001008001c10800239018b6500140800259025634800a08020ef00681080360dfc2c001a0adb1000160801b2f01094480140d69cc00a00800c95006f248030080061100911484a6080cb9f002b70801608085db00188480440ee4e40046080030500cf3080660ba51c003c03bf94004206cdc8005008020890045f8804808005ad030958801c080006b1511408018087cff700015080260800c5b03857c801264f160010e080f02b00029c805e043638003c08b4515000090803208006072f1e2c82461eeae0000a094c2c00723085f800500800ef900e888802a0802581062e1c803c3928e4009a08001bb009d6883ba08007cf00d7f4818c0324fc004a04593800060793dc00060802c8104d8f08028080092f0765c080321d9b4c00160802c8700cdb0801201fa04001e0d9e900096080077307e39c80260817a0100014880182a21b80028,
  0x711f00026a080005308000830a505500f802e2ac01cc0585fc0012b63b80002a08002d71e7c74802a08001a508001cf015dc90030080337f001c9880204d100800060800c311bdf6c8036080003508000b309b6c100104222e000021224c4001c08021f1000bac80020800883008660805a09c28400360811555001b40805e023fac003c03273c010a0b04597000008822608024af03db54811c02d76401686539e403de08020ff00be488040080098549a3288008080035b012a488052080645d02606480240c00fc002ad9d118000c029d0000080ad89000700801391006ed0805a0800347080051100b6ad00320a54b8d000008801c08015970a71c0804e357cb40032038bc0002a080045d03cd0c80041c19f4001a08059f3000f508034081b7610010c8800806b37800220804bd9009c2480383382f402020800b5701b60081161e756400520800223730a7080aabddf34003a,
  0x81b4970012ac8046123108000844d7280036086cb4007e0801d4b0031d080160a85ac00c208325750004a080464f575c003208016b50158f080100800283020670800c0805bc900b0e8800c081370b000ba0803c6a4238007e080001f9ee74c815202be88029408c0eb700002086600800463009ce08036bc3bb400120804a1d00ef50807e0802159001f9c800a12b28000320803cbf0003dc804c080006b08000b304e8ad001e121ff800060800fd1023154800c08052130004bc8002080246b01b160800a0805227019a7c80121f870800a2d25214001408001b108007c3008ded009408005cb023cf4804e099a980054080207704bed0801808033350322e0801e0ac59c000c080092500c15c802c05f24c000a080046900e4608038080016713d53080280cb52000980802e1f0053b0837c184f080086080338300262c802e0585f0004e08091db011f3480121bae90008c937da8007c,
  0x32fb80001e0805f09006f84801e08038650010c8805046718800aed63e44018608008db002c00803a172d34003c080da0b0012fc8012083bbbd0003f0800c32f4d80062080062f03f70c8028080035f00638480ae0801fff010ff8808a30b9ac006c09c9be900000c814c0808acd00240480ee03b7d8019a44e514000408003b905ce148002084248d000068800a2a8cf4008a067c2000424c491c000c084bc010000b4801824483c00420800d79129f30806210b34c001608001fd008520803003e10000061912bc00540800a310217bc801a08009ad0023a880300514d8009408005e7182c70811050c6300174080b1b9005f9880900802fd1015598822808220310001b881fe38faa4001606c4b0003003efd0004e164bec00aa13cc6000045aee08006c0495c00194080eaad000388801c02c0a0001e4b162c0008,
  0x8026c301167c804e16b918001a6abc94004808b3327000014800c082666b0009dc801008006fb00273c801a080d2b3004138803a0f28ec00e4080071f01109482a88435b4004e356990008e079eb4005a080138b18bfa0803208194990024a4801808004a300448c807e08008f5014f5081bccd2cf8039608016690d6cac800664102000342e07e800540825d11000090807808003a1013b60804a08036590556dc8004081de8d000534801ab802b000040800d2b002f2880667063ec0042319638000c0553e000480e94f0008c0800853010118806a02bc8c0026080061127d298805a0822f9f00013c802e080008b100009d02d3a9006c08033cb00099082422c05240054080e5250005fc806a08001b7031a10801e08167b3002a6c80de01dfb8002609b19c30000148180089c4df00007c83a8c1361c005e059220003c0800377284ce8801208062210008c4801e0696780024,
  0x596f00072080022d035adc8024080017b11aa9480a00825a830000b4801e08c898f00007880de0809581001c448002142ec8003042db88000c0a312dd0000108018082ef3f000080802208501050001148032081f279000538800c02a2c0001e08001010369a481fe082fd4900008882b6080026b96e3c4805a08097a5000fa8800220399c00dc62e6d4001e0800a63025350800c1b04f800a208011a10045cc80a408e2ac001e080064d003d3080783f73a0001641a564004843997400d208003b3003e40829c080299b05750880dc080021d080024b009511003209743c000c5f77ac000a08000a70969c0803c0601680032080daf500022480460800e4b008358801a8d5b64008e02cad80032082731d00044c808408b9dc00a2dc41680058132e8800244177e0010830a770029a0a296c005008099c00160801ca300a410800208000b522807c8034,
  0x2842c004c0801ddb003d1480600802b3f04617c821e080119b001ee8824a08075d10001ec800c56b134000c56523c00140f0994002856256c001e08005fb147ba0800808000a70e0e70805a0761240070d26ef4003e080023308003770335c1004608000a719afc480ec08003a94b03d4833c4fa2c4002404546c00040801073003bf480680813d150000d480880803bf500702c8074d94d1400a827f9f400706f8994001e08c1a470000608008222e30002a08007ed019bbc80ae0807aed0002e0809c089d51f000088800a2391540036080158f007c08804808001f708004e101c63900e44fd610003c0800f0d31cd588020081357f003598802854d1e8001e082f4bf0001a480b4a3e0e402701b9abc0042080010f063d80802008008210925c0802e022a6400420800ed100d9208018080406d03a5f080d2080058104baec806022cc4403620800685c31b58803a08a52ab0000548002,
  0xd2a20002401a8980020080060d023ac8801618d23c002a080032b004728800e093b7d3000034803c139e7c0070085b90900003c803c2648640086080afbb0048a0801015c0c002122a812c0294080153d000d0c827a147900000806feb0001e08001990127ac80520800065082ad0802c080dbcd000308803c0802afb06a240802408010910078f88004bdde3001be40255c004208002f5016c10803a0801877083454800c0acddc0078080c88d000924806c0ee3ec001e038ca000182f82f000421a1324018824b6fc01200f0214001e08000bf08000e5013721008208017d507bd5c801e208ce00066047004000c25b32400127574e800681c9678003c025ed00010080023b01a1308018172bc000060c47ac00306ae87c004215d41000900800f9500273080020800ae7007e0480d6080033b009180804a,
  0x1eb88002608a56b900002c8042080241901d3d882b8030c880060080015100cc88801c2b78b0000c0e75b800140479f00034024df800607d3aa8001a080b3090002fc803a04c440003c08001eb03cc78832a080091d0d779c83aa2a0ee0000408714c5000048801a01e44c0004150384000608011d101fd1080620d10b4000635530000fa08006651a916c80ba0b1a0800780804fb7000348801203c60c000e08051230002c8804e3f38240028387d2c000e08229550003e0803008007eb278900800c04e308008a0811e5d0003748016080118104ee88804208000ad08006d9022b3d003608062ad001ae8830808005e709f8a88412080ff7f00048c80140486c400160215d0004e082f66500009c81640805c0900220c80c43c503400140805c8900cbbc80360e3fb0001e2603d400c408003a900438c802608000d3229460801e798e540082,
  0x5e2bb001f2087a7c007e080025f080078b00a011001863ae8000129558bc004060924c008c1f6cfc003ac8fb50001e080028701e5c480de08007eb0e8ae8800608002ab005424803004e4d40048080425b0004ec8002080253104f2e8800a03da1c00063837d8006008121db00064880600651a800180805ffb01081880869415ac00420808335003448802802a768002408008db07c560800c1979e800600282480072100010f0466ec80420805a130002a080b602ecac00d202c6f002080800cb504920083f00f25e0004204794c00300805341001fbc80780802e0302ce2c8092b5f0880018022238000a0805f3500f5ac808c0d55e4003a0800599332868800c080136700ef4080f617a2c4000221773000160e9274002a0e90d0002c1551c80004080d7a10008d0806c08764bf00007880da8fab14002e,
  0x8072e30058e880ee99f23400860814a6d000da0800c0233f80022080b9ad001a34803c08000e90d76c4805014179c002a18fc680016080b1f500048c80480d9f8c003ca52afc003899721c000a0824fb50001e080f0b1cd80003c1f4118013e01ef24010842288c024e100002f7b8920802a08008f92a84ac80040808edb00359480e6042188002210c164000c080801d0021cc802c0800e1d02294c80ba052bd00042080204d016b3482da080036d014c588152096b6c00040a86a1100000c80560801ff3076600802808075fb000db0805c471c38002204047c01d0081d6ed00050c80d8080064d071464809408084cd00162c80ba089d30900001880200812095000a2880164afafc006c080933d00030c80020808ca70008808010033060010e2f922c00720309600012026034001208001f30a5018800eb036840084338a1402b2,
  0xbbe80800180804b0b016c1880583829f8002a084987d00018c80d8082d0fb0002ac802a02f3a0006608012cd0030cc801208016250110d08026b2510c004602d1f8007e080044504d3ac809e02fde0020e1d5fa400ae0800175024d98800c082fd35000570802c0802287008b788024080006706f970808a081961b0000f480246760540006080c70d003b988022080baa10002348024a3a61c032a080010d21c0a881e008000e508001cd01a9e900605510b8000e0800ffd0292cc80602a9be4001e08000ad343730804e125cfc0040080038f02427c800c13466400300dbd8c001a0819ee500015880040801e3d00ae008014020bb8009408000c1121bf0802a5ec434003206d1d8001208014711bcc2c805208067cd0182d08380496af000240804429001e9880063e608400720339b8000608c894500006480160813f690036c0801a14047c019e08007cf009e5082c4,
  0x8265fd000128801c02517001046460180058080014b192d0880e60801fd30081bc80ea216d18000a0818d6900015c8008091686f0000148070081631b00017480060800581536e3880200d8838000a121344001208002e30231f0804208007c90023f48060dc134c002a080446f029b38808c08cedaf000020803c0779d80030080082901812880280ca878001408003a100e650803408003cb25e3a880d204814403b4080033b07a9f4827009f26400b00809cc100053c800a080d283000348800208013ff00205c8082978a8000080292700072080118d02f3248064080230b01bdbc808c080024100a91c805a080068503e948801208009fd299e1c802a0804799000380800417edb8001e01f0ec0084080004f04a754802015eaac00a20259f0009077fe30003c5ec1c8009a041d5400620805b01000820850201fbcc00e612cb50008443fcb80018,
  0x67ea8000c58ba50006003bf70007e08084f100024c809208003b309b0f0802a08c464007e17cec0005416b0880028080d6af001398802a08007e100234c80300800ef900c45c800838b0e4001c09a529700000c800e0982f00052081467b0017c482a24f1d08000c0803b89066fd0800c08000b3080011b017c6900ee080011927bd84804a05361800060805e2b028c1c80b819c5cc004408065c50010b4800a08002bd242fd080bc0800293080031d00be7902ac0802a89022fc0801c0801bf71518d880742648e000280803263000570805416fd58001e484b3c0006d87920000e08cd2c0058d8e0dc004e0800ed10013c88048080041b007b48803008036ad0094c8800c0816f0001425bb38003608353a500047c800a0f931800e4080480b015a8080020c55ca7000004804e0809829000220802e08000b308001af09b395019a08133d90000d08124080007122756882fc080ced700191081d4,
  0x2aedf8001c080403f01c2f0801e08002dd08f82c806c09fa5c00ec73258c01ae08093b3000d088006080048104ddb480320a3d1800a008027a70018d8800c106d4000020538fc0018069d7c007808003cb0786c4800a08018a70087a8806014b5d801442b9a40011a080d72100201c81ce0817645000330822e39510c013e08e537f0000488020080715d006b0880120874755000124806009200c001e08013870015f88018080157f013b888024080006502d04081020289b4001c0800d8b02f81480260804307003b18803c08000bf07fc40818a096e52f00000c810a0802f0500d55880fa05817c0024080271700192c802c039b2c002a0800cc7001e50800c080059f0a84b8802e08007090041f4800206a838000c0801a110237e0808808023b1006e10809c08003f5022db88014080125306359081cc0803a2b00046880440823125000070801c08005650f08e8830e08009ef15c9dc81ec67cebc002e,
  0xcf615003f2448a2400040820b1f0000cc8266ab36f80006020eb40006080137b003e60802e080048b07fc74804408033f1008f6c802a0800c0b009218806c0288d0000a3181bc005608355450001108004032058002408004a90fb340802c584ab80028023bc800e65a9c7400a60b718000ce652354000a0809d61000870802609df8400240437fc02a4080061150aa8c82d802bc5400101e6bac003808e1fc003c08000fb0187cc800a046ed8002c0804a0f03bf30806a3cb8740242d97a6800b842019800240bc64000380849a8f0000b08028080039708004eb009901009008000d3080013d0542a1000608294ef00015c803c266724003808021950163b480122eb20800420800a13001aec800a0805fcf003e70809608189850008c481082c5eb40098b31e2401de080202d07d62881b80811cf5000178800c08027370a168080fc,
  0x944bad00001c80b20800c9103e9d082f40800371042258800e080110b002d448010a2d2fc00204b54ec028e0326b000466dd37c001208008697f43a080c809d370008a280ab4002a621578003a080080567c8fc802009709c0006081c8f500012880167fb9e400127e8e68005008001eb0109d8804c080c24d000360807808072ef001350800e08770e1000034802404a7d4001805c16400100801d1b000aa4807401aa7c008234dcd000320800e2700b414823e6eeb9000d808000290800463140a01026455132801d6073004000a365e0800384c0a08001e080197900eb6c80721d1c28000a09f368100000c80420801529000ab0814a0810ccd001ddc806008039bf00129c801a080095903c7a880468b644c0054084b02b00008480143d93f400540803b0300765480420848a6d000040802e3fc6cc001e048198004409069790000208178,
  0x5175fc000c49d6040024175fec003208006a301653881f8127378005a0809e3b002b54805a06f7300016798b94001808097c003c1cb95400146668e40022149910007a08011c54bfd548360080383305365480400800c2500144c8078024b7c00065388c000c0080007f0396c080021bcc8c005808007e113a1b480620802ab90010488070080005396601880c8080013d70bc28801c0812eed0004e08096240924002a1b8be0007808001cd98f67080300332d000240802b3f0022c88030080227f0077e8805008064a3014c788046080983b0001bc801e0800083080010105724101505828a00018087bef90001508006107fc401800813b1d00192c80080804aef0073dc800c0800e1d13730c8010080008301ec9c800608090c10002108060171e700054043c0800327128c4001c4fa37c00500802033013ae4800c3d5c7400ae0800dcd596ea88042,
  0x80055d775768802205985c001a0801df51043c080fa04f434002a080199303e6288006066ad4007e08019b50008d080d8080018d0288c08048108e100044136e38004e0869ec300005c8006080015d00c98080820800943003c54805001dad4003001eea4010c0dce9c01b8080103f0472ac82da08021af1539c080e6082294028e046ad800a867d9f8001001d1a8002a08006a300e9ac802612c3f8005e68f3f400060802c2300468080200463c0009a1d1ccc00121b1c380042082ffa7000114801a080ae8f002390801c0a357800800800a21018358801252cf3400c408041ef00b1fc803808005b302298480b80800ce50373bc815807e0dc00c008015c1005cbc8366879b500016080001116b39c805a080020b0282f0802a0803db5026a3c803209608801deb74d7c0006044850004a40078400160666300042,
  0x8002dd008f28801a0804e5f029c0c80180800a999833a4810208025f9010d3080420804b4901293480720800e3b0025e880a00b0a48008008b0a5f00002880cc34e7d0000a0800f29003f248008080c739000a34801208068ff0142a88004080751f0109e08042077de40018080457d002e5c80120645d8000c0c84f0001e080015b43fac4800608007790d2f78800c585870003208305050000f48070080016f08005d100a2b501586692ec05a601d450000a332f4c001a822d2800280833947000258802608061c7006ed48016080070929a9008018080017f08c9d0806c08026dd002b68802a08002390291548056080071f003598803008c798002e0800af1016104803c022644001e8cea280012177b1c00300c03b4005a0801fff008070802608016f7008d34815608084f700ce1881c0080018508002b300dc99003808028d50b5ad8806c0801a3f0047f0801602e764003ca15f4400060802d89001fe08014,
  0x80812f00021c8032252a600198058210002e73ebac00e00800e6b0031f4801e0807d3b0037b88034080160f005cd0802a0802e1f002604802a08035dd034ba880127c84ec005008000a708000d311b3b50034080b46b002934816e1af7c000c6080124704ed5c802c0800aa9001a44800a0800151aefd9880140806c350009e080701560c0003648341400fe2431a8040205da6c0118084678900023481dc0804a1d0003948010088e04500003c805c080663b00157480600800a810a7b248034cb0bec00149baadc0036081d3e7001418801c082cbdf000420803208007f70f4084802e083e371000120803264ebec01e4080564b00deb48008080227f037604802851fd74002a048180002608001910406b4800a05fbe000180839d000120819d21001f44809608000fb1d4c60804e7c1c94009e051b3801d8080b28b001ba884dc36ad20000601f48c004808269c0016,
  0xbe6f40084075734005a08016970089e0803408f157d00001880a80807d090002288012080006bc3f6cc8012473ca0000649917c00240801dc50ac65c804424fe24001808006bb0d4d2c80b208007c3005730818e0974a401d8042b94003c08024c501386c802608034af0017e0809a1269b400061108e000500816c49000380800608bab40006080215f138a58803c080a6df001e508016080006709b64c80320801b7f002ba0801e0800a310ab434827c083cabd00004c819e098f5000781c9a00004c16e738000c5e85d0013441b4f8000a1c9974003c339f540006127b3000080bffc000760806a370031ec80f008045d900738c803c0dd3c4000e021e60004209deda50000148028080043f004c2c808010d29c00d81e0d6c03167ba95000303170d00024080981500a128800608235f9000864802408010690583a48078,
  0x8013ed00311c802eb804880006690a1400120803f5f000888801a0a3394002208014710048f0802c080028d1c7af8806c165d00004e0ca777b000004809a535830005008015bb002390801c022e48002a08000c50336fc80a20806c9100054080d2080000b08000bf37f59d04e029d9e400d202a3d800200802fa500c1d8802e0804e950035ac801e080007f0800377046aa1002c087baa30000388010082fb49000078805c08002bd00a43080e4dde3e800ee0498fc000c0af1f4001e526db8003e35a65c0006cb80f00084029798000a08016af05777480680b794c00066e28c8003033a8e8003408000ad080017f0813310030080137b00495080ce08026b3006ab480962a9ae80054ab9920007c080040f011f2880480804cf30024d880680aaee80006083ab3500004c80100801bc50b9c1c8014165044002808043f100047480323f7b4001480802a730436b0834a,
  0x80f8f9000d0884c4080557902c530800c080657d0053f8804e263fbc002a08097f700a4c8803c0801871091e50800408001c900dfc880069275f4007e100001d0af50080140805471032258810c034d4000420d1ea4001e080014b22bc0080748f2bb8000a266d6c0002082f371000700800a08004ff015d5c805c080619300184480060cf148002208004a3003e4c8116080058f00ba288058092ec800f008022390170e880e001d108003002529801500800fad01b608806a68d5640182080007f021c5084ce50a6f400040800a9709fd5c803c080a7ed006b64806009f90c000e0801003001da8806a0800e17092694802c0835ef70000c4800a0fd96800380803a6d0186c8801c0f20100024080082300c16880380801c5500a9d88022080edf500075c8006dcb798002c6867100028080004308004cd0fba01001e08001a5018c24801e08045ef0014b8806208004eb00e2c481b008002b3007d848018,
  0x1c480c00900800727015a84803a0258f0000c0800b2d1033388024080015d02ec50802a464484003e08073c10023c0801604d1e400240800043041fdc801e0800053079d1080a877fdc0000e08000c708001cd12800d002e2f07a80006080068300327c8024096f3c0078081b89f0017ac80bc080ff71003d8480d2c75898023e08e3440426080025100cea080126beaac00ce11c26000dc07cea800660802635007404800208010a500254880100800fa7001758801409e591b0000108024022e28000608f85bd000014800c08046430329bc8012080036d00c080802a08006177bb33c80305ed1d4001c0800a2135c96480ae080007f0218888014080425300c4f0802a043e940018081352f0000c4805ed919700024080009503a7e8800202487401ba08069c10003f080120d06ec000e0800805002650801e47b99c0024080a93100592480c002db44010c080317f00281481ce,
  0x819289000110802408182e10000b8804008018fd0b20c8802a01a1b4001a08928f70000a0801204f2d4009c0801079021e5c815c080011b09c9f4800a32a378001202853c0062080458f001210803c09d597300000881240800c5b207e70808c2fa7d80532080119b3f096c80021513d000240800d0300ac2880ac0801d99000c308008080020b29d820802808f6947000030803c0b81e800ea0ba8640014080138b0317b4806c05fe24001c08015c10c6f3c802a6790f80126080052903b67c802408011d7003e948030113a84006001b89400620804f09003280807e18e3ec000697c5f800960808c53000b8c802e51ad1000e031823000fa08003fd151944800e08002bd012fa080663a8734002a0800a49012e008210b82d60015c102ff8004c028a700078085560006e38c164028e0ae0a8f000008802a04cb4400660800af301a5588042,
  0x961c80006bca4bc005c080065b03deac80240802beb000acc80280802d650061148006134fa0000608004076d0ac4800e0aa2c11000008804208368bf000064808201a6d0005ca46f6801b40800bfb00507080d4305138032a080af430001cc81080802ce300ca2480d60800e17004a288248d0ac38000602d9f40034966aa40054ac086c00240806c5b00030c80200b7e4e1000004800a0cfe10002010db90003a080222110be1c8032136f58002408fe90003408200e1000078803c080003b08000430e3a31002a0bce5c00300801025014b2c806c08016cf10a7e4808c08248c016006fe64017ca4e21401da3f9ac0007231d4d40040073ee4007a08009850b5688800408002ef00cf60805a03d5e40084080045d08005ad004b3d004808017bf001a94800608003472643488036084e84b000114805a1b94f800ba080003b080013d08d085006008010bb07023c8062,
  0x818e7d000ea0801e0801b2503dc4480360803c0d000be88018080eccf004728803c0800679010ad0808a85df04002a07c518006e0c3aac02a4081dfd1000f5482126f20e0001ebc304400340800089080017f0223bd0324056c940062081173b0002908028053ee001c814f0700050953c9000164fe8f40020080177700ad8c8024c1d7f4000cb653dc000416ebdc009e080098f05bc6080100abc00000c080033708004d500e359003e081bec300038c8082080033b0b53f8801e08008bd001f748008093fbc011a104738007e56686c00a00394ec0056084e715000100800608003011eda5c805411090c05a003b4a4003c2bdda4024a5f64000008080035f1fa410800a080233500483c8048080006b080015b393e4d005008050530026d480222dc5e800127280ac00da080033b0c0490808e08021af10cf14811408009eb1e1c1480020818b590002088040,
  0x4f72900178080519700282082ae0812e6b00094482620be08001ee14275c00520800251619e00801e0800779021b4c800208c67f900004080060800fbb01a86c80a0081f3e50001bc802a37faa0002a080e01d0054cc812208011d1029e5880be080052f006bc48012225a38000e080dbaf003a6c8012a20fe800640816bd30019e0804e0803c85018c54802008d037900001c80120802225002c60814e026ba40024084861900012c8008080094d19f75c80240801459084fd4801002d3840026080096b0195e88004080189b00111080c615516c00540734dc00180e8c5c00d40508fc022e93b42803ba1ecb6c018403cbf400180817b4f000804807e0800409005fa080200800107028ee08046a56c5400621be2700012080302301f93480180281e40058044304005408000fb18d02c8038082ce4008a080189d004760800c0484b8002a0800d550049dc80ca,
  0x31ea402760806b410023f8803a08003f1aec054800c040a340096080001d19dee0809c082156f00037880cc080021d0b78d0817c0807ded00069883160800de508966480622bdc480018020d38000408d5d0001e0918cc007a081c8830001408040080026b0f7ec080380870799000050801e13d40400120800119040c3080c008052c9007df0803c01dfd80028081fcaf0009d880147d5780003c0462f8000a237e7c004e772b1801223218cc00d61edb4802ea034a0c0010080241909000c8006081075d00340880360a686c00420803bc3000d988110d86ad8008409181000240c7088016262576c003608009fd0034b8805e0b028c000821733400282c23740090247c5c002608005930d0910808e0800551003684804e920418000c05328000180800a130037b0804ad0487c003c0a78e4005a,
  0x8008e948c760802e8c9a840038c4516402d41c39a4018c081d5e500159c853c080364d0192d480101c571400200802dc50025ac80120805e3900dd18803a080121d003bf480246f1914000e080008b01abc0801803aeb0004e04fc04003a080b3c5000300800c038568003e08012712c569480520801c73003528800656b1ac0020100007102a1e4803a242e080084080c8cf000600800c6cfbe80074080108500b900809408001370a87388038245038003608024dd00155c816091440c058a08018490035a881ae080092b018d5c81a00801f9713124c8012043b08003408173570006008006080015b031c2c8002080357b032950801c9e29380002080292300fc64800a08006851205a080420621540002081792d000118803410f8f0002a9e8f8c007202af780074b413f0001e02a42400060804fbb028f78805e05628c00326bd8a80012,
  0xd45ec80138080772d00168881680801c3307017881c20572bc00101762a4008c0822f2100094c800a80725800121b26ac005608035b703ee28801001d808004e082f19500006c803c09aa7c004209291000b004565000180acae000240813679000b688034080067f009bd0808c0aa7c8014a05050c010602236801f20800e95018b7c800608017bf006378800e75d4bc001c0800b8d007f448072209370019e11b884042608b0380078032e38001208006a338916c8002063010001808117310003808018080753d0187308018459220002a08342890004fc8040081f1ff0010bc8006080116f0108c080320682c40042083c2ef0002f8801e3eac74004801bd7c001e080020b05bc30806008004550c0bf08124036df800081b7c28005e093f54002008052c700ccac803003fcec00160820cbd0000908008,
  0x88209f0000ec801e6380980060b3a9e8006604957c00067ea730001663c0540002086cc070001a0804e080143b0caef480121e0c2000040838a070000d8801a019e1c00b491c084007e180000708000b586fcc100101c61a0002c2020a800420f5dac01d4080321d00261480401000017c1eb04802001bd1c013658c4700170469690001e25b17c00ca0895c2d0000c0800808025cd0050b080e47e83a800b20800ffb011784825a080013d7b6b508028034080004a08000c7014fe4802208022671139288066080035b01287c80200801337008e84801c080028d08181c813803aa94000c3edcb4005608011d7047b30809a663fe4008601a750004608045af003924806885f63c001017c16c006008002ef00b01c80241df1b400ae08281d500021081b202980c00c46ba2640116080010d057038806a08201e90000cc800e,
  0x737970001e0259bc00f80c239c002e16d47800503f55a8002e080675100267c8056080135d008980800a0800d3d0291e4803608000470ff90080b40801f010013c88014d599b0004608016f700ff6c805401e954002a6e3fe8001e08017630010a4800e199850001c053bc8005c25f3600166abd5b40020051dac00720a0165f00001083ba0801d63002c1484b604b65000480454c000180800185042f70803628f15c000c02d6f4006424bea40012080013708001f30a1be1002012bce000300813fb700010080040800493003ac8802a080b1400180800a990d425c8006080036d12df08804208012790e3bd48050041adc00400a7964002c43ab7c00c40801871002154808c080396b0056b4802e0800f4d1e3570805a0c16ec026a034b18005a0860dc019274883004aa0800313004ddc806c031cbc0020,
  0x73e558001e2b9fd400389565c4000a5f9c280044080109d01a7a0800c71d87800129685cc000c0803dc9004d0c80040800af10320ac806e080382101d37881440800c070041e08238080027709a0b080726d91ac00560a5fa0002a0800b570329b4800a56896800a203cdec00541c59840050080010d01b05c8160080d49300021c80440801a0300108482320807c73005a0081ec080134f014ce8801a07a02c000408001a3014ae4803c032184000808008411721cc801c06906c0002a04a8800127c02c40010a6c38c009208005cf01874080c6080d73f00019480a60f17b801faa2d67c01723f3630000e09389c00248f7dac00180888db100002c80cc1a434402fa08023bf0009b080b203923400541844dc001e080217d002e9880381bef98000c1c4c60001e08016e5000fdc803a68f2b00060,
  0x12de48000e6ab434000c0e293c0004d4651400601dfde4004a08006ad137468805809202800240802615043b00800e01d14c0010afcf2c02460802185008d18816ac66d34024a0801867008c1080140863f35000068800c04e9d00004080008b080038b0d8c19000eb555d4004823206c000c80fdac0064460cec043a3260c80042082dff7000064808a02aef000401712d0001208001b100c6fc808a6114d8000c08000610256208014c05ff8007001c8d8003e080012508009e300cfa50042080ff8b0002f880041910700050161c900114112a3800120801feb03a4148004089c265000024806c063e34003010c89c003c15657c008c080024b020354837c08d97ad00003c81ec0821cdd000c24803808020b902ccbc800a08001b108003f5031201001e080092304620c801e08001a54b42d88014988ca00082090646f000024805a,
  0x18d8f0005a0fd494000851ea44000c08046df00085c80484d48e4002a0801d3f001e70800608354250001cc802a080043f407350804690645c00780d2a44008c495e54004608000b506e13080b001e9d000ae42fe2400a22dde70024a080003b08001cd10a70d007203bc5800ec0800515357820801608006cd064f7480060828fc700028880ce0525dc00065800002b618eac00c082aaab00015880d20800f171684dc83720801cb501d720801008000c10594c0804e085b5cb00005480660814059002e6880f03318780008080015d01080880b40800ef903238080820453b40018472e8400086313ac0066080084100319080ac08360190005e8802608003fb007cf481fc080f9310001a4806e080040f003a48801e08002690f862480c6080480b000430806a0813d1d001bb4803c08001b1031dac81e6080d12d001c98820c0815ac3000100803c03fa18001c0800175080022d014a91003808003b9007720822c,
  0x8000f10f1a10806004df700014130378008e0805da9005ba4802a82e258002a09073e70000248014080138703f38c80180b66e400283adc4c002c5c4e24001e0801115004528807e08036f70004ac8036082317f0000e0804c08064f90062b8804a474fa4002e0800773003fa88132080290306222c82ae11889800527894ec040208704a1000150800e0800e210235cc803a0592e00008082b265000a30803c08001c101da08803c0243e000ae0ea2fc004202d380000420da38001e080060d03d7dc804e08000e32da320800801bdd0006601c19c000a09b7300014263068005a0807195000c44802808000e5209964801e3710b8000815e94800183693e8001c06c1b0037e080213502e7dc800608002b3109de8803c08000597a157080686ab8800012080f95f0000ec80160830ef500015080421b4af4000e93d3d00010,
  0x259f480042080132d00cfec8006082c309000788804c08001f308004ff00771100120800557026cf480324b567800540804c0701826080e204332c0146095c7cf000010815008c6a8100005080640800829001ba8801408007eb00e74080341176480014080090550cdb082261280dc00aa3974f004180578a000081a7770001608024f70010a4803ea9b0f8002e08001c90483fc803608003711987e0801a86fa2c001608003b928050080140e98b8001e08011ab0073b48028645294004ed9d3d000181af280001240851c0030080017b080019101b7a500503720f400a008001fd73bb4c80020801349004da8801c08016a90bade0807e0803e8100078c806e08bbb800040802b6d03d500857c08008e904d38880140800679013ae08078035170002801fda002ba6defac002a08020ef002a68801e1992ec008e124980001410f3b8004e3ebe740046,
  0x29057c00040800ab500222c807e0803aeb0441d8831a080025171307481f0db23c4003608019ed00af688030080a1c5000a3880d20800283018dd481ec0ff02401160c72a0009c087f36700006880700802c230045d88072080131933e9348012080069d70e9c0808c0664580012238da400180817603000cac804e08006cd0474988030094fd3b0000288054b045b000240803a1f029a68800c0daf30001213c0cc003c0804e6700508c80a008011a1001644800c03ab6c00fc44034c016e079428035408000131a0e20827608005f302a834800208106c70024b0801e14fa7c001e16ebd8006c08016db02482080100c6180003e0804f6700c01c801208118c7001b208036089bb40024082e435000254800a234f480002416b94005408015c1081a94807edc26700040241770004a081b353001174800c02164c005813989c00020eb2d0000c,
  0x2af000042035b5c000e0827cf50000e0803410e3d800260800959016f4c806c7e9bcc054a69cfc0001406e158003a0801639008ed480300855ef70000b4805a0800067c839d080260986bc000419c19400aa0800493009e688034085685700018080da01d6d4002a0a6e680010080b2010050288030174798004805c9b8002a080269b0046748050974b2400700510e400440804bb3000d3c80c60800329129580804601cc14000c0800a67003234803c159144000c080849500a89c8072a6db98012c08066f5004f5082c60395cc00700800c5b0a15a482d822d644013c08006530136bc801e080477d005ac080082ae7b000120800061080006b2958c5002a08009eb0407d8806c6e82a000e4d7108800b89332b800200259d8000444c5200038080139d0091d0802e080000d326784c00208026f5005cf080106bd7500002,
  0x1849dc00c608002e704b09880523f23c400380827d4f00008c80640adebc006c0ab20400360800049035178807e080393d025e24800e08085d300688080063dab640024b61a9c0004066c3c00de08003cb1b2cb880205adb98049c0866d03000030814008007c301481081608cec5001da940fa400020805b49001978800c6fc1a00048080013300c3708028028800001a020c24001e0847c870000508022080008903c954803883eeec012c08fe6dd000014801cc0c744001a080035f080082100440900063d66ac00180801763001b2c805e080101f22a160802a08096d10015cc818608004cd029f40803c080011900e26880020bcfbc00480803ea1005584800601a608003a080057700483c8054db19bc00085ece6400524e25380026080064913edcc803608007130087e083f66713540024127eac001cc4d3ac005608094690098788004,
  0x803f5f01467880d204258c00ae0800e7d005e78803c0800ce30038608028080110b003c308042a55a6c003808005db004114800a0642a800660801afb1f3a1c80380f14d4051609ede003060801d5d0d4aec800a08004fd006e408060080068500618080140801b5510e578800c08360e50005c0808802d2700006080044506aac48024080a2a9000d5c804a0802ae30927c8801c082c3cf000270801210d484003c08002dd080040900e48500122450700018676fe00096080684b0005f4803008005290ca7c48030080188f1f860c802a08008e9007da0800208000b501972c802a091408008a0bf678500000480e20b4bd0000c08001c90080e8803017d82800c80241b800723379fc000c350bac00c461991403b00803143000ebc82b22ccc60002e080113903af5c803c0800ae716b084803e1102d0001c08084cd003f48801e01db140012090cd8000c08000651946a0800e,
  0x8054370008d080380800a6f001f60805a6c17b40046080042d00cae080240803bff00142884d6080358d002bc4807e5f7310006a080116f0093e480ea0812dcd000f18802608071cb00aa5480340227c4000e12aa78009a0802eeb001e6c815c080023300adac81da0a02480012114f9c00260fab6800180801b650023688030349d9800060800107080055d0280f5004853d5cc0102d23f88000a0801c99105204801405b99c000601ed9000f405a1980390080013d12b088815c08001b11f23f0801408016e10315b88054319f60001208022f712a264803c080006b08ef6c803410848c003002db04004a08003fb08008050055b90058080139f00130880420801e07017c1c800618c228002c0233b0002a22b794001e11b700008a080ae670003048048080163d02b624800c5f9b4c0060080134900682c801608029210029b8802c04b800007e1596f40036,
  0x13fadc0182b8d6c805da0f672c0030100002947d204801208018c707b4b0802c13700800ee08004c70202ec80960800e3b001950805a08001af08002a50087b500140815f7f0001048012084da1f00007080a608003fb047bd4804a03eab000040800653004938801408008bd004c008016080421f00435c801808000ad0178ec809808002c50183bc805a080006b080046303ebc100ca08003c70046bc80144fbdcc00c6080229f0009888012023254003c08031f700108480ac0802975003d2c812e081f9bd0000f8804e694cf4005a0805a8500e4e880ee08032ad00195c820a080221b006798814c0800355248690833448ddb80060081051900013880020a1f0fb000014807808007b500698c807208002f9013b10805808002a5080083300732100140800c2f013c58802e05ac240002052dc8001808000a708000ad14a689001cb0133001989d3c80002c0833605000098809a0c3cfc000e08003b300dfa8801c1ef1e00098217a900010,
  0x802b5500085080d608019ed00144c835c08041e700040480640b682c001208000b517fca08008234730000441cbf8006eadbc1c002802733c003857884c000408000c108d90c806c082472700021c807a080c0d7000338804e0806ac1003dcc80280800469008034807208010bb405dc88044026c80007e26ce04000645d388000a04667400360800623006498800c026520004a0804e7903c2d480361ed420000c0801a89003db880ac081df4500093080de4b6b4c020408009f718638485be0800101012cf0807a0801d89015ecc800642b15000660800905030e44800c08001af44bad480460800c6d293dc0801a080016f01351c80160800dd501c7a080080804c0d000cb080ea36692c002408010510017a480a20802fa5008890802a0800cf1009bec8070082692700057c8014080031307af0c801c0800ab5006ccc801e2050e0000c08b5f0f000048801a08007270029cc807c2f09340018,
  0x120ba000120299c40102080001308001cf101149014c4df860003a080c1c300030c802608008050483e0801803001000c011939000902cb9f0000a08002cf4b165c8020080db11000884801e4bab40005283f454007a0802e33043f28805a080083f03535c865e0805cc3000c48801e08508910001ec801a6abb980036d6e934001c080405d000dbc8012080063dc012008012045b7c00740801a5105bde4804208027a70331d0803a46872c00480800101254acc810e479190012e1435f40094080e611000474804a0801ae30056a88064226110002c08032c90008f880040fae9000080800a8b005000801c7f6f080078062cb8002008847800cc08024a1104300838808037c90088b080240c0ac8004e080d70b0030e4800c16671c004e055248002603596c008e01bc300024080008301b7f880201a07e801067c4a540056,
  0x8058f900c4c8809681446400060801a7b0a45b0800e02a4e40042083fa8b000050803412574800060daf4c002402373c0054080070905d924801aa00cd8003c33e980001c080006d1f0698c01e207fb4003c08016cf000bdc832c9ece6c015a08125c90012488020088784100014880580819c390008e8802c4f87c002620800611005dcc816408016eb08ad7c8066c70a48002e23e5b400420a60080044080002f0800097078881000a0c039c00ba080048b010c68801e0801f99004e9c806001e894000e080051b025060804208006fb046d6c803c29cf8c00461e89e8000608001bb10cb24804e027750002008016130013108028433aa000805a022000dc0800515acfb1881c20822a05000b64839c08000fb0c3ccc800208035bf0009b880222846f400b00800161076fdc8018080016708003d700f39500520800ddb01bf3080440805a77002ed8805408005570224008070,
  0x80015107c800801208008530035348032080048100eee8800a080b387001f2c8054b5c5b4002608000710329308034c5fcb80032080366d004a44805821bb5c008cc60974011a0800449080048b00722901143e5a8000283e5e90025208024fb00906c81220483f80028080041b019248803801ca4800580800d87007de88068080a457000218816608001614284fc806c08002e7006d4480060ab588003c088a15d00006080185f0670002024eb90009a083ebc70000e4815008ac6fd0000b480bc08008150344848028080303b014e5c8020b755fc001e08020ed001bf8800401d190002c0801159095e7880220800d13008b8c8006049d8800180952969000018809e080443b003c8c80120800269079028811e039c0c02f408023630009248206080368b00e43880c011366800de082552f0002148156080004708003ad0a9d0100d008002f50a0920800808028130cbcf0806603d024001e080010f2c5eb88070,
  0x295e8003415a560002c1d2b98000c1dc770001c08000f1058f6880ec091772d00002083ba3bb57c018a01ae98008a5f2314003c3fab24008c436714002a0dfae0002808039ef0005d08170019e10008408004c70e6518805811848800c6080030109c6b48018080a58500d4f48026088c11700005080300f1510005e02f3c4000c080010f080043f02f34d00182ad4dc000e080008908000c702b011000c063e18004208090fd0096648046b5402800980801639078b088010080123712d2d8803e08005f30147bc8078080073738660c80040be38c0042be5000002a08007eb00303c80b6080743f00214087020498d40196080005908003b903e07100560731cc003a021210002408acb830000a8800601b9cc00360800e5911ae1080625f74dc0064c742d40026058a48001608000d306eb748024080031d016af4802a08002090285f08048,
  0xb586900038080015b08007e100f561011e0801709004fd481ac02c1f401c208003fb0ec048804c25f230001a03a154001c0804801005694800c0e51ac00188b1e140048080029508005bf00b96501223c4a3802a64b04fc002e080085d00e28080181168b0001e080061103a014802480c0040036701fa00048080035900537080a2080425300da04806037809c002a0800bcf002f58802c080081500fa608046082b3d50001bc80420807a2d0004b08032699de4026a3cb0d800281272480018020028002a08031b100bbd4806e08081bb0026f88010330a680030022398001e0806f85017f94800c0800c9102826c8080080d235007d74800a08002cf025d40c0fe0800c6d0bad84808e080062b06250880180220f8001e35499c003e08002ef00dfc0802a0815913000124801c080096b00c774800c05f04c0024052b6c00664c8858001e6cc7bc0002,
  0x460e00001208022e100218480620810f5b00146880a60424a4000e0806dc100061080360802f290141ac8136307cc8038008018d10037e8833450d2d000140803ffd000ba88016081833d0012fc80020802ff90007188024080181d002090810005751000a801a8800066081da4d000444801a08000bf080010d088181001e0820a5b001324808406c5cc002e634560003c08003a12c23f8800c080017b080041900c991000221ed94002e080195b026b50806008024d90a48b080720800035080010d4ed67500680805f11003b5480c00ccc4400ba0222b8001638a3cc00b00205b4049e08000ef0800137010541008a080410902f2fc80a208654cb000028805408012bf01b4c0805e079224009208fcb9b00002080100801ff3001a4080b608034a5018b2c80a61b93180072080067922503c802a081ba13000e70801203d3440006360a2000060801279004adc80ba08006830088e0817608077f300064c8012080fff100059080a0,
  0x800a3d00e57c805208003df03ffc0809e6baf1400840f150400f03ff50c0564082ff7d0000dc8300080e8eb001624803408001af07ea2c801846e414000e0802b33046360801808002f505cef0801ca51c980012077a3c002a03bc40008c0803229000cf8801208002ab0b0474800c0802ae3065054801c08101590037d480660805a13026868801e4fbb7c00de08003a900a35080480805dad00e8208068066470000679873c00360800d8531b328807034df2800c6021ef400360804283055a4080c6080871d00972c802a0800295013f2081320d61f40356081d59f00031082b00800a9f20d0f08036080629f0051b48044261d9c01020804b5901533880540800ac109adb08040080120d000c90803208385c10000d48078645434001e0800a930810408016ce1d8c001408000e9080017b0584bd0066080259700aea08030021ac00022ae68dc001402dbe4003a0804643001b6080f0,
  0x808003000b8880300803b45002c88802c02dc20000a082882b00090c80a801b7bc004e0819d8700096081520801c451ac18c80d8080013d025ff4801e01a6b000a00800eed00b07081260801aff20052c805601a43800063de5140016a16d60007a080d4ab000a34804008396010002c480025a165800ac08000e509d230803008ccd0000c030ee800420801b2506ef048006023e6800560801bef00409c8046080002f54afb080f80828ec50000e080600800c8304ec20821a0804d41007b6c801a080009d066ea8809a080049d003054806e99f3880060080340f001f2882ac080016703c61081e606db4400fa033e10010808004ff02dcc080080801b8302aa3080760805f63001e6c8018579e04004e0800f47078ac8801230d1c4005c08140650003ac804602f49000020803481001904801674256000421b6cb4003e080075140f16080101722c000381d1a700036,
  0x8150430015a8832c03d630014e037a1c004e080014b08001e70accf9002408006a30a2ab0802c0728c8006a080881b00032480020802c090240e080c60800f5900d33480220800371009810805a59562c00780866a0f0001d4803e0805135000610801c080003d224a1880f20804c4b00087480be080008908001f305b759022402c6b000286a5f00000808060bf0004108040080978700021080620fd1bc0172059b08001e0808ec7000a74801208006a10029b88008675158005e0801d3501ed2c80140e8cb4002e044f880002080c72d001a5481624a5490024a08015c501bfe48134080102525398481ce080021d1d3eb8803408043a5000b10806c0822945000078802a053394000865668400220800b03001ad0804a0588d40064c6bf1c0054081d89100017480020801de103a79880360b0494017e0ee02001f408075a100020880220801997002e748014080059500ff44801c082bc97000864801e,
  0x38cfc00540804577009e9c83a208027730fcb00802204643400720b4648000601f1ac00420636d8008c08006fba531f08004080002f0800b88084118320005c1463080030080040f004588804805168800940801993007350801e720aec001808099bf0001d4801408031090012dc803608002b308003cb0106f10004047ad8001a01d2fc0040021bac003c085e267000054808408000ad082704807e1bc1c800fc01ce60015e0850d5b000274830c692d1c003a08007790979c880781af928006849b208015c08001af01f520800a22e054001a08e86800060d8dcc002e6d65f00044080819d002548801608001f3080047f01656d001eba84c0002a080ecc90019ec80067a9a60000e0838e9d00028c80700800653040b6c8018080235100be5c803c080215b0006b4807e080020b03e7c0805a01c68c000e310d50002a02740c003a,
  0x80b1bf002730815e080285d080adc80aecb5fd804d40800935003d30807208001df00b4ac8028080007f6f0aec8024a2d0440068080943f0099bc8034035304015e19cd00007c03f7080038087d5f90000c8809008000e3080045d03c249003a08004430468b480a2083e96b0000c08012081647500078c8030080003b08001671a8615004ebde9a00020bf8e20000a080020b040164803008005abc07cbc8060020cdc00320a5cce1000008804608077c5014e1480e6b5b010013e0811fc00fa081c6d5000300844c1800011663548c0240748a0003c08012af0062c880069795f40112080036d102378807208009891c0ac4800608011ef0f88c8803814c3a800220805b4b0003e480420801c4509cc30803009309000269504d40004080079d03bab4800e0802605043d80801608021fb0284c4806c041ed400960e037002ae0802da10034ac812008057e500755c801c080065b44ecec80ae906720001a,
  0x8001757021bc806e08009431cd19880605d3b18002808114490001f8800e0801a170708a480820800db706b1a8802a05d804000c080035b00b0c480fc080aa35002c048060080e3570001a48108dabd4c00440802e330004dc801c38949c0050081f93d000a3c801622a148000c0804b310007b08038080011908001390183810004081e58f000a6880440ce8700172132624027263290804d20800125269ba4802abd0750001a7cc16c0064080026901cdf4804808000b30d80fc8030080ece7000564802006e024001008113ef0035f4805c080181d000ab4800c06de1400ca0801381001080800e0800ce504248480724b9980003a08002a52464a48020a03a54003c17ca1c001c08012fd02880c801e080148d0da520800801bf500048080cee300014080280808cad003cf080503a90d0007608007d30027fc808c0808d0b000d9c801608036d10104a0808408009770023b8808c080051b027a0080e8,
  0x80044913e3a0800a080ac5b000234804208000c708001a309af3900680b405800b40806d7b0027508040080146b000b70801e0806421000a4480ec080177b003cbc806a08063710007088002080f69b000c5c801e08e89802860806bef0009cc815e08062210072e080c4080132d0010988036080c3e30019748282084af8022e1557e4000c48d17c000e0802db300102880540804bb3004e10800608574c300010c80240a257af00001480a20800527c3fae880f60848cbb00029c8022180dc800062f7e94005602d9700028080011908001c90bfbe10072080098f2cc2bc803608006473c4d10800808008dd4f7a4080180227b0003c02574801500802ab9003458822e0801d9f17ae5c80460713d001380801f750f4ce0817608007c301fe7c812a16afa00296080044300f28c804e0810b5b0051888048082df8000482e300001408000d30800151011e79000a073b6c0006080003508000ad0cc10900080892f290000e880521da0540018,
  0x26793c005a080033d1c5180805c080047f03e2b8809408133d3001aa08014c798f8001008010fd00feb8801808014a102653880020802e850015bc80be09a73a3000018800e080efe9001174801607d46000625b6f34015607099000520987bdd00000c801207c128004a0800a75001f4c801043b0fc003c08001b7011a6c805006ce6c0030085677900005c8178256a0401a05803540016080025102dc6080c63bd2c400125658900060164d90000603c7bc002c4a0b24003008016e100c8bc80960800ec30127c0803a0812f97003f0c80b4080dabd000b7c800c024e34000c08002f9315e7c80b008002a54b7cc4839a1d81a000f20825eb5000094802e080006b0baea0805a6a9b54004408004d50093c4800a0802f45000510800e088c94000a0526e0005002b1c0002e03bfdc003e08020fb001a6880eea29a8c004a0802c9f07ff18800c,
  0x64d574005006da44006065c3fc006a0800043038d4880bc08023a70006b080be082883500026480ba05dd20003e04f2f4001e0805453020968801603d58400140291ec006c080115901444c800401a184002c080703300d2a4807c25866c06ce0400a800100800a75008b38800e5c465c006a083f9230006188020c6290800100a6758004803a098004408000e3915200802408004bd0261e8809008007571f68588066080007f058d5480284a6b2c002c0200a400040bb98c004808000ef2ca18c805c081c4b30009bc803c080871f000c348024242bfc00520800fb3309030800e080172700b18c812008155830008ec802803a53c001a0809c230058d08022546e3400241e59ac007e08000b5312648802c0800251020f50805208127bd0004ec802a0801aff000c78809c382080002c08020b1004af8807e0809fb3002cfc82161aa80005e6,
  0x80015b05acc0805a080e027004c44810a02298800ca080749b003f0c821207bd40001c08000a7080052f01fcf9002c080187f000f108046082123f00072c800c01a094002c08028ed00185c800c080058f02ce84801e1eb720018a08000bf080013d2425ed03b40dd04c0002089d9c3000020805426c518009c083d7ff000680805402847800880917d15000018807208001af01586480028a9260001c0775c80024080010124e76080562151c4004e22aa5800a02fa498001e734d84007808001750d26b4802a0832845000078800205494c005a044720003c08125db00014880940800257016800800201f99c001608016130d9f50801a080062b6326bc80540817b87000124810e0800eb702c708834ca5b1c00392080abc500115480242849a4004c0800cb5013674801e08000c5080038b0132010006080075702ff9480260800e21088138802e08002e72b4f4c8026080ab0b0007008028132b10005a,
  0x80069d210e64809808004270069c4810855cc1c00ac0960b4046a6a763800160801c450090e480a20afea8003c080179f004e308006d0c44c00501588e4006c095bfc0046080003b2d7a40807208000710df9a480301cea4401026d1e08005c08001cf080026501c0c10018095cf970000108004023808003c81f3f0005a0549cc001a6845a80030080029500978880d8080e3ff000748801e0801f0d03043c828e0c17c0049804ba90002271ad74001a08065a500027880060812cd9001f24802ebc98500102080969d010b9c800608004eb2386e080129c8cc4002a0800d3d05e098806e7c26f400fa0f1cc8007e080030526bd1c80d408111df00108480300800a6102033c80220832f1b0000908006c5abac00981224ac00a20e8970009a08017a5005d5481460343300058c1986000563b026c008208038cf01ab508018,
  0x8fd4c000c0806c65001fcc807803d34c002208004c7008a30801808000671193a0803c01e4980018125358002608108df00015480580800b93af9404806e0ab2600186080061fda8ae4820a0ac3000090080107b01c0a08240080098f9244608072080076d0098cc801807d4d400100805afb000b9480360800065037bc0807804041000d40800907002e1882c808002dd080046900c679000c08154fd001980801808009f5201f90805a0801fd300e424800e0802a4f0051808028135cf0000c0800295007578801e04d2d400180803167001d0480ae01c17000f6080033b00edb48014080c4b70091ac80dc0e13cc00c093fe040012080831b016ce0801a1adb7400cc080118302c92c80060816980040080143b0f35b8803c0800ce3003810807a097861300001481062fcaf000a20800fb513c26c8008080591b0004fc804208011a1018838800608007370202dc80d8080692f000334808408002f90435ec8028,
  0x89c700005a08003051a2f748024083e8130001448030080010708003df01f1dd00060801393000e588032a1cefc001601c908004e081a24500009c8066100001f08000972c682101f4131d9800460806b5700f03c805c080ab07000b8c804c080112d014ff480fe0806065001b208028080019100e9d081b008006790073b0825223933402d608033a1057720800601f554001405d3f40016d21080000cc9eb38004467fea00024080e183007208804266abec00ea080177b010ac080040806109008268801206e604005002c45c001802539c005e18a6380036080075796b97c803c08002ab5bcfec816a08001cd130030804e02e42c0154af581c005c04acb4001c12bf1c007a36a468003027993800d207ffc40166080154100313880620365a401a808080cb0019bc81040805d17000c4c804668f9d0001e080004708003d705eced000c27f83400e0,
  0x801499004d70800c9274f8001408004277f201080520801b2f01fd34801e0583b000c675975c00bc0820fbd00093480a01c901402d20808ec7000a2880d008035b704bf18816408017cb1763c0806c04c0d8003a08005930f4c2c821608063c5012cd8806e46d564003c0ce5e40054080229d00fdcc8054080486d00506c808a080026b00dbb0800c0899bc50000388034402030000e080249b007e1480880804fb7001bcc8006080b4bf002058807803f9a800180be878006008036ad023e38804808005c940b3d8800220e2040018081ca7b0000c4802a08000e303c6e080d29b459c003459b29c005663ab8800820806ff5009d7480200804b0700f5b482e20800fb3036f2081ce08018d900691481da08005d50193d080122234bc0052080085f03b5c880540305a0002a0803871005eec800e14eeb0000a24d5cc0038056324003608001b1027b80801c0ca5780024,
  0x80a63d000a2c8056041cb0009a17385c00420800a3d08f928803608002090215c4801e084f5e500003080862c71ac00460800e2f25aec8802a0800a3102fb74806008001cd0db36c81880805383000a7c80160cc828000e08001c9153c8c80d208004930074088024080708d00b800800408085a5000948802408011f50204f080620804db30004ac8088b0fdcc00360801e170066f0802a0952bc008c07810c0024146f54003c08004e185a7648064080012503c834830002fd5400b00808a850005d4811e02b0200008080177704b2f080160dca64002c080d1d700016c809a01de68000208009c7008d2c80524c14300026237ae402ca9536f001fe0813799000964802e0f0438000c08002cf3b05e0801408026c9008f0880481dac3800280e81880128083d57d0002f8802a0d9c34001e08004810057b8803c0801d3501a840800a08038d500786c803e4746700040,
  0x2c595800100b8fc8003c0800161010380802008117a90010408058c8ceb0006e207fa4009001be14008a0800dbd0011808012080026500c124802a37afc801ba4be6040074296e3c0150045c8c03de08058bd0102b081c8080024b032b408040080282101a94080061dbe9c007801dd6c00545de6c4003cd999a4007e0815203000168800855856800469d6a64002008002dd08003f501d36d00280801c8d04464c80309f0b940014080c311001064802808003fba9ec9c8006b8b9780054089a29d000030803c0809deb0007c8800c0c7ce0003e02c78c001608059e9001488800e080065500de7480160543300066bf2fbc0060081a11f0008dc804208001cd13afa08026aacc5400ee0802fdb00c91880a40800d8b010ab082680a3020032c097d6800160800551079b0c801803978c0036080818900678080381228d0000a,
  0x445500018385d40002c080022d045c28802a022c340076037c98008404a8e00026b7fb6c01c8080f44b00032c81bc080555100229482a6022100005808010a3015cf0800c8bf8a8002a03f75c0002036020000a23f4540042080064900f7f8803008004b1003168800208000e5164b1c8016080322900073880022cc8f400940801d09000e7c80421c0d88000e0804a0f000f1c80520800805018228803205cb6c00100801813081eac802a077d90001e08032ad0004bc8026b429180052080179f01c9a4800612b2c8001a08021c10a3a54800a08d738100003080ba080023b02187c8002080922f0016788336081399100013c865e3d0a70000e12718c003405c97c0002cde568007008009a90142c8803608001850800313016fd5002a0804b8503c168802a080096b004fbc803c09a44c008408b71c000e69b0c8005a0800d010042348036,
  0x80014b02613c80182d084c0024061be400cc3f70d400020a5f4ab00000886d2091a8db000014805208008dd001f8080ba03bff4003608053f3017ee08008080015d3dc75080489f280000240801b37135418800408000d30b89b08078029dc0000c213b2800b03b94f8000408007610039c080a80464d000380a67800046080021d80b74c800c100001f24b9f48012b1b268006e08016f901181c8064dcc3a4000e4a98e80010085128005001ac1800de08013d91b35b4804e2238e0003c11e718004c08007510045f080f00807c8b0016b0867a2d796c018406a824005a06f540001e44f6c4001408041f9016ae4801c08046cf000bc480780802507000a2c804201b870000e08199f300019c800608007d3008be8801c0801b2306bf1080600841aa90003f0808c0803079018368805a0872840024096e62900001c8006080032b03ef308040,
  0x93030100000c803e080088302987882c408000d3080025f028ae100123b8e2c00400f7cd4001e02b440004e1c55640030300714002acb9eb001e2080a17d0019cc80a80809f89001ba482fe1030e0006008016690011a080e4080159b05ad0880e40804f670002d0800e080122b057584800408177dd0003cc800208167ad000398801ecf425c0066080a0390001a0803411a10800068eefcc0054080f6350052a4804a2d99b0005e2bf884003e17240800ba22eb7402f2081348d0002a081fe08034c900be5c80bc27100400300801a110180c480182ea7a40022080138b00ca38800606d17c0038110f6c001e019fa001ec92117801001572180024359b80001808029ab00075080920a47ec002401b5bc000a080003b054ab0800cc427f80062080049300832c8022c5ac90003208006fd009ff4806c029804004c,
  0x99d14001eaf8d50004203d38c000e060350000a27b1e40026080065501d150800c01e56800a80801a870121d881ce01f15401aab1cb3800e83968b8016a1ddfa4001c34ae2c004a0896821000068801c0806e33002f10809c058938001e0dfb6c0018080aa7100888c80320d0c480012037bf40012315340003408003fd034b48800c721d40007e849fe40036081a17d0010c8804e1874dc0044034b4400040800edb000ffc802a08004a900ac6880bc3014e0010014f3a002c6082656d0000d4820a0803e0501e8c080520802fab055be480380800f4f0911ec802e038df0001e2dfcb4003809cfb2500001480664bcfc80024081411f000110819c3f56880002705dc400121f8830000abcee5400480800fbb120864800608012af1017008060080010101b2408024022038002a,
  0x80bdeb0018f88108475898006aaa38bc00b6080207d0273f88022083f48100006c80180816a9f0000e4801850d744004e08001cf027a388054080014b0b628080a40801d3904e668835e0800f0704ccd4801e0801849058d40807208751d5000084805a0801d75000cd88026082b9cf000194802aca1ed80024080e6210008c081360e2dc4001e08045610055c8800e7298bc006013584401600cf44400060da1300038081a91b00010080dc090c5fd0000188078638598017005a6c800de17bec4001c0a95cc002a0802239037470804e6a94340030028dac0008771f1c0010080025f18dc448032044420008208001613bf874809008041cb0016a4808c080220f142834820808014750029dc803c08007eb00941480060832f51000330802408009890046c8807a0ef17c004e080993d00417883782a04a80004092d00002005a340001e01c45c001c,
  0x818e9b001a448040080217d004d7c80a20800f29003c308006080b8cd0059c4803222a9c00022080199300222c802c081aec10001948036080020918edf8821408c131500009081e625a01c017601cc18001069d278000251bc6c00460800e4b0f2da8803ccf77d00002080008937ef9480042d7e84002a080015b13b0f08048c407400116080b4e3001e64823a080043f30d5e0823e08071950049a48032ca8040003a10b7d4004408067270003d4800c08038dd0030dc8016081539b0001808030080ca5b0022e080120801a4d149b8c802c444e6c00220829543000060802c01a54800d80327e801ea025614000c08023c5003ad480120802e79005b9880a4456400003432227800aa02f87c0258080931f0003ec81780800e275f6964802c0450bc0024080035903b36c800a0812e270000f08198081790f000240800e081707700096480461fe288008092f8d80030,
  0x14eca4000e080071369c7f0803011917000d230f2240006080128f00e5a08040423c60009608085ff00036c8026081f039001978801c0240f0003804a2c00010080204d009060801408011d700c8c88036066fdc0018b188b40006d483d000240803bad017b8880de6faaec015412425403440f71b40132dd517800040800139329670809614bbb4001812a28400080818a4900071c80300447bc000c07c20400dc08002411ab7c480120801541000ed0800e080d6e1002ce4801e07f678025008003cb0118f8809ea43b6c000698921000040241c80008080119b004c1880940ce9d000920826b6700100c8040080025712bacc80fc94ebac0104081d7550001cc8034077c4c0074082162f000b6c80041f90d4002a03d1a000c656f5140032c87d3000f6080009701eafc807208008ad0205a080f6,
  0x80b56900326080480800b1100d9d0804004359000ea3a209c00020800cbb153f88801e0803c01008084803c0360ec00160800565006fa88014027e3000300b9d70009a080698900249c81ac0906ec007e08431810004a880423297dc025601abc8001208003734ad8dc80360484380006080005908000a705a745001e043800002aa77414004e02f2b0002a080025f03e334803e08b22b30000408024cea9c8006608031030041ec83d602ad8001aa01ed5c006608001cfa3b120800218f944001e22ece0017a080458f005aec80060801d7b150ce0800c022768001608001e7011a3c800633ef7000b02329d00028080015d0146a0804e08006bb2196e480380800acf0262548006080357d00b6c8806a0802329001464802a08004639d37a0803208009ad4b380c80a603be5007500814cf50004b0803c2e2c7800c01a2f68009c080006d1efa20802a,
  0xa3218004a095e64004e080c83f0005c8805e08000fb41cd9c80620800fb5002108800a080044303c714804e0805111004f38802c082ba7700086081aa01acd40004080163300597c80383006c4005849ba5c0024083a38d00005480680227ec01b005af1401fe12acf00264080025f0269c881b608006a300260c801808083b1012e3c800403a374007e2717e8003204214c000a080005308002590632d100180289e00014080230b001f88800a1ea55400543d0ecc000c08048e50055748072080b1e5000300800c2e5108002a0306cc004e0968e8000c080587b01c9208048266e5000320802c2f004154802207d3b8026426b560012c08000e935f868800c163a7000060d2d2c003837e9c400120825fe5000070805a23f00c004e021e8000280800137080025f055d7100cc029028003208064270031fc84720803ea1000cf08038,
  0x801813001cc08016080023300f4448012080033b0197d08054033918003c08001df42dc5080c208011a501a2dc8136081ee170007e084b0080ce510001808126607e0c0012080cb590013b08080080025f6288508042080103d00163c80240800de70055648022080047f32e200804e08002b304818c807e1b36d8001408076df0002c0804808002dd03bbf08030ac99d00024084aa5500003880a608000f1011b5c8008080235300e30c809a08020510cf798802002bd0800a84e4ad8001e0db4f4003c1d18ec002e080585b01879880661bafbc0020043b940076082cea50001e081bc0800aed00691881a014b83800480f8bb8002a6d7d34056a0800aab1828108046080166f1e585c80620896b7d0000e0800404be5800020477dc003608020e7001ee880340a8fc000ea08001bb06726c802c060f8c001e705e48000411cc70000608015c1005094807e9a64e80018,
  0x84b1d500005c8036080022302b5c880060801e4f194eb4802808007c305ae94816a08007791ace5882bc1527000030200be0009208267c500056c80dc0a2374100000c800608000e5021228808a0225cc00860800529042cf880060801fa50f88ac801e0802f27001910801e0801247007604802a41a8c000e40a6a7801bc080044504b08080ac0ebb480060834bb800440813e650000e080641a701800360800b7b6ecc1c801a70b74800840347b0003408002834ddaf880845db70000a8080010708005cb01911102c410000476afc98821e0cda6c000a0dfc08000808003376c4918803c08003f10351108054080d9f70001e880f408004810c54c0803c0800f0d0022c881b80816e71000128800c645dc000b40800e4b0102e88034090a807000030808c07ae4801860802c230051bc80300801cc90ad6ec800a080006b0800257029ec9000c080510b009cc0803e08080db0093ec801808047fb00122c800c58465c001e,
  0x80605f018d74803033ba6c00c00800aed00c11480240800b5d00342c804a4ecad8001e2120a4001c01a4b400c00800137070f2c808a03066000263002bc010e1b44f80136080071f00afa480560800cf70957a08024080035f0062988058d8e3b8001e052164000c080009703aaac801212a3b00018196980008a123edc032c4dfa5c005a058820000c1ce6880046080067f00a13480320802a9700e1688004083209300081080180813e37003960807e08011f52ea844802008001390df37c808a274e10004c04978800680803e33020e78807c0e5d7002640801145001a88803205e8c4003c10442c000a44da38004a08131a10002fc807c080160704791c8066100001f84f420801a5d9f94017207b8b8003c08000ef0800427017611015299c4b400e208015b5001b18812006f3480048082d57b0000a8809ecfe8f40024,
  0x149ea400920800d030405b0804e0800175018cd480160807a0500a6688002080057701c754800c0bdcd2100000480100803901070134800e08083ed0003108018c2be40004c048df8006c080b687008b5080140807a1500021884f2a952ec022806e38400b408001f701aa048046080683900690080180800b3f04005080e0081b8030002b080ae080067f09ba1c808a080024101f720801c04f48800020867d1100015480040800f4d0023ac803cb5905c001405255c00041abf1400060804fbb000eb88006080006d0ae81c805008a4f2100008c80660806e03001e708064144f48006c08001c912d3b0800e09580c00d008d51c00ba08000530ed5a081220809e6f00f0bc80e20284e8015e08001b70f54bc80fa080025758a088824208021af00efb481560817aef0003688114080265901e41080de080024102c1d4800608051470023188004080021d52e480800c08031ff02c1d8807e034fbc004418e6a40040,
  0x817fd1002688803025df28004e0804be902a9e4806e38c9200024dd07280112115fa4001408021590b694480040a2051700000c8062055780007c08029210b7768825e080a65d000294830008029a7000aa480180804f63009714803208006a11d68288030330608000c08328550002c080420820dd10003f4802a0e9d68003c08014e303a4308018080074b013b40803c3716780012080022d00d6b480820801db302af6082a8031f300010536bb0000c08089630145c8804e0b4a5c0018080124700aecc80440802e5700f244801e080003508000bf1eac5900dc081315d002c10804e08388bb00018c80cc0800089055c8c808008044a5000794802a08004cd04e398816e982c24024a08c382100001881400800b2d0f653880180802eb100227881300311b8015033e38800323f7f340034049584001e080a5530014a0800e27aef40100335f7c002a082265b000090829408034e1016bd8802a,
  0x815e51000c50804004a6d0000612c8dc00600b415c0038412364028e08000df0569a880ae0800fd141798c80de080268300898080400825bd3000c008006080094d25191c80300815bed000bc4804208005f3009db0803c09b1a800180801ecb000798806e082fb4900004c809c0cb95c03240804a6b000b14804c08017b30011c4802408004c103c21c80080808fef000b8c801608000b508001c1072ab1000c0808f3f000ee8801e080949f0001ec800c08010c10020648078080284901176c80b4080035f0800409005e150032080f4a300012880421ca854000a028f50005a0800503a6bb34802a0804a7d00343881c421afa00334cae19800060800de5022614803c8394240002bad610004c082728d000288801459fb30003c08b2acb000038811a030a0c003408008a50494ac80084a5a74003422c4340116082f0e1000118805233e31c02a0080827b0114fc802c071b3c001e08045d90003408004,
  0x10f7fc007238587003460813f6100042c82280803dc900072c807e0805437004a88801808001a3029d48800608ec5af00003c80b4080382100549c802c052da4000608000830541f08048080f0c5000160801e080e717000e8c81140800cb301c7cc80c02b4314004e083594b0000e08046030bf4003e39348800700803c4f00bd48805c0800101080011b045ac100c608086c00ee8d862800080811be7002948801001d5c80116706f6403f4080025f006fe4801e076ab800860d4144009008065fb003af480286f8f3400020a34180004060a500098080147502c420801c080055700c25880200a9e98005e08009f700992480320800c83001fa8800a10a2ec005a56a0c0000e080268f003ab4800403585c007a60c388007808009a924e3f880a82348180100270d380078080d1e30043388048083a00300043880540569400042080060704ffec8026,
  0x99495c01f88c44ec01980824f850000b4800e208a90000608009f701e6f4803a08011a52a7b30803e080673700026c803a02e44001ec058bd800260516d4004808000c503bd94805a08171df0002f8802a03952c004c1c377c002408002590bb20c809008788350000248054031f14001413bb3c05260800d2d013c68806e0e13d4006c27dc7c000c080bd9b00015480180800a751b62848046044fa00074052be8001808006490041a8803645cf14000a0806a07002808805602369c00a823bba4000c0e2dd40012028db00006080d6030001ac805a01a870000c0806ccb01056880a0080013d21e5f8802632cd4c002401f4bc012a02289000aa0800cc7016eac800a08000ad02aca880020222c4002801f08c001408e8655000034801815d21c0004189c0c002a02f9a0001e081772b0000cc8218,
  0xab388f00000c802c080019901c81480100801e71023ff480062da050003e0800ae506ad4480102be62400a4077c9c01963befe0000c01add80018080037102f68880a8080026b01bc78805a0800ce5005f4c80120393f000a243eda400de2d3030002c02e7180010080aec5003eb880500804c2d004648809c080005308001370e70e1001e21569c0028080184d1f16ac803e1890b8009608033a3008a1c822e081985f00181081c6a2eb8c013e3d5c78002608000ef080035b01bb5d00120b2388006a9377dc03660818f6b00031880060807f630005dc80020c7e6800e4087f23b0000a0801c0800a498bb4c8800e02efac001008000c50800329055f5d001e0800eef122a3080380809e8f00038080b4080cd9700014880e2db117c011046bcf40028080100302d1d48026080037300d0e8801c0803c89038ee08014768178000c45f6a0005a0437ec003002c3140190,
  0x8063ef00bd2480663bcc58000207f50400d2080037306d660815408000ef040938804e0805c6f01e00c80565e75d0001813a5c00030423ce00036080298f01dc5c802e080065304a9e8803235094400c024f6ac02ee08ad30500006884c24c6fe4000a0802a83001a40801e08002570d33ec801208023f30039608024bb02180012066dbc00020ac4f0004c08112ed000d98808a08019b5009bac805406663c00060834f09000090800c025f0801340800d813f21b080fc0803071028438800c08006d901d000801008001151db9e0803cbeb22800020b219c0040082374300078c801a5621b00058025e00004226eb9c006e0378e0004e080014b034444800a08000e90494108012080065b04a40c806c50cff4008408023450078b4801808001e746ebf4807e08006f7b8ca4080180811fff001ad0801208260d7000114800c080266900246c80a80365dc0048,
  0x80004308000ad06cdcd000c07d0e400126843b8001e75b1ec002a0800ac10105988006080015b010ae480d67da6c000060807b71000b6481aa080006b08001b71558e100120802d3b000aa480080801ddb009754801e080069d63475080640801433002aa8807a0c58479000004802a080013db1b620803c08052c3000428802e2d20940102442e7802ea45304c003008008cb72d63c80060477b800720803085012ff4809c064e04022008e5dc5000054801401ed1c022e0965167000028800a08001df1c3e3c801e3540a8003c60b3a00032080006d08002a1029aa5002a0496780010085f4d10000d8809c080101f0968d0804208000bf02504480e60689c000220800db7296e5c804405acdc0030080df3700193c80160630a80002080808d000c0480462c04180180080e789005538843e2214fc0062886b88007625335c002a080189b01a5c8805c07f6a0007e0e82c40028,
  0x8008e96bf1a8809c4914f0002408004072eee88800e08551a70001c4806a080039701fc98815c09030001d618bd7400880800c77002c3481320d47600048080014b02c6d08044080003d080005906e66900f0080051b080065b003099001208013ff025b7c802405ee74002e0800425421da0802c54bd28003c08070f9000350801c09f31800021bd8ec00ae080103904ce8880a6155c04023aadbf68031e0805d5b014d548006084eb2f0000308018080980900dc8080120496ec0002080382100063880060804bdd0044e4802805bfd4009209677800180ee7f8004616a7cc0002080013d09f128800c3ccb0000d80e47d00034080016718ac68c08c08004c7db10f08048081839700274080600801e3d002680802a0f3304000c080010d080012504206500060800f4304f078800a101c34003e32d4a800be54e55c05820233e80120053328001a1567340060,
  0x86e1eb00003c800c20d4a4002a081a173000e40800680ebfc002a081808b000420802aa173b4004e7afa900048080be5b000360801e0800da3829ee480ae08000b52685d8803e08005a70d6cf4800408001b7d4fab4803c0800139080015d04ac1d00240809cbf0025bc8012090ae00084020e68004e0809f4300114c8426080009d91dd9082246750b8002210e42c002002a0c400185a6dac00189610dc00303a00fc0004084aaaf0000cc8036080652f01ca1080600800649013a70801a4792e4009a50fa18002601a56401180fc744006c46fbcc0200080de0b0008bc802e034f3800f208081b300067c8078091a8c000c08023f303fadc807e459130002e0804b0700f90c80680d73cc007e082f2130000b880040800b8d138c00803e1d25a4002801fe3c00120800061080009762dc3101a008037df0004d081bc080b98900b00880c45ae6d00054,
  0x9b4998006c95d460009608002ab0cf6f48052080610003c0d540800bc0875df3000020802e08001e708002930219cd002601f11800a20e54ec007206b9f00052080004908000ad20ae050030080149926b1f480380802ccf012934800a080509f0003a8802608216910001b4802808006d3003774816a4826a80072382ba40018080d5df0002b4800a1363b0009808008ad0d0c40801e063794004eb4ee58046c08001eb014b508006080025f090a74804e0800133055c98803e080127300337c81da080014b08004d502e70901da5371b4002a39d2d0000408004430cef5880180801345054dc880540861ac5000150804408008230994a88004085140003639ab54006001c644005608000490b62d8800c01f6100076ac7844000808078a10032bc80a0080977f00687c802a01a7c0002a0800a6708a8c4802a4442e8005008004c1068c48802e09a074006e080048b012340800a,
  0xac08f00014081628003c08000250c391080dc08009050046c8804e0802185012e348036080026b0800377008791001226ebfc00480801db70ed1ec802a0409f8005a2e2bdc0032091030000a08005a700b8bc804a08544800348e38c00066080555b0090e48062080061f006130805e0206c4002c02e7e4004802380c002a08071ad00077880b208105e900120c81b20800b571ebff0848cdd1b7800600463b800100805873000e88804ecb1534002ccc84ec001e08024cd0032f88160be0f9800743705a000940800f53050ec880380802573000b988028a75f68001a081738700017c80160800233276a08800608004434de65c8020d13ef400b4178e14001608019ab035418800696fa5c00060319e0001808005d51f9110803606e18400380800409003c048048082dcf5000604810c4d26440360084ace70003248222080cf9d0032588098,
  0x8021490053f0804208010252630e480184ea1bc0028103c74000265b38800580800335153a98806c167a600072080bfad000594802c08029e90018a4801802b72400c401c65c002a080047f1d2ab880c8080016f017ea880e80800ed50131e88014084de3d000250806408001334bc3488002081f3cf00012480460800d2b00484880320800269013fb48058083aeef000234835428a5440104080051b01c5dc80ee08005cb52f518801404f3100028080008b045660807a16d1bc015a3252a8001451b530004022dd90006e08006f701693c8054260f2c011e08ea5230000308056b0eb2c00de0810f3700063880481bc728005408047050413b0802e13592400180801529006abc801e178128006608003a103b22c805462e0ec00bc0804e530275a480a8080021d03d7fc82760b2fc000760801a930009cc819a08001251d822080340541c8002a083b3b90006fc808a,
  0x803c6b0348488042081e6b90003b48002080003b080010f04844100a80847b070000b0807019b27000cc032328001e08000d30bc334803c1719540060080d3a50038048492190e6000020801b9d002084804e0800ef90017c0805808028df0605d0800e13a08c001208006491c007080041a6fb800802fda88002408029ed000700802a06c854009a0801bf7006858810e096d44006e06a780000a080071f263cdc80e616b6a0003608070cf000f7c80180c99ac00060877f41000128802823236800ba0681cc00140800f250027f4803008001cf057f7c8084094aec003c080580d008be480c4080004f26db1c80bc02aa3c00160800089334500824c080086964d2f8803c070830005c0800c9d004df8805a1513dc02e623314800080800cb313d0088030780e180052080050b08703c830e21e8a800fc0801b4707f1f080060541b400040a3c0fb00000c8026,
  0x3778c005a0800c61035da08004214d88007204746c023c1d7e840018028aec000c0810f7b0009ec810c0800823002e8c802008084cd00260c8036579650007c08007e1002a4882e8068f580006080526d0296f4801a04a09800100cca3800680800a97d24c2880f63108bc0012080da1d00024880180a5765d0000088066080a5530014d4802208059bd0078a8802c080594b0013f080d008005f32dfff0802c080cb050006388028176328002c099c7000100800683010a10800e01d8c404f608036cd001d28800c08001a3017610801e07f5e4005007c2a40084080057704b8a4800a080015d24b4d88044080009704ce5080360800c91002fec80900797b40034044bec0018052344007428823c017204d58000960803ec303852c809004abec0026af518800e80802cdb000588803202ae8c000408008bd00243c805c0802fed0278448016,
  0x80035f00a898810cd25a30024e0800e59013a3c807e080195b001378807c752f40000e0ad254001008039a1000f6c80ae08007bb0e8b1881220b53cc007008c9ac002c48f5d4000a08001cd08003b30390d900200801b651fe758808e7a0ab4009254bd08020808008f9011c2880900fc258006e08bbbd300004c80e808366e300009c80da08002dd06e78880280800bcf005238805c1e58000004080028304546882820807133000ce4801e08051a3000348800e0800239080026504567d007e080031d00a1e08004080011b172ba8802608d946b00001c800a3b80c8000208021dd003254800608b70490000288046167fc4006208136850004a8815a383a840050080001d08001df3a996500e208000a7034bc085302543200010082e5790000c080060802a6b000a8c8050080019100d5d4801e1e0b18003c08018d9003160802a08c7f9d000094801c3082d40018080025f080032b0088ed0012080139100f600801211f54400a4,
  0x6b120002a7d1a9c004e08205c3000af0848608c89ed00002c802e080a4630004988060100002570618880720800fad00579c80360806415001488804808003770a09388194381640002e1b1b24001835d08400320801583009bb0804c080031330b44880aa0a6b1c00d2080038f18fc408084a4e76800060805b2b00acfc800479659c00121a9a0000140800047080006104b0c9000c080094f1a744080340800449061428804204a9ac003c0802773001b6c80307fb81c005a0825d2f000108805a8780040032021f100178086a7cb0000c0829c080027704d068810c0800337004830816208001010d44848324080582b006624800e01c798006408017cb00a20080088129f0001608001f730bba4801a0819ec50015b08024058268007808020ff0ce67880361e90340070080025f15a98c80080802c81000c748060080521b007294804608010f101ab5080c24512ec00400800b292abacc8062,
  0x8014591684b080180800373027cc0806c1900f800120801c9900f834803e0800185080040900adf9002e08002bd850e0c8002080044f86a448805a0800313040dbc814408337db00019482f4080013302d62c80160806e3b0055988030049bd800c6c5379c00fc080005308000e306bf950012066b10002a0809c5f00909c800208036bb000628801208008a528b25c80120d763000100811d3b000810804e209c1c006233d1f0003009e150001e0b461c01182cd87c000e0800f5b06a6b880c40800e87265080812608001150133d481e60800fbb13b1f8802c04247002629154d400fc0801ad5079bb4820671a21800a81574f8000a080143b00783c80300823e21000bc4800c0ac8b4002608003ad15d5a0800608000d3018094801008018d1060144800207d3900034080af09002a188092080040708006b9006d9d00640800d3d01cd7c8078080109d0049d48026058d60007808000c702489080340a02a80014,
  0xb27458000a05b35c00360800047080009704a419007a0a2ddc001c026694024e2cc8c000400811c3f00024080060803c5301b2dc8036080004f04a5c8803e081152d0011a4803008045d9000f7c821a06bb9801340809631003fd08010071af0009e036cbc00c4080fe0500273c8006080189b000de0808a080db910006e4817008f0d8d00001480f00817d47001f54803c08000bf27f1dc807671f208000e080050b21f40c802e259c500168080044f00b2e0800c080071f12dab8802c080013300f85083480800295006460801008001670198c0801808007e1039570802c054e18000a08000bf080017b0dda25000e42fcb80058067548001e0800053034b84811608011c50033108064080059f006c7880a4251da0013608003f504b0e480420802b310016b0810a01e74c0148088bcc0008080184301a9b48016041a30010a08004ff006de4806a17bae800bc0b719002640c8648013c,
  0x8016d3008c5c803a080005329c2b0803008001752282108012080093504f4dc800601a340001402dc6800042fc610001a17902401844ad5dc026008004cf04efac801cd1cd0c001e08025cf08e320801e0800815062bbc80e60d1b18001008059e30005e880606b8b18000e08dafc00f40800301101c7c80780719ac00740857781000194801044997c00261beb700070054e700062493afc008e06711000320806751000f6481ea100002908000b3112c69002608009a9002644803c08016e500373480062f54f80028081f553000498815e02fa7403f61e5750007e579ee4015a080003d06bd008048081fa4700021080064b4aac002a080009508c73080540800b2d0102d8801e08008690065dc807e4a1e100008053ea000240802f0b002258805e08ab1eb000024801429957c000a080012525ad60801e08012b900231c80b608018c1014fc88018,
  0x61a70003e08218c5000994805808047fb00aefc8032382e2000242c943800160854ec900003c8002055228005a599074005808a695700003c80f2c4bc2004cc08008210f09d88162080002f26d72c80180801e710135fc80240eb644001a0800dbd001388802a27386c008208027c5084cc0802002ca800006080006d129ea4802810809c003e1b4da80052080260f044acc80142baf9c011e0830dd90009608212080011bce8754805a57a50800180809a13000bc880187bc2c800289e1ca8002a57f7ec003c0800db70025bc804432be74006a79e0900078080483d017a00801a54048400520804d29040638806208083d70016e4810e1f452800e4080058f05638082520800359006afc81aa08ae980010080d6430001c8802408003fd66ed60802a1c728c008a08089ef00052880a41298b0004c029bf8003008006cd01e8b8801a,
  0x1a2ec00300a8f9c000608001d36adc1080a409ed10f00000881547075e0062aca218c017a082d88000e080157f00c4ac80121b4658001e07e61c000a0a651800bc092390008241487c00420803775060738804e080042500ad9480260800e9b00a820800a06d1dc000814c234000a6f17b8000e081003f000d24804608017a50d038080140802ff50a36a8800c203ec0000608000c1080058f01967d002a0800a63107f6080969d8ed4008a08015f700f0a080ee0801d7d08ca9c81bc080c03b00018c801e800c7000200805c33004eb0808a08003f50264d4801c03fe1c00120800283008be0808608035170066ac80e808006b9008f0483aa3f1df000e808043570056a0800e195bbc004608002bd009cd88014080319f005ad0803608032f307f5348006080f4250000f880040529b00044080092300b7988136081cbaf0001a4813e73b42000020656e40016,
  0x80215b03002480569aef9801260355cc005e2779e0003c70cd2800d4031d80007c0a7ad800126cff3c001a0e2c10003606d174003a0766b0005c0abc7c3000008801e962014001e0805671013b20801e080076d00b18c812c080169700396480a2081cc9d000478800a0826fb30000fc803cd8e694004204bac8003e0c497c001c159fb4003e080520901e5a880702d4c0800fe080071f02b97c85880c50cf7000004805808012af00302480960800419246b40801208033a3020c4c80202f58940012080277f0d34c8801c080b573005e80802a0802e93030b4c804808016cf005694801e0808fad000ea08062080015b076304809a08723d700004880140811f0b001fc080040814d55002fe880d80962553000018800e08006651e9154804208007cd145478801c0227700060254f10003e17285c00360800d0100b588800603c5140018066dcc0028,
  0x8000b5080025912a7dd00360803b2304bcf0800e0800dbd0010c4802208000c7080018501d19100780801d890311408044080043f0800517003f990048080086916b0f88064080089b003c60805a087dd1700017480601e4df4000c080370100a4c4801807be7c04c208066e300606080f62260740078080e0f300024c801408005bf477a3c8060478c24003002aafc0078da0f440024080164f1337bc8024080013900bf8c803054df4c00a608003d7024a50803844ed20005433a178013810182800a0089a22b0000788138089e1ef000018809e08000613448c48004080538f00a044802c080095900236c800631b310004602a6b4004e058a88002006ef08007e0802d4d00f62c83e812609c027601ae500020080147500c190806a2f892c002a08018070044e881260807b37001944800e080b17f004280803c0c128800780803e810033c8802a0803bd7016e04800401e87c0096080024100b7f0801e,
  0x80059f45cccc803e07283000be0803661000a8c842c924fcc0282080044f003c7880085d7318000a1bfe64003608016550283c8808009518d1000028813008013f9014838803c080d973002f70802c0805f270003c880b47905100018033dc000284baef0001408391c3000058801e05f60c009c3930f4000a080022d2c55c0801e08019db09fb4c803e1396880004024c000038080033503719080180dbf200012080252703a0b4801c080002bddb56c8096080025f064a2880bc09b013f0000208162080ff9d000ee483527a0d18006e08008291c4c3c811404c8340126080020b009b088016080069d0071f48068080012500c334802a105518005808004a30bc388801e0800cb301f08c8056065240000a041f94005a08105f10010f88042081b1630000b4802a08004554465e0806c080365907f0f880d40804df903c520802a0b735c009a08118db0005e8817c080244d00dc608052,
  0x8002570657c080500800d8b01c52080120804b59000dc48066080005311ca10800a0800f6705490c800e0ac7800060080008304574083b8080211300093081a0080035901637080060800fd100cb9c807e0800cc7047a68803c067cf000820800a5701d57480a404d9e4019001f8540042bc8860005a38c46c007a1ae0a8002e0800425072804804208006c502db2880ba080080f05c79c80c009366d300000c800609fb33b000018805c0800be1025c60804e08045050492048006080099b036d7880a801f6b800fa09d4e5900000c8056080011908002410f90090066080014b0221b482700f520c026a08012b300c4588048080149f25e08880461dc40c00062c1d20003e38b4bc0012080143b00b180804087ba00001e02cd540056080093501a51880040947700026080008304d834805202bc200024852d9800ae0804133009444804e080119b0106e080740802303012f8880043d01700042,
  0x100003d98e480802e7721f4004e08007cd0073688014039820003a0e0c7c0098080524b00263c80ca0800f0d08e758803810286802160806317006ee486a0080050309a86c8012080205f0cecb8804808000e9017688802a21183c00140813b6d00284c801204503800369949ac000a080636d007a88803c08001e70800295042f01008c9e3e88001e180001139d3dc801004c02c00360800833004f20803c426c4800b018c47800300801af30751d8802808001390174488036080082100ab0c80320801c2d000f58807608041f3018114806eb9aa0000b4080ceed0015688058080215f00664881bc9c8bb002c4081b679001e788026080156b019144802a0e4d1800360f79ac00060e5ab00036080444b00757c807c08435400aa080035500e698804012fac8028a58c0340028352e84006014de3400200818af90001cc800a08000bf0320a080480421b000a8,
  0x711b40048121194005408046d301992c803c080413f000b1c8024080405d0066848014820534007c080bd1d00339c80480800f471623e4802a08003d13e979080e62b072c006c0800a7b06889480182793d4001c3cb9ac00b408019ed01c7c4806c8464bc00080800d8d76f8bc80dc08002570908f4800608023830011708006080055705ae4c808c037c1c00460378c000e408000fbbfa6d880ba2b2cfc002408117df000ec4800e080079d004fa0801c15199800120800f95002d3c8098355acc002808107650000fc8056080132d00ede88118269f28023002a93803d80421b8000a08011a700426c802630ae58005ac3139c000a080020900cb70805a0807b8b0003fc80b4080045507713c8054af7964003008005b31fc9148008080b58d009934801608036af026190803810bbe000040c65b80038b486f8007205b37c00280805afb007d1c801a,
  0x801f9d001c1c802e0bcd900008080881b003140807008001071f8f60803c080199706c6d880020803d1f03a564808805d204003c08062510007ec805a081bce3001818805c080049d04349081d468a488002e047394010815081c01267c5a5005c691751c000a08003df00bc70800e0800f5b271214809407710c001208e1e8002a0800a3d02486480024c0250002408004eb1e34588058080003d04b048800e0b77f4004603f3f00038080159b0dcc608046080013d012a44800e33b8b800121bab3400160b2ed8016a36ae2c006a080002b080003d2ed8810062cd150c00522a77b8006e02213c00480b18bc006a08000ad01d058c024238950007205e01400320284a80010080061f00b6888036080100303a04480b60800e21008110802a16333c01862408500498080961f0018408072a414b400101a0a240018,
  0x8020c30033b8800a58a034000c192804002a0801549151db8804e0980e23000024803e080909b002ba0806a080194500fa1480680802ecd0424048270073a54002e0800313114fc080f0080014b00ebe0801a08002f5048454801e0cfdf000fa080013908001df0a7185005c081e8ff00038c82e208001d346348081ec0800407005ff880420394640004080975d004824807802208c002a080fd31000288807261776c003608003594183f880120802ea50015548012080102106f240809c080074f759948801808009eb0b19a8805c08000f10564a0801608418cd00009c804408082b5000f8c80c608010b10278e0800a03b7e4000c08b270900003c804e080028101d0e8801896df68005650770400c0080c49d00094c801c46d48400600a18bc005401dd84011c08054eb00ca4c8210081ffab000e9c82883863d40048bed00c003408000e908002ab071cc5003c4f1b14005a08000fb080038f01d31100e4080065b0c9978800e,
  0x1f65c00060bdc18005c10370000840800f0b3d7768809654bffc08502166fc0074042c1400cc0836ca70001dc803a08026590190c880180677580044080a52b000580800608006fb04258480100803d1b06021c803608067c1000be8800e0821eab00073c80160800af1030420805408025cd01b1f88020080002b1ae2f880a8080004708000df1769f9001822e578003a0805c09000474802a08c365f000090801edc36d40030045f9c00901379f400320806e89004570801808016130390a0828e0800419010a848642080038f006f808054a06e980010070f380042080055100d3a4801471767c001608068ed0002a0807e6d089c000208000b308001190f64a10034020d4800240801c4501dbb0805a080017502e704802a0f1ab800b60800dd503ccd4801008f92ad0000548006058fb0001229b614000208004a3d840d8802208007570229a4800c0302640050091ec9f000014805a,
  0x629c4019a0809d9f000188803a2c156407464719e80028080036d7fbee8802008008e929fff8809408016db0727808020081b6e90004c080280df350001e0803fcd0042fc80ba0802813000b40800c08090b90014e8803e080277f00061c801e100a50000608328d5000064801e088ce130000288028080284902965880140905b0006c0b1086d0000088018158528006a08490b7000084800e0809f0500546880100810d2d001e18802408003770160b08108080dabd000840824008003d101cbc08342100004709729c82820800ae562d88880140796d000725eecf4000a05eed8006c080e15900714080200800cb309f70080120800757010bf48058080062f0175d4800804d9b4005e6bb260003c080378d00745880240801b6b05976080140801933005f0880180800b3f00daf8803c01f390004208003d700502c800c01af2c00160804d0f002b3880080b4898000c0e3e60000610f6240088,
  0x863a6d00002480323b457801fc02b3e000260805c2f0019c48018107ec4008a0803bd1000f50802a19b454005a082b4c300033880be04bbc4002a0809025006708804210a87400024397f0010e02e90c00160800fb3001038802c0800b65007e5080100805d670178b0801403bdc8000a0717fc003804fd44003a08006df002e50821206bf8c0078080dec01b40800209080028d01260d02de0808d9b0027688048047f680028080a7d7000168800e08047fb0008ec803a0804087002b08809608303af000354805c080314500145c805e080013908001f301567903080800e8f018158800408046c9000750800c0223f8004a08311930001fc801e081c4bf0006f880460803497042da4800e6863e0002408024c500d238804623633400540818e8f000444802005f834001e098558001c100002f4bc9f08054080161900733880741800013225460803408001c1016b48803208135310002bc8034,
  0x8001f31385bc809408003010eeca4818c080003b0f6fb483628f3e28000c080080f075290803c881408003c080e63900254080247333a800820800647004b0c803e0807187011378803a75adc400380811221000cec802804f22400320801e01034220813c080b08d0007088260022cd80006229dfc000a8471e800746f176000224099a400500804a4500b8e480540801c0905c2cc800c080061f22531c800a0ca5a800bc0801da701151080f401a8c800d805c358002a08006a301a4b4800208015110b5d00808e08006d30087848038080020b34592c8064080063d01368c804e08006fb002310829a1ae6740026258a9000305ed3f00040025a70001806288000320807225003254804804121c00183e59ac001e04996000d2021cec022c05256c008a0801381025b3082460804bbf00be14801803fdec003813072c0034,
  0x3504c80034080017b080044f00c8a1003e044864006c1172cc008e08000c10d5090801408002810c407880120803ebf0005b480a808064c700110c82a40803c710034d4824205f008010c575df00018080025f00c600802c08000b508002090bcde9000a0817c170000fc806808185c0006d68ad8009a024bc400485ff46c0042039b70001401ea78001808024410018f88064080166f028c5080180800b290038a08390080012504ce0080200800fb500a6c080120a0673d00001480120801e130014a880701cfbd8001e080050992e104800c02a7bc0038037f24004c08035770242f4802c03688c005e0800883a1f6888038080034720edf880de08039b301ebcc800c08070330158cc806c1d84cc010205571801a807ba3800de03147c00680801b5513b9a480063d9ae00010080008b4ffb0080508e44a000660800161d05acc803cb877bc004208003f10a36488066,
  0x99594002a0491e80086080db3100130481780800e1d08c484809e0821d550000e080a8080079f079450817e0802903002c64812e34fe58007201c39c005442955400700a400400d85a4bb401160b44d0001079ad30001a16c84400647618bc002002a44c006a080008911784080728bfc5c014a104bc8001e03612c000c080048b0138b48014067abc00540803f8b02b52c80c0087c1cf000104839a0806c8f0146d0829012fe5000ac08000e908007610155b9400e08025e10482b480043feb8c005a976320003e0805e4901d6148078125df40030104a74001844d23c00e208188cf000420811a080c23f0008ac802c027d0c0006025238001c0800b2d00de9080de080051b1a8fec80ae08049e5001c08801e08009ef06bff480f6024630003e0803d3300098c804c08001c9080035902a62500f20b141800640800f43004a108044,
  0x803daf00d73080480801139164e00802808086c3000e10801808070c700eb8081dc0806929000ed880460801a2d06b79c801418883c00903560bc000407f5cc00200804e190071d48084049ab400f60800be99c87588322080007119cb8482e419747c0052080038b00e9b880389e26d8001e0806f3d00d49c805421e6e40006026588002808069bb000288801a080033d7b69f4802808005d13e5df4804e03b148000c0800a990964e080f610017090017ac8068059284001094d87400206a1edc00461b0a980050024ff800a20a2ebc009a07ae20041c425e280034080877700024080b0080a7ed000260804c13d9e8002c08002bdac6e70800a080025f08002f500ad65407e08029110022e080b008003d102170080c00eff80000a04122c00da349838006408003051d99d0804a39841c00ae08001912213008034d235e8011c5627e0003a,
  0x3cff50005204c1ac0006080032b2f6fa0803e0bbe7c012c08001f700d78c87d45c3aa4000a0800bfb012e7080780801f9701506080148e9be800240803c17004ab08064c8d4f8001e0256d4000e080082900cef08042080010f06386c800a27b6b80012080266f005b5c80680800397244a5c80f6080020b015e08801617a3cc00840800d4f0296ac80260800463005848801c08008411ab4a080180800107017af0801e08017ff007494804e580818003e0800241018f44803405a0cc002611b618004208003591bc71c832a08008dd0218308064080a03f005a48801408005b35a902082c80faf5002460800599712cd48042080152908a24080980800ad90d6ab0804808032990038008076088832100003c800c0846f610000e4801a0309b80024030380005e08000e907d6dc80a21f60800036086ef9300006c800e127468007208005176cf40c801e246128001c100004333b7608008,
  0x756cc00c2999af0001c08001f70093a88018080f5350007c880140800503003040804e022f94003a08082b10002d08014080153700507880cc0802e7f006f50802e1398cc000e08f6a8006a1df5740020569f740030c117a4000c095b04000a080028129a228801a08005cf02dd648010076b84003c093f9eb000024803617ffa0004a080134f1c7edc802a080187d005ae88024080059f02e13080a80800d4f023b60827c2103e8006a080014b20b41c80123bc5b000141bbcf8033605698c01da0802a6b00b758813001f9f8019208030ef006c0c802a08123d30048f080120800665422ebc802602b8a000060ea2e40060080163902fbfc802a0800e712907808052d2dc5c00080378c400120800f4d0160a88016164f3400060866cd70000308014088e7c50000588016080015102ab34800e0823be7000100800a0806cf501446c80240b52fc00aa,
  0x28f1dc003230f2b000281eebe000980801a05018dd0800c0803bff028828806c21c14000161c3f1400260803d37000578803408007db005d608024da65680002aa20e4005a0213e0007616efb4000c10dcf4002a08459ad0001c880b608073bd000b3c805e095fa00072172644006e080259f01436080600e8220006a0801597000bdc8032085cbff0001d885940804c3300200082580803eff020ab080765ee62400fe04b968001c2c4e70003e080014b00ac84800408002950280d48006025b600054085e4030000488090b56ba80042080352d0036e4803608083d500022880260327bc000478b63400180800af30029ac802c08041ab004e7480462e0c8000601ae2c00002080024b080028d012d7d001c0834ecd00009c80322d63e0002e080003508002690f9b95000e08007513070b8809a35feec0092057a10014208000954d333486fc,
  0x84a6d1000408805a4a118c0012174ff000060c2874000cb9d3cc004e9af410002a08728b100003c802c45d964001c08025bd00843c806208001eb024298800a1c9a94005c080417b00344c801e255dc0003c3ee2c8001c0800347007e908054080065b002b6880a404efe0002a0800f4303553480a20bc2a8003008004690185d88022807414002c08006d302872c8250080092f03a94481a60846bc5000160823a100003560457c823a1766480048538468003a08001cf38e46480240800f670b5f14800208000530be2f880360dea7c001c0800607014c7c804208367210000c0801a2e049c0028080184d001f1480360806fb50003f080ce0d5cd400cc08000b52077c4802208008bf0048788030080007f080019936b98900200801f4b0018f8801c2c7180006c0872b800f608319090007d48050107a4c00820800f530120d8833c080040900882083b65352440010,
  0x807dd50137c88042080010d0800119088c7d01ceca3a78000a100006547f8ec819e169278001408d0c310000208054080392f0781e8804830df18000408b976b000060802404a808001e089274002c080275f0041bc80460899e230000a8802c0822cdf0003e08004026298009e71b90c0070080456100a02c824e0802479012aa0807802371002bc08195850019f8802a11a5ac00124aeec00038047d7000540822c5b00029880240800ddb5949e08070080009d086100809825e0b002dc086a9f9000068811408006fd014b90800c154da8002808007c3333ca8802408005576ca8c080062406fc001e080028d043cc88026086836b00004c804e0c5ad0001c47d10800320827a370006348070084abc001e08000b505101880843342900006083bb9d0001bc80540804ded0003cc80480804e9b00b814806e0827d630000b0852208004fd0037c4836a08001613bec68800c08000df27b400803c,
  0x800685622d10800c01bbb8000e0f508400e208023a71337e880067341b4000e038f3000900451d004621074bc00640801f4b003ffc8030099214900000c8024043e6c0018083329f00045c804818987c0002080004f4e4d98808a0803b9b005d348066081746b0002c8800a45b88c001a2f46100004046188003c08001e70106b0802a0801b4f01311c80b408009ad05d3b4802c080036d18769c805e2f400000d201c86c00065fb4d000ec089db8b000088800a04704c0044294cd40024080495500401c80180c1c7c0034080963b00c90c8062084e8ab0000b8801c080006d0800493085201003c2af918001e0a0974002605b700004c0f178800b0080868700a98880ae0800bfb030b2c801212704804060491f40120085baab00003c801e08002f90069008012081f49f00009c802c1f259c00d2080636d0024a0804e08002a501697c8066,
  0x85e5b9000128806a4e08c400c208029e3009e508016080015d00d7dc80bc080a355002b7c80c4032d54010401a27c00ae6efc00004c080105100802880900809af300757880ea0801d35001794834834bc8400da31fc90009a080c24b007cbc80360804c79008d30800c08002a103adb880500800bb9001d3880180804b590439e8807ec59a040172080dc61000ca8805a08004271e819c80020807aed00f790804628000038465ec80441a327c000c02758c0064080da3f006f84803808009d9023d7c81da05c0c804bc0b668000581f96500092477dc4001608002592f5f80806c0804c07008748803802364800060802e1f02669c803a800988000c08005c9020760801e0c6534005a400a100084095ec8300001881ca36bcbc00f00820c9300008c805801b144003285ed60001604266c004e0800db73f9a38801e091fa40002080006b08004a305a8490034,
  0x8985750000b0811e87cf0c00500801b4706751c820208059750016b082fc0830eb3000928804808096d1005c78807c0710100054276468002a02535c003c3013a4000e08000df01696080040e2758005a080004f20334c808c0dc90400f0080472304111c8028d1078400060819f3300045080380800d816ea22080180800665022550804c5d92280032080050304ceac803a080002b0800397077701000c080025703d0c8804a4827dc00521e2c1001d00801ba7003eb0806008000a30800371048df1001209eb840022050f88007a2a92a4022e163ce804da0925e1b00001c803a0380d0002a019eb4002c484c940034080065310ae8c800c6b9b2c001e08016330161b8803c0800161a4f130801417e8b80012095894000c0800a750c768480700801ec500651c80f001ca640006081997b0001e0801808001f306a7d0801e0802e93058e0c8042080263b002df08044,
  0x80013910410480ae084656d000298806a08037d5043044802a15e2e0004208012c10016a480060d6cb00036087bbd500017480060801223000cd880080e1248005a087344b000074801c0aadfc002a080138b100f98802608ec9890000148036aae8b0043208002330800301016085001e08070e5011830801808001e7d3d300801e08062650009f4801c08142db0004ec803008311cb00023480421b5178000e84abec0052080804b00c82880180a7538018e0841f6f00016481a2c0cfd801f808004fd0094f8800614fa3c001408058f902b624804e0800c5f095d38800a03828c00420805c7500030080540800c5b023e088056080035f02ece48022085a47f00022880200800ed500d7c880b208015430bb8fc80920800a672f16208060a0e1a0010c0803e4102c838803e12dfcc00dc08149b70001a4801808009c700240c80960800c890131b8802608018c70ba754800c08010a3003cec80540800151080017b0189dd00180801723026ecc80f6,
  0x800c95005f648008080103f003d1c80ac08001390ee584803208c334100002880660810da7000bec80600619ac008208000a78409d8810a0800b6f0093ac801e3b81080030080074b0694b8803c080005914cdb0800a096ccc00140807f4300092c802a080722f001760801e08027950009a4802408005b301fd9c8028217d34014c081451b0008cc806a1d75a0002a08000f11c9d6480840803a4b00ea6c80380221a4007e0801bef004208809a661f1400427af52000420800137028a64802a0800fb5003558801e080d7a70010bc8014080be5d00ac3c825808945d100004c821a0812a510030c080e008000a3080026501d90100063b5b640004562d3400060804e79015360800c08017d5003348801202b944002a080179b00bbb0801e080050b15528c8008080a74d000d84803a621f90010a08071ef00c3d4835a2e35b800940806f2f00ee2080620d1a140084658204003a174660005c75b54803a2,
  0x805e1301e9d88050086e3d500011880ac081660001e084032d0001ec805c080dd7d00013480181aa62c011408044db018dac8276080116f00141880185b3978053e2202cc000e3546a00004bb94e800ea048894002a071c70003c041e08002c08009770b25e080400809f43003c6080120806e7b0005dc8030d09b6c004a08007090247d8801e08009f700d61c80420b6b87b00000880460802a2f09111c801408650e300004c8084080165503b09c800a13fc68009e08009ef10207c80400803c530077ac801e0800b0301f8c0803008002dd1cbf608098080085300d630801c094bd8006c0804ad50025e0801808011a1002d308050080026900f35080a8c7c900006408003a9051d3880b4081012f0002d080fc08006232fa3d882f6113a8c001e0800de70329b0805808008f50d4400803c08000e30467888006080071f00363c806c08030230020f481fa0800bcf005630816c2fc9280006082105900006c800c,
  0x22c74000e0800f2900143880ba031ffc00a071feec00140802e2d00094480400840a59000084803c080008b0bc694807a020d200078080e4550001f080360800a8b01bcac80ea080a7b9000850817208021e9000b6482d808034c900319c8076040cb0002a080021d03366c810405f80c00284379ac0036afc45800600800347083dd88036080505300105c81080803835017a2480321bf6f80130080010dc7abf881dc28a660004c08000899b21b8804208004e10c588c80081774fc001e080285b02e91880060831a2d0000a4805a1aaae8009639958c00040803071000b648018080913300c2ac81040802cb30005248066080036d229d8081aa080059501543c8136080b31d004740821208007cf00240480402f625c00060379b0004e08044d702472c80060801357068fb88026080046914e85c80f60990b0004c08012df0046f880127be0ac002a0877fc50000608006418ee4001e,
  0x80887b000588807a05887c001608012b9001ae8801a080132d3343dc80a00800b0321ba8480360800a7f062aa881dc0800b9b011ec080360801e89014c2c801e0807705013798802408016931ec95080a206bef400be08001e70195f081f8080250100f120814a080586f02ce7480e479b2ac005c08007cd01706c801030546c009e1118f00040080115f00dbf0807a0800c310f5b0c803006760c0046ab1d70027e08008ad07eb4480046c62dc003008002cf0331d4c012080671900796880200801003001258804e08088850001cc802a8dbb880016080163300851480380ce6e4002208ab1b100001880aea5bc64003e08005270d85e080dc0801e0b0aa5c882ac0800e750abd50825808000df080011b023a6100360bfc4c005029ee0400ba1ab9a0001c080095527dea88014b648c0005a298a5c00240f014c006608010a3001e28804e08009230bf08480705a585c00e6080032b0165d08076,
  0x8066410043b0803caf22e80032082b0210000a4801c4cf7c4001e080018d085080804408005cf00791880640807f15006bd08026080059364d02480480800d2b0035d4800c080c989000e848010080671f00033c8048080010f05319c8036087120031a44adb400700802cb70056f4828ab2de2800cc080008b05bd20802e08000471ac37c8032078be001b07a54c001c8080084101d7708048080049d01f9a0800c0adcf31000008802a03ba2c0010080017b07fcec801808439a5000114804e080128f021cd88006095b58700000c803608016d3023d90804810224000263eedfc01426a8270018c094ea8041c08063170004a080940801849003408803208003733019348018078b8400943fe85c00120850833000348803001d5f800540241500038158fe000046a36f8009e634e94002a02e7f800120801ca30134d4801e03b03800120800b510051dc8046,
  0x8137c300072880ea040ad4000a080b00500057080240805b250084d8803802a3c8008203816c00180801c7300354c807e06f0180090083be9f0001f880260bbd2c03c623b93002fa0c34c4002a0a6d78001e05a19c004c01a1fc007a08012b335e1208022087dec700006c8006356010001e080139f01a69480a2079530000608061e1002de4802408011a10097ec801a0706480076080094d001efc80061c0d10000608388930000b4800c15b57400600800443057b4c80060800151831ba080380a98d0000c080c9af001b28806601efac0028080018501bc8480361c7df0007468af28002e0943a4003008004a3018bac802413b6fc000e081d201000328849805d0b80238080254f0017b8801e0800ffb0920c48024080050b80e14c802a0803b1b00cb7080480321c00032080210d000f74808e08110b100024080360883cc30000248042,
  0x800199022d24803c2812cc001226363000160801f0f11f7fc8026093b81500002880c602b50401620293a800820809af7001ecc805a0803d1f000630806008015bb09f0908032081d9b3000784801608001a301d100801e0800013080013d44bbb500200801f7b000e0c80e808051e3000ef4807808150e90000cc800e03c1a800400312d800c6081bb590002948036100001f163470829c79c2b8020808797801b0080336b00dc0880320813447000a34800a1800007545f70c0569e08f4003ca13d440012080013754bb288040080016f7526e8803e133c0c009608000a30566e082ac08018670a04f88046080008b0a0d6480960809247007f50803e0800089080019930ad55001646597800060b24f4001a08023270fe1b8813201a98c01a2080281f00150080720327b4011408013d50f5bbc800e0803a2703d948800c02f9c0002e0eab64000e08000530800257129f3900425fb66c00be080007f0688088068,
  0x18b6080030045838014a0806485000bec800c34fa3c00a84c335400e4080444500e68c800a023280005a065e8c00a20291480254080042d0086e0829a0800593021c34807608009d900aec080600800029080033d31020100062d6ce400060a3ae8004e1bc78c005608969ad00002080b849f770001e097bf9300000c8048091014002a0873cf7000090804808000130800067128281000602763c00364cd6b800180386b800a2080010f080026b07a88d0018079d7c007408030a30010f480520833b630003a88014022bd0001008b7227000090802008053ef0019f080220801c3d01b54c80080361c40016080026930d290802c6b6828000a0805921008c4c801892814c005609e94800fa032b14003208001a3070970802e080438b019944809c077fc4019808013ed00207c85525f296800a40803ad502a380803a08027950067a4800206a168004e,
  0x800f59004dbc801806fc94011203cb8800e62f0c14002e7e9f6001e8a104d000d01f3470006211f554002a0499a80004080285b000b108060080248500069080b6080004708000e303a54d01b409a0eed000024810a1a5c2800e4080059f003da08024080003d08003df04f8e9009c05bf60001292428c00280802b4f009edc808a41ec68003c08000d3076020803c0819b3500250880120ee524001401a1a4000a099528000c08000f135c190806208022390008a4815a08008e12e9f0881c20ff72c001e0801999004638807e080eb31000b7c80140805d4100026c81300a23fc006e08042b5000f88800408086a5000f90804808040430012c0801408000711f77c8803a080011904df3482d60722e8008a081d8bd0002ac8012080099b1bfe4080620a0d4400180800c7700be1c80f033783400480822a1b0005cc8058055ca4002a06e1d8000e6ba1cc0042,
  0x80836500ebd0801c242ef800140699b0001c059388002009512800040821965000150809c08010732b5138800e08026650029fc80ba47c9a801da180000d94b23c80240342ec01027ac6080052080064910feb4818606fc4800200a80c800429be35400060800869002a28802402116000580804b5900129080361f0344000c0801ec70044948036080011900eb80800e0800fd13f6aac804645484800e6097f0c007627c72000120801c0900357c801ea8dbc0001e0850e8700033c800e08003d7092ae880c00baa28025640247400481b96fc00a82df1740012a0381801bc032f4003a20de8ac000e08011271170a0800672dec4004c0805f7b001eb480620216c8003c02d580000a0819b7d000894801e02ee9000680803ba5032c20806608019970add14805e08019db0039488020080062305bce8801e,
  0x800ffd0824d880520803df3002664803007e1bc008a08007c900279080140807cdb0005f8801808008e9060b488030080e4e9001ec88180270598000a080017521953480306ae02400260806c29001838803c08005773eeea0803c03b5d8019c0800c919866d0803c0623e80024080051700d0b0802c276fb800640d87500110080aac9000c1080240802e570a827880963e36a4003a7cf4b8000c08014b70020d0806818e260001c03a308025a0a28bc02340c21f4f00000480460ad4c00006071274000808013df002014806a0b7210001808015170b6460806c5ee4080372080044f009504812c0878ca700006c801208010e703b26880960e8b840012099a6530000188038080025100ba88800608032c004e0b710000280802a1d074d90802c030218002408000fb08001510448d1402a0800a61004aec80e42b70cc002430430c01480982a402c6,
  0x80095f04842480be08013ed01e948803e09de8c00d008018a7068a84809e4800d00004080bfcf0077588030080034707900880420665dc00e6067948001016e6d801ee0d2d7c020808008f55e56cc8006080065300606080322471fc00061f0db0000a20000052ddaac803c0229d4004e0800d3d00475880ba0807d9f0003cc80ba020ee000b606e83c006a02e6e0013801cc50011003d670004208063410014cc80060802159029f8080589e8dd00002028cc400282d9924006e0800ab50048a0803c28cda800960800eb126d84481fe024a0000b2028e54024c080023b830f7c802088d2ac0030916f7c004809029c003408009073fe0048012080002508000e34a443900140801279427360801c0800b11045498805c08c7715000070809c08019b501c418808213b42c04e2080010f319970800a08006df00c44480780ca1040002,
  0x12615c00780801aab0546848066080006d26c79080900800fd9222150800e26d79c0060080df090008bc80be692208023c0800f4300280080469642cc0014d2a60400120800265076f58801008006471a8548800e08004090a8b8480be08001cf0800281017131010e08023090240848036080d9510001c88030080758b001428805a0800fa3001c5c80c805210c037008000670c0684805c080179504514c801601ed8000440b6f60b000008801e0ac8f400580808357000a8c81d008013af00181c800608007270029e08040182fa000a80802ccb000510804208212db0000cc807a0efd08000c0800cb54be00080700801aad0016e08056080048b014d348372152dd0006a063fe400920848eb70001e8803a08b932d000054800208001330a8b2080be06396c00322153c001980823f0004608591d90000cc806208002590067c0805e080042d0038ac80244a982c00260801391001010802e054e7c0008,
  0x80017b0a380c858e0801c3d10579881fe080a9d9004bb4802608025b100e660803607ebb400a60807d33006eb8801a3b3bf4001002808c004804cb84000c02f21400441e142c001e0818413000718801608020fb00188480622d7fb800120c673c001846d77c007c08004cf8012dc8024081ee0900018c80301e8364007e08002bd036468805c0804955019730801e080017b04b80c80e40a727c07a402a86c0046092778006c0464a0000608004bd013464804804c3ec007a08154d5000310803001cb1000cc0802ab906a3e8800a0abd4400389a3c240034034df400140801f01002fec8076080107b002e68805c1e7e200010080060d9f1980801413d408000a0c8d3c005008057e5006bb480160370c8004e0803d1b00acec80a40802dc50023848034080587b0257f482060873943000020846cd847e80026036f7c0028,
  0x802f110ae02480ae08017cb02b6e0803c128c8800da08027c100065c80240d990c00660805111004e20800408064430003d8800e0c073400069181d0004c08000e924c6d880b40803f0d001ef080080804643002f60804008004192314e080b408a6d71000048806208077b901403c80ac085c1a90001d482e4525fa404b6080064d052e38802e0800133071064803808c78fb000064801203cb0800040815db10011708044080ab710011a880360804273007f3480643aac1c001e08002f92b07b880681f98c8002a0b048c007603e028007a3674b4000419d2d4001a0800151025aa88004ab6c30001e0801433001bb4805a080fd67002640801a3a8e14001c0887af70000248018056db4002416f074002039810400280800a9f048954804a0676e80004023f10000602708400083d0424000a08007730024008030026160004808006d901a7f08006,
  0x801069016b1880060cf864001401e014001608002651f12c88006cd3ac4000c19995c000e080619d0233d8803a08018350028748006080cd31000558804815547800f229b4b40088082dbcb0001d4803608001af0800355011629025e080038f47bcd48006043d1000e4080118101a418801202b2b4003608006ad03da288054051e700014af7a88001e0800611039c648084082fc5d000064806408000e33be3a4c06c08013af01eaec80668b9188045608050d500030c80441203140024080040f17cc54800a0801ecb0085688044080052f011e008016c808440008080327b09a874804e0829a3700011880c6080602300a9f4802a0800b8906cef88016080032b0344948014076144001e08616490000e8801c080093500bb80801407f55800821e68c4003e08b7f800f601b5d4003c080cf0b00194c82eeb8fb58002e02ec14001808003d104abec800e210eb0003a,
  0x8005a70056f881202290e800220869e4100011480362a62b8001808031c706fa38805a08035c3005afc801415bf9c021029d59c005208005957b33a8804408004e15502d08004,
]

theorem S0 : RSFrame.seg 52999633000000 52999633997072 0x410400000110500114000114100000414410014410104104000000110004010004104000514404001155510114441555550151455550015451555555155451551555551455555554554415505455554551551554415555514551454451554551555551415511511455555551550155555455515515551451415455145550451515455554555555455415555555555555555554555555555555555551555555555555555555555555555555555455555555555555555555551555555455515555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555554555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999632991808 0x0 D0 7606 = true := by decide +kernel

theorem F : RSFrame.finOK 52999633000000 52999634000000 52999633997072 0x410400000110500114000114100000414410014410104104000000110004010004104000514404001155510114441555550151455550015451555555155451551555551455555554554415505455554551551554415555514551454451554551555551415511511455555551550155555455515515551451415455145550451515455554555555455415555555555555555554555555555555555551555555555555555555555555555555555455555555555555555555551555555455515555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555554555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999633 * 1000000 ≤ n → n < 52999634 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999633000000 52999632991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999633 <= b) (hhi : b < 52999634) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999633 52999634 RSData.cov b hb hlo hhi
