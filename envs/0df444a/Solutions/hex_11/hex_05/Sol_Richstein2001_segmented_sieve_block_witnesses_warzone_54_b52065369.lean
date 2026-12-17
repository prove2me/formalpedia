-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065369
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:00:50.518483+00:00
-- url     : https://prove2.me/submissions/6cc9e28c-ee05-4fc3-a3c5-4eb86c48670d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065369. Every even n in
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
  0x76c50002a080034708005ad007d4d0012668208009608be07900003c801e2e86f00014082490b000c588030080d34300015880400984d80044080015d01a90080300800ef9270f2080220800ab5001bcc8008234fec006608017f300ff8080d80800053080006b047c9101e02a559001f80807d330072e0842a0812a5100027c80021d5b280054080bdb3008ea0802e1c1de4002a08100a3000270801e08558ef00033c805a52998000026767ec000a084256b0002b8801404e7c0003a0800065080077302e975000208091330004188022165e64007208000b501386080485dccf000a408000ad04d3388022246e94000608002571d5f088090218ef8004808045610005888012081f9f70000cc807e0802f510017b8801a080299b004fcc803608048470019e8802e14b08c000e07397000d8080102b074e6080042350980036080445100078c806208001eb0c62c88046080049d005d84806e0816d8d0001409564,
  0x806ae7008f4c80c808002cf0231dc808408023290018ec8016080417b013668807408b550016c117348008c776ec000a00801b23106b00820a0cee7400740800821aa512c800c080074b50156c802808007e101a3ac800202a748005418b0b0010017b7d00008080755f002ae080460838a0b00044482f608005150048f88012080094d00b614802e082cb4f0003d8803808002ab017ae8804604c374001801f0bc000809aa80300001c8010081a693001adc8018080727f000eac80841260b4005008000c108001a502a525004208a97ad00005080040800251036438800e0804df9010cf4812c03917c00dc080023901f68c83de08051a10093c0800e0b49bc001e0c633800060801c2b0012c4803c0800fb30ecf9c809c90a59401a208053230058f881380805c77014cb8805008a2380012080064d002f5c801c1d793c001e233ac0004a3b17cc004e08000f1084dd08076111714005a,
  0x80095f06b27480205ffe64001023ac9c000e077030000c09ce6a10000088022080645d0065c4809c1dc57400547421dc009808001b18eef0481740800c41163a54800c08021f10084c4806c08006fd09c9f4801e0488b000100b2fb000d209533c700000c800c08001dfc6b6dc807a0562000106035eec02de0801f990063c880e83b3148000e080292101f114806a02938800187ce888000e08006f70be5f4801608002650609008014080356f0613288030781fd800160800ceb001284804e08005db009f90803e0800bc32896dc8046529c98004e080630d0176dc80a4080344506fe2480ac140c64028e135810001823b3e0003210b754000a81ab18001a0800595005b9c8046080004308001c108bc090006080d21700090c800e0806dcf00184080060800e8f0010c480540be61c007e090851700001080100a70d000440841ce7000068800603dc1c0040,
  0x8023d500c8ec80e4076d5c001051045c000c080a561000a14807208017a50631b080420800b6f0d686c802a080586d004de8808c0819d290012a0803aa23e4c012203eaf8005a9c74e400a00faf8c0012516810004808014b107a58080780802cff025ad080360801697006b6480780801d530c072c809201ced0001c08002e7004f988048751ea80032080378d002fe4800a0800a6100825080c00843de9000090800c08b284100001880b01e854800940800cb5015b7080200800665047ef0800c08a12a30000388084157ab000d20832acb00031480ba08004430603888066080003d08000890453a5009c08184c700148484b0045ff4009a080040f043fe08002080306707406c802808130cf003c248008034c640016081975f001b90813e08037c905f214801e080431f007488801e3385a4002a08006cd02c418801e0841c7500006c800805da94000a08000832c8c68803208125a10040dc801009957c900000c800c,
  0x802bf9006260801008000ef080023b022741001208257d500006c802a080033d0070f8802a0808edb0001bc8050081c11700032c803408019490039cc801e0801a87000ed0801e080012508002c5013f4500540801b9d0388a4812808017ff05ec948114080055131af7480164f2fa80026080db85002864803a0804b250068b8801e08000c7284c1c80320d1d28007008008290058988018080b9830002b88050a687d800ee05a894006208018490ab5188130028bd8030c0800449062a00815208002f900e83481b03c1ccc001e08005571a8b40802e08003fb60147c802a0800551a77930803e385ea400400a365c005c080043f1a8d6c800c07441c001e080057781a2f88046281ebc00200803a6d01832c804e0800265044aa0804c096f97b00001880780800fe9014ec88042029eec005a06b82000682efab00060080c2a70099b080420de88c001c022e9c000c16d94c007a08004ff02caf881c80366680222,
  0x193a20001202156c00344935cc002a080028708004690090c10048669ab00012080636d000aec800c42b3f400aa0ba76000368fd41c00520809355000e10804eaf023c000c08001331d1834805c080325d001fac80462eb318016a080b5d5002f5485c80481a4004208002c50640508096080f2570003fc802c03139c00580804f070009548032136ec800101b3df8000c08001150a7b2080322821fc000a083b3f9000078802c14c5f000220f432c00382d1ea40004457ca40006569fe8003219d594008a1d1a90002808043b5000d8080144e9c280028080e183001458800c04e4b0001e02a39c0026080090500de98801e75d60c014a35bd4801b6085642500010481020801e4d021e98818c2c9d1003a808004b10800c0804008028ed0006c0803601c65c000e7a345800f604b9bc00f6,
  0x82fb19000300800c080098f0f99488084358aa0000c08000c70cdcc8801a0802ea3001c0c8040022cec003808008f90021ac8016080003b08000430f82090008080055d07c808801247ecc40046080037317b90880860803a4b022c9481ce086ec4d000130825e08001a300a154801e08614030001b8810608019ed109fbc8008080008b080010d06188d00282d2bd4001e08024a1027150803cc04248000242bb9400581f60bc007202c5e0004e05886c001a084290005e8ef6a4000c0800581056034801a0805c0500246880282363880012084de7500027c803e08000f18f6a888102276f04023a0800e090012e080c408004430095288036089694001808032cf053ff4803c45be14003c08e8240074209a7400540801f39008bf482c81e699c00b403407401dc04c75c003c2149cc000c080e7610006bc80100cd65c002a0801d7b0039a88002080137b006fc48012,
  0x828ced00023080520225e400140803e5700fcd4812c4cd60c0010469cec00920264e8000690ad440040072e1c00cc0801fbb005f1c80320800eef0024a0810e08004250fbefc81c8028f24007e295dd8001615ce7c001270f87800500800be1010c4880ac057bd00024064e480090022e7800300804efb0253c8811c6219b0029acba0340108081450300034c8058081fc6300017480600564cc0054080c88d000504802a08008bf655d40801801e990003808007cd01d7a0802e080233300e8bc8014181ce40078080016f055a14801c03d7040018080e2cd000444803e080430f002b58802208014d5189bdc8158021a4c01c0141e6401385f8fa40014030c5c000c1cdb84039c081325b003704800427084c006c094fd40026083f49d00004080041d8de80042080448f000fcc802008152e10003d4803a,
  0x37fe000c60805f470245dc802678a438003a08240fd000fe4803201b730010e0801613017a1c82ca1d0300001c080004710000490f7f09003e08033f100425c802e0801231005df0802c080a829006aa880760a8f8400140a167f700001480541ea804014a0807d8d00ccb880b240ac34004208091510004208024d0d4a8004e1123ec0044320c4400180800b1500180483306b6174000a08000890800371045151003c0824d69000078808c0535c0005e0803c4302ccdc804208005bf012480800808008cb03ee308010026d30005a14903400a804302c00560468e0001801d770006408025e1008838800808005ab31193880b408002510246d082640800f1700333880be262c8c000c080050900bdb4807849dcc4018c080033b00c06c804e0807eeb003c30812eb44aec005a08003f12017a0802a02640400e808b76a90000248006081169f0000f0800e0228140042,
  0x81f9d9000e008100080022374e800802608041bd04981c800a080795d0008a0800639825c00c2380a100088080009d5781008006080024b03c864807208037f1056af081b2385354029e06e6d00008028820003c0801877044d6880225dedcc007808000e508003050350dd003084c7bc0038640fe40022083f5f9000120809e2c3cec0054085e6a300005c82ce088e181000060800c0801625001758802c0804fd901e17080be080ba2900207c806608092ad003228800808041bf001b288016b9742c00260806b9500f3a08004080013701426880d80800c9d273e58803c080082101af70807209b19f700000c80921e0298024007397800b408001fd0089c0802e080003b2a0c2480720277800096082b56700009c8074080230303253c807208092d500f958806a08005570030fc80720800ab50018f080b402245800e608000c7613454823e0804ac303b160801427abf8000a57d7340018086141500015c802a,
  0x80a80b00110c80180801c4507121c800a355950008a08006851f8984800203e1280010058968007e252b940038080006704130c800c850c6c00122523d0000c067dc8007e3a2aac002a03630800540802ea504f90080400800eb7001080802401b3480030080374f059ce880c6080022d03ac14802c08091ed00037c80046e84dc009601fec000744d3d28023408004d509143081a808127d3001ce0804201af9402b408006410b011c80e4046b8c0016092040008c0800e6b692cd8800a0bfe1400720867a21000090809c10ace800360803f790030b480740807dfb00107c805208002ab009300802608e34fb0000148040082da810000848006080064d16096880d40807f3d00a18080480800233052e10804608b05c001401b1540024dc021c001c08485330002f48018081f8190013a4808008103910038cc8012080d3150049a8804811d3e8006c,
  0x97fc7c00e4080adf5007864804e080ed80006165a7c001005445c002c080a33100b9748118083e3210002c4801a08016ed000be080700800f53008400802403e208000c080bc990032a080260804bbf008b9480600e5d240028081309900108c806e080047f018de8801e0badcc00780e569c0040080293f009b7c800227bbb8002a0bde440274081dee7000d5c80d40800e57001f1c818c14c12c00ca080062b006f18809002ca180038264c880012082515f0003ec804208184e70000d0802204d52c002408050b7004eb480140802485001e748078080826f00bf5c80ee0800ed101e6308042a511340024080521300113482420814705001420801208008a5001a2c801808010c1068f3c80821fbfd8002c097fb6300001080280800209721920800e0a8c1c0052c217e0004208501a700012c821c100004f1188fc811c1de2bc023e3f85b000689bc1e000f6,
  0x80177703122080460c0ccc00320800301036730810e0800a1305f92c81a241e530003207648c00d2080e76b000d28800a080b465002964802050f3cc00221032f00266080680900317c821001afcc009626eb98008e0800abd001dac80420868ea50000a880060950040014085dd6f0001fc80a608bb9cd00007880300fd3f8002410000df072db0805408dd483000018805a5dd6a400a408017330015348186080085d3188208048388090002e08004a36e823c805409683af00000c80960800095080022d02e9e1003c136308001e08006d9009d148024084c3390000b4800c3aacc4002a077e68000e080be5d0001fc801608003f5007e9080080807eb90002e080100801b6b068ac080421300ec00200afde400460800029261690800c0800ceb03f0788074080079f00b45080120804ecd00700c807005b2fc025a080138b0c8ae8828002482800f6080139d000ef480660800d8b006900816a,
  0x3b9bc4014a47c458001e083d4bf00035c801c32d39c000608000951cd0288018057d08000e784fe4001c0805c510053ac80480804ed100c78c8066222be801f4083c2770002b080960802417003c3480f00f5a2c006c080368f02e49c815008a1b8100005c804006abfc008a0809575010c98800c4339800048084b8dd0000308036030bf40050564f5c002208000c108a96080020800649069c74804208001c108216880040c35d000f611da8c0020080d9a9000ae48334080023308a03c801421a7ec001e14277800b2081ee1b000b7c801e0807e6100025880120801b91008904807a08012af087fa081180802f450011d080c808008bf00c76080040643f800120800161b7309c805a0800125080048b0258c10014042c080016081b3ad0005ac80e60806fd3000a6080720aa15c001e65af80000a0c4ecc000c0803cc700d5fc8048080266f00b79c807e1bfe280074,
  0x80539f001398801208009890017ac80120800aa90026108068083143b0004a0802e0811a55001434801408025cd0085cc801608052eb010b30804aac250c000a1d56680012446c4c0014666064002a1316d8004e0800dfd0a2d6c80a6080010f08001751ee1c1000c080112700511880a8bc8848003209068670000348096080576d0003b884503a8688000c08f22ff000010804c080ba2b000438808a083785b0000548018080009702b52480ce080118d06f038803408000df0800125018511002c08005290961d88148085e7bf000048801e080ecdd000204805a08331a50006d880080802c87000a28803a0874cd1000054811a08399f10005a0808c08004e10098f8801e0b0144000a0801df9097f68800c0be3e0004e9b30ac003043adcc005603acd8003c080e8eb003880806031a240001c080455300d1288002080062b08b90c803a171bd0003208018a7003d94800a04834800f6080015b0cff548108080149f0046a48188,
  0x80276d000ff080f815e0e001f83f1730001c080055d07f5a8804a6751ac005e05c538001e0800b510166bc801e01e0900072454cd400b4090ddb50000248024080069d01a01c801a08019c7000d7881e40800cbb01002080c2085a03100002c800a12a8a80012083ea8b00003c805c05a6bc001e24f8f00142095f1c001a0800a130032c8808e0bd95400b60760d0032e0800089080013701ae2d007e08000e9011598804a073db4004220000112014c0803608035dd07f55c801e080217d003ad8804c111780004a080768b0015bc8046082bd5d000720802a08000c105f94c80320800577007468803ac13ca401580a48fc01369a39c801b64cc58400f84f46d400161079d000080800af335eb80803602af040024745534001e08003cb1192108024080017f37a198806a080067f1207148110080370100b41c83460803d430027d8801e13dae4002a,
  0x12042000149cc0c80006080b17f000c04802408009ad753f8c801c080169f09fbf48006c8d06000440ceeb8001c5951a0008c0665f800181512c800180800dc914dde8800a0800713db495c802c68dcac00ba080348b001eb880242b7a4002940682a800e408001af059950807e08005d150f1ec80de08067cd0003e880040801b050ae8708012086b3b100017480120800b5d012408803c0800151014370805408003b30a71a88008480bd8003a08009d900290480e408006f106ab0c807a08000a308000b53036f90046c1de8c024e01cac0008e198294006e0804e8b00acd880280d3308000608a00bb0000248036080157d00120080329767cc00160805d13005f10807808001eb026b80806008001011cc8c0802c080029390f9c8816ebaac8401740801337003c948016120b2800180877980014162760010008024d9031e60803808000e51d8df0813ea834f40052,
  0x47a4c00ae0466700064080e705000918819e21f1d4001208005ab01f158804a01e7840012644530003c29cde8003a0800025080011bb1105d003289f800001201bb14004648d17000c0080048b003ed0803234b67400760817b7f00108083801bc680012014edc000a00837b65000600803e06388c001e037c18005a029abc00220948d89000030800cd02438008c726aa000540800119018c9880580802c230065e8800808001af262e8880f408064db000b10808604c514008e08000bf09eef88030080223102e0c8805408081a7015060800c0caab8000e19bb24008e0800de537b8108026080025701f76c80162df1680026080166d007ba4800c0800cf700454c80c608015c501c2e881cc03a0b0003212709c0124080ee2100021c8066423648026a038bbc00d4080a88f0024c482560800d8128fd70802c0800d6901c588807c,
  0x800fbb003c1080180356000088080134f08c7f080320b806c001e3a6d90004215424400040605c400f8087216100007c801e0800de7004348800c08024a1001480809014b8e00082091e05d00002481a60801dd7006590817e0a900cf00000c804e0eb758001258dde4003e09659070000288030079318002e08005930829bc80b002ce8401ec84a25c0006080351d04f22880b40831c910002b0802808001bb038ee08002b005040004080277f0198e48024080413f0111fc805a0800419398e38811c0800ffd00502081440809f950001a88064081b1330003f0801e08003d70049ec80900808153003c6c800c198fe400440804577013dfc801e0800371156cc88016082715b000144804e08c51ef000030854e3e1d5400b2085e883000030800c08002511701d8803c0802a4f001e00805c0800ce3001958802e2b1784000c081a7fd000ec4801e0cc3a8006e080b629001324800c080098903bf44800c,
  0x8254f3000208803c01e410001208006490bfdd4801e081e3d7000130801e16c33c002208024c50147f08074080041901a1988126080227f0011d482f802345400d20801b410ffb88800808000d308000fb014b19004ebb9f2400240800b89002d2c802e0800e2142ef28808a08113dd00086480180802a6b027aa4803c028c7400380f331400049b5c14002a084bceb000090800e08051a700697c809a0801a21003d208008080004310b490800c08024cb0028b8802408003d10f76d0800c0398c800180803941006008801e080f50b0040f4800a08140770002b880360805227005bec80d43cedbc007602fef800ec0800c910f2540823e0827abd000dec813208269f90007e081da12a56c02e8080082903bf1c801ec442200044b678f800220800e35002e8c80a40800c5f0079fc802e0804a8f03cbd08008080007f080010d06e86100520801127000eac802c080055d002c14800c08001a3024b6c803020183c00100a3844d00000c806e,
  0x800d2d00407480c8080fde50046b4803a08039dd03537080b012e9f0000608002f901efdc8016791448003c925c80008c3392d801420800ed5201924812c08317350000e480a49477f400d8080017f08002cf02e2ed0178080049300731480e408000fb4fb42c802410000679025ec8038080094d0061e4801208016d30c4f0080403d4b80001a08005930f484c8004080031d0075cc802008b84c005a0eb4f00006080a1ad000b54800c064d2c008a0808df5002af882ac08001a50943c080ee0a57ec004e080033b035778802a1fc284023a080089b455b80803008003970385e080320800925039ddc801c445ddc001408001e701e3dc8042803528004e035204004e0eb0a0001c0d76e8006008000e31518d88012088e921000024804208009430783008074490378004298c9d40112c59370029a082ae0f0000b480140265fc005402b02400180801319000f04802a,
  0x27aac005a34c4e0001608008f9b999ac806e08033f100f6b880660800101080014b02497d02100804d5100fba480840c57d400640667d40026080015d080065301a1d1004608017a5000ec4811a0858f310002708074080050b00abc880160f8a84003c0801fd3000a148036080755f018ca880860801639000b5c803408019330050dc803009aaca900000c80023800002858928c0281466d0005c023f6800a008023f9003e28830e0354640064082c5d500006c805a08016eb02022080ae15330c00563443a80030026fc8011ed7ff040086088834f0001108168080098501bf20801292c53400940800a8b004ecc806e03e84801380800095079108800402970000500477a000760d56b4002608014b1329c1880ac080c91f000990806c0800b6505c5f8802602314c001602238000082764d0003408043cf0270d88012b74794007e0800061046ea880120e2cec0198,
  0x80dea700216480420800f2942a568800408176f3001fb080060ae1140014080025125bfac80ee08021f101ac40801a0800059080006b04a5e5001c08033fd003384807e0802cef004f688014198410008801e4e0001a4529140082080051102785880aa080041b0f21d4802a08004430046c086e229424c002c08044530046cc802e08016f70017b8808c07d810001e78cd9400300384ac0006081786100119880220810da5004a0480020df7c0003a080086961a1b48014043a5c0010080030101f704803c03774c001a08e22cb000058800a080089b006d2c800808491b70000a4808a0802b270158608034080bfe100049880600c436800ae08bfd4001e080201d01212080d802f37001f8080024113e3c0817406afc8000648b8a4002cc47b0c001008005fb13b7448008488f5400a003c9fc0050a2c4dc013608638ed0000a881a01fa318005a29d0f40018,
  0x2f584002e08088fd0034988030123b2800200809521002278803c0893583000020802e08000bf080013701d6dd00b60803b03062c08803033d498001808077ef0081988072083e44300007c808430767c00040815b77000e1c805a080b3090013e08090080028d6861c08138080002f08000fb124711020a15c1a40104080074512a7bc81ccceb9ec00e6c0d8100042083426d00011c809a0800b9301c5d8806008004431637288032085cd2b0000f480160801a51028de88036080060d2936ac8018512ba400380cafcc00b40800f67003cac80060878fc500002880580bbf98003c080087131d6a080065742cc000e08046270011188040091aa73000018804e0800d3f03f96c80442477d400668c5438008a0da20402940c8a440412446718002a0fd104005008321190006ec80ac0802c590055ec8038080063d02ebbc80660800b6500286080100bdc00001e0807f610073d48048080094902cfc4802c,
  0x808bbb00362880100800251018af88030322d880012080003508000f109180d00ae020a18005408001c904c980807a0827cf50006a4803c7bb9fc000412f4ec00d89e622c0002080075100329880280213d8000c5cd570006c5222580006081e70700180c801a189fb801080ff0f800c407fd40039c09e20801aa080258103e76c801a08002f92960808046081605b0003fc805c55b074004c080064d080c7c802c4d761c001c82f53c002608019b5015d5880a008214750010f8809008bdb350000188032036ea4000c1b9df400240800b9909257c806c1cb5fc003608001077c4060801c080094d8d4b188098082801500021880961bf1dc002e0dfa10006e080ae4f00016c800453a144003008008dd02d21c800207ed7800783ca68800bab5d85400d20ca420028e08c4ac0148080081503000c804e0605280302,
  0x8008e1a4c01c808c08001eb6651dc81b00807fcd002f3c82860800821b330d0807a080bdc0052080a0e50045788078080020b076f68806e080033da200c480060ca760000401cff8002608007eb27688c801008010870b72f4803608007ed002340802033b1800004330f78001e035c3401bc0800ac1001a34818c523494002411c034004a0967d01000010800a02427c0018080263b0074348002504508008a0afa6c0016083022900013880261d76640042080016708001eb00d209002a08c86ff000014800408000e50188c4805a0c4ae8006e0574dc03d20c0308001e20615c0028613aac007808007bb8434a480122442a80048118128000c159ae00018080015b06363080029a298c003c08005cf608434801e265318000c1b376001ce35335402ce216dc8018e0817e430007e48004080e53f00125480080800bcb00280c8006,
  0x8005ad01b80480021e2ad0003c080035b00453880d0080127115121880420802d8900063c800e083cba1000268802801e558000c029130000208d73c00306d7c5c000a5e6cf800ae08039290195cc80145517c400060800949893b18800a08001cdcafecc80180248f400aa0811389000670803a0800c3100b37c812c080059502b13480088a884c00fa0a2a800098106eb0001e4bbf0c004c081368500150c806e08020b100ec208018ce7c7001fe047bc4012c08006cd26b9b481d4073eec009413637400420803c110008b88042090693300003c803c08007572fd21c803008330fb0008c4802a080049355c0f8803c080003508001011ec1210026baa5bc002201fcb000080802ae3023f0080ca195264000c08089810005ac800e100013900bf38806a0801499001f8c809013a3dc01e20800b4778fc8081180638d00008080044f77a2c080b80919381000030801e,
  0x80052701770c801e081930f0003008054080266504e2e8820008004cf00a4d8841a22dc9c003a080022d0068708032937cc4001608006f74c3ce080121ccb8400420800a81045c48803608001cd12a8e480386dd7a4002e02a6c00080080af9f000ec080a208023a70920a4801c09c6ffd00000c800c08011c30db81c8012021198001e0800517003834806008028df006564804a026df80114080154300961080460859063000054806208006b9083780818c01fdf800a60814035002f64803c0807c810012e480140814a9700160c80460800bb700c150818c0825c1300007884ee082daa3000304808e08006651ea7a0801408014590730188054080010f085e5080040809feb00d788800808023e3001c48803c08000e9088b80803c01d4e8001c080264b00ebb080180804a2300d9e0800c43948800141a32600006af6784000a028140002a080e8db00471c80b008001df03124c8046080006b08001250a1701025a267104001c,
  0x8016af0017dc800208000ad0800101127ce901202a369800be080189b000ad4830008009fd002634800c0c0b1c04b024114c00620816d71000190803408f8c8000c022350000e0803611036aac801e1c07f8006a081b10f0000e4803208005110f31a080225518a4000e32114000160800c61019404800808009a90017e4804c080793f0018cc80362704800026bad36c00361ae56800d608372a900024c80384eb0cc02160813751001e808064343f6800e00809c670001d880a09398b80020080e9950017d880040803b2d01ad90806808006c5063f20855006a80000064c1424000c08016f70379ec800e08002ef00904080420802ccf042c5c80160801ea10009f0802673f03c004608000a30ae94880540802c81001290806c023e98003808028670ac928812c08004270fc6b080a2084647700026c80160ba780000808000a708000c515491100580801327074340802a0b83440018,
  0x91a22f000018805a559d7c00ec080204d03d72c80c008001cf04ff4c864e2b8e20000608015170a184c801c091ae6500002480320800b7b0188388004a09d10003e080230b0fa8a4814ad43fe0000a0618e40026080006102ec4080100b12a0007e0805ed901605c801ed0b1f8000e1f9da4001808a86ef0000ac80461a4c9000320800b9b00149c801608001390100808024100002f25d4d8803689b2e400240800871be55dc801e0800a61165dc8808c0280f002b008002930b319082840803e0900e91881f208143c300010481bc10905400046141840066260e08000208025270007248096881ba800062e932400f49f477c00241eaf74002a082682b00025880081eddc800040800b8d00774080382101900004080011b39250880060abadf100000c805401a124001a13d36000220807f4300054c80560802a9703ce90801e03f0bc0004,
  0x30a030034e05c53c00300800e090014d4801008001c144049c8074088325d0000d48060a14b2c00780828bcd0007e480180800b510a23c48024080011900e1dc805e0802273071418800608272e1000294801e080006765d7e080500800649283ac0805e080735b001cbc80688e846c0160080028d08002a500648d00780800aed0500dc8012020ca000600804bd9013320801e0800bf512453c801e2b41d8008608017770cf58c814e08000e50660008438033e7001500800c770012908006080121d0091a48092081b9b9000140801e08014c0066080a291001c28802a083a217000404802808001750a5c3c800ed77368000c1d3620001e0801f5101070c800c080144d0b331480060800d0f12ed808048080236b00bdb080660802c590015ec80120800f5b023000803c050848000a08002b314b4dc801e080170f003d68803608006410a9d34806003a0d4004404a41c002e080011908001370ecb39007e98c394008c08040b7002b348106,
  0x91b05c003455848c000e17610800700804bb501ff6880124da75c003e080121d0cfe688016081a4f1000234803236ebb8005808007270cfdc880540815bd1000b7080a808018df0154e0823c0803be1000f68818a04011c00686c60dc00160802dc70158588068d3cf58001e02de54000c0905877000014801c0f4f4400423091c800320800647056204802e080078d20d618812c080001f08000830c53a1034a050e1c002e0b6790003831d8400004d9eaf8002a08007c909a3448032081cedd0011808096080755f008e1c8046080187f003408802a08003130d2f9c8026d34de8003c1c2730010e08000ad74b10c80e4203cd4000a08026270a18f880060513e400240803d1f01c6748044171e54008208066b9009528800e0d51ac00be0a6bc00042033dbc001a361d0800a6080199900092480020800cb500fab8801ea1e52c00f6,
  0x1c31c400501c6e8c004c02985c009804ba3c0004066354004208019c70251e880261323d400420801a2d06711880362bb2ec000c08009d914afdc8066883e58003c0870ad10000b082e008016db01f0b080ce080481301eeb480ee0803e7702c418808a083fa990004748012087e40000c081ae510009d880260941f5300002c8004080f93b00174c80140d21fc002e0803119006b7080389e5720007847467000181dbac000ac08003e5050208801408003fb028640824612ddcc00425f3c900006080037301c02480a0080f9e9003c548032083a7b3000200804013a580005a08031210049748066080004f33540080203f01c0003a031ca4006e080108515563080700331b00156080041b00b4e483c0080534b02a6e480a40717440006059810001808024c50d4b60800ca9cb08003002ea38000a080018508001fd014125006e0887a8028e,
  0x715cc8001805bd2800120847b6100009c801a1353500040080820700255080320801fff0056248028081e15d00015c801a2d62180052080e1e5003cb480149c070c003c0802a6b000e9c80544abdb4003a33efb8001208002f515a374804a08066f500295081080803be3010100804c035b980096080006708001c1168f0d007e080021d67d7c080500810d21004060800a9510b400fc0dcdc401b0c0174c01f80967a4028e080e753001b7881f20800209027114805028d96c0048b73884001e0800a6f01fad8809c2027600016080002f0673a480080307f400060800e95005308804208010af28855c8012080074b08a370801e18f28c0024080928d003b54801808002c501dc9c80165c87d00002049c6c00120800d2b01164880481b51f8003a4c16ac00441d9704005414e15c000c0d7404002e08002cfa5d20080123eda5c0090,
  0xbd4c80018082c4370000a880840800503872f70803807ca60001608024fb0cc324806e08002bd005a9880a63c76ec011403f5640032080064d080071f0026810060080010f20c9c0801e08006fd1a94c4802236ffc000b008001156e0aa0805208013d51afeec80620805f990110f8801608049970056dc809267b4a8001e202e7400b4bcc5cc0004080c8290004bc801e08000d303fb4080060804eb3021e7c80560801fe102031880282b07e80012c00414001ad2c5200022783b6400483ecba400080803daf00840480060801ff300a1b0804609980fd00000c8038080096bbf13bc800608004270039588048080029300861880342519100080080756b001250803008000593a29b08084279e7800d80800107080023900dfd9019e083efa100031c80820837b890005e8809e08082b500913c831e081ce7f000520823a0804c570039a48004080019903c2dc8026080aa17007b98800c08006ad0386c080709b55600024,
  0x22e40000a08011ab01ac64803cbd79bc00de0809ea100a0088194080011900fbf0803c080049d08005c900558900dc0d1760003c95ac78000e08153af002c14802e0832be7000330800e080050b02c0e4806c386fe4000a08113bd00016880300800b15001de88048080058100b38880440800d3f0918b080160f3f8400c80800b3f82cfe48046080dbcd0037c8806601c0a4003e17636000580801ee30011108002885b140042081afa7000fc880783be4a802640815d63000e9083ae6fee3c029202ba100024080016100a36880140800d850010c08024080161b001618800608efbc90000148004043c8c001408003a9037c54803a2ef4e800140c1ae0003c08006cd0260c8800a080033d3d47b480120803cdf003b10800c0802f57000a388048080032b86a978800e080023b08004a300a5ed00a079ac6400181b75540066034a7000c805ed2002521d9a4c01cc08502ed0000fc810e,
  0x800137047d6c80660801e2504a880844008266a5000e00800603e80c0424876804003208b3b800045c6dc0002c080079d1e3d7880101cf3c80036989664002623b450003c08010790079b88016ab42fc007e08000c50e92b080b60800293006824804808001a301aee4801015362400a4a4ce0c002a089768007233fa6c0016080002f1000035077ad9004e08001c90141e4800608002c5025500801848ea3000b60924ec5000014800a103dd000441edf2800189cfa280016080891b00024c800608048970005a0800c0a558800f008008710020e880240801c3d0181e0802a080008908003130714e500e60800059037a0080160803ab703060c8012084678d0000f08030b560b0001428f0d8002415b920005ec58554001819bc54006608010f104f1b8803609f66c001e080025f0e4a80802a08bedfb00003c845876f54c000c080201b05e9248012,
  0x1691f800cc702530004c0802b9903595880300800557072a688024080103f00b73080060800c6d2d0744800254e000003a080006b10db1480080831b470000a48054081513300028c8070026334003003047400a20800eb9005970804e08076b50027fc801436e114006c59d4cc0066080c499000b48801608022630007a480c60802737004170807a08002f500a98484c204220802dc0803f7900080080c4080015b080024100fac900080e3de80018072b98003a02655c002a08a5731000030801e0803ae101173c80060b69880014040700001e06abac002208000e916db80801202de4c001807ee940030080cfd1002214801e0a69b0001e08655c0050080585b001274803a0d6ec0005a082aa1500029480085892dc00181f73b40034ba10a400060c0af800080747080004a81bc00024080151f000e5880547982100042,
  0x5377c00660801b2f025aa8803451c09000021cf6cc0006080040f149600802812d1d0014a03bde40012a0ba3800600979e9100001880060512ac002c08002570085b48054306224007008001b1080028300a2e5002073f18c003a080095f509088810819d3e800cc080094f0018908098080295d00f14080f008000d303e4e08034049b4800a80801087002418804808006f745ee98821208035a100548c80c0419fcc023a0800065080010d0635810058080368b00507080129822cc0018080774b01b294803c3a685400120801813000ba080260800445004c04805815fd44000c21348c0018080038f035c1c800e08080ab003f8080b808005db005fd0800c08098150002e880360801f910b9bec808644308000e8080100300837080fe08028810bc10480520800dd301f3b080322eb9a400540801c270c4d5c80d80809043004c5480940a11cc027208083570019d88024080f961000500830c,
  0x90391900005080520800a990168cc8062080010d03ad68801e0801b370033a48022113dd8002c024430000c0812811000758800a05c6340002087e82f000020804e04388c0078080035b4051648030b431b400040800955027f84806e0804adb0004308048080130d008a40800a08662a70001448006787620000cb30a78003c0860457000030803808038050219a0806a1db11c005a0813a2d002da8827c0dec60058208149a7000a8c806e088342500014080223dd64c002c04d4dc0010088193700005480181099a4002c080188f06ea94801008006471660148006628a1000260800191049ae4807ea9b788000a02dc8400c2080248500a450800a213e040032080080f19eae8809c08002330d9dc0800c080013d28886880a83fbcc800c40817383001e3080540f19f800a409153070000208280081a0a7000ea08096080033500b88c82ea080037300f62080ae4f13ec0060,
  0x8005958c68d4804808182ed00027c800e01ac90000605507c000a080019900cab0803204ace400060859e150000a0803602296400105bd31c0096080560b00ccd8800e03260c0036037ba0001802b09000060363640028080096b27d3d4804208001d30106b080c80806cf50013408088080413b003930827e0800713012af4846e8a3c880006080c0d3002a748084085cb400940800161013dac80720805903002e38804e084452700003c8032080045500d3188034191a30006c0800e8f0a88b88014665710002201d064000e0804ab1011690800c0801a2f020d28807c16a16000623591c4002e022d40000c01a83800362f7cb400420800d87015018818808001f7009cc880760800053b7e1fc8018b1c1bc000e08022250247108016080024b04ead480a411797c000408000ad06ab5481ce08021f100c558866208047ed00fa4c8012ab46d00030,
  0x46b6b4004e0801edd0341a0802408002d72a67f8802a0804d29000f3c8048afaa8400de082b8dd00040880300428e8001e09cc9c00f608001850608d0806808026d502e66082440816579000588807e6d1f1c04a04b79640058b5caac000808bfb9300002c80840809bbd00233c80041b5c7c00120800c730876a880b40537c0001a027e6c000608003a102fe0080182787700040033c900002097bdc00060807895000dc0801c0801c3305ba28801447f42000100800161016ec0807e08150790000b4800c0804bad0036e48066080fe5f0002a0804a0801dd700e29480548875c4009c08010a50060648028c89afc0002080560f0012e88018085c6fb00008880f60800c8303c79480120aa0980010080003b08002ab102739001858cc680144080001d0ae90080621d2cac02920800eb10691f8849808317ff0000a88014518cc0004c283188003214b0040034,
  0x228d8009608002b301152c80300800e5900182480fe488da0001008008bf32640080261dabec002a08002cf1b36e080840802273000838800c04c840009c51731800361164d4013608002950588f0801e0809c5f00c38480780800257490f748006080260f02cad880140eeb1000160c773400429959a0003203f5ec056a1349c80144aab5a0001608000d3027ccc80180802485003744801e1c1f58004e08006790140348014dae834006a692e50002008ef8910000508012080062b0119b4802e3d3a700090057330004a080112701bca4801ea0c880007008a5a00024080064d5d3888806e080024b026354801e03b9c0000ac85b54004811de34003c08005d100536480260800c2f0782f880040e13900012080155f0023f48006080d3690008a0800c0817a8b000bb8802c03eef00058130f800026358acc007c,
  0x8000c501aad8807ab0787400be0b488801a00802d1d04035881b6080091d001eec848008017f30b74e482a60803821000bb0800a08000ef26595c805608000e3195cb0801c130098000801c7780046081d5750000b4803c0c90540026650a380004080011b08001b10135910008080017b017980804608018d923e254802a02d4e000120800277240fcc800c0d75bc0030080944f002724802a08015110293d080240800fd1142f688038080122b001088803c246680001008076df00bd6080080701300006233b7c003a08003131c0530800c080033b0e4d98804e0827d6300027c800218abf800460809a2500039c8096039ae00056080028101f07c80640800071079824803006e7fc004a0800241080040701e54900660c15740028080ab0b00a95c805a456c1801f4682fc0012a082947700006c831e080002912c4b0801401f10800180a78fb9000008801cc5bc200024083ca510000a88018,
  0x882867000120801a08003b31186cc807c3154a4000e08002930a82488096020df400f4080040700531c82a022c7dc0014887384045608038c902705080c608013d900335c804601c7e800240800125069c90801808003010145e080080de2b0003a02b68c002a0828a39000258806e32d19c001e0802ec303f6b080821b662400324210a8005e082ea1500023480080c946d1000004801005c574003e1ffea0001608001fd5c5d34803e08029ed07aab88004081a543000cf080860804f190017ec806c081b619000244803c03794c00f408003470afd9481500805b97001e3c858409c31c002e080118d003498800617cea4006208008db315578803a0801f4b002544803e374ac8002a146df4001001a9dc000c0800f7f08241c80d216beb80008080155f006838801208021fb0a7f2c8040cef91c00080e05c4006c0800bfb00d60c801e080cbff0005208004,
  0x80307d023d188078081f5b5001578801a080ac4f0022f4803a080010f00dd10804e0800e7d003b4c82884843d4000e04ce38000c08000610297b0800a086e8bd00009c804e08002a1cd3ec08002bc2624000a0801271004668801a0800463033eb4800c01ccfc00820801bbf047958800c0842eb7000540804a09e51c001e0801369038b108028bceb60006008014b10011a08050080c311000d40803c0800a814d0ca88108194828003c08061cd000a4081123abec4008008021a1011cec82343780dc0474076d84002482ffdc001c080166903aaf4801408010852e526c80464c7118002c0804d3300e0c0801c62f2c8007808012c1019fc8800c0f7500000c080007f81b0b8801208000e9049d1c803c0289a4002a03aed8009c08001b102e2c0803c0800611007008800c0235b001021e25bc00cc440c7c00180801ec10686048002262d20002a084f7530000448016,
  0x8008f92c3568806e080059f1c10bc808206625802660800779070a5c80e408006df04621c80466a4d48008608000e3080013301e46d004203095800220a7637d00000c80365f8878002c0ebcc0003408025e1001a28801a2a7e3400a201c6a000ca369fcc009209c51802bc0811c030000f08020b9c770005206870c003008007091dbdf4809c080340f07d8ec800608018070f289880068c481c001e049f200080080269f000ee0800602da2401900809a5500c72c820c104f740024082451b0002148010031344005c0800b1b02dc8c80101781dc003608019c70081908030022470008c01b2d80028055848019abe22ec000c46ae7c002e02010000985577b000b8080163903e8e0808608001af02d69480100800599103a348024080024b0708b480120800035080011906aae90020080a7b90006b880728628dc0042bedb6003dc,
  0xe10b000ae080013d080028107d7d5002808003f10800445003d5d00b619d49802fe08260170000b4821004337401e208000e908001d307343900d008005fb393be880c0082f43d0000788108b04408002c0801145007270804205197c002402524c003008020c503fcc4800a0814a0100135080140800d03017eb88006080215b0006dc803a080085d2b11d8803c0800773021210802a0810e710001ec808c08055ed0006bc81840800d81001f5c805608e382b00007080d8080074506f4c08196080555100047481fe0800a6f0025088084112ad0001408097f700d1a881b607e5cc006c08592c300002c810608004bd08008c30039a90140045998002206d9a4000e080010d08003a904e209002e04575c002c22ef04000a0801aab00cb1080680859c690002208052080040901745480ce8511a00076299874005a08a8fc10000c080a4d11968020e157b0c000e32be4000dc0800a97095f288024082c0230000c08048d8a770006c,
  0x80026b06dd1c800e080006508002330644f900540805e8b004fa080063b09e400040801f1b000d14806608141b9001a40802c0834357000548801c08002e708005bf0073b100567ffc6c002a080076109407080400df7100054080280701c488818c08155dd000ab081f408006cd063cc8800408002b329fa00802c0800bdd0077088034ad064000620725bc0160173634001a080113928a938819c08005b30065708258080e657000120807ab4ae5c001c0804a4502fb8c802608000290e3468804e0371bc000c519b54005445b0bc00645b01040008080384b000a7c803c06798400a802fbac001c0804ed7006744832a081092b0002a0800c08001a52e399880b612520c00760806d99006bd0800e0ef56c00220803037001bf0805c01dc18001808866cf0000388006081adef000244800a021138004408061c900a9c080046b6f880026080085923701c802a08009eb02b0d880606acd3800b4,
  0x8015c5010bd08054080137b00aee8800450fb2000242859a80008080124708dbd8800c080df73000170816c04bb88000203918400ca08000ef0800509012241000608005b3002b14801e2bbcd800360233c4011608022850f65e0823e08002870182348006154cf8003e082eec100031c80240830b170000f4802e03e2f800500808f1d00105880a02d337800740808771000370843008136c700117080060800b8d0ea51c800e09e43800460800c8306ff24801a080163927d34881681130d800644b4d70008c080cf37000f98801008056e7004f68804a1c358c00b80359ac003008007731a34fc801e082ace5000348801404d710005a08002597e83bc8066586910006401fa280050351fe800de0828a570003a482741a766c011407ca1c03bc08246cd000494805e052f380014021380005205b7ac002008004932029dc800608b8100016,
  0x55fec003015b1b4004e0800d210f16808002080076d00c674802408000bf2018ec80f60800449004b08842412c600000e05a124003401fa7c00140803d1900240480460805f6500025880780800d8504e04880140800617004510800c080194500134880421c0cac0034080002908003ad120e1d005408009f721b3dc80621dd8c001cc170b08021008000b3024f1880480447d8003808003fb08004090049d900600c9b78010008000c502104880669982a4000820b264007808066970116848022567738001e0bbe9c000e08030fb05cea080463dde44006e61205800480800097019c5883400800f530034688014605740001e0801fbb000754801c0800115363c9c80625a81580034158a600068080091d0029f080789ad6e000880c11100170080016704cd908130080051b00d2908174a8e65800380800db7476a08803cd523c0000a0211ec006e,
  0x8d6e5b000030800808004b10b7520804809090c10000108058080040f2495a080502d97400090080abb9000b208028082d121000150809e0b6c140028081d563000abc803208024dd0043a08048080019111add0807e0803ba5009c2c8166081087300010882647434c000c83027d00018080d7db00058080f08e85e0004208012790010f480340a08e8f00000c803008033070039e48026084549f00009880160e4da400140807d03000d8480040963b40024080016f03bb8c80da3240500054080032901c9b880600878b4d00005881540801e8f000ea0801a08145b70005e4810c080dc7b000bc4805a082475d000de082780800503014cf0807c08002a51bd5a88036556b84004e100002f76d4f08062173fbc00787e62a40190080b983000b1c812e08001070c3c80800408000f11067e8801a0801ab90016e4803c080025f0126ec80c008007bb066f7c806008023dd01865c800450b74c002a08008f9007050801e0800d0f3ae75c803c,
  0x829fff000060830008000290b9fa0808c080004310524880c021b278025009a4277000018801806cb58005c35e6c00028036ab0005c03faa8001c080463d000f008020080042d0ca84080663d8b5c000408071150003b48006080029308d2a0809c01a65800840265e0002a08227fb0001d4802c082662100037c812c08075e500226480781ef1c4000a0800e95007a888002031664001c1c75ec00480800161023ba480bc0bbd74023203aa70018085cb30034e12258c008cc74aac0036080026b021230803c245ff80004080562f0005708036050394009e0806a67004f8880340846517000240803208012fd00205c800a08005031b385880420800dc70032c4803808de52700004480586450840006082dc0100013880201ed04800e4080033b02c21080340800de505bc98802a068ea4004408015490030ac80189245cc00540ca00c0022,
  0x8b7d6f00006c819208005cf9c9b88801a0800a390c6d548054083fbc001208fb480010080c8810003d88020088da87000028805a08003ad04093480be0801aff0014288194080010d08001bb03ac11007c48b0580036080013728b984800208233b3000358809a08001a30a818c80020d9c10003604415c003c08000bf08001cf07c655000a2c6b08001a080f1ed00373c80367077c80036080946700019c800403c84c000c0800a7f0bbfd4801a04251800400804223005fe88056080f38b0001cc8052adcad80104048dc002a635500c00ae082858009039bee8012408000d324c750817a0801da5000eac8086080038b02941080a208004b10034648036080098f00bf80804008012792c580080080831d00012bd0854000a813f78003e01d77c0004ae0864009e286258004c08001bb0dabe0807e0862edb00018c80140cc52fb0000048004080092b4f3ee48066080035502a4688084,
  0x5ef20c000612f04800300802ba50388c8803c080241903fe7080b606485c005410e4940010081ad590007bc81220803cf70010b88180081ba4b001498819808e9d8004e26c1f400049d1bd4006008000430d06ec800c05313c000c10000ad131e14804a158a80002e0802fb3000e7c803267ae40003a081234700041480380ed37c008e08074e1000b408026080060da11b3c800a0b32200032080013d01f9948172194508014a08000b3080015d03345d02ae104b7802d07b3e98008808000c5033c4880b4d1fb5000082c11000024aea868002208018e5002994805c08001b71bdbf4805e08001cd0135008012080edd9003b1c808a9247f8002c0800107080015b0825b1002eda064c0012081c7330009308042080815900315c802407e84c001409f68c0078080004f05396c801e08048b9026ed08052d00b0c01be08018710765d0828c1624980156,
  0x80018d016f2c80060962d00078080002f9ebb008012503ea4000208027af00e8a8800a01ef3c00320c6020003c02a50800280706980030691b180032085fadf000034802a0800b15257d808054051ea8004e08007cf0192a4803c12692c003a0ce13000724b6204003816498c000a08005cb063b288078026ef80002080040f1f6a548024032324008809923401b231658800ae13189c002e080009735f28080c008002ef117600801e0810ab9001824802a93afb00050260350003a080001d08002dd0933b500c2183338001c6556e000d4080614b01f9a881840801b3700b010812e6aaa8c01f808b056f000044802402872c002e100000d08000499f3301001808072d900ed90803c0805347000678801429d730000a0438540044082273300064c83b20b54d0001408030a903c62880465d07d4000c0895c4100003c8018,
  0x80194509a7bc802411ccb400e2113d480054080690b0007e0801e0803121000b4c8032099280001c0f4908012c0800107080028d01ef31001e0801a2d0015b4807a08000890d60c080f0207ca0015c080119b0022588168050f480138080c5a7002c68815c0808c0b005530806a03720c002a93f0a800f2775594010c080006d08000830d4bd500120801afb015768807408005091a5d00801805efd000520802813012f8480b408b355500003c804e08c798d000018800608010a308973c80249d1034002abe81800024080006703325880020807f190008d480282000007c3279c806c0806fd700093c8038080087100f304801208051230002d8806408017d50e511081465cd1940046081fc49000108802a0801a5101e7bc806c080692f00f354803204be18011e01eb1c00d207afe80120080038b3d7b9880c808000490811a8815603b51c0076431dc0000814a5f0041205133c0048,
  0x8018711e8e08802008007cd318548804849caf800100800061b6c35880960800aed005e74800808065fb00194c801e0348d000788bc8e000660800c6d00134c80be0814f570008e881ec0318c0032c0801093053c4880b20800f4f28c8cc80260800f25000ed880461339a400300974e3500000c801417d0d400600a516c0040285f5400ce080ecf300090880064d51fc0012111308006608040870029a4804e08001b136025080a00e1090004230cd2c00260875c67000160807e05e294002e3841c8001ebdc114002608017c9023fc080fa034374024609edc0041608031ed00c364800a9a3f800032080006d4f2c5c801c080042d00a8cc802a0b22f0016208032cf03c66c807201eaf8000e40d7a4000610b140007c0800d2d028ab880200808e7300f808800a08004cf0e864480a4030cc400cc08ad021000074802476319c003c,
  0x8011e7001de8807e1b0594008c08292e100053c8048176d5c015608013d9002588834801e5f80030080295d005f688052083127100018c8080252784001c11c84400b4739efc006202d850002a0802fd10349048012080585b01ba8880a6877fa4001e08001d34110f0801208002411923cc8048c8a18c003c83d96c000608002d700502880260802f0b00854c808e08013ed00627081081ee340006201fa6c005a08003cb069928800a1f7a6c0006080122902e908805a07356c005c0893df700006480520c646805ee6393cc00a453bcdc001c07a844001a4f4878000c22a0b00066106e4c002a3c1910004008001cf01f170800608006c50228fc808c08117a90007b4805e080362301389080cc03c22800b62c4fc40010080f53500459c805408027c10037bc806e0806c7700fdd88018222398000a082f1b50001748066,
  0x800c7375e400800c080043f05ede880260800ce3060284801c178f740038081bd6f0003f4805a0803d2d0507408018080092f02ffb0805a080069d1d962c803681fc10000ac6a2e400ec02aff400060464c8000a1d2ca400300804bf702481c8030b91c84003c080029378459c803c080125302001c800e061dd80060080115f023ed8802abb89bc00160800d3f0037988014022d5000542be268008807a3b8006008001d3008e088008066f98004208000b3080041b04399d000a0808ef700ac50803808003a92c72208018175210015c088628700008880520805ced00033c84fe325f0800a84daeb8004e0805cc30066b482a03800003734d948020ac49a400060801dc508ed2080100800083077d008008080013708002d702381100300827ba7000eb080360800b5133128c801002100c007201bba0001413ad380018080025908004270094a9000a08010931e78fc800208141ad000af0807c,
  0x291f8002208147d100183c80a80802d7109852c801e080011903eb6880420801aad1f317c80020c0da0004608004e1005fdc80980802195006f448012030200003a080784006051399c006855b41c00a208000bf03b21881fc080a49b003b40827801a3b0037808c4e7100002080043c6d08001a08009fd00a57c80540804339000a9c8034080021d03939c800608001cd62b8a8801ed2722400629b9428000c08ad90000c080151103c4e88030080b3810003e880527ac97c00802af4540022181470001e08005930bfeec804208001fd091f5080202ae93000600803b4500083080106ecc7000060298ec002a03b850001203251400123384a800ae0801c8b03a074808a197c8800680800f4d0039e880ba3ab7f400f408016970ba954803008190510001bc8570080055703042c81ca2566e800600801ec500fc68800c08003053b45c080a0,
  0x6c4874004e08006410e42c0812408052610002e8804e7dc16c04b60dac700038080005303b800803007e6e00006080f13d00506c8010025194001a08001c113114080283e11b00014c0249800480801a050022b88076218f0400fc17fb2c0080a684ac007c01d3c4001806db9c003c7dd51c00140204d40018021bb400060d3550007808011c5009fe080b4229ee800825c87ac014608001e70643b881142164c00034a20e580012db0aec003c08016eb02b6ec806e031a60000c2e69d8002a08459c001010c0d4008601f6880102085ea404b00809521000994804804433c00768b1da80042080139d0019bc801889c7e4009e08001250141b880545b3990003c0a28c6100000880be0808233006c9c801804e204002a0c6138001e22df940032,
  0xb241e80016122664008c08a405700005c80060801c4f045c2882be0eb6cc01183fd02c01520802fe702f128803601f274008e08001854b5f108018080055103d9e08020080020908002230550a100c608019ed002a14825e08307ed000058803c6ff3a0005803a7d000060800fd1003834802408006cd7dd45c800e080085d029200800a08007eb0293f4802a0800c61192be880aa080ac450066bc80280800fd3121e8480120805777002b508002080118d0332d4804608000975454c080ea080040701662c804a08027b300e318806005c84802980809dc30009a88066b1786c01b20810b25000db8809c0816d7b002a80806405863800966f912c0126080001d080006712144101b6083e785000054803e0800d550150c8800a08011ab005544803608001e7724848804a2dc644002808041f902b6bc803208008f500f3d0803c0800c8900cf28802a019a0c00720800b990153e0801067884000064174a4000208027c508d530802a,
  0x802239144d6c805808006a3009f0c88c0257bfc0052080003b0c1cc88014080385f060a4080160860a6f0000548002174610007c085bbcd0000a8801e08033a3002d6c800e035a4000580804bb3004fb0800e7b644c0018202fb400420803067000740800608006bb28bbe4802a0801e3d000a60800a080016f0126fc803e02d2b000040802c0f02209880061824fc001e08268000240ff9d8001408000df08001af01621100700adcd0005c0804f8102c27880945888d0006e9b53cc003a080038f42900081100494e00124077e080134080025765dcd082f8082556d000fc0831e04d9f400486b62d400261c5e080030776b78001e1dd6740006080055d48e380801208092b90114448094796d640008708f4400285261ac001865157c000c08001150781ec80122285b8005a08000a7040464802a207de0003808015050027b0803c,
  0xaadcec005e080356f00ac2080500803857012c808066080c03b000adc802a2962a0002e046b0c00188e1ff400da08342230000a0800c02b1c8000a0803d2d000b34808008021730019b48012080815900809080b8296220006c0801de1030408806201f1140004082f78b00009c8026021250004e0afb1c01ae01abc8002408067810003f082360801327058e1c82e6a27248006e0455bc00162fb8f00038080c253000c80808405c7f800e208003a1009ad4801853c274000808d36db0000148016375768015c064410004a135c74001805d16400240801b5917111c802417e094000a07e8880080041c98007008001bb016e1880c8080184d046b6880220801ab1002d0c806801c13c002a33379000940801a1705c3b8802c080107b0021b0801c08031d50009d8800e081ec3b00040c800a08050a1004ed88024080017508001d30376e10032,
  0x8082070077c4800c28109400660801ee300e58080ba092c19d00003c817a31d958022852b8b8004a0800095067cf4803a080139d0e88c080060801bbf00150c808c2862ec000609a2ff9000010801008266e30000f0800e18297400240807e61017d7c801c080013d00b2bc805c0802eeb02c4d48246080729b015cb082b801da2001d208028210006e4819a0801b2f089188803608004095366748010c1e72c001e0829909000180809e081a80900023c8010080149f002934804a3840d000342047f8008c02275000580801a1101cda0801243803c0030080024108003b3009c6d000203bf38001c08002950d8120802c0a76e95000008801c0f4290006c1db9c8000c080003d0538e0801e0800bfb001eb481100a0984004608167230002e88140036368001c080370100618080444369d800d609900a900000c8150083647900006c819208000590386588002032f5c012a0800301047310822a,
  0x468a5c000e84f628007c08016eb0009c080740831f270000b8803a0845f59000084804403e38c018402cdb40036cfd278002612370c015612d3900150063f5002045b4ee8000402cf40001893ef1000f60a66a7f00000c803e08001252e6eb8805e03b16c00180821dc002c08006d30458cc8028080eb09001224800c0908cd300005480440562640070080026501830c80c204cb70038a080063d040b2c801208007092813f8801208011a1411d4c801831dbb4004008046df0301d480061cae98004e29cf4c0042080033700646880201a5568009608007bb049ffc8022080086983ff588012080ef9500126c80146dd09c00820801543001a5880a208bbe3500005481d0bb4b3c01740bfa0400223caf08003c2b4550001808008e91a1ea0801a0800e1d173ec4802e0811de50000f0801808013270dbae080061542e40078,
  0x801949009e94806c7a64fc000608002f9bb464080d8080029501dbb080441aa5f800641d73c00020080a4f3000400805408003df0ce198800a080089f0026f4801e1365d8003e9aea84000a08013eb001e7880b42ac8d00018082fe0007808028bb0059d0805469d6f8005c0801ad7001db0848c0800265080033500c9e90046082d2db0000fc805a01d958005008067130193b88004080df010006f0803206733c0022112518004457efe0001c08006bb007cc880180804a8700cac880988d37d8024008026690f89f881442f8240006c24f1b8001c0801c8b03ae30800c08019db0053b8800808018fd001d38800a50d1ec00360230e80006080a6b500021c805a4bd8180090090168010a2935c4000a08000834c2c0080a808006d3487410802026c050010e08f73b700001481de09f348000e080236300f3f4804e13c5e0003401ba680012,
  0x8000bfb6e8c4819c047844000608000a704969880600800e8f00c8e88012080044506d20c801208001513808b0803c08018df0009d88026074b34006408024af006ccc802015133c002808001154f6f8c804a08003d1004ea08046172554000608001c103b538809008265fd0001f880fe30872c00280800e2f002eec810a4347b8016e15cb24017a5572a8002a0801d5d05be1483180808a4f00be0c80a20806fcd0004f08094080386f006cd8803c0800ddb008850800c080004308001190a6f99001a05e40c001c0800de700e09480900800329c1b624801a049a680052083495500021c8002080127d0f761080e2251814000c080bd5900120c803c026ebc007278df6800260805e1b0003048046080059f0033c0806c8f03b800c84a5808001e080085f001d2482460800377019f7083cc020e28004c08000e508001070139210068025db0000408016330456d880322f4d3c00e20800065080030104d2e1001e,
  0x80fd0d001bf881c00f2298000c2c3b2000320965cf7000014802a1570880028080e0d700010880140800035aa2f108094080018d0353b880266c1d84007804b10c005a093c5800180800265149a288070461e3800c635e68c004e110ee002c4080d951007098823408006fb00a83080200805707000850804208004d50a7e7c803011455c000c082296300008c801c04dfdc004a080127131c7a8809401c5c000807f6dc0000608037a300088c809602b198004008010f1020e38802c02f75000a2036adc01cc1657140056115e68002a0800293047e6c80a202b730001005ae1000080437e00010035c4000721443540018530bd400080802b3d00a99c8040080022d043a64801e08005174e9de0809c080e6bd002f58800e0801085358754823a2bda980010083c79100034880f21298a401aa091967d0000408192,
  0x3d0c4800d212ef6c002808000c7189444801e0812e9f0027d8803e0ca1a400480804b65000d1c80a6080124706e73080080800b470045408082086174500018c809808000e3080028d04660500ee2623b000021f34d4000c86968c005a08f5c7700002080522fb01400141c1bf4001c422f1c007408007d30ccbe4800408012d103fe4c801e08006bb1426b080421732a40024081d75500009c8050096ecc005e1933f8006e07935400ea0288f800c443dfd00114086778006013db9801440800af10068a081aa0800097150fcc811a080158f00130880aa08037f103d8f480a6080013d01bee881e60809c4d0005c4802c080980501078c802a063740004e08001397c2b2c80600801169418544801e0803aa50035688024080079d1c51608028114bd000304b7ef000980800bfb0705808040080018508c10081340800a9903a888811808002ab0258a88002080ced7003ab480f6,
  0x8006d94dea70800699d02c002a0800c730014d0809c354258000e2dc9bc001235c0c8001c08005d1011ca08002080b79100017c8054064f040060080009d3f86bc8018786b24002408001bb0402f480b284403800020800ac10035d480c03bea6c00c60dabd80136080004f256494806e0806661000dc0813e189d9401b40247140030080b6590010748014080065b31f8a4805a08008f9001e20806a08001b708c09481440800fe90b4b1c80c612e9b8013e0bedc401d62a5b3000040800419012c1880260800049080009707f95540160274b0000c5ae6580008084c3db0001e8801c080011b080019101db51002608079ff001724801e080972b001c8880700803be1034d288014c5e5e0004636dcec004e0809a57004668807a0801bef1abc248012089c643000020800680630c00ba08059d101dce0804826ebd000280f81000228081c69300021083985f9f800114,
  0x8044bf00055080465fd5ac001e055a28000c3bb290009608015b506ef7c806c3cf65400fe02755003700efd900018080061719c680800c9001c8000c05f4f0006c08002ab0066a88008cdddf80034080006dc62a00805408008bf199458803608060110002f4800208000b52a9ab880346d878000300e2fe000bc134e8802460800df329ba6c802808001fd53424c80180916ec00362c4c90000e01bc14005a0804f870072e0809608807e300013c804c10ecb400365c0af00012080033b0abedc80549c3174005002557c001c0854b510001d4806007c8b400380805cbf00055c803a08054a9000378801208059f3002a6c800c08006df079074801e0818101000630800616131c000c038784001e08028c100d6b08206178c5401600813bd100189c81980803a6d0011f480ea08007091edec08218081761d0000d0800a0829b3d00045c8006,
  0x800679004c748002044c48003c790be0000608010b102e054800c080acf9007204807e36e3000040086da3500018080a20858f0f00009c811cd42ec4023e08339770003a8810e08045c700084c831e346890000e0804a870021f4806008000b527176c802a0ed500000c053d5800601b26c800223b76240014080064d00dbac8004081731b00060c801e080249b001b1880600841635000048806c0802597022aa08002158f2c00120cff280024db00d0002208e4df7000024807a08001a50332c882686c8ce80018050cb8001e0804eb300876c800e0811aef00026080240805bc90002c8817208f5a400620b38f0007e080ed1f00078480720800aed021a90810203073c017408005930ac7a48132509bc000220aa84400481ac00400262bafe00058080006b080010778e79100440829339000a88806a17d20400080aa4640016080179f02e7888074,
  0xe4fd800121a69f4008631d338009c069af0003c080035908004070049e90028080380b050028803280744c00480805bf30084a480a23b7c50000608000c101537480be113118004e0804a8f00fc5480200729340034080013708006230204250062080bfe3006d60809a0800ef900b4cc800e08006490251b0800c0365380012464a640046a26828001808000ada72518803865ca680040052218000c1715d000060800fb35312f481022dea0000420802c0f0251c480560800a8b00ea1086fc0800de7006188800a0800aed0e2bcc8014080b8bd00b42c8022080c0310003d88038080786100465880600807ce5006398807e1c159c000c0803e2f004964801e0800b8990ae288034080142101251080060b2b2400c00800dff2e218c801479234c001c08010e703960c803208119330038e080660803bad001f84805a29042000300805f7b006a4080282011b00012080302304359c8018,
  0x998600012081ce97000d0c8030094c24001601c6b0001208008718539748006026d0000a4d067d8005408066970213d0803ab7f96c000e13ac8000fa08080650011ac83f20800fad0be8b8809612241400463894f001460812d0d000dac818007f9dc006c080021d0aa704800a0801f751263d880480816bcb0011b8807e02fae40054081708f00044480360800ddb0ffcd8803808020b1002c188040080131901f818800e080724300070c80422ae0f8001616919400da0239f800345ffa00002a06eb8c00260239600030080035b009d00804608030bf0062dc80d4db748c001c02555400183d899c001208000c5d6bb4080541bf798009c0800b6f148b608066080bcb700125481e00800fbb002cf482780800bdd001b64805809201c0026080022d040628801e5bb1fc000c05270c01600800bcf00d65c810a0800cbb1255c08034,
  0x80240b000a4080040800293212ec8801a64596400540802e2500a61c8060080038b017f6c800c100001dc0920c80b208bb33100006080cc08011e714260880a8496a88023c080035f092440838e0817e15000174803806a2c4003c1af134004c08030d7008e2c800e02bcd8007e08087dd0089a480040809cfd00096c801a087da6d00007080040bfe08005a08031d503063c80060e9fb800360801b550043ec80ae180fc0007a0bfec40018080993100b78c802a066aa800224c30440008d7b2c4005808ff23300003c805c178b0400dc08001c1090084817408009ad003774847a0800a310d8798815c03c84000920a44740024080be25002cec800a08001f30800241012fc1003019ce6000327b00ec002408001cf15334c801808abe6500007480660800bc300336880580800833007458800255c51c000403e19c00860c59b0007e0802a6b00946480282b04040062,
  0xee85c007e080115900167080044be4d8002408000a3080017f09fa2100e609e72c00884ed3d4017c1411cc014804155c004204c45800920443b40196029fb8017c080025f00dcf0803638e144006a0800d55028d70805c11c8d800100d23d8000219a35c0076746718008cb21590000a080075700bebc80320801fe7060128807c0266a0001202e20c009808770c00c0081fa39001774816c60c954018802c2cc029208000a70aa040815e0802b9900094480060ad1b80018080038f76a8288046039aec002a080224f06349880480800fd9012fd8801e0804a81000b64805003170c008214f4a8000208000c108000c72a15f5000a964020002c03dc28006a080908b004b0c80065f4d0800020808a2300f22c800608006ad04c688801008045ef002628804a91d6bc0040c33bf4005a0801d710098708038,
  0x80018502ef448056180058002e080011b3332ac8042080155f2b67b881ca070c040066092af9700002880ea0809c650050e4810035c3ac043a55fc90001c08002333c2c88804e080368b00717c807a08001c900f1b880520803a2b03902480022bef4000580800aa921df508042026b2c001e633510003608004d5004b24800c193e9c00380cdfb4001e1135a0002a0924e9700001c802a855518007c080071300408080de080056502619c80320800dbd05d020800c67a7b80066080305500098c804e2325a000c608c6f3500006480f0031e34004001d4cc0062bb1e1001540800755da1e28804818043800361cbcfc005608000951130e08036080c221002ca4804608011fb13ae6880de0807993005a3c8026357ee0030c3e7608006a08005f3622c1480925b6a30000c0bd3980048038cc800824a5c44005411d8940068,
  0x8200e100054080a808001190242d080306724b0003e09191c002a0800287007ac08024781e280412080430f0003b483aa9f4e80002a0800cb30016fc801c094494001275dc5000740805395010048801817c788000c046460000c0816e5b000718801e11470400469590400030080059f327c60803c08008a5003c788020626d980010081bd3f000138808c9e3b9000340800f952d91c8800c0859afd0000908038080ff4900068080ac08008dd02032880260835fc009a080038f08008e9004a590462080c46f0046d4834e922bd8001e08104bf00012c806e08ecd95000050803a083d8f700020480380cc26c00220803bad0013988024a98fc000080800293008b90802a0803e1d00e24c801e0860e0002408002f5ccb758800a081650500030c806e233278000c087fd0000c08058c70231888036085c3e700005c80405778cc00600803c850005c4803e0802e03010f908016,
  0x12f64000129b224c003c08d37400220834f4300006080c2335584001e08028f7070a20849c6dc398023c08bcde300005080642f3c5800540805d4f010c80806008009491e5dc0800208001512df4fc804e08019ab1e06e0800c080008b03ecc8805a36be94001e3ddca8006a01ce540020c6d70c00161166e8000c0801b9d000cc08080080ef1b0029c080580803ba70011d0800c0801d3f009f78803802724801420800bb90049d48072080024100fba0808c08657f10000688126080683f00057482b80800bf500aedc819e153ad000f60800e5d006a34802218b7600006080015d16374c80a8411ccc001e0800d0f0068588012080008b03e5bc8048081a5010002ac81145ffc0400020806d250111e8801c0800aab002d90802a9cf0cc001408000c701ba94800408005cb00525c803c0801fe700126c801404f7d4011408002f9026f84800a08001c908006c500f4b10048100001f34014080c0,
  0x25f8c001e0801b830605a0809c080007102a348803cb5b9f000440800209009b0880520806809000d748030050754003c02cc94001208081a7000348803c0812077000e108078141720002c89aef80150080006b2d39588214158340001a142bf4005408057ef028054800c0800b0307bc1c80582c97cc00440801fbb11605c819c03d35c00d808118bb00020482ea08003590a43d88022080345701d1548020082aef300006480ee59f2c8002a04b6cc001e08001bb182a188020080349d005e28802408001910598a0803c09cf0800d60807a6501125c82900818151001534802e080158f0033c0804208000890506f48026021eb000248ecaf8006a08000a3121ac480fc64482c0012087a3e9000078803238e514001608375d9000378808a2a1674005c0a0d14006a08001250482b880060806f1101203c8056100003b080009706fb3100340800b930d9b7880120800061080049d09ea0d0002,
  0x8114eb000318813413df8000280801bef008d908018080033b008a00801203435c001a0bc69800520aa2bc00080801d3f016ce4800408003470d2b4c8002083f9af0000688030540d7800840800e17002c80806a0f32dc011a801c4801e0079758040e02351400de0800b9b1ee220812c0c04c8002a080095f022224800827058400120800b5d07a8008004084d38000e115b64003608012730022d0805251249c00562a9860003a069354005030710c000619150000280800f47359e50800e02720c0042080245f00077080040b2ba8004201a64c00746f142c009a0a078800c2080433701c9cc8072080038f00c50080f63b3e24027a03636000500801933015e8081b60bc764032a17d2c0005a51e1a4000a0800d8d00b0b880020c7eec002408009f70036bc800408099cd00867c8024,
  0x8007b555c150800c579568000c0804897005ec0803008017cb00f8208090080092b00374080400806a7b002f408108093633300003082a0080346902769081460600a40246086d505000158803c04d0e000127e42bc001c0a2932b00000c80322059a0007cc3400800b6019cdc00e40198bc00c408004c7003eac8014082b8e300027480060800e1d0713d88010080cf0b0044e8801e03852c0050080422f00330480a008022f7003e9480620e4a18005e080044f46938c81fa0806d7f00024880340800ed5004560802a04451400ba032c28001808010c900235880300803ee10018d8801e08000a70800617021b4d03420802a9d001ae88014c709a00090082fd89000a4080181fb310001c34b318003c05d6600072d133c400140419fc008a03d84000ee0465b400c818ba6401482572ec003e08000e308000fb0e9f990036121d0c002490c2d40016,
  0x8017c912d428802a080089f0021cc806e17501801f277306c022e0aba51500000880180b32480028527898005c09a0759000010803c0862b2d000058803c08000610800067043de10004304938001803b1a8001e080a3db00033c803c072b7c003e0802c2f0117e881200835e75000058800652a4dc002e080478704b090801808025ab00f8a08006d0d55c00140800bcf05156c801c08f454003e0b08a6b000008807803b108000a09dd0f100000c80120902761000030807a0800f7f08801c805a02b6580010080033b3420d8801208029c303570c810843041c007e01e888020a081a5f7001cd4802608019db0008a8814e080110b191c4c82f4abe5d4006030b3f4002408216170012fc80120800c11001c688038394868005808039b3007c088044d91f20000c083b1c7000088800a87de0c0044081938b00170c800c220384006061978c0072bcfab00060,
  0x80074fb8bc54800e08001333aba4080b83d749000240925f8002c0800259010b7080520802c350122ac808c083b9ad0001248088080051701719c803e082a6af000068802a0800407051a6c801054ebec001408002efa013748018080247d00068c80466467d0003c08c2380060080d709000f78808a308cc4038a0a3710008a080091d4d8af481ec080517903819c8224080444500e5cc80762157f0004461d428002a188224004e1b3bf800220819240084080745d0048cc80120803c29000b28800208170bf000c64804e053f780012080139307c1b480820801445038d60802603863c0064080025708003550329dd00200800c11001d9c80660803b53004fc0803008000df080014b015d61000a080029301f02c803e0d1e30001c2886d803a4080081500c430803a0839e650001a48020080153d000cac800c27fa3c003ab13b70000208029030014a4803c3cd774000a1aa4800024,
  0x928a74001208796bb000020802a34e7fc000a08016b503aea8807208009430212948056080c635000de88012da7fd400042ba7540026080058f23933080a20804f670080bc803c5595440010178944001a03c8e0001c0b11f8008c3286d0003aa00adc004e0813a69000a80807e0800d210019ec80b4170f1c030208003f5003ba8824a67e684004a03131000060d396400b442386c002808013ff0632048138c7782c003208151e5000188807041af1800501be7f80022242b8c000c5526fc00e40800ceb001f8c806e0800905031988800a080092f004854805c085d757000064803c28fe4c0012022f9000e208016090020ac801806be140020059344004e081098b0005e0800a0800dc706c4748078080022302519480b6080006d08edf08378a52a40029a080161301e38c80220e34780096080446f00f6fc8060,
  0x800827069e9c830408002a100aa0480620876945000028800a143214006c0801223011b14803c084973900036c801eb14fc8000e1fd744000c08131e7000964803a08092410009c0801e1eedb400120806ffd002ee0800205674c002e609c0000020800f5b64927c8018863c6c001e151630001c1758a800080644380076ac8aec000ea1b640001e6222a400c42c9c4c0014629bb400900804fb7000efc80420800ab50036d082b808847ff0000408088080ed37005cd08020057970004c080d7db000af8851802ace8004c08084f10055b0804208132050002c48026080020b039040801c080618b000438804e08322c0054805c440020080a3a5007d0c805e0800443020268801406062000060afedc000a080299b00bd00808c080363b03302880461be844003c1ce66c001a087d70004078a890002601ee8c0030,
  0x11d774003007d22c022ed02ac800140802f4d021ac0800405392800140801dc5005650801008001190485d080260800283007a9c8006080013700f598805e080e09500066c8018a04a0c01b808013692aa414804c081bd010000cc80a208012bf002b2080860800f9503f70c82f205211002000582500048080049d0372a080243647380034025cb000c00800ae700aad0801a0bd584000c080085300274c805ea91778006814549800360812413000a94802a0802d1d003d8880c40802e6f002490801e1c050c002603395800041000029060300803808247f10001f0800c6b9428003a0801d5d0016ec80602b146c001208007eb0deba0801a081c5830003dc8052080013308002bd01f429001e081199b00021c80480800463006a7482f0080013908004cd01ae0500360804e35036550804c26764800362a750c000e0803f6700a49080420821a2b00119c8082058ba801501a2c08010a,
  0x63719400ae080f1b7000138804e11610c002a080228507543880720800b9300c2648002081333d001e508030080416b00175080184f5280000a081b487000f0c805c083dc2b0002ec80061600a8004e080d8550010dc802a08024d701b508800a08016131132bc81c409d08400e2080ac37002a48824e09bb3c00ac02ae0400cc01a214008c03301c005a0830bff000100807c081eb230017b880d446ae600054be56f8000669508c00580b640c000c0800a9f05114480720800649480600805408018d71200d88068080082124348880160800c2f4afe44801a08158930000c8805408000c11109808040080151f24b100804a205b040148023d0c005007c39402520801d53001348813208091c1001d9c8186080040f02e47880220809a6100018c80300a3756500000c8002084049b000380802203144c004a0800611acbcb8801619ed5c004208002f586e728806208058970174a48088,
  0xb19a5100000880280800fa100181880680864e17000088802e084570d00039c80300296ac001208009f50019c880aa08016c30f959c800c17d254006a03391801040dd9c002d601b89c02520802a9d0044f080100815869000510803008007370061b08006056d3c0018080015b552024804408174a9001144805802301c00020351880078025c8800040ee380006219ffcc0064082e79f00018c800208018d9011ef080180806f11002840804c01b4f800cc0f2e5000023d9dd4001c080580d015774800e08042c50004e8801208007db03bbb480b48d99ec01da080138b00116881a201e15c000c04adcc003c81f264005008042b5000b74806a08146c5001d10804408003fb00db088034080141b00ec408036080016f37b6548024094c14000e122f9000ba080232900170c81ec08f819d00004c81780805b8700195c80020801df500109080944324c800a2,
  0x2f851800060800a7b04d394801408fa8c0078080e9a100043c8070072f9c004401e04c006a080173300e238800e0a35a4013c08346670001ec803208005e7021b2080281b06900024080356f0400388032080556301aedc802a08005097803b0801c08023830313f8800c080043f004c80804410dc6800cc0800b890063e0808208433df00005480e009b714002837c3d4007e1abd100024032e38000c08001375da470802a08284b9000144801e0800445009de0808606148400700263f4003e06930800e8027d3800143e1b0000400801525004980808c083f23300026880280811abb0014e8852a0554ec0016080004708001fd06be09002a0800d2b0037ec801a08723000543e9b180004080003d06e16080b41715b8002c0800a7f01e220810c0800f43255918801e089a6c00bc08007c938b7148034080064942a11c8026037360007c080269f0f24788110,
  0x8000d30324cc804e08000b54b35e8801808059db0268f8805008002a1243d78801c0812ae70012f0810a0800d87002c0c80ac1926840032080146f0087a0801e36c644003412786c001403c0d4001c0800cf7001194803258f4a800360801a3500cd3480220801bc5003a088060080003b08001610ae9a90030abf678002408010251f2ea080de021444027e09e3780324037de001720804ec100108c81561bba9000f80800a8107bbe080160802b6d01d82c808008582df0001ac800a083e200006857bd4000e080067f008c48800c1129a0004e0803d0300796c8006080079f007ee880163ac79400122ec3f8003808006bb0045c88054c82f70000608027b30d600c801c193fec012e0805921002ed0803c284ed8009c08028df000640800a08096a900021c8384712974003040e21c0036083101300013880f212ab5c033008002ab42908c801e080446f029a688070,
  0x937e0900000c80601e98ac0006a4dbe8003c080023b017ac0801404a218006408001df0988508104082e7590001b880ca08001c12fb9a48140ae628c006614586800b2678e1c017c030c4403e80800101080024b037d1d0014db393400584d26140018021a44001208063c5001ad080300800971007350803208242ef0006f480369553a0001808001250306d080106b21d00026cc66c4003a01df10002a89078401be0f5300002e0874da300006c80780813c910000e48012080b569004050806221c014007c082955b000bac801a08008215460a080820659dc005a01b198004e5edd84001e0800bf501f8f080902140b0006208001f7080039701895d008a080a1fb00017884b0aa6de800180838d9d00027882280800fef13fe58802e080035900567c804e109740005402197800440801c2b05587080b808000bf03e820801a080214f002cec80ac,
  0x319584003c0981fc00300248040038190f040040080458f00762c8036080236b07f1588012376d4c003e75bf7800161cd6c400189c5b74003c101cac00740801c33049f04809a08059f3000948800e0c15463000004804603d380000608001cd017754810e06cee80552b3af9c001469b11c00cc080073764f54c804e08088cf0009f880520857d5100006c800e08012fd0148788064101e5000060813679000abc809c08004270035348044080349d000bd480e2bb6740000608009a306d1dc80722997f00146080184d00af64801601ca58008c17e88000160800cb31d7d8c80560904e8002a086c35f0000c48030028334017401eeb401a408003b302260c82402e75e402a40c5f4c0014080e04500073c8006255f580034081c7630002a08014080d55f001fd880a008026dd002118805a0800649c3822c805a080d7b10044d08006,
  0x80cdbb000294802a08001c1080032903b431000c08002dd00d3f8800e52a4140018080037300c43c80480801319000bd480100801fe70563c4801201f008003603a224001215b058000c08000df064dd0802401a868002c0828603000a10839a0800e7d03a65c808a080089f004908809c0810c4b001a7080e63ba3f4009c02636c00120814dc7003238803008000f108005950184e900640992a00008446ef0005203bd6c00260801cb7029b608052062b7400a4131a4400460804a81000738805a2609f400ea0800481032ee080de08005ab0507e480140828e4300062c805208032090077e8801a01d47c00483d1e7c00ca080e2f300264080500800cb344a26080d0080341b00168080500800061080011b0d8d610478080fae7005f1080b008459fb0000508022080085d0794f4806c08232c90003b4801a04f34000481433900030a9c4b00048080007f0445c080de229d6c00f60632d80016,
  0x818c710001b0802408001a541fd488012080028305976c80208b642400d20b4320000a0800b572711f4806801ea4c00ea0801e95009ab8800c08000c508cb90803c05fa280022080040900bcf480a808023c900374481c808008510b2c4485ba08022e1025c4080301a6660001608024430733a480fe80c8b8001608000b302a0e480140e2bbc002a08141d3003b90801e080705101126c803008003370366dc800a01b4e0000e08018710ba0bc800a08000bf0800751016c5100127d5fbc002a2ad5a8000e08018d90015bc8010083ece100008480863b3630005208000a705c094801808003c70233c4803208008db013eb8802808000610897a880b00ad7c800b4080015d014d2081a208057ef0041ac807e9b1d20006c1066c80060080027701cb1880e608034190098a4803408001df00efc480140515a40096080087105b540801e1688d400be0802f83000bb88014085f30f0000a08072ca37ec031c,
  0x1aa22c0066080a39f00590880b40801a2d0cfd9080121e7c54003a37b1f800303269e80018089875f000048800c08006ad009930803612095400740fead406a88a33bc00281ba2b40042082a5f90005b880120804f9100044480621ace30006c0805bf3000a188022080071f19c3bc8024080033500609c80240816ab10017c4808c0800c910020a480421a24a80018073718002e078b04008c08016ed19774c802230b34000182ac9f0002002a2b0002801e780003e08013670153bc808208002a102b50080600812ea5003b40806e0802659013dfc8034080010126b434803608000d348543080aa08003b9080043f00e29500a002f13c01d406fd5c007a08109f70009a081fc0202c801020c6c3c02964299980012080215b007f1c802a024c40000608060f501f294801031d37c0044beae040006057500008208025270590348006,
  0x19fa002b01a334002c008002ab4ce1c0802ec318b400500842c5f00056c80700800923010af482b4081103b000434805a08006bb0025b8802a02e4a400642da50c0036085c0830000c0800c08465f1000078800c0481b000a80800107080017f05a3c100120811d0d000b348032c19018000c0816127000e60800408002cf0e8ed880301a84b8005c080003d18a30080060835cfb0002e4803408027ef00cedc8080056b94004808008db010b64802801ba2c005640fa0000160800617db21e480020800b23163df0807008abd750000308126080887b0022bc800c0800b291b554485e42417a400ca087d48f0000f0800e57a6240004081f29b0003e4805a080fcfb002478809c3c9c6000622843d4001c08001b7011f1c801404feac0016100830007405319800160f08ac00124e01c8002401f050002c08006f701ad9880240c3e9001aa080254b00d00c800c,
  0x811ed90012a88024080012508001af13a10100080805f0000620cb6c004c0e2c5c000e0cac7000401eb370009c08069df0010c8803c0c4800000e1cd80c002a083c03d000050805e080038f00f5f4803c08a452d00009c800808020b1001dcc8016080035b173be08032080a10b00037c80540803d3700ca7c807008d116500003c80200aa13400700df77c0056147e180040080151f00f85880361c03bc029a080011b023e9880060ac6d400681200a400ea0658e8006a080336b03e7b4821205f0e0025607fd34001a9085c0000413a328000894fef800d20801d9f00922c80580844bbb000054809208000c70407f0800619d1c4001208000290a6c0080420800a99045ee4801c080341300060c8020084934001c08069f7004bfc80029d0f4800240800665002a80801e6037cc0004080023905c49c8006080008908000e5437011005a78e394006e,
  0x8e38fc004a080129712f5e0802e0815f530012fc800808029f3052ed48042080028d009e90801e08008830248e48058080094d3a5924801e080065b1b3b28801408a3e110000208010080a187000840802a07e1bc002c86818c005a08002a583cd20810008001cd08002590169e1000e63a7bc04388174a4003a0800209037f20804208008155de4e480420829101000108806008009eb3493388068083c0790001e8803a0801073002784802a0b8e00004a088562500002c80960b95c000240806ebf000e688004082c9990001b080420801fe100d134800608001d30221a08030080214100270080cc08001c10800359007f69000208046a901777c800a080669b0006f08018080040f144120802a153f9c0008080006d08002cf021a3d00285d300c00d8080238300857480800275b40006083f2830000b0805a0801f1b03eb1c814a0b630800f4143580009608469bd00039c852e2aa908000e080e63f0008bc800695843000660d177c005e,
  0x6ef28001e0801db302f094803208003fb0048f880580c871800141d31800016080004f08000bf0328d500aa080017b074e00800a08131950005dc8062080116f006aa880049a2120007e0816c8b000264806e03d6d800880816789002c5880500800c5b004c28804c0800095080015105eb010188491810017808000172649008020080006708000971007c10058081fff3000b708042082bed300005480a824329400d2078a0800020807a2700029c807257437001f60805a9502c8bc80d40800ceb03ad7481f24861d800160ce79c0042db9258003c080d30002a8aca8c0032080097101d768802a07063c01503be75c024a0804b3b00ba3080063926dc000e031c28004e08058c70022b48016081e58f00066081080802f7501173080ea0800b8d0db5f4803008052c30007bc800e0808dd3003f80803c080026900a5f880120542bc0070a2d2b4002c43921c036608089db009ee08016,
  0x80df1f001be4805a0805fcf01c548800e38e8ec003608003130580608018a26730007008010f314e710803801ee600046080003d20f904804408285a70005ec811e080dc9d001470817cd30da800044010d0001412552800d602507400322ab7f800580801b590c1bd880686af35800f601ff0400308777b40372080b1650004d880a826e68800160800985003da480ea054dc800440816249001fd0802e08000590800083242d85006003c7a4006c081231f000bac808008007c9002d8c805201e3d800242e4610001804dc400146073c3400b8080052702145c81220af300001c109578001e08010af01451480260d1e40008208001e703e1cc80240670440032262b70004c1035d8012e2f44f4004637b7b000840803d91000a688116307cfc039609a8d0001c08001a5013878808c08007130139608034,
  0x19ab20002402f20800b40801fe7045b70804808000ad04c4a0800208003970142cc802e0813b3d000cc080140272d800460803b2300051c80140d061c000c080074b1e85ac801e0800425008390803a08094c000eb31e00000a74aabc00421e3d080006080214f00c4d4804e08002232b4dc080200800239009b80805e0801b2f08652c8038176ad40078080a32b0013e4803c073ad4049227e198003608ebbc000408435e5000084803c0e1b94000608000e3013b908032080e1bb00011c802e080431f01c77080ea08014b7000ffc804208015bb00e1d8807e080085d002f1c809808247c100007481ea08008e108d648814c080002b0c24e080060f9b8c000403f12c001208010f1002028802a0d470c00a8080015d080035f01cefd00064b2568003e0807669001144808e08001af021f6080380801f910011f0808403f86802f8080072700b1a880aa07042c00220801a170a78e08042,
  0x80152900479c802e080006d0800071c58d41001208009891e9594801a08003d1009748800c080013700dcf0807008005b35553f080060bfe74005c08002410b7c8c80720864925000098805e03d9bc000604ed8000260800f6b0018d4813608000ad37b94880ec019750005a2594240066082665f0005508030080012501cfd08036080023bb48a7c816e4510a804da08001a30800469013f4d0036080031300dcd8800408000113e3b208048080011b0483f0801e080081500639c807a0817a8b0009a08046080cd5100024c800c08000fb08001af1fb8f5001412f88c0010036f9c007a5000002832172c028253cb0000cbf62c8001a05a17c008208003cb0ba3608012b4ae540072096fe0700001880060800b3f2b8e4c805410617c002408005bf002e1480684ac8f4002e01cb90005cbb190800300f9c0800c4045e10025e086569f00003c826c080d4c5005a14842c08001bb6183dc801e3010480004,
  0x241c8c001a01c2380070082baf5000258807808008e9008fe8812608011ab0087cc819a080d2fd001738804e13a14c000a0810f610019688008226c58003c08018f5009b0080a008000c501e3c08260080018d08001a306f50101320838de90007548004642384002c01cc0c000a08051a30003a880a20802e03013b6c807e080006d02b81880180827a27000138804e083a7c5000444807e542760007408032f9005b888024099a70003c02b4a8008a084b5270000c4800a08e05000184c056000081c769000b2080057700b40c804a0800419049058803a07748400505adb4c001e0397d801083412a802041bfad001021594cc0016080016702c880809617cc9400780805bf3004d1c80b408003e50159b4827008137c90000cc8108789a5c0096080655f006ba080020319ac001608061f1008fd08062080364d0018c4801e035ed000664c1dc40024,
  0x90dc000061e23bc00280800133016cbc803808000ef0135c48016037f98001e0a7ebc000608001df067e00800c08023530e323880b430318000120800e95002c3480680c3790f0000048042080810d002a98800621a604009008006f7014344805243474800120800eb91ba914802a08007cf028140801808000610810908260c3c9b007180803d1902d360802c08020650026f8800a4a7a5c001208003b92fd8708014080387d0539f8801808354250001e880600800175014398800c0800ae70287e0800c080030508003f5006e090004026940002a08005510caddc8008160034002227b778003209f0dc002a073ea0009c549db8008e8c7a1400120800fa10014288078080a10f002aa880120449ac000e0802e3700d4388016259a64003208087a900d3a8807e080051b0f2a1c800a0291a8006208008bd305fec8034080032911f5bc807808131c5002724808c0800ed15d3c348214,
  0x2ba5400a81804c403fc0fcc64001603f090005608b69e300008c801c2000007784194803c14c70c00540802ea300a7dc802a35b93800085ccc3800107431d80042263484002c0800fa100344c80160800175566940801408003cb0096c880c6082317f0007548100109f5c00080e3d7c006a2e9b780036d50b94005c088099500004c800408004c7029b74800c080006780ae1c80302276dc0014081352f000a0c806408000c708000df01491d000c0800251011e2c809e08002f901c6c080700808fe10005a08026027a6400600800c6d0019e48058287dcc0048080015d604b9c801208058ff004cb0806008031b1006750807a080009508001e702f8b506cc0800dab0a0f64800a0803775002df08062080315d046f6c8010c2e4c400185d31ec002a080277f035fe8802a0805c750067a4802a0821bc3000300801207c314001a0840e9b000038804608019b10199d4803c08014e30050048032,
  0xabeaa801d00800bb9004438804e080103f018b8c800c080028331dfa48042080052f006b60802a01d09c004608010a500924080080b7f100036aec7f4001078fcb4016208013433e5ce08030026700006602bf2c001a0800a63006a0080220faa1c000608014a101c710802008006f700d4308018be75c0001e03483401207f732c01b025f34c00be0800c957f1b0884ca08293bd0001cc80300a5fec003608002c505ba78801c37e510005a0801d7500fbf48018080496d02b83c801e08003e5adbcb080121a19fc00140a199c004e080bbed001f1880640805c3900528080120ac63bf00000c8024267a440014d4968c00ee08746ef00009080240829db9000d3880060819cb50002dc809e21ba80003c0294580024080078d072440807e01ec8c0006083aeb50004d8802208009230177fc8024444774008a09f7f800b6083005b00076c8234,
  0x1c698002411dea000320800b510022b48004042f84003805f87c00e205874000c602a44401a4b36d3c00c049fb840032995ba8001c080460300d710801a0d7cb40040080568f002c6480024700d8001e08039a7005144807e82db60003ca468e8004808058b500b7c8831c0801d950026a082280891a990000f080020c0ba40010065bd4001419ab0c00cc080092b011234801208050d5005e88803608029d7005b348046045d5000c20800a7f00522480062bedc0005a0800293080057700e225001c080023900e37c805c38c074000a084deab00004880cc35aa500050033410000c8d6aa8000c0973029000020802e080d2e9001d7c800c0863e9500003c8080130dec00880e523c003803e0bc00040800d3f06393c80c202c7a0046602db34000e01b478000a42e694002a02af30006c,
  0x8023510103a0806a01bf8400540802a5f0b7fb4803e08025b106f838801210258c007c0800335281ea4806e08000df0292d0801008002a513aeb0801a0807ca300bfd480780f3664000a5ad608003c0800aa94ddea080180816bfb0008d08038080e0d5002480801e933acc00060805347001ec880400800097080021d04d479007205244c00920814ebb001f3080040815b77001bd8806603ae6c006e080060d01db0080a2055b64011e06e580016e080019908006df009d5d03243904ec0002080e753000118805a0800ffd5ded64805407813c00360525b000d808009ef001ba08024080005308000d322c65900c0080eec9001538800a08132e9000d8c801e0800a7b769bd880842b3140000608001250273e4802608003b3871498809608026ef0077b4803601ff70004830524000040800269019728800e256d84002a0ff5a8000608007db02c114800c020ac40006185eb80066455e840052,
  0x37f0500126080016f00d3148012080416b02cca080260297ac0012080132d3951508004cb61a8000c080006d08000b52d117100a80800dcd6e418080660a75a40014083554f00004c801e08003b902dbf080361b31940022080357701a2e08030029f40022a1efbe40006162e20000408000e5015dc8806c18e1000134283c780016247d9400021796f8002408037a3059f6080340803445049518827e08100510047cc8030af88b400a20234380034064290001eb1c234002a080cb63000120801e0802135002c1c80380806ee3008b24814a12002000548a281800a832bc2800d81a447800466d2264000608000a3040620801e0802543018b4c80120f09c0007acaf93c001e0801733187510800a2d7d94006c080bbc900447c86360805d95000888803c0800a39001ec08038048650004208075910020b4802e2800005305d308008,
  0x39c7000b208003df011f94801ec63810015e01d54c005a02a800002a0800cc71047c4802403ca8400040872e7d000174802a4f54c8002c478390001008031c701d070800808000c708001fd01768100341e283800540800869002a90802402248800140802e33029300810008002233f930080e60c4acc021a08360e500030080020800445003b9c80720807aa5019808805e351e4c01800889ef30000e482ae08009eb00290080e808000ef09303080365bac1c003808034c9039ecc80ae1cf5f800180809241000248801008000f108001f3043639001208098090015248030ab59dc0012080002b08003ad056a01000203a1740018080490d001334800437d1b4001e061ba800680800de53fce18800a08001b70ec6c4811008003470af18c80300329cc019236fd0000220b802c004a11e7c800c008013d5019b288498080bdbb001c48800408004fdac8c9080ae038b8c00a2,
  0x2c25000025bf19c003020052400120800557003818803408011470023408024063378001e08e494003606e7f0001a6d222c003641fe9000b20801387092f7c80e00cda24005a0275180024080020925de1080660800ce5529afc802e0800089478758803e08003d706c4e480780bbd14018614c3f003d8081b1490013c080360803517000914800a08007d34c08c08006b32014001e08026ef08f62880180741d8002a080b6e100a5b4805401c08c003c841f14004e08001670bd31880143183d000780801f99010e2080a008b99e900006080920cc2bc00840800b110dcd0c800a3d5720004e09836b30000248036080095f005ec88048050bc80038080042d00c23880c090a4d800e20800269705a1483381b4c7c000a1fd490022e098f1c006275cb3000480a1fe000041cc038003c0447600008,
  0x80033b1312b880e408018c71bcb00801e8c8cdc004e97bcf800060800841011644801808017f3002d7c8004080248501797c80120800c6d1e4ec08122080163d00431c81200800c7300561482581f9f04004c08037c901221c801808025cf005ed48050080021db5f544805e0576180006a61acc0006080f6dd001230801808000e53e89e0809212ee64012a0fbd480182081a099000274805e08008ef18b448800208008f9077474800a0ebef00014083dea100038880401c20a8003e080df090021348238195fcc00f20800a21a77808809008018e50034e880780810c67000ce8800a01d72400547ce45c004208011fb0036a880180802fcf008118801808018d700cf78804e31c20c003206b878005e16bc6c01d046a22401740806cb30002e4806c08b106b000044808e082f3630002d080a20800dc700d3ec80060804f8500bee0801a0e802400be021090017a08343c10001748366,
  0x806c050082208026080d87300132486d62cecc8000e0802089006a6c800a8f056800123f08dc00200800b5117a1b480e20e30d00036a1ac240008067244002a052b800012279db4004219c498004617f6ac003e027650002a05e55c003a080060d1ea39880546b8ce000247393080002080081500719c802805873400420808735002040811a05b46400aa02127801440800595004c1080b80ea3c0002c0ce048003008000710cc71880160804d27007d94800609657000b605017c0028080141b00f4ec801208000df0153f0803808002cf00968080765937b4011408021dd0058a4822ad7f3f800340800509005250821208038c900e2dc818a0800c311c435880180861b850002888026080041b00ae4c801e10000250724c0801c080044500814880360823e210000cc80060b0fd0003e0804fcf002684800a0800745002580805c,
  0x8002f508003d701f6e10068080189b000bf08222050b84019608005ab03282082c00bb660003c08c308018c0752b00034080010f0793c880080806a690004d8800a08006d3003ffc80180ab24c00180cb61c003208001b18b8ac08070080028304dee0806e1a997400b808011152e1d9c8060297c3c001e215688006222105c00040807e05004d4c80020801aff001c18804610b0b4010808001f301c5e480140828757000cd4801e0800acf0091d88010080005303ee08809c0800d21008bb0808a080ae7100024c847a02455800f608001f708002ab010465012c084009f00030c809e041a9800280f4938000c08009fd2203808098059e90006608012790aa7ec801809cc04002408043370010e4801c080c133000534809c02c004013a060cb800120805281012b9c80040809d2700027c8008083d6250000c480349a53cc0090084804000c024b9400621e810800f4,
  0xa7cdec000602ebe00034548148000c080eea3004260801446f1f8002a03c77c00466a5f48005608000b501c3f48046081bb2d0010e0806808009a301939080be07db8c00300800269161d6c8006051c7800600804e53000cd8805408006792d354080d2080014b01952480560803925002db080d00806a07005c1080a802f580011c88be4800060bd39400400803acd03a7f4804a2e4648003c9ecb30062202dd14009649c2c00020080047f0a6900803404dec80062425144001208fd55900001080104389f0004208009050404ac805024da740048080067950cdf4801e08568190000e0802e5f0afc0002cbdf40003c0834e1f0000c8809a77b0d400e00814d7900176c802a0832f2f000280800a04a93400264510600004031e1800060b996400545a951c0002020c20010008002cf044ca08180,
  0x3e57c001e0804bd900db6880540800dd503c2f08042062474004c082209f00035481ee0805b190014d8813c86a78000061f70340012080018d0800241030871000e0be7b4006a080003b1cabe0800e959ec4007e0a6a029000008800c0208f0001c080016708005110202c90038100001d87e96880544a9260003613e7e4017808003a100bdb4815608001eb1f9fc8817406b910010a081f093000664807eadd2e0009c080022da7fd2880480800a81041b58800c080170f009a00801c6cbec800120800b8d02405480029c2420005249269c004e08000e9065ca0807e080163d000e948006081b2710019f880800695480066081708700103c802e080201d0289b080c60800d69009c3c80c2080139f122fe0828801b170000a08001bb00819c802c057efc002e974028000e02bbbc00d61ac58001ee08c2b8100001c837808049d300105480409676ec00300802ec300ad648014,
  0x32e6f0001208037df003b3c802a0809b950001b8801e07cf9c0040080616f0005948018080303b0019bc80560801d8900388080b803d470000c10777800541a0c100006080028d0083f48072067fe0001403e10800ee17838c00c61da8d0036e080444501e634800608005d1004d9880fa09b2ec001e1e2e3800540800b113ad550801a0d75340030064324000a0800ac10a26a8804e0806f83018984802a0879fcd000048805c080074f01ea40804208039410026d4805409842d100001c81300801609085f7481881e7ae400480800a8bd3148c80100561240018055374003018b8d400aa53903000360800b150029b4803608178df00042881500c1da8021a0801d9f00080480260800061080013d4fddc900400ab2b80024080e717006450805008000a710e050812454ead80044080325d04aba08016081ef89000c9c801a08025d900830080520201840044,
  0xa6cb30002608001f3052094801272724002dc083f5330001b8800a19c9a4002c0806b2d0014ec8046080083f001e90800605c4cc002c08000bf8ff2ac802215c618005c080044317a430801230c8ec009ad04b68053c09491c100002080121a0fcc005e08005171113008024070d2800147014d0007676d3dc001e080224b021d0880b40800e87066c008036080033739a734803c0833881000264806009bc95b00000c8006080007f08003c70ad85100241533a8000c080a60d003510801e084c9a30001d480840807a150015e4800e080529d000350800416ff38001a0801a051a54ec8004082792b00006c803c08742c1000114806208000610b815080164d6874008408004cd02d98480260804bb50008b0804e082874b0001cc801c03273c0066068970006608001cf013c5c805c1b545c00e401972c000a0800da32fac90800823de80002808038d50152708018080445101f8008038,
  0x80010d0622d480062ca840003808000c5080020910859100c408000e9062e08809e0800425ac59dc80dc76c0bc026c7649440004080134500132c804e883c680048271698005c08017bf092110804215244401087c69dc00d2163e0801660805f35004af48092080010708001a5033b390016080f02f00387c802a081f47700019880380405c80004b5c7100096080055701b204804e0d59a8002a6a0b84002408000c705d744801408006d317dc14800a01ffb0004a0804faf003d64800c08059ed006b3c8042080f82d0015e080640800c950098588122076b7401601a5a94003c0b3e1400b419d874007e0800c6d50eab880a2080007119fb54802019d47c008e10d8c8006e080024108006f7006255003c0800c7301153c801ed29e080102080ae05000a6c80e2d76a00001e0802a730519fc80900800dbd0021e4812e08000c7043d388030a7b35800b20a026c002a,
  0x802197032f6480180815d250015b4805a080be5b0008588038080bc830004d88034080016f854cd0800808020fb0053c080cc08066eb0002d880060b0644000c080253d03649c8070086cd9700009c8080053a0400a6c7a478016408007eb005210809a03b42400c80802b1300086c80280802395003fcc80748fffcc00040800a7504c8848050059b9401ea035748023008c12d3000098802e24d4dc013e17f820002608052e500ef24804618df0800440801b3b00dd00802e0844bc00380801d3900094c800a082f27b0001e080680815daf0000b08042080157f00ee0c8052081de190001388008080629f0002f880480800607089ba8803c08009eb003dd08058024ea0025208042dd042aec826c08583e70001ac80101570d4000201b74000300344e000b230135c00fe025700000a08006d919e084800c08002e703144c808a08046e502bbc0809207ca5c0096207eb00112,
  0x320430006e2af07400600803bc300d60c807c19f64400848af00c005a0830f790003c080625f0fcc006a08009771165088008081d5e5001738800c049a000004080b813000888803e08042b500107c800c08033790006dc80060801855000b3880cc0800469010e4080dc080032b144e28800c0802fdb077250801a0600040064180000b3e91e48020080b9ad00046c80886efb8c01e0390a14004808002a10843b48044c94afc0024080b795000a34805e08016390295c8806e0801c330187dc808e060270012c0432d803720800d13003ef4800208002b30bb63080060890449000064800c163abc004c04350c000208001c136c31080d23fb1dc001608000c70800151112801002008006c56ea340801208fa1dd00001c802a05f558005a081663f000224804e08010f3045938827c54c50000f42c884800443f8f9000129f2aac00464a2aa0001e0d6c5c000c,
  0x8001bb016788802c080247905eb2080a60800061080019917a805005008002f9006914817a08ae35b000040825e080027723e8d48010080037100c864c00808615dd0000ec8028d31514000e185ab8000a08002bd10bb948006080b98d003618801ab6c51c00460858c63000108808c4d2bd000101fd1f0001e080160f02dd5c800e071378002208010fd0764348060080009dd7c87480140282ac00c605b240012a0800d870044ac824204bd88002a019b04000c404a4c006a0612180054027c000092080232702020c80c4084875d0001bc80da292d6002080d87b0000c08025cf00112880901000017746a18801e080afb7001e54803604491000020ba97c00280f1884000e082af010007c0804808003fd00b1d08018719980005e0859c21000084800e08001cd01b0b88048080303b00bdb8804e08115090003dc81d8080166f004c8c83f2273a1800e26dd2ec008a,
  0x8000b5042fb8855201e5bc003a0cdaa0001ea5065400020485e000c00def200024080060d0893c88012088fd3500001c80040806d4f006b34800c0804ded02f87480380be99c00160f86b80002080050907a39c807c0806a69007e9c82b208002830334f880960802f4b00336c80140829489000b8480040428dc0006084810005c1407f800345e7af000960800be100521480b4080006bc6c57c80ba080007108000f10fa129038431cbc0003e88787c00165a802800320803865001bf480061b164800400800b1103a7b880080800a930020a880940815079000150802c0800d2b0467c8801636159c0008080076d0b11f4800c03762400120800dd3013120804608055390002dc801a06b1e0015008046010004c080240801271022df8807c08010250018008014080f107005a988046080dde90061ec809e06da5000520800259006864808603086000f01080800304,
  0x25ac80094223f80007a0808df50003748006b5c880004005c400004808001750d5270c07808032a70058808044950f9800b40801a0508a970817a08001750f9e0c80820d2168013a7db76c005a08001b70231d0811e0805ad300af1480140800dfd003d0480040221f4002408003591813d480c8080bac100042480462288a0003002fac0041608016eb003e8c8006080051724d1c8800c08195830002f08042238a4400880209ac00620a63e27000008800a01c1f4008411b2e4008a06f4f80008084413b0000c880b80c26e8001e1436340014080006b16351c8012026ae0003008005b33f61008004080b393000648801a1d07f4000a0800083aa721080e6020a94003c080b07b000b2c801e05933000b808053230063c081800801445001d4080146ace88003c08013c3003920805e104f34008c642b9c003c3b296c004e,
  0x19890c005aa2351000560805171000f14800c7237f400a80801369079dec808e08075f501b78080480800223009c30801e08000d3080010d0e049d001201b1b0000819c580003c873cc8002a0805b3d016d74801662dd080072085cf2300024c80608f06ac003806c3a4003a3e6d00002006b44000f008266570006e08076019b0c0032140570015608087f7000adc8252061c400030184460002a1c4d040010080026b00e57480b608002410bc000800c03618800460853e87000084800601e870003c080010708001150e5219006c43b600010a1cb27400d007529400120804ab10142f8804424fca0006464e97802aea1c7340088069b7c001e080052900c210800208023c900099480241b73f4002808095e3009c0c803e08020ed003f9880480803ec9000a1880100825f15000d688096026424002408000df015a148026,
  0x54a48001e080071301063c823e0db6c000084438100012080146f0fa79c803408615e30000b480204391fc004cd5c33c003ed331f0004e074eac000408041650053648080952fcc000405151c004408010c1002eb483fa5c9a180096080f0e30007bc80141ab5bc001ea7e97800c060d378002a081dc0b0001c4801c692a9c004208048ef00082880384c752800f408a715b000030803207a7dc0066091280001e4332bc00040800d81002b2c807208060730031f8802401f2300080080006d79d95080640815e4500163880960805a010002c4810a08028310005a8827c042c10006c033878038449a1700030361cd0001608005cf0043d48008075c7400280ac4f4004e1f83780054080009d08000e3026d01004e08e74c012e080162500fe18801c0806415020a30800808011e705bc40801808112550011908016,
  0x624b70004e04c40400ba0800d8d012180803801e5f0000c082e4cb000268801c0800b151c9bc080305ffee0002a080175d04266c806c080028104fc7480c042750c0014049444003408014cb0015fc8230080033508006a1004ce50312ad13a0000c080038b00e4988082a899cc0032237260002208092c3000f548024080b08d002f1c80e609a858001e1cdd4c001683e56000120800edb002bd4805a08000bf0e125880120801b65000d74801808001cfdae07480320fb710003405a468006205c014001ea8d7380028080229f0148c881460844d6700007480f4080081503ee8c8024279d8c04f2080268100079880800800949001958801208039230099d4803a08010bb0305a0801a06b02c005e09de3000140803b23004bf8800a019d1c000c584544003609ca50003008001af0093f08008080011b0b5540802a08113cf00045480480918c40072,
  0x803857000a98800e08005f3040a14804c0525540036021288004a085a0a10001dc80101372bc005c08042610081c4800402d96c0080080017b0126148016080236b005178800e0859c3900007c8078930a54005208002dd29e93881a6080017f07b9c48076083743f0001e084ec080a5d90097688084083c78d000300802008003b9003c40804008002418d7140807e080005941eb24805652b778004808000c7056408802a53ab0c002206375000380800871002f008004031ab8002a08007270d9b0c806c0812faf000b94800608000df024b408044093cb11000038807608000bf080015d036bdd006201b868003c3cc5900064021168005a0809acf002f7c8122080586f01f330811a080352d00602c823408008db4451b482b21000e8f0012b0806c5ecd4801920805da300615480040802659070b9c80202d3b24003408000ad1e2a9c800c46a04c00180800d13018384800c17415c0048080011511331c8012,
  0x40ff10002208000c5042ef480120802ab90aa808806c06ad1001ee083139700036482eca85f040006cf4350000e35576c000c98156c002477b49c000c07deb4003a0801c091c2438801e22bce4000c080075101607481d6030ec8038e93a164001e0800dc740b7b080121a97e400020aefe1100000880060800d3d0050a480600804ce700908c804c54333c001e722bf8001e02c2a4005c714d7c004c04a1cc001a08005cf0b87c880240800161016d00803604fa44003c0cdfcc00ea1000035bf4aa8808214cd2402160800a49116ce88024080090700321080180800115051f60800808001af0480d0805a2f6c3c004e080b005000c40805425cd4800066ae40401120800af1057d088152080215f0166ac819e08019b1001ad88130080026508003d1008359001466b800008217ddd400a2232e1800081a04880010,
  0x8015b50604c8803c080002f08ebc08168a39e90004e0800b3f3a94dc8504080022d0683dc80200800c0b012e2481a21107480038080358d00f23880283a49280014094b46f0000208016080a3e50001a48036083137f0005b88032d3625c005a0800fd30efcb080240801669005d98800a0fd05c00020812f05003830804c819eb8004a1e6854005208020ed002b8080c60806f9b0019ec81a05f09cc019c080264b020f9480d40805945000844806036f5fc003408001f3080035f0152ad00200803df300040480124fd9680030080aba7000248804c1c9ef00068080495500ef8080f6c4b254028e488908002a081d7a300008c801e080c3d3001ce8808e0865629000024800608001c9229440802408007270089e88018083aadb0000a8809c08002f5005f70801a080033b062e1c803a08013f3046788817c0fffb00118080061f01e2408024089530900001880863cf25c001608000352b9440803e081598f001534808a,
  0x8004e10800551003621009014918000ac7a2cc800180c9d0800420801073052c5c800806abdc002a9f751000760800373006cb48008080017b080059f00cddd0040083a7ab00018c800e0801dc5005768800c0807507000be08028080004972c450c072080124104085480860800cf1885da0801e14d4f40028c112d400203faa84005a08002837a6f20801608000bf014874815c0878ffd00003c849a7e7498038e080caed003b64800e080399102e21080100a9ad00048080069d909660805a08014b103fb4c803c9bda5c003e8e3b0800300531380036069704000401ef2400022b6ba0004808016af1851d0804c68d8e800200803feb0195c88004080006d14283080080804337011860801208014cb012fac8034080134302d354801e080038f011ad8800c563f40000647ac8400080f520c009008052c7000994800a08e9771000030805608000e502c00c806608003371553d880a0,
  0x8163db000840806e01e5e4000a080134f09921080241559e8000608008051ee97c802405fdfc0044080f1d50013648040080009d028e54803e7f29b0003a08023dd0071dc806e4f35a0004e0805d4100346c815c081725b00078482c2080037302a3188080201f2802ec6843900014091005100002880780801ac9001478805a08552610001f4800408156a7000984805608011ab02f3f0804008001b1056430807e0805d95000e4c806853421400280800241312bdc8006b8d418006c08c9035000090800c53c2f8005a4925dc004e893478003801e5680012080244d01858c8028c5bc7400b4053d0c002093d964000608005cf02d9b080161b14040038080701f00c98c8016125fe8017432130004b208000ef0589cc807c0816a0b00027c801a0807267007e70806409bd78003207ed6c001c08093d700095480e408008a5011bd480c016d28c0092,
  0x11fd6c00242dd77c00540289d401160840cbb00005080e818eb20005c91e96800221da15c001aa5a630001c0804bad010a28801a3e668c00460800a75189b58809808789fd00002880a208c569b00003482a402a024002a080009502d16880c0130ea8032c0800eb9001610802e078294001e024a680080114ad8000a02085c004a08013bb0790d0801e0801b471556d4802802841c00122e3920006e0800515135344804608b9ec7000078804e08005651c2ad48038080029308b234800a289f68007e61524c002008021130cc7dc80101cc64400020848da9000118805208ed6b500002480120803653074310801e48e0f4000e080079d96c68880240808837009d308684051ef8022812a2280028410b68005a01f98c005408020a101b6cc80120801c3d0c8da8802008033b9001418804ec8f8dc00123f39280034,
  0x80d51300274080540800c1101a8a8800c135800004008002650097808018022b30004208206d10002dc800e08006f7010ab0806c01bff8003cb8e8e0005e0998dc00240802bf30084e480500ac24c006c08031a9001e348006080199700e1b8802e080580f0008ac802c052b9403520800137150a80820408036310029b88036084a33b0000e4802c082595d00034c80240801cc902aa3c8078300374010e0800b6f02f560823a080099b001ef4803a7ca688002a0800d130203ac803c080161b007e9c800e081dd8b0000b080660a068a30000148070164eec001e0822769000c48802a080011501bf0c801a025b20009466a1b8005c08047bf004c40805206a674032021278c0010080f56b00135c80c208004fd00c9f8802e0800cfb01e1ec80e008002ef050b4c808a9412180046097a7c002c0801b55000cd480400802c6900c62480025a2da000903e2d00002e080103d01e6cc800c,
  0x906f4000c6a66b4002e5d84780066081eb2900075c801e08098bf000c60809c0c2dd8003e87b234005e0801d7d03bc108038080089f0026c080522b9dc400120804ce7003c78805a0800c7300a6a480aa081a8a300019082086262e0001808000e3032a308024027c180048080a5c5001cc88084083af81000090802442aba8002aa049c4001a02b2800006023ffc002e0809bcf0016f88138080017b1d989881fa16b604000608003ad0707f8802e466a04008a08057a1027a9880022530b401e409d4c0100000c808c022dcc001826923c0036680468001e080841100070c80060800761014d10802218a9bc001e080016f08002770194d1003008000b5cb8590801209279570000248078080013d080045503dc15001e072fc000682d8d500166080010d03f53480a208002332be7e080c8080263b003490852003675000060a48bc000c0f2ebc0056,
  0x8002b32b7fe88230080007115c898801c080033503a140801428cb88004c0805fbd00570080de335e1400080847f110000ac807208021e90f44f080300800e2f25f6708070080629f001bf0826a0907a4032c080629b001d6c802a0800065098ef080d60800bdd0094148024020f7c001208007610f7cc880560804043001b4c801008003fd682c1480bc0802b5503a67c801608011a7006408800608741e300012c8008080035b043bf480d80aff04001202247800f6022c4c00461790a00018087e4810000908060669390003e080cde7000154806c03564400040800097080029302a3fd001e1c273800120329c4009e08419b900006880a00804a23014aa8800608122ad0002dc807208c0b8000e21506c000c080283100127481142a3f8c01380800d3f0f5e0c82ee08065a10003e082760927f4002e088b1800660658ec000808005150800517004815005e0827c5500030080120abc0c0020,
  0x5d3434008296f738015e036cdc03d6b62c2002420811ec90006d48024032ef4000a080017b080027704a641005c08001a3213338800a080033705e074802c1f47ec0004272e44000662689800600802a0102e518803e157d0c00700800fef5b761c80180800eb70ecdb4800c0a2e04001e0805afb007c3880900cdea8000e7444ac0066080015b648520800a0e5d94001e058c500062080207d006e0c80526c577802c60801b730009ec8030080220f0007cc808e080233300e6a08014081b6a9000ed8807608010690465848006080013d051d8081aa08003d70a8d2c80b6704240013208003290ab5ec82fa080215b011d28800469f7e0001811b7d0002a0800f5b004434800e036dc0003c106e28005e01a0dc002a0219a8001808047230029e8801a1433cc010209f4c93000010806a083f347000054800e5ba1e0002e0846ecd00006c8096,
  0x47f8b0000c080b7290057488002083565f000274800a080c14500a4a0807203de9c004a0800aa9009ed8802a03c9a400d80d8284000a0801543092a9080180803307000c6080cc0213a80078426b8800d4a38b3003c40673f800a809545a3000018800c0800d2b2aee80804a2ac634000647d3e0001ea74d64006c0806c9b0018ac8010080071372da7c8066747a2000a8080010d080032902f3d103205c429000220801fff11622c8012080000d080026518ac69006208002e701a7648064080017598b83c800e080982f00fd40800c2c5cd8002807c75800600243d801d608006d900f6f4815623eb4000a208030a9000a5480cc0f0bfc00f6080027702e588805a08006790e0d5c80100831bc10001a4800c0849cc70003e48006273f000002092cc59000014800a0808563003318804e16b1d4000663a440001e0981e40024045894001e0801c2b179580807a,
  0x7664400600800b1b11877c801e08000ad0a48e080201307e0003008000650800097091c0100aca9f2180002080980b003e8c80e808001cd0f447c807e0801ec50007f88198080022d01c30880361c8774042208013ed068a38801e053e1c004604b4b0018e134324002a08552b3000140803a49d79c000c08252110007bc8014092fd69000014802a08087b300abe8812c08004ff0086e08012080179b0017848046080bc770013b0804a08010af00128c803a080018d080035f01276901160b3894003435004c001402f57c0034bf0e7400da8e3030001008073930006f0803604df6400020e35c0004c08003730cc858801e08062db018ccc805c05750c00760800a49aa8458808656209401260804faf000770805e080109d3b6c7c81e226ee7001b46c02280050080023329dda880de0824f65000ea4801608020c30189008042080392900594c81ac080022d04c6f480c01f8e84000a,
  0x80048b0b41c481f00801511341e44809e3021e80048080015b080025f09c249001608009eb593c048024080094f00552c80600826ec7000324801a08176b30000a08034080077902d3a8822408082b1000230809a0845f230000fc8012080015d0800313027ac9001a0800359367a4480160870349000078801801be580006849dec0030034d04000e0800047094a8080164cfb9c0056080a033000e3880360807033001ffc803c01b9bc01320800a6f004a6080302c620000a0081ceb50000c0801e0c018c004a2c45f000346cb1a8009c08326530002d080320803c710116fc80be2cb5f0007a411d8400ee212be00050080514900050080220800841002b8c817c080368b001a14813e0801f9705e2f884a80801979015ca8804e0805a110283ec803e08000e5267520803642d144001001e36c0012230430000808000a71e4420808e447da4001e0801e25007d88801a08014e3013694803c0edd040040,
  0x80038f01b04c80ae03b978005874632800500801a3f02e658804601d6640008080105122deac8004035ff400443bbd8400520806d93000948802008007cd116ba8800a0802363008dfc80180800d2b1bac2c8020082a145000064800401fa4c001e0800bcb008400802c080206900cbd88052080136900128480b42c6b2c00d208000fb0e6b6880f20801231014c0c810c080095f030e1c805c0993dc007008004556516e4817044b38400340c4efc015e02ea60005e0802605001a3480201f0dec008e58a118002401aa00007a080035f01fbbc80944794cc000e080040708004b100c9e900c00800ffb0884f8800a23b6d4008a7b0d200278046b50007808006a3009f40801269fc74006a080155f00d24880ae04eb7c002403768c002a08004ff2069d0803e08017630873ec800a08001a31de140800603defc005c0832a1100071c81680803fdd00042481bc,
  0x80076d002afc8002080006d04cce880721753dc00241c68440022086ce8006208015cd034cf4803a0374100014962828001c081c45f0010b0803c070c680024671190002608001af016e648042374cc0001608031b108082c80080803b59001d5c80220327c000c8041ed001860e710c017e6a021800f6080e66f000294802c080079d06ed948046080429d01c008807e0880deb0000b4806e272e00004e0a8d9c0036080356500056883000801f0d006388807008001c1008298807405fbf0002808001d32e42e080e0168920002808001b1014c108066081069100348c800693c948002008000bf02b618802e0891421000024806e0720800048080015d10897080f40815c31000138809e0801c1900b34480420a3588004008004fd007758803e0805413000434803c08003b90325c48100086bce100003c811605e048042408049ab00a9e0804808016b5034e908026,
  0x90d9400ca082eb3100010880de82455c000e08002a500ba708004080001d0800095090559000c19ddf0006e08004bd007c54800608096fb00737880361e110c004208091330067488018034298019e021e2c002208023290023b88026353a2c007001eabc003c0804efb005bec807405ef04009a3dca88024208000bf058c3c80820800fa1001c2080500215c000d004abe0000e2e964c006a09c750001808002391170008042078f0c000e0836cc10001a0801208082150001cc802a080056500e6d8806a04875c013a0803b9b0101608088080003b0614d0804814820003000a5c00001a0196dc00188cf1ac003c02245400165aa578006c4a54a0004207c5cc00082c6374010608000bf0800337026b810038080260b00fb90806c0800239080026b05a90903d008009431e79388120084f7a50000a8800208000c107e1f4806002fd14001c,
  0x80110b02a76c807e20075000244dcc18000c03145000642de4d8002a08007c300eb4480360807b550006788014269860000a192b640002080092f0034588034bde5e0000629cdb400b608042cb0034a8802a021f1401480808c27011904801e241c3800ae08474ef00014480d808041e7001b6c81100591a405085752ec0104080052f00eeac8018080d3a5000a5480460800e2700bd78801a02fc9c00700c417c00080806571005104802a02e150001608c85c900002480180314f4009c0778ec001a0856dd70001b8806c0e7d70000c06d588000408090c10057f0801a08000e30577c4800c01ac3c01180804645002424803c080166f05a954801a1d59580006030e5400461d6d900006080172700c77480ae0812f710004c8829c13e71000c60800a7f1640cc808208000fb0169e0813e0ddab4020a038c7000aa,
  0x8033d300085480160800283641ce8802a0809203001e54809868d464005a0800617004df080060840e670001048064328d7c006c080018d0cc7bc8020080091d03ebfc80540d6084010c0802b4b002b2c804211d480000c5fe998074c0803df3025ab08046082cbf900045c8032086fa3f0000e08006303f4c00400801795015ad480188fd0e40006373b180036090e103000054802a083264d0000a880380828b53000578805a08e340100001480660d0678006c0802e2d06ed70801603a4dc0012745a40002a4e1014000808005b300c9a4806408000e5080046301dd6d000208486d70000b08070080194503003080440764d8001c080082900e5b0808c08001cd044d68807c080135d0bbfe080380800119029770801c0898d4d000048801e081b0b3001404804208001df440028826c080ce7b004520809a05b47c01e208031d502fff8819c14de1000aa02bc1c002e0800b2300b1c0807e08006a1025cd4802c,
  0x8404590000f8801e021404004e0412d0006408005fb08f598800c08053fb000570800c9e6e68000602135400322903d8000a02b1c4003ccfcbdc002a08007cd003f78809e08003fd3729f480824a35f8008006b7c802ac0811da10000d0819808225bb0000a0818408092b9002448800cdc0c8000300800805007fe08042080042703fe7c80e01c59d400420845f7d000098801008002690aba68800208018b900223480104d70e400500800fbb03e7948178b1945c012c08030bf0129fc8006028aa0004808027b300ca5080022eafbc003a3b1e2800440a17700066080373f000d7c80c008075eb00bd8c82521124e003880800dd315abf08038080003508000c1995721000a0df8b40056080030101ac60801c7d5788001a2a2504003408017e903f174801808129b50001ec800855a51c00100c9a14002008016d9000f6480360504800036,
  0x800209080045501b24d000204af4800780800ceb01d378800a0808f710027848012080000d129c60802001bfe000520326ac00440800269067e2c804c0eb86c0020034724005408041f90030a4820810ad54008a08006df002a90803808000ef021d6081c20802be7059674804c080db7300015c808a08080470005d0814008007f731d0b080de049fdc01088ddeec0090081076500040c80340800ef9006eac80120800c0b0a67b8808a080008903a85480141c7c440028080017b080031d014c950018038484004e50eb60004446467800be08003a90061bc800e080be79000b00800487b4d800740801b3b0f1f3081662cb4ac032c7fc05400d2255c6800ee76557c00062efce0008408003f102bdb8800c08000c50248408002080817d003d6c8090080293f00f69480480918315000014800a08000130800043b81f29005a0805c4b000a1481225b1a8000c003c2000030080413b001220800c,
  0x15589800260800c6d1236448066182ff000643aeb28018c0d1d9000181a3b80005c022598004e0800b6502b154800c0825a4700007c806c0802e0d000d54802a080ce210019588064d4fbe00096080068301c4c482763b9e38034208001f301f08c8002527d8000120309ec000467c7f4001208010b1000ff08008080069d022520800c0c7bc8001208038a701cd748036818cc80028080108531d98880620800067029c5c802aab221000460800a21135c84801e7b00780062080099b00440c83640e6d2400245307fc00085cc78c00460800f0b0060788080080cd93000ed880185d4c48004e2432e4008208089ef012a68815e231094002408023f9000cf480460806403000b58802c080091d09c52080820db4bc017071aaac020808010f1000f3c800c08054490086dc803e0c9e98001c080044924d6e0805a0800167016e9c8030,
  0x1b27d4011e080160f0019c880264c6a0c004208199a50003f880be080c22f00168c806e04f1300012068e7c000608945eb00004080220f63e4003e0805c7d01ed00800408004810b5d2880020800841004c548012da6a7000fa0800d69009f8482780245cc0054462e3c006a080637f00555080e4080112700727881a6080729b013de4819009d9a400800812d610001b480c408012b92f9f948024020c4c002c0800b93001364803c3aa2ac00f6273df00004081826f001c3880360a60ec000c08072c700038480020a9760001e0394ac008e080003d1a923880081e6c0800ca16cd4c01ca09a6fa7000010803c08002d7080031d018869008a08001a5080050b020c7500ca0835a9700009081f2b6277c003009e60400149d9b7c002e080217301e7688026087816100019c80120800c9188538880c619e334011408006bb15613c809638e718000a48684c004e,
  0x80529700e35480466c2f700032385ffc004c080042d06a98c807aa6b70003ac08bd8c50000188032022fb402fa0f03500024386648005a08032750094ac80340800427229224801e023070008c087acb10000388006080038f09820c802a4a6ca80046189c3c00da0874a8f000038808408006555304d0802a084e8b90002fc802a08002ef0ae278800a080c93700257480260801fa50dc3588024080ce2f0027e0800a8e131c000c08001cd02e3ec803c08011a503078c802a0804553011bf8801e506b5c00061ae26000200807be900622080160800de5007c14806c86fb8c0162037c6801bc0801c2700f2a081e00e92e0049e080dfab000bf4800e08011150bcbb880280804e950048d88080d05f68002a0800fd30054d48018205f54000c02de24001612d290004e08002411e21fc8032cee2d0002a080141b057374801608019b1000e708062423044000c,
  0x80016707f4a4801608e2093000048803c233640001e35e3bc008c06496c001608007790057c080240873685000168806e01b38c0004034f5c00060801d9517f868805a7749e4026408000c1012edc8006056e8000060800a85005b74800e0827ded00047880101f0fc8001a0805beb0003ac800c7833d4003c708394001c2ea964007201cb18000e08057470085648070086c6d100003c80f2080066500ff88818c0a6b200090063a40002808002cf0184b080b40807a57007f68815e08005cb12ffc4825e1b2bd0004c0810567000df8808615763c00de080008308001a517ac5100ee080077320c9f4800208001991fd470805808003730adee0805a08012df1ca094802a0801d7b07a5f8803001b6a8002c02906000340800dfd55ac88807467039001a201f8e40072082aae50001988032088388b00014c801c0f585c003c1265c400120800bdd046830801a,
  0x802d4900088480220a8198003c080001d0800125c43801007e04815c001e2ea1a800a80960361000018801a080051b00ca3c80280810e470001d4803209fa7af000010800408004cd08006ad006229001408013bb01dae0800a08044d7000fcc809c08008594b1884802c0800a9f01b3bc8060080032b02dfc480720801f9d0117e88082080010d07d6ac8050039c7c00041efc2400380800fd113350484c833b8c4015c0808a7700024480ee08014bd12aab8807e07464c003c0800f5961fd7c804408055a901f12c80d09a0434002c0800e750e852c808a080013302249080640800d4f3e5f98800208001b700aabc801c46533c002a08003470d2b288044080070935a0d0801c080004303b358801208000c508001010215050078080032b0d8f6c803c2250e40002080062f009cb880dc0814ced000870804a0801ac901a1f480c4257fc4004e0804d83005568809211848c0004080395b00087c80244a51ac009c0800eb70f2f1c81ee86a8f001e6,
  0x1d160000208070ff018f2c802410930c000a1ab80000de1d9814003e0800125012608803003f2480012080065300993480044627bc00600800a99001b6c80a2b6e1280002bada2c06221746f000d20800a132eff748024080033703b8bc801234e12000d202d2dc001a10512800301c6058009c558d10000c051dd8004602f814004e0489f0000e0801079003e2c8048080051532a95c8054087e3d100001c80ca080005908000f10ff7f9002a08145bd00066c80081607ec005a0f81b0003408009c706a2188026057a6c004608003050a9830802008000c7340c3080821a70540006080062f0611a0801e07da6c009204cfc00006080066573201c8054db952400602f7434002a080177b26453882b23d073c01a20872d0000e08002230c15ec807c08036ad01977c80c801a5dc0132070e080006,
  0x80266f005790804202271c00240381540122595fc000cc08001af010498804803ad680214080018508002ab0817b101d60800f5b014bb4802e4be5f8003208009f70177d480060804291003718803a8991b4001a080017b02a470807e95705c00040804ce7020574802a08052e5006c4880120800dfd001584806e94a61800dc080061100aec081da02cdb400140596d4003a08004c706ab308002080a2af0002ec812c080027706830c80160801d99001e18807e080277f013074812e08004bd11bcd081de08115270006cc8120209eec013806f75c0026098fc80004080003519e2d0800202cbcc0004080881b0001ec8098080af6d002c9c80a808008c0034080006b080045d07abd5002c19b8a4007c0800aed2d9a5c800e8567b0000ccdc498005a080085f11deb4801e0818011000bc880362e276c01ae08001b1346860805075ea8002aa0806fa30003fc8050080079d0042048016,
  0x8ba659000018801408015b500b870809408039bf003c488038080fdeb0006f882f4080230300f67080427e016c000a08006550171d8803ca010400050080716300032080160d0c44004808005b304baec803803f28c0004097cccf00000c8030056f3400601e62dc000c08028d500297c800e039778006a06104400a4163e44057c0271c4003cbfa31c00100800d79004e9c8012085e10b00004880240823800002080c8cf0003348040144504003008016f9278a3c8024080292300336c80742686dc01a40800dbd001c04819e062a08004208000b328ebd4802208057230011a0802008056750019a0800408000d308000e3842a490036059244003e04bf50007808002390d610080042915e800ba080031d437ed48032c823a0000a0800043080015d06363d00125f35c8001834d2c80014080016100b7108382222fcc003608019b500f660803c2109d8006c,
  0x2cddec000608000250800115504901004a1523d40016080000b171240801e0c0bac0008084e27700019c8004081abff001404803803e0cc00460e0d900456081216d0002ac823a08000a75f5dd0802a08006fb0e040c802003d424000a033b8800440800047080024105cc61000c080085d01dd9880424fb914000c0202c4002809b1cc001e080258d0010e08044080fe9f003bf88010080035ba27f9880060806d5d012ad480e60833ac90000a082340802fe70019b880a008ae67900004880240803e57000870800818aca00022082590f000c9c80ec08000a7056ecc800604a738000608094a50002e480460801337048120800c5d55680014080b8d5005ae0804613a5a4007a08000f14d87e0812609f8a402820803b23032b90805407e0380004037fe00006080006508000a70a230d00ea152280001a637f1c003a08013d500f5b88012032ba40012080014b0122108066a74c0c0126,
  0x3ba10000a0ec25c001408013f300e204803024730c00b4083cb2d0000ac809a081d9c30002b8817c0a8500015438554800480803e0f000408822e08485090001bc819a0abc080028080098f0a38a8800c085d1a3000030802c0244e800186100b8002e0801517000d448002082515f0001b8800a3f8ff4005c08004270049dc803a0802969000d98803c3d8330003c08023c9057be8806c1832a0000e0800f4f095b54800c08023830bf4348108052f04007808028bd000e0c80540802eb7000a4c800c080250701b6a4804608010210a6aa08024084a9ff000078807808002a505a438808401a520032c043ad800be0350f4003808005cb01deac80ac1556ac00020800cf102c780839c13485800360cbc6c003c0804459004654802a032d500058080062373ffe08044be94980052080017f08001b108afb500140805fcf00194c80700800d2d002874805a02a1380036,
  0x8435ac002408003df01ea8c80360437e800560801fbb003dcc801c0800b110879e480c20800959005f8082a608003372178d481f2048a10016e080684b0004b48088080077300657c801419f67c006425211400c0053db4002627f2180082d8f41400b402e4dc000c232f7400240801d7b007be4806811ecdc001008033ad00924c803229a8f8000a080178d0018e4801e08124b5000648807ebc1c8400561190900004884a48000e04585c00160819fab0012c080260449cc00fc1870cc04fe080014b08001fd024d0100ae031a5c0034080830b00086480141de2ec007c05b23c00180807e01005ebc80420252a8000c30ae30004808092ab00024080480864993000090800618351c007a08035e700f610804e080038b22e0d480b4609d0c014e08002f967d73080420f95c40012071b0800483b66b80014,
  0x480814000c0e6d8c00120afe880058081f0bb0000d880540483c00096080a129004c1480267f7fd8004608073df0007bc800e0344600030080116901ae4080a2057fdc001c081af530003cc8048080570b0082ec803c0bd714007808066470005c4800804069c03d2080ba410084f881d40828d2d000d1080780ef780001e0bab8bd000004802e343cc80042080144502e98c8036492be80024080a331000a508072080db91000f6c8036080aa95005520806e9741dc00cc0688fc001c0802e9700387c805a08004c1465f00803c08000255bc90880540dea2000720803e0502c6048018080007f0dde44800cc5c1240038080160f00224c804610000174b64c8800e0801b9d006014800408002690200dc805453ee9c00200801093002be480100800935010554805a1731a80066061b9c0012082402f00016880ea0cd7ac001848873c000e081a5510000f88016,
  0x20a30c001404009400b4080684d000cac80280801bd10298bc8012080004f08000fb0ae69100d8080010f1dac0080f20830ae700017c800408003c700593480ba080dabd006ae0802c0c1b280024039800003c080ca73000a7880123210ac006608232070002a881de02c91c01940811a95001a848010080011b08001b106869500b406b6f4001e19ecf0003e080931f0002e4802a3b422000240802e0d0090b88006083d5070001c480280805245003b1c8030080260500528c802608002c5160fd080120802ccf008984801e19cd90005e03cd8c00660808a410006a8805408058730108c0806e96f9ac003c7a6e54003c23abec0130ab033c0006b261e80024084dec10000c080120497f400a202ae2800260800101080013d0a426d0172080016f0800239018109003e0800d4f001ab480782cab9c0268099ffc02280803e1d0277d48128983c2c00340800eb108c58c805a080690b0004b0806e,
  0x800c9510bb48803003909800f408056ad001350836201bba4009a263c5801d608077e900068c800a0802d1f003618806008005f3662bf88042,
]

theorem S0 : RSFrame.seg 52065369000000 52065369997184 0x410400000110510514000114500114414514114410514514014410114104010004114004555044104015554015400415510110445545011551414510504410411500505414414510550414514510555504540450505515100410004015145450514550005410514515415411141104554051514554114451414514510450410511100554450555014115514114455414114514510415455415514054515445414511540555454115555554415414515515544145555515551514515450415511114505554514450554515515415555150554454515551514454415115555454555545515415554515415515455550555455555555555555454555555555515555514555555551555555551414555555455455555555555555555554515555555515555555555555555554555555555555555555555555555555555555555555555555455555555555555555555555555551555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065368991808 0x0 D0 7996 = true := by decide +kernel

theorem F : RSFrame.finOK 52065369000000 52065370000000 52065369997184 0x410400000110510514000114500114414514114410514514014410114104010004114004555044104015554015400415510110445545011551414510504410411500505414414510550414514510555504540450505515100410004015145450514550005410514515415411141104554051514554114451414514510450410511100554450555014115514114455414114514510415455415514054515445414511540555454115555554415414515515544145555515551514515450415511114505554514450554515515415555150554454515551514454415115555454555545515415554515415515455550555455555555555555454555555555515555514555555551555555551414555555455455555555555555555554515555555515555555555555555554555555555555555555555555555555555555555555555555455555555555555555555555555551555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065369 * 1000000 ≤ n → n < 52065370 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065369000000 52065368991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065369 <= b) (hhi : b < 52065370) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065369 52065370 RSData.cov b hb hlo hhi
