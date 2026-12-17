-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065289
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:50:37.108741+00:00
-- url     : https://prove2.me/submissions/bc2c51e7-5108-4a3e-881d-a4fafef124b0

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065289. Every even n in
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
  0x801421001068801407729000400800377043830801e0b6a540012080004987e190803827d900002a089954000a080148d0b00b88044084c72900031080280806d0f0060c080de08028ed00111c8014023ce4001c02b9a400020802e9703c820801cc64bd8003e0801de1000cbc801210000119de698807c087228700009080240792a800862ea344002e0803ae100f8a080c008001cf0682e084b8096d9005866bf19c0002080023305db20801c0882bcb000048802604da94001c0801b6501335c800c234aec001232cb3800062e81ec000e08000fb080010f05f901002a0800ce300f76c80160805381000480800230c52c002408199370003d4800a37dca0006648bacc002a3ba30000440809a61004a78803c044800007e0808d0b00130c802e1aed88001208091f10002348048183984003608008dd0bc208800209b0b4009008038470074d495f6,
  0xe182001680809185007d5081ba080348b06a7c480449e19d400cc08015c1000e848004080122b0035dc800e13d4280012b0fedc0004080154104c47c800889db6c000a01b3180096080597b00287480320471880010080ea6d005778802408013571e2190803c0805da3000d68802c08002391aca808006c8978c014e29080800746a47b0010010c890019e08006172047bc83ce02d8180066030854001c01bfcc00a203453000a405a77800120895e0f00002c806a045d50001a034bbc00a0084719100006c80b01ab724005a080041903a0e880160800b6f036bac80bc04225c000408070390102cc80501a216c001008005d102bd04806208002cfc2a6e880180493d8008205ced400ce0800cb9002f78829818b0e8030e08000b558fe8c83a2080e129002228800a080030501bb1c801a09a6f0004608061cd0016448096,
  0x8001c10180d0803a08001af900024800c08010bb1225a480140bf91b50000048024082f7ef0000d480340808ad7005064804a06e8b8004c080006705e380802629d464000c32279c001c0800cbb00591c80b0153b5c00e269b7c000020317d4001e0ae68003e408011fb008d2881fe0800a3d00f11c803607e010013e08023ef0053fc805e08dbb80158080300d02cca88090087290500003880480801b550042f8800408001a33b8ef080365dd92c001e0802eb100055880245afe40006005430000060804b770003fc801e32386800300a2678006005dc1800543b64f00068055de0000a091b3c0008080078b02c18c80b4080df87004f2480d2080065502a17080460800ffb084e7c808c0808759005f3c80640800851002cc483680d1474012a080004f0800463063421005a080c69100099c800808d771d00001c800a5720b800680bfaf8002808013eb02c9588224,
  0x806863000aec807a080368b0008308286080139f0024cc813a0800e6b006bf0815002111001ba320b140024734bec003c082c31b000624802041cb0c001c080351d003b94803c0800065062a3c8020080015d14b93c801808052e5000f4480041b27fc001806bdcc002a5f90d0003c081dc6b001ae880181490e8001e0365f4000e0823419000e908010080035b00e07080061c9614003201fe20004606f8ac00800804549002d3480480801b2f000854807e0851d9d0001b8823a0536ec00a00800a75009984806c225aa405fa8fbd2800c861a1f80006663d4c003608002810c80c0801e1cea040016080055d26cf28802c09ac000028041e50003c08005dbaf948880421b1fd400087b0bbc00520800e7500960080cc0803fcd00c5288032080051b3bc9fc805e080b3770011b8805608314fb000184802e2c3940009008052930084608008,
  0xb0fcc009433e81401620804945032cb880bc45b05000b8080008303a9e081dc41fbb8002807d6b800200800175028c8880480540f8002eb803bc00260824200028080002b08002590c76b14048080305501914080200802e85000680803408003c701b58880ce07867c00a23f32a800e408004cf0cc970800a0800eb702862c80620845e290001588070d4e6f8004e083e4790002f480aa0a6d98019e2556c40096308960001608003135fbbfc801a080033d0343008022026ab4045e01a6000060080036d13064080340504d8001803b388000e08024d703025c8016080003b064e60806c08035d5003ac8805c080657d0016d0801608011fb1011cc80240803f0b0113948018021f54005c0850eff00004c80220a31d000860800805029a14800a0c3750007a080bdcd008d5c807c0b10b4011a372990001808424d50000c0803608071c300534c8018,
  0x8002dd0ea78c82360801147492de8801c080e80f0009c08024028158000808008bf076628803a02835c001202ea70002a10926c005024115c004604cef0004a12d544001812f9a405fe18c330001e08017c900138c803205e430000c0b1bd800180843a5f000038800602e36c005808003c769527480200802ba30048f480280803661000e7c803c1d6b8c00900817a1d00032483300800aa9002de48030080055700294c801a08014e70065f080180800de7001ca08024082b8af0006e88024080102b000ef0803c02b91800d605fe8c0006028f20003801f270004008012bf0024308030080036d4ef7b080980804459003b2080f0080f42500170081ccbb666802ea08a4fef00008c802a08546d90001c08010082b937000120807e104de4007e080329f0036d8800c08814030001508012080035f08378480c201c618004208005cf4f9dcc80660a74980012,
  0x814545000b9480a80826fe900035480120800fd90223f880964dad14004877c5bc00120800e95002b9880b6080136902e8448034080e17100230480b007707403e2080cc0d00012082d80819f030000b0804c09669ff000018808408043270008708008132ac0000608512b300004480728515d000421a5ae4000408000c10846cc801a6de9b000780aaa2000a6080010d038f048002080667d005b1080060dd94400160800083561af8803081e0b800a408003e5008030805846d340006808011830062f080820806f85018384801a0813a59001748800c08000712e4020848a02a9b4006c080023b0412a48050080862100c914802808810f70000fc8056080c3e30055e8801608178250000b4801816d0c4000608222cd0004b0808c0247e8008408002ab213470810c080016f00d368801408018d1063d30801ec5f65c0028517854008a0811f05000450807a08018ad005d348168080002508000977f21b50004,
  0x4a6c4011a0800aa9004bf08086080337f0076f482b0d763dc003c08eb54007a080696b016588817808ab88004a084d40d00016c806457d3ec004e08007ed1e657080080800047098800800c0800527044258800c080758b0012d0802804ea80002c1b64e8002208016c30059dc801a0238d00070051db000020b053400ee0800d21008f7080b408008db0b605882a22793ac02d606ace803c0197878003c080008903e260801804c7f000223196bc00140804813012844801608021e905c8c88018081f4930000a88018092c5800060800829193ddc80ec084804300008c802aafe8c000100840a7b000060804204f1c400301b951c003208000ad0168888006724ed400360800139028ee0808e080356f057b1c804e9d9c68000808001eb010dd88030081bb5d0011c8802e0807207001c74803c14f304001801b054001e0803ba7000ee88006,
  0x951300092451e74002a08042dd001d68805a080121f2b59ac80060614980006080028300653c80820262080036596574002a0405d8005408027c1008b808024082c9fb00043880c60805fe70006e4802a08000ad4c81c881400804639000938805a0cf09400d0080f637001d7c80a2061440003208114c5000b54801c44af9c009c0a8f11700000c80328e69180072080595d006994801008043b5002c1c80601abb8400e4a5327c01b20803bd700204880e8112d880062845854026a0800af10014f0814424d898014808185f500193880da3ebe94008a08009fd07bcd0c016080107b3dd48480540801231001b0c8006080079d4d355080080800d87009aa08010080b705000240800e0800dcd00229480400807c190047ac801a0f5bf0004008b88bb000030805a25ed1400a8080329900111c803016c83c00d42dbaa40226080f6df0056b880080250480082,
  0x8008bf0054508030062830004c06fac801260801a03038b8c800608035e7003d80801e080118d00f4a4808c0801a69068b54813008001c902aa2c80f24e59780046081216d00017480440823f5900011c8066c64f8800d00804bdf003348801408017bf0122c08016066cb4001a0802c87000820800c080022d01aeb880b208012bf0010a481b201ee0004780800277080050b0135910020085a8b7000050804e15ee3400160850c6b000078801401d7e0005a1436740022037788001e08037f100402c8092080003508fcc8c01608028df01dafc80b6090214500001080761ecb640008121ccc005ec26bf80006667e0c002626aa600060080063d04c66081860800eef0a40548078080031301d92480ba713b3000640842aa50001688606080016708004a901fb9d00840898a3d0000248030023fc4000c08037f700a47c80085675b4000a048e280012080166f009a748030c09b7c0042,
  0x4345401420805a2900045080080803fbf051f40800a080064d0b71748026098020b0000208016080006508000e302c40d003e0804a2300b0a8807e1c4824002a080006b2e7f9880042645a000f0080007f090780801483f7c80024080872b001090805e081b1c30019448170036e3c021403d08c0254347c54043008023030029dc800c171a44001452ed64002408020e3001d9c803ac99678005028a42800420800595003e2c80101afcac0062080013300f3408052084d665000294801454b10400280293c4000c0bb2cc005a0913c0f000018803e0801a6b080f14800686e570001c053aa8003822d518001e2c66840022056328005408000df0800119252001010e0cd524006e6dd5e8003008059bd001018801c28575000185889c0002a245eec00f602b200048008000c508000fb529b0100660a1d8400148127ec001e,
  0x802573000a8c8036080021d030690829c08005b313b538805808002931f5c4881b05a472801a608034910035a4801c0db78c00320374c000060800133080023b00e4dd001008003fb00a14c802c2562d401240800f4d01b9cc8008130564001e15c208005a08156010003bc811870427400380809883000a6c809a2959200086069bb401cc03f72c00080806b59009c2c8190052f4400680392e400240890b7700008c816c0805047002afc800608005db01a31080266edbfc005408016db00cc0480601ec12400345052e401920800251040d708116080bb3d00670c80d02b197c01680802287002604824608000c5080022d10f9c9005a03eae40032260570000408007b500991880140812cdf0001a08012106f7c000a15f198001a080264b00febc8042a45090000a08024af09bbbc807e080001727e16080080800f53001f10801e0800be101b034803c3bc8cc0084,
  0x800565c24038810c0d08f0009c0801319008e9880c008043a50016f8803e2eabf400a206cf38006008013f90c69f8808408424f30000b08070080490d0092d08008080016f080037304dc010204428d3800d608074e101559480c608000c5080033b015cc1026c083442f0004d8801c0b2b30024808c88d500002080480819f510002f08076080180722179c800203f6a0000608001670a9eac800a100000720f580801408002a1ac6b38808208003a1bd225c80d24bfe10002c08015bb0929488060080011b0aa2a8807608000e508003fd0118bd001a0893685000038802801c3f8003608596cf0002648432025b78009207e0ec009a0800313012300803e08211c100025c80ae0805bf1022eb88072080747b000344802e1e91f8004a0212e4000c023704006002416c005808000a316176c8270080207d00ae3c80480800191c7812c80720803b110020b88056163d44001205b328003c0806a3d004f3080d2096804900001c8058,
  0x805b0f007214810c4973ac0008080005908002330706c500060802479058c60801e08008e1001b8c800a2e6f5000900800373054d50805446dc880150080277f064a8881ec080003d419d308008080052f200c00800a14820c00380841f3500007c801c0a70a0700000c82000804e2b0008ec83e42fa364008a080016f157f78802208029d500332480020b7920003608038350018f48054080150500149c801c4f7784001208000290cef708096080162502930480140802b4b001894803406a11c003608000e302425880080cf68800160b2ddc000618c540000c05ef0800f20aecec01f208194a70006208010080062b097bc0809808017630752b080520800067080033510bb4d0012328db8002a04fbcc00420323d00024080017f024c18829a276ec4008a080059f078120803265fe34002a2136080130dbd488004408000130cb54080060215e4007c08074dd0023f4807a,
  0x80023900a164863840dd1c000a6d05f0004e0800d8d01ca4c80e60ab4c71000008808e0269dc000e17e91000d208002390eab2c8066080dc3f000280805249bf3c0044080288100c10c804634690800140fd1600030080087104064080046fd4b800260800265791ddc80221b47b8007e67df7c005a0800b2d0f3e5880200c1b08003c080ea7100184082b00800853013920803e115ed40396040e980022080153700606c802c0330ec00061ed91000040801f9901a05880480804a6b0029b88014435490002236653400cc080135d2dfb4c80a45e5ea4002e0ebc50002a02e02c001408005cbb5b01c805a0803dcf0451a0809a65643c0078080375d000f24800610a6d0000208462c00a208099470006e88004080092314baa0801e0800f6b00b9ac800201ebe0001c08000ef07b0a8810a080f227003c3480f63b24c8002a,
  0x80001d080006128b2a1000c0801f4900d428800625ab5c0068615cdc004e08001b1085810801608164170009cc800e0800b230025488028400ab8004a0220cc002a43fc30000608008f901c17480163fece8004408000fb08003fb00ff51017a082f99300016480700b0694032008000a308003df018fc500e4667bc403a808262d3000844803c08019b1209924803c0801b4f0030c480042a189c00920800c250b06c8801c0e74b000240800f0d0b6f88801a6f9cac00460800aab00a9688030235b78001e080060d408edc80082ccc84002808045d90266c4801e84f7b00018039d20001e032874009e081f9d3001328803408058b5001ec08038080210d021610801c08007e1002ec8802a08001d365769c805a42c570002c07e668005e081e60d000954802c08040bd046db4803a08001330ac170802a08001fd00be5c8078080148d14b2e48002080247d04a378800408072f50037e080360efd2400f0,
  0x2a310003408026c9000678808ccd7d100094080319f03439880300800f4700b0b8800208000e59c363480062edb48000c08090850029e080160876f0f000024805017704c0028081a91b0000cc80028d56c000363bbf6c002a026980002a0941e40048569e7c0040080064d0ee28482c0592d2c017a02352804b008033b903e698803c08000835069f08016080214f0022a4800608001c104231880600801ec10008b8803c064da0000808000670328f080300805da30061308016022ecc0030057a44004a080c911001e70804e33041c000c30206c0012340a38007665232c00803f9cf4003408009ef4723a480180800269080039701ee65000607ff08007803dd88007a90e21c0016083b63b000108805408a866b000090852e0811a910004bc83c60800119080015d0b42590030086a18001a08008ad8410e480060805147001568807208019ab1a7e5480b2,
  0x13bd38012002293800ec08002f508008290073d10036083358f0000948030117fc4001806a21c0022173eb000a22b3644007208001e717311880e608060e9000db480180c7afc006a0800641004c08802c080394d00704080cc081165f000628843e0802f4d0031fc800a0c33d8007208002b309111c80020697700064131e08003c39093000a837b4e0002a086b4a300018c80a81cc4dc01860508b000260863de700008c805408036d10122d4809c08019a3025a6c8004080d7fb00129c803807a7ec00dc0800b6f10eec480023c60d0000a08027b3000c24801a3277b8004003ad28000c0808785000b1080381205c000a0075a80004a080121f00b7a480e2023f28027e397fdc044801a4fc0030100003510dfdc802001eefc004208006cd4c5068800a0803a4b00102c803c14db4c00a4c6b41c00244c99240066,
  0x800bc3101704814208007db02185881200810b61000318801428f45000481e052000ae1ef43c001608001eb13b9d8806808027af00e22880360228c4000a080062f0046388006124644007e08051f7003c0082ba080167513657c80c4324ad40086080013301122880fc08000533f7a008094080307104e198803e1741fc009084f17c0078085cbcd000164806a02f328001408013af21a6108090080fc950012d0806c080138708cfa8824c81fec00022080524502819480c66ff930000c035f58004208001f3113c1c806609949800023d72cc000a0844a8b0001508050080014b00f130807e972fac0316019848019e0803e330062f480e6080fef50013a080100800b03c28f8080080250100010080023b080092500651100440801ce1005968801c0806fd7002490808601ea6c000608001fd012c28803a35a5040092080005308000a32d03e1006a08001670c4914811a080078d009c488138,
  0x89d95b0000808016080060702e734804a585a40022c01f60801980cce5804100800e3b00392880d6c5e7c400266e5be00004080006d07fe48801408009f70038b0803ab8f29c007a080029507d468802e06903c001809156c004408058a90258a481fe17aaa8001c0800edb4bec40800eda7464001c08051d3002964802608001bb08002e700bc2100fa08006fb8afe94802c020114002e080416503838880d40a90d002e00803a0301f170800202be1c0034246d2c003c85598400a201bbb8000608b2cc01ac0820e8500160c800408589e70000fc800c8b5534004e08000830bdca8806001fd2800ea090bb65000054802002e2a40006080033704f948806608057a1000b0c800a0800eb900f55880141ecc2000c00e2660007809c4aeb00001080b208c7ec7000024811410acdc023c080489700b02c80041bda7c000e08009890281988036,
  0x848cfd0002348062087578001e08002ef62c71c8046080262701158081d40800cb900a4e881d608004430057f4814e233b5000080b158000184c07f0009601e7cc0030080138100252480660800fbb003178804008003cb100b7880aea8cdec0008080050b385b1c800a08002a1a7aaf880a849af5800201c8d8800120807f3100318480785b2a040010080413f0073d480c608013932bc72880ba0804a8100e51481f8080642701083c802011f5dc004201a6800046080030509cb1c80780803463050e74801e0b48e800f20806fa300ae948276042b3802c80800427073e78800e037a5400640801931000c8480180fad7c001e08fbf6f000048804408032b3005870800a0858b4100003c800811396c006a8b0ba8005a02a654000e2113b8000c08007db01b0d080360822aa700019c801001ee4c007802a774000c081ab9d00075c8062034328006c,
  0x801a51004a9480245d579c00f00802335002cf480e4080083f00276c8062080c6f1000d7080cc0802fdb002ba8805a08010af001f8480ae0800aab69a5e8809c0e557000400800355010a10814647a0ec002e08001010b78b8801e89d99c001809eb2c00ae080003b080006b0b4a8100b021cf20016e08016c300e524816808009ad058afc804e1104f8007208002ab01edcc800a08453770000608078b2a6d0000602ef74003601eb880096081dcc300158481a00d1c6c00f401c1f400b003b4bc0004aae6bc000602ce50004808002c5011ee0800c16e1c8007e0643bc01260474c0003206f0dc006a080292102518880a21747740014080008b080010707fe7d000c0800b9b005434800caa6eac004c01a4b40186186d98002a0804a5700071480320904db500001080be0486cc01740800d8d00621c81d0080268100181c801e0484300022,
  0x502cc000a03a8a8003c08013270177c0803c34ccf8003c0800a6306ea9082e8024d800050080017f01a960804c0556c80038aa7d8800100802e03000528809e027674005a29ed18002e558bf404a602df2000300800ffd00374080065fe7b4002a4416a0001c0bb038007e1da3fc008c0cc64c00300db5cc004c0801e6d0017dc8036081caa5001110801a0806521020834800c083ce9b00044c801e08007f70022d880c608000ef0843a48204b140ac00043976440002080017b0758788030025ee8004008027770007688024029be0000608035e7001584801408003fd0040cc810c01b924017a08000bf080038f019aa1008cb22c580052080430f003f9c800811fd1400ea080187f166180801c0800281008298800c08002bd0111f080b008007cd0ceef0800408859190000d88092080281b0593bc80280804ccd021bc480e43eae9401a4,
  0x8007c000c080108500156c80804f6fc4009c03f1840034036aec0012315c600042913bfc0024080006d0ea02480500801021004894800407257c0090080013d08001750f92350006080017f00e340801845ba90005c08000d313922880dc0802f810014a0824219b76c0082080008908001250332b900aa080247d03540481e404f7c400ba0c0ee8000608041bd006c24801201bf78007a0801c990088fc801e0d68c800601c7ac8008e10e6b400380815c1f0001fc800a08030950094f8800e4f7f1400c608b98790000a080160802329000a748002111c70001c08007cd295c38803e080092300a10c80060800449007fd08094080008b0e2cf881a00801543002f7880b208011473716dc80a2080112702cee0838c080091d024cf8804608003c7013c5c813e0a48800002080124704f514803c022f840006080546d029918800a09af8c002a7d55f000140743d8004e,
  0x1000035080009d042cc1000808063710006708034080138700ca08804801cd28008a6e53d4005008003df015374808a51ab700054241408009408009590049208050080008b0992008036080eacb00160c80b405bdbc034208025070c53f880b4154540003c080232f061bc880340221a0002a9064140056030260002202fbbc001e4e0960000808006b9037ff0801c12f888005a03e61c0002080074567dae0802a08013ed01777c801c08008533484ec80180800fa70167dc803008139bd000f248062080268f018b00803a080161b004404801808032b3000a2c8030080dfc300164480300800b650271a4802a5d91980066080187f003f24807403d9fc02460725d8005e0882e7d00002480540223d400180803b2300852c80120a9fb000ae1277c40026080548f01a488804c048750002c0802beb0008388024068b300028264960003e3c52e40034,
  0x8003b338bf2c801e080004f08d60080b4030b280038080c8290001e880ea108a84019caf40c400c2083c4bb0003c8805408001d30318108006080382100767c8010046e2400481f374c001208005fb004bf0801419f61800be08003d7004614803e032f30008e080438b001b2481283668d402e20bf3c00246047aa4000408000f1122d2480380856aa700008c800a2ca0d800120800a610062c4803c08003cb1791cc80180801ad504fa1c8006080048b0ce4908014080017b00ea2880220819d9b0001ec81e2a0f8e0004608d54c00a40804dc902783c80ea493cb8004809cd4f7000008800a08006410cad7c805a01eba000240803ff10031388090080a1350020e8815208039dd04d8e4803408243f5000b9482a2696c08002206f03c003008517e100029480d40c1442d00000480dc4947e400de452c58003207e1fc0202031bc000a406e498001c,
  0x800c9d0ee3a4804a080e7910006a0801c0802755014aa8806c0801607000a5080080806367000a408420080048b06d4808082080001719212c82900800c6100a49c812478c6540020754b640042086196f000050802a0205b4001008027370ad1b4802c020554002a0e65d000400795f0004208022bd013b848068080846100719c80600800ffd02078c80583bc76c001e080082301839080382138c00028b2c2f000426f4a34004208007db3ae378808a3b79cc00500816d2f00013480ba08008dd023440818408002f90126a8810a4c18ac005402995404240801181005cf482424a7c700076080032b4402d4803603dcc8000244d2cc00420405b0000a080083f0320dc800c0804ce10006fc805608010af00177880040800f070a78b080240cbb08002a3cd14c0050081460f0002e4805e1cdd18003608000d30a7b14806e080413f000a3080607b43d0009a,
  0x2ffb0000c06bf18001803749800220800f4701eb4c804e0800053387f488008084cc80054ae599000060802f81000964801e08007e1048fe8804203df1c0040080037700b94c800c08b1fe30000b480801b4d4400220802273063dc88002081d7eb00079c809c0800dcd023a64823e080042d012c908042084840f000474801e0800e35385950803c08027c101303880080805e450002988016028a6400360879691000090800e29b424007c0c192c0096086087700009081f445243804840246c000140238280016490d7c000c080017f080023b042c55000c0805e1300390c802c38221c000c0802b4f00bb6c804e0802f5700d4908034080006102e24880680810a830012c8801c084fc000420800071080031d025dad001e080009d124e00802a080025177aa74801484e464004e100fa8008e0800293007a94808a0b81880038044c48000a0812ea500024c802c04f6f40034,
  0x82f93300014880be08018d9002214802008004a300526c80220826fc30000d8808a080064700414c8030086157700003c819a08003131ec35080120893440054085e7e700016c80120802ac5000640802a102d2400c409869400681e536c00a830454400225d1800000e52ae4c0004062844003008032c9002cc48144080031d009d2c818608088fd0003d8828409ed2001da0c39d400100800a85032b5c801a0802ddf0201b8801c0361e0012e080a9310001c4801e369ed8005eaa70b4000238934800181fc6a8001c080009d08002391045e100060849a8700009c8018080041b006ad4808a358d10001408011c301a8888036080062f04444c80d8080206902f314803408071e1008934817a0802267008070801808014b1007d408018080007f8eeab080860c049cf0000048016080e8eb001ed880a8080135d083c88806e0846dab0000ec81900818bd50000cc80440806a75000e9c810c0805179004f2c85ae,
  0x8058a30023c4801e0800b8d00135080861d13a400820800a670046e08030080013719d34081e208002a5009ff4802a026b58036c50429001f28d245c000a080022d0278b880500802eeb015fc8803408031c3000e10803208035ef008aac80340887dc000c0806817004a048006080020b09cea080200206e0017a08005151461bc81605b314c001e0801e3d0007b08048080fd6700162080cc080179f06de18801a10334c000608003df1099d8800c0801e1700d130806a46782c00422724a8000e15ccec00045eec6c0020337114000403b634002a0801a230027d880189e9838006c3031b0053c0817c0300254880d039a2d80018087798001408033f1028d60800a12dc44003c08015f7000fe4805408004d501e5c48060080d5f500057c810208025270007c8801492e600002408028d900074880161c4d3c00542621ac005608209470006b88030,
  0x8046e5002e348022080069d4e4b6080a40a2c63700000880f00a9f48001c0800a9f0396c0803c08003b9087708803608013ed00126c80600387fc0116541610001e080186700499c800a1f99e000180e6010005a2018ac001a10f538001608000df02727c801eab55e0006e08154fd00062c804008010f109591c80ba0806ca9001b3080480802da1000840829005a6200004084f8af000108803e080bc4500031c80220745f800c20804bb3006b3c806c080243d05f4ec80de02464004fe0801813052ae480ea080045d00443080120813fbd0001dc801c08003350591b4801e39c5880012080025777862c803c5ac414001e61500000787b6990003808707a7000020802e08001e70322bc802c080048103010c80064365200070081fa2d00030080300800053080005913c0e1003e342ab40052c0138000120aeedc007a5cd298010809e267d0000088016090134500003c8120,
  0x80042720ebec811e080057702c8808048090b1001564165740030080439300810c801e081f7bf0000d88014a704800042080040f0f77b48006080058f02be1080402fbcb000021f8e840028043fbc004a0805a17029b48801e01e3a4007e0800251042590804e080040702b27c80ca08000df3c6360807a02d84405eca81bfc00ec130f3c003a08001b7080029306a00900c008ba83f00001880080ade7800d81195d8002427a1800058237e7000121f22dc003e08002e34232f0801231cf7c001eb57cf0001e0208dc0022080819b01587080120800c5f00d6448042080003b360ca880320823737000f948084080b68700148c802a292bb8018407eea0000c7255c80024571c80003e080064900242c803408021e9000ad48062080052f0070a882dc01d5a001740814011000128809a09336c005a08002230830d080020a3cdc0234,
  0x2c9898006e2b92a4014208003290ed97881e601d04c00262c3750047e080238300c0b4801a083e12900004080880802da90022b0803e08009a304514c801c0800dd500549c803e0800ab523fb008006080894d009764800a1819e00036080fb470001bc807e08012df001a88801e080051b03a7f4805c13711c005a08002dd033130801601dacc0050a26fbc002e080033b008298802c080427d009890806006ad50002a080c6cd0024a480d2080062f2f6db881e0080bd9d0010b8824418a0b0040e2a812400867d553800060800fad018a1c8006080023b01fcf0801e0809e230041a4805e03a8d8003610626c001e08006bb0409b0806c10402800200a3506d00000880245d6550007e080048b010d1480044c8174001e0803daf002310805c080359900147880940905ffb0000308002083a8730000dc83520804eaf01d9e88036080050b4d0fdc81520874a1f00009880e2095c7c700000c81dc,
  0x80cd51002a60807413dbd803ac32742003c0080204d084ea0800eca1f4400165426b8006c08000610ba24080560fa46c0006047ac800220243b40078080061101338c800c9535bc00020a0716f00000880240800f0b002a1080a6509cdc00080bb94c002408067cd0014cc80366ccce00058181f50007a0800b29040a84801008004bd1643f48036a118d0003203778400420800617410948800c08003b9408530800402260800a4081b77b000fe0813808047990046f081c2080183b146cd481da08069b300ca1881140800a57029bd08028aac1c0002a08001b703a3ec80320c0518004e0f19b4034808021590603ec800c05baec001c16e05400200d390c002808145c90001448074080628300046c8024080bea900700c801208eb9e1000038802808001b10284b8802a08016ed0020c480060800fb5016b48800c0800199008a60801246a94c002a,
  0x133c3800120802ecd017acc804a169420002a0cca0c5000004804e0803469001ff0800608008e90c004c808205df6000240801ee300f138801e09cfde900000c805a0800e2f335ad8803014f718002a7cb3e40032080039700e410801016d730006208403450005cc800608000f10800139063fa100dc0c54780036080215b00d1ac80140692cc0022093f90035008004070048d0844408018a7009c5880600804eb30186b880402b70b8001216d154004a080274d00d03080460810691000b34805408002dd00cdec80a418af040034080127902c244801a5f8e5800a2b4488c00060360f8000a0b7d14003c083c36d00045c800608000b3080033b041d310012080121d0afc8c804e080006b08000836f0631001e08132eb0005dc8032022150002237ab140032080037302a9f880400807a6500064880060813fcd001764800e080085d08c980800a0803a2704bc0c807e70bf90006cc69f78003c,
  0x80cc910007b4800a080227501ca10809e08492e500017c80761de3f800aa080efc5000554801608042190019c8803601ad6c0026080102b00d1908030c9a63000120801b3b0008e48078080021d08006ad00a39d01300829d77000ccc808005e09c000c2f88f4002812c54c0038183a0c00240abd340078065a1400180f6efc01ea080b0b1009348826c087441700007081b008000430c44f080be0800223029784803e1f7108004c029a00000290842c00966a79300090080e13500025080583171000024048348001e080062b01698c800c08017a50e05ec8008080758b0003dc8024081857d0023bc8058c54cb4003c2dcf8400b6081b905001a08803c2f270000180801525001ab080220a8a7400c008005990028d4811c1c62d401ba08006a1a9a6a0847c03db3801504964a8009a08055670012b48002080002f08005cb07819100540ce6980088,
  0x80cd3f00029c805a08026ef00d5288046087ee6b00009c805408017f3008fc48026080004f080006707b36900280800d2b021c788062080051b05a46c807806925400de3557c8005a337e1c031e080f6890010488004080d0130014108006082298d00006c8036080092b9e8278805c08002b308004c100eea1004078a1a0005452e61800080800abd05813881300364f80038165418032e3e60f4011409d9a4003c0df7dc002c0800c9579c57c80041d3afc007209d4973000018803e08ed74f0000348054038bac001e09d12ef000008805e3cc11403d2080b82b0009d880f00803f59000528800e8806fc00120225e8002408e427b000070801e0801271001184801608008ef00d9f88048080568f000a6880c80803871002978800c0918d00090080155f00b690803608058ff00cdc4803c58549c001208004250357288004080038f00fea080180800de7009b70800e08002330072448006c205480072,
  0x80033505d1c0802808005b304305080540803acd00c04880740805e850084a080a608009f500165c81da0800355074fa0828e08001cd63f0cc836e0811b670000c880280d3248009801dc08001c08146c50031b080b40800dff0a516880960809e0b002db4801408780c00b408000a7063a24800408001df219264805a058dd000080800a31023bc0801e0c2c44002a08007bb0022d0804c0271c8003c08036ad004ce080020c562c004205b2680004088ba1d0000308002047894003cb7f77c00ae0853d61000248813620de34006e080b40b0002f08042081bacf0004f4818a08001a311a8e882360807d3b004214801c5fe8cc001208004c7030390811a19ee7c006e325b8003640801e4f0084a8802a60243c000808009c79ade0480520821a8d000b708002081b6a100019480180851edb0002148064023a240036029238005a080028302a2ac80a8080159b00b784800e41dd580036,
  0x800281012e88811c16286000cc080277f0b1a7881d41875e000520807b77003a44806c5909ac000ccf9e7c003c1b4cbc019808001af080068500902503ce0800c11005d2880540c3ee00016080a10f000924801401c264004ebbb2900018d3df80004c08003730f946880240800347006660806008034af00636080081e9610005203ec4c002c080146f04899480180802615005eb480280801d41001d3480ea080035b01f08080140803ca70036f8803a257934016a090b6010000108028080114501c8c080bab717c4001809eb5c0066114f3002cc080049300c5a880b2080164f2d5d3c8050081f3730000a4809c082cf7d00028482160802197046fd0802878d5000056321d7c004e0586b80042031f04007e08061130099f8801c550e0000789764d000660802f0b0305c4802408003e508703c803e0b588000060dfc24002e080518f0183d8802c,
  0x8000e308002930609d503d001ee7c005406b3c4039808079ab00131c82140ec8740050080065506011c8022080060d9c4b788012280a04001e059328001a0348bc00a2991d3000180803b5f0014c080280e6e5000080804be5019b20802e08004190101ac80388f291c001c08181a900009c8026085356300005080120800f7f02641480040303b4002608009d922e6888094059e5000f008000530abd50818c080038b08003a90193390374082743d00011080240b5148002e232fbc00620cc0e800165f3214003c76b8940392087752d0000208078080139100f4f0801c08005ab4f1da8808a0805c4701ca34802c8e30ac000607724000220258fc0006089b3e70000f0808c08008c3149f38801c0c6360000e080017b01b93480460807d4500f318800c080006d031620801a0ab6bc001e7ac830006608268330003bc801c0a869c000e09ebe2700001080dc,
  0x817995000380801208002b300df1c801e0830c7f0002208028080139d0021f080c0076350023603343c014e080027701f488813e4a21c4010a1017b801060802197003e1c800e08009490530f0809c08f228005408034f100293081c00a1730008402e038001a34c8940040a6c80c005011e81400120a70f00024080219503b3c88108081b475001168800c080636d00134080829e835c015c0804eb500107480f601d868023008003df003d5880703f2a780030082cf870007c881b2087645f00013c803c080adf900ab448042082242100056880540804855000490804208005b303dbd48010800ab4001ada126800ca09645c00781cf464001a08025e10323e08048080017b00b090801208ccec000419bef40008080085d53bbdc80286c1ca4000c097704000202bd08004008005ad00526880189f22680038080079f064858801e,
  0x4aa5f400300800455025b0c8018711da4000608005f302c3d0808c09acb800d0131c8801820852ba900002c801208006d30282b0800a080894500147c805c080177b015b84807e07dac800cc0800cf13dcfd080ba47f0a40058aa59bc000c080025f40c19480080c25b7900000480701d1474001208004c7c22b60801e04b024001443594c001e351ac00010080da1d0007e081da8bb6e404140802141004d64801a08001f3080020908b7f1001002cbb00008088074d0000e0800c08000f108001eb02dcc9004025c3c8002a0804b25002d3c814a2fd5a00030052e00029a0805827000a2c806c181d1c000808003a1043a6c80a0080306702376c800e0800655002f68803c080064d00fe3080222451b40050081ec310012f4801008bf9c9000084801a71edc8006c600000288bc1cc00c08008e9002d288072080c0650035148030102a94011e08004810082f8800e0800bcb22544c8066,
  0x803bad007d7c8392b52010048408010f1002e088050080044f020498803408110d70001e08090080215b007b00800e08001a532ddc4803c080114705e25c80100233dc001e0c37b0001a0f39440004080a76f00825c800e727778002e01c0a4000808027550029e4802e08002b3022950800202317c001c4d8524003808088930003c48076327d98004408000bf0800161016a31009a08003dfb9ced480920801583003ae8801201df3c0004080037725fbb48078301a64004e20ae40004a0805d130006148024b0b6340012c1aec0016c134ce8000c081293b001a10801e080015101731c80360372d80014080003b091c00802a0802d07002684803008046cf041c5c80ea021578008a08725350000dc80780800059063bb480e41e8ef4005e0814cff002190800c1f73e800ba667b3c0054a43ba402ba0800d1f321d4882260565440074080db91001a848004,
  0x74a48001408122b30001d0800c080082110d6c882580800481006a18808a0803bcb00482c801008410710002f480a403fc7c01aa080529d02aef88058080269b002f28805a0211d40008923d9401c646f5d8004409000850000108024034bf80016080010d21d20c8054080064d00663c80f6080894d00b928800c0bff7000380989a27000020805a08002b3525c5c8054080e8db00163c8030081a251000d84811208022ed129b4082300884e6f000020801c083abcb000588801208012470cfd8c806609b01a5000018804e08002cf004e8480aa0800301012ef8805a081a173000eec8102080019100a9d0816e0fb4f40364cc93b4000c0848ebf0001ec802c556da400100802f4b000c3c80380bcffc0058019b0c001ad2cc580042080995300094c80640800b99130bb4803c08a8fad0000b4807a08032150024d0802801b90000262cd4cc007802fa94008aa9e850000425201801aa,
  0x6179c02f20806a8d000540800608004d50287948170081b41500148480780801fff012b84800c080009736e41c80702b908c0078080078d3d152c802001f384012a087636f000048807a080254b02d65c807e0801d63002f088028be84f800020800d130043b4822c0f3c840018084984003008007f7002db48032048b48009a0806fd7003cfc80086d158402b205ef3000c66802f40046081802b00124880141579d0003a0800fbb00621c800209657800344714b0002a221c4c001e080049d004980839821ffb00006028424003c2892a4002208001b70881b880060800e35037014802c081014b0004ac804c03a0d40054080113908c27480c20816f9d0006a0805e080037300c45c809208612d10000808196050ff40044667fac007e082a76d0000b0809a08026dd00540c82ae080585b003a40800a1bb6dc0024080017504b72c8030080010708002590d359d0006,
  0x8012df01b954807208ba7330000908018868ec000fe090aeb100001c802808192590000cc803c08fd235000024816809393c01fe01a73000ce080a21300016c804c0800859079d348050080072700b704809c080142f1096548084081ed0f000074801c082484b000654807a08003df0edd30808a080047f01967c80280800e6b04e354801e0800955004fb080540801003256d5880620c5d02500000482a0080044f1736ec813e08150f7000188802804ba9800300815bed000ac8800c08020ed000c608008080187f001630801c3dafe80054080913d00081080243f454800b6080e24300026c801e0804159039580804608ae6f700003c80bc08045550106848250080b37700b25c8186333e70014c2cc0f8001202cbdc00526fe6d000240805a85012918803c605670003c0301c8001e08029d700176480d20306a800206f52e8000471e4d00026080c4eb0002cc80a601f12800b008001bb012bc880ba,
  0x8008f900b60480420803b81024bd0803e08019490111dc801c08025810034bc801408001d308003d702795d00b810f7040038026da4022604909800120be02c0018080667d0002dc8002c89530002265dc0c00aa080285d0025e88016537e4c000c0804bb500032480087aa92c001e5ba3d8042c614750037208560cb000334800c080051b00700c80340a6e6c00060803347001c2080080d8290001e0802f2700a4d48028109b0c003223e8e00046082693900006c8060c717cc003609dd277000018803c08001511b51308078339900001e0921bfd000024806e033028003408000830c9180803e0c0ff4001c080017f48eb44807a0a8eed1000008803a0c707400c80801e2b000f8c8022080015d00beb08042d7e164001808001cf00e99480720230b8002a08000a70317f480440800cb90306bc80160802f09003ed080c8080006508000e30a7121003a02f1e4000c,
  0x801867000d10802a01f264009c080085f09716c80280803b7b0007448036046188008c0947300046080010702f3ac80560802417000938801825278801e00c6e6803960802e0706464c83b4198df4005212f7b0000c080f72d002298801a080017f037334800457e8d400183ee17c005408014cb063ef48042c44ac00006105dbc00180803079001dac800c080055d19a334805a080052f2aa3c8802a140484001a028a9000903be15000160fb10c009c08005b300290480a46f5594004610e73800180808dd30003d880ec01f730001865aca0000c094b3730000288046080025f008dcc8036080019103765080540801db7005a1880e6113d4c002a080014b080020b00c6e9050a0e56b4003a080955d004d4080064bcf540014081f23d00012480240800f4700ea748022132600009c31d7d8000e651a2400b4085b5cb00013c8028,
  0x80045d02bf1880b408373db000080802208109990010d480200e490400044b6174000e01a3980012c5849c00220800e870c8df080e40803517000ee880742abb40002a081d4a300094c800a0b1eb8000e28f9ac004e08036310591e08048870470003cce3c38020208000ad01bd74801408034e101580c8040045f84007e08003fb2916308014160388006408000430a020080202b8040000c080122308043880c63fd25c005a087f5c5000028801e180001337b2fc800c11fe4c000a08001cd1c170085761af34c00180800bfb01635c801ac3f91000545251780058388cc80008aa4da8001e08145c70001cc802a715858005aa30de4000a0a81500150087a01100015080020fea4c003a43f398001e08010a518cef48014080038f01eb7480060808b1300cef8807e09c20c000a47e488000c0801b7f12c0c080c8,
  0xd6be40012080001d07cc508056055fac0036080059f0128d8804c0804a6b00a200803608039fb01698c8050983fe4003a0800061284880803c08001393233b8806608002b30f138c80061eb190009c1de068003606405c001a08001190104188036051a24001e0803a67022a508072039f14001601cce000540803703020808800208009559234d4809a08007cd00cb4080ae2f613c01ce08006c5002328827e63017c00823bda68008c237f7001300800737004b90803ea6d2dc01e40826b4900009c815608009fd171ba0800208e2dc00a8081c92d0008d4800a080771d000ac8802a08016d30424bc800c07eb7c004a2168c8000c08000f11347a080040a72980026172dcc001c0802077028dac80980801d5d06c26c803408001d30356f480080800b9b0023ec801608011a704b480802c08005990f7fe88088080cbdd000198829408c799f000090827c0800a3103f2288008,
  0x80067942dd58806840c37800ee302a840048080031d13c1c4800608005d561fcb08044151bf800de080042502ff44801202f678001ed9f07c00222e1da80048080009d0f9408803008ccf1d000018809e029be4011a14cb18022808002bd12fff8850a08015250088348058080042d018054805a08015bb001320803201c3e4000608030e506f6b08010115b3000180808e150031e080de08002a500b7fc803c0dcbcc0036080018561e2408056080056500b8c4801e9b79b800400800805018348802c08002d700b980800a080127d00984c800e08026d500781080101a76f000ae08003c700971480f00624fc00080800779018c7c8118080218503bc7c819a080dd87006b80806408001370679f88032080794b008714800a080ff9d0012c0802083470000ba21a40c06960801cf30fc4a0800408003f188f818801e5a1344000e04900000100809b7700282080029630ac0004,
  0x7e6894006608002ab01ba6880749d4fe000460818ead0001a48026080275500bcd8803c08003fd0080308028080085900a680804808002e722af1080660808eb1002f34809c08005cb01deec8158534b6c00fa5e447801201bfeb8060202e724001e02a1d8000c080082705447080760800ddb19c14c8006080277f011628801a2459140058080019154e1b4802c08089d1000a348046141ab0002003d15000300c1f1000161000a1301be64800e0802ff90324e8804808024c5001dd880ac7d05e00066080007f080a248230081d3ab0013ac8004080b1b900282c80200f0eec008a031a68004c080006d0234008026344a4c00c401a30400181e968400120800e1d04ef4880c22b8c8c002203861000aa1542ec0484080f4ed003234802604ba8800486c8e18006a08000f108002b302e4650078085da790001a4801e08006a100412880b43eeef0003c,
  0x69cb2c00961117a800ca09b99400260828f4f0009f88024080006b0a975080462831340050442d740168082249b00010c8250085bf330000b4810e3cd908011c0800265395b6080c408002e308004930065b902660967c4008203820800726ca3140014b0e4e400180ae9bc004c4a6bbc000208000a3130330803408003471112588032080833f0003f48096025178002e1c815c0018100006d26067c809e08002ef00bb3080400800611027e10803c1dad98004e09230400325ed6c8007e08002dd063104815608000b3080016f04c131017a0801aab000a4c8046081f5470008108024098ceef0000188042cafecc002608005f388e508805a083075b0003ec848c5eb84402400bc90c002e0800f43000ed080727002fc000e0802f290008b08010080014b093930800c5ed8c8001e03bfc4005007a15c001c086c62300006c800208002b30622008016,
  0x8004695204c4801492d10c00f6080a5a3002468801c1fce90000c081e3d700007880de08001af012b9481a60805cc90007f0828809ddc001d4094e3b500002880fc0800eb108cea08016115f2c000641cc88004e03432c00241ca88c005435f07c00200800ddb00463c80283383940048080044517eb9c8006080221b000cf080500819100034080468103d068803c084990002608002d701c02480160802f1100232880a2080f0bf00033c804208181d50001508038080080f595180802e660d14005a0800259080026500717100083b64a00084080064901448883ba08015490e438c803602ca5800d6080aa170006e481520862a35000028812608019b5002bf4800408558dd0000e4800e084fa0900008880a004a958000608001010800277025ee5004208001258d86e8805408012370492c080425bdf94001e0812b3f000d808012080011903387c807e08002c50397208018089ce7100003080a80800313277860803e,
  0x80051b0dadd0801e08003550800529006d6d0006020f3800c408000493094e0801205d744000205bbf80012082f5370000a480360805f270039b880783307a80274080469d01185082780801b370102e080d8be5bf0005eb0c2bc018c081ddfb00018c802c081a1cd0001e48012781ea0004008788b3000120801e12534c0096081e9230000d880180800ef906b2f8803c7fc890000e16e3f4001c08255730000b4801e08000fb0294008018080010f065a30801a08030c70616ac809a12e778000820001800128c88f400340650dc007a157eb8033c0819f39000160828c082de71000a38805a080cc430039fc80500804e8b0010848012080e6ef000290805a0800a930a50f4810208003a10269088078089bea5000028802208018b300540c809602d7980024bc3a90004a04589c000408097d900039c803608001f3103b18805c15637000940811fc9004a28801e0af56c0048,
  0xf249c01dcaa26c4048c08010bb4b248c80480a9064006a100003d05a000801e0822cd900030c800c080100f00714c80782e662c0008025cc4001c4ce8c4002c1406bc004c083eb3f0000e4800608001b148fdf88044734630005a0800f6b0abcf4800a908ec8016a0a3ff4000491eabc0038080aaef0064f4805e08004ff019ce081260800bcf005814802408724090001748048080060d02ab34803c080501b00099c800e0802f0501455880540804561000ec08054027fb803580b7bb800fc0800047755a3080144eca780016099c9f700000c8008080f1e700206c80760803af300fba081a408030010029e882160802ba500270c80020f3f68004e019994001618612000060801fff001dc4807a1329e0004ec8970400340800281005acc80262a1d90005e933d8c003614d1680042080139d012e0480620815a5b0002e0809641b45c0042,
  0x52d400038080013308001eb018471001e0259f40082285a5000d2080c97d002634800801a8cc000a0a2f480006c682a400360800989027570812e0812e6b00026c8064049b9c004420e9fc00a693e8080012080065508547c80260811525002378803402bb0000bc08001bb2de6c88384188f80000408073df0013688006080021d042144800c08082cf00a73480300801aab001914801e0809a0f0064c8803e2e609c000a080bc23005e68804e08004d5005a3c802a250398009c080074bb5e300826608089db00028481320498b002080801e4904e6c080e68fccec00180800d690c5e1c80160e07d800060803c1f000dd48080080c02f00245c800c08079cf0002e480fa2f5f80006c27d8a8012804da98001008000bf3c9678c044080095f68bf7080160816a890024cc800c1e28bc0056081fa5f0004408016a3a214002c03c16400a8085f2400dc,
  0x80020b749c6080581d77b001e627afbc007e0800fa112ed188194083800014e52983c000607d178000e0301dc0010084454b00006c800208010af012818802a028124006a08026cb0018f082180801c9902a7c080d0080c0d3001020802608000bf12c154800408d37710000248054190fec004208000610523e080aa26840c003c96d3640010080230b0079a4804e0806a7b001c3880720442ec00440801f9700664480300f854c0054080ba290004fc8402a60b2000ea142a8402c4020c740046080055703e238800c080009504e3608102080840500756c801410039c00303f88b4002a177dc0013e03ca4c007c70f5cc002a0803e77010398807801a02800060801a2107de74801e021840001e080434f0056f480141bdd840040446124000608006df00dc5080141d7ab800280800f530026e8803c080002b08006d30a9ce10090,
  0x996ec002a01bcb8001c3609c0003e0af9dc001c0805d1901f9148078080d3c90015548002080135d014fd8801e080b4c7007894800a424608001a03bb1c0046a0d238008406ea000002200b9400820809527001b18809608373eb00018c80121c67b800a81d59c8002c08001a5080022307820100c408010c907ccc8800c6df56000620800161011c848034087de2500003c81e2057d1000b4021928031e0cebe4003c24a8ec0046080004f08002a11b7e49003c08009a9043710801e16d7e400864819e8007c08e634500003080d208007db01dc4c80240800869002ff4817025f75400300832b9300053c80960805bf300863880040802441005c1080120800161020a84805c08000c70364c4802e08135530005288030d955b8003c0801e3d02e1a082a0080001d080003d08f8e100801d8ae00024024f380018080008308000b5c11dc9000a060b7c000c080266500120c800e,
  0x25b38000408000df0a9bc080020802e1f01493c802e0826c8f0001e0802008000f1019ea08024080792b00042880223c0e7c00600800b2d0059648024081b0050002c480120800e9b0c6e888002080224f09ff1c800a0209100036080146b0042fc80720a6b0000661cbb7c0092452b3000340801d3902fbf8802a6bbc4400120389d000ba0a62cc00025bc3b80094080fb3f000450813808050a1000d20851608005ab00f51c80120ea51000de0800b3f002c648002080085364dab0808808000071fa400c15c0802d9d0005b8812e0941240022080250103f4c8801a080079d52b0ac8012170f30000c08875b1000028804e08040310011ec800605a53000060800cbb001c0c80220b5d400104ac77c800060809287002d8c802a0fdfd8006a02cd54003601a3e80002080b893002734803008021f50717ac826405c36c02b208023f300fba882400800d8101a608801e,
  0x801273006e5c81bc080af4016e53a9b000400800599cbb5f080ba080023901362c8006080092f01a19080b408015b512dc088018080047f008118803e0463fc000a891228003c080ed5b0000f0800c1404a8003e08003f50cda6c800a17935800600a16580048080057705a738801e0824ba70001d48008042f2c0012080357b067918800408371870000c080060801df90009fc805a08000a7b16600808427a5d801e208005510598cc802e08ef34b000018802419b8d000300ec3d0001208000710f468c801e15d4700066081362700105c8038086bd130000bc801608004eb09b4d8801e01ae8c002a137778002a080024b00912c806ea2a8e800420ca1fc0046d1daf800620808b5d007514800a24bf4000184e4d70002a240c54004a08001cdcccde8800c080015d01dab0802a5830dc005214c958008c0804ad5000e8084c80807393002c908294,
  0x80374501fba0809ad533e4000c0801e010034d4801a17b7e000040800f310212b88008081352f000fe8805813ee58003008066470079388018055008019a12f7e4005806cf0c02d805ad3c018c080b107000b0c800a7dfd780030080254f0a87f8804808020ed01615880320802e5700379c8006231748001c088cf350000308054059238006e43521402500866bf3000024809008003131b72e48056269000004c9b6dd80062080015d04d9d480460800b2901afe880381237a8000a080169313c6a4801208000fb0189308080a163f0001c080100300a1888018080654b0086b8807e4ccd3400b408002f908399480020800bb90071208096080a693007db4803608009710571d8809a0801c55000e7c80248a194400aa0800623037b9882b228b97400545abf3c000a0801843028728807a080058100eb64809476dc940006092dfa5000030807e0b1bac01e8,
  0x3553200006d5381c007e0836b71000408801a5c21140046080022d006c48801ea79d24006c0800611123cb48020059ac40046080a11b000d98806e08212b300008c8004081fe8500054c817a23be600084233388001487f110007e1c1ccc00ac0800c250034ec80a803591c007a0690f802e23d0dec0274080038f64854c802c0807dbf00821c8024091357b000044800a294dc8000c08012d133a0e0803e0845d6100010c800a0e4a50006008001e700c390804a01bd4c0030080058f02a0bc80120800bb70063f880220b1f5400300a206c00360b9c8803920901ccb00001c81920802077001720801c08013870654a8804808049d3000ac8802a20717400320800101064720801c0bb0f8003c080eb85005eb080180840c000420800089043bfc804e2fe7a0009208023e30054f480900804ee90010dc80ea14b11802bc01c7100038,
  0x296448001206548400800800b8d001aa482bc042a2c016a0ab402900000882760800517929e3481ae0bdde0001ebf69dc0012080001f08000ef41d841000eb01c6400180801b230174a4805208002ab8a3810806601fd640008080135d00b464803a080015b13e000804a7a89dc00244e6b44000a0806d0002a08004c100c3b4803c08001a300d14c808408044bd0010748032080758b00429880240276b000a00800fbb01377080c00800e8f04f0b0804e042d5c01f43b41dc0216080059f687e2080282efa1005160800ffb05601c801496e5b400040838893000144805407788c009208004e1012c38802a0d64d4001e08006ad058408801e5e009c0012ab2f0800ca080005302dfb480a208363250007208008635150000a0801fbb01980c803c080013950d87c8002080532300d4c0803a0800347164a54805a08000df066fa88066846ce4003008001a5018f9c8066,
  0x58628008a123a9c00342b3524000e08057a90066408010114c60000e0810bf500016c801808020ef000c4c804e080222500aa78801e87d8a400b4080332b006694800a05208000488d6db0001208017cb0022ec802a0800175012b588092213ba4007208009a90391f0804205cf140040037ddc004e080046300ad7080b48102b800120800f59097344800208035dd000640801805f330040c645708008c080092b3ba1a083d6080552b0008dc80f0080026b08002ab01e7a500a83629dc002008581630000348012082a0bb0000a0803a0808a6d0001ec800608153e5001320802606bdd4002808051df00f69c804e04aad8000e08001190b4824802e0800071060db0803e080112d02edd4808808006c50046bc802a0839ce30000f0800e024154003601e218001e08205390000f480060806e3b0022c08060080154107c6008138239810012c1912a8005a080b68300637c8016,
  0x8027950f444c801408000350c224c801c08015b500195c802a0855ef700003080360810b95000174801e080343702a7988024080008b08003a90976e1006008004690ca62080140800607c3bba88016080a231004f2c801e073950005a09345c002003213400b80800df300117c81800bcde400d4058d9c004c1f8e34008a213ac800960807589000bac807a1197e80018080028300d9e88024080037355af0080a8388070036008029e9010b7081de15e8d401b01531bc002602e1f8002a01988c0076080008902f058800c081d7eb0008d080b0082d65b000350800628fb8c01200802afb00098c801208000532d33e08012080134905965c800a01e108000cc6c0f0003221055c0030624f64009a080011907d86880e408036110103b080decc91bc00fc080090509e0dc8402080008308001a504f309000208004fd004b748024031e1c001e47d070005408048cd003a588048,
  0x2116c0076080130d00529880141f5f20001c040f38002c04a6300030115ed00034094c380060215868000e080157d007f0c8046083990b00012080a8080020b8866b08066025a4c0056080b9d10005c8802a0830ef500037c801e2839880058045c18004e08029470009fc800e0439a0001e08004a300e56480a6c073c8002a08007130023dc81260800cbb5dd00880aec778bc007a08033d304067880700800c41005388806e0807e55012c4480c61711a000460801253001b6c804e01a2080036129c54001408c23d10000748052080134300ea0082c0080033b10408080160800db703d02c8002056c9000460800e7d02f3c4801202c6a0003e51060400f6080085f01b8a88078080083f37893881ec08004fd02107082dc08a0e2f00005880d843f3e8000408002b3016b008048082569f000570800e08f21c00220b57100050194d700016,
  0x46c3400220807b3b00c660801e0804a45006174801a027df0003627c8fc0024080813b009724801605631000021ceb440028afb3540048080033d007524804a0803e1d0058a880b408002bd1d10d0810008002230075f0835689e81c00420800c1100cc40802808000710610b0809c64aa78001e08002bd2a26dc802a137e680002085529b00004480580a886400ba0802f75001500835c0ac67fb00000881aa04e6940006020cd8001607b15c0020080258d0009948078080881f00248c803a080f637000fd880147ce3d0007008e89690000308030083a52300057080620802d4d002b84809a049308001e9d0fa4001208003ad02d1f880260800e35001aa4803c03b36c001c08005810133d48018080044f0800493005bbd00aa04a558000a080e507002d848030080077323f49c812e080010f08001751455b901ea080015d07d6dc80200d8db4003c08e679d00003485500808e010004d48014,
  0x800cb503b7848044055ed4001208023c50169188004080e323000210800809021c7000020800641ed5c000619b1480064080024b04d4c080320802a01000b3c801e082190b0000e0807e08024df026cb480361e80780012b617cc001608088f3001fc8809605630402d60807b77003930832c0a4aabf000008804c5b9ce0002c08001070564b880102057e800b408163330000c08024081228d000e288038080009d41a398801608035b703450c80200b0984006c0800d2d1484148132080771d00f520800c02e2e80058bef218000608014712b5eac80a40831a3b0000a480101989b4006808005d5015a8480342defc400620801499155c3881bc08303a300013082e00441900048080008b1ff860806e0280dc004ec13a38001011ecc8000e100f6c00660800049080011b03412100160810585000264800c019e8400620805e2d004208801608002b3077eec809c0800ab520196c8008,
  0x4cbd8009c077f4000ba0800f4f0023348290080062f0055b480dc081dd230004ec800e0d93b800420800e5d0125848016080025f05f5f8800208017b90250ac80240d1024001ccef2bc001a0b1d70001009aa10002c080107b003a28801e022e1400a8080026506b9d48184080457f015054833c01be640018080b2bd00141c800608080210006f08014080669b010ef88016083040f00012c800c08027190072b4812810c02400b4080f7690001b481b0080031300de9480480faffc001e0ee1e0001008110e100174080ba081b7cd00017480240c1d040116080527300a14880b4035210006408243f7000228801a02c4a4000a093f6000086a6f70000aa744a400260540100058557f4000504b63a0005e85bfe4024c08003cb449724822e5454300024025ab800920801ec507504481d80667a400e408000590816b48054,
  0x80d8d7000f4880a8080a6030007f885002003c8005408000b508001250496c10012080359900352c800c080e6d50004848028092902300000c80382a7dbc00340801f0d0753fc801408011d704dc0c801c16f29c002608097f70011f0802808d1449000060808ca979f8008220c64c000201c84000280892b001d6081c4bd000e2482080801e07036c54804808001c100bea480380a92ec001e049f1800720839c890003bc80460800425116418810a0800a970022fc80400800449022b9c803e4328780054043e70030c06aca8000481c2d00006081436f000c8480ae080539f02af4880440808dd30071c080d2082947700008c80220800419042fd8801208086a50035dc804808000ef08001e701f59d0056080010f02f8288064283a7001680800d213355e080020805125000524801e08700b1000020801e0800bf500f7548406080134f035238805c080051b2b8b2080061764ac00723d90100010579630000c,
  0xb54ec00e20800cc7004a28800c02da50000c407f58009e0b406400700800acf07cf44839e08050d5015fa080ac0366780026080a3510004cc801808091c90001e4801e080061f0054708052029664009c0b14a400f20a16bed00001082a00800035080040f12821100e208006110030fc80360679e000060821ac70000b48008080058100da4480340800551c9992480120816235000fa88002080012508002a502d3d5007608017b9000d38803c4228b0000e080804700fd6480460800565003a38809e45b21c00c00824bfb0009d480661bffa000ba08da0ff0000648472cf490800481317a800440800035080530802297c164000c5e6ac400da08051f700c5e0801c037ed800484e9d3800020801087015cbc804604ebe8002608e8b3d000044803012c6a4002a0e4a88005274f42402880cc504001a08002c5050120800c0801a23001bf88018084eea10003c880d0,
  0x271440038704c8400227123c80042747e94005a0b1f3000624f4ce4009a080247f0053b8800605934c001e0805d950004508060028e90005a062484005404e72c000602afd800241f6800003e08135af00073c800a1b31b000060800ef900bf1c80b402dc3c000e0800053075a60c15a08006fdcff32480243a27d4004e08018b9000b2880300800a6103df68804e1fc53c004a07ed28002a3228a4001e0801e170c0cf8804207ff1c000a08106eb003cf080e0080d855001670802e0800841004fec8446080943f000d1880181167b8004c3622e000240800c9d0031388020080949f0001a8802802026800ba48723c0192246f30008a0d5e04002c0806f790002cc808a080007f08002ab072fb1003006b41000a20803d9100060480b4080083f106724802a080163d004850803008659f30000508018080004708000e97882c1008a,
  0x111d00001e068c14002a2b723000120802a2504d36c802a08a40ed0000c8801c5f16c0005c164068008e6d79940008da67f40118aaa1a400d408001fd4c0ccc8034bd98ac007405c83c00180805921000c2c8004080052f15a1dc801a03fc08016c0597f0002008b6e25000050849008461510000908068478540002a080088301a204813c0802141008cdc801808001df836874800e080605300e708804c0804f8700edf0804a08cddf900005c802e0803b1b0008a08086080336b0045ac8004080481d001f4480ce08002879b34708022080094d00d1dc800604e8a0003c0800a130030788074080059905c540801809884c5000010801e080b8af001924804021b24400080542a40084080203301720c81b00800871ad5edc810e08083d70001c0817a08005b300334c806c08029a70812cc807805dbec03cc58e58400160690c0005a20799c00300803a13007a048048,
  0x4eac00004080008b08001151cad79001444f3f0005408048550030888052100006d0adf34801e08009491a407880a808071db00c1f880980800f670011f880a8082c2870000588372080044f27dea480c68e20980124082cfd100078080bc0ca6d800346d8c60000c08001bb009a08800c080011b080028d03c27100269bcffc01cc08054df008484802a0b512800621c975400a8089a1830000dc80047fed2c007ea1a720006c040bd80020080035b2b4468806c08005b30170b08016080082707f65c804408000a73444ec808208004250e1948808405037002280808dd90125a08264080188f0d4028802c0801f75006a008048080711500055080480829e130002e0808a080002b080005357b05d00164ce360006e0915bc00060802f4d0263a8806a4267a40026c106b800302fdc08002a0800d3f0147ec80e80801c1300836480ae1cbeb802d601b4d4001e08003133dc4108062024a840006,
  0x1c56d8005a0828171000654800c08055670123fc801a0e8c7800340806073001c208012d015bc0020080bce10001f480281daeac00360811b2100048080500dfd20004c6dd148005c080229d0356908498292ae0005229f8ec003208057b500219880220802b4f0006b4800607c6c800a8080035bb417588020056a68000a05efec0264080d93300066c81ec0800a6346e054800608001b115ec58802607dfec001e028ed0000c080351d01f388800a0807c49005eec800808004bd02381c8016ab5b0800c808005f301cb88802a080334700a8ec8030080159707cc04804e0809215000d788010044bf80050079f28014e08068c5000ad4835402f5bc002c047944004208cbb800302a6e48002e08001bb0800593008ab50008080470f0005cc800a6fd518002a082c1400500809e950036dc802e5e8828001e08018d10013ec8062080017b0a4198800c,
  0x80e275000478803c6e9620000408adee10000a880fc0800d87005160803602ace4055e0801b3700202880ba281b74016e080240502284881340e7500004c0800a9f00274880021000025080003b062445001208e094b0000408016081093300021c80b4271e9c001e062250001e08129070001a48018081394f002f7c8042080044f011580803201b724002808000e30800199017ebd008608000d301214080060800ac1bb349c803601e968003008039e504ac3880160bc694008c08130ff001d8480ae080055d326578801608510e900003c80020a3498002a01cff400300bbb56b00000480246828f400900800d0f006f9485dc1b7cac01e605cb58004608003df00a854801e08c11e9000030818c073bd800620806689008fec80060313880052080002f080025f26622d00180c21e40012039870003c01d148001e080834d00087c803c661f14000838683c003a1274a0000c,
  0x657780038cb20b8002408017bf007910806a1b392400621696b8001008006415ea2c8808063302800240800dc7003b30805e0816d750019748006080226706d458802408002dd61d2e080060ae45c0002080365300a33080280801693004140802008005650f4a008042c73a6c00a2081666d00068880280d729800320ca0c400483c97ac013e0a9de7b000008844e022854000608994550000f0801419abb8004008005ab1a8f08803608000e9027bac800e431ba000245c2e2800c40801093018ed08032b8e3bc004612a920003c080009515c3488050080166d0414b8823408007c90093a0802a0800065029324803404e09c0006080079d87385880cc080032900c000800608060bb00177c802c080098f008bf4801c186e4c0036084c98b0000d880600800cf10750a880620812eed00043c8042084bf4700025080600800b2d013b50803008032ad000bf0802808084130049808014,
  0x80052f5f33f4805008019a30019b4800a0830aa9000258801208051490110048054471a1400300800c5f01bc24806e2341f0000a0801e13000b7c80620801d87002c68803c0886203000040800a7172ac00506ddda4000a08016db001b78808601e31c000636e4a0004010a460000604623c001804de44008a08000c104be10848c076488039208000b3018aac8078080201d000c5c8022080cf3b0008a0801403f448004605cf4c00149275b4007e08121210007b8802408011272f9800802e08004eb034f4480620808e01013220800425ce78003008006fb44fc288020165208004e080006108000c7029d75009a08000b5103ae880420800e711f59b4803c0802e03076f5c804e080bd1d000330800e31280c000c0803eef004084803a0800c6d00f2b88026080037300580c805a0800d0303ad18802a55dbfc00ba080ca8d002d208070080320900168083600801a4d0192c0829c0689080190,
  0x80035902751480720524f000061c203400601693c4002a0805e130020b0809c466868000624bd2c02ca0800d4f06f75882c8082e723000618800c080004906f510805a499b24012208002e7031cd8814a082914d000184812a0801cb505901080c0020a9000200802c170011f0801004da30000c982278003e8b634c000401e9cc005a6414c0001801a9100002080015103530c8004641a9c001841558400d418a88c002e08017c90098d0803ea4d0c4005a6f632001aa0bf0bc0018057c8c00960a5b9a7000010801008000b5080010f028531008c0806f3d0007288028057978007806cb28000608011d101800c80600800241080025900bcad004a0800239199898800a14e80c003c095dc7f00000c80ea14f2380096080048111118c810408562f30000d481ec0802e7f0008d480d60a1e8000b00804e3700fe6081740802f8300fd788076,
  0xe0910000810000131421c080301ff8a000f60800191021e9c85880d8ff40040082250d0002048072080020b03a800804a03d604001608040b1001740801804b5d0002a12e79c002a11fb68000c080035b0049b08018aadc60004208000b3023d548006080439300cf30800c080075559bd58801408008ef0f09d08084062198002408006078a3400800a4b0e4c007a02d688001e08001c103067c8006080045d165d10804c08001fd0a85888014080d03d0014b0818a081799b00057c821c0801163008acc807e0802e6f0025688312080327b002634812e08031a9000728803cd1ee100124038e68005608c71c002a03a02800280800107080016103df09001e0aeaa40026259310001c080ae8b002268802c08000610cc40080060e7484005e0759780080085079d0002f8800a080820700030c8002598360000a05133c000608000e508001cf098a01000208027e303d84c8054,
  0x80010108003b9028b0900040800d5532c070825808002ef028d4080c80806fcb00553080ac0802429008bf8803808a34c300002881080800265007628804008014d500196880324bc914000a0800eef0deae0800c2876e800020801cb5007cdc80421975c003ea08011a1000d34804e0f7c30005e04a3c400740803c65001cc4803401b4a4001e0ac1e8000c2621d00020080025f425f308028042120014a080330708b56c813e089e91b000030818c01ab6801ee1bec2400120718b8003c171ec000400735c000440800fbb0063b8801e0806ac9001114800c1e7304004c083c08b00038481bc08021f504b4148014080095f00e744802408d7b5d000064808a080044902381081f003d35000c2080008308001250854b5000c08028f70028648070080016f065cf48030082550100012c803ea8c1e8006a0826ec7000d8c80fe080bacb0011988016080060727d71c801aa4aa88011a080094d0861d48172,
  0xa812c002c080f91d0003bc801008027370025a4801808055b1010ee480981d5984000a08000fb08007cf0193210008908f90008e30000038ffd5480a803dc8c016408a48400300804d5900665c86c0080156503189480be0800dd50030c080302f1420000604808400861e44780016080003d154cbc801e33dce000147f8c58005809a4ef900001880180e1048008a0800b8d048e04802c0807957007084807208000ad49eb6880460837cab00039c8036084edb5000030804804a280007e0801a870032dc802c047b4c007e080e0e300019080d6080285b0238748122080004f04f6c080400809043005ac081a0026080001883747000960800d69002c44805408496930000ec80d003195c0120041e1400e699c8b00216080320900097c8052163e000102080464302852480420260b8002402b710000e02147c00460803fbf0012d8801a080037770294480ae,
  0x2e74c00180bea4c00060250c8004e080455300036c806e0803ec5008aa080780278900016081f26d0000cc8014690c6402200962b1b000024803c15cd14010a0813a81002290817808008f9b1de60802a080013342c384803e08001cd0537d0809c073ca8010e04c5f4011a070088007e08026ef029bb4831202396800069bddcc005e0807735003f6080120801dc501b7d4801a2f0ac80048097020d000028802808000c70e5a8880800800151012568802e0800c31189dec800608017e1055c80800808019ab0020f08004080010d01a9e8804801d6e8007808048f700037880500800aab0054f880ee02a29403f83cbdf400180801e4901390480ba025108002a080259f005fb4800a0fcf300054080078d025de8800602a684001e08002dd008e80806c3871f800020710d4001c01aa6c001e0540f0005a0805e0d007e6c807408006df0095148064,
  0x966240000c02c9e8002a2008ec004e15e9880120080013d0287b8819a0834f450001648010085e3c0060080025908008c300648d001e03cac8000809298c9000038800a08024cd00cccc8038ce08dc0018485e340066080015105b568801e08006790b16ac800408029e301697480366f7e4800600680b8006e482284041438ff8c0352080010707770080200826e6900014080761f4f9400021206b0001e87fe9c000a174a80002c08022391164b880a0080071f55f6c880380800e350d7fc8800c0818ccd0001608088030b70005c0b09c80058a2784800540800b5d00edc0803e076cc4000a08006852b2450803099add0008003a570000a64ba2c00180615b4000e25b970001008000a308002ab04fd11007402046800fa1cda5401885fc3d400280801813019c748084083733300009c803801f61c0004,
  0x800241039c44800a08027730021f080140802c39000718802e0ba1d40024080a5d9000744806c08008f900a0d482480803ab700534481ba5b73e80402227f7c013a2fd890005e0800125019be48032080204d1609d0805a83ac4c000a0802b27002bc8802c0800a6f0026f080060ef1ac00b4085b74b00003480100808b21004aac803011a83400240802ab9000624803808043ed0025fc802e095bc800320a91b4006c0801ad50a3f94803c132efc005a08018d70052a08034084fa0f000078809804f3b800a808008150098f881cc08005090d386080260800371a8b21c80723a7ad000126991dc005208057d300085880382d18b806cc080011b08002a505c36100060807f8d0014a480041b837c00243320640012390060003e07e5ec00048905d4002008ef94001e0204e0000a5295cc0014083e3710002e4806c590e04000608000bf0281c08040,
  0x89248011409bf50009a08002cf00c39c80124e9e8800060314dc000608000e901d22080080a2724f00001080420800fe90438d480100800c9504d49c80427e1c38001e08002690800355024f550036080007f05c88080140812a8022608550630002c4804e08051790036908038023900018a2ea4e4017412e3940036080015b12be38806808008db0155a8800cd7c5f0004020a8d00462080001f073cbc80020aa108003a081c3ed000564801203351000e0ad26d0003c0801337001da8800642961c000c08040a3005294805813020c005c0802ff9009c2c80480801de1000bec8058080250100567c80de6f44d0003202bfcc0082080002f0800067157c09002a08255a900078c804a080007f02114080288122b0001a11cf84001c082e20b0000fc803e08058b5000c3880360b18d400400d98540014080020946dce4808a113d20002a0329d40024,
  0x8010b11c60fc80240807027012974806a01c458001e019d34004eb5ce90001e0801c990b6f7c80780802ec308c5a480203ea0bc01ec080038f00525480580801d7b0007bc800804376c00700dd61c003608007090f9cc0817c08005ad0829b880f0080fe0300015880121a4b9c002e7e7a28003c08120830003f0800c08518c500025880a87bcb880006080150500105c801a080026b02b9a8813008009356d98788012172404008cba68d400520800af3001998805a0a83fc00240800e8701f11c801408179ed00015480460800c5b06fe2880080808ab5001bc88534080016f0416e080be08002a10079a4805c0802113001b3480281814f400240802ed30a151480420800bcfaa277080300800293022950807e05c754001e08006df03c408800c08135e50032a0803e6eefe4000a0803119004ad0807e0402b4002041710c001e080079d0075f880220802ac500108c80da0805dd30011208174,
  0x8023c506fda48146080c9df00341883b80804f0901bfa8803008006c503b02880d208974fb0000cc8074227024000a0800e71004d88806e080c9b5008d348154080254f0016d4802408045ad00ab54805c080de9d0062b4804605029800327624b40084082c3dd0000ac800a08001b1057438800e09041c002e08029f3031bc080080804be900a0908076081a05f000564814a080199902d87080d444267800606390f80018077f98007617f28c000208003f5062df8802a0cbdbc004c0815c400143e5274003c080015d0157ac80ac080289f00108c801401a12c004818e6a405087eaaac006208a2697000028803a6244d4004a1351d0003a38fd9c001e109c8000120aa6dc00180623640066100003520082080320801aa706fa24801203b048006001cce800480922f17000028800c080135704c7b0801c080016101e8e8841008001010800119017909008a,
  0x80181300121880562facc40070080480b035d6c8060081fe3b0001d482a83b5774001608000715943908054081de150009188012029de4006e0386c802a40829a6b0000c0819208000ef00f7bc800e0fc380001008000a708000c1317221000e03cb14004201edc0003c1556a8008e08790cd000144803008013570013ec80320800209017f98807c0800de719c1d0804a0801c2d00de0480ae1abe80002448ff38007008010fd0b0478800e4dba14003c13ccf4007608002bd02e09880240800b3f22185083ea08000df08002330e55250068081e3470012dc803a0804c4b00076880020800cb5001b04801049a03400c008037f70012e480561d469800b408030df01f4c0837003fc6000f0032400003e0803607005834800c080980500209c80160800a6f018fc080120800095173fdc802a0800e3509aea880560809cfd00ab7c80286bccf4000e2e07300012082090f000d5480240803167006eec8040,
  0xeffe8003e2b33c4003a08005f35fafd8803e080055d06a7fc80160819f150001508030080eaf50002d0801808002c5009180800e086889100002c80180805dad0003c4802a08000971e75a0802808078830007508006b8bdd4000e2442b8001c08002f9004c5080420b94540054044cac031e1e7d280014080215f00226080300ec140006601e974000c4e5974002a21a7d8004008022a3000eb880960800f5300183c814c0801369005b04801e08084e30007a884860c2734003408013d5027f2480141333b40012081251d001fd8800a1dfd9c004a3feea000460833a2d00009c80028101d000100237300086080134f009044805e0956e17000018802a01bb340012080046300a6b08002080187700fe9c80dc01e5dc002c045f04000a03ac38022a028b14002a0307a000160db33c005a1000025a36680806209a39b30000148022,
  0x82313500011480240801ef70265a4808c08000a708000b30302a5000c02d8d400360a6d30007c59eed8000c08003fd011d00802c5fd1580006810d6c0064024144001402a88c00a80c131c002e05d600010404917800820800ddb055e84818008e9ec00b0080161b0a7e248004238974005c08031730018c4802a080254f000f8080700803daf002fa081f8052f50004a160aec000c03728c00180db82c005a0a86e001ec023258021c14cad000cc0801039000f98801208008ef004aa480ac3d2294001208010c9008d7880060800b11115a04804808ae44f00003c8020080110b0384ac801608055000067d751c00b6080018501449881ba08002ef042b048134618b740156080244d000a9080d6080016128d544801808001c96ec22c807e07cb1800200e98b80052304c2c012e3f40b8034648db6c0042,
  0x80406d03e094801e0bc700003c0adfe800140801d870bbc6080360bfa4c001c4946640048080071fb9ccdc80720817b5d00145880d2080103f0433ec8020080493700062c81120804253001d408420080003d08001a50d7a0102ba087342f0000a4801e2be19000340802737019398804418136000240803d370199a880225988fc002038e6cc001608000a3adc3288008096ff2700002880c0080047f0110c8802a44455c005e080151100556880cc02ebf001ac080348100372880480801319202e5880100801837004878800202623c005a0819e7700037080041f2ca8004208016bd005dfc80200800851003bd4801008015f70b08bc800e17f84800100b60280006080043f25530c818e080021d20dce08190082bae90006008230080892d000260806408019ed002298805c6f9f2000a6080992900029480c651e44800c008009590082c8838c4d785000060526dc002408008c302092c8034,
  0x4ac8f80024cead50001401b99800060382ac017a762ad80034226140000e4567cc00be080dff3003288850434bae001e02116e000de080df01000924815cd24f5c0014582f440004081ac470017948024968c94000e08010250023a88030080224b002968800a08002dd11b41c801e0805ea500322880081904f8000c080fa51004880801819f790004623befc0024080011908001c903b935003e085d5150001008012080add100026c809a0818ed50004f8804202439c003e330508009c32db9001c215cd1c027004a774010e02a4d00198167ec0003c0ab4280102081badb0008cc8048080008b22fb1480221569f0001a080097700440c801e3f520000ae0806c2b0002fc802408009a3001c8480160823cab000150808a080010104b744802a3ce77800020b789c006008401c001c77010c0048,
  0x8013870152ac804a080062f0286a0816e3839840048391bac01f2100002f0d45d0803a081ce890015fc80067c587000120800137019d048056164380002a0800d2b00b194801c0412d400060800829032fe8807e080187f01593c805c08001b108001bb084eed048a11886000120441540044053174007008003fd00c924808cc7da04011e184bc0000e021cc4001c133404004a04ddb8001008027950a6ab880a8c24768000c06a95000081d2fc00034080008308000972b7d49000c08018d900234082d2080383505309c80360804bdf000430800a037a34003c080033d01e6e480140803d21000b8c80880808a79006e4c80c208053450004b883402a5418029c0806a37006c508090080230904a350800a0247740006080336b0849f080240800ad90071b8801403488000240800c41003cc8804005bea80012a2de0c00080439f4001e080029300b0188058,
  0x8005cf0a51b0803e080cf5f0002ec803008272400240800d7901ae048082081eee300013880380800a130142b8802808016751c8df880bc080024b02f2f080a208004bd015214818608003fb003e60835a08021fb004e9480100d60bc000c08000e302493c8048080392900363c80a8463d7c002a548f4000060801e6d00fe94805c698d0401200c30ec03ac080090507ef6c801408008ef005eb4803408001af3f7e9c80aa84b2000018065b10004608000490803c4805a0801f7b009db0802408065ff001068803e0b489c0016081cc1b0007e080300800d21058a408038214550004c080055d11863880300800049042708800808cbf7b000028800c0807603001fd0802e08000b50bebe4802a055500003008086870010208032093772b00001c813608f15a7000030842808435e50000808028191b500020ab74b0000608020e700a1a4802208b16ad00006080123f18fc0062080055100ae888034038fd0004e,
  0x293854002a080263b0007d8807c067b00002c06ef680012080834d001b1c80540d133c050408021a106f614817494c21c0016080363b004d4080060617f40002080ae6b000190801c08bed8008657347c00820801993021528803c0235b0002a080046900cbc480500913c4004c4ca70c008a0801ce11cb4b0805a107cc4005408deb2d000024807808000e303c114803c0800593434a6c8008080391d0030d48076032df0000e0802273053fa48030084e7bd000154801c080348100840c804808006495152d4803002a69c0084080341900092480020825063000920804e22342c00fa0ad430008a024e7c0018086a249000204800c0df4dc00aa08010f3002aa0813204147400b809fbddb00000c81c20800ab5057a68804a0801efd03551c81420824de50000f0801e04ebc4000803f71c000a0800c2f0337b0803808106010008e0819e0802149002d74818a,
  0x7ceba0006808032f9000a30806c15b0f800360800bc3006c44809c080032b0aa2e4850e08216050012d880080328b8001c080116f194d30800e02b324001c01cefc009209bc7800460669fc003c080732b00471c8032080c3710014b080220800d855c6d8480020804369000ae8802808aef95000018804e14cfdc005c042cf40012414f40002408049df0046b8805422fc7000820806ac100303c8044bb1fd403ca0807f1900861081ec0b668800620806ff100053c80b86379bc02fc08002650680cc8018080184d002704802435acd40054080026b04995480480807aa50006c4802e01b4e000300803b2100ffc0801e08b955b000024803808007c301e56c804c0817d2f0014dc800202354800600416380064205590004808001bb04f92080720804c57005bec806e04e260000402428800ae18f1740012080023305c148816a08002c5010d84803c,
  0x8005d500391480940801acf017034810e4f1d48003e080233301eb148010080605f0047948002080026b07a5a8802a0a6c3c001c0800445dc06a4800c0803ae10011f480f6083bf95000408842614b5cc002c08013eb002944806406852c02e41e106c00282bbd14002c05d49c00220c9d08003802bdc8000c4617200004a0bdf8000e493094000c01fff4010c09e768100000c80c808006f7002b4c800467d274005024b9ec02bc080048b52260c810a0800d13062c18802e4a6bec001a08017c9000d48801603dc2c00600d2414000e0803085000e30801c0804c15000e88800c0800bcf5e0260800c629d48001801bdf800a208f19df00003c8002080052f0469f080160801a2309c3fc802c08374030003c48090094d8400460801139066960803c0887b8000803f688015c087930f000160807c080098502c6b8819808002a5060888806c,
  0x47a3400040b50bc00440e6bf4000a0805c0f01e618807210bc8400d808005d50f0bf4827e2dede802280800e9502924881e408a510002c2e15d800460800d8754fbac8014040eec0004080071f02df848026080025f752830802a0d713400889497ac000c08002830335f4813a080055d406540801c080047f0103088038d9de18000a0c8e5c001a0f47b0005e04935c001845d2cc001a0801549027f708046080080f135edc802a202fb000500800af300c2b080dc0422e8005008ff283000028801607a73c0066080048b08008c3003d21001e8ed13c000e08024cd0019b8800619c12c01a249558801fa081705300013c80826b6c4001a608054b301d86c82d43c8d9c00fe02d590001e01a7dc0016080079d74f298806e0806a2b004a9c8012052d6800183d5db8001008166bd000d08800ca1bf800002,
  0x801d230121248016031578001e03ff3c009c0c1614001a05f2700036080193108fd5c81180803a13022794807a080016f00a000808e0cb31c00aa0800e5d35f450808e2efecc0024080041900de6c80120800823002808806e0801b37004e7c801608000a301b300806c10fb780024ae88e00012052e9c003c080114500114c80d80800329b62d04812e0b54c8001e080079f1b448c807801ce1c00040234fc004208000291e2580814c2bef2803ca1c2354005a042a2000500800407017800809c090f580016207894005a080061f0038b88008036328006602fa440054233054002e08004cf080052900afc9004e59bfa4000608382000f80800137168fb0802408001bb043c4880dc0ac470004a0803cf701abcc80e433967c00820800565006630801e08014b7024d74807a080c9e30087e0801c03b088001e704acc0008,
  0x8009ef0f3bac8084080244100438c86020f17380168041738001220982400040800bb9008c34809008024c50024248056071fe00022080075702a654800c080257303b6dc8054080098f00e6348042080037330bf888030080001f209da8801e0800f59000f9c800608002ef085bf0806008053b900fe108008afee60005e0801d9f0250ec801a7fea30014408002590148588034087209d0000c08074080078b52db18803408004c700c450802601f7fc0012080050300ba80801808000170a16f08082080bfad0007ec801e1d6f700012089b75b00003c8032034b9800700b7fa8001e178a34002408005770603fc805435d354002408c5ccf00005480060801f0f000ee8810e3ae00c021cac40c4000608006fd07357880a412fc80025ec75a9c0180088d9a100007482340debcc00220951c1900001880120804c1b0044ac804e3ecf58004a3c3ff4000a08aab00026,
  0x80079d006f608062391804000a23e038006c080796900711080541a7be8016e082202d0009fc8036631b0000420820c7100132c8032080006d037cb88042080a0e5005674801806fa3c001808003f10473548066c79c8800280801f0100991880420c69e400180806e450010ec804e22e0d8008c04e59000e2080553d021c84811c05bb140244110b4403800800d5500ab4c800c0800c731d46ec801c03c8f40014069ddc000c156a9400165462100012080002b08000590b20d5009608011470299a080544d5428001e0382bc001e475b00004a08ec0400062f926000b80800a9f9434708014416a98002a118564001812b554003a0304b000483edcc000c80811da7000250801815e080006a08280ab00063c801267e2e8004802c8c80018081b0e500055880240803afd00948080260801c2b005cb480a0,
  0x85c2a4000a24a4b8000c08000a3015f90802a05186400300800a5700210c8012209d7800980800095080009d2a6cc90004080766900174080900804fa90016208014620e1800d62c4edc0276081bec30004208290080074b3553c08034abad88002c0806ebf0004008010049020004a0441940046033fc0000821f0d000be08001b704aebc80b62c7ff800be070a64012c08037a3028f5c815c07565400300807243000ce4802608048a10020f0800650fa040006037e880030082059300150880340800f4d025cb0800e05ac1400040800acf00921c804a1e85180096080094d03ee648448084274b00024c80200817ae9000c44806c08096c1000d3c807008002b30263f4801e9e6da800480807e01006a0880560c885400780252ac02400800c410615dc8108039b7400360dfea0000c020ea8001018c10800540207000030,
  0x27edc003e0801edd000970805808001af00cc00863e080072700391c8004248e4400260800d812c32d0801c03289800440bddf00024740bb800100a0578002601993400347646340012080032978d770804a080250710ee14804c08052b10002ac80240800083080008b028a1d00a8a0e99c004208021e9015be880860802f450134b4804208002c507e78880a008129af00028880b608020b10038cc81620a307802f408000a70800337023f01024c08002a5015f2880400234780030099138006608e14c00380764a4001608000c145e1608050080134f1a4280802a0804bf1008a4c800a0803d4301ff08804e082142d0001a4804408288af0001ac80160881f59000078803003dae80014080aa6b0019c0803408000890530e8808c08314b30008c0801c0e81b80060047d48002408008ad3f6d80806808030710259d0801008000650a54b080fc068238000c08034ff02a78080ae2ddb0c0014,
  0x45150001924686cc003207a458000c08105f1001a20801c9cb7a8000808018a7009da880040805713000990809e08006c5080071f0030a5001203e7100016080069d00876c801a08017f500701080103be8f0000e065b4c000a08004eb018f008054850038008a080013d62a084809e019a4806ee08001750efc4c800c08002595afabc80da02a82000100555c0003c0800935058de88002192d3c004808000710359d4805a080930b005f80802a034f84004608000ef161220801a08001cd012584805a08012cd008188802a38efc400c608075a100183880220802ccb023274801a01aea00034503448003c102780005004b8e00016081c8910002c48030177894002a055200002c080064d7deb3880280800a4900aae88056082920f000754800608871210000a0807608011d102904c8024081d03b000f0c808a08023dd00358880240800335261f30803e08033350430e48034,
  0x8001eb0d2f9c8042080011512ce108008288bc000240f44680028080b821008c5880aa0800a39002c8480280970a1f00000c808008055a9001634831208089630002608114bfd0f800049e3eb00032081b64f0009ac809061c3f4008e91fb30001268d3cc007402ae0c01061a2db8008a08003a10f4b548018082f54f00024c81a40800cbb08865c823c08017bf10888c801e08008513bb838800a53589c001e16aad80030080a5850005b8805a5fbf8c012e0801ad716e96880dc08007ed0039c0823609fef11000014803008001851e5da4805a295e4000400800943325a4080d21b426c0074032f84001683d6780030083f671000048808608002a500863c8024028ff400640800cfb061764806808095810005e4804c0800dd570185c8048080730300cb3483508ed50c01a894484400080800755072844800c080443f02bb6480160800eb1002eb082366cd39c0172,
  0x3392400200f9d1c000c0801949026d1c80122442f8001e080704f01c46c803a080085d0375d8806e03043c00dc0802fd108142c8506080060d008a68803aa984d4001a08019db008f50801008069f70081f0800e080116f018154802210003b900a89080260808a230001f4805e0801b250131b88006c2220c002a063c78011a080926b000aec804402057c024c080dbf7003d04808a0835821000440802a0c6dcc01846169a4002a080025f08003d100a231000e039a9c0022022cb0000660bc04003c080975d0008dc801409b2dc008290660005c40895b9f000078800c080003524936080142caa180030080010108001c90508e9000c080006710f0c080240286280006080a8e5004b2c8072207c280004080004308002a505a181007a0800c6d26657c82440d99d401140800107026a8480140e824c00dc174e0400020801bd100c33880100800305045e8880320801fa5000e548010,
  0x8813c50000308002080122b00b5cc80180831117000124808a080079d00ba98801c08001a3bf1b70803c032f2801dac53cc4000e08001512a7c2880180803e2f02e9d880160802ce300084c801a08001f70fea88807c1dfee0002c0a9c43b0000088036094a4400be620d60002a09e3c4010a0802629040d0880960eee94010801cd0c007e081641b00014081da08002a508004a90148f501a21efc18000c0b4db00014084ed2b0001588010111a98005408006fb012e4080a804e21000b07f0c3004126842dc000c08001f3025cd4802a044d000018080123104ae50802a7d06f400300810d210037bc806822d95c000c0803325011d04804edac6f8007608015250038f48050080949f00797c800a0887e800360376ec001a08097eb0001b88058100009d99d878802c084c6430000b0840601b4ec00080819b8f00080c800408012b93410f48026838760002e,
  0xb5ff800860803cb501231c806608002bd02845083b45e313801f22a37e40034318054001e080aabf000180805608008694b0d9480100800ce500b66480ba1d40c0000c3fe89800300800fa3304b48801808009a95c02688032131f84000a08026dd0011a0804a080127d000efc80184cfd84026a080001d0d202881200835f8300006880660804fd900314c802213abf800420814fad0016bc802ab90b2000300800df3036600804e080203305c91c802c398a4c002e0800cbb025410805008012b9179f908052727e3c000c080022301dba48042080394d0373b0801a082a98300056c802293a1b8020a0801645001f2c81082ad0bc008c0803d3f000574800448c2c4002a080019108001d305d0c1007206927c00864814f000ac2b162803000517f8007434beb000300996dff0000108078080036d0f1340804e082d2ef00015480d6080032b18ae7880781d82a800cc,
  0x8e72ff0000408046080015100ab6c803c088e8b50000848012bb04b80072080008907db7480620661f00016b44c4400060801aff1a1af8802008067310004b8804c5e2a200036553b0c004e0603d8002c080022d15bc00802401fec8006601dd5c0078705584014a0a14a4d000008803c08237c5000d308058080015b11bd40805a29016c0252080d2fd001f98829008016750049e880400807771000a08804e7a7c8400125d49680072080074f00311480146fbbb4011208008410058c8801e067d34000c08641ad00003c804e08021a1002448805c0814a170001908052d0614c0056446da0005a080b14d00550c802808095050005ac802a08051c10004388002080247900c6dc803a08007eb060630800e080e933001c1c80ae080217301c8c8802a03aa8400760800bcb0087a8802a0828c9f0000b480c818766c006c080872f000aac8054080293f00077c80240af8940172,
  0x1acac008a023928000c08005fb005a0080720800b65006bac80c60402f0012c2ef96800020801f5102edfc80101f2ffc00800802c35007cdc80240800dc931339480580802629000e7c80c0080335b0009cc86b408001d318333c801208c09a100009080141e2d08004804a038002a0800c2500b5dc802a304010005e3a833c000c01d7540002032998002a081515500016c80540800b513ab74c804201eab800400802e03000d388038d1fa6800180631b8004608002f91df9dc802008016150651948192397798007008002e3953268801a080389900114480220806be1018810800850e7600028080076d0219f080200802b99072a70803c01b3580018081c4a10008f880061dfe6c001c0342e40060080b07b00015c80680802531004d5c8012aeaf10009601d8e40148080041b24816c825408076df00532c834208222550000e88114b3b6a00030,
  0x1841f800040800059074fa080500d2b80001e086144001e0801c4f01e098803008005e701781880042349600030084480f0002408044a2f4b800700801c330677b8838ac726cc00020841b7f00014080362dfee4009c020864000c18b954001e26ea68002e080e219000144806e0808ef7000d90813008504bb000090808402cd18035002ac58003a0800d6901de5c800c0530f40020080065bd470a4803c08012410227e48046654be8003806ce08000c020bd00070024e70000e31baf4004608008590051d8802a080102b079464803c0800ad9012d2c807a08013870f9f08804e0804bbf0008fc80160800191011820801a0800647d5f78482500d0fd4005c8c5cdc01c224463001ce1057dc004e16e788004e085185700006480d008458410002dc804208005cb2bc788807406ec30000c0800b232bcf8880302e23b80046,
  0x982f8000c08064030062108080268370001c080cd25000168800208023e30019cc81a208011f5001590801e599fac006e0de1e800700430c800fc0804ed7028ce0800e41537c00481cd8c400820812a51002670801208003370744cc850c70ac9c003a308dc0003e1a345c004e080079f05dc9881425063c400200816009000a0c80240860e40028080177b000a44800e098db530000108024080aee5000698800a0800445022584806831edb4001008001fd0100ec807e08011ab00685880c608041e701f16480d40ed16400a0080011b376e84802c0809cbb002024802802940c0096080085f01d8e080181ab1d0000c6704b8006e0710b40046092af0001208031c3062fc4808c7041d4000c080017f0800233078acd007e08349550004608018080008901be3080c408005650045d880781c9ff8046e080f1b700158480720d66080066080158f08d75c8062,
  0x8009eb059b00876011a2400072080064902c1cc80564ddc70003408026f5000d98800208007eb00938c802a138d700076080074b018654805a080107b07ec90802ac35c04002435a78c0054206724000e0960b000c4080747b001ff8800e0800cbb007474800a068fb8007a01c82c001e0805b0100e498805862a64800141cc5d0002e0333540074a1741c00541000017a3c3b480880864ae30001a480c008004b1048ccc806672eda8004408030b9001e20800c4a18f80012081fad500032c801008000a31a6a3c809c080b32d00759c8036080314306cba0811c3d5e180204095412f00002081247c030800f2d3e91403dc080991f00083480024e86d8001e080142f00700c80060948a5f000010804802bde0000408008cb001a28806c080006166ac80807e0f419400560804613032b588022081293b00015c80180a04940008082538b0000648016,
  0x80ede5000768803e08000ef080029501234d0046080010fb6115080320bd37c00644fefb4006e0a2e08009408028970a2720802008d286f00002080880800b9301a8b0801e08398390001a4800c0801b4f00249c80325271f8002a0c6431d00000480dc0ac62c0072080082708a88880d48f764000e446cf48026e14fb2c0032026408005e11127c0024080026b02f10c80300daea4001405da64009002e18c006a5866680066080002918e91c80200a6a8c03d608001910ae48080e608019b500bcec80100dbbdc006611e308006008025f7000a0880aa081b8bf000b8c805206ad10000c0800083080015b055c390044080006d0800265033771001e0f4d44001208007450055d0800604be5c001c28d22c000810a6bc005e08000fb08003d701f801003608001195d1cec803e0800a85004bc880ca0c8f9400260800dc9018b78819208007790110d4806a08008a50845408020,
  0x81535500126c8038aff11400600fc77c0010080059f884d0c816a03c11000dcb2846800ba080873500411c800e0fa47800420d728400400801e71026b2c8038080202901c364802a08003b3056ae080b20a62de900000c800219bf68003a02037c030608004cd687498811007b1a800240801525002350800a0800e2702b9448110aa67dc00be08029a70532e0800c08114f5000be8820c9d9330002208072670196bc80322cbfa800240800599b0d040802a080055d04d65c800434fe84011c8cbebc01ea0800089020928803608009f73c5934802a08002ab008898802602642c003c080025f080037300a665000c0838bab00043c80400e2d1c000e08023f90189a0803a245cac0002080011903c9b8802a0826e750005cc80820811b00038080bdb300316080dc08000a710cdb881ca0c804df000004833a6308a00158030fd001142d0e780004080094d0045c08054,
  0x806b0f002ea48014080036dbf7f34801e0801f0d01ca4880302c4d48000c080002b9b26c080540634b800247abd90002a29ec5403000803565028b7c80640806a0700731480c6083f0950000a8803c080016f378030802408011630ee69880561840ac00d20783e8003608003f58328648030274f94003a5df2280018080042d004158807408360230001408028d7e29000a408001df046508828828e0f801b43207f00036048c540008cf2524003a08001330cc6c0806008025cd08a000810205d39c00da0803aeb001ce880e4080300d001580816e080152900218c8042499b2000341bf1f800300b2cc80044074ad0008214072400fc082c60300030c8050080030517f87c8036046fa8001c08099c7000330802008029d5000bf0800a09a55a300000c8126083317300009080060825d89000084801808000f101f854807e0ae078020c02122001c6,
  0x1c1f300004027be80092b27ac400dc080a71500d92c8258afe0fc00180802267008ba48050080283f001b4c8006080011b00d4e080e40760280024a7f290001808e6a0002408032b702b3e880c433ebb000120804e05001b8480560800f6b1a5480807c080d2e30001c8816408041f900fec080f49285a80032843a1c01f208024d7007210807683e4f40086ab2428000a08025bd011dcc806e02700800e408005950303e0806456614802660801f970050fc811805b764006c080877100b13c807808003f501a8bc8006080560f0017b8800205ad0c005a081b7bb000730805208001bb05ad74800208000e30800509012b69003603380c0016057210009008115a9000210804215570c00c825d5dc00040801df91288a4803808013d900bbe4804e08000bf05ad288010080c0650098288432a7807400b41156a400927c1828000a0bdedc0024,
  0x1375ec003629313000540800061072558803c32d9f000482ab040014a159fe4010408003a901bf6480120800295033200800a093ae6700000c805a0803e09005b9880b626c41c028608012cd05a3c081d00801aa70090a0802408032cf002008801c5042a000200817eb5000460805201cf14003224c7b8003c1a9ba0003c0883fc500003881f022d628016aa7b4440028080029307407c80a43d9bac005a0ceaf8006a15aa04000c080096b02ea4c80240801625000e348054b597dc00aa084cd5f0000e883fc0800b510d3640801c02dac8001e083d4db000384815c6aa1cc003e08097b70002a8801e08000ef02b5d4802a080151101fb88802e08086b3000b4c8048046adc00143089b4001c02e77c005a3a321800f0080134926d6188164080403f0020e082680800035069c308048080008b0234008020080138108fa40801802c5700060,
  0x80d1870004d48032080b915001738801c0801c131277d08008080215915a640801e0800a9704780c8040cc47ac001208013bb0041a08584087d1f100009880663a9f9c00180801945004904801608240f70000f08066085e7b10001d4800602638800320285ec003c0807741018e3c800653b430009a35becc005a0352680104084995b00008080060c1e2670000048004423b1c005c123cd40004219924016208007cd00442880f0080262902c688805427606000440800371048a58809608016e1000fdc802233c9180014080008934a54080280812fcd00021081d001ca3000b40800557005ea883c6080319102390c81fc080b2ff003f54801e0817f80044080310904042080660802acd02c674800a08001bb0fef40800c0809af70005b88036082c5cf0005f4803202e68800a6080146f03683480f884891400c4192a5c003604baf80008080931f0011f8804eb49b240010,
  0x1d7e0001ed3723c00120800b8d4c8e00800c06c2c800ea08003d12e8494806a08019510012c0800801dff00064080607300aba881c2080a0f300ad0480180801a2f01803c803e03cb4800240800b9904295080fa080038b0114548098048964002e76c17002ca026c7c015012962400eac6ef880002080161500e2fc805a0a3eb000220a2d2c0002080095900e588802a2218f400781065dc004208132b50011208036ab79c4001e080005308001bb3fd49900e80849f190002b880f602ec5c01b80801c19008f0c80725a7c4800b40f5d800030374da0001e020bc40046080166f00c1f8803025f968004a0800f7f4813ac807e28f1680022085c76d00006c80867d91f80042080820700083c800408003d7020424802c0803b9b009fac8096080efe10001e8824a037f2c0006089d309000048806280ff7400120c5a8000ca,
  0x475ac00840804a5d01417c8028080122b2ceee4802c294a6c00884d1a5c00b60a639001fe645f7402e6081ac1d00010880622288a4024408294bf0009b4805c083b04010e05db980022080ced700813c800c080129717802c808a080024101642880543cf2100006080229d001b9c803608025ab001c0880620a184c001e043238000a0801147007134800e08001d308dae88028a8e20800721d7a8c002a0801c450090608188045eb0000601abac0006155e88001c08000591e33c0800808001b100cad080aca891c80096086c6df000024809608003050588008038827fb000b807e1e0006e47987c0166080005305b9c882fc051f800238089cf8900003080123feb5c000e03d7b0004234da8c003a080aac900b1d8811a0800191714594809008184670016148036080016100e5c8801a08026c30013ac80361d19f8000c,
  0x478c0c0126080037714f27080a8080028718448080ca16806c01c41890640154080082922ac1c817001db3400be08cd60000604962c002a080001108000352373010008086090001e08f584b00001c8018080059f00a2ac806c05119400d0080c29f003c84808408009f52209d4805a08177b3000e10813e8b8cb400b40801633002b4480a4302e3400240819d650001348006ae16f0006a08015f7163e9c801408001a308004cd008c15005a264620009a0a3e70500000c83b0080013367bcec824a080266f009ac880380801433001568800408011d702b080804e08a175f000054801208008050030c0800280b88c003408017e114d42c80620800853029530807e0800eef46d704806a0818d3d0000c080240810823002d78800e08021d7109a5c808a08352e5000068806c37dc50000c0a94a8009c17bde00016080f265000dd480543d905c000608002950369c0801e080008b08000f167c9ed002011e4ec0024,
  0x831e8b00008c816c093ccc008c08835a300013480426205c0019c080b5d50007c880480849975000108801e11bb6c008a03b418000208029c3000cac816c19497c00c80800d2d7e649483f6080a2d7000b3080120516bc00360800907002d40800a08074dd00492c8072080169702068880504bab580016081624f000294808c08001af009f7480700876b4003e4efbf800400399d8003c03f4500126a681d4001e080013900da5881e817f7c8000a0800935002364800e01c058004e11d6bc003a081e8cb000078803c080038f36ee8080500860bab0000a0805e01ec3c00240802a730043bc803e1d5820012420cb38023a0873c07000024823a0800eed0d0bf08114da9f5801b01332480014b6df8000100fd560000208e75bf000064808455ecc4000677d5d800220800481032b148024080018d055374803e116d400012,
  0x6a8900000c200b08000e082a6d30001b480880a946401ee1013e0008e0800c072f2efc81e8080220f004bbc800c0800407063d6c801c31c95c001a080bae30059308022846c6c01443c933c020a17d3f00236c0704c001608002653b2d58800803d47800ea08099cd007d74809081e1d4000a194be0000e1daaac002e08008db0024a8801e0a57ec00060800d3f009d2080141e6148007c021000001a1ba19c005a1c0d98004c0800e59030480806e082ceab000104819c094298d00000c8128086ba3d000044808e152700008c4205680300318fe801560807d09013eac808e12d6e0000208007790d0a748060830b1c003008011470338a48052080028111050880020800269016d84802a027e0000100820a4d0005a0803608004fd643cd48006062fe8003e0808c5300064c800a0323b800780800e6b1af35880da,
  0x836a250000a480e808006d300264c80362c7e400036096b6400384e903400fc080a79300143c807c0808687001c2c80780cabb402d60215e8030c080017f05d8408062080eaeb00548c80360816ed9001b50805a0871ed90000ac80c608024dd0162b0802a01f40c002e0a0020001e0802f0506faec80020800119012520802204857c000e0830023000980800441ecf80006084d92f0001bc808c06b09c001e06f66801ba081e58f000fb48062080010708001b707e0a1020e10000f10352a4804439499c01f20801a7d0921f88270081e73100158880300810e070009e881d408a43000487f8760000a08000bf0212c480800801f51017714800a0800d550044e8800c0800527255f60805a8be774001a0808981000b0880100eef08007e080100300443480180815adf0019448012032a18000c86f8b00050080021d0800329008091006a0800599080064900371500666f22b0004808004450858608030,
  0x80011b0234f480060800115057398803c0818f3b0004d0801819f8800016089e49500003c801e0803e230007f8808c080021d06e5008012080296500185c808e09f9c001a401ba080032080078b00579481fe080017f671a8882200805dfd00319880da73ac5c005a1ea6d002380800199080700806e12283400940343ec001819cb9c007408018d900352c8078089e9c00180924b7d00001c8034a0a694000608001b108001e707c29100360803dbb03d2cc800606f888008a067bb40024144c24002c0e9044003c0801733007fc4805e0800ceb00c630800667e5f4000e1cbf58011802ec380728082ab8d0003c88030080130d06969880580800a63dace388080072b48001e08013d90042c480060a6d7550000108022082af5b0002c4800c08001af44352c8014080038b00526c80047b888c00300f4914001e02b8a8002a1c5414004ed9e048006e,
  0x8003a1245838800808011ef01a3c8800a4b318c00780800b890ac6ec830214a13000184ea6a00052080102102ed7c80360807525000570802a0800d4f00adac80aea0746000380813af50007d0808e08006492440ec8104301a5404742dd04c00a8585124001c0310bc009c08da50d0000248086034988000608008416e2564800a0803277001f9880180350580048026598000e080016f080030103a27500c6082562d0009d080b208038dd000b04804a41b73800940c2a30002a0800119020b448032080136d001c88803a0812b5700053480fc18a37401d408121e100339c80441243b400300800a8b010d14840c080243d000c3c81d0055544000a0827ef5000150802c08015650025e88016ad553c00140801b6b06a6cc804e0854680064357a20004423a57800788196380028086da8008c0800cb50bdec08058080017f080026b021e710066097be40008,
  0x3f6a200030080028701f500802a06b16c0024080031302162480200800137080015b014cb500520199800012080cdf10009b4806201d588006c080004308000bf1e9ac101000806e9f0015c0824008048790003c080cc08005f3896f8880aa081c343000d9c800408002dd00f3e4803210d138007e3407cc001e08458830001d0803c25caf8005856503800425af3b4003e07f648001e0821a090003d4802a080058f0586a8803008000830f755880220800c0b00d6bc804a096340000c01a9780004107be0007e07425c000e0c66f800ee8f8974021208001af14f2e88078332348001e080125f001d54803a0f7f08009e099244009a08011ab004a5882a80800f4d00e97880aca9c830022a0802615000a34808406514400400800655645684802c08009a34718bc809c081c4db0004b4801c080003d080049d05eaf500120622c800ae100017b036cfc8032080178d0019d88010,
  0xa80fc003608017a503e8e0826c081824700017881c808a868006cc0cbe00040095760005608486b30000d480b80802a8300948c8042080062b05b380800c080011908003d70163c9000e0807255002a6480100fbbbc00480801391123abc8012080062f0051188030095c2800020e644c001c0801e4f00207c80481cb18c005c0802cb3018cc48094080064d00e9ac821e9c5c300028080007f86bc208048080029300db308054080038b004a28800e0800269860c84803a0b1918007208000430ae0fc80920804c1b030bb08022099c21100000c8032080c4c90090e8800a0906e4004208008dd8bf830815c0806139004cc8834a080476f03f41c800c5871640064080882100096c804221c720000c3cc648005a08a6f2d00003c80620198d000d208003b900bf24805208001d3023118800e0a6f0c0018080114503bb0c804803f64c007208e93ff00003880901c07080106156fe4037e,
  0x5a2c400260882e8b000050804e04604c0024151964003608209a50009808250080002905ffa0803c07276800300801d7d003d98821c0800209019350802c080d8cd00621880b20d929c00320800a570e2a9080340fc3a80014080e171001060801e080113900139480645e28dc000c0800c8305690480420800b89119b80803205030c00460805a17011df08026035dc400061ae56801fe10cc0402ec08005b300276c83900823251000cb480da135110001c08005cf1aa5b880c20800c31a24a14802205fa30000e08005ab052514800603719800180254d80078a39c48000a1d1b1c001408020290f5fcc806459c994008a08053db000a5080180804de10321008080023e00001070a520000c08013df16c0388014080017f00d2a08012080050b0083e4802e0800097d7526081e80850e5500011082ce08f5b0f00003c8062027e90001e08002953884148034,
  0x4a0e2800060801253050bb480361e5f30003a08000530800059273abd000c30f66c00aa02b270006001fed000185bf3c0004615b694000c080b7950002dc806008005c9002d3c802a080166901cc6880e45c0940008c23e80801e408013450b93a080420846e590000b480a815828c002c02aac400520801d09003a50822a036d54001665abd000fcb12928005c08016d9000f2080060197bc00229f1d1001500802e79004a1082de0801a7d007c6480060801777002e18802a1d353c0066082763b0004588040119e680020b8a308001606b40c001e080025100ca2080020c7e67f0000048058080763d00aca4803e09258ab00001080460806ff10031a481b608024dd000d68827208036b90012a480662f8d48004604511400c215d238001c080018d0636c08044080107b145078801620a4ec003c080015b014fc48030331404000c,
  0xc505b80010080016f368718802a01ea8c016a080076d00761080520930b1f00000c801e047670003608004eb56d0cc804208014b709d32081ee08038a7001514802e0227e8002c160eb00004037218001208000c7018114802a080fa13000450805a08006df002574807e08012d124d9e0801a43c1e40030072b5c00340805e69012d7480729f5f400042080c037001fd4806e03eea000c6080403f000c5c802a08000250800151235401061c08021dd00cd98803c0813bbf000150800230ad2c00340801003007e3c800c2321640018080f69b00375c807a036f3800460e7cfc002a08000fb012528804e27c6e4001e08010f302fc10802a08011e725b03c8020080019900c13c80780804c550061f4806c0800c111e6f4480660804a57001948802ec29994018e0198b002fa62fb2400ca086c5350000d8803208000950800509039e0d005a9e0530004868ee200238c639300014,
  0x2103000b4080a86d00031881bc0809aeb000930801441a3f8017208048f7002ab480b408016f705d57c80bc0ce0540012045fa000a2080006703aafc800a080026901b198805a0800607cffd1480a41ff8f4003608d653700002080343aedc8000e01e40c0036080e18900047080de080f035001edc8028024cfc0054040d3404ce080188501fce0806e0809ce3009c44803a0803c89020190807414f288007c04fa70003e080babf007664804e0c69c8000a0800aab00fc0c8002061240001e07fda4014e0e4ac8017c08014711ec290800c815f38006408000d392b53080e6092f2c000a080e90b0015908002080021d0800257041c25004e08004eb11edb080542117a800220800a63005fac80180441b4002665c4f800300801ab1031d6880960f89cc00220800b8d3c3828812208000592609fc81982c6b7c0064080227301b9cc8260a9c6840072,
  0x80031d004f508012080172300bb2c805a08033a1004e78803e08e414001e183c80005808222d300009080140800d81059d9880240378e0004862cb90000c5248b8003a0eb974003e02f318003a08432d100012c802a05970003540807e61002e0880380804d1b0016a88046032b2c0008080e377000574805205bf68005a0839e5100012c800e08016192c361880420803ea100e2cc801e0800449004088819c03b0a00030080013d080015b071e81002c08003d71f98b8812c109e7000e40340d80114d19c6000cc299c78000607854400520800017666138808a080010f080023b02703d00025f8e80000a125fac002001c184000a080836f0001f8802a04c83c00182fa744006608001a34939c8800e1b3e8400280800d2100552c804e080264b0ddac0806c0807e35017b38803c080141b001ef0803c6a0f680176089128b00009481a80658bc0096,
  0x19a5c0030080010d075404801208039fb00245880040800071021a5080120800be1076df4802a070398003850c5e8001008020a104a928806808004bd1f7ac8801608011a100a88480a8080085d017d24800c080c82900201c80780800257010644808c6beacc0156080138104387082f40323f8056e0800493003234804808002870d3c5c80184f48ec00741cdedc0048782624004608003130e20c8801a8124340034080089f17daa4801208009a96c2ef8800c035bb00002068b240034080189b07de4480360805567011928807e09255c0006080052902bc50804a0265e4001c080047f00a8b4805009532c00240ab9ec0084177b2c007c02037c013e080157d01638080322adf6c00240d298c00480231a4013657ad2800960804b5900cd8c851c08007510060e4805608006f7340b28801c08f6529000030800801fb8000b4080045d1ee3f88004,
  0x100002f36d1d08018080156b001ce080140224a8001608003e501a10c801808001f300abb480020805b79000ed880281a614800260804561001ffc80be080001d080004956610100680804ccd0008f08046080f88100324c802008031730004e480640805f27001adc811624c47001360801e4d01275c8198080aa3b0001a481b809374c004e39cc080084080013702d8c0801c088fc800fc0801223000e1080f808005fb082060805e080018d08004ff02388d00fc02acfc006008051a10003fc808c0955f5d000014801c08111fd000aec804a020f68008a37387c004e08000c704bbd8802e0a2d74004a08002f53ef158800c08005112224f0800408b322d000018808c08086a7000c50801e02647c002808023331047b487a608001150800137023499002808002412e37e88008083a3510000c880820800223d5ba24805c7d53cc000a0800c95075ac880060a3563f00000c80240800c0700fbac80680800cb900ef14802e0819b3500028880068119740020,
  0x1fdbd40092080202900090882161c6dd4002e08089b900027080240800199032d4881200803571007758802a77ff4c000e0cbc680024080017b00aeb0802203d5840018080142f00270c800c94b45c006808167050023ec8076046908007879a2380024088b70b0000308020080028101e05080280800175035520800c125148001270103400480805213000f9c800208008e9003190803608301910006ec802208001390889e0803208027730087a480764f4250002a03edfc003c19a2d400ce08001c90800251034ca9009a09459e5000024802adbf660002c0800133021e188082430bb40002728300003a080a8c7001b9c80660972c003c80802a010013d081c82a496000240a1f18002203098400440800a8b002ec481ce0838e1b0000d081bc1cda880010024af8004208016e10d140c808408000a308001fd07131d0024186f6c00060819c370001988054,
  0x90b3000060c9c4400409e13cc002003a49c00400803edb02189480684167ec003a08000e901590080080802881009ef0806613a9d4002a080220301b7d08010679d70001e33af5c006008000ad02040c802c08085d3001d8c80ea030508001c08001670c9bd0805c777bc801d205d4a405820801b59000f308156034b0c0012080010d0274e0800c0828667000078802c3b5b10001c0586c8003802ea78007e04cce4000608033b900140080307af420005e08023350acb24809608007ed514f68801404a890002408037ab00ef988042088a35b00002c80940800b1b0113f4805624215000660800989001b9480900803dc902ab2c80c6157aa80060091b88004c04e0600086266aa40570085a99b0000dc8004753714000e084c561000290803408353ff00016880721bd8e40006241ff8002c082351b000b208022,
  0x2555a8004608000a708001a528242d003c087794b0001a484fa08001150888e080c4080007f0b3088801408008db1ca4d080040f5a18005413d400002005b54000280800c831b3690802a08cabcb000084801e0436e0006608024f5000ffc80620efd10007e35ab6c0048464074002a0800af3014c90800a080032900bf1c80440825a9b0002bc803408004c7005ff480962f7cc0006e01c09c0070165edc003008000ad024ad48048caca1c000e0c17a8007e08b83a500002c8078082ef0700040480d203e27802b2080d82f00014c807608017d51f9e1880482f0bf8002c0800cf17745f080161fa70c004408038b70007dc8052081410d001248809e76531404b60800083153770802e0800bb9003804806e08854770000288028080090703bcb8802a08005bf004674800c86364c00120802231001de8802408001c908002ef00b0d1001e08092b900039c806805fb64005208089090043e08008,
  0x805e2b001b9c801a080004f0e9c008018031630004eaefa34002e453438000c080595700744080369b27dc0006044a48000883cb5800fa08020770013bc80b408006ad046314813a08008f9003cf8806a0872199000084802008004930ebdfc805e081ce01000138801e0805135011c04845e08052e50035e084621db46c005a0a55d80030054f580012080024102eff4803401e2dc001e080169f005100801e05fc04000c1c9554001e08024d707f3b0801208817a300002480081659a4000c45f784002e034f38009008000f10a47488026080c37f00143c8012080abd7001e58802a080045d2a754c802208001670800251012c610018080c15b000270803e080087103cc4480160464b8003e0829eed00007c804e0765b00006ca5754005a080ce8f0080908024088c4a70000b8800602185401560838cad0001f081d808196ab0000c080301ac2e00030047b800014,
  0x817ec003807ec340040088414f00002480320b57c80012025cfc00100814db500027c807a1751b0000c028be8009c0810715000e00802a0805a7f000dac8250086a840230080e2bb001ea4801e080006708001df086db1047208000df02b1c4802608bf02d000040802e08000b50192b480120bd5400014421928004608247ab0000e4806e08009eb6e1e30801608001f705c4fc80061b2088000e0801f67000df480222211d800240802e2500fdb0806e080083f00a1bc800a08000e59b7f60803220c08400363dc8b000180666e000600e6360009a080092302501480c6080095f2e806080aaa2f724003608000c7200960806c5b8878058e080236b0a59ac81f008048470003fc828a0afca8003a080098f01be34801e0802a9d002658800e0a69ac003c2e6f9c002a0800c0705e360800a9f6f9c006c0cabe40048029f9400148744ec0064,
  0xa0ed68001e7601dc002a08058df001608802cc77d5003c60800a7f01cc3c82168a4b3800120805a4d015b2c8010081c11700008480740810061000614800a12877800380803fdd004cb8808e080a7fb000594800607d8e0002a08001f308008bf009f9d00b609d8200042080170f038174801608204bf0002d0808408004ff005238806c080796700d110801208b14c002a693a98008a0814a1d0004448048470f04017002fa8c005208036d107edb080440816b1f0002c8801808017b3184ac8801c50fdc0000c08002e337f24880300800e5d0043088018705798003c0809a004d408036310019c88270080134f0014588018db073800380800923001e988010080098900214880cc080012508002e7011041008c08a068002211859c00140fa0c40006080005308001e7044e91002207ec3c00c2080276d050678800c08790d30000b080120802149000a94808a081f867000118801e1651ac0040,
  0x80a8550077c88214b5377000120800f3100f59480300800f5903b484804a1e50d80078b6034800600800bb91ed7788016080089f001d94806e227d40000a08051a700a464801e9c3750004408002810600b880482c64080012080009d02847480700801979033d5c8012080241900159080140859ff90000288016080110b4da21c8048080abfd0011dc80aa0800edb0112188196080001f43a814800205a45800280a2df8017008004630077d8804802202803720800647006c048040080008b02a2f4805a8e31d0002a2f8b540096080007f08000e90b487100120647c4000c080fc2900012c8068080cae50001ac80e21ed3e000f201a14c014a025c58000a08005ad002f04801a080025105a6a08016080029500e1b480360800dff002b08804a7d3b04006408041590056ac8020080017b02dd8480f40800b47001b2481b83fa57400180801fe10c57f4801806c83c001c080016f09e7b48012,
  0x800295697d5880120800b5d0023dc8098084986100003480780815e1b0007b480e208000470478e08222074ebc002c08005d170140480520d4b200012285f8400020200a800b808007cf0023588018081aa4d0003d880420511740062080f01d00029080160800f254cd90480120800761004800803207bcf4001e0811abf0002e0801608005a7010f5c80bc084a8c90000d480160800805093930803008003ad04aa3080de46446c038c1795b4003a08212f9000f7880260801d39004d54800655d950002e084fe2900021c80b608006ad00779880a808000e303789881201e387800de6e5a14018a0810ec50001388014080856d0070c080a00800727b4c0008050080281f005620811e080a91300d23c807208025810032408006085e07500003c80080e999c00049350dc001404508c002466566c002a08000e508001cf16abe900820800985027aec800c8cb32c022e77592002a208020ab060d5481f2,
  0x1c574000c04f72c001c0800e5d238b84812c0a6c7400f60800371260b2080680808ba900a2108280084b08900003080062ef95c00800bb7d4008e08102f5000408804e081148900033c803e08015b5004a90803a0a614c002408005cf045d5c801a080009d0800463070ea1000652e3ec0054081f145000584807e470bd0005808042dd003180801a1ba1bc004e08000b501c030800c938188006a0316140054024654003008010910207cc809215cd580334080017b00e910800685863c000e0801bc50856e8800a74af6c00f208001df0f41f080c63c835c031805c7ec000c3e0174001c100005307bd2c803e08295c1000e188010080074f002a78802a080042500cef480020a489000160800d3d00e4b480922d85c00054080e2af0025e8804e080392f0014e4801c08016af081b64808416a52c0024080022d00786c804804d1840012bd30c000cc,
  0x8007c900843c8240af70340026080015b043840801208c58d5000014807001af940008103484011808007cf00335480180806dc3000204801a04bb6800700802a6b00082880382f08880042080095f008f2c80040800ae5001dac801a02d088008a198f940154089b84500006c805605b5a00004080028319297880020253f40060223d14003ca868e4002a080010f0d8cb880e40800a390ac1c0803408078830032888044087086b000050803c08038a70583b88018086468005804f278035a5ce6bc017483bd0400020808c8f0015c8801c080064d003060801a081133300032c80520800fa101c63880d4080041b004520801e0800a6f00359c801c21cbf4002a08068990018188002080ebc100245c807e283b88006c08000536d7c008036080f2bf0025cc80946a58c403fea52b30001219d3cc002a0800b5d002528801c08281c30003c0802002a3800006,
  0x4783fc01c21633580006567584001608025f9062c40801e0800b29003b1c80a808001cf00c3b4801e082dc110007f8800c7649a000b403e6280006a7f6f400140803d0d00406481c608008290a783880600801597000ee8809808000ef016378800a080149f016fbc803c37080c00140801eef0011bc80283848ac00300800c07093c84801e080b98d006a08807e095e1fd00002480aa081dd130006c8819601bfe400300b06640024232b6c001a62bb5000fc480908003c0805815029d2080160708cc0150a9662c00504af9d4025208040b70024d0826a1778bc00ca062ad8001808016cf001cc8802a0800161080022d09d1ad0018040794004e61aef800380f5be80046029b5c01b0080b3cb00029480e0080259d0103cc800679685000c0080ab010005908006080014b02473c80040833a750007ec8062080582b02681880dc080135d036060826a,
  0x8000a70174ac801608007db07d5b0801a08074890001f4800a080014b080016714cb990014081cabd000500804815c7100070080602f01dc708018069ea0010e07ab2c006001ea44002c08009d90f5ad4806008027190177a4807205d878006609df539000014821001adbc061e080065b005c60803c0800f530751b88046084ce2500018c800e0ba9400004080909d0027a880320825573000a9c807008001af00e94c803008005d502e7948008082085d00094c801eb6be08003a2a828c0002087b355000050803403145800f002095800c0080e9ef0001f880600800133016788810808064c10076688014080164503b2f080240339280018080553d0014688058074a7800f01662480008025e6803c4a17db00030054cf000560815bef0002ec806608004fd006248805e97aa6c001411918c003a06924000200800059040d00800607498c00b40820a2900008c8108,
  0xa6690400f03ac8ac00c608000e3043720802a080401b00076c8036087b14b000020801c08006fb3dbdf880120c4a7c00080801c550c9a3c80060800971001988800608026830adb9c805208c7e010000188020091bc15000038801e08000e901be44812604571002ac197ae804c0100000b08000d3a6d9290024da5830004a08083e9003cac8010080162514276480302d3a74002a0d1b980032080146b099ff480246c24ec000408027c102afcc8078082cd8b0003548006080323500a488803c080002512f840807a060584002a61bf88000640d4a4005e08000a30659108012027c0c00a80808dc50021fc800eab5f60006c080b9b70006f8801c0800da31a2110803203325c000a062868003602967c0074080083f01c35485680801529009e4c83b41c9e6c0006080049d092100803225e3bc00041a5ecc00b016451c00820802db502ddb080200e47f0002a,
  0xb558000060041740005221591c004e0800a9f271e0081280801e0b066af080d003c4500336080049312fe7c83f608296110002e8805008015c11ff418801619599c000e0800a7500313080a808001df3aeb80802e081afe90000fc805608006fd01d738802e08065f300030c80080802069006fac8010092cf1300000c801a08001b7c5a3c8801e432754000a08008dd00e718801408022630493408028ab18f0010e0800755003264809e030488004607611c0002080eac7000208801e653894000c08001af080072700bcbd002a306f2000b4090d78002e68a27c013443409c005e08621910000d880a803928802be0801f7500653481ce0d6e9002ee0858513000174804e08009f75d8208801a081fe8b00009480541e8dac00520800d210039d8800601e1a4005408008c3069dbc801a080086932b270804608002a5080067900bff5004a0801bbf001b1080060911cc0018c8d04c0024,
  0x8032ad00528c8012080025902119881a60b1cac008a026bb800a8142dc8007c4979a0003808014b1054b5080161d451c008a072330007a86ff54007e080ede5001340807265739400be080022d0800427014521011a080006706afbc80600ab9b400660259200012080006d080035b11eb6d000c07398c004408000130f6f2c803c0804efb001c0c801e087118002828057802ac084883f000180846aca97ec003608615770000408016081c47d00099c800202d97000161b4f5c00620801445031460803cd3c43800a609f6e4011c083e05f000044807e08002bd3709b880280844b57000228802c3fda800016021b1c001a080565f01a0e080be0802c59000ce4803608041cb0053b8802c01d86000161f3434002608008830026f8800a080188501752c805c146dc4000c082b2f700031c810e0e2cb8000c08003fb0100d0803c03cd18006c,
  0x804f6d000ab4803a08003df10aa3080141f28c800720800de700295c80d00801c13000a14803e08d9f800665e960c001808222910004ac80f608006d90072208010080a80b0003c0801408002830f1a188034229230006e08116410002ec803c5728cc03a0080103900d58481386ed06c01460c57a0004837e3d0003a8b269c001a0869c59000058801208008e900ac04804c08003ad0996548054080982f00b6dc80441b801400180802b3d00100c80f60222e0008a08001a342d34c80a20803a2b01a068805a066ecc000408020ef001e54802408015831f4a3c8002080f4c3000b808064083305f0005e8800c080683b001da0809002388000320f1b04013808039eb0013248106036d2002c67ccc9c026e080074f009f48801e29eaac0036044f100020081fba1000cd0801208015cd1639fc802e48ca50000614f76c000c080730d000d74803c052a7c0084,
  0x809e17007dfc80b408032d10040f4800613c510001c3e92f8003205b30c000a080006503960080240483a8008408003fb0bbcb0804a0806ddb001294800a44ecc8009658a07c00241d7414005450dd8c007e08060ad00f4b0802c082d65f000068810c080141b0d008080c808003e5c04fd0840c0801ddb016a8882a2082fe6900025c800a023b8000421bfaec0038a3b7b4001c498c9c00f0037254006e0806c83012658801c0466e0003c0804b310027d8802c0303d000c4080017b080019900c919001808009c70396188038090718001e02191c00280804be5003cb4800e080bf4d0001c08004083c28300019880b612c80c00b4,
]

theorem S0 : RSFrame.seg 52065289000000 52065289997846 0x410400000110500114000114100000414410014410104514410001155514114545515555504555551515551555555554415555454551555555551554555555454555555415555555555455555550515515555555555554555555455555555451555555551555555555455555555555555551555555555555555451551554455555555555555555555555555551555555555555555555555555555551555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555551555555555555551555555555555555555551555555555555555554555555555555455555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555551555555555555555555555555555555555555551555555555555555555555551555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065288991808 0x0 D0 7583 = true := by decide +kernel

theorem F : RSFrame.finOK 52065289000000 52065290000000 52065289997846 0x410400000110500114000114100000414410014410104514410001155514114545515555504555551515551555555554415555454551555555551554555555454555555415555555555455555550515515555555555554555555455555555451555555551555555555455555555555555551555555555555555451551554455555555555555555555555555551555555555555555555555555555551555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555551555555555555551555555555555555555551555555555555555554555555555555455555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555551555555555555555555555555555555555555551555555555555555555555551555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065289 * 1000000 ≤ n → n < 52065290 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065289000000 52065288991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065289 <= b) (hhi : b < 52065290) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065289 52065290 RSData.cov b hb hlo hhi
