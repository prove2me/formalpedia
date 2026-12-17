-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065266
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:46:58.687401+00:00
-- url     : https://prove2.me/submissions/ede5fe37-664a-4bd7-a7ff-743441861548

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065266. Every even n in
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
  0x80099b002274802c0802635001124802e080049d01fba88054166dd000307fef30005a0df89c001e146be000620812653000244805e080558500042080080800e3b0f407080e4035a98000a0864ff100003c80660800061045c48818c080045500aef087bc01bca8001e0801d390ddebc803e8b916000480818761000350802a08c8fbf000034800a0ac998002608000a71292e4803c6b5424003a0800025660f30802a0c4ddc004408002cf031f24804e2eaaf800040eadb00050217ed0005a0810c1900122c801c087f53700012c802c047b7c003608023ef00efe08004080356501c518801243173c002601f80800600844015000058804205f1f4003c080006b0237bc805e024ff0001408005990ef15880308f03d8001c085c9fb0002d0800808009551c3460807e08029bf02368c802408019ab08b36c8082080009514e3088014c215500058936e401624,
  0x21533400b601f1780108149f18011808834490000a8806823e79800700864027000198800808003e50220e883f40800da37870b081bc0967c8000c27dda0010808017e900f21080140800133026128800a08009eb030984801e444f180012080029500e37c80aa0dca6000120801357122c6c808e0800a4925236080060218dc005602ceb800604405e8004e71ce0400ba0849d4b0000b88108057368001e123c44002eb6e830004a0843ef500005c809c1c0ce402580ca0f9900000482da08023f3050d00803008004275f6820806e08009350262ac806a122c10001808006790066c0803c08000c108004e104321900d40b1a6000b86fdd700054080035b006af880d808000ef01edc880360800c7709ac148014080061f009544801c24714c002602cd4000700802b4f0193208032080018d07a314804815185c004208786790000888060078a18002e,
  0x5837d8003408b6500026ce5b14002806e55c001e083ff59000048826c0801c330918a08024080831b000838807608de9490000248026bea5a0002a0801bc500433c80e40803f67010f548070080098502274c80c81896140142bbf89002c01143500006034c1c002e08008cb4380788014080492b00d340801e080970d005fb4809a21ff30001816ae20001e08011630035f4801a0831d6f000110802215d2e4001a08003b97970f8800608003fd015a7c80520814e750001c880a20800b990022a480540807aa5000f0c80fe01b2e0010c1ae39800c608009fd003c54805408014b10aacdc812803a0c402b6080f9cd001848821e05b31c00060640f0000a0801fbb074e14803e08001c1080022305eb4100840807f39001448804218892c000a08002331c61a0802c0b45380088080021d080022d0186790084d73730003c0802573005448800823c288000c080015b03eed08046,
  0x51aa40012094298d00001880060214a400807fe394006008023f3002b4c811a38b648010209684400340838a0b0000b482e20800641062988806e080094f008e4c800c080aa4d00170c800c080640301f2748064080080f004554805c0800aab003f9480dc0d57d400aa080391d00ba10801c080051700f0a8804e080274d000ce48020168994005205d258013208000950562d4809854713c004604e438009c08029d502e8c0823c3db5f800583ff0d80020080436900fc08800c0800f0b2dd6c080b20292d4000e01afc0005413d3d80040023fb80032026e04000a671820002008000c1017e60808a08007eb2223a480be090fc8500003085d008005fb0618f0807808074e70003c0800c420558004e0801aab00792c800e09c73d1000010804e10898c00528bdd90008c044f68003c0800dfd13996080181f5a70000c20c3f80030,
  0x8022b7000c5c80827579c800500315e8000a3d2c2400500817c570000d4800609a1780046084f1ab00003c804e08007db002d9080180800455028bc080020801b4f0d5a54801c080085f14f0c48008080cee300152c80be0802fed001248807801b46800360b7c24015208002516766b8809c080060d10574080100818b65000120801409b58800120800409801aac80a80dfe94012c08016d90a4aec804e08008e92698108010762b7000420801843036e34805a080bac10017e88110080076d01625883c6080392900c8e48070bd4c14006c09230d7000024801a081a93f0012e080220802a9d0822b4803e2ace20007c28315800d2080891b001ddc80129b32e000086ed89000040259080044080002b136d8080520881b830000848212088308f0000f880c41a8bf000aa08076db0010048040052ee4005002ae44004095d84c00020415280040080016714c658807e,
  0xda9d90001e4f8354004808003010fe85c8036080277f002b08807464b07001500ca670020a2eb68c023a08007790662f880280d6f68001411d07000a608001c900999c823a21f9f0000c0863b1500007880301b4a580038438308001e025a84007808006cd92b3fc801c0805da9002124808404aebc0050080049d03d97c80181e034c001008019db01317c8006080a7e3001860801801eb10000e080085d0e1a0c80c409f3cc005608020690033e081ccd6e04800fe0c48d40262d785a80014081257d001ba0800624d6b40156080337f000b08806001ded8000608020e3063d0480284a4f6c0054088f58700006c8018080064128df94808481ef7c000808bdad900001c8028080c3250005048030100007f059de4817c0802f0500085c80540c20da300000480040d6404002c026e0c034e349e700388185a000002,
  0x8034810077a8800a080df3300402c800605ce38000c080289f00a410803608002f500a524809c080002b083f7c826660178001da42b7a40040080042d080094d003f2500780805701009f848006081244f003c30812c08ed8bf0000188090091f98026a0804159041b2c80080808edb0033d4800a08002cfc94860800e080720700394c8012080a4f300032080304670c000a208000ad08004270641a5006610c4500088080018500b160804a080067f5b510c804c1db7f4002009e0643000014805a0804cf1000500801608004cd076bb4805613d708002a080bf330001cc82340804fdb00038c80e2c319c8021e01aaac000c08016150aec34803008003c700bee4801c474dd400505f3b2400363c9e30003a0802dc70015fc821812c41c0070080fabd0058d4800824a3cc004608271d9000090805608029210172e4802812f834003608002e700970880aaa1aa64007e080434f001828816e080085f0054c48106,
  0x8000df080017510eb6d0112081a0b9000f60800c28c33800140b2a6000604ac4a00046081495d0001a48224080260b0071e480520800d0101dbc880840816600008080013d0800359041c31009a08021f5008f6480e608015bb193ab08030972190004603d1340008080116300277481620801faf01655080f0080023b44f1d0809a22200c00660d6bf0004e08000a703c954808c08987c020a080326f03cc58803c214b70000a080040f00641480b40800c910014dc80e00800fe900b90c807e0854b510002f88148080359901e948800e01f9940016082976d000060810e082998f0008c480e40800c5b2e1fdc82720803a2b009f58802e038574006e0806c590157a0811808002a101035080260800fb5005d14802e080215901f66880b604e6c4014a2400b8019808032cf00233880c00cfa58001eb1946400160848d000061e42240084080c8b7000384804ecbe680001a09cb9c0012,
  0x8000c50131a0807805c670000e7efbec009a25faa0000e080a9b1000dc4800a080654b005a90801e08001610b8734802a080038f0505e08008031b10002e1a61cc001e1110d80096be140c01380426e4002a02cb98002408046f9031d4080a2038acc00aa149948002a1dd0d400600813c93003bb480180be82c0046104fb8007a088bcab00003480061204a80028053778001e06de840020052234001608053f30066608030080287503cd8080b4d633f802ae080103d31b93482322c71f8001204b27c0018080346d00bc6480140f047c003008011d70029a4800c081bd2500010c8078044d440030080059505911481360801e2b080b3881f408001250373c080460816a590004ec804a08145ed0002e080220800e2102220c80a45fdff400343cc0fc004a05e7980024acfed0002208000e5060dd482e4,
  0x4491c001208000890d76a0802a080360500189c8036080031d011a60803c081b077000138809e0801dc50011b48034226df4006008005fb0025bc80200258a40064981bdc003c05883c003208067270124a0828c0800a7f03c108826a0222fc0006080010d018648803c080006104c6508042089dca500009c80363531c0002a198bc4006e0804903006e5081cc0801c130065b880f20250f4000608008152301e8801608000d3080022d0c6ffd0032048b4800700808baf000918800c080195b16d4008018080bc0300021081100800f670028f080360275cc003a765e70007405e028002a028ab4005408002cf00901c8004053c7c000c028adc00443771a401da1b70f0012c08002a5013d18809608085d300928c80100800c83001e6c801e0d99500006c6204c004e0801813152088805c080259704e8f080a608017b3025a9482240804be50039a483ae084fd690000a080a0,
  0x8008831486648004080179b12ac4480e008044f9000afc80b26d7478005c0800aed03f85080c008056b1002410800a0800097080016101e7a5001228e258007a08111a30005d481f003cb04001e080a061000348806608143c300255c801e200b8000422270dc0048ca1f34003e0988767000010833421b20800c60a01f4023a15c9a8000c08025ab000bd0801a0327dc000c2fe8ec003c14e1b4001e08033b905f7d0806605b09c003408000df1cf644802c084163500010c8010080a3b700126c8008081ec4f000214800603564800a2063b3c003c08024d90045c480480801bbf022e1c80a00800e09011d9c8008081205f003aac82b608069470017a081d0027400006004184000420867843000154803a01bc180014a5f2e000420801e8900158c804226e50800a00800c6d7819c88002174d9c002a0800455097480801008003c7a9cc20808c0806ef30100188082,
  0x80035f1ce888805008003290084b88006080676f00ea748048044884004c3b62d400560801163049a38807202026402442af2dc01da0800ce50044b882f408001f3009f90802c080749b000b08800c39cbc00036a357c4001808006fd4f93948024a7dcec006a979608000608097b7008dcc800e10000253f47e080a6080006b032fdc801808058c700063c803808000651a8c04801e1bdd48000c1aa9e000348a80580042223cec0008080013708002dd0634e5002808001610200f4808423904c024e0804faf0007308022080061f25dbec80cc4c8e04018c0820f690000cc818204cf180016477f6c00080be3fc005a080043f0097b8840e06c464004208009ef622228803c08001191a52d0800a0864ce500002480140e1bb4003a08005c9127680805c08000c508001c1032e59001e1ba5c400120a3f55d0000088028080008b0b92c8806008003b31475888068b7be58002a,
  0x8001f308005c900c9b1004210000251a8c7c811a059878002a019db4001008007c31e936c8014081e7f700026c83a625af1000ec0802b7b0039f8817e082a089000a44801a113f48000a08000e901f59c804a04f0c0000c2393380004516660003208004d50cf8ec8010046bb40036080e68d0005d080de0e478c03d808020a10ff2dc807208002bd0d7ee0802003bce0003008052450076408036048e3c0024c3e95400180800af102260c8084080139f00202c80826d3e3000120bcdb4018608584cf00012080600800305011460802c159e0800240801fe70e1740811208048b90006e4800605ab10003803326000122570d4009c0276340046080009508003fd02fc29008c745ca000606faee00004082fca70000a8802c080017f08001910e9781006a08030c7003ec4802a226fc80050080086935e558802a082b351000694800c7e428c0006080006d4c1bc08004,
  0x8024d70503ac805a080008316ce488008b97988009c4435f0001c080066500a218801e08864fb000024825a0824be100008884ce0800ffd003c44827c6dd4f4003c081636d000b54801208058df000968800a080521b00cc0c80480807063000a8c800c0800a4900392480080800aed01050480160800265017640805a02756400480367440030103d4c000cbfe0ec005a08110e300231080420801a350030fc800e67f0f0002e0809ba70006cc8032082fef10003708004080010108002a1024a0900445ddba0000c0e24d800a01f855800745fbae0002a0807aed00061c80523a537805120800f67119e848010031cd400240802d65006b34807e0800851153ba080800803dab016ca08160ac1ca00018a22c10012008100150005d0800608016a90101dc80320804aed003f80804657d4940108047e7400d401f30400060800665005a508030686030001e0802737077b1c8042,
  0x1a2e0001808000c15929b0800619be4c003c12c72c0006080020b008ca080980800d1f0065f0800c1a37f8002208000f153421c801847a72c00f00b498400fc58e5dc026608003f5c13d00801e081401100199c8016080094322387880540213f000f608003c705c5448084080101f029cc480120800049068cb881ee60923c017208004cd0ab34881d001b2480006080033d006704805e1a9d30000c76c5780002080096b00f7f48048077e940004024a14000e06c0a0004e080112d056194803c01cebc00220801d71001fc8807e080023b0ec61c80260803ae1026a408016080c2d5002904803c04025400fe334720034208003d100f2b4802212c6d80008022cb800222b77540036080002b080004306ae1900ae080acf1000c3c80c80220cc001e0290500010103a700048080015d5229c080200801db705d4008016080472f0013a48024,
  0x8007db0457c88024088440000618c78c008c0f130c0064080152b0032048018219564007e0800abd0210788018080ad81004d28800c080061711346080201bd8a00048a5d4f0015c08012df2910e8819208045130051c4840615d968001a39b2b40270543bbc00ba3e53a000480803983000890804201d41c00280800277080040f0087250002080049d004d08803a0ae414000642f61800300815bbd002778801e0813bbf0000fc80480800e3b0196d48024080316702646c80480800c8304e75c810e080321d00376880b00804423001058805a08005170800647006f95007e0553a804387ae768001e08006fd00c794802227b7180006081044500441c806ccd7cac005a0821475000180801a0fb1f40022080cfa90009488080092068002808088670056b8803c1d04c0000c48cc48000c0801a2f013050801208037a9056904800c1c14b40030080127d04eaa4802a,
  0xd80a8008a094eb490000248020080136d10d0b480420800025134c00807c08005815d67c880260f2a040012563d580036115474001c027e4c002a0801e4d045ea08008309010000608018490059b48064080138100ff9c80b40198e40006045f1801d0080e7f1000d7881ba08005f30acfbc854e0868a0700003880040802e2501e210800608004d5013944800e3f8368007ec997b400460800c250019e080f008037f7004e00802c08002dd0108e8803c0800355006730800c080215f019738805e0803b7b03f2ac801e08001fd00ca208002080025700a24480343ec2bc000c05046c0012080067902f4a880140801a210025908006501a9400521757a0000e080c8f900290c80c40800bcb01f284803c3b919c039812670401ec093434012c02ded400a20813df90008e0804e01ac2c02260800fa7001d58800208054df0141bc80120e30b000240422380040,
  0x800449013060808e080997d00825c8038a82d4400240640e4004058b92401bc080349700741c82a6080635f00a1b8800e3da08400120807897011ba88012c8e2f400660802159000d58800c080017f05ef40801c06c978001e080455300044480c0044eec00f60bb2600030080042d2d1980803c080007108001b118f5e9001408097f7000f20819608000670ceae482d6080404502f23880080807ef700c928801e080267b000efc8028080002b0c6dec804a08006410352e8801e1a0e9c001e0804c7900aba08006144d24002808019fd000c3c80480800e4b002db480c20220900364137b68008c694c70006405b93800240801fff051f008078080075100c0f08014adef28007053a138000e01da1c004c08007c9a506cc8002b17910001e081bbb700010c806a082033500144085820806ae101f0ec8020bd9b2400122547680048116f4800043f90c000b4,
  0x51ec6c005e080041b01b54081041671e8006c080132d035d208154080f2bd0025688264031e30021008000891285b0800630c45c00fc02f4cc00860d0640000608063670108ec80700818c7f00015c80240737dc0086115280003c0801b250008a88010080091d007bd880360800b7b001b0c8078240264007e080059f4f977080740801c130069e881840801615205920802a080d9790001ec80ae08000fb09dd108018080933d000540802008049b50008808024080122b1fd768803c08005c9005b40801610000f10f8d6c803008069d300030c80080801933008d5c802e0ea91800440932dc7000040816e0801bef0098cc8552080c07d000140804608004c13aafac800204caf0001208001cf0309bc8016080421f000420805c839df80004080026513faa0809846c2b0002203a8b400240801319000ec480540813b2b000f6c8036abbd30000608004eb006dd480540800d6952c824802a1a8c680014,
  0x852fc002402e3740072081ed97001038812222c55c053a0890865000040801201bb84000a236ec8001431f7e0001608000e508001330313150008127154004608022f701de98801e02eb6c004e08001c10800335015fc100660800151080016f039c9d004401c9b40130839394000c080d3970001ec807e08004c7004c68800201c47400300808bf7009de4800a0803143016f8080121dfd0c001e0805617023d6080240800be9001ed8806008002834d3e38806860d28800a608131ed001284803608016db01fe9083200807b0100121080400800679002f70803c2b16e80002021b7400d008007090183848036050718008a0806bdb00f4ec819e0525d801dc123a40002808363590002d0802c1c023800b2085e54f0000548026080585500110880e408007f7029f208046080017f04203c806e1dfc38001e081ef25000134808408153550000dc80163d37e800120223440014,
  0x82db03000050801220cbc400046bf99400960801b410069d880127035b40012080326b01119080180800083242d0080c0080cee3000180807e080497300f8ac850a082cd130000f08104080017b0f6158819c080042707029080480460e0001a2b7a6400760e6b8000784cf29000140739b80006080154923bafc804e08022db003ec080060801763009d0c8004080c7c1001b3c8020a09c8400060a492000966e12fc00de5cd128007e08abcd300004480100acd87100000c80060800c1100dc508002225b2c006c0802c57000eec8094080bd4f00045c837a0801c3d1314c88040023d78011608010b103febc81d8080281f009d2c825a0816a5f001618804203a5ac001608014b700dc38800208319d50000a4801808018d1001d44803c29e3940088081c43300054c801a080481300e0388034081c5910000c08066040014000608006fb003228808c1b053000120802a6b01725480c4,
  0x8002c568fb688170042c3801360a146c000c08012bf000cb48006080040f010d8880500a2e18002208114c100045c80a80cfffc015c0816a9f0003fc80aa0800a930647088028080468b00fd98803e14ae2c00244675b40018080571f000d7c808a08001010117b0802808026350cb34081980800d4f029a30814c1c5f98018424a6b0030608042c5000d748038080f1fd00032c803c080a793000254802a034af80022559014001e080110b0a9f6880066063b400c20801e6d008fa880640800d8d03c7b080a8461e800026913e940004352734001a417508001c0808b09010ec0801a08007c30059cc814808d24c006e068b60026808375590006f0806808000d3528680811408349930005d88174080e3e1000230804608012d10249b480442fe474000608008210108d0807c08012fd001cf8800206601c004e4944f800665cef7c00de08026830b96b08030,
  0x2d05000546792c8025202a6f4003408006b903b22c80686d7fbc0198080047f1d746c8052080032b00d7888092da03cc000a19c9e000b608002ef023efc803a0800b4765acc080c812d63000220805227000a74801a082c3e30002a8805e08002e31690ec80aeba0f6000980800161015c70800aae432c000c48384c0014080093541f11480c689675001c20800cf747ad4c808e316ad000486bd0600024080356f0334c8801e080f0e900120c8026038a5000186aa12000167d04fc0080af88b400de081068d00050882040800f7f003c50810c080d99f0001f8800c10c5c0003e085a24002a08004bd0da9b0812c4b972800884f8af800260800ae70bb90c800a080469d0007c8807208897cd00005480120801b9104bd2081d008039dd00d780807615827401460801c8d0019a880a242da9c0066080b23f000428802e8280e40042,
  0x806023005b4c849608002dd00c93080060800b7b00795c800e09bc48000c082c8e7000230801c039b58020cabcf8000601e9f40008e080263b00a014800c08007130088448096080059f31c320800c01a8680006080e875000ce4808608002a1061bb0801e0800be127e35c81b6056ed8007805b718004c0856389000300800c080d159000ac880ea0800d2d001e24801208014cb05b8f080120800e0900111c801408083b9006b6c80040801615006dbc80b0733994013e2072c0000409a246300001880420837b6b00072c804208038350005d0802408000613116b880485c07a800b40fff3002d00234f000080800923708640801e8647b400be0800b290038b8823a5ab34c005c14fc8c00060800d69049f9080103f915001403a50100058686580012035d540000c5b9248003e0f24bc003034cfac0012080071f01aba880220807a050018b4801a,
  0x80019900e958800c043ad0002009967210000108030022b500018080187105e76080580815893000b108026080047f00b2fc80e4ca80ec002a3fc2a8000408000c5016a40807209ace9700000c8056080011b080014b039b51000a08034010322ec80420804b13000ac88026084a13d0003ec81a84d53ec02be108a80003606a764024e0b6653f00000881ce08002e3034b5c803ab1d218003c080065b2de610802a08014590b0f04801808006850027b4801408003a904f34c804e02be68006604a804001c10e24c001e17b36800380805a11005b5880600803a4b0288c880b4080010d5e7f30802490d8c8004e11f20c00c4081228f0008f4822e0800737009d98816a08009550177ec80060809e510001b8802a08000f102af64800a08002691b9b408024161a7800560809aeb00064480401008cc001a01d6980010080247d034c38800e0dca0c001c04e48c009e0801993001e288216,
  0x2bb6c000e080163d003118804627255c0038080071351d21c802e08000a72baca0830c0804937000ca880120808639000a448086081251d000158806c03dcc000480f46900012080179b076b74803c01e06400340800af301d364837802f97c002008062d70034b4808e08000f1017820800808071630046d08012090a9e3000014800c08011f50100b48058080e48f004d94800c391bb4012202be98004e06807400040be344003808007cf0d91fc80120800119158570802a080064d003854800c0800acf038ac4801008007e14aee848038581dd40006080154900fe38805e4ecaec00360cc96000aa61370c001e0821fa9000fd08006080187d033c8c83960801d3500d0a88034025a7000380802669066d0080820800a8b01028485128478980006c990ac007c080059f01248c800c02ced4002608003fb080040700a031009a0eb9bc007808082fd001d7c800c06fbac0036,
  0x800679017cf4818608d1e2100006080f018cb4000020800c2500dd5480660800f31000f70800603c2fc001e062038002a04789c002a08057ef0003808052080011508001b11004c50032832fd8000a081907b0001148032080ced7008f0080060808d71000ab4802a3df2e000421b8b1c0040538aac018c08b4c401ec0b0e8c00080b3684004608000ad107190806808147410003408006081a4f10019f48034081523b001be481621fc42803f8080079d012fe880a20803f7900598c801c0e49e400200ab37c003c03f7c4001c2047d4008a080a4930017b8803c129ea0000c080fb8f0016f880302e2348005408001bb983100801a66b9fc0034080150b1069a4800c0e1e7c00c808af04000c08011a5181ad4800408003fd01218c805c0830df700006480decb4818001e064754001208003b3080042d007419005e0807a23008d3c81fa0800dff0827f88022,
  0x802f090a9fb0806804fa20001c08010a30090a8808a080157f14337c8020080403f000634800a0806ee3012780805624cbe400f666df580024080001f0a1fe0800a12915c00200815b0b0004e4802a114418001202caa40006c19d38001808016f700186880f02ae2d800a0080e46d00058880c070dd1800081f0fd8004c080341b00135083260665a4037601c81800360807b8b002bec8024049e6c0014080c56b0041b480840809b1700092c804208001c906aff08036080468b000904801e0800ce33e5d088132448bc400d60800a3d818fe88012bc6cf40026080130d0021f8801008005e72f36588018763ed8000ebb822c0048067634003a081794d000108801420e5d0001001f2900032951fbc0018089aa3f00002c802e080946900f4e0807e0806ef9002e1481ac08178790001dc8148080f635001644803c1382c4003c0800071033fcc83f0,
  0xa867c0024bfe91c002201b1e0000c0dfd280018082277b0009a8800e5a95b4006a082d4f9000af880240289200072080062fd87614800608000ef08002c501e03100440800133048688801c080341300357080020f871c000a080189b002e38802a2ae304001a0e1730008a6ce5fc007008027b3003444808409cbe5300000c802408001b70b0bec829478f81c006ed13cf8071208000f10de99c80380801ecb00109c80240800a3d0dca3c800a080599f01f9c8802a080da7b002e8c805ccf73cc001021fa5c00442ede1c000c3d4c4400040800a490028d4807821afec000e5d4b68007e0804d050059fc800608002955e1d7080280809e0b000d20808c06fe78002aca1adc001c32dda40048080b903001044801a080402500042880344e5bb000021a627c001e080120d05cb90801c08011ef00f618804a0a02a400546880fc0016,
  0x802ac5000a288096080238f039404800c2ac65c001e080008b08000e90661d9002e0ac1640056081813d0000b0809a0800359214ee480540339cc0024080b56900044480360de960000808010c900dbb080360550fc001808010e700b9d486be0804a7d001098801801c03800682683e802100801d4b063e98807c080033703b3a08006080008b18386480fc09bd41b00000c80321839c8003c08008ef008000800601f3dc002a08211b70000a080309d034000482039b0004808005c99d3de0802e08003978d3e1c80660800d1f03e8c8802a080075102f25c80560809301000c2880160804e350005dc8002083544f00005880780b2508004c081600f0000c080680a6cf0004c14c7a8002a1c4f1c00ae442c38007e084bc9700003c82d812205406d208009eb002a988006082801f00006480e804503c001e0808563000fc080440800557026728802209cdca100000c801406a33c0030,
  0x80080f00a1c88036080995300820c800a462f18000e023fcc0084080224f087c8c801c0801e3d180b1c801e0800ed138a9908026080647500a1548022080427d000c0080860800f6b06bb6c8106080392f041e3881c415e2a0024a52647c003608001a303f12080120801af3002274805004b9740054a1d9a4001008001850716c4802a094080002408004630e28a880680a9e5e9000008801221cd0c00940800713090b04801403911c013609a890d000018802c7d64d000c00801f4900b510805e0804e2b00138c8074086f15b00002c811808048cd01233c80360805e2d005a90800c04fa88004a08038a70169c4801c114fe400080a141400a86b46c400ac0808ab500d6ec80c208660eb0000b085325899140024100001dc92ebc8104080181d0076ac8022080128f0197b8800e1a761400f61415f000900cbe100070083b7f50000f08030156750001e02157c003e,
  0x801a7b000a6c80e40701fc0012080078d1b03e080dc03d54800200273f8003c036010036a206ed4003c0824e0900006c800801eaf4004c055074010a080e8e5000cb88120a594a8016e21aab4012608006f12494c0808808089b9001f5080720890bcb000024818602d54000de080009508000bf0bbb55002ca880fc00100804e17000ef4801a0799780016080028100c27c8032b39b18000c0808851000790803c0800edb03d558801c221880009e08002e3006824803a082b5c10002708066020364002608316e7000598812426b0b001b60802ea5073e3c821608121f70034688066080008b02afcc8008080327b0111c480660800a8b00383080640815cb5001c0880140813865003a4080d20800883018a3c802401a1940030039adc002401be140042080229d000a28808e08cb1401e2080fe63005d08803a0800f7f000e64825408032c9038cbc80181d69d4002a,
  0x800fd1034e44801808160f700038c800c0800af30063a4800a081cf85000198801e08002dd04113c801e08001cd015a80805a0898ec005a1c28b8001208007b5016e9c808a0801db7000d2080020814bd30007cc801208014e31b6f98801608019970c62ac804408027a700076c80120801ae306e62080460800425007e9c806608018eb021f4880b4080059500a6e08030022bc0003c0801b4f01e3a880ae08125990001d4804e045510002a080f8ff000f6c808a080bbdb0018d8801203020400c0d37bec000c6fe55c002409b31c300000c801863222c01140490ec0006567a8001320801a03000b7c8162083cbcb0001388126081a7fd00087c84282f857c00460a0650005c08010af001e38803c0818a5d0025008010162ba000085e9e50003c4b81c800040800b7b0030f08014046eb80028775c380008080ee0f0017488016080789500153c8024a98d2c00240e68740080,
  0x2f5e0003c0f2dd8002c33c3d00022039744009c0800cf1090054804836af74000c094bb400442103a4005e080017b0184388042081bc55000384802608008dd0214d8806408016c3013c50801a0802653000a94804c080108506695480c60599580092080a8c7000164829e0805437001cc88050111568001c08094670001808006080035f0101c48036080236b021b288006080526d000a74806602bc50017002153000e201f4c4033c090a4401321768500020a4f470000c080149f0055888028134b68000808006f700a7f8804e32d89c0006080050b126250803c080a8d7000688801848fd880040138a980006080e50700159c803e0805b3d000320800459020800380800133011c3880040800a9903666080320808a4900683c802208000b50a7538800e083ddc008a0801147000ed8814e0ba63c01f4080c659001f3c851c0802501000b8c809c,
  0xcbe440098022e94000c0bdf8c00280801073006a748062567e2000be0800191248a3c804808001bb428b748008839dbc000a01a1f0002011dfd000360c79341000004807c52212c006208003e50057f880180800167028e288094080003d08000c10529b1003808157030001c080220804e670006848066081d7eb00045080a808001e7080025906e5e1011a02007c069e08046e5030b50800c13d91800540800713013f708040080e329001410800c02d168001e080042d01692c8048080faed0004bc81d60261e000060800a21009ea4800ac33300002a08005c903d20c801e0801b830444308008542320009c08c441b00003880580f7ed80002158494002408003f5c4f9b480360800223123c4080400a29c00024cfb0b8010805e848003c02781000200866c4d000190831e080b07b00b1c4849802a11c00e4052484008208027c10d31b88002081272500020c800a,
  0xa324ec002002adc4017878984c002a08001eb10fef08050085579b000050801c080078b43c33880320800eb90035e48010080568f00036c80060f46c8011002a6f8000a01c08c001a08098dd00392080601d5760004c080172702b368800808895550000e8802a12a5d400400e34fc019e08006234842188032080055100ab5c80360800a3104af0881ce0800949056f3c8562289758001208261eb000ec4806c08002572790cc80020d6808001c9503400020056900004e0739b4005e08077b3001098800c08073df000210802c026648008216d7fc00200427ac001c080444b002afc8002080014b314138805802e818006804ff280064080047f04e8108002086bb6900010c801201b1a8005208022bd000e0480620ae0e0022c0806901017808821e080037767622c805808025bd00207c80e0029adc00a60c5bb001d62a04640034,
  0xf8cec01a2022650000c08001cf01f2a8807a080df09003974807e0807a270005c880182aa7f800281f02a8006c45b6d000240845601000228806008001bb03d2a880505c91380004109440000e57f9dc0016081159d000a3880ea298df4001405e7fc00d80809aff00bf4480400805945003474801e080011b9520b0807a03ab740066082726500007082c202bd1c0372080015d00bce882489a8248002e02c7cc003e01a8000010da9a6000365f12c40014080269f03f58c801e08002810182b080122be8140004211fbc003c0800fd9002dfc8056080157f009740803408016070fe9b8800c08001331544408080062bc0008a080007f08000a3148fad001c01acdc00f210000652afdf0801e0800a63029c5c8012080055716bad0807e03314c0024265f34007c080385300066c82b2081014b00117081681ebc40015808002ef06e350808e,
  0x58ee88003808000c508000df19da59002424ad300004080078d001f38800208002d7d88aec80044fd2d4004e0800b9934a88080300295e0000208012df426e3c808404f564003a0800751056460806008005cb58c2608014080aed100086880040801da718d9b08048080166915402080320803c6b000e2c801c1077cc00481cad9c0092787030014a080019908002230105a501b0033aac0352080110b0072a881ca0f8674000a66db90001e08000e30f2814800ea3a42800a0035ce8000809ff2800c40801ebb01d5e08042080425501e7d4803008084ef000dbc8008080018d03bca480160801ddb00324080560801ca3006e74805e080298700ed7880020800c6102a87480464fa208005a0817d0b000714801ecf364800549a3e30001e0802615004884804aa3fae0011a088c4eb00002c804007f554006841275401c05edb5c00081aed24007c080007f064e6c8320,
  0x7a8184001e1692b800540805435003e20807001998000140830fa10001d8800a0801999003f3c802c55133c0024080358d00179c81020803865008ae0804c03703800060801a210879b4803608007130a035080f208055fd0002e480dc080010d080017f06c2dd009608000ef0b2db880480f8b6800f254dda4006a0805a1100078080aa14c56c0016080043f03f90081100920ca90000208190080075502e5c0800e05d35c0180128c5400240805cd102737480240800ad92d78ac800ad46a00004e080329f0006248110080023300ab94802e0804d27007ff880140809c010058c0805a080061f00256c801609a02000063d482c0068080059902758c80f609fcd7b00000882c208011d1003924836e082d175000a48802808196e10001c88030081827100205880020f712c002a107990002208010f1005f04805c09a75e900001480ac080899b00053481a008003f5006d6c802405902c002808000b5105a74804e,
  0x80d1ff0017d4802a317b7001240804c9900fb88805008170e90000e88022080010701856480320814953001060806a1598dc00082182640034080b131001d1c801208004a909cc30801202a6840026080002f091940802e7c377c0026080090701002880b40800265013090806a09bea4007431a3cc025e04f3a80346d2678c01e20800ddb34b1d880520376d4004208003f108003f50159c100900800de70c88e08078051ab000200802a13034f70805a22591c009644bed000100800c6d0c07b0801e08003970682a4801827819c0012080ce15000120800c08039fb000468808c08010f1001fd0805401ab78002a08003e5ceffcc802208044fb03d05080380fd4800034652b48007404eb3000041cec780026187d2401388a2a74056208019c700421882120801ae3000c44801608d8881000018808408002870c95708060080102b06b490801e08004e10308f48008,
  0x80006b08000df02a541001e021c54006608002efdc16e8802408002cf019050802c081e547000998803c0800fd301456080280801223002310801e097e7ad00002480c808025bd0030ec810c790d640020080edf1005e1c801208023b100db08801209e5fc0022080022310866080c602b464006208013870504b081f208b38bb00004482a00800a6f010dec835a080115f0630b8803ccc310000221035fc0012080033d16c7b8807208014d50069cc801808032b3000d74801806dd6400141f3edc000c39188c0064080d727000174802c0800f4d0088b48034080868700954c801808068110013d4805a0800df3001e188036b68944000e09496000700808351014ac08030033de000840800fbb01ac588102080436900e88c80560c6e4800540800bb7008780800607dfec0028da11ec0090083627500044485e409680c00a075c3e4005c04bdcc00340ff2c40014080139d346b3480d8,
  0x212668001e2a18a4003c08006173759ec80a20800097154520801c0800683041028803e07567c000c36d7d40112080ac4500ac5084ce0804b070369b4814607abb8002884cd9800140a2fee90000108042080003d058c3c803c06d63c00340845ff7000054800c0b5a94008c080bab5000224802408001af00bdec800a0965a00026314134002408f80cb00004c805a18c53800280800d1f002778806c02dc9001b80af48000b408007c30e0d28806c08005cb5d0340800ad69b24000e19f33000462d1d7c00540882261000024801a080a22f001a78802e08001b712512480988676f4002808001e701785c800c0805c7501f6ec80360804451001cc880b0424df800d208058bd01d75c82a61948b802880800c251b8078800a08015c100eb8c80181b15e400240800dd50025bc8048295bb4007a89f498002208111b300014480cc08011c5000cfc801e,
  0x8004631bfee8800603bd54002408006cd00429c807408003f101488480bebe41f0009e2daa2c005e09709800240c8df0000e0608bc00160a46e800684dbcd8003608a252f00004480063d61e000160807bf10057e4802cb6d6dc0042081e1bb000208830408000830227d081880253400018102eb000521cee7c00360803bd100cc0080060872faf0000b48008080f0d900653c80180800f250ae854802a0800fd900c4a0800a080066500248480748aff5c000408a36c100009c806808912230000348060bd7ccc01c601cec002c007664000124840f400dc0800083b0b92c80780809b2700585c80787615ec001e08001670209b8802a080067facbe64803e0803a79057778816c02da20005004a48000160800653002724809e080010101ef088042b6a3040042080064956167080542f57c8005e0801cb506bcdc815016f194001a,
  0xc0424001008015b52505e48066da1450000c0800a970bafa8801e080052701323c8092080107327ac18801822cb38001268632c00700803c11001f74802c4d26ac00240e4614003608059ed008b4882fa08116dd003c6480cc24f484019608015050016808048080089b09a1708030080a6250004b080622afc2c03ac054c24002c08054fd033d1c809c0874fe100004480060802669001e58803a080c9050019bc809807d3e400460803059000a98803808001250694d88016080157d0019d4808408001330534b480c8080f373005df480220802fa5000750805008637cf0000b0800454e3280006022914000606f2d000180270c00036080352d008cac803c0802dd308e05c824208001f39788a881e00823e803f01a168800700801da5002e68802a09db88300000c80740207dc000408035dd0667d4802408008e905af9c8024086694000e064498001802a5480028,
  0x9a987b00001c8046080e8bd0003f080ae0fee2c002a08036bb00a9e080083485b0000a080125300138c80480398f4001208004ff90811880560276a400180800de701ca9c802e03ce70006008171850001b0803608000ad08001010188c5001e080016712d1b8805658acfc03b4080297500406c842608014210581a8803a080016707e5948084085ffdd00027c800616f080004806b8b00062080020b00931c801808930590000bc8022080335b003ee880501cc5b8002e04434c003608033cb0035d080420810975001a1c80720801c19024648806605823c0002454af8002a9f4fb4006008008e12f740c80364e2788004c03930000141000025bfbeb88004080abc1002e50801e080e6bd000dbc807808031d503f33c808608030d10922188112080017501b8ac82365af1a80004040800005c053ff8047808016af00da88808c080102b46d74081064f0524002a080169f07c0208002,
  0xa7e98001e93629400020802363123bf8804e080735b0042648064a6c38c000208005b34fc9f0801608003f502a2348006080033700bf8880320800dc908b1448040d3d25c00148266dc003a2c48b8021008003b300be68841408025cd015210806c08005950b1cd8841c08010c9002fc0804604f89c00080806079000adc80044bdac4000e08003d1080040f013401002a033b6c000a020d7800200804801004328802808003a93272e880440cd2800018089bf0001c566718000805c5a8003c0804c550009b0802a080025100d48c80a627ff90007407c318004c080298f000c30801e080828500227480b623bef8007e080096b2d9ddc83901f543c00de100001d3364f0800a0801b3700696c806208010a5003bd880183958b80036080ab0d0005a480be055800005603772402e29b9ed00012080112702e964804608000a304dee0801806eb50004a,
  0x8001eb1e486c8048084dd110001ec812c08008335e7e2c802a08004d500fa38800e083a1990001948054080285b016f0c802a34d20000280868a55000210802c04eff8003c08161d70011208016080006b7f443c801e0800649062b3881200ac7e8015802a03802500805f8055a08115f900091c804092f31c00020214d0001e58b844000a080003d08001850f23a100120811a130002f4803860be1c00300b5a14001c080016f09da9480540802a6b0010748062087e7eb0000f880343cab60000e080089fb3d99480162cc1a800961b98c4003c175674004a08000b5c456a0801808753a90000d0801008023b1001530801e0637bc006c03b16c00e64bc61002580800053033a008240212f80027008738670001a0824601df0c000a08014b100a80080180804b2501a790805c9b8f48006c080021d00a9c0801001e2a0003c900d6800143875800004,
  0x372578016e0802db300872c8064020e8c01ce045df804da08008bfc62bbc811004d6b400425766b0000a2c97b400900ad16c0042080013d0352c8801208001372e2e7c80020a2ad000280800ad98e15208044080384b003448800a080260f009c0c80200804255007364802a22b610003c0343180078081202b00284880e408007551ad100801229071c0006bdd9d000241f1008000a036aec003c0198fc0098059cb4008808051170015fc807e080005908003b305e2c100182bacd0001e0800e6b00a5fc805608045c70003b88118027408006c243960034e0803dbb0350f482ea08002dd031c10802425b68800a008001c90b3cb8805a01c8cc00200807bc700020c8010080038b0ed354800c0800949120e9480120800425258fd880380807c730023f8804e08015110abd9481d4915b540004080143b0365f4800e080012500ec80800a043be4000c,
  0x8010f300eaac80d895e4e401de140e98000208d1f0f00008c80180800151056f9c80180800509005c0c803c08086b300070c806a46a8f8003010000a3037e18805ab45a6c0012022a10004e080914f00098480140819085000304806a0800293173118815008028670044e880b60e6aa400060adf00000407540800260801b41000c1c80366fc1c0019e1120e400400801c4f1a6cdc861803545400080b0a2c004e672b38002208066cd01425c801408019ab10081c8016080015140305080cc08008512ef8788018080ec1b0015d88002805a2400220315000006057dd40030209634001a0284e00004024a3800140bb1900006080a9310047b4801e080090724abb88040080378d01c008803008df891000078805401cce000bc080ad53002b588064080005908001b7057061000c6262c8005a0802c570073bc808c08013070132ac801e080013908001c101d201006c,
  0x58f280003a07f5fc00aa08004d5003c88836c080016108002690148a1007008001fd079e00805a08014bd07e234801808053990067ec8036080089f0054f0800608c2740042980760002c05b498007208004550253ac800c937a9c00a07a7dbc000e3537100078080016f00f88080c62fa494001208002cf023870804008ae10008a2fc9f4000c080636700050480ba08087470013b0853c1a60f8001c080013d01cb0080189cefd000500dd2900070080c5d7003e7081da39690c00680800f67002c3c800c03c79c004e0805347001078808485ad50004c08017f30045d880f0085011f00016880140800e210018b08022c7988400081000011c2e2f48030080006b24e7bc801e080277f002080801619e60c00a808006cd0a6eb48044219e5c004c05637c00082bf294003063a36c00160800dc70052c8803e25325c00723d11f804f2,
  0x6d93680050081f3850001b8800a080007108001a306903d0030051714000c0874b870000b4803c037e24001e0bfdd800182efbd8000819017800f601f73c000a080050916e618802c08dc67300001080286359400048333ed00054080007108002f50ca099005c03e03000040800eb9245d48803008005cf006fd8800c0800d010c6990801808023c503b760801e0641dc002a49fa70020602db0c023e082bad70000d880f21704f401cc080fd9f003e04801a0817dfb0006b88016058bfc000c0800d8500540c80300c3e1c009c7e6354002a0df278024c050df0000601e6fc001408008bd00e5b4801801cd0c000c0305fc003003be6400460800aed0facc880660c2844001408002a105297c805402fcd40076080ec6f000f608024080329f002e3881080818be30006488224080259d016a808018080380500211080ea085c92900025c807e,
  0x842d9d000114804e0836f8f0000f0802c0800a819b9ed8800a37de74001208115cf000180807401fc8800041709100066080002906d58480780ff24c0024080098f00279c82660823d370002c081f808018c7087f1080f0080041901b9508088080035f12102082300800d8b3816808010319f2000483f2f70000c080e363004b488014080690100f7f08010198390001e08000c509845480140805e8b009484805a0804d0f0020a881c208014e704211c808a0806065000740801601dc04002a3bff40000808008154a89908082080006708000bf069b05002ac5e1280006019ca40002086063b0000c880120800d2100178c8042080079d71062080780800a670195d0807e440ad4034224a0f000220801d411ada5c80060800fe900282080360470dc005a4e6fc001dc08028070218c88370082b7750001f8804209eebc002c080044f005a44801c019fa4001493192400163f9fc0009c,
  0xa5e97400b203aa88006c08013af35a2a080862d17cc001c0801db30933e48042080425502029880563ad86c00b4068fd4003a081d12b0005d0806008041e7004d1080d2154674041603c740000608003ad02452c803608064db013c4881cc3ca830009c080035933f7988002bb7da40028031f8c00207b4b740054088634002824935400180cdf5c005a1d9e98003c200430005008003370081d0805808000fb01d4c0802a0a4052100000c801e080a9d900aad08006a9152c001805c19c000208002ef75cef080103907b0001408105f100282880120800fe90069c4807e12c7e8003a06e2ec0422080029503377083ae080f60d000f3480e2080164500c69080200f3430002808001510800167020b21013a0800d03051664806408068d7000534804a0804723009af0800404d4480074088de0004008016e5002d608026080014b02c4348034,
  0x8090af0081c48094c3306c0032c1bda00004081d07b000678804e0800c6d0017ac800e08002b3027b60807c08001c904129883020a84c4032e0b1b28005c08246cd000f1080280800641b7d200802411203800fc08f1c000240bf628001a0424f40018080189b0033bc804808a14c001e08032d1033388804608017a500bf7c8036870b700078080010108002bd072a2100c808003ad0562908030c4de9000d0180ab00014080080504a588805e17a57c0012136d58000808036bb000cf8805a08000f1080051101b8150004080017f053724809e12a3c0045c0806fb5001f4883f63ec91400240de614004608001012743c88018080015d052f38800208096a700250c801008058030004ec80500800cf70118dc80040802d89005cdc800608d5400018d7bfb00018080107b00e520803c080052f03c468802a093ef400980806bdb0059cc800c2d34ac00040345540074,
  0x2913801180800fd900d758800e600b2400240cb3fc002201e4e0003e081ac470003ac806608038410164d88016b79b94000eda22100022080017f01aa8481ce0801a7b00eeb080901638300020080230901e370800a1f127400e0d2bf6c013c08023d50157d484be3c6ea8005809d397b000018800c08024df0018c0800808002770800829005bd1001209fed4003c080010f080023b049715001e3d493800341660b001f243335c003e08087850127308028080471700054080060800107065dfc800e0818c2b0006e88024082fff5000310805e08260050001d480263641d8006c01cf100024080041b080049d003a1900300b3e7800be08033410014948014b9029c010004b6e40086084f69700003881180952c8015e2d235c00b21e598800cc0808c270003308038080002b080009d07ae41007208461f3000044803012326c006008021410149e4803408a927f00003c8014,
  0x800223037b788018080017b080017f1a1fd900382ee148004c0811c1d0001e080141736f8004608001750e35bc808ca511bc000c351f2c002a0286280012082cfe300016c80480bb9a67000004808a0477a000465d3ad4001e03a00800c01b3fd800da0813c15001354834608020b900d638802c080034700c2c0804027a440003698aa74047001f0ac00060514180006080223901e58c80160247b0003216e27400340800ad9003324800608001d3027ee880080b0488000a20b91400ccd7d7ec003e080e0f3000920809008002dd00a1808006092df4001c08002e3017db4803c0a40f40024babf7c001e08169490000c0801e0804e1d02a3fc8006a21398007e4b56f400840801ca3199914819a080016f0308c080e4093b480106080a4cb0003b481e810cebc00dc08024a10f666c80fe3d4c1800040805d190004e08074,
  0x15e250000c08000b5083e3880420807dad0003fc8014080033d3f6ac4803a080012502b1e88036080148d00153c82f00829a290001dc82020331c800140802b9700862080045b25880060080074f0b36b88060971a180018909648001408000bf080015b049541004008002590735c08032163574000a553ab8001e08003ad01437c8110080444b00415480240e9854009a08000f131fb308276030b3400c2134080002808009ad39e0d0801a7afb3c00121da728009408016750011d0800208025cf0feaf4803c080064700b61480520805705025fb080266e8d6c0066080031d014c48801808016cf0013a8806608016af0c9a04802a08084a9001618803407a4c000ae026ea400ea0244b000841ae008038a08027c500675c825a0801237001dc0806c0800af1003868821a080279b0018b4807a080ecdd001040800c09b138001208027d1010a54803a08013c303c0308002080009501dd44809a,
  0x58cfc01000801a2f0756cc834206a03801920bdb7c004476e9dc01fc080266500263480360801e9500f0d8801a08006fd00206c801e056108005437d9f0005808009710025208044080245f010ec8801e080149900bfcc807c6a0d94008c879364000a56eab80006021e1c00540b3364006ca199ac0002080150b00866880e438f5600096769144000c0801ee3028dbc8018c2a01c00220608b8002608005d100337c8066090acf30000108226026a540074540bd4017208003350082388036080010f0243cc803e4749500024080092515f06880342b8d2000482b3b9000240800cfb186e8880262f4b140034ca8744000c08006ad24972c805c0a900c0060722d4c003c080060d7478a4808441caa4008a080166f187c7080d20805fcf000dfc82fa0823939000178800c042800001008487310001e08048,
  0x5e2a0003608003d14aa55c800a08008c310116080360801e250095dc80bc080016fbf4154803a08712030000488024080013702664083e401d80800c80800fd1007be8804608114c50003fc800804123c009a0e2728000209ff2c001eb2f3780036a32d3c009a0981ee3000018802608ed407000064800c109894002e09f978003c0805b79000600801a080130d1eefd48010167e5c005a080080f696798804a077b7c007c0800dbd001aac8024080363b007adc8032b035c0030608047390009a4800c392b3c00283bfa9c003e2128f0004606e694051208008710b3f6081ce082939f0000a4804e0811299000938803a99342c002c03415400100844df50002c4802017f17400040804f2d0149f480121427700030439ef00086023e5400040800ac105f7fc80aa08af680040025338006c0801b2f0377d080500800095080015b042591002a,
  0x81eea7000a8c800c080b71d00b2ec8020187f3c004cacde740008083ae9700047c80220801e170b0070800607da0c002c08002230a924480100805a110007a48054497e2c0024080037300c4148014080d4e3000aac80040807e61000204811602260000460454d4002a08002930089a0804205d744002c0801d35025dec8010080014b01d5a48038080260f000cec801eac8508000414d0f0000208182e10000dc803a08000bf07e34881b0080077909bc58804a0ca9f0300000480c644d5c80228176ac801ae0805b6700048c830208002230e4ed8803c546a30002e0df05c00e4034a64000c08000df2a1b24803261085000120b242c001e08010fd0847f0800a291aec0002080003b080017f0476f900360831ff70002248040028f740024a8a3bc008a0807187000810803c080078d87cc788024a11450002c04f3e80418bce5a80030080358f043c088074,
  0x230d28001c0801a0500c870805a01f3d4008a08002cf02b0988014080e1f7000be080b8080034702b710801e74ee5400240802e3f06462c802a080006509f6d8801a0800305010ec48004096d6dd00000c8060080019902a78c8036095f70001224929400fe0201b000603069700004080010108001390104e90026b66fa400a625bff00278080a6ff000dc083060d0984021c0d42ac0018080874700377c8082054dc8000c08124ab00465080721318bc001e0802b690029108080101330006a08023f30040448090080441700d70480327b6a58006a6ac62c005a08000f1080010111ae11000e22952c0016b27c880044407a200028080abd3005d3080504e03d0008e0800b23ac98cc800601e70800080832bb500017880e801abf800200815eef0003088058042a6801b2c60884008a080095f1ff7808016122094014605c78802da,
  0x1abe0004205e86c010e1000005b892008002080fc43000404801e483040001c08001c15b83a8808641b1cc000613d170000c299f6800160811d4f000264804a080098f00ad788048080151f03f278803a0800a85012c6c8006080419300e958800608001fd8ec7f4814cc276c40016080049d0800599004bd902c00800eed57eed8815a02f19c010408057010058b4800a080eae5003258803808001f7399ce880040860c23000150801e028284006008056d500155480120800167100a70802c085f345000058804208003df00da748036080023b0eda188030080394100147880960805897000e24835e08140750000c0800604aafc00021cd450001c081fe7f000c48802c0801bd70135e0802e080af330001748050030964005408046d300347c800c08014cb02893c800a08001eb15237081220833f890003f4809a053fb8029637a7bc000cd2022400240d001c00cac6577800684b126800f0,
  0x15d31c008e08000e503ef40808430d1e800120800611011604806e08035bf000508800c080013d1c65a0804c080155f06ed488050049598006c080267b012c70801008031ff00795082840852757000058802809a32c3000018804808016eb1b799880bc080429d043ab08010080961f00123081ca083e8401fc0806d7300ddf480680edf8c00602849fc0022207bd000ba0804d59003c3c806e0800b51001f40810608000e9027d8c8012673950001808008bf823c2080800421600048065110003a080038b0800511007eb5003208002090c16a8801001d5c8005408940e10000308008b0afe000180468d0001208001bb01691c80580801d890dbf2487800801ecb05d714804e1cb900003e471fbc00666c1028000c124ae00042a408e4003069b8fc000a1b04f8005c085bb000040340c8004408003470aaf6080a001bf6000bc4de2980004,
  0x8015f7007818800e080a3d500016c801e08009f70d3600805e19fe5400ba0833a7f00009080d208026ef0e0ab480ec080248501234480961170b80504088200900002080840800f6b0686c8807c6f4fe00018080002508005e7091cb10024056fe80018080041b003dc880140e3e3000040807a15000be8802408b200006008085d5000240800e21e6e400220266a000480450f00024061698005a01be04002a080f89f001b00806e08063e90005748076235fc800300800b1b06bef8800c036240004a0801b25050b1c801caac9c4004e85ad18006e0804751000cbc807809878d9000014832827cfe4008c1141fc000c080041b04fd6c803008006b90027348016047b8000e4080017f01258880241de3500006080011b0a74cc800c08004cd00ad9480567dde20002a081a1f10005b483ac0802849013e848030080161b092ebc8024086c48d00009c80261546000012,
  0xaafa800f60802e2d001e7c80f6027fb003ea078cc40198b4e614009007715c000408146f500153c80240808911001f14803809de59b0000148028042e64001e080008b08000e54277a100302280c000420934140006080065301eff0802a48fbdc00120801f010047b8802008003b30743688016020ab400d811583c000c2f99c4027208041350006208022083ba430006b48012080c9df0084a88086083c8f30002248030080052904308480460802d71008f4080240777d800aa04c454032208000ad019320810208090410002048114259fd4005405673c000e0f3190004c034bd8008c080008302f14080600c65800058080003507f7d0805c080160725fd68802e0800fb504716c801e0800d2d0070808026086aa4005408b825b0000348078081b133000cdc80582a92ac00720977835000018805008002f50800557008889003008088d300092881b0191df80028,
  0x8005f32d5fa080c808001fd51a270809672eb2400480f8114001c0800a9918c9b48018080132d018a5c800802705c005a066f38002e0804b6d00036c81260800823007ec080b408005655b6fc88050080002b064d38806ccad32001e40de9780134080013314a490802e233ff401fe08017bf28678880e00a74dcb0000088024081124f0008f0800624dfcc004e2d2f78002a8b7354000a96abc00080038e40003a0803037025b0c804488d92c000a08005cb002bb0805c01f1f8000a080882101109480020800709144820800c08095b1007dd880281981080014081a5df000670803c0854761000128804e08012c102c3cc8076080044920e590804e39ebec00500800059080041b03ea35007043c254009e0801a05007d18801e08009fd040424805e9e1180007a0729a4006a0805419005b6880845de9700044080099b2d93f880220393e4002c18a38400d2,
  0x80015b08003fd00fe11003e29ea6c004e080040f0c3668801808064c700cd588042c0821c0028100001f22caf480620c7870007012bd3000800801c1900de5080d20800b57008c448064046e84017611516801c208002950483f4801c36ae84003c080041b005b2c804e080060d05cbc8800c2a0d500014d8c4a8000c0807211014e7081e60800e2725f7a481aa1a6d7000881de3e0001808addeb0000308024080002b1272a8801808017cb02350880123aa61c004208086ef003db0807409f11800640805921012060800e0918c1f00003480400800199013a048006b9bb78002008010850013d880340800581004e30806601ba14018222f10004500800c91024ee080280afcb0001808182ed001e60806809a8ff9000010801043a550002c080118d00e66880a008002dd014178815604934400e603d8a0001c0808fc9000a08801e0801a5100abfc805608000491bf0408070,
  0x66a74000601c8f0003001aeb0006e1d5d74002a0237e0001008004e115ae008020139f4001e008008a5048e00801c0806f9b0073c880080808c470057688048087f05700002880120862fc00040800685008a24823c155b0c012608008e911f3a880240a7c5001120803e7700bd548038cf67fc007215ac58001e0bcb04006a01aad8020cace6700052080033d011ae480cc08000b3960bc480c8080149f0022ac80124ba160001023c4c00018080074f03af50801e08047dd01b90c80d80808e7300e784815e080134500663880cc08000df014bf081ba129a8c01203e846400240800029080015b15b2d5000e082868000a2e2f6c00320804fbb0022c0806c080006584d7f8809608003e500ca1c80e852010402ee0811bdf003d5080840d15c8000e22e7040006080051708006d9004be1001c0805deb001fc880840851ce900006081860b9fc40042,
  0x12f7ec000c080003db66ba4c006659b68004e183c6c00360952cd50000308050080170f0066b0802e08006cd008484806808c4411000094801c5873ac002606ee00001e17053c0088080e5a50001d4801e0800641005718800644af0c0008083f9c500013c802208004ff117528800c1bb4000080080017f00e500800a0444fc00020800f4f0019888024084f5770003208058080153d00db3080ba080eb6f000da4808a0b1528003c080199300a4d0843e0807a0f007c5c80686ccecc0088a70034003c08003cb007fd4810808009fd00735c80782404d401b60b469000c608112eb000324801488a35c0042ad05b8001808004cf19a3d880040806fd700144080a802751000261378dc000c08bc32f00008c80180805cd702cb94801e080dfd50003a0804c14f2f8002620090c002a342bc800824e4a94008c08235f3000eec83be080b2d3000750814a,
  0x8000e308004bd037b85003c080017b08001cd1214650056041b4800040803fd3003210800808000531b274080940800a7bb23758801a5c558c029a080003d08000ad08e49102bc935aa801340801d63000c10819c0800d0100124880020cf874001025df1c000e084ed2b000038801008056890303d8809008005d5005a18800609027bb0000248038bda46c00040800359519d448018080474b02285480b40801c13137a0c802001a92400f4041c040036038c2800320804e0b0060d48028080006b0599f480240802db5003b34801e080dc85000210803c90db180006080bfb90049bc80360807fc30005408020296f8001920800e4b001da480100543fc004205a8b8001a0c2bb40048088b1930000bc804c0800709004be4802c34964c003003ee5402340809b8d001b14825e07378004260465ec001028a2ec000608030290079c8801e08002f90de144801e01ec90003c0805639001f08804e,
  0xc10c40004462d2c001ad77e380022693b7c000c080016701a9dc800c0800407004bcc801208058a300b6d0800209be7c002a6b6d2800220807ded0007ec802a0800065044700805c0fbf4800e8080005325dec8800608002692d5c1c806c080025f652c2c802a08000c708002d70846c1001e080106905b73480a20806989000240804808002952c775080e40803023000fd8803029083800a4328f4000300a982002a6080121f00574480349c2b1403cc081bceb001d94800e3201580046067bb4001a08016eb03a238804608038650639548008080538300149c804e28f000003c08006a197ec58804e034a5c0046081a6c9000a208056080fe09004954802e056ce8005008b8f800347d5710003c08006f10113e88038080122b387ec880220801349006dd480f61f3d2800062a09e4000e08018f50b0830811a08040f900411480189615740010080043f00369c8048,
  0x31bb80016020a9c001808107b70000fc800c01a07c003c08000a704617c8002080230902cc7880160803d79001c74807e08ef80002002f84000de0d71ec068e05a7c8010e0cc2c4003c0800e3500327c80620aca300040080002f08000c78a3a5100180807879001aa080960802dc700255c80060806a67001ea8800e080922f00052c807c154a04003c08bd7c006e11a040004c04c488001e5f3f64003e0800a8b006c70801e0e621c00580666b4000c08035e7000744800803b83400420800257028e6880240805aa3009290801c080026908002a50161b90002080690b0074cc80340800ad9055bb480140805b490073e480d807c90403a29e5310032a08003df3528c481ec05e204014401c34c0006080024102adf080160801a2f000894802417f484001e1b0f600054992268001e3aa10c004259cf88000c0dd5e0000e,
  0x88a574004e36e3b8000c080023308002e3036b41000802aad000640ff528000c0fbbb0003013d67000080800e4b0de8e0804c08e316d0000488042057e0400300803c0d00c2dc82721c0d8000a603af5c019402b6b4016c1496c401fa080c0d3009140811e080245f0038f4806608057a100b3e880060849be500006c80507a259400365dffa00058080016f13f8308050083acdb000050804013d430004402fa8800601074e8000a0807f39001d1c8020080032b0076ac803616c828001c081b3530006f0812e080504701c50482e00801ec70271148096080018505f20884080d51c8000c08006c50344a080960802f5701230c8042082fc9b0000f0815247ecdc000c0800f5b002b0c8016b0b3680062080016700fc94802a627890001e043eac002408045770016dc80360d3300004808005659c8ef080360198c400222a21c00014,
  0x37d5c000c08009f57820cc803a08007eb004128800e1efe440006356bf0001204d0fc00ca2b4aa8005008009a971c7088012033b84005e2490a8009c082d485000060801a15d0ac003a080006708000e5029149003008020890515b8802c08fbe4f00004081f8dbc170011251176401fec5fc7001280803a1f008420817ea7e7340216080ae05000af88026080061f00a90c803a08abf65000078800c08002c50b8260800808013690055f0801e0801a3f002abc804805aa34003a08c37000540801a4d114078803c0800d8b0c90308038300980000c080074f0291288060081e0cb0001588016080046304c4648008082106d0003948072080280300afe88280080cf0b0023b88224080069d006a4084080b4a90006001a29000100800d1f122a3080060801e890ed3b4806e080006b02f46880a20f683c001608332800320801d750014e4801018135c008a0800f6701c0e08036,
  0x36a7080018427648002209e64d500000c800808019fd185ccc803a0800c6d032c408054aae458001e08014e7132a74801a081d4730004b8808e033c84008a080045d5cc8c8801e0245c4002c0877b4500004c801c1a62ec00c608016cf1e1260816e09e010700000c844a08021c100513080380801ea10061c0802a64a9ec003a02ee18006e0800f0d4735f480100800d21014fac802c79a7ec011a0d1c90008e080244d006e1c8186081064500010880560800f950022fc802e02cdc0001413c89800ba0fe70400361e513800060800a7500184c80184359dc0012023af8002e08024190172748054032acc000c0ad784004ad6374800240800e8f0177e08010080202d02db4080ae08386690001bc817c08054b30067dc8154080076d002574821808001911b056c801c080ec29002e44808c07a6cc002a08006c5009b50802216d16c034292686800f2,
  0x802753009d2c81080db3b4000c038f64009cabd8e4003c033b94006208008ef27f42880ac02bf2001100800bb9003d008064100001171485880d832d558020a11b05c004a0892d430000e0800608004a900508c805e033438004a084c34002408000ad08002c503d72d0366652370008808002dd061da08116080421f03453480480d09e4002208001390797a080060c33fc001407826c001e6a0090001e04feac00ea08000bf4e8060803604c80400640810f6900033c807a0800301059c6880ca0805cc3000f0c801a080061715d91080ac10a3880044045ad000280e9940004208c9c8300008480360866100150102e1000c6080f5fb0002dc85d8081426100068c802a08003974c7020801e11fd64003007f18c0042080006d024f80801804a7b00042080a7950001fc80403b6ed40042037098007e057ef4004a,
  0x2acf74004808c147d00007480dc3abedc00267868b0017408054d1006898800c0800557009410804c15ce58004a080096b00aa84801e0803dcf0158a8800a03401400300265a400060800abd004f08810e0800b1b01b41480060562e0008c333c58001896b85801a8080454901810880300a3f980014080051701ae00805e080051505088c801e08006f1003df8805602245c00220308e800f0080ac4f00253881642181d003ea080024b00fbb4801209f3f800520800be10975e4805a0803853012ba080500f3280001c19a3e800da086b87b000074800a209e8000781678b0001a08047ed0044ec80120800425b997f8800a01e084009c08529f700005480360810c3d00408081e2033cdc003049a1d4002e080000b080008b24c00100de0801a210165e4806e049a9800480805ad301a21880060637c4000aa146a800b60820a25000c94801c,
  0x28914c0020080012504c63c805808208970000cc803c080152500aecc81740800e1d002f4c81da082d4c700028880361f3a1c001e084a5f700003080260800eb9002864802a4a1470003008009e30118f08048080022d03c0808024080010d040378800404ec9000780dd940002008249d3000100809c06cf9803be08035710084b482a208001eb027a78806471acc000120802c93018114800e0800727034c00803602fa8c004038712c0014080565f00029c803c08003f5030cec800a616920002a0b12940032090de80040031ae80036080177b02a11482544d1fc400100805d41000abc80360803659056c28805003386800220eaf84017a02229000300802ac50bcf108050661df000822ba244003608001a30096c0807a0407d401540ba9cc036e754a780028080032b1a5ea880140804c33001330806476fc98005a080017b080018d0140f50008,
  0x8008bf34f68080260359e4003a0defc000600805dad0003008062a7f584007e080fd850002c080c008256e10001408022086c25100017480b40e6b74037e0801e7102dfa8800609b6ac100000c815808004a3d2b3b48018886d54003a08003f1005118808609ded403761da9c001d6064ab4002a090d40001e0800c1104a1048006080a745005a68804008005cf00b5f8805a0803ae500330c801408184130000a480420802897010aa880100800e6b26b9088012038094008a08002c5035340800e6686bc007e16fb980016632484005c034924011e080819b009858803e08031030063f48088ba3d8c00c20802c23018c088276c149e400160cca2003c608001b7149b8c815c08075bb0002c480aa5f46b80024896e000030082d5630001608028080112d26f3d0802a0847ae300026480862364b0000401a3b8006213f2f4000a3a2ff0002a,
  0x8114710006c88064080cec90008a0800c60d878001a03df0400f40801b83017e1480a80a662c300000c8282080156504f548801a080010f07970c801805d134000408007c9006f3c802a023e38001845d6f8002cae93d000fa080673100359480ba080172703b05881340c3200002a08009490118548042442708000a0f71ac00a808013c3003fe480660800d8b005b688032080003d476b34803608010f10176f8828e04a5cc040608000c7080011906d50100320800611031b7c801008649b100018c8012020388000618ce1c0048080004711e98c806e080120d0b96e0800c1898a8001c0805453009150803252222c006c3e9b0c000a0817c7500024080660800f4d0060cc8090086028300008480060ac2d8005a080329900ce04808c08509d7000064803abf6cb8001ec2418c0006080006b98d9c080060801b23039a44806e08000b50269a8807808a030100002880040e09a00030,
  0x81fc7b0000b0801661bdbc0026083951d000088806c0808fe100eb00800a083efe700003c80b4089d6af00003c849a38b1b0010e0803d75000eb4803408013370166d48008080d3b10002b4802202d048007e03a314003c446bbc003608afb9d0000a880140c11f00352954e7c00501bc91c00661c7a200010aff8c0001406b968000408011630bd3f0807e08014b10053ac8030088f8970000e48042080dfab0024308024082942f000078806808032ed0434a880960800ceb002e3c81a4087208b00007482340800fb300410c80042830a400380824b8d00011c80341a7d2c0018080388f0050ac809c0803029005a3c80020800607bbf1f0808808005d10257a0810408012290079788016080007f080009d0387fd015e046af002dc06dec8001008002ef00baa8802a08016550957548054080122b00113480060800049030570801e50418c0044278be400400b01fc00124b94980020,
  0x8080c90012b4802c080cfc500458c804227f5f800160800be1536cf4800e08159b30003d08006100001d3a6b14800c022a5c003c0802581014414804625cb1800260bb6340112b360b8004409fd70002a080d50d00596c827411013c011a0800e4b2cdfc0802c080076d0856a88048030db80046354bac0008236bf40070080010118bb2c802c358ccc00540faa0c001808013d9004b7481003881ac036208017d5006778805a0804bbb011f2c80063103a8001608b21cf00009c803c566514001408011150059e4803a52c4e800fc4c5f300060080340f0005d0802442541800120b8f5c00560805ba301b4a8814e0800cb905f6c483680341e4000608016e5018920800a080092f4437fc800e0800493007010807e5c4284000c0805da30005fc806a080364d00235880060802b3d078d2c805a0cec58004e08000e500fe34800621c4e00068,
  0x4b8cf000d008008ef01b270800e01a3e4003c0292b403e408026270039ec84aa080011508001330423e1011a08a76c0006021520000a0801c81000834800e08e370000609f574000a01ea50001208032590050f4802a0874e5b0000788012b7f7ec001e072168000c13aa600020094420003c5e53b8006ac23dfc0054080c8e7000aa480062ad7a0000e1a4d6c001c19e4d400a2080007f0af1e88020080028d011458801e0800dff002d04803a9af3c800060d143c000c080d9910023dc8072dc17300012080271700f42c809c6e6fac002a08158710018608084080dcf90005888084266c700036081b6190002f487d4080025901c56c806c578a3c001e08000ad04585880020f0db4000c3d280c009a1ecf780018081c8910001388002082babd0009ac804e0800a93075f38802408035b700b980802a0800f6b243614801c,
  0x2806b00096180000b241584805606cfe8005809c7923000018803c0805ddd011d30806603dfa4003c080001108005db0fdc8d030c08009d9023b2c8030033d44000208005114ebc908034080a1530001f880269b9efc007056c1fc001402b754004608000710337f8801a0801f8501619c802a080001d080006b311961001c08002f901cc0880145389c0009a1b9f3c00b408081a700027c805c8f6be4001098e464000c6211ec00120a23f0004a080120d000fbc8114084b0b500024480180801fd300f3a4803a080144d01d49080b6080763f00874c858211804002b0080535d000420801a162c44001608024cd03b880801808008e928f2f08012bcf85c00060c0de00032081e44f0000ec80342a5e2c000e0802a010099c880100381a800021d8354006c080366100094c808e0801229066a20802a01a82c00ec0804369001acc808a08325ab0002608064080260b00781880d4,
  0x80619d00165c800612b790003c08025810007f880320800a9f03c0dc80360817429000238809c083fd9900023080460a4934006608002591570c8806c255300017008007370063a0804c080027701c5d880f0080013308001af016cf9001e0800b9901e9e480620888d5d000038803008032b306fce88016064eb400020800b935edc6880100800d694d0c88805a08000c1080012558a30500148be50c001e08000df08000e914c9e1001e0802f6f00229c80be08003b34ef7c880980ad6f803d67bc6b4010208061390003a8800808006cd016a0880123e1a640006080332b002d6880584bd8780012080a585008dcc805acf0a8000660800c9d02972480620345d001b00806ca10021d080b408000ef035e78818c01e6100060047210001206658400820800175099eb8803008001a303a9f8805a20f79c000c08004090065dc804e1b44a000502ca740003401dfe802ae0803ae10005fc806a9b7e88003c,
  0x121c5c0006509ec8005c0802777020da080c008038cf0090a080fab4a434002610000ad3a8860801214338c008e0800551004560803208000e9156ecc80220802a97041838804266f6840008b56d2c001e080078d00cbd880520cc024004e08314510002e88342080715f000804803c08004eb16d34c800c09f87c001e7b67080054112d70000c08001751acd18800209073c004e081085f0011a8802a0a2a3c00a00800dcd01fadc80b00800c3106a87c82b8080581500295c808a08002e700dd0080a608008534122e4807e1816f800360800115012a44806008000a7207e94803202766800040800d1f25cf20803e081393f001f0480280807a27003ffc802c09142c005408460390004e4800403c9b40008080042701c0fc80ae080f6df001e20802e02cc7c000e0f4c8800ea08044ad001eec805a79db600388b6ac90003808328550003a081961921ec003c,
  0x81190500075080ae6aa85c0026087200d000028801c08012b300e4308036080368f003a74803808010210e14b4812c01f78c002a08005b3737968802ab8e4ac0010080062300ba8480320818c9b001390803c693788002a4b00dc001e0800bfb0016a8830608001b70139f48204080003508001610e3315008a0800757007e808052136f14003c028e9c001e038fb800f2080051b01939480d80801e6d0758bc801e08007ed169fd88034482790001e083d2400080803d3f055b44802e1f5f78007808002bd00ba78807e080035f019014813a08002b300fb0880720850abf0002fc804008085090007d480060802a4f000d68803619d27400303a2294000c106c4400664f01b800380c627800640800a6f01293082d801eda0027c0c6e780058a72cf8003c5aef40005a08013af00321c803008000e302f97c80300800493023664802a0801319000f7880120807ebb015f6c8018,
  0x80015dc79ec88076093a32900003c8054086535f00009c803808003ad09149c802a08009717a0840801c08062530280c8800c08001c1047d308038050e000016080015b0cc2f4801e155fb800c033ff7801ac08010f10085c0800492d40800260825d35000094800a0e0e680030d97538001408003c70086b080162772e400600801ab100087c818208011d10044e080ea0bf4340108093e5c01aa0804b7700740881b402de4000621bc0f400d840e2cc0070080008308000b5085df5000c080015d035c7c800608032cf03c9a880200817ffb00174880580801459000c188042080c59f002c64804a08006b9021dc08154032688018c08019ab209a00801a0809a9d00f2bc80164e10e00074080690d004ef880360245ec004c08024170067ec80420800115017b5085881a27a000a414e2380028271ea8000803bdb80030bd48b80018080215b000c3880600805219000668801c,
  0x15a1880042054e1c000c08026270006cc802a08011630c7ba8803c080033b00b0a080783a1670006c080046300bce88026080051b0203a4802808010b10af284806008000c701d72480121c37b8000c08000ad080023b048d81003808001a508001cf088db100580800de5002520803e18851c02320803ae1001c80804e080016100cc9c8032080010f04fd80808a35bfdc007863e3d4007e080055d00db80812c15e138006a080042705283c840a0316c000240800923001f18801e08003fb02b19c802a080018502b7688006080028300e044800a08251290002888074080006508003fd0492210040080405d0007e08042080499700035480960efdf0002408000e9080015d0af579000e0800b57196e1c8028080007f080010705abad00360800167131c108020080010d020ad0800a080023b0800295023f65002608049b5002e30802a028dd4017e080a7950022e0802a0dcefc004a10a498008e08049ab01a07c824e080002f04b280840e0fc35c007e0869bdd00015880a8,
  0x804fa90015888054cf60a000640382080038a1dcc800780804f2d003c3880d808a0d810000288034059be0003808008839a6430801e0801ba700392c801801cf4c002a3330d0006008009a300ac30803408001eb0fed78803c4766d000060800b6500600c802c7586140046080016702d8a08240042d2003420215dc0006032a90000e371a8c000c08057ef0033ec80180800119019814800c08006790162c4802802c5ec00680802d89012f44803a080002524f6c080502e3fa0003415ca08000e0809b51006c948018083a5c002a08170350002c8800a46773c004e080135d001cc8802008074390002d881e60800bc305c24c80c00805107001b4c80165b58d0002603805c0034080022300e994800e27cca0012408020fb006978809808096a700387884ec23f090000c080238f02fe4880180fb1e80016c1bbdc001806009c0012,
  0x805db9001ff4801e0829a9700023080eea8fb0404dc080041b0393c48172530ce8017a0802c570178a4800e0478a80010080003b173568806e08008dd557e04808402c414000a01bbd00026082399f0000dc801e43b9f8002a1a53ac003a0800dd51d02e08018294630003208014b7147b44800a080013308002cf08353900741ad79000a203772c001013776c003208000d306f3f8802808073df00427880482ab1d8000e09809c00280801df50007ec84a6089aa210000b0801c081f90d000c18801409d5b1d000010800a080007f02aec480c008015f7005f94800e0802da1001a208006083c7e50002b480780c3ba0d000004801e080115f14e738800602be94008e08010a510ddc08008080310302b5708082080014b08002a10689ad001e8d3e70006208032d104f2c480546eb1ec04ae08005810044e8803008000e509dc0880320800ae500334c8022083361d0000608078160290007e01c7c40056,
  0x8000a787af80803286ee7c001e08000470a196080240ae23e3000008802e080072710e06c803c080055706123c800608001e72bf8188012112c8c004a30920000060801d990026ec8066646a68008a0ea2fc003c0800fd90026cc80a201c9a8002a0800e5d001dd4800a63537000b408001c90148f8800208010af00271c8042080017f197800806c5be748003601f10c002a69684800640836c47000060801a0800b650034e480a210bba8008a0c108400a20806571003eb08472166944004a0806ee9000698800a080f02b001014803011ec74001a080006102a7f0c05e0800c5f003f54828808da46b00003c8062a9d3e00024080b9cb0012088024080038f035a708040080010f080017f02d331008c081027d0002d8800412cc90001808004810207c080840800359016c08812c2c6a60008c08001d300fd5880040805b3d0060c0800e1b8e64002402c3d4004608001a50557108002,
  0x3d632c0018080061f0c3f0c802408006bb035754803818d15401f204bef00030197e9000300815c230009508004080094fd19bf8802402e7a00018080422f000390802a086e3450000cc801401e994002e080cf370034f8805008001c124b28880d20996f07000014825254935004140f9e080046080abd70030b4803c056c7c001e080014b046458804801b0a800080307e8003408033b90657c0805008003ad02cce080284d4630004e0808b13001bcc80240801fbb000d2c8032065bb80030031d6800c40801f7b05f8e080060f138c001ebeda780014080035504805080f60800097080015d1184ed002a08014b10147b08028082d7330000608078058350004e021534014008047050049fc81ea08030e5041dc0800c02362804ec329310003c0801105327258802001f62800600800347004358801c692160002a86fa9c00260837d690001008040,
  0x803229017e0c81980605d4004e08028df01ca20803a276f0c000e29c0f000302b3bd0001608029ab01ffec809c08001b71274ac800202f87800340800233682ce080060804205006b34804808004fd0a053c802a4ead7000261b630400c008333bb00020c804e1b5a58001c08045af040590800c0848205000078839603a89c0048081b4250001a480b608001c148fef0801c0802c9f0009d8803c08003e50943e080860800e2f005c54801008005a70160bc835608016f7001bc8805e08017c915d1f480420802e1900e148801808002f5024ac8800215d72c00841768cc005a08004490098d8800c08000d3080011b0158c1007c080260f00436880fc0804193001770800e03f88400280a0f3b100000c800e08003c700c298807806b04801f008030c700907880bc0800c1109328080480802a4f013ed082c2080038b0bafcc80bc0808e01006bb4823a0805c75000680801008009a30056a08006087d50300003c805a080016f080031d0175210012,
  0x802d9d00b484816208a61e100001880240804b85000e70806608000350508d480840a2a2eb00000c80620ae8080018928e8800060805c2f000514801c05b53c005c0824a4b000244803c08011473d86148012197810000c080007f055d488066080052702096c80ee02cd3000e401cd280014080b0ed0005208066026b2400c00802b4b0103cc80f61dc848032a08026c90019c4805e6a756800500805eaf004468801220f6d40004081dec10000848026384d00003c0801b23005288800a0b193c0042080020b01d2b0802a0811093000b04807890810c000808082bd00142c8138c2d364014a080538f000a7881f2517fcc0010080229d00e28c80240800463037adc80120279a800180802d49092b68802a0802f8103f24c8090082273300009c80ecb3b1e4004608a9f2d0000608026410764044a915640003a080058109f95480360800067080008308e1a10002ac5e740078,
  0x804b6d0051d0802e0800de70025ec80142f5a84004ccf3b7c0012081c13900051080383088a0009a03b3dc002a0803631001248801408007cd02a710803008029650471b0802208003b9016f1480067c1e80003608005f34c394480d205805000de0801db300d55480320800337010070854608018a70015ec802808013af0a73ac801208010e7131e508050081f37b0012b080240800fbb0086c8804c5fd6f0001801f26000144ce81800220805bb101bccc80080936fbb00001480280bf52c0012c95f1000900801d9500b7308002080f63700287c809608005c9013960805808006d903c3908030080052f008bb0803e080017500a324803a080044307f62080da080130d01632481a41c6c9c02aa080010d04da30801808006df04dd6080380802b55004f108004080e419001698800e125ec40004083a45900039c809208085a900a3608178081681d000c9080c60803d4300051c80385bdee400a2080006d08000b30cedb1003a,
  0x97f6bd00002881540801ab9000960801809226ff000030802608010a50096bc80e208077f30002a0801e299b5c05160812f5b003d68815c6d1f40001808001d30157b0809e01a7d4000a083eaf50003c080260833a7300029c8006bb0e08003a080099b2c5eb480200eeed4006c09d7e400dc0881b1d00006c8014022a54002a082b6f9000ad88024080635f0069a080041fd5f800140801549007e50804e080232f0104a480ee08001b1080023b03adb900d401a03000ac0800c0b004428804a0801a4d117b5c802a291a300016080fbe300228c809208012fd1426008240081c85b000b8080f60809d0100b8c4837e2c15980042081b9f7001acc808e080aa1500bf2881341d2bd00034617d78007e3497c400860952849000020802808010210bc310802a080020b06210c8042080051bb8d6e8806808004cf2f9fa88076d3a49c00060800335061bf080060fae6c00301e813c000c082e525000054800e,
  0xf40ac029a621370004e1f0454010c08000294ae2b480186a40c40068080913300259c80048d51fc0026a9b57800be080134908343c81b208003ad0b59b88006087adf7000064803408526310001bc80de4a9e6800381b3de8001258cb4c000608027c500414880580829f23000c18804202cd840020138f1c0016098833f000018802404a4f0001440caa800a2080153d09976480d0070194010405608c007c03e994018608006ad01963883bc3277000040033780000222b70c00040800e1706cd4480540891873000024813408006bb96696480ca0c38d000020fbb0c006aaec5b800a40f03500012080021d26d6d480060218800016019b540020632624001e080f7d3000458802e0477b4001e08016f70321c0817c074e5800160800061080007f06faa50020065b3c000cbf9d4c007e,
  0x8000d3080011505f3dd007208002dd0e2c68802a08003a9003cb481622a0780000e0b8057b00000480060801ca3001eb8801c7739a00042080d141008364803808039e5000644805e3a7010003608002f900993c802a309e70004a12a66400ca0661980020080949f000428805a04c7140046323f88006c06a59000c00801d751931d0803801a3c002e0080007f080026b06558101da08044530243848266080069d04580080ee080804b0002948012080030500ba00804a30f0a4001608383890000c0807e0801525004c2c802a0535b000063e25b4003e08023e3000848804601f02c00081eeb4c00e82e9e2400de05ff40000c0a8348004a08001c102b6e4800608010e704916880400800841001ea880500808c8f000a4880060f327400240871e7900008c80f402b8e400bc29fb240010080156b02b0bc80d20e1570001a09129c7000044802e140820027e,
  0x8004cd01d36480b411bc4400300800abd1e0bc4808408019990130448072080013d5f6508801e0803b4502eac4800208480f10002f88046080002509ba3c80540800551744abc805402fb14074612d4f00238021600003818271000040802429000c18802406ef40002408004190a95d8800c01b2a0005cc0ec18001c08074e1000450808c0d9c58006408003d727b8b0800608002810800347013d65000233fe000018ab269000120378dc002e0d5150002a08018a7236a548026c15d70004cbddab80008056f38001208317a50005b48034080135708ab34804445dcc4032eb87628003239dbac00580800065080011b6f66b5003203a420011a08029bf0039348076080189d00c00085460db954001a71e0c0000601b5b4005408001cd05212c80286c24e4002a62c2080002080146b00128c8010080103f00addc80022542c00022,
  0x6c82400e80802263035dcc820c01a49400460800425003900803008004a3054a20805a08000890800119104ea5007a087ed3f00005880600806557007288801e4df83c004608008830035708020080b813007870809601b604002e080025100e238803808000b301fe88802e0803ee100b964800c1e21b4009e0800607002828801e1cb9ac001e08008592aed10800a3e6e44002a080078b018e88802a196a1c008a08010853d7640871008006b90172a0817a44a904003401c5fc004a353150000a083325900006c800e0800c310359008024080c6eb0032388040080065b0d21f880380800acf01f988809a06963c00187b3bdc00305d96fc004e0802b130cf5888042080048b5a41ac80244431e4000208005650a49d8801e1445b400b2080214f0351d8802c0900069000020803a0800c2500159c808c114dac0016080b6590007c8801492e7c00018080112d4e817080d204f2ac0010,
  0x800aed807ea4802a472f300006035f5c001cc0027c000e151af0000c033e3800540801d6900407080100867f6f00009080321c6e94009602b9000030080335b01312080e40802231001018802a5116c4000c0eef6400a8080787700c8d4804208007c9002c68802e0800c6d67b1ec80620a5c6803cc0418a0009c2fcd5803cc0da5f000340411780054080035b044400802a08000250800065068e5d001e08173b10004b08020080187d001930806a01a994003868da0c005a1659e800600800925024bf8800a08000c7014d0c80021518200016080259d004a948074080110b00350c800408000530652448030080958f003b7c80062a7a2800180801b7303541880243d50600042080c4990001748062606a880034786150003c0802c3500c76880a81daf480026128af400640800b5722c7ac802a080016f08e680806c2d1338049a,
  0x802e850a4bac80040838233000054803e0800a57167ce081a20803d33000b64839e03bda000cc0320d800107f6e18001238e8b4002a11f43000120918e91000024807a0809095000908824c176540006a08454b700039c80b6080002b0c94008084084ce250003f8803008a6380016aee2bc00320435c800060803df304034c8040080013300dadc8002c02648006a08008ef02a33c801802f3f4000801c39c00580801e4f001a04805a080007f080010f02a30100ae0e886c001ebc0ce8006808014210061d88034080020b00a5f081200800515010fb0845008008db002f70834e08473690000cc80a43c115c000c080be25004214802408018eb0e536c80043ec52c000e122e18001e05eb04002e0801253030030802602ee1c00160800239182f8880503dde7800042164b000206b7f10003a0829737000084800e1de360000601ab9c0018,
  0x1d0500048a080474b0007448008580dec0072085a55300006880663e1f2c00182901dc000c434c84000a01b5d000140805a770022d8802274088c00080513d4001e030008001c0805345002760802a08006d901803c803e53ee50009a06915c000c080bcab00902480180801ec10ce5ec8006080007f0227b8800e21353c006a08068e10116e8805403fbd0009e08032c90008cc8156147ea80436031a94035c04229c00120256c00004080d12d006168802ca8ba20005a0805fbd00e0b480407b2ed400600807f7900069c802008241a900008c80701b1cd4002003d5bc000a0803611000498800602b3a4001208000df15a2d8802c084601f0000b0802808006cd024d2080061baaf4004a08000e5010a8080584942b0008401eb58004208001df00bb1480ba0800355222ed080e40800fad008ec8805c63ed100096,
  0x21f29c000c01fa3c003abe4f580002090960f00003480881cfaac00e608038990113c880fa052404010e0800641002d78808c080037101c480800c389698002413dde0004c23eb4800143194e0004e0800c9d055c84802a080e7df000110803a7b07d4015eba95c000d808324fd000970832a1c8e54000a0d8b2800600c9948004e4f8a5c00840245ac00a80b58b400300806631023244809006f804010a080431f011c6081020421dc0132024f38009608005510153648004175fbc010a08f7d290000108028080082939bfa08024080975d00acf880860800c730cae348018080394d06955c8028080268f001f5c80140d48ac0084080109100341c80340802395002e148030083421d0000b48066080062bc869b88012080151f0010a4800e06b548000427390001fe080017b01a2a481ee08003a9038a5880be063da40056,
  0x80010708001f7017605010e0909baf00001883d8045f1800324cbac4005a1dd9b00090080214f007c90801c0384780008080082944b7088072085554f00004c80300c5cec000c08169b10001fc800a091638001409aecbd0000108016080622700bf9480500848b5100014c81440801c1314992481aa08036ad000838812a080063d049c4480140d291c003c080079f0052048084080043f058c9c808807cd1c001408106010003ac803a01c140002408000b3015348803c05ec8000b408022e5001128808c08162a3000800801008003132dd7a080360800cc70012cc802c3ff044001608003fd00f87080720801675003384801e26325000120a7ed4005a0800955019f08801a083c67d0004848016304ff8000e0c2b0c004e0801ad7005ae080c4788b080002040f9c005408007b504587480220800e7100775880424e12fc002c08030df000b14805e02c8b00080768d1000de,
  0x80f7e7001dc4802c080016f08001eb010635003c3b68cc003616cee00052c5c2a40014a49b240048023aec000c01dfcc005a0800f313bd86880728fc57c0004089f49f000024801a080060719dc088006a6b7940060081061f001fcc80a8080226303551c80240ca084018a0802a97010e60807ac73594017e8db6d0023c61c47802d655d4bc006c0801fff00199c80840800f43104c448030037684000608005b3019900803a0403d4005a0805989000b88800c080bc410090c0803c080346300055880080f5ea8001c08002e3013b00808a022b6c0002080008b14c9188004a56a20004e0874f170001748062080059f16af80801c4424e80282080004908001d3209d9d00300804bbb00042c801e9a5348002403d0200030022e00002a08000df080025f0b103d00440314e4004612b958007808005a705cfe880500897e8005808053810063d88072,
  0x1a64c0170080451100463c80761211700240a3c8300044250118006c08025310412308004080035901a5088032c027940036456e08002808000e5052908804a0800e270ded6c800c08103ed00037c80101f73f4006e08a88750000a0808a627b0c001e08233230011b0807c08000e31337e881380d2af800380800b930038188064080269f0078f0802a9aad84001a42eea8001608001330b5fa480443dd1340018081a8e10003048024023d7400d227b51800900287c8001c08086b70003c081f8081266700039084f20eb44c003202e658002a0514840006b16358003408003011020c080140dec38000c0d9d80000608098050009d4801e442a4800061101ec000408052bb000a2c800208013ff007b208028082e3fd000690802c0807eb90017a8806405d5d00026161704010e1d4c3800700b99280006,
  0x801933062e008004388698000846002800120e93440042548540001c08aee9f000018800806d0d8000a7b54e4003c08003370d89b4805c08009fd07190c81a2476a30017c0828bb900011881cc08000e9075120817a08002e313cdac8164080586f014f44801e2f7688001c082091b000090801208002d70a28dc805008097a50001cc80768c2200000e0820a65000074802410c12c000c13798c00720816f1b0004a0801c0237180020080069d9e069880420800b47008d2c81ba08005b3067710806c026e0800546c597001520608a404060800a211f1400815c01c728005006a928000a5afec4003008019a30009fc801a080008906200080180800b235039508040080028d0c9930800803c8c00022080007f042bdc800e4b3220000c0bfba8004e142e940084b31c44000408008c30020c4801a080af27000ed8804808046b10023d880be,
  0x80153d00171080140801bbf001138807e0800511008c748078db6d7c00fa74707801800800ce3003d988026080055101d204801608007db0068d0809e06818c0030080276b05964480700b4bf4004e0f2028026449b8d00138080049309a500831804ebd0001a08000d3010cac801e0800277047c20802a0df6cc000635a8000016b7843c000208033b900e5d08030080016f85f390805808011a50048c08066080034707209c808603b0c800062451bc0036040fd0001e0373b400040800cb30082d480060800acf383ca080500836aff0000808118080a553000f30800e0dfcf401240800d870026ac80200d978c00100955eed00000c801a4718a800b808025730487c880fe11ad1c00d0080114702943c8086485d400072080557900280c81cc02078401a06209a40190080083f93357c8042b6ce2000a20d0d34007e08b6200050,
  0x2f7540008172954008a08000c10131788028080134528a208821e08011d70864948274080067900f6cc801e083838006c0802a25084720800e0893bc004e15c54800300800fa700bf78823403f7600042597334001e08013371800e0807050d84000840806c9b00022880bc080026924f7c0805e0801eef000c9c801a080031308003ad00f551005802f6a00038080535d0010308028081db09000360800e0800a1f0df31c803c080243d0019c480644d7e4c000601f3c8003c1cff80000e03f16c00604abcac02760801af30ca1a880cc8ebfe0000c08000b548a9b8800a0805e9f0104dc800c086a5b50001bc80a2035d4804324f215c02c0024e0c003408009490057cc8018d8ef4c003e2a6160001e7d5dfc00040def3c000e0801c73055840800a090b4c0060081449d0020dc800e01fb70001e080eb010066748004094b57f00000c801e,
  0x2c088008608170db000134809a184758009808003599e351880164ee0040582080201100b688805008007570d857880700800e5d002988802ca998a000520800137052314800c0804bb303c4bc8012081546d00348080e008020e703af40800408008cb001e1880140804f67013db0808803af80004208905d500003c800e08093f70066e08036020aec004808001a317e33c801c080417700ea3c80a202b9f8003e08002810800425015405003a0802443037668803208000ad029324809a18ab60002c080044303348880060b4a94007e08000e9031d8081a80801a0506e2508134080013909dc18804e08004eb157a0c817a088bb1100005881962b533c005606b120000c0b13cf70000088124080013908001b713800102340800481003378801821df98001a01a56c00480800a7f070e2c801206038000280801c09163650804808016ed0259e080960ef0c4004a0814a001a20800347005f4c803e08006a30027a0800a,
  0x80069d12931480840814a0100079c800604734800105612e8003603e1b40090d64bd400240800ffb140c4c82a00801085002ae480020800d0f01f430870608002835b6044800e080010139dc28804008087dd0086e8800604faf4001e080201b00390080ce547694001209cec0006a080526d000e1c80144e89bc0042080019906824080360803a790029e4801010c2b4001208000978330708038989960002474cbd8009603730c01600805e8b0012e48006080603700b160800e080a1c30005bc8006080763f00d8888016033cfc001e08005150130b08030d8177000c2466c9402e204977802ac0800295a9c570819ed1e7e4016e081961f0013e8805401de300052088d0cb00003c803c0800fef003d2c8012023430002a0282e4005401b384001803c14400200804c570015a4800a0801f850022b0801808292c3000120801439cfc80010,
  0x7711400900803c85017c54803c1434ac0018080be5d002344807e0380d8000608003a90a7c24800408007c9009d1480388ff2dc002808077e90143ac804808529ff00020481f4096fac002e080eec90007b080066d51a4003809fe559000014801e0800ce3017b888030080c731000d288322043a1c0048080394d03b43c800608a10800984284e80154080f1370023a0805c0805cbf000968802810366800380800107012f28800c0800a977bd4f0801e0802c930181b480040966b400183224ac002008016d901d36c8040081878d0000cc80180809d610046d480320800bb706aa78802a080b413000604805808002e7080040700606d02301211e4026e04e048028a08fcac900001480d00b4f0c00aa080052901b5c0804608001a50679ec803684b178007408006df436a60800c5c6cc80034aac5e00092080189b000ed4800c080024b01a414805ea68b58001e0812c1f0016a48038,
  0x8087470049088072080049301a8d4804e08000d308000ef471fa9008a04ec2400360586f8025a081c0450000ac80186337fc000a0856e000180802b3305ca908006087a01b000024805a080074b791c7081140742680042080101f01334480fc482b2c004208001b108006b900a0f90014088257f00002080ae08078bf00037c80064bf0580018030998000601ae84008e03dfe0000c0800b7b4c9bd8801a0c8de49000004800a08c10000020802f4d00cbfc803c08035e70597048022080035b0042c08018080013906f2d08006b2fe3c0024080063d0080ac809e0801d9f04e58080340803b45000d9882ba08ad9b100002c815a02871001b20802e9d018d248130264aa4012e1528d0001e1211fc002e5b86780048231a9800302eb648001401a720002a08052c30015bc80100eab7c0068080050b016f3c844e0800035237540801e03953400608b167c0014,
  0x7c2080090298208006c080003d0800347040f1100041357c800240800dcd047220802c080004f08000ad27b82900120866f6d0001c48060035984000a080085301e7b0801e0450cc004a080427d000940804c08142bb001908807a096d0c005208010f30039908332a0da34002a080843b000248804e078514009a080b07d001fc8800e84d0f40034080023b00cd148002080d40f002000805208133bd000a2c809e08008f502bba0806c7132e8004601faf400721c4bc8017cc13a20006a153114003c080099b007ecc800c12ddac00382d568c019238f2e8031848bf18002808003cb07e8b8801a40d90c0036ca2278003a08002d708fdcc801208127070003308018080001d08dc00803806151000b80805777002fa08038b93bd0002e25c9bc004a7a3d400046080122305a18c8230122fe400a20a82500016c2e9740006,
  0x8001850499dc807e4d5828005823254800b60804ded003ebc80960be730007602696400060802c4103ff78800827fe78006c083cbf500005080fc08010fd18ed3880660a3b7c06de0801543013550801c080004f085188801408002e7005ff080343714a800960800199080036d00f2ad000c254124001808002dd29c18480060e96280024c06fc0000c080b1d30001c880a8039648008408017a5004a7080a80800065080013d302281005c037ce80006080024b009cac800a7267980018080014b018738800808045d904535880121b389c0010081392d000abc80563aa9f80064080cdf10004b0813a0803dab004774812a247ba8007401e7000022080028342231c801430c4e4003a0801bf703c96080aea8b52c00380803b8903ce2480941912ec01620809ce9000e58812c08228830005d082a8083cda500004081000de240003c084e32f0000d8803e0816c670018ec8012,
  0x30f51c004a08005c908005d1003761040885ca5002aa0800a850020dc80c00801b59005c7c805a0852a800383f7168000c0800133032300803c0573e8001c0de5d00008181540000c0800649195d48802204b8f4001a6f95f0000a0806aa3006fcc800e0c0c800022080826f000e04800c2ded6c00080bc6b230000048016058278005a5e293c00c608000c13ae4f881a6148174000a1065a8001e11e6bc001e7e26100062080f5db00119c802229c8080032080cef500461c815a6b70300020080018d014a5081ae0801231250044814c8576fc006016aeb4004208054df001e68816c3ddca000a403927800340802d1d000750808c3674a8006a18cb9400661809d80128080a715000218819c671f10003c08008273dc818800e0806c9100068c800408000e9080016106441d002a307c80003e081b25300014c8048,
  0x285e4003c0800419aa52cc80140434b400060803afd00f0c8801c10000c50427508092262f24008214ab58003008010790015d880060a5a74000e08093430001a0803009e5c0001e69fa6400040805f9500609c8062082ef3d0000b8801608004454af7e4801a08004c11840e8802801c818005a080d60300012c8012241470006608005d1012264802a0806e17001110805a054ef400a80803f91017ebc800c08215050008c480266e3bd8000aa73154006208001911daf508072081002b000184829a41cf98002a08023a7009efc8016080022d08004a900892900060801ef7003bf4805cc3da0c0004080370300ab6c8042080010d01a0b8803e0800f0d00448c805808014cb084d8c802005042c001c080002f08001c9431125006e1a7ef80052080186701289480480806193000264806e064ce800b2080007f080009d13782d4038085677300011c81c60bda080066b0478c001a08029a70825c88022,
  0x2e590000c0807a4b001b188008080b65f00aa7880525664e4003e089905f0000688004080003d08000b506858100061b417c004a0ff260000a0870f3300006c807e0873d15000090800608ffbd700003c80321fdba001080814c1d000170828e080512500450485a405b5fc001a0a59b8003c04124000780629900022085326f00008480261f9dc000180e64d000760b6a3c00128ec3800008760fd0002a08007cf007d3c806608000fb06adf0800c082fa3700056880040802ba5014b50800c08009fd019de8809602bfd40036080076d016380801a080fe7b000154801c0803ab70037d480740810e1f000914801c0857f5f0002f4800c01a124003c0519fc001a1b2e70003c0392d8000a0800d21001be4804a080756b015470801e3f6cc405d6a4fe1800720338e402460800ce50930888006080e4b5000eec805a080094d004ee8801e0638bc0004,
  0x22dd0000c070e7800020802aeb02c5f4800601f5b8000a03834c000e0802911000d88803a08069e500026480fc080480100060c837a08025cf00083880240800449006d10800c0fc608001608007c301d9dc805608082930015e0801c08000c502eb7880486b6688000c080033bb7a080801207ac4c00180583ec00686470fc00b4080658d00473c85880e1f4c005e08009f79f0378801a0803a2701f03c800633b1e8001808006230e82e8806008088210026488028080061101d178801208004a30171b48024094824001e08000d30c1e00801211d42c000c095e440050288e74000a08013450051f080060293c4019801bd4400ea31d40000742b025800d80ac1c80006090f273000014802808013eb061224805020a0bc000c0801e0b006754821c9f514401b65c0350014208005770212f4802069730401d40d69dc003a,
  0x80e447000a80804201c4640090080b23f000ad4803608003df028bf080060b7c24001408025190070f48010080064108d69c80241baa1c00686df9f4002e080529d0008e880a402a2e0007208013070013cc801e0800407008bc080be030f9c007808077b300717c8060080205103603c802c080044908006c50049b503d002c3c400ec052db401ea5f0370004a08106400780803ee10074e4810e080036d00619080360811ba9002fa4809a022410006e080dae700018480060837c4300023880b808003fb06fdf8802a0804c79000954801e89f598001a08011ef040b6480280800dff03f96c8012080010f0370e080180800bcf002310803c0c34c8004e0803161002c4c81160801b41011e30801008000350b535080fe08024f703c544806408203db00014480b4098615100002483980800cb506277c808e080009722b8e88036972b040060097a04003e22c1f000640805d650004f8802a028ecc0042,
  0x802c35001d108030b3a69000b404b138002408041f3008ee080140828ba70006e88054080010f0174b0845a08079cf00071480240934eeb00000c80060800a2100d0f8801419c9a0008a01da9400700dea7402b808000f1013c2c81680805171001c5c8014019b2c000c083fe2900025480240c0844009a08007c30e9af080020b9bb09000004802408046810019b4801832713c0090080049d014fe480ca08015b531ce00804a024f1400040800c4115d44c80021857e0006408018f500c558800e01e3f4009a24d3c8000e080141b065c148010080094f02604c80060801387001b00804e080055d0f6534805a080016f0800515024a51001a0800b2d47f77c81bc03e14c000c0806f3d00155c82d0817ffc004c032d0c000208091c10045d0811828c38001b801c810024c11cf38001e0850c29000334807808051a302b99480280800f4f05a12c80181473e400f03ff9cc0036,
  0x8005fb0b861880ee0800bb7108aec804e0800fd9000f60802c0800329006d2880ba3a798400180803f670012ec803008e97c05da2015d0005cbbb818000a081edf90015cc804808002c5024e7c804808028130dbd2c809c0ef13c0032083ef6f0001b8801e08000951b61c4803a08027c5000738800e08000c5154aec80a80d2dac002249cba8001408040df023840801e080341b0373dc801e2dcf98002808000ad08001cd014cb9002c0801e6d0007a0800c023348003a08032ad0965c48048082268b000564807a0b8df00052080035506e2ec80060bcca000680801fa512ce90805a0a63b4001e0801d35001120808808029d500627081940800c410a62388216023c5c0052034878022a13ab7c03b2080029521fde080147b2f78004058da4800120807e5500653480500821deb00016c805208041bf03aa108038019be0005a09cbbad00001480b201ecd800020801e2f0013c4800a,
  0x80080f004fe0810e036f54002a08003054b681080545449380026064e94001c2579ac0002139240000c04d4e8002e0872cf70000b4816204d47804040800449009e008052080078b01a514800601eff0001e2ebabc000e793e6800ae0800e4b07397c8004027ce400f80812fd700017c801211f380003408005c903f9a880780ba798000e42de4401e4020754000e86a4d800660823a0d00011c806a08053ff000ac880e4080001f08000250c7d4100e63ab5e4002e5996e800500802c9304f838800408004ff033c9080380801147034780801046f320014001bee0019c080ddc50007c880a2080121d036dd480f0080001d4984d480560805189001b5881de0805345000b9480fc08003fb1d8a9480080806dcd00dccc80049db03c0030080002f0800751077c7d00141c0a0c0036802f88001008002b30a10b8804e08003970cb24480985eb53c002a,
  0x80007108000e91c07a10030081b0590000c0808c1bde0800ba17d93400180800313239684805e08051250078a88030080d8d70008e8803c0801c5503543080a201ade4009c08017d5000abc804a0804c990006a0825008019c70009c081f208012c100429c811a08006a11002a88032c6354400180d2aac000a085cc59000180805c7943480030088bc8001608007ed002454802a080006d0800115053b090020080326b07d318801808005b3002948802408063ef001b5080be08089390009cc803209dd1bd00001080ea0853b4f0000d482be0811ccf0005008028100001369c7b0800e057b3c003c0800445089ca4804c0801e17001fa4801e08007091c71188066ccff0c00ce08011ab000ee0834e100b8c018657b6c800d808003d701e988801e09b504d000014807c08006ad9b4a8c801e08250b10002b880060365c4003009fe52900000c802007e5cc005883e58400505727bc000a080060d009d988042387b340252,
  0x146858000a08004bd00933c80f002559c000857349c007612430801560807fcd003ad4824c08000950f6d2c81a00915ac006c5e1174000c0804b1300ddec801208000b501cd80800c0463d8005e08a9567000084802a08004e107555880c608080210132248018089a3c00b0095014013208008330bdd78808217919c00865fe7d80048070f580012080201d0105c4801608034190144d8802a080648d003eac801a08004eb0903e080de0805da30002e481060a825800f85f75f800a223933c0046094cd6500001880aa0cd9803000004810c080012541fa3c808a085b48002409d5900114221118013408001371ee18080ea0334e4010264afc8007008f1f5d000018802a01dba4002422e444001e080076d0acad080c0080031d05f0708104080023b7cc4488048192688006026c61800b208d084016416137400a6,
  0x8003970051c0806626747400c803631c008203066000960802c5900056480aa08003350650e080cc86a118005e050a9c000e080215f001790802e0809bdd004794801a080129720d52082400805e2b00032080ea08007db00730c81da02a03800de08168110018c480400806b57000324800e080029308006530071810060055f40004e08079c900025c805a03247000280732600032080c1bd00653c804c031b5400546a02cc001e08015d70348c080482403900030676050011a4239e4003008001df080025900b6dd00bc177adc03ca0800e6b00573081b0d3afd00006080026b06a9d4808467974c00aa080009708000c5046119011a202afc001208007c304187080040a72f800140819c2d0003a0809c08002090b40c880180920b170000388042083e1cd00035c80540810873001dfc809601e52000d00821d3f000c00810a4db45400100841c9500006c8014aabed4004e,
  0x62f080010760248000c0805341025da08030136a400020080109d10040080ac04d2c800320810ca3000d1c803a1608f003b00a56ccf0000108060087bcc5000050801e080202909ffc4803c07097c00164afcd000e40800083080013371db5900481fa0580098181b28005808393530001c8800c0800ce504458080a808004fd308790802608022a3000d0c80ee0209e8003e036e5c015c8a91240214522b64002c733cfc001c0805215000b6480140825d7b000bfc804c07eeac021e08001af080074500c26100363d033c001c15fe340062141c9800ac08027370007e080566d852c0088080042d11742c807208000f1197dc083e00800095080022d02170100220568d400180800449007efc800e085258b000070803a080003d20a8dc80c816135400ae084bb0001e0800101041bdc80580806ca10016d4808c2a287c000a08000a70800409062f89007a66a58c0022,
  0x587cb80066080808f0008ac800e080058f04fdc081860806d0f001da4801c0800b89235614801216f008000c0800301021b408024c9cd08001898ba280020080046301dea8806408003a10153c0804e0722c401e80802bf901912c800a0802d8905d840800c0eeb78001e080155f00621c802017e1a401c608013df0026a081041e0ea8000c0a9600005208001d300df748050080a931009ae480760802ce900cd5080360806d25018cb48176080139103be88817e04b5dc0054080067f68aef4801e03a668004201ad9c0020956894006424b2d40042080011b080068300d2a901a608028bb00213480be08000c1080042d014641000e0801915032054804e02abc80076d83024001201dd18000eca5dcc004201d39800224ba044008c03646c0042880b88011e03567c00e052c2bc014408002dd020a5c81020800b230014f0800401e7c80008,
  0x8000f11be5ec80240877e1f0000248006699f9000060661d400440316f4000498c1540140080010d013a5c800a0ea480003c08cf0b300001880060800cb500267c802a13c51800080808db5000218801604b83400140862e6100017c805e08004b100fdf88044a8d300005807887000a20805c7d02a84c804e080a0e50002d0815c067158000208172450018c4802a08001f7080033b0183e10046080605f00159c804e08000a701d71880f208005bf07fbbc811a1e1ba001da0804cfd00344c82be080262902ec708108220ae00064023178004ed8768c00320801ff3000d888012080357703497c808208011690089d080fe0aa704006c1bd684003c081816700076480460800c9d5a9ac8805c7ccde000640801777019158805410000c117ded080240804e5f00f498800e2eb584000a0800dd37ab3f8804201ea74001e08000651dc268801294de4400a20945f00054,
  0x69b68000408009e3017940800608001cf080027700daad003008006f1d3554c801e0804d8d0004f88098087208900002880167ec8ac006e0801df909a9608012029cd4003c08000c508005cb01d77d0070080006b24b7e4803803f9c400220801e0b010050801e080e2af000114804808005a70910d480300805d47007e6c8012058f20001408013bb02384880180800101054958819e081cb1900077c845a08050a10098e88038109238002e04103400269de580012a894a2c0246080059f0a1160804808000711269308018232c2000060af404005008173b1000274803003cf5c007608005d5022d58803e0801ecb00181c801208423ad0004d880048d4440001294aed400560800a995807b080d232399c011408000a308001cd16301d05880240f4008a08008830c5780803c05711800360806fa30013cc80460801f97008730801a096efc00be08001a3043320801808081c7000b1080500800e21001cf08046,
  0xba6bb80024080472f0087c0800c0801bc502f8c88018362268003c080254b002e80804407d9a8000c0802f090017e080901882400016085997d00012c80085a0b2400280c3f840086081a9150004e88012080148d000dac8054080023b0b3b9480f008253f300014c801e08006d9b6434086c6043bdc01cc043dc400061eedf0003c09ef88003c454e6000421aee9c001e0879600030080006b08002650e4f01006827af9000640c03a8008c08005090038f0804c080016708001df00a969002c41e0a0002a084bb4b0002ec803c8b168400940803145001434806209d378001e08000ef0bde848094080010f08001cd09435d0060966a44000e095828003c03b9f0000408001cf02ab88808a080d20d0005648084086ccc100009c80ba53bdb8002c080389907480083d2080ae6b001cfc8282046a18014a0806cb3004d2480d208219a1000860801c44c4d80050,
  0x82538b000af0801c082b0bd000c78804a4d6ce4003411a89400140820f40046080059f08005ab002899003008000b5016c68801214993400de0806ebd003288806e080774b00055480300564640018a9516c00720868c530000f8819253078c03c0080e35f000104815c0813fff000a1c81c803d484002e080283d001ef0800e02f384001c7bf99c006c080040f017ebc801e023118002017cff8003408004fd04d9a08018080a2950074708002669fa4000c080d825000dcc803403abe4001804fc74002409479eb00002480380a1f54006401c94400362a5e50006218fab400340817cdb000144800e08006552310e8819608083d700a5e483f03eef5c017a0287580104080003b16148080ee0805387007524802008002f50114f480480a2c7c010e080416b000f68804c11ade000240267a800861365ec001e0801b3b0105b08004,
  0x802479003c188026080a35500cb2c802402711c001807ba3c003408010390017c4803008006fb01509c810208000fb66bfe8807a0a807c00120800b93132220807608000a308001f30a05e50192080008317ccd080c20800c2f0019c4811808000f1035f9482d00804d9b025e848024280000356e7e4c07a08407e900008080780933100076082546900038480440800fb50011fc81260ba53001600af470004a081ee4d000fec80160694b000300800649027db0803e080095f0dee54802a0802c3900f860801c080281b037a28808a063b04000c080085d00963c800e0ad960007c0908d9100004880202e2368005402c840000408016690529f88002061ae400ac081d813000cfc804e1494c0001ea5407400623b44c000ba08003d18f8d8c858005657401fe08027ef0459908030082893f0000f0800e03d9c4000aade140006e080139d00131c802e73e1c8006e0802f7508a05c801e,
  0x45dd7800640800035053ac0801e080016f0383c4802c0828c7f0001e4802803d47c009e080dca9001760801608012710348fc805a080075101fbc0808c077a9800580809145002b0880143095f00016080074506768c803805828c008208004cd0d0c5080500805b870004108072080b377008fa480f6021d40041408042dd0013e8800412bc10002a080023300693c806e080121f3c8660803408002571515d880a8081005d001ab8801208000df010d948018080088303bcdc809c080015b23cf7c80420808cc500022880d20d28c4001e080044f00cd08804a080122b00449c801e275db800160800e5d1256c480120808c9f000a68801a0808d410079848042be29e0001c035178018208006170076b480d0096f01500000c83300800259008334802008007370147bc80540835a2300040480d60d5870032003c110003c135898000a02b044003228c060001808030fd00283080160802b4f007914801e,
  0x8005570083cc80b84ba4dc003608001b704d700802c08c6f8001ea6379c006c080018573acbc817e0800101081b88801408ea017000010804c0802ce1000e58800c0800551032dc080c6080152b003bdc800e309388000c18000079ad200804205f6a40018083b7d70005ec80ee0802b27024210801a0f454400100800f310018fc837e0805189000ba080020813a1700024480a2080014b1f2c3880100800b93001398809822035800340802987015c608366080018d01095c80d20802add0143108008080069d009a60805a100002f903b848040081e6fd00015c803c0b7b3400ae080009d01711880ce0806c59015f148010bf205c002029d9a4000c54d5ac0064100051b003c54806217fd88006075c5980028acdb98008c080bd0d0004d0805a2ffbe4025215ab8800be080014b01251c80380801b3100131c80461e480000381000139540890801233440c05aa080250101cc688008,
  0x8003e5017d64800408970d30000cc80620e9d40006408066e3001428800c08007cf0176a08060080001d0d2c60801a0894ad10000c4803a08002f9027c78815208018070e5fc480b8080059522bcb48032080ab07000380809c080269f0031d8803618c57401962efd10028e0800f400740741bc006c02296c008408558290000648168083c7390002e480660aebb00048080148d1c52e080060802239004e5c80ae0a782f3000008807808059210034188004080094d0063c08018080031302d3f080202eaf30001ecdbd1c001c08000b3178e6c80429a1c2800b0080703900c6b8801c195240003c03f2e800060842f0b0000cc80ce0801471010420809a90e1e4002a0819f8500016880480800067100006d04ca89013e3ca6a404f43fe68c00240800905053b34809c024e1400182797cc002229b050000c080958f00034880020e2594008809cf3c00665cf8c8006e,
  0x80016127330c80c61642c80134694b5000be0800fe900279c80660805dd70005e8806003c3180060080382101ffc88152087877900004c8016050418000e082f3a700022c807c366fe4000810b5e4000c0800eb100296c82aa7c240800e41d69a000bc79b5f8002a02fffc002a080031d720800800a0801529062bbc804e08028d900f6f080fc080006d041448805a0800dcd009ad4804466127c004808001df04f8748004080090500620480204d6df4000c080bf8d00133c80302fe4b4006c080193300249480a00816a9500192c80fc0800427beec54851c08000e508005990105e50168026fc40020054164002a0893bef000020800cb2aa28001801a9a8005218c0cc008008000c50244c4801e9c215800541889300064080015d080023904cb4900022260240042050f0000340608e80050036928006608558cb0000a480720a7e88001e,
  0x3f614005208088510004c8806c08000719b8800800603c594005c0800c732ee58c800a080a76f0001688068080bbed003968801c08011e70134a0800c080036d170c58804a080037300e0e480880803e6500f27c812608022b71004e8805609d2140060038054000a9288a8006608006550bfafc8014071834012418bfac03d4077d5c029a96848000166fc6e400960910225000018805672494c005402b964000a0ce64000140b3f980030080015b1e840880be084effd0003848012080064d07ada8809008008299a0ff880507452f8006c0800871c1d900803640b92c00940800443635d2480200386b40028094404003c0db59401bc0800b578f3e448006080049d028020803c08004bd097098801209681c0002d7b6c0003a0811ca70000cc8050019f8400761359c0007a08001510800463026fcd40ac08124090004a4801208002650e28308066,
  0x803dbb0004a8801077d2880096081a91b0003fc8048080474d004a04802a08010b1000d6880ce169b940210080a5d3004d24818c080ae8f0005cc816203cd40002a080271901fa5480780802197004cf4801605d5100096080055106957c80120801b73000f0080a80ea3f0001837ae80002608b42ed000014808a85fa6000780801393000b5080222471f400060801d7100bbe0803601d97c00304e19d400661f61b8006c0803199070710813a080c0d900232480e2080028d080065300a0c9019299a9a400780e7bc4007e0850f53000198804208038410012b480300ac434001208033410122a08078080041b0069f0800201d8fc006a0818247000738806e08002e3004e8c8066527650013e080833500460c81aa080055d0075e0827c08030df000b68823e080bf5d0017dc804a6d2058002209a86ab00000c80083f51ec0046080153d07582880020800dbd0040cc802413c88c0018,
  0x800e950432488062080a32100ce9c802808001a3080020b04f83d00200800e0900250c801208082450001f0801c080060d004038800808000470a79a880223b3754007e0d1f28000e063e44005a12fff8025e9b44e4040c0800295024b7c813408001990592ac801c1717a4002cb2774c001c080b993000b94802408320570000cc80540c714c0014082d5f90001848028080096b002604805008041590008bc80940845be90000b4805002dc1c00dc0d050c015e2d29900012186b140040080f7810000e4800809a327500001480340800fa3097c748014080218501361c8016080017f022c8080261347f4004e0800bcf147508802a4fbb8c0172121aa001560804e35000a74824c078d14000208149c50019d880640801ce10092d0805a01dbbc004a0801ab10a5bf880540529a0015c3b5088000c08039fb0005308010024ff00018080025711a3c08002080141b003adc805a,
  0x1e87ac000a01a7a8001e0800e21007c5c800e0801115061820800c080146b131df8800408002f508003d101dd01007e0944340018080023b0f6f3c800641ad38002407f080003008f4f6900006080d408029a10110a8838e08004c100db9c80ae08004e105490083740b7298007e88bb9c0030080ae2b0026bc80123f6da8007008029bf062ad880420f3894001a2eaf00001008079d90131a0800c080184d02a2b8803e0800241050c3c8004038bec004a25351000840b1ac87000008802e4066a4001208069bb0004f88038d13368000a16b954006c080004705b704809e04ac90006c080db3b002bb881f00801433006648806c0801381123000803040f1a0000e01e79c069a08027530279f0801218d5cc00300810ab9000c6c80540635dc0008133b04007808002cf080030500a4cd001c0800851001b6c8008080973700b474803c08003f500478c800a0802ec10081308024,
  0x80486d00a2b48122031f90002808003ad05aba080420235bc00302b4f7c002401b39c006814006c0010097f8a500000c80020382c000306f72200006080329900bb4c816c05b9d400420939d8009e0801f0f000be480fa08024af005928858a0801b470184fc80a02551d40078030da4000c027e4c0014080135d09215c8066080063d0067788058859d880030060e2800620c1e7c001608019a90082c8804e080014b014c7c800e0800935002540802a080855d00022c802e708870000c0836bfb0000a88038080037708004e100c4a9008408000c50800191016d010034080006d080023b08a52900266aba1c00a084257400c00843d8100039c80500391c402c4080f84700206c84e6026068003627c0c4000a0e5ed800360370ec003244d26800ac0812a01000750803814c080004008038a7000c00803c3d5ca8009608000e30118748068,
  0x5a2c88001443648000ee7f2cfc001a0800151012910804c08001b100ab18803c081dff50001e08026b209b4006a08002a10078c08006058d04021208000fb0131f081c0080247f0bb3b081280801bef00f5c080300d276000ac0a7e3802a21265fc004208005e7010840800a0814d7900375c80060800209062ca081380802527098f10806c022f38006202351c010838866c00304724440082042ea0004e97c9d40038081daf7000e6c8006094ab57000028802a08043f1000e2c806401d274003e04ddd0056408097a50035a88030126c28000a0800373004a7c802006ade400244400d400cc08007132f61ac80065e0c18003a0be0bc00021a4eb000ac0801c81000d6880c834dd08002a080127d36a61c800a080201d1122c0801238fcf40008080529701f43c801e07a3f0007008000610789f0801a080076d28f5348064,
  0x801db7058ce0807a1642ac00180825c670000ac80421f76380058a7bed8049806463800382050a8000a31743c000208001755584f0808808000ad018900808c3bc2180018867a8800820804fdb004e3c8002620590001e080267b00baec803a1fbc0000c00803ee1032b8081d6080258d00e51c801208011a70033b0800a033b4c015e841b2000e806ed300006080e7f1001c5c801408024050055b48078080232901511c819e0874d11000070815a0800d4f00b00481ee6c08200054080281301389880280800233009dc8800e08c1bc000608000c10ce600800a0872df9000054800e08058550021b08052077544004e080012500e250807e08000b5143e8c805c0efc54009014edd400d00808a190001d4821208017f5000ff880340824ac100039081aa0800829367914800e080102500c3e0804203127c003031e844001e080743900170080908c36e0001c,
  0x24aa18005206d41c001a080017b0b6380807e080097700c37480882204340008042a94004c0893ac004a025258004c08000e52cd660c038a2eb3000180800bcf286c00801208006a300482c80120800043080006d05f759006608002952af9ec80960800c31009a40803a08111790038048008080e61500019c80540805705026254803008f429100006481f80825efb0000bc80e208003b301d88080de080150b00546c81380b8df400ec080aa470002bc805a03ced8000c08014450de050824444d9d8000606036c000e08000df01ed00806a02cea4003c080007108000837fef2500180849b4001e0801877001638801415d0a00042080349d06fadc807c08bf4400bc03c244001c0827dbb000d8c802c08f68c0016cf8df0009ec40724033408c814004e080285d008f7080e08f82d0008808001cd02a8a0805c0800d8005808000350958088026123ac40046,
  0x80163d00ecfc80244b95240096080061f04dff8801c997710000e0801fbb06d964803a08032c90317408036080042d1136648038080c14001e53dba8001c263d30007a038dec007c26a1d4004a0808d5f00031081b0080089b0095b0805a88b1ac001c08742c10001bc80180800269007c5c806e35f00800d00800d13001e7881a608ba5c03ea0801a6b000f9880040803eff04791080140cb858000a294b4c0036b48bf8000604dd0c00b4080084101992c8066080006b031f388014080224b0e8940801e020d640064080074b37673480d408647a5000074805208003050242d08014075ce80012080f367003a3c802a01bb90001c081e8d50000d8803011d7f8000c0470a000060800d8d179b2c80140800b230cd144805a0afe8fd00000880280806b41001878839008038ff01dda8806c08010c900ddd08444080004f03d51880540246c0001e08073e70052a48056,
  0x7a640001a0800fad00157c801c081cf4b00020480f608b988b000048800808000fb080010f02ace9002a0800dd575111480101af1e40026168388000c05c800001c090708006805ff08001008021b5002d188072080032b0458c4801a0806c35004dc080e2080f409000144811c15187c05dc1cf42c00ba0603680210084bf800783b27180006085b76f000034802208079930002b8802a115d4c001408041bf002da480100806607001e3c801208007b581f438801e096841900000c800c94c974003cb388b4000816d32400280800a130a070480060800a8b20de408036080033b03e8bc80200800b934ab7bc800408001d300e58c804e080003d03b2b0801e08005bf7caf948044d3511c00280803c970017ac80d263d008035a27a8b401f808034ff0771e481ce1b0bb8028a080da23000374801e607ad80028080491902f7788014073ab000540851f190000f88006,
  0x80010d09f8ac8044075aac004208015970058a8801e08027e3003d348024b609740058020b2c004801a97c0086080127923b1c8801801d668000a76944c00020819bad0000e080d2097bf6700001c807e0b73400142080161506ca14815203b4e800960218cc00223ece6800a408051d30023e0802808000a7080015b0427b10006368fc4000801f08400281fd9dc007a086b7003700800239063930802c080da7b00701880b408004251f7230800a080151711052c8036080044f17dff0801ea9e2040030320d0c0032082f617000230819202b49c001c08001f300e934802a080624b00ed6080b008003df242000804808006f70032f0809a01efe401d60806809012050816e0800a75012fac80be080067f0a2198809e0801807000e54816c0800b15018e0481320801237057840800e080337300c124805a08018d909b150806a6fbc64010e2a9c00000e08000b54665bc8052,
  0x8127d30000c8802808189ef001ab8808a082cb13000084801a08002ab01037080b208054e90008048062080fd9900156880d610000ad12ac74800e0800139124e80801e0808293005e8480e8080023308003b3023eed00620800d690344308022080059f0a5ffc80020894ec7000098804601d1e400268c7230010e0801e3d01b1b482d0080052906d00483b261f1d0000e0802b9700d4d4800a1206c0001204077c001e7162e000300800199072480805c080038f054ad8803408016971162e0805608303c007837450c002808030790170dc802a080188500ea60809602c04c003208031ed000af08028080001f3366c0805a4d8794006e0806475000410819203310c008ad1e13801840805093002d30801808060730051c0800c403f98011c0bf17000e835322000bc08002a100e068801e080b40d000ee48040be524c002a0804fb7003528801808002ef01f488809c10d5500420156d500036,
  0x8038710008a0802a08004a920e41c802666c980001c08a8c89000078803c7ff8f0002c0801c13004ac881481b59e8001208001fd0101948002080902500acc0802e080b4c70005c48024080006d1af1848096085ce07000030804a17921c00460801afb12e9d080601abef00164080026b032488821002e08804b03fe5280004080b75500054080024894cc004208080db0006b88016080cc4100081c80a2020868003c087510001808113950002a0801a0212a40004166254003c01a124002a08004a3638418803c080440b01e96081980800e59003f30800e083fa9900037c802816094400020801c450074008060085ce2500014080160868ec022e424a280122178e8c010c080016f08007eb00e7fd003804249c009c0800dc9008174806408000bf10e8ac806808141370006348040180cfc009c19b47400620807bf1002de0808808024cb002430819408021c7072f088030,
  0x80095517d82c80460876ea10000c0807ed77d2c008c33e194004004272c001208000ad016b48803c0800137080071f00c211000804e88000a65dfc0c00a808000890517bc804e08cb851000078808c0807faf0009b080a81835e0001851acf00010094fb0007a1305ec000a08018b901f068803c4bf4b001e8080273703664080d809295e100001082da10248c008a08000ef080036d063a99001e0f5a6c0030080955701020c803608080ab00024080e008035e7035f0080040803d1b003bb88164359c3000a00805e85000db0803805ea8000780800c8903ca30807c0800971ce4588800208052eb00510480ae0802d1d0b6b1880a808008e1005f388016038afc000808050770074ec800c080033b014314800608015cd03a5e880a80a0598000a14aa5c0096081479d000288804a02b5c400e47eb22401fe080051502486082e837351000300800cb3030af0800a5ca1ec001e,
  0x47e644002408000ef088df48054a6c5cc0014080113901c0f480340802bbd02574c802008d23c002e08001df08005c90085e10038081410004c5db178003ca2d320005a0802443040524803c76c80c006208421270000d0809a0b2c740140080090597459c83180801c1900358c80ee0801ac9008790801a13bafc01bc080dbb9002024802408c1cb100001c805e29c580001e03a59c004e0215e80090526b4800745de8a000340805d05004938809c08000fb2d0c00800e08038cf000b1480be037cc801024557cc00300802b5501c44c80d408004a90068ec8112251898008c080aa57003fe081360a356c001a084580008e082975f000144807436b7dc0034035994013401df840162224498020416c120004c0800565006d6880180800449005628803e081ed4008207690800c6080072706d2fc805c08630110000648084,
  0x80035f0ec1a480b8504fe400aa076cd800dc080085321df2080420800a67326c648012080430f007398809c0804c0d010800802455fcc800780d7958005408001399343e08084080025f20f7d88014385bd0000c08345650005a8800c26b640001c08019990b27588030080010100df98800e080067f1fb8ec802e0807ca300267080140511a80046184e6c00360801d75017370804408249850002c88048b7ac88000a0800241022bfc8026084067b0000b8801c080035f01a9a0806c1db45800960b5e9c0092180004307fe08c01c08171b9002280801408093e50005d880700487c80074ce4cd001da83f85405461678f0013209d01c005e0800509004a70803808021af0044c0801608001f702bcbc806608001390800577010189009e0800acf00a544802ab506d80010062688000c080125300e7008026cad834001c,
]

theorem S0 : RSFrame.seg 52065266000000 52065266999090 0x410400000110500114000114100000414410014410104145040000111054011404115410504045441005551010410404014515004501004514410550514400510555104154054515451104510555505555151551455155551450451551455451545551441451555414555451514555555551555555451554451455555455451551551555451454455451555555555455455455551555551455455455555455555515555555555555555551555555554555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065265991808 0x0 D0 7592 = true := by decide +kernel

theorem F : RSFrame.finOK 52065266000000 52065267000000 52065266999090 0x410400000110500114000114100000414410014410104145040000111054011404115410504045441005551010410404014515004501004514410550514400510555104154054515451104510555505555151551455155551450451551455451545551441451555414555451514555555551555555451554451455555455451551551555451454455451555555555455455455551555551455455455555455555515555555555555555551555555554555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065266 * 1000000 ≤ n → n < 52065267 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065266000000 52065265991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065266 <= b) (hhi : b < 52065267) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065266 52065267 RSData.cov b hb hlo hhi
