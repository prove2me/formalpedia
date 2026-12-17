-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065357
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:59:49.250549+00:00
-- url     : https://prove2.me/submissions/385afd44-c88c-429a-968a-27517b058453

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065357. Every even n in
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
  0x816ceb0005f0807808001916da60080703959a000b41692a800de0804e350207848102566268003267ff64003c029d44004c080321d01209c801481a604004c08104bd0011f4807208037df06e76080d808007bb041d9080124904dc009e080571f0016d08016b8ba5c00600815871000c9c807e08008e9016db8804a08017e9000cd480343c24cc002a0834937000108801a748234000408081af0023c4807a080786d00c3e8810201a5e404ec0bc924028202094801a208934b70000cc8014577234003a309cd80020024cf80034080220f00300080680e9a10000c0b4fc800042ca69000062ad1f400b408813bf00012c805a94eaf80012065e74001a08ffa3900001080060800f95000f8c80b20800bb70379e080540326880062081c2dd0002bc80761c0e1800962f205c002c08007790060ac803a0802327001d10962c,
  0x8016cf0013808044432128001c080109352fa40802c048868001002a1f800d40809f3b004e2080280800107080015d00f2d10110080084100c290801c08076c30063d8802a05ca3c003e080166d039c58807808b25800240804337000af0821608003a9069c8c8168080070911296c849208051110029b0800a0813bdf000b94801808003b909d3a48006c4a2800056081fec0004bd33fc0038080cd810014b4803c22a27c00220800fd3052fe0801a1bb764010c03765c002a08000e90375008012b298cc006608000611a88308012535cd4000e27e33001fe081393f00178c809408000b5022b3c8008badef4002acd16a800b80803ba506694880ae69d224001a08001df00ba88804008000df8ad0388060063e28003066fee8000c085b64f0001508042080011908002ab0453e500500d7dac028208006df014b88806c080007108921081ce080063d04215480a008000b503d5b48062,
  0x80035f014334803008039b30043a48014059e3c00a2080b39b0002088016bb2fb400483782ac001e080031d037cb0801e68244c008ca05fec00420800e9b004bc8807c080587b012360806c35bde802101acef801b80800049080008917211900401d67480026059404000c08ca92100001c80280801af302c814801408003b9054ecc801e08da6001f8049e500078033a0000720827fe300007c811a0849cdb000148801e0800a3d09eb1c802808010bb00b094805439a7ac00060800dc9156bb880ba08001250184d4800c08005990030b4800212e6f8004c13998000683353f0003a1f43f401a670f910020454c0b800221ad5ac01260bbd8800680808c9f0015c880100800bb9003528837e080eed50045cc8008149ca4000aa4d918006c0806cc70005d080aa0804faf015fdc801801addc00460803ae100a1a080321d43ac00be,
  0x8005db0215c880fc0575f001fe080db2300019c8126080136d011f68818008181f700155881a2082a64000c0809aff00024c80023ac14800364e1b2c0048080009701eadc805e0801393002130800601e834002c08023c900118c801c08227d5000174802a080430f035640808c04af480226596acc00ae669300006e0801d95003d9480fa08001af080042503267100480800097080009d030661001e080017f41724c800c1730c40014185924002408203650001dc804606e7f0002a080103f01f7ac8030081e1ed001104807403241c003c699b6c008a5242a8025e08006a300286c8126087f53d00002080a808005fb0057d0803650075c003a0800f31005970801204b30c0066080be210081008042660b6400a208008ef083dd88072099d0c900000c807e080107b0338888044123050012c5f0a38007808007c301a6d8829e080018d5bc4ac80c21755c80046080247f00557480e4,
  0x80026b00d80c80240800fd90ab2dc803c0225b4002c080bcd500128c8016080025904ada8806c060750002408008e14a4348806e08006790052fc81da0800a7b345b78803c0815e0002a9130fc000c080169f002c8c800a08002510247e0802a080043f0bf33480360802d6100fc6080ba08b2f1f000054808005c75c0052081823500145880060807973003e1c80c008001f379f77c800c080077900207c80060800503011c88802a0800a99004f8c80b4146214008c0804d1b025874800616d368005e06681c00a820036403ce080387100715080120800655070e94806a08b674f000018804a04a38c000a08017b3002c70804e66321c003c98457c015608000d30800175243ed1015e080036d00500c800a080059531c3e08032236e9c0016035910013a08003c70206b48016426b70001e08069b30003848032080001708001cfc10611001651d23c0102081408300186081221a55a4001608006110743d08014,
  0x800b89032940802c082e795000188804c08002b3a6c2308044080177700cea880100244380066d5aaac001e080051b01c02082844271a8003a4359fc000608033d3001968801a0315a4007824321400284ecf9c005008012230156ec80180800e95077644803c4e9adc00f602ca7004ba18bd54001208029e30272e8810e08000c590e63480140800d2d200c2c807608000e548b86880080800f59002038800c080004f0800665044481003408003a90127f88026383dbc004e08006172be9d0800a080125300ec94802a14e128004a149ecc0024080440b0077ec817a0800bc3020458801e0801a1700b65480ac02493c00c008001bb0f6a5c80660800101012588808a019e840020cd55cc0088027b640036080253d022e78801e080170f00bc7c801a497d980046080178d0291e480b406e8d4004416c654018008037df009a04821c0c1d3c01f20aba40003a,
  0x4a1c8000a0800f4704f9d4800c353c04002608329ed000190809a08023dd03312c805a2cf47800600817423000348800c29b050001e0800509004f1480bc019f640004449c6400260874963000128805aa7aa64036c1d2cdc000411be8400240f381c005c377a94000456556c0012080165501f1e88012080204d04db5c8014141e14001e08000c7080017f0271010064080012502d438804e081f8c700059480f208213fd000f28800a14247c001e0808cab0036d8801864ef78002c06b920008e8c49fc009608000e3080090500fbb903fe0a861c00164de530003802e40000360803a4b0006348006080644300d1d88058080014b0c6cd8806638cd54000c08085db000aa48044081514f000dac800a0801db7007d288032468034002a08087f700fb608120080177b00212081425eddcc00d4b67f3400220e69d000320802ecd01074480a6,
  0x800b9300aea880020800eb907b1dc801e0224d8007c0808609000840800e13afd4001e08015050028e88058106008060c08226000aa080031d004d54804252c4d8005808069e501684881700825a83000a28800a0801591000ec4800203e360000a0803d9106153c803808491810000348082080438d0295c8801e080ecf500066c800e0800c11278a40804e62717c007007bbdc00bc062084001c2d261c00020570d0003408207af00028880240800fe900fae0805a1c75a4006e3d61b0000c08d41b9000028801e73990c00280b895c00621165d80066304ef400cc034bbc02b2082888500062081a81ff6b000ce080262906d8f48054096342700001c80182e3b1c000a08011050135a8802a04ef6c004e45a1b800300800e35200b98814c22a4e000d2081ccc700014c829408018d7011d4c801c0858b3500003c801401ab940096,
  0x800fbb1601cc800a0801d410a53f0803201f78c003a025d28002ab8df040024084aa400180e8d040030080130d0eb8fc800c08708b300005480300800529002f1c80323fe3f0001803d700002208022390035dc806e080008907f5e0807008000e3ba9f00801e1eb5a400200245d40070093d4af000024800e29078800c42c340000080808c270003108058081bfa1000b408072080bd95000dbc80260eac70006c0843c800280805a9d00061880720814791000dec80b408005a707f8e4842c490ecc02b2080258d0010208032025ce4004c1362b4003208005f3025280802e080015d01956c80182ca3b40068080f8710004fc803408004cd06009c805608002575c779080120702ac000c0844ff900006480a20802417000fd08012185d440012dba3e800d60800449015d5c803e080c91100086080180219100010080002b08000836a14f1004a3d8b0c0022,
  0x1c614002423aa14003c080cee700792c803657a60800120800b0300dcbc804408002b320b5d480220800761799ab8801e08017c900ac5c80300800da323f8a4800c01ed7400180807b3500c7bc801e08013430054a8801e08039790106a480561f9510000a0541a4006e3e01e00442083bec00260804fbb001990801c08004ff12a72880260807a0f00034c811a045bc802ca080561700096480305bb5cc00b208000971665c0802a080215b00093c800c0807bc7019314801a83e820006608cfb4100007c803c080ab9d004b1c801e0f43a000660800d8700be9c8046076ab8006c0800493003c308092080f2650038b48040080c8110001bc8006080e663005c4080023767fc00ac5bbe1c00120468c0001e0802e6f01f194806608002e3006228808408010730cd770803c08004a30113b884700800083080018d0363f9043204c954003a080c7190003008012080cc0d00012c803008005770187d4802c,
  0x801b2508c11880484b56e800440802a730273d080520800d210037bc800809455a9000014805412038c001c08190510003548006133230002a08002bd026a0c8008080142f0229cc8034bd81fc021208003350087a0828e09d304000408005f3008244806e0804223000fe080160800a6301c5fc807a91e980003a08007f7002bd4805a080050962a3188018080038f0226f881081972c800c20801183002d34805208071c9002370806e0803b400760800223023da880aa42484c01960849d8000c058e300072081500100162c8068080f8cb0056d4800c080264b0a841c801608000c502dc48806010e49800480801bef017c28801408009f500a5a080220d7274002408017b3021ad4802a082d9f5000240803e08000f145e51c813c08092b900f56482d20804c800060801c99004dd480100823ec100015c805608004458dec3081da08003730328c4826a1074e8006005f8780004080002b225a808066,
  0x8000c708002e7013a4d004a08081c700a148806a08000df0800371023d0d008608008a5003c08804c08c64000540817dfb00010880421eb9dc0012080006707a610800e0800bcf0a7e1c8094081e5890000b4851808016f90320ec809429be0c00480aa24af00000c80260811ef300035880280800a3d400ff8812c0800a6f1645508008080004f02f440803409a87800125bcc8c00da0817249001d8080160870b0100003c806e16631800e80800b29005838805c112fd00030080022d08004070067d10042081042100086c8018025e9400488319bc009a1bdb480032080064106a10c802803ae8400b4297e4c007a097b58004808024a100b7f880a604eec4003c0e091c00323324100216169b1400ee1bc2b8009008018b30009788054080467f002b80804208006f1d35564803002988c04c408076b5001abc80fa080236b08dc608008088429b0000508028080013300d5c0802c0a72780010,
  0x4a4ac00587d6fc4038a0873b430000488348627a98000808028070007d8806c25fd00005a08000b507c984802a06ed28001e0802a6d001d6c801201b5f8000a0456b4000e221c4800b408096350004008010348d2000020801c5502afac8096080333500aab0801e080631d01b91c803a0800623018600801205637c002007ccf400160804a570034b0801a0800d79001f0c80180804531018f2c80d808a31cf0000348016535e30003608007cd003bdc803c052df400c2081456f00116880540805e2b000f20801c08000671f34e8802c0809e8f000cb080880800ac138b08080e60800acf006ff483ae4114b801745515d0011805ae40013a080319108c4ac80041be1fc006c0800c830573b480080230fc00100807e4301560c801a08000612212a880460800f4f03f78c802008034130052dc801c2f1b4c008a0800607005b508074081f27100035880ae0bd80670000048070,
  0x800eed01d97c8006080006b050b6880de080009d08006f701fdad0042080217d000f1880d80800c73001f0881400a2af3b000008805a08027af004d5c804e080560f01cc1880303a00480040033d08001402e3a0001e0259240004277e6c001e09a020008c0b1ab8d000008801e0806f8f003c7482140802d710010a480cc080b119001fd4801208381d7000198808a08014a10ec0f4804a022d0002103ccca0029e080bcab0002f48230080432700047c803405a06c005004b1340028080048102949c80320801279015c588006080016708002c500ca1d005a1278e80046083e50f00003c801808000c1155604806808503b900004c8024080d709000434802808000a70f54fc805412c0fc000e01b0a0001c7e1878000c15ab90006611dd7400b402ff0400420801a7d0009d8800c080010d0224408092080fadf0004f480402530a400982fedbc00103233f4003e08021b5023110808a,
  0x8005291c13d08054080b8f9005538800e0828a470000f4804808456f700015480300800191018e9c801808004270063dc801208029c3089f08804e0828ed100007480a00b7aa400320800c31003328805448f6400016a8027c00180989640020080902500125c8022080032b0b2c2080600809ebf0032a080780485d0006e07d744019802af4c022c085bf0700024c8080080a79500037c824c06ece4022e0e0ff80034080595d014370806631eec400068a0a38006608006a10437c48018979f7400120801ec703037880960801c8b008ab48008100041b012b2480120dbfc800407a8248000c080004f08001b1077d010054080585d000d08807202a1740008027e8400ccb00a8c00ae037a900124d79538018606c4bc007806642c00020538a800061db07c00dec5e72000e873b570032601a05c003608008330023488052,
  0x8344d40012c93d08001401cc00003608010bb001094804208000970ca3f08036081dce100007c801c0800fa7029a2480b002b1fc004038eaac0014080042d012b8c81780801837000c9c831808004c16a4f64800c0800bf505e98c80481d95ec00ce078500003c08024d701df38801c0805dfd02aab0805c08001330886a880a00808b07000618824e05c0e4008408052c70023bc8060cd748c00480811dc00120800301009a4080660805a85011b34804008001d30800329008acd005a2a99c0001208000fb0f2de480380800fb501207c802e0800c6102f550800608002c5628e3c80440640e4005a08002a500f8f880342648a00018081f6ed000090804e080064100291c801407594c01427465c800a4080017f080028706382100be074214000608b00bf00001886840804135002b5080120457a400147ce2b400d20820c1b0000a080180801da7006290806a16b4bc00660811731003f308030,
  0x9ee640090acac5c003409cf0a900000c8044b3af1c00240803c9700073c802221ad70000803ade0002a06392c00420801aff000b988022024e1c00b61719b8022c080010702940080a208003e50eab7c8024421b54001e0801327038688803e080016f08005cf00cea5001c07f344007204afa000aa357d4c008224c5b800e60802e6f006ab482321a1fd800540410d000480800a3d001fe0800229564c004e080730301aa4080b40800f0b003908801208000ef31e7fc805a08035d5004c008042081e461000b748010d8f39c02060800d2b0a66908132083c67100028c82760dd0000010080308505ece08084392e08003c0805419006660803c01ee58011a6bc55c00780c3e9400800802ae301d78c801208003d7b9d0208076089f7930000e4800e36d5b800f0c5630800c42b9050002009eed00028b46ea0002a,
  0x81d945000314801c08001d301c19480660801d35002b80804e2c6694005008001a50be63c80ba08017b9000d90800a2f8374005c0808131009efc80540800d3d13e62c800a08161030000a8806e0808e79001ae48058082fccf00009c80500801d95002f1485ca1f815801f008002810abd38811c4e9110000408000ad01660880a202bb9c00e0082cee70001ac800a08000499488708038a1b8a000300800d1f009e80800a0692c400182434ec005c323fcc002405c1d4000a08014e3083478800e082ea7b000074802459ed2c005e08001f31a9748803618696c002a0802aeb002c888066026b44002408015410275f4803e081c549000a2880480802ecd00b468800c23f5900774a96468015c0800a81004510804e080c1c30004ac802e1d78b8002408051f70004b080180800191445800804ead049c000608005655c23c880248637f000387658e0003a0809ac30007748050,
  0x7c9e3c000258e280005e7c5d1400540d2da4000202c9a800100800c31157db8802a0af434000601d9880048118578006c0343b0003c08003fb008e688048078708004e08002bd03074480740800cbb0050d4805ed479a800382cf468001c0b63400002081f18d0018dc80103dea14000c0978f190000248062080380b00e240801c08170650003a880c206a9cc004617d22800802a7a380108293e18055803a73800a60b9e8c00721d5518001a124c3c00520803509001ef080360801feb0016a4801e08023f30058f880360892d4000e080a729000700808e03f864001e1741c800303fb6b800323cca04008a0800a6101fe50801c08007cd063fa8800c08000650c82808030109da0003c080007f0800377049339000608366dd0006fc804e0252000012080004f080015b03e72500180816840014,
  0x82706d0000cc80060801d9f001020806e080074506a264804651e628002c0804c57001be0801c08004070084a880c60800239127e848006d47030003814a820000c039728006015f118000c17d950000c080644f006038806498ee9000ec178f4800cc653ea001b008033670004c0822c0800dd301fc98802a08c3bad00005480260803dc100cff8813e0803d9d00bac48322b4ceb8008008142750000b88036af6574003c0800b51399b24801e2d65080010963a680036c067bc0012027d08000802b0d8009a9ae39c000c0599c40068081bc7100089c800a080dc99006858801e08021e90033b4801e080059f0d2d8080a2035f34015e175e80008e080580f02096481520802755000640803a080312102e62c800604d34004d61ffd44016e217538000a07a34c002057f0bc00180800c73028ae4803c111cc4001c,
  0x8004b108004c70080a1002618131c00e2080009d78ced08020027790007c08716990000a8801e080614b001794801e01aca00018080004309609080180d1940003208001cd6f3e5480b208000d32983f880140dab10005e080154900e0f480180800c410b199c8060125b5c0056081f8802d0080015d0148488018d2ad0800281849c8003039691800020806bdb00656c802e08001670136c8804a080c88d00200c805408bc8ed00001c805e08000715f32e0809cac57c8000cd75f500096042324005c080008392ceac80fa15e148000608000b501bf0c84bc11dbf40032083e551000050802a198ca4002e0800b150022e080060802f050019a4802c222f4c0036130e10002422637800040801a17002f40829c31c5b802920dd85c00020272e00054394178001e1a8b9400421e52a800400802573009618805a0801cf90074c4806c,
  0xad9f50001008329e3000450804808005ad58b240800217a2a4001e08127fd00010080602d5240000408011ab026cb880c007f4e8017601ee140160b816f40002080020b042aa8801008022670112c88060086d4d7000138851208152330024ac801c0c1aac000c03414c00140889c4001208021f5002ff8801c4792b0003808007db0043c0804e080dac9000134801c0800b65001be4800e080062b30277080580e44e0001a0cfa54000c086c57b00008c80b2080195109fa50807808020b914868082a80804d510017b081620843d9f00052c804208021dd001af880160806caf00c6fc80188e47cc002c0408ac004c0800833705cb480387935ec003408006f10070a480500744d400a8080148d00472c803415b064003c08489fd00018c80260800ac18fd248801e0262dc00480a162403fc080036d5f8fcc8076c6abd800080800281d3d8488006080944b00208c80be,
  0x82ea400101318ec002c08004e100ea7c804c04d5a4003e0802f0b007a088018080971500f788800421e010000c08001010137b880120800a3100d68c806e080325900a4c8802812d578005608175f900266c80420800f67059498801e0801675000dac80840813c87002be4802476998401960800ce5006e4083563a0ce4031c239094000807e62c0012da5e58004883069800280a0ea80014753c20001c080e83d000168808c08004c7237490801e080029505936c80786919dc004e03a6a800465cc19c000c074c34000c080c38500048c803c08019490392348030180000d596dfc80840801e49000a44820608000c1080013701aea100cc0802e7f00795885640806e3b00250080223f123c005a08047c301b34880240804f49000840801e8e1844000e0801bd71790788052c4386c004808070bb00194480020802f2905143080820800be902cc3480780800653023e8c8026,
  0x6ae168005c6e3fb0009c0813c150037d883f608008330c6ea4800c0800841012614853a070cc0002408007550947388040116b08000808008e901a068801c07005000181074000012080a6e7003a5c806c08005650129b4800c08013df004d1c802c080015d00e75c804e0800161077c48801c6e2bc0004e08001e7026f9480020800b1b7655208036080011b01369c807c0800d2100a3ec807e08000f10264c0807e08338d100012c801e0800a21a294c88014080624b010360800a084b1ed00030c800c56befc005a094080007e184404002a10365000c80804f0901856081080800d1300923080a8080011508002ab03c04106d808000e5080029508a011001016017000540d75380024080398300bb808018194e5000068e6fd4002a2abb500030080006b08000890c70b100489a260000120800af10038048020080026b082a0c80060800185328f10805208002f900adac80720804a5d001e488074087d8b50000a08066,
  0x8056ff00043883d80fe0280080080125319bb78800a08025cf076ca480300803167004434803217fde0005a02725400480803e2900a86480120864c63000028801808011ef0064b880244789c0001c1b601800360bd9cc000808002230800905007c4d0052080a8d7003558801408019ed0144408076022d1c000208016551e2e1080f00d89d0004cb57e38003c0802e0706936080ba08001b142963c8036080e681000c00805c0e77e80036081604b000ecc82ca0f1208048408091f90011408026054c5c000a17cee0004e0801d4b001644802a08081a70053d08006052dc4000202102000e804a610004216aa54001a082ecd30009688064080017502feb080180800b110332a0800e684a3c00167b6fa800240654f0009e08048b90007048046021bb8001a081122500101c800485a2bc001a08004a3697e08804028f7b8006e08019ab0fdfb480ca,
  0x8008a5006678800655431c006e080025901a1808084071e18002a0890d390000448004080f48b0059dc80322aca58002a080039703b4d48046080085115cd68800e08030b90033148088080033d5524a48002472568001e09a94c008207d3b8006c0801a2d124710803c0b5c98002c0800fa30103c0813c08002cf018d0882fa1c017c01921de59002ba081f1c001043a4fc000e0802f4100cb8080100803c6b00cea0800e09d70c00a80815cb900044c80360316d80004080044302a780805c0497c8000a08010f3044bec804a080014b3392e0804c08012bf000ca8805c79cb500058587be000542a80e801bc0800335244200801a7c745c00063c08c0000c027f28000c0802b97002ed08006120c6400540a6624000a08129dd000af880503fea280072036f4400a04cb56400ba03e8b0008608012d100cc5c826e,
  0xb7dff80026019c1c00521d17980042080142f3328748006082b849000a38804a10925c008e146fb800de080026953a99c815001ad6c021608002c59ccb4080380d1410003c080eb850013a8809c5276e00010b13f00003008000e50d46a0830820c21000b80209a0013808000350c0b7080200801d4b001ff08042080d4830054448004020dfc00020801fbb00ff2080600802659001ea080fa080f6ad003c3c81949230b4006a89c1f000180802a830093008026082926f0000a4801e073a38004e08d364300006480ae0800f29000f8080be0a1fd9900000c80084d62c4001e1cc148003a08007c317253c8026080840500be188048081a7fd000488804004ba98007e0800581349d4c805c0826eaf000a8480ca04a0a000e4881a480242080007103bdbc82aa08002bd098400827c0b2c08001808044fb01ce78809e189cdc00543300ec0046,
  0x8124910009f0802c08002a101a9088220080060d006e8881c808b8bf700001880423c7c5c0090080040f0051248014081649b0005fc80640800083080010149a07d007a083e9f3000280801608000df08000ef11109d002608093d700264880720800ce5007dcc80182f14840010080f367000f6c8056533f68005e080074f321f6c80860800c7337b2e0804c080100302053880440800065080015d0b9741031804e5500118bf9ca0001e05694c014084d24c01020690200006086af7500007c80520800e6b08ff70802a19127401dc08d696d00001c80360867a21000068803a080043f003624806204b5c0002211c34c00ce449e60002e01c4c4002408003051662b480020801051007fe88124080002508001c107c9b10060152bb000780585c000360e9e14000608008058aacc880a4330380007808003d7005c5083a8162c40002808003cb00e970808c080e9510011f88012599e9c001e080002b08002650b5df90040,
  0x8006170e03f0805817c94000ce0801bbf0014e4800408036ad00b27480020801c8d0083a88006080bdef001b1c80a25f24780066085a87d00007480422a5dc80034080086900d950804e01ba4400fe79b38800d0082f81f00040882b46ba050006a080faed0034bc81223716f800340802e57091cb080080267a0004e06c3c400525915a0004a0812f79000e448078082b297000bb483c60800151023230802a08044f90006ac807008170e7001ddc801208014a100178880060803e65015924801402a1e400100802231012324801808003b93ec7e48006080166f003dc8804e08008db0a55ac804408022ed00b6e4806408008290084e480540800977001b3c806055b93c00e40806a0701308c8278059c540040374b4400620807621011b188016082652b0001d4806803269c00166f4d70006214c17c005e31a67000020352cc000a02461800562b109c005e,
  0x19e1400b401dd4c00480806631009bb4807002ee840042080204d01e22880180806c91005d18801e0800779a8da34803e080007103b4d080a8113c00002e080013d0db62480144cc514001808008272a93f480d004860c0078d9227c007a01c65802bc0800095044fd081e6080038b00c9b480d41067240120080006d02a8248006080010d0800191015d31001e54be340072032a10004033b430004e0806d730003fc802c08028ed0389fc802e0800065043620804a080992900277c815c99959c008a08002bd00f14080160812b6900020480440801f0f016f94800a12e6e8000e0b9b275000004806a5bf5180014078820002208041cb000b9480b408006d904c5b4804e080080f00445880120fe664005a08002d753b74084c287561c00c00802ec10272048198080119b48f99c8014034ad400220d85a0000808033790045b0801c084fa09000048804a080020b09aec4802a,
  0xea078010aba3844001c08001f305d654801810b09c003818b2c4001e22a180008408024dd03f2c8805808023b100b208801e08bbdcf00009c802a6981d8002c0801f0d0b5ba0801c080103f139a58810211d8ac0078080004708001fd0866dd001e0802ce30026e8806e08004fd019dfc803c0493cc01fe0807fc9000b1884140808333004000810c080022d1bc048801408031d5090dc08064080207d03d6688066d126a4001e2a22b00024ae8f58001e080b107006324802c28e25c000ab65b00004a5d2054003408002bd37da0c817c1186f4008e0800be900add080a23dd37c0036080d84d003cc080240806901001b48801a08032350334b4803608001a3032c3880d60802ea500a944803e033c7000a82e08a0006a01bda40276772aa003445e2928001c08092210017a08018080658d0008d0804e08000fb080024101287d000e0801a7d003a8880300820b1f0009088042,
  0x81eb510000c481f00bee540300397734007a058f300012080ef6b0005bc800c0b245c000a0805d17000d808014046b88006c10000136b3a8080348cde28000808007c900d148807e08002c517ebf4801e08002e3050cf08090094cad3000010804804b3e0006a552f6c009008003ad36825c809e080039700bc9080285662200032756adc005808002a501683c802c568b2c004c023154018e081c4510000808082080081517b944808408000bf08000d305319d005a08000c70800425065f4100140aa7f800400801d0900e9888128133af8003005b02801ba08000499ad09480fe14be8801b60cd5c401540203c401460811d0d000d5880280800c5b001758802008065b9002008801cd02330000c0ca6980012080f02f0004a4803e1c8158005802b998001e0816a8100053480f21e66f8001608006a30250ec8002222908011208724e70000248006,
  0x80044515bc348036080010f04fc2080420278f4001418bccc0024c8683400040800cb5021edc800208005030396208034080008308000f103c679007a08000c5015814801c081b677000954816a0806fa3010dc8812c080026b030e60805e0802e03004cbc809887c184005a0800053063740808e080046300543c805608b1f8005434c8100006762a24000c8ccabc008e09da100170080017b5ba27083601618f0004e080151f002dbc800a08000475406c080420a6a940024aede8400360800ffd0ce20880145a75a0004c080e5a300277880240800ceb2d7800802a0800407008a3c804e19ec90004e2b4b4400e6020c48002208013ed0ebf74805a72cb70004ed0b54c002a6a9a40011409d488010a089b9c001c08061cd000c0c805c550afc002289ae10001a152aec000a080062f002bf8802c08035ef0028d0803c4d4ff8014a,
  0x80e72f00013880308a952800022263f40024061814000c080a1b700782c801c04635c00260800b9b006190800a053f6400aa1b5b18023282be640156080dc6f000138862a080034703924c80909de5dc00320809af70009a08006065fcc0018bdf92c008a1c52b0001e080007f033c44806c75173c0022787908002608e840300001c8046080157d10f320804203e424000e1d900000940804aef00dea8802608000e50800101021a3d0052080024b01a5688044080896300caa080640304c800020800dff0147948004a7381400240246e4000201f6400034080037301b168802c0883495000080806408006bb2722f8802cb315e000ba080037714c824834204f6b800485eebf8024a080314501c32c828e08032990008288086080044f9fd414806a038778007830ad5800063c2a6c008c28b4dc003c08003f1778f948058,
  0x80fa6d0007d480380805e2b0008fc839a0fd830024eb46184011e080018d8f1b888038046f58001202665c000603107800160800025080008b546f3d001e080146f0b4870803c112b78000e44c7d400400a9a940002080582d003d18808208001b708007e10090250044080125f024a6c800c4d141c00de01ebf8017e08000b519f5cc8024080f547000bf4801481793c0040421f5c00b40811ef30001ec80121ed56000740800581020a68800a094ddc00182e0b0c003c0761ac02e2028488006208020b901e93483ba07ec80000606f8cc00f008881b100002c8042cdaef0007e080025901b79c800a0800233080023902ee01004808005e7db1ef0801e08018fd00ff54801208189f50000f0800c0802531022c9880621a34d4001608005933f97f8809247cadc000c0802417011ecc807208001f77aa1a8800a044ae400e44539fc00140800ab50d54f48016,
  0x80007f080034703d7a1000e083186b00031c80280749c4004e08014990032288068177d180030b9cc08003a080065b022164806808c114001e0225e80012080057700b444800a084bb0300003080c003b7300078713dc00062081b4d500078481c208001af6f0118807e2ae4a4000603cbf000ea0600d4002e08532cf0002408036080015d02610c802a0c0300004a08012bf00460c82ec0800295113874805a02b620007e1883ac002a02b4d000540801d5d015ac880a8080041900acc880060ea78c00e002ffd4012c12a9fc0078021c940006777328005e0800d1f01bb6480380803f8b00081480be08037f70166b080b403bb98002c4a149000300e6f5000540800e872d2608803a037644000c7201ec001e0800e7104fbc080ea0800ae50184448002abf338016204a48c00640395ac00c608575b100003080de,
  0x80033b00a44c822a08c5f390000588018038498002e08004a3012ccc80303496ec00380b84ec0138080072717848c800c085245100027480240238f4021c4c6c3c00f038248400c091625c003a0801b4f00b9108038100001fb8ec20801c080037300d008800c022770002407618800a208003295d99fc812c0800137172a94803c08006a100324c81a49c83340096084800b00048080060803497003e64801e08003fd016848802002910800180800b2d15ba28802e080010d080042501b3b500f008b3d7f0000b4801208446e9000048800208025ab00995c814a0801949001f9080221beb5c021c4c565401b6078318002008675f5000188801007ff08004a11360c0012196cf0002a875a5c00d80a193c008a0802f830017d8800c08091c10019a0800404f7e8006e080fb8f0007c481260800aed002450839c080a5d9006e08800a07e9cc002608002bd025d78801c,
  0x8000b302515c801e2217f8001c080663100252080560804c5700279482ca01a6e0029a0800067080017f11fd3500220959239000018809608000a706f36c800202ac88008a080085d00262c802e080024b08002f90184f90006080977f00477c8014081b27d0007e4801e2110d800162800d400120712c80086080169300110c802e117ba0006c08004cf005f88801808000fb3fda588066080b82700015c8074052454023208004eb610ec0805c097bb8011815163802360802be705594c806c080ffef00023c802a0804549003ac080221263cc0006024f9000aa08085a3000d0c80b80801fe704dbec82e40c5ee4001006bc4c000c083057d00045c8032d9bd78001c080033d5cfdf0800e063a6c001802e33c001008007f70a1a0c807e08011c501a928801e5e7c340020657ea400760801c4f005640812608028df01f7c48150080003b461d9c805c5e9fc4015a1780080066,
  0x2af6a4005e080160701380080740ab2f8000c499300003c0ff84800160800f6b05abac80080b12ec0076080fd0d0001208072080fb0f000b348080826e8c001207133803880801087004db880140801de10048e080101c14000186097e86b00000c8360088e6f100005480262b33d8002a08085e10024bc80780470e4007026853c001aa96550007008004bd00d3b08042cfaa04005608004cf038a8080180806c5901b730801002c550000655c56c000c080ba6100014480742afa3c006605d86800480800d87002668810c117510021e805f6401d8080e003001ac4804e077118004409aa600004163b78002c0811b310002c08016080009d14e59c8014032c6c00b20801b4705e4b880480800ac10016088008080079d816c9880660aa7440052031b1800b00805633004bf8804c01ea800012113ea40044,
  0x63f72800180803577000968801e080729b005164802a07ff5800541b5240004027d740004a080e6950001dc803008019c7213284800c03441400280807d1d005934801227eac000b4080a7b9000528805408000c70bad5080440801a11054b18802e08003d7028a348006077f4000720648cc001a08469d900009880a85cb948017e0802d4d04137c80aa188798022e05e93c002a0801b7f006f9880280a6278002c080135d0015d0802808000170fc7e0801a28012400045889240032a249c000f621c77c044208032cf005c7080086370c0006a08001511c3a94801e080074b002cd0800c1f0f68007208003b300d71c8018081428b001d64806608007f7002148800c080047f0eaae0812c0839bbf000048800608002b316f824801a0801ca3000b98802219f9d4000c0808ebd007314803e08200290002b080300807861012f708018048020003605a554003c,
  0x34120001c022458000e0800e3b002a2c80240cca0dd0000048082a914c00020080358f002300805e0446dc002c940e04006617d2200018035e10006a217a64004a09ef355000008805412c3a000ae0800a6f091234842613b6580010080009508000e301e9d9001808007cd5f2398805a04f8b400bc06f92c012c0814add000194810e196858004e080019120ac74800a08079f7001f688086bfa7e40006080055dc40b80800a60de840036080033d997e00805408336310004088078080813b0001c8800608083ed00798c804e08002cf08fdc080122b4184006e08100b70008c0804608001bb11f9f480b4080004f080006d16416d00140e1b540022080594d000a208054080013d080042d00d2d901a608001f70323fc86944885d400262879780030021548002a181a2400420800283b1afc0803c0b7f6800700800065080028d093be9004e080044f109c8c803604e5a0005c,
  0x242b0800480802803002e6880a2080065b0fe19c8146080648d0038a880961a03fc001608004e1134160805a08070390016bc802c0807321014c7480400801079001314801a2d86e000cc08002dd020d8880be0801ce1005f3481be2253b003fab94d5c00e408005bf659ab480cc39e36400120801433001a58800810000c5057788801c04cb90005c08004ff9db688800a01bfe4001420a97c005201a5c8001a5ef49c003607be18004608001f700e16c801a0801acf05238883b208000a7080dfc80080d7a7400ac0808d230001d480380258640022045e88013e02c61c00240811a9500059480664bac0800440801ba7096580801e407164000a0331b00098080004f08003b9145001000c020708000a041f1c0092080127315d81080fa0800239027d2c800608008712aca50808004ac30001008029d5002f108078080040700f4208348080b4e50001508098,
  0x802abb08f854801c08023e30999fc803c222e3400143000a40004080082701d2ec80926c4b08027a03f14400fc08017e900c744803006555c005c083952f00019c8022080d42f006f3080aa3dc5f40024c3ba34000619241800188079b800ee080a7230016a48002089ef77000068800a07e29400a80800b1100c66c802a0802e6f01a46080560800821561bfc80120801105002050800a08001cd08002e705d205004a08169df0000f880fcad7310016e080517100cecc8040080128f2a285c801e0444480036045c9c006608038c5020b20807a02d544021002d97403c00800bc3056c5c8126035c8000283d1cd0005008031c3001a30802e080059f0257c4801201ac10005a0803611003dbc803c082eb31000084805ca8fe44000a094188004a0a145c000a49ca1000360833fbb0000e480180800047080010d08961d00120800119d1ce5080020800c5b583d14806a,
  0x26de00046085942b00003c804a08002cf08004eb00f981040207cde4041408002f55ccbcc80963f6bd8000408a939100006080680800fad389650802a6b73c400460b7bd000240809287007f08800c080028d017f10800208006ad24554c8010a1ad74002a039f18002433e670000608453bf00048c8008080210d00200c801e1b150800101018f8000c080074fd34dc08018080006707f7d0805a24dd4c001e08003fb57cae0800608004d525e5f4801e08039a1009a3880120941dc0018080ac7f00039c8042080157f1090808018107f100008080080f0094c085280806b87007fd080c01ca5d0001c4d4d38002c080101f45e960800a0800b6506bd24802c020b940022080ab4d0041d0800601c2e4001e08008db002568803e095ccbf00001480340772d400120e24a0003c18d4b800b60ac94c0148080a897005514846a0800119080038b0328e9001c0800737049da08002,
  0x805e0d0007f8853a08147d10002dc82840864d8d000164800a080003b0800167048799001a08016f90097c4807ebae3c8001e0800cc7001a2480040809fc70001748038022144000a08001df15f6c080600c990000620e7b24000c358f7c004e4546a8007c080115f02f9d0801a0817407000134809c01c784003c084b33100005c800a08006550b43d8804e3c2d0c000208016db0061d8800608495d1000064809a2d78a800180488e8002a0e24dc00e608005ad014758806691954400be02e020002632896c07983357740006080160f0193488034050f70000c2cc598003c020220001a043b5c001c0a9be4007aa7a440000a08005fb17f4e480260800a67bf2d20805208005cb08005e7003ffd002c0794240012032d40004ccbd0d8005a0801c4f0057fc800c0806251001af480ea08b3125000018801208005270437ac8038079244002a,
  0x8165ef0015e08012080161b1476948028435ec4002a08031b1064ed88008105e1800a020ea88006608009a3b2436480a8082a5b300006c803ecb6c9000821d15dc003607fa4000e408000e305500880060801f490023ac800e2d50900016080708d00027c804237032000c00331e00002080370700079c80280601a4002632b78000280801a87003b70800c031d88008a0804e85000ccc815c080e3290016bc80e6080af75002f808316050a3c0026c11bb8019008066f5014628807408039950059008040083083f000180812e074fcc000c8679bc0042080037100a7c88034441420014c1cf82800120d80a400580a752c005608000470800067088a79006040efe8001c53c2500006080194514118c8032080236309832080580801a9300e0d0803204b16400126fc458001c053d3000480e4a2000b40350e80078,
  0x2eb72c003c0801003009b9480a40200a4001e080319f003f88820aab7cb40342080352d00196080540570c800fa08000c5cf99fc804815bea400184c2a740012088020003008011c300168080546d096800420feb8c005c24e714006456e6bc0212080002f0fbed0808208000c102b74c8020080493700c23c8010080125f016bfc8054172a04003608007ed0326e8800c0800805004ce0800c637728002004854800100800c6d0b0658804e0803623000c24804805885400200804285001ffc8084850c34002e080009d0560b8804a08002e3080039700c79500400cb01c000e08003e5080056500c66900fa0809e53003e3480a208002a58f7330811481d0f8004808db6fd000018802a17c19c0008080de6d004f0c80a0080025949f53c80aa08004bd009dc082dc080253101d5e88144080107302e78081ce08016f70009c480a802787400d2080af6d00029080466f513c0002,
  0x806cf50006a88038080a3c70001788094082ad850001b080423520bc00380800445169b7480460cd9500044c067480304076920004a0f0e14002e080015136c7b080aa0801b250104bc801008028d900d05c806e08001cf01ac2080be08005f302f814800c0a37ac007e08004bd0570f0835620ebd4015a259890004801b8a000fe0263b400ae08003d70079a8802e0800ce30fa2cc80140870b2300009480300800ec31a2b44804e472a48000a080010f260e44800c080003505439c805a08000c10881b882c6993adc00ee026e80007a0800a990231c4803a0a02a8001840b5e8000e26062c004829368c00b405666c002a0827c8300008081660807cf700ba5480180801f910075cc8038024784005a0816c610000a08058080cde70003308032104ca400600aff9c014a0801b47000f68800a0276e4003002a90c0012083d9a30005a08036,
  0x984708010408271e700049081b0104870041a08023e300367480043dca040054081640300264c800e08003fd191b10800c478b88004208007c9b06bac8036080030101e3688004bbc9e00024ae424800060800a9f008214806608052c700084080b0082f1cb0009a0801808036af02c75081060800bdd425e5c80ba04155000140454e800b20807be90019d48036103f980002080170900304c801008015b500d6ec806612fa680006080069d0031bc80b002225c002209a858500001880ae099548500002480b008008e10127548048045cf400e4036944000a08001010161d0802c08182e10002d88006944194011e088b345000030815201dfd4034e5985b0004212a79c0060082028100071c803608012cd0900a0803013d9800034081434500217880300fa6980008080035bafa528805808053870106688006080004f1262ac804e0a03b0001e08000b30481bc8006,
  0x8002f99187bc8048031d040026132c0800300802443000988802a9a77ec00e80c980401520809eb30001f081ba3ae2dc004eaabce001aa02573402c602408001d80801c0900da708002080142f2604148030080032b00f4c4803008030010004e480240800db700f59c802402e61c003a13f8180018080fabd000648803cb657a0005c1432b8002e08127390001a48026129e00009c082368d000ad8809c0e4bb001ae0800347161fac80f80cdb8c0066140c0800160814ed500186c80560800883338960802e2130b4010208140570000c0801e34d52c00d408005291a5c0480401d60f400180805d41007d1c80262a472002880803c89011d10811e080032b0a24448074081591300193c801c07f824002a0800097080011b0bc16100080800061080013704693100040d8bb8003e0806fe301856c8006080002b080042d15d601000a0396fc002a08558490001388060,
  0x82746f00039c807284985800200a6d4800b208061c9022f2c809c08017f5001b9c805c080468d0024f4805a5800002b9bd56c11a0c3b62b000004800a0804b85009be88096086467b0001448006806e80002a069d5c000802290400720800bc3006a88817a0378ac0172080016f0664e08032080e5750003d480b40800265005d5c80be0ed8280018080007f080009d01daa9001202ee2400120804121000960801803339000780801bef00c780800e0806df7001c548018080062f02aa848082ce0eb0008c08000490633e88058065bf800080c9b98037608000fb012dd48036080007f04c2008020080e56d000140822e01b6c40082080119b023220804a061844007803170c004c08901f700009c804a080040701b190801008046d5007050801a17045c004611487000140810cd5001168804c6d6410007808001b1040920800808000c5014270801008ae10100009080f8080b179000b008046,
  0x81119700164880a81150a8003c055be000040212b8004e01de1400120800aab155bf8802c026440000a0acaa2d00000c801e08004eb0038d0802c0f54c80016081c8df000834801e080009708000a7251611001208001190104ac803c08167810006b480501a8e04002208018f501047080060a4064008c08019930a37a4801e23cfb0005e0867a1700002480a20800cfb1c14308120112890008008059db01699083dc080266f06b2c88156080062f1ef0b4811c08bed4100007c81ea045ae0003c080d4c5007188808c081c97f000850802808004690048c0804acc521c000c08014450357dc8046080044f59530880508259880012080e15900200c8060493ccc0012080b22d003b20801c10e5280018051c7800085e3f480006284014005208007272ac67880a858525800fe08a9fd900005c80e8341db402d643ca10013a61e3f4018c08002d77f88fc801c,
  0x80037748153080720805c3900e8d48024372fb40006280000308000677f384900320805b4b0007e4807c08001cd2a5f3480c6080062b392d908138089e200662087515d0000f4804243a5b800540800b2d06f05080400801949001a10803c03ab1800420800e9502c034802c3d5fbc00e80dd3ac002408013c300675c80020806dc3000b8080c408003592fa228805c08002690141408022024fe4001a0800059042ec88076022f440020080cd3f0076fc80720ab148004c080063d007260802c082afa90008c88024080149905cf8080709dd6a0007a0815e03001f248018088ddcf00007480600478cc003a08038530007c880620809bb100e5c4807c081e6a1000b64816408454a900049c804e046c48049e080116f0022c48016080179b0f48c08008043990007808007790df0c08046082501500021c800c5d3b340042080368b004a28806ed8cb3c00480801345001784805205d528005c16069001d4,
  0x80007108000e31a59010082a03c8c002608000d30198d0816259cc54075608024850292c0802808001a5080049d01f951003c0a90380072053c7c0054157d64004209128c7000018806c0818841000570802010f330006408131a1001758801e08aa29f0000848026080047f01070080160802eeb0307d4800ecfe87800100800ce50110e88006080754d00092480083ed77c007c0a4777100000c8012081f691000d20803e4077f40006160fd8000c080098f169540801e5850d4002a080fad90002f0801c01a388002a081f6f90003e4812e08006d3089858832a0cdd6e90000048378591d4c0010ae0b040078093f0c00c8040f0c00f00800fb5002d74806a052fb0000e080127905f3a48024090956100001c800608017630bcfc0800a08028bb064bcc800c0827f910006e480064afec800b008001370800355057ad900720829de30001b48028081843f00039c800e0804643000428800a0801777000a44802a,
  0x802bfd00a5d4819609c15001d67a13ac0046300858002c08000f103cd408030080044f006220807c070938002408452a70001e0801401ec0800e4080059300e0f0804c08002c50243488060080decd004308802c08008710fd000800603715400760800e5d0226f88018a46a48000603e4b40002080594d002878801e17d89c009a08007cf0ad5688024082ac6b0002d0802a5f970c003c73f674006c08002f50dfdf480500213a40036070f60000682e22c0244080658d008afc841439b2bc0032094e400030080016f051460804c03ea78006e084de8d00016c802e080229f01cef08038019820001e08025d900ad0c805e803598003212cb8c00040800f290202d4800c0800511041e748072080014b0c5dc080562115c4004008000892be50480180804d1b009624805c0802ff90303a480360800515008e40801c4745e8003c6386d00008,
  0x802d65005d48811a04e06c00120803d37000a5080123156fc0020073ab4005408013f314cd1c803c080234503bd5c81ae05c7f000ea176d3c0006161e50001434c34800240800fa3003520803608065b90002cc80ae080015108001c101fef9000c046000003c0428d8002208052e500141c8006196e78005c08016db009e808024096bc800f008001a309b2e8807805ebb800363fbee4004e081c9010000a0817a081282d0000d4824608000430d1ba080660808f15000874809c17bd2c002e04c3800006080bea90022ec80660801db3004de880249206a000f008005b3a6308080480803a13055050803608050ed00ef94801808036ad0026dc80920805453000a70800a0b559c010808008690d281c81ce03a11000200a0810005828a2800030080003b080007f9fcc61000c70a23800aa080472f04bd0c8016080015d17a6a8801424e1a0006004afe00252,
  0x8d07ef000058801008003df08003fb00a90900360cbf7c00260800f310da7a080361e3a6c00062e02e8001ea6552c003c02a79c001c08018ad12b6ac80480800047080017b07eb1d0014080050901354c804e1233c8000408004b108007790040e1022e08039fb000834801407664c005208006530080b8803e08006d9071e248006d8031000180808639002b0081f808003d747e67080cc02240801422b4e8c000608017f5000ca8803c0802a2f0b62b080de180000b695f7c81aa01e36001f4667048003c080010106290080165cad14003603ead800da3d0de401b008079c90034b4801c080307901e144803e0b362000180800d01018730802e22a27401f408009230376648004080145900c36c803e08001f303a59880180899a990000b8804c0eaf6000780800e95029310802060f43001540800e7100abd8829a01bbf401b20866df1000070800a04e8ac0074080098f045a6c8106,
  0x8070bb000514807208203db000b00809a080079f014a84802c336ab40024080bcb90011d480220800e75492cd8803202983c003c0801fe704c51c804c8f814c001847369400a20800029080006b111001401e0800455003744805408088a5000abc800e7c450000820800a8b0135fc82a808091510001dc847a052e08004c57786000180800061038850805a080ab0500015c8032080163300161880180801c2b03c538800a35a684000c0803ec30083c480440801c1905515c801c3cef4c0050080b1650001f4801e082dfd10004608070131d00002a080156b00732c80060830ff10001e08012080ce51004a348042081984f000ee8801a08007d303f8cc805e0989e8001808005c9010ae880062790b40026177580008e2ac9cc01020d42e000a20832fed00005480680330ac017e9eddb0020a080016f10bda48002277b8800280797280056080006103e24c807209353803f0,
  0x80025f0474b48008988f34005e0800da3011388801e1beeec011a19321800121774bc001e0800e270634f88006033624005c0800bfb00f1f4804e0cba0803600a867b9000008830008093730014c8806408006fb008520800ca50768002a080044f007fa4806268923000841e9ed8000401c9200078082f647000750801e080055700d19480140c1904003c3ca9ac001e0800cb382ece880100e5818005408039bf016c50804202a7a40018071de400023e361800040802b31002310805408001c19484f8800c0add9000480808771000240801a046d4400e208004e105248880ea9048b4007e0800ddb05bea880ec5b3f60052808009f5a4f330818601e2e40004023b8c000e08001670536e0800a38e47c0006765a800024080010d045858806c08158c5000c60802a20ecd40002080082302315880102bfde80002,
  0x847d910002b4804609570000120800727003264803c08006a3005ba4800c16ba7400d808001610e432480022b5d1800644d98b0003608004cf00504c801208019151125c0809c083b3f9000108802a4eef1c002c080013308001b70b58d50028082434f000bc48036080098f278d60817c0804b49000718804008004a90e63588044259ae002a6080088300640481d208036230012f080d808006b90186008008560ab0000408007610c7db880242615a0000e0800fa315592c805a4e8230004c34d0e800200811bc900020880120a6394001808fb91100002c8058080006508000f1055e2500200801b7f10accc801062a30c0048082c35f00021c84d00c3bfc0016507d08004a9623fc00420801b91005560805808006ad01203080080800b4775c6a080844625780066080236b055b3480dc08de07d00006c8012085cf93000090809e048ecc001208028ed0319308144080a8c1004d1880a8437b28000a,
  0xa22ac00a40f0f5c007e8351f00012027bd40102a36768017a0afb4c00963d677802a00800907002a58805808000c5af6ae8807e0801d7d01edbc800e0bf8c000a083ac000042080076d03fabc8014080116f0525c4803a08003971e56a0802483fc580018080006b0cd6f880120800a630053ac805008008ad207fc4805e0800ec30011e880248260e00026081978300095c800a9120c0001a08047170117d480b20801a7b00439880620823e2b00008c807ca69854006864ec140016080c1bd001ef08054080591b0012a8803808010f112c2088064080007f32451080300804ac5009cf0803c0d09c8000608025d900081c806c08000a38198dc8006080026b00622880c201c21c0046082cf1100013880e408043c702661082de080160f0463e4816e08015370707388348080015b00a52880460800a210c7a4c802a435318003865e0e8001e08054c500a7fc80160442500002,
  0x975050007e0800e9505c8b4806c089964d000094814a0d4ca800ae3c365c007803d604001008001b10c174c80b0081b217000b848046054390006220a64c00241fb1c40064042f9c000208007615b05b880a008bb057000078802a0ffd2c05ba08da70000c0304a800640906f0000c299418004e7dcae4005c108bcc0042042b20005e08020b1000c54805a369a5000b0c7b130007e345ed400f408005ad0800655003fb5018008001eb00e3c480480804633007614800e0310c00006947854001e0804f090044d88030080df99006ef880160809917001bfc8008081c96d00055c804c0830ebf00027c8038508bdc0166083bff9000498841a080c941000ccc815c0801ad700245480800800b030061ac80dc0cb49c002a08003c72f5cb0805008005fb0f0d708028080183b001860803242f25c0022ac0f3800aa0b93240028,
  0x2115180014080009d4ae90080060a8cf40082080004308000c10dee1100562013a4003608002693d1cc8800a061434017c02c414001008185b700155480660807e01002a6085e40295b800180804ce7017ac8803002e0e8001e8e44340070023f4c000e080170f07315080105b31d000d208010c11e2cdc8030080014b3b3a9c8012423df8004eb33b2c0086080742d00026080300808dcb0005008022027174001e08000a708006bb0268810032084c77700031c802e0809d270003c0800808005ab2d5770806a7cd3940030d1717400263c6ef0001c4f720800920806b0f000b14808a020240003008002a525e0e0803c0805fbd004ad880123604cc00ca080018d08006f700a5f102c408000a3080014b02f5c9024007678802060e191c015408007bb082f2c8012bf2c5000440800bc30321e880526912fc000c08056f300246c800c0800b23006bc4800ed251c80024,
  0x8062d7011a10804e0800e1707372480be027288001a0800d134419a480480804b3b0284ec802a08023c90d12c0802a4b2a34019608049e7000b4082dc022cf801700804e2b00d31882aa0802add023b5c80c80800c2f003c44801c0b1e7c00500801ab9000a3c80160800d2d260dc08044968f98007c4652400026285874001c080011b00de6c807a0802a6d001598800c08017b90f1670803611e5ec0004086755900015c8024080161b20505c800618bdd800b40bd30000e6081188d001fac800615cbd800120c5ca400dc080051503ff9c80380bea44008270bcd801f80801aab024bb88348080067f052f38823c6a7b60001e14b61c007c3e3c4c003008087c70005c480385cb7e400400243fc0032080775900df288012086da1b000104801608010af1ec0d8803202113400240801105007cfc804802de740046080043f2d79e0809608059ed000c6c80c6,
  0x3fd7400b608007b51b353880300800dab01b3e880842c35000010080002f08000612f6ca100bc08011831ed97880e8081c4630009d8801e080009508001610d26cd028408024b5002a048484261024005404a24400bc08007c3080ec480120801f75082ca8801604f8cc00061a1cf0005c080002b0800469100d39000c080392301a800800c08047a5014ae8803c0869ec5000070802802a960002438e2a8004a45e4ac002e3868c8009816cb6800063b105c003608003cb006d40801608009eb0c5f4c8072080074f0027908228797160017c080039702b4a880a2080018d0146ec80d08bf704037208e56e5000060803c40a2c8001a087f9a50000c480040800283011a0c80a806cad4002c08006a109c9ec800493177c000208001b701e988807205050c00ea08085d5012100800608fd8c100002c803a08018fd001c8080de0ce724001808003b901367480482d407400442d15640006,
  0x803ff1000744800c080023b0151ec80f0019a04006208cc30046c080114500385880020800199027eec8078081f3490000c480301d9d5c000a0802ac50076508042080385300237c806003fcfc0134080146f19b68c8048080701f006a0c807e0800065080037702e0b9000c0801f9d015e20812c0d89e8004e08031b1023b54801c72b0ac00020800bcf1038d08064083748005a1e79a400080802605003704802213866000420815d6900027c80180804f6d0037d480620800dfd003278805208001f35e203c82067561d8005a0c9f2c00160803d430003a88012380000366a18485de080108711c7c880060801069003cf4801e080ecd70013f080160843d4500029480320343a0000a08000c10be3d48068080e8e1003434803a1080a800440305c0000a08012df008c64801e180000b3372f08050bdeed0007018de30009c02eae8001e037ecc000ed1caa0003a111e94000c,
  0x800d8d74dfd8803e1565cc001e08070cf0007708066059774004608092c5000378806c080006708000976d07a1000208027b9040a6c80c621d870041a08ffa15000044830401ffd40032080062f00c550800a08021a101da54801e08009c705e860800808006f70099d080ac08002a1006408801202799c006c080636d002454800e08020ab032660804c01a658001e08e123900003c802c01d42c004008001df0f150c80060801e6d0049c881d408009a30309c08008080016f00e65080180804dd70098008024079b08000436b07001ca0801a23039e0c80580830d7f0004ec84a6080a141000460803002a7400036080884001e053a08006a01baa4007a10a59000460814ac10000b480ae08077b30085c8803c08002ef01b750800e0805a2f0093d4804c0804ce1000894805608000670800095025991003c080b8f70004d8801c0ff7e0003208027770742b4805426e4fc007eb519c8000408002dd0efa308012,
  0x801633033aa080300804ad501d9c0805201f23c02d6080b8c7000150811408002c5007b18806c0804e8b0023d0803c13591800c889696800ac08069c100141080560813a570001cc8022074e2000c801b650000a08b7dc004a414f08000408024cd0008a080380802923005e30802e08009e301fb8480080ff5cc002a3e3e90005e08010510bb17c805010f8a40018081e28700059c80a60837ea3000048803e0808d3700418c81fe05cc60004808279dd000e5083a2080b263001574801c4d1f0c001808004930212f4801a0823b0f0003708084037d6800dc080ae2b00021081aa098d2cd000024800c83b56c007a3497b00024080e401001e6880220800293021e34801ab1e4100006080559700964c8022080811d002ac080740817d71000e9880760800c0b08ae04803008010912c8044809608000ad0826e0c00c080279d014478800215dfe400b293efa00020080179b005da0804c,
  0x144810004404f138004e08092ab0002e48034163a0400980807fc300569c825e08005d54216e8801206b324002e080161b0894d8803003d99800a80803341000708801e2d3cb4006207254800a23bf8e4007208029f30010a0803c08002b3080055d00a5590018080385f024e688022080052700548480120a5c30001e080083f00623480480800137080018501d24500383386bc00480800427011a1c8064656364001e08012b300e1008158080013d080014b019f31005408000e90dc678807c021f90003e0809ea10043cc82d60817f510005c8808a09569c00340827dab0000b480120d4fe8002c08026dd000dd080100956d000a2080e125000fb480860800949006ce0800a0801073008b44810a08009ef001798840045a78800320c5629300000480040801bd110d184803c080296500ce34804a4d5280000602ee4c007008003fd153a74804e4393c800060800a3d003b1c801208356db0001088014,
  0x801003332fac80b60803373022f588048cbca38002402981000164e27540030080008b08000ef0549fd001e080333500070880bc080022d021a3081360807ef70010ec804a06493000121807cc001201f768000c4a2c70033608003e50cca54815c054b3c005e08049b5004b3080364b2e4400a210000710dce608048070a1000060fe73c00a236240000aaab42440162052f88003604f84c00400806faf000234806e11ca20008e29201400080352f4001608008ad015348802c083bb0d0000b0805e022d04001e08145bd000498801e080477d00e1548044080022d4882948064287c4c003602808000180801d530056108006098396500000c802408002cf009984803c080014b03609c809e33ea680088080378d006858800608001670d61dc829c080045da3426483e2080009d2205f0800203977c00769882c0003001d2e00018,
  0x9c914003c04234c0036b7aaa803be0b0a0c000c08082c7009edc8062080253d0046c0804608005a7264714800808003f5027fc4824c080151700199c800a080229f0210a8804a382d7400a210bc20004208003f100b3ec80ee093fc00060080062b52bf0080540813391002b388066470d24010e0800e09002a308054045138003c08003a90162f080061249a400320816f51000320800a043134000e080121d1c537080be045174001e0806f7d005298803808018df0abba880186932a80060080003d0dcc58801e080335b01a3ec80481400d400d26f3a78021408006d915d200848609bcf400ba080017523ce8080f208013ff2f31a4804608012bf001b308008080153706cd00802490c958002801e7680072d3c0bc003e133a08000c154010001208000c1ae04fc80ee4cfdd0000c08000b50270d8808408014b70094b080269e26cc0118,
  0x807f5b0006f085be0800f0d005544827eb80588001221e8fc00040d28f4004e0801835000a5080800800679026db0800cb53ee80054091df4300001080360803ed700130c8034126114003e3eb6a0006408007d39af6f880140961f87000010802808009eb0550208030080031d0056408090080035500afe08056200000559347c807c08013f30054548006084a7ad0000f0805a0809d01000474800c081271500023480200807b9b00794c801e08021c700a628805408000df01940080601658c004c808000970d4510800661f0fc03880800b5d15c3848024955d64007405012c004e121ce8000c0f91f00016080064d0024fc80080806a6900841c803c080161300b2ac801608004c7029df0801e08011a711cb7480240800dd50584f4806001fd340006159780000e042de400e40bec54002e059ac00048a089300032088e32100008c8018a3267401360f52b0001a,
  0x8eced800da917b8400120884737000020801e57e3e4006602f2d8001e080a1c50008fc8028464a9c002630f7c000360811659000254801208004fd1db190801e0802a97001b9480c602d08800160706d4001e08002cf5bab80800e081172f00108480100302dc001208016970016208296303e8c00b2080032b1c2c9080e6157a3c001e08011a10096b880600800943052a38802e080079f002d3c800c3c79ec00020219100060080c719002530808288cc8c014068a52400160811093000360807404386800fc080009d638800802208004fd28724480320804aed009b18805a3a86d4000602bfe8008404dbf0005218c3e4003c5aff9c003ccc73a4000683eb90004401ba8800100800053056a48801e08e85400a48b213400a0080062f994fd4800608007136d702880240804faf0002d080680800ec32deaa08058,
  0x8004ff0233bc800a0800679002400801e92a96c004453a0d4005e4bdc8000740800a3d091a7880fa04e71400d208007b500d20081ca08000bf0432bc813008008f900258c834e04bf90000c080822500331880080805189030038800a2ccf94002c02a8e40012082ffe70004888022033eac002c9a617400541341a4008a080023b08004bd01496100ee08006530ad2bc822208030fb00954080080811f7d003b908030cbb1500030067a30000a0800cc71b7df4801408011391f438c80368938880052080004308000490bad15000808001a500e50c8016081bb2d000af88050080bbc900026880280e938801980cf40804fe080006d0241bc815c0800a8b443d54800208007370eba5080186a6420003c19be38009a0efafc000e070e08007004ccc8000803f9c800520803ba5012a8c800e0801db7002f3880240a6960002203e8a4003e0801a050028a08034,
  0x34998001a01d45c000a99e7600030080051b16e780804a0859d0b00002c8246080264b001e208010083b7610003c080ae080038f3b1f0c80069db5e8000e0a888c001cbea55c009e038888003a26e8cc000c08e38c008c080015d08003fd035c3d001c0815835001014801e2d23100072094021f00000c8006039840005c1e97b80030390b680010089f9b500001880140800089092ce0806c080010d5a04a8801008006230de8888036080025104b87c80740afabc0276080637d0261f881c62e1fc403d41119c400100828d1d000084805c0808d79000ab4800a080010f00fac880321727bc001e0801d53043af880941844400084019758001e08047390004ec803c0801e6d02b23c80020800d7901fd00806a08000ef08002ef01b4bd002cc52cc4001002b194005c08008692a2024803c27f8e4002808026b3001554803e04da88005808cb479000078807a,
  0x807e9100261c801a08424d30001c080b40ddaf80072064d9c004c100005315a47c80ba04f3f80122080074f0444bc800c93661c00300819e310001f4800a080028300688880140decb0001c074e98002c0804603002ae0806c3f1268023274ae1c00f2077bc00018081732d000830805a0caf4c016808003a179e14c800401cbcc001a171e5000045a0a08008c0816f7f0020f082aa080082903150c815004a13c00cc093f4b90000248068084cfe1000044800418edfc006e0806c31000ad080a001b63000204ed1f000e2056ff40002080012500f8f880340d44c0001420547800360cdc4ad000004805408a6dc00c60eb8e800a2080026908003c700bb2500285b9cec004e0805345013038819408282190003a080f075f340000a08006fd0101c4802466bc64000e08006791027a8809408000c506a62082301d1ac0028c,
  0x80154906f5b881ee0802ab9000b5c8036330170001e08139f10000d4808408064c1000dfc80783a0714003608149ef000250803a080465d0007d48006080016f01f110802008019cf030890801c0800f4d009f788098a915780138080be25000158814a0bcdf27000004836439f3b4008408019ed0b6eec800808049190011bc808e080300104a838812e9c25cc001808010a500c22c8036023bd000340800aed007548804ab1ef1400100800239065c948036080d6d90001f8803c280470001a08004ff01078c8040080031300cb04808408007510164f4808c08110e1002954808a08006650128d8800a0800a7b24cdd4802a080425b027060809008004c119c740805a0fdd1c007408198170000dc828c8f7e64009c7fab2c02b810484400740447140012080115906afe88054080899b008870803a08004cf0d6e84803008002331bf63c8056085903f0000b0800a0aa403d00000c8024084c8ad00003c802608041f300e788800a,
  0x800a3d002c4c832a118cf800c6089390b0000fc801a25007800060b9bf4003a080ebb7003648803e0801df900b41483d608014cb00666080600802d650040e0802c0873fc10000388096b8c0dc001e08004fd02e2e08028a0a3d0003c2457a8006208001331c820c80220804c2d039930806e080bc1d00019c8028080035f0060e480780aa581b00000c800e0800de70e0f9880040800cb9008c70803e085cbcd0000f480548cab440018080006103caac803c08365450006ec80d0085b97b0000b480020800a311173a0810608799f30001748248081cfa30001c480ac0803c71000564819208001d3080025900916904385272f800303e90b8005008009890aa07880040804be5001470800808000d39c7d00807e080011500d0cc8042390c800046da880c00140821d4b0004cc80120397a8000c08770d5000130802208006fb015c9c801408006a100da548016035fe8004e47c6dc00021199c8005a080024100f26c8136,
  0x80655701a1fc801e08052db0027c0804e0804723017d248006080397903c978800c0800e1779518080546b0748000e08062ff001184800ca43d64001c29c2a4000c08024a100459c800e08003b9008ba880040801bd9001830810e5dc324001808002f5021b7c800c0804c010008dc80420800c5b039738801e13b744001e080074f6cf930801203ede4002a080083f006b5880140800c5f015d10804e160f5400220801d990b66108102d7993400e0171f14002e0d3d10006665889c00064f8d08006e080065301feac80480b449c0118053ebc03962e54b00096718fd4019203c3c00120080002f080008b04c501002c8280b8001e0818cc500040c808a055e88017e0802335023cdc80a20800af100bb3880683ca3a8003c08004bd496130800c047f68000a0800305080037100f7bd0080582994009001f22c00660b89a8000608034bb00c47c8028,
  0x8006fd21294081b008458d100012081d0d872400082028c5c000208001eb0088188016135cfc002a080ed2f002fe88026d6d1940058208974000e0ea02000040806a69000fd8801a02431c001218994000420801fbb000b9c80540801345000b8480e4080b9a700026c819c080029316be4c80ec0804a2300d5048100027b940030080085102843485002886d4004804a29c0072080232909d9a880b808c62ab000018808404ec900012082580b0006e480201f591c001e08177b30002f08024055a780018080d5230006888046080015b0cc7d4805408027c503c7d480420809af3000c60804408001a500bed8800c080023300d60080280c6450001408161a1000bf880121d8504011e057ca8000c08054b3000690803616d46c00060800071080010f259249008a571a9401409b9e6c01fecb457802d03edf3802340803463082700813e080ad3f00b98c8004,
  0xb51a8000543046d8001c0800a810271e0803c73c938000209a77400580ee9d40038a51ffc0010090b16700002480fe08001c10176f8802e08033250570b480500800de702b48480a02544fc006202f848012a2f88fc02d808e731900002c801e081af17000598804c077f70048e55e0ec00541286d40022081345d000648805c0322d0001c02bd88005a0801d4b007ca4800c08028970705e4806e0aaf50000a08061790003fc801e04aa60001208104a10004bc80320800139040e2880040300300032043304000606d120006a01dab40006080826f00ce408020080137b004c00813e0f1b94012608199370005488096080794b004c0c801e1e8ef0003a08035990006248060080077900285c800c4837bc008003362c01000e5bcc005028acd401a22d65a00030027240004e1044840072,
  0x8006d900771c802a080975b000d20837234767c006e01f8a00016080c5c30032048008082cd9d000b44802e3eb0080006037bb40008039aac0030082ba40126c6644002e00800aed06cc0080da13aabc00360801a7b002360800603dcb401000806e77006a74805a0806f1f017d6080606316e000622c63b4002a08192a70003e8806c06a7b0004608000e5080010d101c65003c08006110154d48020067304001e080468b024d108064c8ee4800800821deb0004b880de080135d0d541c81747789e400641ef33c000614cb500024028e4800061bcf9c00322126680072083d57f00025c80c40800b1b8903dc80540806c650027e4801239dec0008c080030503ef3880308a7d9802ec0811da7000c9080ea08037a300231c803e1dc260000a082ea7100027c80260800af301d3c080168862e400860801b65000a48804c087a06b0000308038,
  0x8000ad2bdee080060710c400540800737016704800208011c505fc1880120800833001bf48024047a8c0066082bda700023080484628200034043ab800b001c6d8000a02cc7c000c86e19400060f8460003608128a500114c8042080010d1614f0807a4aca04017e08004a3030900806c08b30800180800617003a3880240800029080002b1a3971005416c2d8008cc53ef0000a08006536ddd2482ca3e5d5802160840589000114803224e2b800d00800593140d4881040499d0019808002ef49ed6080360e349400a0081216d0000cc80140828e430000f4803008011c3009614807c0800e2f001ddc80540802f810086dc8020080010f08001eb02411d000c0804bb50003ec801e0f9b98009472d350000819f040002a0803fe9000b548034561ccc0050080a65d00334480240800ad903110c80be08025bd00d4a08092080061f02575480c4080c82900972c809808014330275b48088,
  0x4413c000e08268d30000b080240802051003fc8800601b45400160800b1b04d9708014d899e800343e694000240c28080050080016f32aa78801c09492000745cf8e8000608035b700049c804e0803a1f002270802413a07804863808e4053407640c003a0800665060a20801208003f159f04c801417ca64000a050a00008c3926c8004602a0e400120ae0a800500824481000218800419b210007e1b027c0002080311901315080520800acf0114fc803c0ef8d400140803095001f94804608006230341408008c2ddf0000a0800f2900128480960803c6b03e0d0806e080843b00c74c801c080004306b43c8048b6d474004403b404046208000e904d080801608020e301cfa485246a1d94005208001cd14cc88800e085634001021a3a400120f8568001e080036d00447c80148507a4000409cf3c001e,
  0x804b070003cc801e0801ca300097880d808020b104bbb8800e08074e1000acc80123619480084080064102950080120846d2300014c803a08002570a3bd88090788d4800543478e000240801ee3001548809e2139c400340af64400d2083084d000630839c2ce128002a080551b0003fc811064e62c00580304440096080001d77107881f4080070911e220800c2def4800060b8474001e29b0c0002a03073c00ca083a1ad000048801e3067d4001e080015d2cec20815008000d3188c408038080134502155080120998140010081c8bb0016ec803e08009fd004150808a144064001003df8c000e0801ec100074080ba08239e900097c804002559c012201f0d803061310540226080c24d0057f081be2fd3ec0016cac998002601dfbc000a040ea80054080119b084d8080600800a31200040812c08010e70c34088036080670300bea48048,
  0x80211300cf60806008008590c5be0801403f1e800220800551012e0480e4081d9650008348062443d9804ba08001c1014d248066087618019802f2c8003808005d500f3b88030037fd8001047b8d800201a6c38007008369130000488012080001f08005650a17fd002c083ee790000d48094082c8ed0006b4801204902000800834b2b000260800c07ab48000a0801093026cdc80a4176dd4005403e17c00220802e93000e40801a69a82c0022047aa8004808a9180128080078b0022d887f83c8908001e0807a9300346c800a03a728003c080006106a77080020800b23a2574480120800e6b02f55880163e6fc4001e18fa2001be08029c3073a44802a08003c7159eb0801c09223a1000048801a0800acf0a66348012080b8850013c0803c029fa80010a98ee8001e022adc000c0801ab904e9e4800c0d43940006694950007208004b104f1ac800c,
  0x6eda6c0010080035b30dfa48008081187f0009bc802a078b900018082bf1500074080ee080127300825c80660801933000f188204291d50017a080032900678c808c5394140022b76b4000060800a97006624802c0801079011c8480100803bcb0021cc80140800623156464800a080074500a08080b00e21e0007e6cbe8402521355800012ca5df4000a0806c7d002e08801a093fb5b00001c8034080121d033cfc802a6585480042808ee4005c0b9384002a08ed10d0000388160be3248018201d36c044a313f10000408145f9000198805a33fdd4004408a034004e8065900016083956f000384801e08000bf0899b8802608084e30001fc80a0085abf30000848024a51b9c002c051364000c0800c070d99048234081695b0006ac802e085c7b90001e08002080183b0025fc802e0800ae7018840803e08007c90057bc804011e044000ea33c280004,
  0x18b47000cc409f580090080006702d748809650e9040174081d12b0000c4807c19872c0066080e017005fa0803613fbcc001403256c000412f27c00540809f3700045c804208074b9002118802adbe7b400501db15400345ec61400f00840a41000054850a020748004408028310a7e408048376a50001c080009d048fa8804408005290e74d0801832b940001208000e5080024b06109500544452ec005a08009e306ed40805e57078c0066080d4dd000e88806e0800b2d001b1c80a010002e3094b9c80da0800d01001ee8816c080486b000f908024081be29000198802a080002f0a4d6c80080225ac00061b5728002408003472c1d708004d40b3800081075180294a53f5002ce0801229004e0c831404a6fc0046676680001e08088d30001bc80380c3a953000004809a0800eb902af6080020803eef00e95c8034080061700c3e48012080023300ef10800e,
  0xa762a40036080038f03e0e8806e96a454005a505af80184080243d025bc0800c0821b450013f880020801af30b9ee4802e08008bf05b06880a408005991ba180809a5d435c009239bbb8022c0800943025350804453a998000a1a5c14005a0800905001980801a080187d000d3c8148083551500032480c0083391d00033c80386c6ac400d20259b8003c028ff000ca08001f702c2448044080227f00530c81420807e7100075081aa08002f901484480320800a3900e288802a0e79dc00d208000fb080010f25bca10030175400000a090594000208002cf371e788064080cbff0001e0801e2525c4005c1285e400ac08092ad00c174815208010c9095c5081c2080191b0519048042080016702d8d88028082162f0000a88066080007f076854800c0823b79000b4c806c1d570400c60add3000b6080285d00071c80540800c830532c4801e0802ae305ccc08082095c340074081aebd0001cc8072,
  0xb3372001f608017e129e71c805408be5400260835117000400802e0fdefc0054987c2400424c6c0800900866bf3000048800c0807d39009840801a0ac8dc00220807efb0130988038022448000a08079010056f4802a08007bb00237080440832867000208802a080092500f3ec801206d330003c2284b8002808869330000788036082825b00051c804408178df001244810205401001b008056ad00a57080760931d40020bdd28c001c080f47f00468c808c082f81f0003d480280ef2a4004a6b44100010080025903d3b080a802eb00003208007f70e591c8052081bc3b0002588428080063d76c508815003225800f008001b1080021d00a7a9001c0800445005970800c17e878006608003010c539480380802c81011ee4802e083990d0006c080600800529008e8080186078300006080006730116480322bd72000280800773007e90806c2e270801be080030503946c807c,
  0x801c4b000c54808a0dde50002c4c3a680010080c8dd004e4880080616b800d25051ec002406b3740004a2567c002a5f74e001740800e090bb308807e0802ba3032f7c8114040d340036080614b00166880600c49f800060800283080029300ff3d00f215b2a8001617ed1c00567c4f2000181e0170003c0801a69006638801c0800a67a16400801e08009f542b7cc806201a9000120087ebb1000040806008005cf014800843e2453ec00a2080015b054bc0808a0310240064080006d13d01c80e608008290192588034080107b005fd0800c3461b8002c024dc0007e02ac5c002e080004f08003130314e9006c0e2a70003c080191b000978802408062ad000330800e14914c002e0757f800ba8ed76c00545ffff4001a08acfa500002881ec0803c530089b0800a08011a5003474800801c96c00584a0784005a08044a5001d5882e4,
  0x80157d048448804e01d80c00c4080d157003a2c80180803ed700ec64801a1b3880015408017330dc638834e08029c306b75480260346f0001c048dc80054080245f10a250806c08003c703c37880ce06dc0c00520800067032208807a93589c000c2974f4007808014b703283c801e0800dcd0d094080a804fc3001a408016151bda98803a0807cdb002184802a4f5d200026080a5e900c29c80162462b800620801a3f009e8481025199e000360800fd300f304801208000c5012bb08012081133300022c80520800f4d0202388018405438006281a184003a080001daa78a0806e09658c00ae09c6031000008800608001eb161944801808032b300079c8058031a34034a0c74a8018608008dd03833c805812119400420806a370077e880020800373018b148004208b0c004e080427300114080060b6fc400242b532400c6086f6a1000060805620c60c00b8,
  0x801ad50193408058080481d000b70806c08097390002588032cdeb3c003c080739f000d8480641000013cce5d4800e180001108000590f3449001c67a940001a04e31c001608004b10410a080962054f400800380ec06a6080bc1d004a88803e01b55c000c080018598305c80220800679311250800e080800f000814801608104390040f8802c2e10b0001608039790030fc8018080cedd006eac80080800b9b0024348028080027717009480300800305005fdc808c25fa440078101a1c001602aae00030080001f09c540807803453000b601e99400fc0805ad300c07c800a080012500c13880c20803b21008014812408507f500021c800c08002ef00fffc804835952c01f273710002c40801b23064b1881b808042cb00d2c8800c08003a1011110800608010c109c22c80ca08002a51b0030801e080010707e414800c06dc14004205fe680014080b23f004390800608001670668a480060802f4b0445e88018,
  0x800859004a10803208276c003408000530ae1a48008080649301435c80ae598a7801a403929000820215dc0108743f640090094bb402720311d800100de978001e0802737039174801aa35958008a0801085027c4483ac05a414005608006f7005bf08072561d34004008589eb0002048008080fa1300341c802208000ad02f7a880143a75700040080022336eeb0805c080006b08001010f4a39000408001cf08002e703b2b1001e0803dc90152648056080002507b638805227dfd4003c080031d01d4cc8060080091d01d82c800208005cf0051688036aaa47c00060caa30004008003f50230708012065a3c00ec080618b0053ec803c660574002e3403e000968bb864064408002650634e480b808001cf1cc7f4806617aab000747760c8003c08004a301577080280801343005a008036080138b0096e480240481d4002c08003590c139c8024080120d004f4c8036,
  0x61f024001c100002f080006b18fd75001e0801387045bd0801a47cc5c003609c31ed00001080b40aae1807a8080c5a7000828805c8178800046080095951f6848024046cbc008606aa6000424db91c00120804ccd0052b880420565ac004e0800fb52a2ae8800a0800c9d83d1448008080f7d30002bc802208001c108004cd009091004a10c86400220801eef045618800c082390f000a8080540801efd00073880061ea02c0062d3f8c8001c080008304263080500800aab0ab3108012bd4e7c00400de1ec00266f7ac0003a081d30b0007748078a4afe4028e0800d1303b7c0820408025430026b8838008001b10ce9f88006081a2a30005b4800a086c059000078803602427c004a08646800a6c22f8c0044080c731005bfc800a08002590362d0805008115ff0002f0800c7d9668000601a194004eb46e9000e8a70580002cb9bbb8001004e4f8003c,
  0x8748e100014c801208003a9098a5880120800f6b00cebc8006479318005a231bcc00120801e4f002aa0804c08016db001368800604c404001a93b81800460800c0703a764808a0e899800a404f720005a0cd99bd000004803404050c007208087c700fea081380810543000870805409fb845000018802408029f3014dc08048080023b227d30800202032c0040081ab8d0000cc800e1f4b700012080008b08000e30310c5003008003fd204164802e09d2900014078608001e0bc8dc001026c60402340801c13004b9c86e0027a94003c0801d990962b480720734a80016969d440012080011b0746b88074ad9390000a08012af0028a4802c6a4b0c000c0808021000244800a0c9c48003208004cf08005270076ad0076080157f00754880b0151298002e7058dc000c0804fcf00033c80207be7ac000608029a7003098803c1ad5b000040837aad0007688032,
  0x8000b544cd48805c08071cb003e2086fc07e33801b608003290cde7c803c083a81100038c80d202f56000180806d990021b0800a0e69f4001e945ba0003e3368e4005a0768b0000a380c7c000608001df015db0801e080199301b2c4801409924ff000014800408218e300015c800608028d90066a8800c0800c7716e84080fc0800ed500718881140ac9e000300800a39011f4080e0103b800274677988024208028030016ac81aa0800eb90046c0802208000fb085bcc80424e30780222060f54000c080058f0270fc80020800f4d0037a8805408002ef37033080480ae2e0001c0820c8f0000a880480803e090026e88044412cf00042147c14000608000c70800301015b81005208003c700771c80d808007d3007be480240800e2700656480c6072618005008003d17be40880b4048af0003407b888008a080052f006f848002080085d004af0805408361630000b880281701180626,
  0x80061f0177b8817e0800407010b8481400953d402ec191bd40008081c0450001548036080033702bcd8804e09acac0010ad9f64002003d9dc001602340000500802eb10007a080343ee5d8009607f17c000850d2fc006a2ee8b8001a026d3400b808016550027b4803e597f68005e0800b8d147aec801e08bcb9d00003080bc08001990df5f8801e027b2c02888f762c001608007574c10a080bc08006fb004b28800a080958f0114548048035f4c005a039b10002608016d900a56481680315ec00280800d1302d5dc826ad42e3000cc033b2800420808699000aec80200e74dc002828c92c0002087e47b000020800a080260f000624802a0800c25001db8800e080094901d56c814a0803b9b000f9880240807ced000d40805404b18800102357280036081a8e100009c803e0823cab000b90809a08013af00c2f4800821b1f4003a,
  0x4aa510002c0804b8500f0f88018bd5278000c0801597036a10803cbcf138001653174400665239e00042024e640030080b713006b7c805403b12400780461ac003e08222d3000068801e0808c1d0125b480425a5528009087f6f800400800133083028821886fd98016e5389dc003a08001e7051df8807e084dd1f0001ec804e081bfe3000e70806e100004f22e3d4804c938664003e0800b8d0f2bc0801208015cd01811c808808000b30267cc80e6410bc000420807721004b8c821601e61002525b06fc0070935544000c3cc0fc00420321f00068036f20004c0804e67000918800c096e1000200825915000770802808040a3001620830e0803e650004dc80060803bad00c4b88012080814300020c802e080107b002868805a494de4008c08000a709862c81080804219034a148004080095500228c8030081a7d300102c801208000a745e010802c,
  0x803db50003d880c6470acc00bc0800119056cb4806aa12ad00044080085d054c8881d80826a850001f880120800b2d66b67c808408039bf0174fc8050027464017211e758004a100010d7aabbc800c085a39100008c80040800053080007f030e350008080386500281c800603eb7800520807825000564800cd1bc1400260800989306470803a40d49c006e080694900220080183098b002a4080006b08000efb30e39018801c8b800f0093f32d00002880460821b9f000ce480020800c9d012c588058081ff19000078802a0804285001104816e0a1ad8000c080006515153081d408000c1080015d2ee5b901bc08000d30252f0803e08009e300fbd480040800ad90145ec8032104e180004080041b16b9008026080052f005f14804e080071f01dea8801008023f9032598801a08001cd014a14802a0812deb0002f080103b5b9000544319e800a87c62a8005408a69002c60e1f3403120800a750983008022080008932c07c8006,
  0x28fe8000a08286570007a480780ce574001e56296800740801367002b30803a08002ab4d301c805a8c3ce800240810fb50013808054784ed80014080042d01f55080160351fc009c096294009e0a2023d000010820a080002906232c807008001a301929c80146c72f40238083801b0001a4800c09717b500000c801a1000029c8fb48800a08001cf05f13c80380886827000094802e117678011002538803d00a4f580014d83190000a0729e4000c1cb984000808005cb00ad1480420800e21001c3080362ca08c000457a76400bc08001f300c3648082191f40001e0800445004efc81f42e412c001c036c9c001a080c9bf000130801c06496800020819bdd000764804c037dac000e213d4001080804d830003d0802a080031d048e2c8004080083f01dbbc806c08010b100153c803c5ee66c00500f57a4021c15fbb40262,
  0x80023355b21c802c08003c701fa3c802a0809ebd001b6880cc6fdd2001500fb08001d2080010d0d947c801e08fca0004a0416b40154080015b316fd4802c103ebc003602ea20002e081d42b0000fc800e2ed968006008013d9001f888022024d14001408007c396f69480a0086c70d000024801a080c979000968864e0841d490004648046080d6af001320800604e4a40020080074b80f764808e1bc6d80032080029500fe5480064cdba800400808249000228803c2201d0005ad7a594000608023dd001a10802408001194c04b8804a08003a1005774802e0800a39027be8808c0814b5b00038081aa0805aa300049c80120853335000058800a0805c33000a4480140a9034002e1bafb00036080109300efdc803c0800eb704788c805401d91c0080080bd5f0006a480e4080397d0010fc83ea080229d0be988805eac6dac0012080189b001cc8803808006fd08ab4880060824d3f00007480ea,
  0x84baab0001dc808a08000590e1460807c194028002638035c0096083f1670001f0847a83af74032a08025f9002668802e080005905b29c80123db01800080800edb0aab1880520800c410f8cc4809e0801e71015dd88016094c9ad00000c80120807e43000348802c1140100088047f4000320801981011ecc80040819a930018b4801478a78c002e080048100cd50802a02de640024043f14002009d6fef000014805a08021f50080c080900800515004360810e02f084003608053830049588046cd7e8c009c081282d0005ac806e0b4d58000485bdb000900824db7000090805676489c004c0800175a32ad4809c08009eb01fcd4806e080011505d4a8810608014a100174c834806a7f40230080011508001af013fb500ca0bdc48001805de88001812ebf80044080164f001400805e080028100aa048150080e31100012c800e0802cad0111088090080040901a2d88070236dd80012,
  0x8000ef080010101c78d00b88a684c00ce049d68003a0f405c003c081bcb300041480de08000c10e556080320803d0d01c08480660800a8b003a30801c06db78005020c4e802da02a9cc004e078738001a05ee140022080069d02d990802a08001990218f4802cb07dac0012080114700e900801e08005b300d72c80100800cc7082df480ce0d8c680036081113500481481609ce94c001208006230fda58806e73ef9400420802a550006c8801c134ee0002a0d0a0400bc080da7100596c80782c887c00643e99ac01820805381008d3884c6b2974c000c1507a4001408013af0078ec8034081b9eb000a2c800e0818c07001a08800a02a3240054080b7cb00252c80140811e93000254808a6ee79000120c9351900000480160808335011d00800c86aaf80024080100f040f2080aa433004007003b31c003208008ef025aa8800a02abac0020,
  0x74e3f8001e0803ba7005c7c801810497c003c0801a2f062574801a0800329080320809a3dcd94002c0800af1299c1480609cdaa4001e0601b8008e0800dc9002094808a08077cf004de880600800481217008807e0802beb0729fc805c57889c0010080f4090004d480140809535000554801608000a731254081940800e8706a8c8821c0309a0006c08a5179000038803acc621c00480802d4d0013a4800c0818c5b000e7c803c02052c001a0800d2b0026c0814808006d303801080060802b4b00a0448012080028d006f00801208049df000ce4803e0783e000a208069b5011fd4801c12074400ce0802ddf03a2b8805a1cace40016080011b016968804e0814227000c248038102e5c033041b8ec00520a81c8000c0806e3301e840807e080061f002c4c805a08071f50002d080200b1e30001e08f271d00002c805208023f305d690800808018c100092081060806155000ad4833e08d2a80042,
  0x2200e000860820dbf0000bc80460804ded004878807804b3a800180801d1b07402880129de7d4006e08024f7001888800c2e4d50008e0a79e0f00000c81140c4fa4011008002410064ac8300080006b080008b58f3cd019808055070002fc819e08002f9080038b01a241006435ed5800b608efcab00005c804208000e50b277880640800ae50189c0800e01dfd4003a67a5b0007e573ccc001e0b16d800960341c4000e0802d0700769080280a6920000610009e30035c4802a080e61d0007808026025664000a09a4a0002a080006d02207480140805d31000d348034092364002a35c92800860804b250054bc80520804919013c68801808025d901756880a4040ac000883e82900024693e5800aa08000bf078f14824645da18053a0800a811a7e6c80480800e7d005c5c803405e23c00180cc33c001a0aea580040080279d0006a880180805e390032888048,
  0x48b6c4001e0803a6d009240804a60a8d400040800a7f00ab3c8018081fca3000114801a0d8740001e0479fc00288078f4004a01f820004c0a3968002005bce80036199ba400120801ca5001048800a080413f0176ac806608263690004f88056087f56d00010480703c2664007a080012508001b701c9d9013e9d1e8403721bbeb801d408013d5007f70824c7d0578005e27723c00065176b0005a778044001e08064a3000780800c0341880008080002b08000530593f900220837d8f000114803c08006cd00b8148060080017b00b694801e0d61a0006c08006d900b3b88002091e8f500001480220c1c8000082466b0011e0bb70400cc0622d40006a8c1b0002c08009ef942a888030a4f4e8008408000b302fe30800c02c5a8009c08045e300898080a8080eb6300049080e80800e272d97e0810808007c32e26908068037a800010,
  0x8082310006888016080403f0047ac80080f33ec002a0802add0006988042083ec1d00008c80d608003371c35d881580800fa3002f98808404907000280e178000a82c4630000e08010c100836c826808003df11e1f480c80801997000a0481240829e970000b482ac1053cc0050050254002e0800cfb0f5d488020055e5800940800047080028105c4910018080201d0046808038313b700018080d355002320802e6e2b84002001dbac004c03b07c000c728a6c0018080062b00488480b46e3e14007e080003b0800089906f01000c8cd258007a0803ec3000a4c80545d58dc000c080aa590044fc800a0803fe900aaa0804a84d19c001c135414001401d7c4006c080050b024d4c805e0800b030017b880f8080047f00dfd880520800f5900393c80506c4bbc00420800647105fe0819e2f4f1c021028688c04a208002b312c240802403d2a800241010d0005a,
  0x80062f004698805c021f20031e08112406d8080899b00079480220800517157b3080306dbdb0001a061d7400460800fa1002310808c2b3f88000a16a1e4000c0831e4002601d80000047b22c8002a080a53500b9f4801808026dd0011ac80185f19fc001208082930081608012b55744000208048970006688012080063d005d7c807e080050b016588800a09ab46b00000c8012080033d032e20801a080121f0045ac8010080b4f7008d9c800e08004930800623004df1005e7f4b2c000844a23c00182af3c4006a0800061025620806c0978b05000018800608000b301c77c8030494a3c00a808000d363207c801805fa0c01a417394c0306080f7e7001278807a02c894043608021f5001848800208384970000dc800a2e1670009008041cb001290803c05032800060891fc00020d48e800ac08003a1022950802c080963d0001788004684e700014,
  0x8c124001e074c8800b401a640009c0800b9b00208880e00800d3d00875882460800f4f08d25c803408001d30a8ef480320801f7500079080480809b630034a080100801d390120c080300801e4d058920805a08058f901215c80841c5ad4001e08001cf084eb8803038e908000ebc282c00660810453005b60807e080060706a8ec801673d568003808016c3002f488064174540003808033c100c4108030080023b010670838e080003b07d43c809601da78024201ab9401841d5b0c02360809467001f308022080275304caac80020834e0100011880220800f070370748030080160f00321c8048021dbc002c08008a55e363c802e080089b5b140080180801433002c708060080024b055110800e080c9eb000754802e069678002406f810001e065694000208004b1080055100847100340800f6b00bf58801a080024102501c80160809d010059b8800269359c002402515c007c4971fc0036,
  0x809c2300bd70803c814aa8011ed95054000e1182e00010221940000671163c0078bdd224000e08031c7018848800612b1dc007004935c00420800f951d88a8800c08018a70ff96080020550f400580ebc4400d22a6228005a06d0ec003e02b898006c0847f650001408084080388f03f628823a080084104f07c80ee05a07801a408003df02346080200a5620002a4ac404001ec0287000540707c8009a21810c00a20a1070021808001333b5880808408009f5001e08805ac08cec0034059c9400c2080088300227880160cd8fc005407728c002408005bf046f148068080352d00052c8094080033531e42c815208019510abfe0801cc71b980056080586f00eb8481200869f0b00002c80ba07b32801b00d1588001e130934002805355c003608010870097b080421667dc00e4,
  0x101454004a0a6fa80036080187d000c14809640bdf0008e25a364002a08019ab0017a080560eb634020e08227a50013f8801e0802345002fdc81e820a43c019ccef24403420c3390004acfc6ec0006370d90002a0ba78400d2080a2af001a1880280800acf002238802a0b666400067854a80056c84bbc00100800dff0a5ce4801402f29c00789abab4007008029c300b0348020056c6c001e080033b044258806c092d700024080197907bb6880187a3a58000c1e0d6000400806857000360816a081890100035c80cc93c4cc0010080083339941480b4080002f06273c80720c5dd80014080279d005f20807608004c113cd9480567d442803ee080dc930079ec809208e8cf9000028821c08001a3032c308064081ebcb00007880e68b513c000c082ba8f00025c801608499250002e8804e626b44001208000fb0138a88044,
  0x80017501a614804608002a1116550806e0800ed10207f4812a080006d03a200808008000c19d9100845a6c03fc006e10001670373d080e20808a19004eb480060dc86000a80e9d30003008000470d02f080cc080747b0004c881940801c9900ba708024082b9690006088024066ee000285129d0006e14c65c00726909d0002803abc0005a080b0cb001fbc804e05af90002603ada400040801ec50827dc8038c7ec64000c5a6c7c008208009a36dc71080620804a8100521c803403504c006008017e119bccc84a001d11c0264080035f0ed2fc803a08a471f0000188044146360001e2c16a4001c0807a230004bc802c01e0d40088032ebc0050080cdfd00362c81000800133080022304f62d00602e1094002002d254008a100001f88f31080120801c8105c84c80b40438ec0016080495500052880a80bd258000608084ef000264802c88864c0034,
  0x811578008008487450000988016214314003e08007cd00482080e208001156bd1ec8042080a7b10015a8803008008bf002e08802a7339140012080085323c3408078080629f000ed0802a080d4e30002ac80800367b4005a080115f368a8880060846ae70000ec80360800f0d17d05080460801d410222b4800802321c000a0800649004ce0808a246dd4001408038d7000b24802e36e44800060b36dc00141005a4000c080300d07a71480b2080002f083298803e080157f00322481c2025a38033a24c59403441ece6c00ae05180000360521b400840916dc0004659c4c004803ab24001e080026b4ed068801e080e695000384802a0805491001038801e080268300084c80ec080008b08000a7ac6a75007008000f17103f4802c0802af100c674805402eb0400241b4c54001c099400500002480ba023ac00020185b00005211fcf4004208050ed000f18800e,
  0x88f0e1000078804e08006fd02c3c48110080411101340c814a08012471647e8802844c5c80012594edc002a08000e308f430800220309c007808026dd000ca4801201a10800040670b00006304ecc0030080011b08001390235bd00ea0801e13056df0817a08008a518efac802007ad2c0006080210d002e30800a247f7400240800b5d00f084809608007ed034f6880140827ccb000100804026c88000920f89ec00040c4ac4003c034b24001e069f60014a7c2384034208013d90112f88002080048b00367c8082082e771000480811448faf800200809941000bc8803c0801c5501ee20801e6b977c0048892ffc0042080003d057fd080161458e4005008000710ca17480069ad1f80006087cf810000ac801201ccd800de0c217c002e548a300084095188500001881c40802fb30009a082d00c3100012a0803c5300234c800208002d7024a888010,
  0x80073701de848022080010f0800137033e410030080037700e5e0804408d4280040080022d00bb98807808000ad080037305563901d008018fd003218824408001cf25b54081560804679013704801208188c300027080560863c7100005c804e05e9a8002408a9a0002808000e9049b90c0b01d96f0005a07b2a400420800283010e288156080051704d3e481660800067080013d090601001808081c70003308018028b600006080855d00537c807e29db2800840800b9b0180f0804e08097510003848014c6c884001865576c002e0800053041640817608002e309ae1c80a67e6198000e25f444018c2788dc0270080ac45009d7c80ee0a1c88003c0b0b20003003da40001408060e90016588004080b80f0030f0803802ada000040800b3f045b88804e04388400200848dd30000ac804e2bf460004e08000c1069c1c80286c2eec00502ec28c001e0801c3d001c4882ee0822865000a3c800a,
  0x8011d704104080c8080eb39000e50808a0806295000d3c8048080242900226481846f9dec002a08433c10000908464080308504f348814e2206bc0026c62f00000408000250eeab88012d5bff400080b570c001625df88005c080051700826080060f0794005e08081b30002e88072080098f001dac8060c7ea44006e0206a8001e0803b2d00137c80a6080089f0020d08048080005308388081460806b23015df482d00803eff00101c8004084e4f70000e480421b0fd8005422d5e0019a0873c5500005c82100800a9f0cf0948040b2ac0400240694ec00020e5900001c4d16d8001808004d526401881208949a8000c08002d7016740805648ec5c00dc08002ab020ae480a40ecf14007805f7d400420370a00004019d28008a0809af30001bc806008006cd01c7348212080026b080045d01706100a652557c001e088e6c70000a880ae0801e8901c53c805c,
  0x80742d00129880180838fcf00005881e408007b50035a080540801e0b0239e88014434830001c47f748002c080102102444080040821aff0010388054082aaa9000210802608030290559248058089760100009c800208476b30000508054091948007c7f6f50007a7a18cc005a0803e870536d8800a35226c03360bad68038a080067f015654807e0659b8004a0801de10008148046080453101fed88014080624b0007f08060130cd00012080648500038c80526968b8001a080299b010d9c803a035040001a08002d71bebc48006040100004e08a2ce900001c800c17f264004e0801ea1000df0800631d76400060801fff01cb38804e02155400be0ee68000c0272400004a0801f75003884802e0800647050af080b6148f24001608114b900019880320813409000304802e08000df034f0880660759e400080814a950010f480d208003d703b67880660eb9340016,
  0x802cb7006084804e7ff968003001a6e8003243b42400160dc758001805e0f801020802795000bdc804408037c900a15480527c46e80012a946c40012080c28f002c40800c082a4d300052880841858e00222080156b00f204809c080112d072da4808007189c000a08010bb0259b08012081eac900120c808010588400040800e570304ec82188f419c01420802d8901e4b0800e080004f05767c80121112300048080174116c0a0801c1f228801c208001d3403a7c81349ee10c00480830ed100013c801cb0304c004a0801e89002fe080900802c23084740801008005579271e0800860857000346879d800246cd860006c0805d3d0010c8802c080026b0070f0804605dd74000208027350459e08186ac25bc01c00800283017f4c80920349300010370cb00204080020b0524b880d412d06001f2080115f0285dc805408081050023fc807e,
  0x8022e10016f880840801727001aa08006080025714a5ac80020800305555f5080a01958700230080398b00d25081660801085056eec80180800199016e24803008725a50000b4800808f04f300005c809a0800083034c50802008042b5001ab080101484d000020897d4004212e228000a01a2a4008410e1a4000e0800aed006070802e0801b050013ec803c08007b5004ca4801e67a16000f008003f504ec0080d4432ce8017e080010123309482581da21c00eaaafdd800140801bc512a55080ae025e5c001028ecb400020800e6b03ed508052080086921504c800c07535400ba1c6b00015e08001e700940c81da18ff5000e4cfc11800240275800070080028d0203a08066081911100057c80a2080016701aaf0806c1a4588001408007db18e8108006507e74009c080a49300239c81e008051a100212c80960b0a20002808115250010b080261ef0d40028,
  0x1a89402e0080092b045bf4804808101ab00012c806e080003b078848800c08015490085a0808a0803b1b0011bc81d80947e4700000c8182080038f00c898805a2a0e84006015299c000a140fd0001205994c001e0801ead01e5d0808a020bd4000e080050b00a700802208001bb3b7ce4802408002770e796c8056120e08005e081118300132c805024cba4001c08025ab00417c80620801ba70a57d083240349d8022e034e340186080023b1738c0816808000d308005950128b1010e357404001c080103901e744805003a55c00222ec608001208002efabb06480120802aeb026bb080126c243c000c4a7d7400020809c350053908034080240b014dd8801802c928005c0317e00070914700006608002a11499648006080035fb9d7c880a2080a26b0001ec8062080036d3224e0801c0ef0e8000208005d1008d2c80340ce4fc000c0800e1d00a9a4805a0800bc305f2508024,
  0x8019cf0027a8802a080c707000174805008cfe3f00002c805a220cf0004e024e74003c0ab10c00160453f0009015c8d0007e0800313006e948074080102100413c800c7e379c001008012293bd84c8038085c7f500005c80cca9168c004608000670a2900803608085b700bdb4803c01e69c000203eba800600847cf3000118819208004ff07267c8570080011509a2dc8036080076d9e82c8800a10cb5400780375e400cc08005d521c57c803e3979f0004002be90000c08000e509a4e88012080393d01062c803e08017330010b8801c067560000605e8b40006080167500e7188050080028d0dd8d8800a0813b2500012c8008080b5df008ca4804c080074b051d148012080028358f4888030080024b008a48808418bca0004802721000d80a59600018080036d054db0803608204bb000a2c801a08092d500e950806008000fb08002bd01ecd1007008c7369000030812e0d5cf40198,
  0x638468007608011693cf33c807a08003f50678b8801e0ca2c4003a080076158bca8816a08004930cbad480180802309079b0480180801039069e44800a0800425138690807a0abff4008426464c002a080010f08008dd00ec0101aa12f64c0070307f5c00a836f18c005c339f5c03c00f490401987479440076134298000c08008f549e5d080360a9b22500000c801e5e12c80042306e340018048564004a480520006408005ad3315488042080010f03a3bc803c081e1bb0005c4802408003cb21c21c800e0df3e8001008011c5003318800801c4c8001608010510015548054080026501968c80807802fc001c080001f08000e33a9a1d00860852b4100025080240841fcf0000c880363e0d1c00cc080127122f3f480c40a9e4c500000c80780e97fc001808001990330b4801e080648d000480806008063c100d740808a01df1c01b60800595a2f6c0830c08009a90097688138,
  0x31f3800e6080033d08003fb015eb5024c08041150009d48142082278f0003c0803e0c2264000a087cdd7000150803e52c24c001203b81001d40800bcba2fe188004032520003c08072cb002b6881505f953800146b6b60003aae9fcc001434a2dc00240804a890051dc80c6062270002e0f7494000e08001e708be28806c083a4590000a0813008000c5080028701f381016e080010f08005cf011db5008a0818679000cf083360ce16c00ae08066890002e88032377d34006408005e745d1f4800e0800329034b8080421153ac0018054b240006021640000608007c9013b6480fa02ae40008002944000065bb5ec00762f845800440c224000640800665090df880a802a678001e0bc04c002c0803fd3011494801c0232440026080014b01235080ac08007bb17e968804a08045e300082480120803491000700802a0829b09000364800a080025f0414488038,
  0x2dc180062963a34001606f19800020800125013834808a0800751117f808030a8eda0001e080e875001fcc804808016d3001d3c802a3c5e0000a80dd69000d8464900002e08720fd000024800e30aee8003408015d70f6ae080020801fe100c994801c080d1590001a4805a080068502a990806208008db001ba480280804f7502b914802a080024102e6f88078080492b001ab8805a198ffc0294088325100003c8020089ad87000034801e368780000c9f6d280042080059500431c80406c354c00140ec78c00240f6acc000408001af0a8edc8062080048b0266988192b173b400420820dbb000c80803c08008690746a881540286e000620803173086294801e7538e0000608115d9000c0480540800d03001f0c808225102800482a75d800300800bcf005da8801808018c100a9688024898bc001281997b00046080669b00b7e4803c0803ee7004aac8222,
  0x80085f002e3080424d64bc00ee0e1d50001a080f8ef00268c806a08002090152e8801208003a90a3fec80180298140042a656f00024080041918fac88092080a9b1004b14801c2fc9c4001808003710237b4800808121730007e4800c14d0c4000a0800139080065b01386100020fa61c005808001bb1286ac802a05ecc800a801a5c8007435a56000100807967000840833c08007db02533880a808001a308003fb00a759029402d69002ee080373f0005dc811c080199302a754802212ab48000e8e3114003c0800f6b03ca54806a13a670004808002ef14be00802611e2ec00040f6ad400264e93a00034080151f1f23a8800237d06c001e22ffa80042080017500cddc808216c65000b606df6c001208006adbaf4a0802a2bdb5400c07259cc006008002650334dc803c09d5e9100001480ca08074fb000900801e080026906210c876e54e7180030,
  0x803f3d000590804c08009f72d1c98819e0564fc001442158c001e08062650007b8801c0800c2f0e4f0080200bf7400012082dac10005e4804c02580c001408038650034ac801808026f502ff0c802e165ed002a20816d3900010c81b62766e0034c080022d006d9880680800e6b3d1f3880040374700002ac14f4000608004d50f47e080480b7b50006a0802d4d00b42480427ad67800080800281831028804208042070455d480ea06133000162e389c003001b27c00264879e80040082bad1000c7880ce033cac000a5f5668000c0800cfb0135f080080812db70028a08022022c8c004e08017ff013a40802a080103d00996c806808004070083848052081490f000d9881d00800047080006b08da89001c0800449003f60801a0800c110139048034080602300648c802c0800d5500c41c8096032b00010c032568007e02e40401b2080571f00bc7883c60876dc0006,
  0x212ab4001e08001af0d5fc080660804d1b000f0c8008310204003408112c001408190bb0006d48010081707700039c803c0800b57001b9c80380800943001b7c8238099a8f300000c80060800305080036d005c71002c22509800705dad88004e0800107400d6481b6080c2b30057308078086a0550001e0810408313010003e880ae025b640004080069d012414800e0803635019598806c0fa64000b40803ca700656882d408024d70323d0807829fac0000e080eb6f00086c80b4080d42f00010c80041a720400620802e0700a2d0801e04417400d0080024b014994806608003b95a50288054080658d0194a0804ac05e8400789e881c00180804eaf00556c8066080775f0009208018968230011867b5400014080006708003a902cca900360806b05000ecc800c35da0c0166080184312d2a8803e0852fe70000d480a6080009d45ee8080ea0888cc040208003cb044b3880d408a800003408009e320ad988014,
  0x958db800060cd35c0012020088002a080060702c66480bc0819b790004dc80ba0b4fb800063b16f4001608003d7014760804208041f9000954800e08008ad00ed4080340800097080011b28fea9004e3225b4007a360f58000a0800d2b03ee7480b40800c5b00a65c801eaf4f70001e08000830f1d648194760c9c02500800d1300300c809601a5e0010e080044f080059900459d01b8a51e14004808016970167148058082a7ed000a14800209324ed00001080be0801aa71089cc801e3052080044080001f12c5f0803a08023090021b4802c08019510286fc80a002337c001e02a0180138851a48008c08001a3050680807c080009701d3e8801a08077c501ac44801208e028500001080de080026b03c61c805a0257c004ce086447d00002c81260815c0d0002c8802a66c9ac006c080059301b67c802e08001070119d080ae0255b4005c14fe4c00520802f0b017748804455fcd0000a,
  0x42f3c006809ec5c0010080077904074c801a08003c7006ce8802208001cf01016480a80fe4b40174080008308000fb05f40d02a202d448000a075fcc003809081c100002c801074052c00020ba050001c08000e51c8b588054180000777085080060803f590016bc8014080144d001b4480de08015b505fe0080ee0807f630026ac800e0802363087f58803c081a7470005b0803a08baaaf00008480ce0801777000e8080660800335183f44820208016250de6f083120800e2f0611ac800208004490368d8801601bc3c00801436fc002e08003c700b700808c212c78000a0800029bf24dc808601bf3801540800cbb034c2080d4a518c801de08a56b90000548014100002f2c566c804e0806fe3004718803c08002c5012e808040080021d025b0080380800be900695080460832d4001208000ad06fde0807e181e6c00620800137080015b00bba100580800a99002c10828a04c0f402a008168430000ac806608004190057b08064,
  0x44a860001e14e76c00160d2d080042080333507d244805c0800313059494802a1d354800be0800209020e8c801a08317a500039880b2080230b00bb74800608030d701345880080812b87000a58801c080036d1d5ec080480838d2f00015080480805111000ba080fe08277ed00037c80ae3b7188010c08057ef0002d080084a69e003b201b024011c1b6ba4002a084400f00037080360bc6fc0010080066557c894801408014e70deea480220809985000a688012084f15d00014480bc08003df1f1a1c80460800d8b041af08260081188d00013080f409e6a93000018803e08001f7080027701ab0d00240db394008e08501110000d8801a8fadc4001008059db001134810a08000e303c32080228ae13c00560800fa3085f708016080166f0086dc806c080020b05d084803001cbcc003c98f91c021220d8300216084155d00029c807e080191b002ea88052085b56500012c804808003f5031cbc80f871384c0004,
  0x1e2f4001a080023b012b38802a08013f3000f4c808e0827c9d0009788006c782c40032080037761e1a88018080263f001dc8804202cb640016080025f0ebd288030082880d000258800808001250e6678803c096650000608010a5001e7c80d2080152b04f6c0802e08008dd965e7483380df7d401c608086750002e8800608019fd14f39480c2080016108002e70192b9005408002d727dbd0805a3a6a2c000c4732ac001e207b1800363fb58400105dcdec008c080028d1b5bf482bc09d300f00000c806008029c30ab48c80ae09f870003c0801ad7072f788026143824002e23c010000c0807a7d000f78803609360c1000024804208002c504e318802608001fd08003fb024efd05fe0800329006c00802041d2c00006b433f40004028b6c00560802309119900804eb1de8c002e0801d630023b8801808009a90025c88014080c767000c108010ca09b0007e4f37c4006608432110000d88014,
  0x80001f0e5008803e0801c8b06553480580800b93027864808a1971480012082504f0000cc80480b34fc000c024c2400061706a000545d89880014080298300f430800c0803217090ef8800a0810f79001f8c8038a29374000a0af32000c801e5f0001c01cfc800660800b1100c33c800c08096ef00db6c8030080082701523480140800aab00152c80a008002650079a4800c0800db70977dc8006080041b1869a880240803d730599408026083c19700012480e2080008908001b10a4431004a080048103aa3c86b8090d8c003c863fac00240c1644008610b6a0002a085a45700002c80060838e9d00028080b421e19800341a99d000320800b3f02c9e48066146d80000aa213bc006e088e1000ae0800bf5003acc8006d58d08001e08702c002e08000b3764a30801203ae54000e09419000821be94c00300e2554002c080047f7351248064,
  0x1b2c2400280800da31a94b4804a0ed4c0001804ea3001f20801003005b7c804e2a0f50000a080015103b9048018080332f0009e48092082742d0000b8801e37033c00460800035832320806005e320008c080403f0101d883dc08001cd03cb708060080317f09c3f0800201acfc028208085a3000878801c0636f0002608000956f5ffc8028082dd03000264802408001d300a1948030532e0c005608007c30e95a0802a085560d0002bc803a026e68002408071cb0174f08024080010d0f877880140830deb0003208090080fd6d00214080044db068009202cd4c01000808bf700bcac80a40836e7b00004c8082080a0df00af3880a40800209020200800412e6880710080babf0027388040147df8007859a138001a08011d7000e2480180834d6500020c801c0803f3b007b3c802420b8240018193fa4002a0801feb02010080260a2004001c0813b1f00012c800208007bb1399e880a0,
  0x8a23bf00005c80060800685015f40808e08000c101250480020b7fa0000a0802c39061f8c80385a3f3400ee080097700ef40854008000e508001611ad0c10182080909d00073481900800455013374804207a9e8004a38919400528bfce0000233e14c002a334a08002e080c6350026ac805a029658005c023e40002808042430036f080440846980046080125f0084e48002080059908c9088078806438001676554c001431af1400ba080006b08000710d502100180e08700024313b98009a080015b025ee4802426030400b49de93c001402b46c014e0800359080035b011b8100ce0800191151d1483d608006d3149bf8800208227dd0001348028080145900365480301c86cc0032243460001008000130800167177601000208022e101c0ac803a081be110000d8801e080f7d300027c80320801e4d012b78802a44f494007c080a5a700036c802cae43fc00e2080047f020b80806e,
  0x37dac000208376010005b080ca9e6dfc000608005e7077970807808002f501f86081da3a862400c6080067941df6080060830479000414800e4e39f8002a057cf402740805d6501856481c416a87c004c08007ed012e94805c08014cb000b4480300c91e401ae7659a8000c1afbb0000608018350536f48020743a4c00040800ae733252c802c3661fc003c2e6c0c000a0810979000978800c08000470a7580808004cd80000a1a0d5400482461d4009e0432a00028b14470005c080007119f4d8809a0800f17033b7c819a5ea7d003ac0802069003c18807407de1000220800fd11c7034803c080102b002cdc801a0801ca30046008036031e2c029a0d5ca0012a531b9400541290540020084e90700032c80180357ac001608006170a4cb880360809b6f003744806c0800095a33f5c8024089c3c500002480140801639003c4c8024,
  0xf66a8001e4b279c0084c4a9c4002a180ea000360352bc006009a89c0008080759700049480820803263091da0801e023db4001208024df002580801206ebec0056085cd830000b0811e02063400180802d1d09cdd4800697b28800120800dcd03c1d480ae0812227000408800c0801c450017a08012080003b08001fd1a3b4500060986d0000e03ab7c003a74e6e0001e080023b07047c8048471e94004e0801345002c88803e0809e3b0004fc81a208000530df548839802861802c4357400003417ac78000c02688000066502ec001a04e140007808001a300b71080040815d1b00073880060413940018080848b0018cc801e084c6870000908176410e34001e36ac58000c0800101080015d0a123100044606f8001a0802fdb0148cc808208047cb0020108032099d57b00001c805a1a9b8800360cb9e9900000481da0802ba300b76880b2,
  0x1f4988006e0800bcb3f6ed48036030ef0003002ee7000663bd34c00820806c1901212081f2080060700cfcc84e008001f78fa4bc803001ceb40032030988003c0ae800001808005bf00a9d080580c53a0005c381b78000a080022d02e5e480a8749154000c080307d00051c8002080266f013828802e08005ad08006790030fd005008017b9000dac801c080011515c9cc803e067408003602d6d4005a08769450001a880780bd728001e080011b1b80bc804e08002c501b0b080121b2e8400840800853003424828805efc404ce08014710093f8821c0922c000363bcadc003a080033b021360801208372eb0003fc801e0ab900001e066a4400120362a000240804025000a08800e0aef14001008c9f40030080179b1269548014c8d40400160328f80026080a1fb00d43c800c3b6764000a0808995002e50800805dc200094,
  0x2f379000060bdd8c00360374580066080076d0099fc8032080127d08dfb8802a67af74003a0c17a002240800a1f00ede880160805527002f1c804808000ad080044305d15d008a08007e1004f38803e15a844008e20079000780801ff3155e80800e08000e59211e480040846c610004bc80420800c770556f8803608019ed0180fc8020080e3110007848060080084177610480f004c14400660851c1d00004080ca0806737016b6c81fe2da1700324229a58014c080130d001270800a7e05f4000208007db003428803a2f916c0030080050b8c3184800c08003a96879b480021ff8b8001ebbe544001e080245f0055d0802a081266700077c809cd8584c000a0af23000360b8be400440802141000c64803c0957a2d00001c80d208005cb03472080100800c257af10082820a772400260800a814980d0802a08075f50001f4803c080010102d7e4802a08347000121a24e4000a,
  0x822625000090801ada0f1400780e4a9c000a08007c30bfc88809203814c00060804d270274488016080071f27e34c800c0800b1b36165c807e081df27000f78800e01f27c002e1581f0006c08005d5008cb8804209174c700002481700806e2900079c802408009ad112b5c80700803f5f00b16c80140800059080014b07222d003a0878f83000090805cd1a2680012080281b010574804c737d9c00f6087e1001880897db900008083be7ca1b402880801a6900764480140563a400100802fc3022644801a1fb2d800640800d1f2924d08026080cb290056248016080102b0018d8802a041f04002a0839025000630801a0b73f400407bdfec004a038038000c080175d0041508066034214001e0807baf0035f88034ba3b40009208000430800065055ab500c00800d550023d48048610c0400460800bf51edb008024028398002c03b720016e03460c03d208001fd08006a300fb210028,
  0x80059f039ea4802a08002a500b53080600807b550002b0802208008bd0043a4801408074e10008e480700805d3d000e94805601d6780072057c0402ce080a00d00319880480b8008000e2b7ad401b0080012519201c8456080037760dd80800a08004071d2f2c80180801709000aec800e01e3a000345fde58000e08b2d51000044801008008239a11cc806c08333890000fc80b4b866d4005402dd8c0060080c11500057c804a080009511c440800a01b1ec0002080015b035848804608004cf0307bc819a08007cd0029788078d757180010025b4800140800119051c70802810d2e00008080258d0112708010020f70009e083643d0002ec807e08542b10000f88010022a2800300806dc30018788096080030500dfec8006081a1e30000c0807813cd70005a0803cdf00f06c807289db28006208010c1007c24826a080098503e7a0800a080021d080038b01fa650446080033501570082da0739bc001e,
  0x803d3300d82c810608010c9000e70800608038050019bc800e05a928006a0293340002082360300131080b208008f500abe4818c0559bc024806f8bc00100800a61010cbc8092080e21900028080300802f7d002aa08028080127d0d0dd0801ec6fc5400ae0804e1d0028988014c53ed00250070a100012081b69700051c80140801517034b1480c6111908005a080341900ea4c80640800a7b80a87c800c0800c2f0050c4809c3cde24010a0803e0f0003c8803c7bbfc000100938a0000c0800107023628809e4c56940018026fec006c0800eb7178f64804e019c5800340802d9d08a54082e203b40c022a08000a70800161047ca9022ccbead0003039d8300002080ca09003df4803a01b438002408013190356708038b10440003c080050300a9d880160801a87001bcc8062118ac8008e0809373007d0480147981fc001c01b3b400320802a9d080728805a,
  0x6e00c008e1cac28002a0801537001944805a080092309834080240804799008298800c080051703b2e0801208278770003b4803c34a37c008633bd8800dc081704100018080aa080fe4d00263c838e069510011003f470015a080078b6ba8dc8002a4cd0800788122d8004607bd14002008004c12805ec803a14bcf80098a306a8000a1d6de4004208013df0021c0806808000ad030af081f8177f800004080559700ef58800208030b90690bc801c042444002605e790004608000bf1ffc5c801408db703000014802803e9f4008006e66c020a0963e803cc06cdc0001c0a5618003c0802fdd003570802a09963fd00000c803008001af0fc06c8002080042506a5388082080b875000204802a6d6680001a0800cf11d9ffc8004be47fc00ea0810e470007b0800c18000056e3e08802c080018d01c40081c20801da5147af4814a01fc580006,
  0x1fda00434083648011e0801159000dd4802c0800bf5029f14809a082ecd300039080389f658000600805cd10017c0802a08002e70800335007f5500dc6306cc0096080026b0269e8803c080040f367290802615895c000a8ec4700048080800f0085e0801aa350dc002819deec002079d81c002a0bf2580012b0bf1c00c608258a30001d880c40cc3f0001408006f70760288024a41aa0000c1805c8001e080952100623c800c086373f00004c800a08097150002a08026080048103e48c806a080032900d8c0800e0fd0cc0070080a3e10001bc864a28e53000180800c0b19f300808271a42c0018906594000626c4c00006094ac3d00000c808c43c79c00540800df3640e4480661665e80016098e14000608006b90041d0805008178430000b08082b7c084002008168dd000334803c083499300017c804e08499870003588112080238f00948c8038,
  0x6f76c0024cb596c001e01c95800220acee9100000c80861b5e4800607e1b080012067e640006080013902f3d8801808210f100155880341fc530002c08003c7019ef8807021e6e80050080b345000f28801e08029d500134c804608872e30000f0802a0864189000024801a08013f90828f880103adef80030080025900634880423168e400de08002b397f7e882301040c8046c983610017455a2380150080076112d9c880540803b2100048080082c9990000c0823d0d00012880180800371008f088084080a99300cee080120807c1b00a2ec80700801aff00945c80206e949400120884a6d0000288004150690000e0960eb500001c800a080337901db8080183c5a90001a084d4f5000404802408004eb02724480400800b7b00179480380c689c002e0e3aa8005a08000ad02718c800853e1bc0142080018da20e40810e080099b04e08480b606d018004c,
  0x8014e7002fc8801c0803bad0003c080360802077013d7c803208011d7249470805a349d8400101da5c4000807d89400040801b0500725480120813dc5002760803c08005510800641002f59001808000a3080025f03dcf9002c080b04b000160802a080886700d0ac800404a8d4001820b92c002c081b9c5000994809416533c008606e9f800240803e0900f500801e080074f01ba94801608005093113b880661018ec00fe709eb00406080eabb00141c84a60917c800340800407025cb0806808003970e2ac0804008381910000c080060801da700a9448008080085909a73c801608001b70cfa988014080018500cf50803c062cd8002408004b16367d08036081492700056c80100800dff0224ac80308ad9bc001e0801381000e58802c01cbd0001e0800e5d005194803c08305fb0000ac801641943000120ea15c00ce080230b0021b0805e085bc1900009c816e080ebdf000a9881c283424c0360084b6402b4,
  0x829c9f000214803016afe4005417d7240018b2c6e4003408093e50008ac8014080177b00134c8040a10394001208196210019e0804205492400140800ab500d9dc80de3406e80078041ac8003a040b2400aa4a7dc004de303c5400e4081dfa500036c8030c65f34033c0800049482c4c803e080555b000f28801e080ae6b0011bc805a230938000cb1a420002a2735cc000a0800943009c788030080876b0001c88044110d5000220800623014ae4808c08053e900181480121bd570001c1503d8000808043a5020f6880180c0da8001c26b9200032da519c002208016a90069d880140800373130930805e0703440002080701f005e1080fc080179b041e28801c0800f1701cb6080360804bdf0007ec80bc08009f50fc2b4808808020c302076c81f4080149907511c844e79e9d803b011f5480028062238005410000135fcd30802c,
  0x8020fb001c9480280803373078d74800e080049d0b1590801608007e108a624805c08028490228dc80520396a8001a08001b100ae74801208004635a877080280803ebd0015c0804a08098830016848034b57f94002c083bac00ae080473900599081001644300248080121f06968080120800269080067900a49d007c1a2284008672f578006a0802af100a1c48042078f00029c32a47801ba08006f100819c80c83ae6ac0016080033d006bb880200800371168f68800a0802ce101fa34801a08000bf025a30801c08123df00481880483c29b8003c01b030000224a8a4004e08c123b000050802808000c102616080660801c330df44c800c154bfc004e08001f7087120805ca1e3b8002e05571c003e080024b2be950873c080065b057bb880120800035236d548030021d2c000e081106b0017c8803008005d5024c28802e0802beb01008c80c81704a4000a01ef180020243c680066,
  0x8195590017348036080307d0005e88006080017b106ddcc0503b4674007c080d37b001944812857117402be080ede50011c8816825d8a8035a1ba3dc008e12c558001a085ac830001948060022ad4002e0bc598000c08b0e8d00003080020801bbf09217c80580e007c000603c15000186ccae0002408017770217688006080a11b00987c801e08002a1085f50804203dbe4009e0800d55011b10800c24ea28004ec2b96400060809b2f002ab0800408a3729000018806008004450094f8801408011a1001f6080be0800125011dcc840a9d97f00078080970f00692080160801675004344800202bf900046021a1400600f42fc0002a3ba6001ae08000e50457a48084081e05b00015c81860868c9b00009080ec08046c700137880101c1118000e02b7440010086ddc3000084801408a3d400b21096b000b68c0584000a08110c3003ab080aa,
  0xcb8a8006c08001bb00afc0800a04d4e4002608002e7056ea0800cabf808001008010c9045228805408005cf1f320080240618d8007a08018e5000d3480dc0800a571050cc80bca7a3bc001808a6dbd00001c80960a8a46700000881e008023c9002a38806651ca4c00420800c910274e8810e28a4c4013e181930023a0401e401d2080f3fb005c88804408003b300a5b08010114330000c08077710008e8800e08011470c08cc802208012410fc048800e08004c7005624801c6862bc00a808002951b3174801a044380000a01f0ec012c080d49500015c8024080871f0013ec803602b32000060800b6f0d20b4806608142bb0010f8806008015c500f138800c08001f73d3830808a080006d080060702cf95028405c3cc000c878d1c00760803c6502bd7080380bcda0002225a1cc00020a3852b000008804c08006d907d640800e3e3d440088083c3400900802f11000abc8060,
  0x804f19038ff8806008552a70002088012080a6ff00359c805403bddc0052275238004a0800827001b7c805208013d521fc00804e036654002008001eb14152c801e3e01e8005e076374021809b31ff000014847818e61c001a251b88001c0b3160000203ec2400225ddff801520800cb508c09c81f208004c10059b080049ff828000801bd58003a02952c002a080026534815080560837dfb0002fc808e08166bd0008e8803e080aa470023748012080048b157a48800a30ad04001e01c90800b62a242c002a080078b017de880280800c7700442880e0160478005e05d654011008021b5005ecc83ca0800de500952882d610c23c0090433194004e080134f003450800208003f144d5bc804208033f10010188076080015d0511a4801a08004eb003ec8801e42689c001c081fef700107480c802c6a4000a080013301bc30803c03eb380020,
  0x2e24802602d530800162d1fa400209dc60c000a040ae8001a02fb94009a0800d01001b60806e24b8c40030080f9cd00184c8034080051b2ec34480320807361000c68806c0801607005500807008013ed009a20801a0801319004a0c8042083dd890000888006080187723452480040803e7702affc8018080065b004ee480c8080bc3b0006648034080064901b1d480e03ddd5c00047048a400240834fe1000054801e03936007560937a5f00000c80060808b09006b2881e20801a6b0055b4804e0263c8001608031450010a4802c02b05400120807a7d0005e0801e431a2c003c08059b3002af4800a080227300346880140804061001390800c051d78001c08001750476a080087e0e5000780945200040080159b007320801408001fd0092d8800a05a414005a0800335402ab0801208047bf003c54800847a4b4002204da18003c0801387004980803808001850800517009b510054,
  0x19c4a0001208019cf008d84803208000c501fb88806a0801e4900428480860886e8006609c014006008003c70270ec803c08c30670000148034875d2400440800dbd00f8d480a80801951007a2c800c3da234002208007ed00ea1880e00802983010b388010080365300bb388078067e4800a40801fa50056c080ca080027702682c80780800b23007a1c87a00801b4f01fb5c8066083f1d9000170807808008410613c0802805bbf0001e3bbe3c001e081be2d001578800e080b8130042bc80a6080031d1391d0800e0802303028b8c80348253840002080074b01afa88064080ddab002f40801e0acb3c0024080016100cda48032027428000a08000f12b317c805438166c0012054c180014077c90002a08047290276bc800609ad5000be02ea4c003202a7f0002408086b30001d8806a08bd76f00003c85a8ab16cc00100a728c00120412e0001a08007b50054648052,
  0x5dbef8003676455c00420801b2f062a1880440893c350000d0801c08000bf01a388805c08065930034a083046bd91800a8100014b05323880f80e0588016c093480000e156f8c001e028a68000608004e11b894480ae08001b7080037704384100640800e273a1c5881281d105801fc2e1eb0001e0800293178e24801a0a10c0000a0800d6984944480960800313063f008084b02728002a080033700e514800252f160004008157c10025e080ba0805f110002ac80440801f970cd5f4800a083e7b3000570803e0a985c00f60803d6f004268804008346910000d8822a0803a1f004dcc801608003d10a8a9881d6039a94003a09f248b000018802c082c611000b3080b26a226401560254a0002a02cfdc000608124001705bb860001e328184004808000c524facc80660801bef009b688010080c0050012d882e40830ef500056080a2080268102e25c801c080059506eea48042,
  0x81b4b70005ac80920800757192848806408007b501ec90800e08990c0030080006b08000c1cb02b50076847818002a08096a90008ac8018080127d0293ac80320800137010300801c0810da7000f18802a0813dcf00251480060820a4100043883aa2f8f0c02aa08000c10800107023dc103e0080786100c400800a08195a100009c807e080020b080067900b7910006067cec001a02fb70000a0fce7c001408004690591148004b90e14000808003fb0061ac801e08014330cece080340941a1500001880145aa270005e0d86b4002a08015c1009d808018080038b429630802c208198007c13530000c0c391800024080017b65cef8802c0811d4d000220803a2ac804000896a9240016080059300c8708012087632100003c80547437840038080730300e43480040f261c0062080425302231880060ae134013c0800685048a8c809c080385f0014dc811c081ef1700043482ca080014b04c8e08036085c46b00020c8016,
  0x3115003de080249b0009c480720800737001fd0848c18785800220f9fe40014084e8dd0001c4801c03eb5c000c080bc77006a44801e0800409008c40805a7e2e2c002a0800cf70bb7e880440801f85010930801c01d9e800180841c150003d8808a3d9f74005c5b288c00649180240008752bc40076080060d00a398803e2e328c006a154c98008c063430000c08015431f5a18801c76248000360800a9f3bb58480482724cc001e08006fb0084d880381acea800220a7ef2900000c804e6dbee8003008018550126d8808408001af018ff080320506b4049007eaa401160800e710057e0807208004fd012af4812c080128f374e6481aa09281af000010802e030684007408019ed0017fc8016078ba000088f97b0000408003fd754cf8801208010730399e4800602a108003c0803d210163e0802408009f5030a088024080071f0bd8d0802a,
  0x110528000a04263c0018080329f057654805608495cb000428800408081af000420801e0802f4b001ca48032080116309584080a8,
]

theorem S0 : RSFrame.seg 52065357000000 52065357997616 0x411441001151541514451514550400455451055551554555451515550444555555115451555555451414511454411555515551554554555414555545555555415555514554554551455554555455555515550555555515555555551551555555555555545515550554555555515554554551455555551455455555551555555511455515455554555555114555555554555115551514455455514551554555455514555515515455455555455550545514555554555515455555554551555555555555555555415554554555555554555554555555515555554515555515555550555550515555554555555555551550555555555555554455555555555555551555555551554555555115555554555555455511555555555555555555555555554555550555515515555555555551515554551555555515551555555555515555551554515555515554555555515555554554555555555554555555555555554555555555555555555555555555555554555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065356991808 0x0 D0 7652 = true := by decide +kernel

theorem F : RSFrame.finOK 52065357000000 52065358000000 52065357997616 0x411441001151541514451514550400455451055551554555451515550444555555115451555555451414511454411555515551554554555414555545555555415555514554554551455554555455555515550555555515555555551551555555555555545515550554555555515554554551455555551455455555551555555511455515455554555555114555555554555115551514455455514551554555455514555515515455455555455550545514555554555515455555554551555555555555555555415554554555555554555554555555515555554515555515555550555550515555554555555555551550555555555555554455555555555555551555555551554555555115555554555555455511555555555555555555555555554555550555515515555555555551515554551555555515551555555555515555551554515555515554555555515555554554555555555554555555555555554555555555555555555555555555555554555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065357 * 1000000 ≤ n → n < 52065358 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065357000000 52065356991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065357 <= b) (hhi : b < 52065358) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065357 52065358 RSData.cov b hb hlo hhi
