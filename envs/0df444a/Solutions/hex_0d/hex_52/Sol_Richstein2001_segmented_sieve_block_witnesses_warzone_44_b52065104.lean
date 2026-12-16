-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065104
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:28:00.069623+00:00
-- url     : https://prove2.me/submissions/13204567-404c-45e5-89f4-2554ad04e724

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065104. Every even n in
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
  0x762cc007808ead5700002480fe08059d100323081a4a82f3800600465b800880ca818004e08009070be20c804808fed4001a0818271000e3880709fc228008c080ae6100bb408052080244d03f99c808c0800c110027dc802e08005bf005b68806e23fb04002860f57c005c080594d0003c4802e33436805b40800c73001880806005c140001e0802e2d002204801c080b4dd00bb5c80660835689000180800608000d3058c14801208000a7080010d380d91001a1cf4a40058b6859c009e0343f003a2c4a6e400125debd8000a02cb5c002ca3634c001018645c000c0800b3f0b5cd4801808032c9003ec4801e3b72b8001a80d3ec00540814f470028fc802e08024fb003480800c0805aef000648801e0800e3b00f714801251d218001e0806e150008ac801417ec9c00720da6c00012082ab450009ac800c0c69811000004803c08007c35f7524960a,
  0x8093c0006080026b012c28805a080dabd00017c801c08ca54003c18e15402cc0a474400ea0c3a880010080631d0004f880327fdecc00400803d21029fc4800c0806ac1000b04802a058d280048080655f0008288096025cbc0038457c34001e0837f0300050080160800eb70076a48062021f700040080135d01c9b0802c01e308005e08005cb00330c807806950400260800b1b0116c083c408044a102edb880060800f532a006c80307c66bc003808084f1001d0c807c4115dc000c95748c0066b36d00005608246430000ec82980800ad901571480200292c400420802ee700e420800a0801b4f02bb24803608000c708001850494a100fe08039bb01ec2c817831325400263512c800a808003b30ea218806406f090002a080201d00c2ac800868b12c00664c7f60003c080181d0384e8801c080059330b5b0802a080079f0e4c0c80320802d1d0150c8802e,
  0x80f42b0001ec8062080040708282081921adcbc00c408003fd7e492c8006028ff8000e080008b080010740334d0028b8babc00421fa418001e0260c400080f14ec0010080035900be5c827c0804d8d037e6c8294080350900066c809e08e856b000010803a1f5414004408009071323a48034089c19f0000b481560800647084ae0801a08011e702b294800408079cf010434806c08004490093e4800e08023d5080e90802e08004c1052bfc806808012b9004e648042080044f2c1dc0804e0279f400ac3f17f400480802a5f0177cc80263dba300082085bbdd00003c80800802dc506dc94804608015bb17a960808c0a9dc8001e033a8400061dff800012080017f08001b704bb6d00420817c8f0000b8800c081ec3b00014080b20820f83000aec800e21f4c000b41c1018002408098090042d0803608003cb053404801208000593b56008070353520003802e6700006066e0c000601d3a80072,
  0x67734c001e01a2f8007e02628c00200340b401d808447c100027c80da17bc28006408002f9005970806608008590298d480e00b26dc0052d05c00000e0380fc002208004c10098a0803e0819063000104801c027834003c08178070004d4804208018f503f810800e08003f1044a8c8006080010703ffb880608bc56800580838c0b000768807a1eb7d4015c06358c0004080004f08000ef2744dd007808cc34022e04c9c800fe09c4f404664b6db0004409c328001008005a7014b08801408006a30154c0801208009a900ffd4801c1ab7c4002076e5d400101631dc002a082c7a30000f0801808000bf04b1808036100001f08000c11be79d006808009ef078964810208611b90001408048080022d00e6908028082a88d000060806e0846a8f000254803c07d6b400700800cb900207c80260802011000ce08024082538d0000e8800a0803a6306d3ec801e0973f80072,
  0x948bc007008001a308cdfc82a80801f67005bcc806616b128003008226b1000ed8803c080041900bfe080040804f91000768802c240940000cd1a038000a08025930192e4803c080022302a06c803e0caa60000c0800cf708cc78804c08324170000f0802a0399840042066618001a08000ef086d34801c0810c19002cf48060a313c401b209e9761000008823208005290183848344080bc77000cbc81bcb6340400400a473c002c0801c1300719c801678306000628984b4004c080128f001c2c80720b02e000da0800bb90270c480ae09bedc5000010801008080db0004b0801203adac001e0808c3b0134d0800e15358c001e080e40b001a08803001d1c80040171eb800600806367000708805a0800e2f012804800802fcbc000408032d1002c34856a174948003c022bc000380815e350024b080780802e3708cb6080060801d9906f25c8022080599f02a6f0801e,
  0x81c8f5001adc803008000c7080040904449d0062045ad8000a02cb8c000c86703c007e08002ab01938080540800517054e288026075e2c005a32d59800280958f8005a01dfc40008080847700d3b4801853c57c002a32cfc00022054c3c000c08005d5009ccc80501c02140022081bfa100060080500360e002580d3570006c083021b000568815a57c71400d2062280001a5f173c002408002b302b3f48112082a749000ba082d8029170001608041b702991c80121c3ce0000c6ac668009c08012b503e490801408002e3a54d0880160800eb900876c80d80800a8b00582c809c0805ed9004014800e024638001e262084002a0806a3d000c088004081c055001aa0800e0819dd700014c808e9c1b48003e2cc8fc00060800925051f20802409090ed000058803c0800f170045a0801c043de800f220494c0262080013d1356c08266,
  0x80065301020080e008000b3015ec0807e16ba9400046ec3ac001808045ef001a64805c08cf24014e9cad280054080016708005cf014fd10026022484002a0800df31d11708028378c6000140800db717f218800a77e47c000c10fc4400120d882800f248581c006028a834019208005f3a5272081ea24834c014c0809ea10008cc814a0809e870003a080540809f430049a8811a1fdc2c00280800c313df11c802a0250e0009608002b3010044804208000ad02ecb080969ee0ec000608001e7c1b558803c080a39f004800803808746bf000050803406e32800603b5fc80074153b80001c080030500ac98807e0802aeb017f94805a08072fd004548802008001eb080022d01d21900221a204400080800dcd2d3424801290f92000220d3524005a0831aa70003d884fa1d30240046080236302c748817c0800c6102f0f080540800b7b0609e8811408f420006a,
  0x17c438001208007eb00412c8088080591702a87c80420800dab00a6e0808608028bb000814804601abc8002408053870102c0800e0805aef004d248022080f115000420800647039400080815adf001364801c08096d100fc6c806c04fa34007a0819ab1001f4080520808909000594802a08003f10127f8803c8bbd5000aa08005ab006ca4807c20030400020ba40000160dc7ac004470c984021a4e361800240c29d001700801a2f005bf0811808042cb022d4080c6080019900bf7c80b412e72400c808003a11e0d848004080187106f534800801ee14000a08381b5000150808c0800139018d7880e404e43000b8082492b0000c0813a22375c011e08000df06c9f0808c4046a800300241d8001c0cc060001e0808e150010a480d404712c007e080001d080009d1c1f81014208003371f6f44808c080460900060480120809947005fc0802208017ff112c7481ce080617902136080f0,
  0x5eb6400520802441002730807808031f7003cc0823c3289e800d808a803b00002880be06c5ac000849e80c00040d80b4011a02835000084403c0000c08050830074d8800408001c901f020801e08140e9002e14816e09ad880488164f98004e080594b0017b4801e0819fd3001760801e7b15bc000a7a10300020055ab0009a0800683169344805418633c0012716b500008080241701e700805415fcc80024080fc430001f0805a0801a0300301c80e2282c1800300e93e8001a0800fad001904805e100004917a4988006080044f0051fc80920808365013af8807608072b300417c802a080005308001510c964900080801c8b08e8388262080fcb50008c4808a080016f029a90804408007451ff31880340803a67000f0086d80203d0001408024d70cd718801206550400041e435c0038080480700094c8004080d4c5006ccc801808000970286bc803802aa9c0006,
  0x426a80014080605f0029e08082080010d080013d0af795008a080507101729881dc02c0f0001007e630000808003a108008cb004361001e5d2dbc0106237cd8005c72b62004680827c79000230803a08006f714889c805428458c00aa08018a7112d6080d208331b500025c800a08006a100af3880307ccab8005402d2a00026080088342a8d4802808015431a50bc8020080c8e300037c8040080319100f5ac803806475c00f004138c006001f61c002206fff000aa080013704f214802e51888000c008000e5080023312a501014c08007570040588004a52d600060084ed21000060808a03588c00802d65cc000a0800c071ac68880120a2fcc00b047d47c020e0807087002f58816a1339840048100003b7e321480360222c8004c0822067000090801813be40000e08010fd00bb84814808a3d3f00003c82f608000df2466f8800a08002ab015e04800208000d37ebcb0801e,
  0x800b6f0092cc809a20086804d648b73403700a182fd00000c80080ee19c0016080003d40a580801e4eac740096080396b000a08809cb7cae00002aa41dc005e05f7600018081b121001530806602097c003c08a896500003c805c42a9e400300800d690b2afc8040080006b05eaf48026080108707ea78800642d83400180c10b40030518704001e08008e10063b080780800017585200801e0a4bdc0078080833500c74c80407a688c004202cb50003c080062f18df08801e0800607012d2c800c0876cb70001448078080010d0799bc81040806f7d01529c80b40801f1b02f1f4815a08000ef1dd570804a0bf2b9300000484ba080edbb0005b88026084bfc006608027e3020a70801c08016af000f788014081f1bf000730800a0810c6700012c800c080056510aae4804e01aec8012601c38c00f0647acc000e08009a901c0a0802a071c3c0078ac51ac000a,
  0x8006cd00bd84804e080028d942d988002080096b073fc4804c080017501f1dc803808319f100007480b408016f900598480cc08012c10093f48028080555b000f5480063137d0001a0800841be83f4808ea9d2e0003c080115f0c51188006080380501653c8086adab900016082780f0002f480603b3d3c00a80809efb00cbf480b003b3a40046081154300166880140ba700007208031210016dc81b4087ea2b000144804ad955200046080114500570c80868d4628024445000002600800e27001f40808a04ef7c001808050c9002bc4808803ebec00363de4800042080028d17c28c805c080644900141481bc68a01400ae08023c5062f90802a091e6bd00001480161ee9100138080046332ad80800608006a1dc268480480804a39008d24801201af40002c0805e730176c8801808721850000388022080156702955c80620804e2b0246d0800c08008e9002c188016080138700b51480360bad800002,
  0x812eb300043880120807bf1000ad48068c5485c002a01dae000a010dca000ae04469400c2161900004208022ed09c224800466abb400020804f8502d590800601c00c001834540c004c080026b08004810086c50036051690010a08005cf0d468480ea0802a550045f883ca0492fc00060800949002d7880267a854c008e08015b5101940800e08006490a66f480b42c15fc00c4080031303564c801402281c014a0801b4f002fa8801224a27c007051956400c208f87000540800f1700360880109fdcf8004408233230000e08052b9b3a400b40800eb907239c804a080006b08006d3029201002233ba9c002a080005908004e10766f9003608001fd00ffe4801a034408008a080548f005df480340d0c2c000621714000c80803835000550812a34512c03563026f0003a6b2e840014099854002208005933f3b70803c080006d3d8e888012,
  0x1e0ed40028021d8c003c084e6430000548002080092f054bd880b8099df8001801fde8000608004cf04920c80900808e7300fccc8026080df850005008016080153d0038c480060803d6f041448802418bb80004a04a02c00223166f8000207128400764a87e805f6080181300096480100834d350001ec82ee08012d1249f30803647db4c005a0dd190000e8671dc000c04747c00420800c5b00ce18801e08008bd02236c809a08177df0007388042080009506507c803c08000c50cf3b4800c09f054009e022df8000c08010c12ebbe0802a035d8c0018080747b00304c801e0845e0001608514e70000b48098080922100960480a208da9330000408010080295d00aaa0803c07aaa800024dded4004c0c5f04017c08009eb5286c4807008001fd44073c800208011d7005e90822c04612800de4a31fc00660800f31005fd08014080112702f75883a0,
  0x282d000400800b57016410806e0356d4007e080001f080003db1e799019e021fbc00401409340042043f68001e33bbec000e0817371000ec080100868a59000060805a768a5c000eda7c500004046d58000608f79f100002480540800b2300321c80142be874001c627e4c000c0ae474002a019ab800186778c800320802d3b000f34803407eb94006c1159bc000c08083b100102c802608026350c55708064080988300724880b454e460003608009a30052a480060806e1701def8803e080085100283c862208329ed000078800c390db000242eced8001e8fe1c400181a6a9c00ce0802e97005740806a3274740008080cce500016c806034995400ba08039830038c88036419ecc006008003fb06de8c8010579cfc007a08097250002c880d20800cf7008bf480ba08003fd016f108010083a30001e1620540008,
  0x80007f020ddc80ae080065b00412080360800c7302817480220802beb08973080980805c47000e00800a080047f003924803c0800053064eb4801e9ff79800120d36ec0074084310900022480ba08000e502e71880c45770b001761cf934047208000b3080021d071b21007408002e708003d10179d90078080ba07000f0880040803afd006a80805c1a61f800220801a05033aec803208a0229000020803c052898001e29864c001004053c0050080017f0de3ac804c08008c30039e4810e053a48000808004a3067d3880480803e57001dd88040031818001a080129700d78c8004026b4400360809953000930801e08035bd0040448032b5921000a20801c8b0e9fd480220800fa300517880cc080690b008790805c0800377009b78801e0822d0f00008c8034080481300042c82542a9ddc038a0801a35015578801008000a3208c08800e4c3414000a0800e210025388030058ff8006c08002c50a3a70803c391db80014,
  0x3fda000300802965000640801211f41c0004c7db2c005a08006ad0262e08024080049d3f6618800cd70280004e0869b0b00018c807e05317800442fff20009622b22c011e08013eb07e678830e0800f0d0070e480588e4f64007a0f0c080016080088300d17c807a7d77b8002202e26c003608034c90004c8805c08026cb0a6850804c080021d007e18806c080033d00a2c080e008001198eb880822e1f3f9c00c6080189d000b9880224e6ec4003e8b7878003a0800013249b948012080033b596640800c353a48004408007c9006d60801ca711c8001eb9d1a400500a250c000608013f300338080760808fc9000204801417e64c010e0800e4b020db085bc0810dd1000438800c0802867006fc080b0080105100a120800408003e5104688800c0812cf10000c0803808039a7000b90804008001b1072030802628511c0012a5e7e000d00801a7d0167408002,
  0x8010f3010194801e0800859007f08805408000c5019e908012048ad400d2087131b0001988014080039700710080ba09fa5400cc080222b049564802a12356000ae08005170a2fec80a6080011900ece8800e08004192ebf7c800a0800c8900c408803e09e0d0f000014809a8c41380104080082700275080c408004cf0038b883a4080279d00ac40802a08118fd0002548010080011901ec6c8036083196d000060800e0801ec1000e0c8064168f24001a081a99f000cc8801c02e1100056080070900b4a480520d674000260801669009044807c080013d03669c81461cd8d000164b963c009008010510227948026080c371002048802ad9519c00240286cc0022080a673001b1880f008727b10000d8801408004b103d5708006940da400220802947000ba0801208053450019a480a803e364020ca2d10c048403942c000e08003f578d990803c391588000408011a110a5b0804208005ab11463c8026,
  0x80493700054c8002080485b0133d08046080179f00182480549dfb240012080cff7002b68803c081fd2100042080122d83f4001e08001a314460080c808010870baef0813008004690c77d0817c0800115080062f018c99001e08711eb000044803a237d08004e063dbc0102087959b0000d8817c41f8f000780821277000b60818608031610048ec81c6147ee800066c4674002008c533500008c803c08002f918bdd4800c2473e400be39015000621000029a7164c805a0800aab006ab88028080d2f10009d880200816f2d002b78802a080218503bfbc806a0800329030840802a0ba774001e08014e32f43f0806c0800f6b003c7881f22c89ec0342060150015c0ba7980020064798002808000bf052578805608d7f7100001c80100a63a4000850018c007608010c93f9c60802c8ce5680024080389901c340801e05788c002208001510138c0807408257a50010b8800abde6c40078,
  0x5ebec01300450fc009201eee0003608024cb0040e4800c08003470ff5b48030022ba400061c207000224736c4008c0800e4b00178c80400807b8b00051c803004f254005a01fa4000020557d4006408005ab7e510c80c632872800c20804bcb00c3ac803a08018d9047bb080260806c5b0013c4837808003e5015ae48010133c44006c08015cd01ce84803c0c07140026081c7c90013888046080009d08002bd0537b500120fc7f80020080374f063ad8820a0800b1501ef5c82d60578980036081e8bd0006448114238c7c00040f84cc001408085eb0014ec800a12f090002a3b9b5c001e0800cfb05d5a08012080025963149480420800ed1002e988002080b64700049c8012093c700016080021d0694ec808407ed5c0084211584003c6afd04003c09ca140036080cde50012d8800c2086e0007808003971842f080da0804d9b00367c8244,
  0x3b6e100012080e2570031848042257788018a1efc84004808001c10227f482ba8ee1f0002e0800c89001a64804a594be000040800397328218821208012b9000f2c81c20bcb30012408fb57b00001880540d6e0000140809397009818804003d638001a91027400820800151073560801801f2300006080353301157480380e78d40078080021d92632c80241e0244003a08001df00dba8800e048c8c006a0800b57002028803c02fe2001401689a002041c7ab800c40496b0005a086140b00003c803e08029a100d7e08048080057700d7b080a632de94001428841c0504080253d027d5480040800b93001fbc80240978b4002c01cfdc000a1149d8003c08024c5063ea080aedaa18c007ece8db80006080008b01f08c80060800d8d003ed0800e080d98b000934801808035ef007bec808e2827380036043b24017c,
  0x80ffa9005630800a0800dcd20afb4802c8f242c00248f8d0c000a08025f900358880180a5e28001208106450038f480360804f250087d880aa0804e37004eec801c080016f14e2b4806008046130030e4810a0801433005ba8816c17d87000a42bb33800ee08005935f28b481107b5e5400122b8568000c062d100030c652f00012080026b08003df02180d002a3ee0b8001208001b1008bfc8142080325d01941084d0080162500a490802a08000c508002dd01addd001c086138b0001bc801e0800e57006648800c080047f01c170800608000e90fff3c80141dd4f4006408433fd0000b4802a080cf5f0008a08006083b5d50002dc801e080e8db000198803208061cd00911c81d210ba5002a8080013d0b0b408018176db000060803805002764804c294d5c00aa9a5e4800de938d2c00060d9370002208003a900f7d4803e6ed8f00004060dc800420800b9b0197ac80180bcf7c0002,
  0xaa1f7c00a0080022d03bd6c81040950ec007277ddb8001c01a7000008cd0af000042c58780026d8e14c002e036cc00048080247f0011d0807808016090092408192083dd9f00051c81400800f2500416c80b208009fd1af47880200801c090225c882e6067fbc005608174070019008174080540d0002d88052048c3c00140628e400f4080049d136fa4800e0307580024081ad3b00010080ca02f094007a034e080046080023b00870c8020080031d00a9e4802e0805cbd01419080bc061f8800704c92a8006c02a96000d409538c5000028803604e49c00720800b2d430438809a0801db70048b4801eb545980050081e4a30007e8802a3d9204009c081002d00105483d6022e600260b68460003a0833e51000054802a08000610b0928800e0800c73367b2c801e0800089042200804208002830085ac80900802e93000a54802e0618000008,
  0x8020a10510f0801219493400140a29a4001e488e880030080160703a29880160882ce700003c80020801091092ae8806a08001c91588d4803816c7fc000414bbb400600800d1302bc74809e0247100082080ade70064d4833c0800abd515f7c82580801f75026214802aa506f0007a08030c706eee4807e0800cb3934180808407d55800660bb18c005408d41c00547e1a2c001e0810f5b001a20800a080006b9cb04c80421838880020080221b000e388054a5b4e000041ae12800609e89f800544a0310000215f8ec0078080075109d9cc805208084af006be881520decc4002a080363b0026608016479d6c029c08080650001e4840206cb680052084b56b00003c80de08005fb319b4880380835bdb0005d8804628644c00869e621000ac080062307e9d8800ea85374002e0801e4d006f0080241f17d8000e372644009c,
  0x8016f700436880f8641978001e08065f300510480520f6ca8009c16ef60000c7d43a800261b98fc00340800083080072701ca35018e082f7d9000778802e085614006c4083cc0080080009d08069c80660800af12a9f588016135abc0146020e40017e0857c3b00009c8138080005922ffa480ba0800cb9021a2081020813171000174801803e0ac0078a9d61c002054d4bc000a080102124e268800e080382100d5ec801e01bf7000520a7bd4002a056a780008762758000ace6ae4004a08082bd00ffe0807236de8c00a2135bc8001eda97ec001205ea48004247a3d4043e03329801b60801471070e1c814e0802531009210800c095c880018080ef450001988038622888005408fe01700001080f4164b980066080170f0be3bc80240b23a4001e36af380086045c8c00240800d873734e480ca,
  0x880d5300001c808806b0c40062081c3df0013c0806428f2d800bc0803af301568080524748dc010a080cc91000e1884f608009430896f4801a080013700e2e8c00a0802867079d7c80149d5e9c000439d11c00a2080dc3f0001e08030804b4000785954d0000e0849081000094802a087115500016080ea62a13c01a434f8d400a208008bf13d30080667a305c0016080908b000af880060f378c001808d1d4000609f9c000320800f4700d1748004081cdc300177c8086072ec8008208972f50000cc801a1a7cd000466e313c00920473600022080018500af5c806005139c0002cad818010c080024b0120c0802c08013f93ad828801c0c69f0002a08083b900e85c80ec080041b12433c8022080079f0066c080f802273002940800239893db8809402850001b208014751d975c81c23d0988003a0a05bf500000c800c032b740012,
  0x8019ab003b94803e027a88001674a7140030080006b08002d704f7f500a408074890013fc8060080253100f3ac812c08006ad0079cc81d8084a3db00009c801e37d130000cc421c8001a097dec0004080026b005c34812608006cd0a5c9080fc98e608051c08001cf0097808036176e8c00140e0884000608015b5001a20801e49f4cc0018366c1400060803d21038b78801616fcec003c0816b4900198c800840ef14001e08a082b00003880960801b5903ce5c80480803f5f027b8c8012080587300294880181dd608003008380b100039880220805945007fd480960865e1f00022881e80818f55001cb881f00800a750020e8801e08070630002dc8240080074b05e85480ec061d3c0058080158300939c800201cde0001e080108500134c802a0595d0004608000b5022b6c805a0800fe902c7308104057c080024080a0bd000380807c04e9780024bf814001763c27dc0060,
  0x8404e70000c4802208007cd60aa108042308bd4001e226110002c25ebc800d22e391c004c08003d1013c5c800608000670721508048359ac000440800abd06984880760804eaf00aac480420800b99037098804e23ab640066060d20001a0802afb0261ec803a080c065004818805008002590085a8811a080089b0939048472080021d030600818c0800f53004ba88056082d08f00067c801c081d741000a748024080d957000324802456e53c001e10000479265f8802a0804b490192848080080065500418c80400805c2902af3c827008046f9006264803821217400360800923019108801808002dd005198801c080085ddc26c08002080503f000f7480942417c40002080708700f830801c14df480062495a6c00240be48c02ca08009250066e881ae080684b01f40480aa14658800ae080451101a9bc803c080004308002a50597d500108459c4004204311000065e4f34002c09787c0004,
  0xbd1dc00036026a8c001c08008e9d887fc8008080009d03785c8046080008382ed8080c808032c900d250803408be9450000188062b39534009608000ad08002f904a03902d408c490015e3303f4004024f4bc005c153a4c001c02c5bc000e080109300c518800c080134517a050803a09677400120857c7d000258800e08004252b19448030080d82500736c803a080062319fc088068048358001c029700049811a8d0002a0803b1b02f9f4800e1d4560003a80f4cc00ec1e1a8c001010e6b400084463540030081eebd0006a4802826b77c014c080340f033e4480c40800223033bdc80569cb8e8006008007b50fbe78802a0802ba30037e4800a0809c1100024080081b0df000d02e1430000229552c0052190f68002008511150001e8811e080161b000fb4803e0826f0b000470861808015cd02614080060e3e64000a1c12200056,
  0xe89f8000842ea28010208077a7000274809a39b10000149d9ef800de081907b001da48096080040f2ceff0812c0afdbdd000008800a083b14900006c806e2cd6b8001e08060d90191fc81aa086c57b000028801c03b4600006081686d0002048024080dbcd003b4c802a0801237006438815c1000005401280c0fc080af6d0081a8802008017c90021b880240802f29002300807c43cd880008338708002408419000100804223013950802492d0d8004e0803dcf001044837208018c7003a9882e80801ca3191e0880b001b238001e080121f02ee6480466dd490004a72cb1400900af09c00063fd570005408000d3012b488010080046902be4880260802c3900190c803408008f5002c04805608003a1004678803008000ef18587880180cda38000c334fc0005a083f1630000f480d2080006d030b988046225a4400540d8114002408002e70422f4804e080035f2b1df08008,
  0x800ce50909388196080157f00ad4c82720813dc9000568801c08009ad11d5708014544fb800060800427008bf480223d7b080012123edc0084081c8bf000c0c80de08000a708000b30cedf1024801ef4001bc0800d0300bfc880163dfdf4000653ceb0005a304a9400123d012800d202589c003e055d48001615a14c003e0802f5700095080727146ec00d608030a300216080140fafe80058025f080020668e58002a080f45500065c809c080a12f0040248066531cb000460802d4909056482b208002830fa080801419cf28002a0263d4002e08002b321eb98804e08006bb0298d4801a08a4785000068805e60288c028217c118005a080823300c8dc807215258001e6667e8401e208047fb0038b080120800cc70570448030080bb2700095c8054087a5550000d4801008000a38b989c80020e78600022069684003208074b70006988058,
  0xb69ad5000008808e2a9fcc003e0800b11618e9080129f4d2c003408013af06a854802611a6980058138ca8002408000fbcbaf00801a153a9c00f401a82c00cc081a85d0003248020023e4c000c02554c0066371db80030080428902d5a8803a030cb402c40802b6f000f9c813208038a7001b4880180802ce1000c7880e00803f6500375881cc270c60022ec58884002608416b90000588018021b18007e0803b210003c480420811e2b000148801201f4ec003c10c7240006a0c5a0003c080a9b1000f388036080061f00293c808e0800a75008e208056080953500088480186a666c0012080321d00f520800c08d20800280864baf0000a88026ae0b2400666993e000300801c3303440081200804a570008c0804608014cb01d6dc803c10a5a400540801e2b00dd1c8018080022d21bfdc803e080296f014de8805e361e54001892904c00c2,
  0x800083080015151fc01001a08009070c251c80820800757016ae88014080135d001fa08040080119b2237a0807a0576d4017e0800011671bb0801a0801ad70230d4802a08012b309990880a0019c08000c0803517003990801e08005bf0b1654808a02fd00008008001cd2366008052cac8e400cc08006495a2034830c25caf402b208125d1001ff880f8080035b3b9ac8802402bab000060600c4001808434dd00005c800c0805261002e7c802808002952a948c80300997a4000209c51800b208028d90006b4801808092b900876c8024198e4c001a08023f9000a5880401372680006080cb030007ec80721f62a8003e9a20a4005a080509f002c38801862bc5801a441a620015c235a1801d4061a8003520800a7b64e7a480c2054728009a0802149021474802a08006bb0035708012080153703866480360801633014ac0806e04d2dc00460806c8f0088f88030196ba80008,
  0x15a7f400080efdc400120747700022080cec900018c802c0802a1d00dd8c800608057af002768802e1a1d8c000212cf38001e0804adb0003dc80b20800409005898808408001cd27ed60801a08011c50041548006043d60005aacf5a4006cb4ddfc018c05a674016e08025190017608072080817f002fd4804208023b10007b8818655682c01cc661ddc0074ced07400ea149f4800820800b29003f3c803c034f5c00540801549006a44800c0803ffd05d624806c08037ab01c5cc8042025380009c080007f08001af024889002005c168006a080074f00a89c800e08447f1000178803c08081b3000b608064081744f0001c881a0080b3e1004d4880700a0ed80036080098500bcdc80e408001010be16480381920ac0052080085300ed30801402c85800788f9e1801b00801ac901815883c602116400a0080047f104ea4805620c1800028080136902b7708018,
  0x4cd21400b096194c0018080003d47ea0c8042080cd3d00575080be0809cfd00cb1c80ba080074b437940821c0800a3926b938804e080b49d00027c808a08002c50798d880089eb7c800e808069df000258800e0804219000f4c806008004934bc1ac80a00800757010fa480120276a803f2427c540066080015d017188800a9f5b14003c0801b6b06cf0c801408008bd07475c800408000e30103a4806e080029334c910800a09247d500002480140800dd50729dc803608012c1000f888070080082706376880141cebc00046555ce4004e02e0f80042025e6c004a080094d0122808196080041b06a7f4819808003011749e4801a0800ddb0012d0800a07230c002008036e900c10c800a0dc2a8000241d25c0006087142f0000b880704f495800c6320ae4041420472c008431845c002449005c001e080801500133880440d4c3000062e67d4007e080085d0069c88022,
  0x80031300be7881084b6178004c0549c0004e0802c4100db84807424640c00180a0dec001008008511bef1c803c101484029a084e40003e29308c00240800c5f092adc803c079dfc0016477e580072080193300510c80961c5fa8000e3c2e3400ea31f828001c6a2660006808007510064d0806a08008e106bbd4818008007c90046bc8216080031304b390804202de1c000e08010692cdc5080660292fc001ec9c8180054a7bb8000282778f0003c0bbea8001a3e09540018080326f0073f4803c0802ee706e2ac801208007bb0230d8803008251c30006b8802a08833c001c18dfbc004e0801625016a70845cca8a98012008004c7005598801e167e8c000808085a90004c4804e0802ce90093708018091120005a0836fe9000044800c08027b9022d0c80426cd4f0001257fbec00481a5aa400ac,
  0x2df5000160800b1504083c805003919c00520fb640001408031990004e8800606dd6c001856008400821cdad800120221ac005a080187702340080120a583400aa0803ee1034c88801601c044006c080249b04d5bc811a020a9002f00800161085e7081a29b88240024415c8c006e08a3961000058824667d48c003601baf00004029e08000cac39b0004808060cd011e20802a085470d00024c809608003290071a0803808001cf09ac9080d20803445000ba4807204b0f8001c0806f1f000b108074081ccd9000908802a027704000c080366d00040c802e0800277279300802a08129d300021c8054080110b001cec810a3eadf0012c01c0480004029eb0010e080100300186c812803a8a401a20899a0001808059b302847080308bffb000860824dc3000b44806c3dc0040058080063d219d14806801a5240042,
  0x80281f093720805454e8c8005a20d714001808000c1080015d167cc5006608016070af90880120659f40044080009d08000ad03f1c5001e0800e5d0244a0807808002bd0cc650803a029f34003664e9f00110301390011e9e80a402460800c2f9cb2c88362080048b01254480280800fe904ee04801a080152b000b608010080006b0a53c0807a1acfe4001e080ff8500103080e4043828004808009d90092a88006524b34001e0800061080008b6c69b1007008002a127597080aa02cd44001c0e17a4001a0800fa718eb308030080a0b50032908046c65acc004417942c003408044db001e84802a0800035100009d049fe100445a5db8003a0803ba70291e481806b2e3c000604f03803921abd9c0342021730018014e670001c08001eb08001f701a4790008080010d055198800a383d5400200c699400300800df300743c80160802947000bb88030080031d48ed488042080426100057c801a,
  0x80011b038de480120800a5704290080c63e2a0403f60808ac10053888084080050300b580801a080020b038c84804e06a75000180a1c80000c042848007e0b36b4000c07da4c001c03825c002008437f300005c802405dc4c002a0800aa920a440801e080286700152c800413242c001a23e5380036080025900911c804213b668005a08012b9065dec800c16fd0c00420ad0f8009a0808bd9005cc4805a08008c300dc20808c087010f0001588300080052702e8888126084f5190000bc80c408765400020800167308290810608001b13294cc8056035c780016082b35700036c802426cd3c0036080002f08000670a80d900260810903000f64803a08002b3080060700d2a902362b18640096080003d138340801808e31000280844b570000c0802008008dd002300800a37a7e4003008843bf000114801a0802275000818803a080144d010b0c80260801795002be880640a2d500018,
  0x89b28d000024805c2de944001008005a701944c802a0f6750003c881b08003008007f7058098810808003470301c883ba08009f501f08c82700d02e4002a487aa0001248b394017a080059502bae8800c021990000253c2dc00462251e00044080303b049af880060801639219af480224681f8003e0804ed70008e4801e8a57b00030080505301b3d080240800fbb001708803633cd4c004e08000c71bd960803c5048a8005a0800139d2314c80a80800dbd010d6c81e0080058f028114807008002931d390480a8080090501ef84808ca2a45c00060801d5300b1708120080166d047cf08198080cce90028a081440803f0d0028e880040807cdb0019b0803803202000601e33e00028080026b145410803604b9b4025e080015d0306d8802a2a5214002a0800e1d2fce808042691c5c001408016d900170c80fc09e15c00b2083dd8000c04c6e0001e,
  0x169958002401f8e000460800fbb0012b4801a08001b7014960808ab4744400c48f88e4005408001330800493016ac5005a0922b0f000018805c0901db3000050805e08125470001d480085a6d54002a0825eeb000d9080121c27dc005a08276170009e8801c2628c000800374c0002a0804c2d01057c808a0853e2700006880061101f4002e132f9000621e452c006a09040800ba0800397019b548002080c4c9003da080840dd768007e08005ab335d4c80120a786bd000008801e32924c00f425da6c021808db7403545a86740300080119b000f7c801e080378d055600806004544000040800b2d3ca6388014b23af000165b57d4002a0802149009ed0805699b1d4000a080003507aaf08006107b2c00440807d4d00022c80343cdddc001a08000650362e080b8056fd00012082841d0004bc8024080010f021e34802a08005570d7eb0802a,
  0x8003fb00781081240802531006c48821229cd04008a08004c1003590809a08002cf8844e48032227a28001606f5ac000e09f35c100001080404d4b10002408350b70001f8801a080017500f28480060815c130000c8801808022730018b880220810e710009b480ec4085cc005e02cf400002080279b001054815c30f59c016e185528006a0800a8113f164806c0b031c026c8ca79c025c5908a40002d4c4880010491bc80066080bdd10096fc804e0db06000020805d410066c482da080c2890015488026026ffc0058031a7c000608003b33aabe0801e1df0dc004a080224f004ed0801eb0a53c002a0802ea500d0c0803408972fd0000a880120ab75c001408055b70167ec813008035bd010ca4813e0c4050005c075c58001e7c949c0154080844100261c843e080011504cd88800808001852f469880480b961800461f92e40062,
  0x8001b186f410802822fe60008c08049ab00a9e8802e080165500182480328fd47802260813edd0001a48054c984cc00680800a6700859c800608001c1a4a59880061fabe4007c08a95190000cc8026080051b018d18801208001b708001cd0c3f8d009407a12400480801c5502cb1480c20801675000da88196081e313000b0481ce0800281080030501dd010002080953900263c801e0e08c000b4080062303d628816c0802923005580802045f4c0001e080a6cd002bfc800a080005306ff90800c036f18005c080034700b12080300353c0012c0e1a8800100d7088010e0804f3f00033c80480801f010b735480fc114b0400ba082354f0002708056080149f000df48078085d71b0001c4801208033ad0105b080584275c00054080d01f00196884f2080010108003d701926d000c080b4c700561c809e080d9b5004a60805a3fe31400580802141021324800e042a60002e0e2434001a080448f03b45080302065900060,
  0x8125b9001b68805e01992c00ec15f3dc000407176c00024c7b780006080051b003a0c80708231340008769a4400f40804e1702c6c480c80819e3100032c801c0800ed1264b64803ec09c10002208010e707acdc800c08000ad08001eb031ca5013440d4c400ac1dbadc00300805dd300131483bc06a06c025608016c3016fb080060624540078080ab0d003a2c805a10170000780890dab00003080f208000a701776480040803373002a54807e100008902a738808c0801e3d0073f080c6083041300004c801814020400840d282c001808000e3080022d02482d00541f3274000a080134914c5e0802005446000a00616e000120215040002025768002e08171e5001644804e08107ef000cc0802c0813ecb000158803c9cc550007808013ff34cc0081ea0602c4006c0800d2b01a00480ea08004eb394380815c08001bb0169988150080029508d37881b817b0180024,
  0x88017d000060804408014a127ddc8801c0801da707b8a080480803c17052cb0804e61716c00180804417002b44801408011811d285c801202cb2800cc0801c55009fe080c4c50b980014080092f0072b0803c027218001c0800035080011b0474c1000c42f10800080801c2701b868800608002ef14ea2c8096080060700356081fe0804ac300031c85760803e09003d2880940800b990d20f0803c312d38000808002c50079e8802a088dec00a008000e50f14dc80482b32540002084ec49000160800a08094e7010074801208218b1000198802a08004a976f284807805ca24000e92a5a800820800139039204800e0810df5002d5880700800bfb02284881080800755006918805419a850001e08055e702576481e201f69000a008000b305133080080482800042455aac002e08010390487e080149894080046046d940008042dfc015008016eb0181f480ea080fa510010e881cc1a49f001dc,
  0x12ba54000e0800d69004b88800c0800c9156e8e0803c08006c504bb98802e0807883005e74802c080023b3627c4802208012bf06f5d0802a08000b30273e48036082668900009080b4084078004208021c70072248096080a29b000168806238ecdc0022142830008a325d34008602fd10027c08011a5039788818a0ce30403380803d0d001954820e727668003007399800084b96c8000c748090006a080cd3f000324803208053db000b48805208042530021fc8026341788004850b3d800a008043ed001f68804a1cb67c0004080149f0d7e2c800608022bd001bf080146f6668002e76c104001208096a700955880540800ac10d7760802a0806cfd0002ac8024498a2c00c202a50001860a804c01f2019f1001780800107038520824808096a90004f08148080445301860080a80802f7502dab0801a080510700bc8c80782c7b2c000a08005cb004548806c,
  0x70254001a0609a000540adf08004008000bf08001c126adf9002c080207700322084680800611015310801e11ee14001608007574430588062040934005e220a28005481e7c0004a7807cc03ea082293300017880181fbde8000a31d1240006080bc990084d880cc08005150322508006aa637c0018080a223000b9480920800665007010806a117eac001e0804eaf009d808026289cb4002208cab31000090801e08008f901eb4c80440801979000c4480360886400010022920002a3fb9dc00800d361c001c08000d306b874800c03a0d400de080044f01014080560a790c008848c9b401f81fdcc4013a08002f5006460802aa103b4002219954803b01db2c8013e0a0ba4000408045c7033c9c80864f5ab8007e080d5b90048ac804c5b278c012e0801a3f08e4a88034340a4000080fab70002e,
  0x80a6f1005c788046080051517748c801208016d9000f78804a08000e3011c8481120809ce90007b08014365a68002235aa8c0026169798000408019a9003a50801a081ba0700143c800c2744d4002e0802ce300ea1880420811645003f6c80300d662c001408203810001c4801008025cf0103d4801ac78c58004608002930fe61c80b009c3d7d000014800c1107d4008208000c715c3c08042080138b22ef3c80180801d21002ab480240804c4b006f24809053db4c004e0802a73001518806c02a150001e08047350018fc8086084f5890000e8801c080042d02ba7080660801d41007a64852e08049df001bd8814608012b9001ef4804c0810d2700387c800e01d168001298cbc400300800c11009574800c08003557b1b34802a08069bb008308804c080151f000b40805c546a880214100001f972c6080ba19f80c003202ad28004e20e7a4000a080029301594880020800d850672dc803a0801273001e608006,
  0xb9d1800060800bcb00978c8042327c4800080975c800283b3da800383d0be800166140f40008080027705e96c807c0eab4c005c04778c0036caed4002280814083002ad0800a43f65c00780800a3d01cd048012080017f0210188014080e035000da0804208505b70000ac805e080074bc18d2080180800fd152fb3080de08038d7002154801e08028bd094cf880b0081772b000848819008000e32721a88464039cd0003608073030009a4800a0804b3b0175b08054107538007408027e30041e0808e061bfc00020800b938e94c08024023ab8002e1ec0fc00320aa2d800cc0808a77000d60800a88d154002c080249b00100c804c01a8a400420352980032080345504b374803621a7d800a20800f3100bcd4809a01a910005408138430004f880b0080015103222887568ce954002437b53c00040a6bfc0096086da810001208014,
  0x80335b00ce988186af93fc00de08009e3201f7080660d47a4003c025acc0016080010db063408014100004342d2588018d2ed6800f60809ce30021c4804c080009d08000ef12267d006e080120d186898800404620000060800955001a04802c03252400100801ec700120c801e08001a300d5c0804a08008cb28694c8226080028d0082e0806c0801e49000eb880b401f9e00096080316102e53c80b606c05803e8080044300e9888024080001f2580f0805408036ad033b8880180810e5300040880860808e1f0002ec801c1770b4024e08001df5ca788801c080155f00e5808020b773c00048083fcb50001f080480f21a00018080188f1574b080540862d8002e08020c302895c801e080103f003690802c2382e80204099fb000460201b4003c0800fa1127a1c800c0879d9b0000b480cc0802b4b001764808a08033a1001f38805c08019a3002b90804c08004a30161e881ee8cce9c009c0801a93095f9c83d6,
  0x800eef020e68800e01dd1400060846ecd0000508036084a7f70001fc8022080069d005d008038083b77f000610801c080007105452880ec08008db009680818008024dd0d198081fc080045d505578805c1b8fb0004c08007cf018348800208007cd0b1f44803a1038c000023918f4006c08039a100eecc80060622a80010080635f0054d8803012c6a8003e08026050d38c4803408004e103219c800c080025f1b19ec81c2019cc8001406e59000242add9800340ff900001434917800600800f59002c6880280c6558010a08161b300013c836a08145b700042080180801f7b09801080022a22dc002e08004190a9dd080080800e2f012ec0804c0800b2d057e888026080341300befc80d20a761a500000880640801ad520b8f082ba01c3cc03880436a400420827d97000168802011d0f80012080218500de948004020994000e08187390007a0800a0802ee705e9a4803e0895977000050806c,
  0x8007790020ac805c064c3400063e8960001e050f8c000a0842da30002d080bc13a4f800b801b978006c3c6bd0002a08004cd01e354803e08b417f000040806008000df039800803408424030000a8800208645bf000034803c198b54001234a6f8002408077cf00d37080720802bf9000cd480b2080013709a4e88044080041901f3a0818c032fa80222080458f00323c837e0817a8002e0801087004a4c806c23b3d4001a0efea000282aa830003c08002f5055ea88056081b0310010cc8018034b64000408000a723e9a480360800277409d28810e080050b0510fc8062060ec8002a08305d10002fc8028080850d000264802a095250001a0800035080026b06683d0016080025f08003a9006ff1004e080016708002f9025b85001e08001999751f880120800a13001bb4804808001a538a1bc803208005cb0055a0802a7cfba4001c0802ddf00936c80360800b47156bb881160c238401fc0b37540276,
  0x81b6dd001c40807c30247800cc082eaff0009908060091590000e0801e0b008dec80be130c38019801d808008049d588003c0800b51079bb08052080007f0a134c80aa091b68000a081c771001554801807db74001e18484800805f1f080006080b23f0002cc80c40800aa9002e148068080161b3016048156baf7e802460800a57005cec80d822bbec001008208c9000114807e0800101044430810808002bd080079d007d410036080ea2f00048c80181d312400120802a83034f80800e037d740042080326b009a60804e08033f10004ac807e0806e33010828812c08c0b000e49536180028080003d0501a8800c080013d0750c080120801c2b009f84800c08007ed00804c80600802ba9000f3c8002107ec001060ce904000e7c6d38008ea6a07c009066f9b405d631fe90000e0866f41000184801c080e969001d4c804e0809445001bc080180868b00096,
  0x508ae8001e029874000e0801cf304a8a0807c0804337002778803e0800d2d055924805408038cf045134804002559c000649c9c8006e1ec8d4003a0839ffb000048800c0338d00116645e0c011e20008800ae080038b0049bc806219368800220800529090bac801a08000a308002b30b3471006c0cd31800100800a1f0198d8808a083e6dd00060c809808001191b1e34837608030a3054b2880f0080044300502881620349bc00260808ddf000cb88024080004715b2d0803c3adbb800642919f000320800d8501cd44804008311f300006c8024a9ffa4005a2aefd001d00803079000f70801608001a301169480ce0807cd50002f880408975b80038039b9800ea08018f500331480120800745001e80809411c4480030603048003e081638b0001048004080048b005454801e725f580080c1bcc8007e0792ec011221bdd802461ac1fc00e6,
  0x800d2d006de080081d1e90003408010030078d88024053ca0006808342f70000d08006182c5c006602afb8001c08007e104380080b6080268300163c8172080814300021080200806ccb0002f08036385a3c00420801acf026780801809afd00040080242906039080200800d4f0211f082446ba25803d80a459800200803a67001b0880180801669029a88807c0aac70001e081441300039c802008c1f8d000014803408000c508001af04e51d002a0805d4f00c4388068080009702ef28807e5b01ec0036081d4af000080803606f32c005808020ed0014648276080002f0dcb18804a080bafd000e2c80420c68e000220878d190000cc800808023f3086e3c808408048790064348078045f64001c080faed0018cc80c84a413c04bc26f0a4000a04e6c0005428a388001449ea9000180812b7b000340800c0800557003ec8801e02babc006001ae6400dc0f9f24001e,
  0x80010700e364800e0784580010080b33f0004f8800c0805a5b0006908012411864016a080b56700020884fe080103f09e5248016080008305aa50800208033c103fcf4801c0abe64003c03ac8c00200817e37000acc80460801eef03855080300ef97001880803a1f00058081380813c21001df080040800577002ad8801e080039700a41c802a49bdf8001e0802983003624801807656c004e193ef000021f50ac000a8f3a7800360812e05002ba4801e02d3f00066b35bb40030080e53f00086480020803d2101fb80807608071ad017ea480240de48c00547d493c001e0983b8000c0800ac1012750801e922854002608009c700405880107bf798006208006a3322dfc8012080300d00c1c080b4080020b08003e5015519001208006ad01cba48142198570008c080477100e218809408006171ee67083e416114801da0804555008c1c8002080111527263081060803a5b0246b480a2,
  0x4a078000a2389d40020080483100085c808208004fd03390080327ddb2400ca080089b00da28844c056290041808000b3013ec08048080030502ed7080120929dc000e0265900060080132d022ab0800c08164fb000658806408000ad04f8f08008081039f000140801e0540ec009a080661d015c9080609e96700002275f6c000c3ca024000a0800f3119c320803c562788001408015f704f5408090d9e6e000046d83d80012080008908004c7042c0d404a2a78200030080009508002ef027c8100fc2932880004080006506858081daa1ad8c01c4080d74d0066048288080031d013bd4821c08f618100001c806408003c730054c807406f5fc000608001610275c0803c0800a995c8948803611a9ac000404c974008005853400184303fc004208007790fc76080820800a131bd17c805453a77400780808641000a448006080015108002a102bf9900480800c950026288042,
  0x29a0e0001e057314001c0813969000ad482400807ded001ecc82e20813537000c18801a01e914004209042e100001080121ad724004817edcc001208003b352697880120423ec00166c0468006208001e70185ec80580425c401220801a7d00229080ac0801253051108828408008c31a665080400802047002bb0806008000830ce670801204d94c016e0b3a30000e727534000a0800047039480804e0276b400440800f070017248028080009508001e70afca50002082b6f9000758803625fdcc001c08157c7002ebc80f20800925082d8081da0805563000d948084080172700bdec80c0080fb170002d482d0080cac900041c806608003df90d948803c8e66a000280802077007e3080541450f800a217b43400d219c080005408b6699000018806e082e1c500013c80b2785ad80038023048000a11ad4400660250080078080279b001068800c0800c610015c08074,
  0x142c9c0016426960006c0800517d2dcc8802008197290000b88184080136d26ca0082d008040bd0023a0808a0818bdd0001bc802cc77bcc00060808285007988800c8cb2700012080025fc083e4802204da7800240800de500c420802a080022d0231cc815e37d57000dc080263b005118804408011c30bb390801e0ba46c009c0811f8d000ddc80280801e4d00fa748144080033d004cec802c08001cda02334809608404690001008028080954b006a5080560c74ec009a080a4210005708294084079b00004881d608199550000ec80642c9b14004408006cd1f1cec801219bcc8002e01c194012608001bb0179a0805c080a3970007a8802808239c5000078800e080116300225480360802ec300e630803c5afcb8002213ce240032172270017e0801c99000aec80961923d8017a08009250474e480aa08035ef00fd40802a0804e9100469480101ce4a4012004da0c005c033dc4005a,
  0x8002b3007cd8810c2e15e0022a05cbcc004c5e242c002c0806251001394800acf7158002a2bdfc400542809bc020c0800647009cc481b4080907300267c80500d3e4c002e4c0bf0001a080101f00242c802ab0ba38006c08000a302ce708016080474b029ed4801a080307d00ce30801008033c1024a50800602fc4c005408792cd0000848008081afbf0013f4805a09d4d80016c201e40114080015b241fbc80c8080232903fcdc812a3c3cc002cc1ac1580094038100003c5af88800420800469040b0c80321ec220001008023d5000d8080a808004450056708056080af4f0005d483880276e400f610fa28001a081354d000afc8006044cc80048b90df80016dbea3c003805a8d4004608070910002d0800819be8000226b213400061c7490003808001e701f940802e08017e900099c806e0800269017b88801e,
  0x22a0a0056a0800be90115ec8018611d9c0002367d4800240223300018290e6000100d50c000540800305053658800808051f7000bd8801221046c004e1f23580054080013d9040608012100000daf54c480d2080004f080023904e689005806e14800140800347018d00803402d3480044060e90008e080010108003a903b13d02ac1fade4001e08000e308001f30dd8e100080383f0001e07b93400102351c401a4080aa1500204c84bc031fec0044cef90c003408024d900684c803609aea81000018801a080025108004d5006d9d003604e30800360806c310059bc8010075fb4000e080782501745080062d569c000429952c003808017ff00155c8012080039711d128804c082e32d00033080602a9f30001e080188500da048008082504009609d7780096083680b0000f480342bd8a4009c081b98f0000b48026080166d07e70081b40803d03000be880b0,
  0x8003ad1b176480a80800527009d14835608003730211908030080037120bf70800c0751180010c97ff8001a140cd400820800fa7005d00800e42272c0066080103900372880043e9d90006c023e98005601f59400600805419000b74833aa61b9800120803b7b008acc824e08142b1000868802408001fd08002cf039d71000ab19da400741224ec00340802dd3000abc803c020b8c003008000bf0146048044080016106dab481567387a002620803ee1000b7c800c065db400b008024f700137c800c0800061468c64801c080275f003c54800601d5080012113f94000c728e5c0008080021d1d7034800a08000891363c8801a2e6de4001e027098000a904ecc001a0801d35092930805808008271b3180807a0658e400040800257029c6480361cb31800bc186aa0001c02860802d202a56c004ecc40d8010608008a50057e480de,
  0x8005ab08b2a080360800e21002104801e019c18004c081937b000a208038c51190001e0800a390102148024080094d18487c80460800119080023b00f5a100080803c890004d0804608001cf00b424801a023ed0002ea3f7dc002008099ad00019c8028092be67000024800804d40400481038a400de080009d08000ad137e4901189d8fd8022a0809d9f00022480e8080349d00dd7c803c0800ae702286c802622c5d0004808061e1001ae0803402afd800da08000e5080014b02966d0252071f6000362ca884005e6ff348001208012c10013ec802a080010f06ef4080d801a430001a28e73c005a082168900008880220800445009504801a12b690004659070c004e0800119056da8800c0945469000030804a08035330008e480a23a7e8802da085990300003c8230bfe6cc000a0800089080009d6dc3b100304e0510001406fa48000a0804b3100036c80240803e05000594803008001391bfa748030,
  0x81040b00162c80323e771000280800cbb0a4ee0808c0428c80046080006506909c803c083ea6100009c803808003b3005a1c802a080025f008840802a08001990098b48042083e60f000098801e35012c0048106cc4003c019fdc0082080003b08002331dbaa1001e0800f59040ac480c2080067f16e6e0811e17a174021603598800240803127002a3080441550d8008476aa200036080215b006a348006072bc8002802f50800320207ec020a080aee900446080b20868c6900012c803e0e2280009c47d3c8000c08000b508001a50668f1007c72fbe800740800ed11cb5b0801808000490800061110961002e080bbcf0005648008080acf1007214808808ad8c00320800abdae764080c408001f30290b880680800337086c78800a08021490022d4804408004075965cc800a08561790000a880380e0968002808004e1a88fe8848e082171f00007480be08c056f000060806c08059890002e882ee08012cd2e7a248146,
  0x772ae000120232240010080062f07545c803010000df057d2c801429fd2c002a08000290aa800800a0b47d4004a080078d01e18880340800be101833080540800755010b1880aa17b8340078066c1400ae0a036d5000008825e0802b3301a8948028080028d01670481fea9aee0031a08114f5000164806015163c006a080ca37009498805a080052701098c8036034488002408074e7010950803008114c5003990802408025ab075858801e149dcc0038043e04001c0809199006b34801e080076d60ba48803c08111b3001d70801408060df000778800650c0d40010080074f9b391c800ead01400042080476f0182a4802a1fc7f80070080008902c6b880500800b99027818801c029bb00048080434f0003608150025800011a0804787037b84800208067bd0016d8800408000f10a8b408020b5478000a80805461004d90801608000e908b70481560592c803ae49f1dc01d4,
  0x89b6cb0000248012043d10063e52f6840046084eac3000078801e0332ac002c01df0c004e19830800845cfab00018ab7a80003c08730f3000058802408a0259000040800601d54c000c0802659000bec8042086fd370000b8800a08068c5000c54805c08016eb01becc8012220b88000a0801ead01b9fc800605c028006e0c131c00fa080022d1a2e18801208004270074c4804e1601e8001442c890004608023dd00d8cc80083a24f4002a080013d08001eb107de100ca08384650002dc809618b16001c40c8c6800300801ca30d1ed8802a0805441009f4480b808005bf003abc80500452bc002a4000002ac3ad2c0120801537001c1c801016e09c00361d8bf0003608006bb003e4c8044097e29d00001480a20c0458009435d810041a475dc401e01a304c002a08abb1100001880202033c800040801c9900462080020803059000cbc801e,
  0x8b2cc004e080077303a560800601b00c001808003c704107c801e092275500001880028bdcec001659f6b8006e467a8c00480c0ba40022103ae8001e14586c00240800175080034701077d0054080467b011fc481327c55b80008080026b037138800c0e5090005a6a71a4005837c1c4001a0801bd1055b28804608005c90389ac806603d4a0003c0803d3703220881020816f37000144823008770b30001ac80d80c96ac04c00805f6300bb448020080016700cfa48030080047f038cfc802a091130b000020801e15d094001c080045d03af5c8002320ea8001209ae5c0022080222500eb8080cc0803d1b01c51880180828def00037880480809589001de88086084afc0004080538f00f204802a284ac0009e6ec7dc0052080078b0025e0808c0806c8f020938801c080188500099081b0551fd000120812371002ed48044a608ec00180802ba9003f8c80a0,
  0x80675100d78481d20800581003e5880a80801bef0d4fe8800e0803a630004b4832225486802480442e8002a080201d022b148022a2e340001223ea7c0008028dfc0052091ecd3000048801e0806e0301401c80063e95200032164594004825ca9c001c02fd0c007a0817ef9000c80803c0800e090010188244080279d000780818808001f309bed0801608001e7068a848012052aa00008024ef0004e0bd23b500000480664cddf801303f9d380120080178d000ee8807a04ae0400420807e61007030801208006170444ec80180805da9004c4c8012080183b004bc8803c080d91b00122080360d1cb4004049ec6c001e080e9b9002fe8806605d8f4001847b05c004a0812deb0026f88010ac80480036460a4c001e084f2cb000120803c0800529015b88801e37d15401dc08002a50800313039b2503ba2f924002be06adec00520800167080079d0103e10012,
  0x80aa8d00019480287c1b8c003c08005573e83a48054080015d8fc4cc80140800685012374809607204000cc08969f7000058800a06f0b4003240e530001c28000058fab88800207ce14006c08021490013c4801e08005a70366a0803a087642d00008480480800029080025f10b33d00620821b5f0000f88112081baaf000c548632087bf0000c10a888000c0b0e60001e0802795014c2c80420770200018b73350000a113dcc005020b51c00060311b0000a08043e103411c80b6099890005e080d2f10007ec80180800c83028a1c80240bbd4c00a408002ab0360f481ba0ed6c00026058e34002e0800de7003f78801a080013901a2fc801c0a60bc002c06b764000a080028701ddc0806601a4e4000603dd8800504e20c8001c14dff000240dfe7800182031a8002a080183504e9e4805a0246300078080047f03a7a081b2,
  0x266f40024080715d001734800e036f58001e0817ca10001348004080044935f24480d40809e5100049c80040844429000084802c0800df311651c812401d9ac00545a8ba4008005dde4006a0800c410581e8803208005ab0046fc80180802db3050f74808208000430a6080805006f32002a60805d05000cbc844208002a511c3d080122bcac400140800d3d0637ac8010ada99c000e0f47c800160801cf90015cc8008080020b0149fc800c0800c254ae73c80f0080052f23d6ec800c0569a4001c080244102bf5c803003b7b4005a08001070b415080ae0aa4e40048080c03b00033c803808026ad0085ac808e09f6a8000c08018ad0010208036080472300f8dc8098521f840018080066522bb0c80120800191020c9080c621c62c0046d33f38055e03b9c402e40b272400100e4534000208003976ba610807e659c74000c0800a8b0e7784808a5456080042,
  0x30534003c2cea340030081aeab00009c801e0806065000a80800e080031d1fd924800625a04800228e154400447247b4006c0801813266d8c802a0249a0005e0801e1300bba4807e222a68003208022e1008b248250080125325a16c848806314c0006080052f003e38c0d8080b705001cb8800a2dd4ac00260800e2f55c9288052080310307aa8480fe08109e70009b880baaed73c0024101224006c0c008a1000004800a9ef1f0003c0435d80006080045510fa4c804e0810489000390805624d00c001601a56800120f5574002a08057770003c0802c3bb41800a69dcc2c01680bb7c4000c080107902a00c80d4027e2c02d0089d5890000348460082c6ed00006c80060800397004ce08002080238300270480240647b400285405ac001e0802263082b7880380807f6d0008f8801226035c002808004a30a2114807408033070079948178,
  0x808b1300fac880d20803f7901089c814c9138d400fc087b5fb00010c8358080440b02a8dc80020a4185300001080160802f83000f24800e951bf8009a50c9dc001e0800ce53e9e08805a019a04006e08011c5006e1882e2063c04005401aa44004e08019fd1eec808012363634000408511730002f48096671238001808ed0970000188018145908003803cab8007c08001bb01332080260800f4f0012348004080042705853c806013707c001e080010129dc90800c0800829011bc8801a0803d370022cc808e0207d8009e08eed4004809388c047e1220a0001211946c001808008e90020ac801403b78c004c0801e4900c8c48024a6db74007e0c0558003e08eeac006008037a9001ab483104c6d4c003256c948001c044f7000540e212800da080025708003b3007cdd00760735780032081b6a30012d480220801a051932608006,
  0x1618dc000a083408b0000a880380210b80028024dc8002a35aad400ae08003a1005538800604e534003e0805aef00d940800a08035bf000d44800604c56000240f2e38001e080554f004b24801409b28400120801003002ab0801601e90c001a080163d00bb30803a36357c004286ca48006e049664002e080085309a74080fc1e862800988af8d8005e70e96c00060808d71000d50803c040638009e829994008e0800071061380808002258000c00f0b0002b008012b9006de0801a2a5654004208123bf000158831e080531500f72480de770ad0007814b000010e08117370002d4804208000f1084da0801608002c50df3748014080aaab005dc4801c08012b50537b48002498f500034206328001e0800bcf012aa4803608017d50384c080183f62d0000c0444780024080017f00cf30801e08187c9000ec4801e,
  0x47d170000a044b44002423ccac002608001b70a277880128524c4001608018fd01c578803e08000b508001150858ad0024022e5c005adba24000040800bb7020ad8800808008bd0669c8804e0889fab0000648028080517900c6fc80620bd6880004031cb0003818988000180e5690005801b1200050080019102c60080b802793000e408022e10192d880800803749005a288730080b387005a78800e0800107083d048012187078003050ade8005202085c004208009ef38d660804278a5540062a90468001e0803979001ec48016d5c0300018080009d0800241042241007e092de2f00000c801e08236f300037880380812ab7000a28801e5fd50c0012025c480010080004906c94880e607557400100800dff04ff7480180900b400080815d2500079c801005ad8c001e080085101b510800208002950072c480ee0800acf3ed8d080c86fc620086a,
  0x29bd800300a7918004e081903d00055c801e080366d02cd5080a620211c004408020ab0b6744802408005e70050fc800608018490903e8805805590801400800ad90071f8832a32602400e408001991dc57c807c353dfc003c0800425080045d0075fd01b804b1640022080a373003798808c38d500004608041ef00057c805408083ff00a29c8026c07880003c080136d0032c8801202a3a40130080040f08008ad0040d50032c7f760004603d47c0062080062f1afb30800a08061870013ec801484559400520826a130003308062082fc4b0009c480700800029114bdc8012394158002a01c914001e0800bf50075488024080201100075080020923601000014807c080003b0800053475b9d013eb1f678044c27cac000c0080524b00a7c0801c0821ce50013f8800208001a344612c802804cbfc000e08003f100867880182a49a80076080c83f001fa4810214a94802b8080018d08004c1009b89002c,
  0x801fe7000fb480140d42240034049f8c00300865b9300012c80080804bb500755c80220801b25006ab080300802c8102607080120800083493cec802401986c00da0a5290007608003370fe0c480c6080bbed00376882040210900068cf3f200090080e1fd00308084483dd4f0000e08e1b5300004c80a008baedb00002480aa2ae44000d0080b0fb0005a0811a0d2f54001a080d6d9000548802a0a2a5df0000148004d2f48c000e0bd5c00004080281b027f18801408017cb001e7080ac0800233bf1d98806c0d8060000808000ad0590b080181e2ae0005485ae2800905dc278011808387b5000648809e0805a2f008fd4810c08009a90d853480ea08000b301e60082cc08002a10bc708805a07bd6c01000860cbf0001d4803c2115e40014196abc0126d357b8002e01c29c009008008279c4c8c802a0801609008688803c02e680013e0d2ad4000e,
  0x80038f0044b88032080011b1355b4802a3af4b00040080071f6c6b7080481dd120006224893c002e06f840005a080177b04788c800eae7cd0001062d5100014051a78002408016970208a0808a02f414004608abe570000c080660800565004ca4848608007bb002538801a08099c70002548024ca6e1c002a080041b013958804c0818e330018008018095c691000030808c10cee80210a1bfa8009008020e7009a4880940800a93029970807a25b1e401c00824781000234801e053fa00008d76bd0001608005db0c4efc8020142dec00061fb418000acfb4e40020176944003408025970047ac80300f5f1c00740836f550001ac80dc10f1c4012e08056f3005500827a082f531000084807e01b210003c0d306800c20806c8300253481e0080033d00a8ec8342d48d900054c0b2e800120340e4001c080062b00e55c800c,
  0x68c2500012080226305e434801e08010f3003750800c0802e570004f88014123350004e08002e7375c1c807808030e5072b3c80a008022670006cc8492080107300ac80800209d2a4002808055c9014574803808035d500870480a036dd1c023c081e0e90000dc807807268c008207689000260658b4004008000e304362c80480802a73001974801808011a50010448066080011b042b58817008000bf0b2be8805e08012732c546480140243dc000c064d540012043b08008807f3f8003c08264050001508056080531d0154c48018456194000420769c00260802ce900050080a008009a9d8d740802a01d34c006e0804eb5004fd0812a0800e5d074b44837a0805ced00b8d881060848773000114807e02e14000183e3070001450cbb8004611576400600801f91053d3c80ea080a57700235881a004d5d8006a0800d81003fe4805064fef40054081d8910005a48022,
  0x809aeb01025480180800e956360cc80323be37000d208015c500531481b428e00c002a0815e510000f082b421f4880088084c6930000a88176080aac500688c81f0080032b2fe5fc80de080038f01275080260555a4000408412070000548002a3fb98000a080253d008e2c815e0806d5d006a2880300824163000778804e08004fd0081c4801608024b50008408092149c6c006008006230030a480241a809c0018087ffe100001c802e0800a81343668801e0800d0f24faa4813808000e91a6a3c806c2c49e400c802cfec00f0080180700b5f4803001f2bc001e08018d7096fb8802408026ad01ae1080f00817d11000170809c041938004e527e1c014a08005d5190a9880ae059f5400643edc3c00621eb180008ea3a45400480800b6f044874801e0800acf008718815c080051189c160802408001370376388020080d3c90009888004032610006e08131530001948024043d3c008e,
  0x1b8e2401bc081fc030001e4836c080039701246c8018081806700016c800609055f3000028809a54e9dc0006080efad001ab88020605278000c0800295010760807c08f88eb000018800c0240900072049e2400540802e8505820c80022a3640005213eec4002a0800c95001fc88044080b6a50014c0800a08000e308001c1064dc500786fbcf40092026d28015a080062f0081fc823408000d308001373727d5000c0809af30074f4807a08063170176f0803a0804fff00dc8c807212cb8800ea080486d0269dc82284d1cb400e002278400280801ad7000dec80060a5bb80012085373500005480660c1188007a3b01ac00f00801727001744801209475000120322ac00d2027b38006608022ed0d5ee4806c06f49c009c0801d8704b97c8012036988002e8795dc00c0a30674001e08000b5015450802c310ac8004208220af0000dc80362578d80022,
  0x882e400e6633a1000100800581c089108078080006b08004b108aa21009607e9b400120804a230146d0807a08002a508002dd018c2d00300887cc000c08009c70441ec805808337e10005c4800c889974000e080074b029f80801c1ccb4800200c64d8001cc6cab00030044bb000aa7d5384002a0845e23000038857003f928000a1bd13402ea0809a61000500801804441000542d1d48004608007d3009da480360800301021b70801e03164400a8316f8c0012080018d05808080503b0c60001681c4140012080cb03000150803e08000650351ec8016b173980060081548d0001c8800204973c0052080042700978080205f5840002e04923c002602d148005e0814011000c848006085e76f000210801a08051f7005324801008020c300666c803008035650296dc811008081c70114a4801c080214f002a9c82726262a0013608009f75a48248038,
  0x860c55000288801a1a782c000a0800c5b72df80802a0ed834004e0800fa30042908062080baa1000934813c0a8ec4008c0800061080036d02546d0004082237f000324802c080015d01415c80340801b91129804804a52bb20005a09c0bc00222305f8003e080926b0002cc800401e69c006618ba78001e2c72ac003e08015290057a0805808035990011d08072100003d164a3c815808029830289b483540800b1100a0b481ce0802c39004e0880a20800287007514800a911d000090308ee000480649b0008a04d28c00780807a690089c4800278a2080064100000b2f9b8080480800425005b50817a0802e2d02c04c803208073e50059d8801c0836e2d000420803c03e8f8000208036bb00053c802a02357000600807fed000dd0802e10aed400300606cc000c24120c001e2e44c0002408079d5002c88805a08783402ba216cb0031207307c0118,
  0x14926c0034680ed4001208031c7092ca0803ed8b4f4001608003d106e688800876752800120812dbb00313c8066be8f98002209849c0012921810009c0808ef70005b88042080009d1396148030119274003e57d2b801328bcbbc001610c69806660800827a76fac81ec080553d002394806208001af05000080163d47540042046710002c080006508001753eab39001c08000b50b7fc0802c080c51d0080d8806c0801a69022490806a0800623020a3c8006080031d08004cd004771002c08073c9008fd880247d26f000960808bd901330c803c1ab73c0036a7f60000061be1c4001e0840e91000058805a0810b89000cec804e0800a210018988024080074f2aff20801808017a500bdd0804e02402c00220801367152cd0802465416800ae3ae354024e084b9430002b0830a080a7b9001c7482365d19f000540949d8002408121d50001a080480800119080011b0187910004,
  0x800ceb087648800c0814e5d0002d0802c18165800c4110c1000360800f4d00f5948006093558000e09ec24000a080092b00c6d8804a0259dc004608034810793c880ec083adb70002b083e2080795d000a5c800c08003b938edac800e02dad800043a63500054025ae8008408001fd05dcc08056080096b0b57d4800408004eb0842dc80240800f071415f4801e08108df004e4880120802d1d000ef480540801f97023b8c80020800f43012568805408066d10008b0800a0800a6700bea4802c0801e070047d480244e973c00228decb8001e08013f9008424805007bdc400609e9e6c009a0616f8002a0841c8100015c806e027dd804c22b43cc046803184400340800ed554a8548026085da8b00005080480e4c80003008593c90000a0802a0801e01011aec800a0801c190069a8804208000fb2369ac804853730c0012080082996f1808024218898000668fd6c0080,
  0x100004f06c27c80560800f4d08de7881c00385f800e60805dad0012c4804605ac00004a09913c00b25c15e80080a5f6c8026808002bd126a0881fa6611240076022878000e14c4ec005298c418002601f934001e0684b000120800dbd007e04808a0810ab9001268802218636c004e184818004e08026c3045a2c8074649f64003a0803275000600801a0800eb900da8c8090081c5c02443a170c000c08041cb000774802c08002510b7e2480220ca230002a08002ddb5a73c80ce4b6680003608004930183c4803a08002e38e30e080de080fe4d0000e480900571ec04140a048cb00000c80a8180000bc6ba9c80020805a13016858804808007450023a8800608014b1092b1c8034bafb0400440c50bc0022080127d018a088074080010123f4b0822801afc00042083ef810001e480064e3490007e0841d3700044c822803a8ac002e,
  0xf82dc001e721d48001608011151ed614851613f4d0004a0803f67015b0c803609823000060800a3d014f9c80540807ea70002d48006080009d018a908010026fd00056080156710ac5c800a0800eb900b4f0800208006a101f444804c080915100051c802a0807861000b4080d21151ac00540811d4d0002dc80863c9118000c0801349013330802a0804b430125b48012266128008a01a524007c080023b09c24c80141ec3ac010008012b9025e2480a23ace60003e08682c900007c8292080006d08000bf22a4c10062080821501172c804608004090de6f0826c1c24b800ba02b43c0028088de6b000024801a08002091729608054080052f3a506880060aeb3c000a233fe8001404cc7000b8080078d02064080ce01fcfc0118080e42b004614807208002ef1119908014080fe570006f8802201db44001e1bd54800060f55ec000809a8040064032ff400c0,
  0x3d6200018457290000c0800ae5001638801e5be174000608000e906b670804e080f2ed0018fc80067f678800300800a9f007248801e2bc6d400306bb584001e28ce9000620814b010003dc820408030fb02f05c81a2207360000c2dbad800260801a9300d2d480ac0801a0300207c8044080cd250050ec80280285e400ba0800d8143fb18800246ffdc002805391c006608fe4eb00001880de08052eb02462480ba749d4800501c635801240800251041ca080381766b00028100001308000a38be8a100b00801981000b8081da048bb40016082993b000960806605c61c000c08022bd026004802608016690b7970801008c709d00003080020d16b40126080090701c000801054006000ea176c1c014a080042719ee8880da08033fd00274482da217d10001a09073400061e16f0007603b3040032019e80004c080025f0285a88002,
  0x7bf0000609fd440002c08003c7025d38801008000d30351d880720287340072083a0000180a1d9000c80ca340007e0a71ec044402b3f4021408699cb000084805c5d973c00220800971075a98803202bc0c00240800425009884802e0800a5702e950800269ea1c002e0800c250023d0802a12339c00a413e9f4002e08020890043f88162080033b16437c807e0807f87005c58805408002e73179d08006091cbc001e18cd38001e0e309400500802e5b03230c8004a8aadc004e06c2e80002087b4db00005c80600802291007ea4802243d1000024080007f08000a3040c690026080188500131c800608011d13b8f6081e01062a0018c08037c9013088812c080412100343080c60800ffb2fd044812408142b10000b4816a08012b91dbbe8821c9f505000d00800397014af08044644b58003c080006d3400108006527f3c00128d53800010,
  0x8e4bd400a20800b8d172c088044080025984c4008016740f7c00ea04e60000e0080a0990005c08090080b8070012e080100801945200700801a11ff3c00e40800035080010d046e8d006002c05400060804d95000e48804610977c01260314a002760f01740180081857d0009e4811a07a7c0002c08073ab0032f880060502f4001c0800a6701425c800802cbdc00520e6490000808018eb1879a08004b37dc8006c0800067045300818e080664d000bcc81a209c42000180a4e500032080015d04d6e4800c095774005a7ceec0005423d7d80096080083f025894801e02f89000a21045dc039649aa40009ccfeb18002837852800085385e800662caa3c003c0800ed10c5e1c801c08046130019a48014081dd1300073c801c57e16c000c08002cf1b0414806208001fd0a96f08040080035908bd10801e0ab06d900000c805a,
  0x8004550037e0801e087e17500006c80320b1740003403cd98001e08005bf007cec804809da7c00f8afb11c0018080119b0af28c837e0805623000a70805e01d5bc0012080025908002870136510048d8690000d40804165000658818c0904c000161288140030081ea63000bf4802a073920001a08001b100e6d4808e08001bb0dd8b080cc08001df080030500ffa9008a0805a2f007f5c812208005bf01ace0813e08013d5141d4c803408002bd92b2848014081ae8d00014c80100805dc7000a74806ec0614800340800017080047f19a91100b40800db70ba2e880483507d8003c080022d01a340800c1859280032080587300f544805a2f3e9000101266f0005c080056507bba8806a08006f100374480060605e8003c0808eb1001620808c08072550018c883e4db5600000a08053fb010194802a0817cb7000f1880e408000bf87e790803208022b70a2904802208038c5001bd8804401a9600034084bcef0001988036,
  0x80009705ac2c802e080043f14f2b08068147020013c081337900337884b608004c1057b048008c54db402aa01f278001e080c9170002ac802c8fa664000c0801ad50187cc80468840a000b608008830114dc802a08011a71ce860803c0a25d8005408015371376c0802a127a3c0046080913d000960804eb9ea1c00ae0da418002644bc0400220800c0b009bb8801408020c5007330801e24dfb4001e280058001c08001e70145808006080092b01698c8038037f9c009a084f45100039080843eaeb800140800d690128e081bc0832a95000188851c0800dd500107080a60800a579b6364802a08012374717b0806e0930fdf0000148004080215b07779c808c48d9f400221b3330001e08087cb00564c80180819655000a4480120803e77009d80804401d2a80090cf0178001608001e700840c804e0d1cd0002a0803b7b00db0c800e080296f037de0804623bbb4005a,
  0x801f51011ab48054080b27b0024b4806e0801ce100087881c017a04800140800623015fe0800a08010c1238764800c080afcf00678c8056080e3690058d88066080003b080006b0449e500480a3d840280171684007a0801bbf000b78801c080038b4a5a4080420800a7b0656dc8042100001f29dac8804401b6d0000c080109d094948802208004630065dc800c088865b0000b480cc025764001208005cb1515008026607a0c002a0800133051ce08012086e0fb00008c84f003978c00ce080082301cfc081064e66fc00960fc018000c08000ad0147f0800e167e24001804d984005a14b39000669ea94c0072098b40005409ee06b000008803a6fa5540102064620001a081016b00275c80969053c00004c89508003e03ca6400123dbd58000c4da580003c08e8f970000288016080cc23000414802a341748002c0806f4d0021d0806425e558000e,
  0x8025cd0722ac803010abbc0054082a7250003cc801a38d088004847d1e8013812f0c80054043f900034049728004a08791c90000d4800a0504c000140abff800780acb380030087173b00009880940800335322da0803203beac0106080078d37371080b00802b7b001cd08054034618006c5465f0001808033d3001de080ae08023ad0015ac80c001aaa4005a04a51001080800269009400819e202eec0004080184300f51c808c0483c4003001ec44009a0801c99072b7080600c003000360218ac007e080045d03b9e880360800fd300453c806805d844003608088d30014c0801e0800a7f0200b4801608000df0f24788006983c94009608002ab00f5a0800c08008ef011ec8800601986c00860fec3000c413c1b800420800c83004adc8392316e40000601c654000408071cb01a2ec805a0800de51d23088096,
  0x800af106bef8800c135720005a08044c9001d64806c08175e500026484580e1a04003a8ccc700530029d1000760a8962700000c80660800a310530e8803c080017f00ee208002080d9b50003dc804e0800125031c40800a082a28f00012c800230c7d800160525b4001408001eb5f01ec800429799c002c080528101283c801c08007133805a4808a08016b500640880724c63bc000208220610012408024080055d00773880221351a400120800c5f0b0cd080120805471002274801808133c00c60816c4f000330802001f37000280810e8f00126080062b184400a8080045d00957c803c080228507101c802ca51cc400d88a4a5c0304baf1bc0096021ed0000202fe3c00060800061530a8080061a243c00280806e170006e4809605fcb8017a080052957bcf4849e16711800180803071010cf8800e0815d1b0032cc8016c6a470003208136db000134801c,
  0x1591d8011e487d0400aa08099950001e8807c1803f0000c6b1e2800c2200fd4002a3cb86000ca0800cc7003144806e0c835002a65954d4003c036ca4003408003e500566480560801dc504f838801615192c00fc080023908003b3006535020008008410058b480f00812ec500012480102489ac005a08012b50ee5c0808008064f9000440802e08000c10243b48018019b0c009299c130005e08168e3000444800608011c536dbd8800608008ef003e94802a38ba88001208000c72b5b4c80120800737002460807a0c487405f205d1680020bf95a80018080018d05837880403ab70800080800869157a48802a0197a4002e0be338001404d870008208042070337ec800625446000240806fb5004b78806608005f3002b2c802405f9dc00320802287001120803c08004815b22a8800a0675cc005c0205e4003a08023c90343088018,
  0xeef5401d208a0d410000a880120b07cc0014028e1c000a080028100d7b8802626c35c00960803df3004c4080de08009d90328f483fa08047bf0222908110024d70007642b094006202114000066c9f14003a080011502d6c0800c08015bb0010c880120800b2d002514801a03ae500016be65cc004a0801d9900a9d08058080055700ca20803057a080001202c60400141a57cc000408382eb000354805c075d84016cdb75e400062036d0003c0801afb00e2c882607a1d28059204758c001a9965000030080b23f0001a080840803a79000db88024080090720e450814201f224001a0801db70043e88034080668b004650801e08000ad08000d3036a75006c02a8040014087a06b00004c800a0ca3200048133350003c01cdb8003e6857b4006c033284007c16656c0006080076100258080aa63487c002a,
  0x4f20b4000e701ad0004e7839bc002a05812001b6080d4e1000c9480dc2876340002080586d01dc0880640800fad001e3080a808003130090608018082bda7000750804e08011ab095694808aa55dc000f8080283f01e590807e17af04002208008c36f0c908038080006708000b5107ea1001029f400008408003c702b9388024080963d001a708074080041905e5f88076080425b001104809c081cf690002c48068081d6bf00049481aa086c9c50000808010072660002608a175f00001c805a0804eaf0045a0804c430c9800486aadd8009e03854c00340ce694038c239adc001008004fd02b89c800e03a4c000520800e1700300c8048080189b00135c803008ac10b00003c800808030290028248064083c03d000114809802c0ec00d0082f90300051c813808226c00085a7d540066080013718459880040807a11001170801a05637400040800259036cfc808c020dbc0090,
  0x7a0a80022902a3c0006080018508001cf043c39000c3434a00020ab53e0009a8095ec000c080089f33adc4805008f50c008ec99138002608135cd000eec8072080b4350001888022080a9fd001e2480180936cc00247ec6540038080f0d300014c80ba08000e30c9ba8805e03db3c000e7d0c90002e080024b080028701d245004208010c90536108068080c01900178084b008046e5014ea083e4080059f60759880280c59b8002008255f10008c8801e06f65c003a174be8003063a068001e080033d4f9adc801e08061ff002ac080de080004935ac3c8026080571f001ac88072c8153c009cb1bf9c002e01dac0000811bf90004602be54001210fe0000506b6660003a080018d835d348072080128f000cd8801e080025901e42c8102a8eaa80086080120d0026cc8120084e23f00004c815c426f9401ba080010d014610810a13c7e40028,
  0xc0cb54003601b7780028080797300091880240801fe7019170800608016b5001cd4805a0802225006810814a22ee9404620802b6902a9d8805608a7c39000044802808010871360ec8092096548007e0802e1f0099348004265a0400c6080071306cdc8802a0659ac00360807a270002e8802c9ff77000242f40e800042e8c00005c080095f8d3068804e02fa34000608003fb7e88a08028083bb7b00063080420800373036e1c801e080a65d00ce1080383869e00058080111506705080e008062ff002ef0804e7c937c003c0800a7bd45684822e0ff2c0000a0803aa500219c80420800239014088801805050800244c8e1004b80800259ae3dc08058dab470024e0922ac008a080187f003a60804c08005170050e8800e03815c00047f356c000608000c503fc18805408c5a370000308038080c941007780802808016cf0713d0800608027b90240e4804e77fa180080,
  0x2c24001983a19b000963bf504002e080188f003fa8803c019e900236080a85f000bcc817410888400e808005ad0ed8f48086061fa0008845ea30014408014e732194880c00800167373458805408013d900cf608074080050301295880300805347006aa8800408203e7000150803e08e17750000448004080040f0531848014080051b03566c801e0808207000838802808037ab01b2e880320a876c006608204d9000118825c0804067005c70810408001a307c958804e037354001c080012508ddec80a80fe3dc00b4021eac04340800a31005d1480040800fb30020348002080260f005348806c0800823003eb0807e08001af080078b00aad5003a080042d00cea0800608061b500e78480aa2d38800070080160f006ea08008057ef00016080df13000ec480205f723c004c080049d03420c803c080097183a95480962c3e98005403b04000b008007f7036fa08022080384100141c81880810a11000574812c,
  0x128e28000409d2f000064633a400a408000970478948022080074b05eed8802c0c6a00000a0838ec700009c803008000112209d4808014c53c0054080357b0013b4803a080017f3a8090802a2fa30c00300800d850015cc802c175eec000a95de7000186704a0002a212c1c004a080363b059ff880047823d000360801e0b00bcdc80301d1654003002073c0032044c20001608089ff00c7ec804e3809880174080b56f002df0873a08005e70e7d248016082354500039080200800c0b001ab080464bcb04001208006a30073e080020c0bdc300000480060800af30cd8708016080884300b06480127530000014093565b000028800a0aac94002a0817ca10004508002080ed4100112c807c9ae3b400060800bb9094e78800e15af9c007c237174001a94936000d206b62c001e2d07c00034080015b7dfe38803e09e08c004e,
  0x8009ef001bf0800608006a30106ec80024800002bf4aa0c07608022e50017948014081bb690013dc802801a6f401ce0800fb5582f00804a07288c03e80803c970351cc801e08002e761bba0805403a668000202141c008408004c1008464805208ac3f100001880081ba5e8001e1236c40084c8ce840004088021f00006c8042035d4800740e4340003c081982b000118808a080059f007ba4807028d5d4002a09eb800012080240501db8c8008080325902230c804202bcd80030080050b0044a8803c1b2090005208054d100231c8044467eb400300806ebd01a82480c00801da507c6f4802803b10c009e14d2780090080af4f0002c88024afbe5003b4080312d003c68855e080015b08009f700a4a50076abd92000620262fc0016cd5ff0001208015430011ac8096195ea0000e08018f5021efc801608008ef030e288006064b54003002994c007a,
  0x3af910009403691800120807f4b0008ac804e1357f800060801e2b00611480a80bea7c0024080163d00240c800c08013f90017ac8018065eec005acc9f7803b608020fb083f7484720809343005178800860e0c8000a080286705f604802a08002ab04dd6080501e5440001c080064d0806888008af7f1800282fea88001e17e53c00de08148f30000f0805c070fb800d0762d9800267322440036372fe0004e437fec000c63767c002a08268c100024880100801357000bb8803e4d6eac00ac488ff4002608037070004a880060808365000a6c80606447ac015c0802ee702cf5c841208007610023108050029930009416885800320805a2901ce64803008098b9001234801e9b0bb8006408000d3080028704c4a10018751a1000149b8be80042080188f0eaac482da0803f6500069080140800e17005ca8802a0604f40082,
  0x8c87c00226080035f02e0bc801e0804625017f28801408001af02ddd0800c080025f00b338803a2492dc007208003a907d3a0807a080b6590019f48012040d68000a1a1cb4001208518cf0000f0800c5ff26800300800815008958801850f62800261ce4dc000c0802f0902ec04803c166d3c008a43769801360923839000024811608022db018a6080ee1d89bc01ee0800c5f0a3978818609129c700003480160800d3f005970801e2d9b0400a8080219700df74814c081737100091c823408005e73485cc80220244e00006081e21b0009b4806e08034d30008a880041d7990003e03964c001c13e324006608003d7104790801e01c7ac00149211940054080ebb70010fc8006080891100f658800a080004f640b6c80320802ec303b1e080ee0807897002cf480200554d400b40827571000b748004c5acb40014032644001608000710861008044232ce80024,
  0x5bd56c00b42119dc00e42c242402f412260c00400805d0b00e7fc801a0807a2d0141708028080195b0069c0804a1a18bc00060801f51005620800a1758b400420802d6500385880141f11e000f408052bb0303a8805c198ac0000a080263b053fac802a0801669001ed8809808002e3034b08801007ad7800b60802285031e8c80280a3074001e0924300012285ec4003008087b30024848018080440b00ff6c80b42237dc00300800191017cdc802ab910c0005a08003ad02567480d20805261000c4883200802bf9003c3880c4085fc11000060800c08002230800313008a4901a42f9f400018080d23b00075080080800829017f0080280807dbd00021080440967267000028805202cba4009c0800c07002994801e5be63000840802acd08e2d880260801a230012bc80240834eb5000364826a08053ef0323e080de90cadc0046d73cb8003c0801ff3003f60806807a3b00168,
  0x812d55004400845a0800e8f38f10c804e08990350000f08072025f740006081d351000b40800e4f28cc002e08001fd0d2e8880200e1bd800fc080cac9006cb080d81b21a0008e2a843c000c1b981c001a083972d0000c88034080096b62f790802038f7b00130080004308000fb1285b100180222c00012080011b015aa4802608016250155308028049800005074ee2000e808bfb0009608001cd04499480b6080259d00dd98846608925c008c0808af10007cc801608001851898b8800c0f0510001a24442c00420815f35001c88805e084aacb0001bc81d00800377082a6c8048142d6c004e08016f9003410803a01b33c002c08006d3754f4c805a09b73bb000010803008040b7009890805808000e56ae00080980b9530006a0802bf3081fcc800c38b4040008123c44006409814110000248036080103d117c60800c064ae8004e080094305fc6480a20800c4100658884a6,
  0x9a14b400240800dff00792c80320a3250000c839548000c0844e750000e080103aea80001e68b6a4004e080023b144018801a0800b23235c3c8058085ee7700005480268b9e58004e02effc0172080105100e4d880d27e3654008c080703901ad4481ae08051df036120816251689400780804a8f0242948014d4f99c00847f0f6401000362f4002a08017d5031b488020173ac80012080044f013c6c807e08052430038a880040ae6c0001e086d2230000248026080cd930001b8806602050c004e08264230002308018031b20001e220d3c00c6080118d007348802e1c0a4c003839e59c006003433c00a80802b3300103c800c08075070003d4801c01ff8c0054080025104de8c8062080070917c140805a026f8400402a660c0026080003b080043f160fc100ca08128cb000204800e03e6300054ca1b18022e18473c00c6,
  0x80099b0cd7e0801815053000240cc1b8009c021d10009a020e74000208084af005578801808000290800611065919000a084999f00015c8054080c18b0011f48024080ea89001e9c8008080039719171c800c08000830608fc800a01b8b8002623cbe400de080031d00620080580800815071b5080bc15263803a6078b1c00b40801df9003e7c800e081fc970000988010080067901ad18801414a4c0005851def0002608069430044d4801c4add5c002002ab84007c080e45300212480ba0800071021660804e08008c34361ac800e08001850662a88060082ad490002788090083f1f7000038804c902670003e080146b044ffc801e080155f03fea8804603c654023a08054a900ccd8800804a8280006080dee300298c80d20802441004aa880420525bc004e0801f1b027ef883580806fbf008ad881d02558d8000a086524b000054802c02fbcc000c082e5b50004b480060804df90003e8805e,
  0x80101f0a3314800c2230440048080021d00f60c801a28766800100800029151ab88102b7f144005608a6d09000038805a030b5c002208205930004e0800808001f31bc650812a0800d2d00296480e602f51002f497284800ba0704cc00360800dcd047a888064634c20003030b34000bc0471580016020e8c005a0401580116070634004808001bb12094c8010080586f000fe4805408089fb00066c80140806e7500149c801081fe1c00140806e3b0007dc80404f63bc00c00800419026ed4804204cef0003008000b307ffb0800203c1f400660800fb3038ec0804e0800fb526d004812a060a50041a081028f000cb48246350f7000020900f7900004480d001e834001e0800ad9020df0802c887d28003608036bb00bf74802a28000058a8108802208003d70098f4801a19ee20002a08e9d0d00002c80ba08004cf003bf880360800d870015748006,
  0x80094d0046e88054080025100ab7080d609b5bc0096080046301da18801420a95000a208032770084a4800408001a30800277052add000e7e2588006a739374000c080789500477c80180810ec1002004809e08f9a25000010805810a5e000b609092f70000448096047b18004208023f905c7ac807008fb72900003c826a080017f0632d0840a348c64003a080008b08004cf03d519002c0238d00024033ba800040801a5102e1a080500218800024080786d001798800c0802e3f0066a0801608000e50307bc80060800b890a2dc880b441d48000ae08005090033b48018019d4c001a04dfc00090080204701db60815024fd000010062160003611affc0008032e3c00522f34c0007e0ad5d402d208001b1150e2080be0ea8ac008008003050f49fc801cadd54c02a04038b4008a0800eed00b6e8800e092f4b1000034802a24da480024080011b04286080ee,
  0x3b5b8004c054960013201bbf40134080266502646480dc439e0c0048aa2e3c000853970400160a0b30000e0963bc0082105750007808003e503294080062e245c00bc08036f700493c801e0805bd501f580803008068570082a080520373140078080079f00575481ac080069d0127b480fa080067900ce4081d014746001440ba3e80060080348b0165c8800a08059ff0117e4800608046d30331f880b4080055182b09080183f66600018547470001e085c06500006c800e08046cf003148827c8983a0008e08000f101cc8c8032080081500992080040a2168003208a900f0000a4806a09e160008a2355e400360800f7f002160800808003fb005b908022080f48500015c801a08003d107a91881a208032a700879c822220d810032008035ef05bd908004081b15b0009a88018080175d000c788026080a67300d73c804e080269f0d9c70801801c5400084,
  0x80c4010006f0835c049b28048c0bb2e0002a080016f4c697c800408005ab04050c80240a76ac001467a5fc0064080eb63000384800c0839f130005ac80260800e2f0384c88004080004308001bb4d78a10018080f8050002108036081cf4b001704803e01b9e8002e08026dd0ae9fc802a0806b89018a688030080d3550008e880780800067080023308a6d90018080040724b5c8802408005fb004a1080300811d0d00201080b008000251021f080306e00b0002a08000e9069be48054080079d06fd0480dc080208915abb48066022bf0001e08000a701a7fc803608743690000d8802408000ef080010f15504100720280ec0176080071302a7f081180831e530000c0821e08ce7550000148016049d8800500800b11044fc8801614b31400180f23340006adc6d00008045a400030971120007674dabc001a0800d8700b9c0800402cc2800240800b935a79b080540f42a8011408038d5001b60810a38291c002a,
  0x83b178031c10a070019408062e9016b8880120865aa10000dc80041fd184000608004e1069a508078080691700ac8080e409f29790000188002080018d00c3dc801e080328d03bd08805808003fd01cd88802a08021e50006cc800c08035d5055e0c801a092bd8002202cf64004e08006410037c8804a0f6cec001e0801c5500a778800a080afb70001d4808c08040a9003e0c801c08018d70e669480c603a36800180b6e3803382365780072080e68d000d3c81fc0823d0d0000b480fe082dc010001f0815c0818235001fd880060805df101097c801002d93c004e10000470485108008080d855007a8080521039ec009e080026b0091a080fc08196970001e880c0a66e380040081d56300055880183cf0d8003c45f0000014a998280012080408702b1248016513e28004e02ec5c002a081e7af000198802a0371dc005608bcc77000028802208034910268748036485fb8009c,
  0x3627c0044087479500014c80520843d570003c0800e90d0dc000a435db000063441e4001e080022d05692880120803dc005001b68c000408001df3213fc80140809539007b1c805208008c303d9b0808029ae90001204abb40214080191b1bf834825808d6fc00b4080065b678744800208318e5000688801803ec480010071c58001a0b95b400040800b2904cdac80683c70c405f20800455634818800808006a1cf48988006212e7c000408040210022a4801e0801093004758801a027bec001c0a6977700000c80aa080c00500086880e207bedc0050024224005a0819b6b0002508048080006d0283c080760a3539900000c800e08cc55700006881480801c3d002f5881200800b039c00d88006080143b39609c80743ecd44001808003f100a3e4802e50d7c8008408295f1000ba0802a21927c001e08001eb040e30808a294ffc00b60801d7d01999080e4,
  0x3e9104001803ce540034080715900065481080804fb700375c80560800aa9009358803603f0dc0006127af000280800f310826e0800c082d8d70001988024025ec000e608034570550e487f20800a5702d6d0817861f4a0001e08002ef6ca8e4801a080041b0ba2f080180802f6f000f8080061e079c002e08064c9000258800c08000c1d7880080301d6be00020080030100e0e080521651ec000608002870800529008bb10008731ba00070080010d01af40800e0807dbd00028c80a6065fb8000e0c4bff700000480a00801c27001bb480ea08002ab005bf8802015d53800284bddb80002cccbd4001c080483d03cfb4805487d73400563e2a38010808017d508cee88654080e695000a70806408002e3080033d0094f90006080a3730078b480080ea154005a08000ef030128801608009f701a8ec8048080649f00054c80800805455001c3481840cd6d4001413f1fc00520830a0d000618801e,
  0x505cc0540043e6400400815d9300207c8026080004f080006b054e99000a02556c002a08000b34416c080240800185040d88803c05a300001e13269c00380bb5c400e499da9c009c0be2747000004809c083c68900067480120fa918003a08271c002a1d83b0004404b988000c161590001e0a59ac0052175b3000360802429000984803e0801f3902a238803408e7aa500006080240800833002ad8809647be9c002a31ee580078080003b54049880260231640040080080f069e7c80a8b315dc00a20803445044f588186080018508001a307e1750014081c853000094875008045af00153480060802027043cd8806c08004a3270b908052080432500198c803612978000062dd7dc002a02f8e0003c08178250001388008080047f018218801ec2c734000c0e7e54000c08007550079e48022893b3800140800bfb0352c080160802ccb0210fc802c,
  0x6dcd20001c080177b00334880de561b4c00ce0800f4701801082920800265058ecc806608001cd0ba720804e4a139c0014080b58d0001b48006a16fb000120801e710030ec800608004c70042a0804690f33c000c08028df001cd48012867b88003602793c00ec08001391f8044802208156fb000f3080128e128c00360800a674d5140800e414d4c0036080041b012bf880f604a69c011a03e5580004080032b0061b080080800035a3f300805a0802b69002374801c5e770c001e0801f0f004d5880ae085484b0001bc80180a34ac00e6b25680029e081e55700045c803e0803cbf0004d8800a08107e700021c808409a1ec300000c803e080016f0911b0800617f494003a08665e1000030803609d1df100000c800c03966c001e0328b0001204d58c0030080095f0ce61c80080c677c500000480280802b3d007d9480480b610c014c2b045400ee0806c290026e8804a,
  0x800ae72ba0a080560819a3b00026c80a817f464002838154c003206b650002a62f00c007002b7ac00080835a010001f480160801247011640801e1d817c0078667ecc013e14809800127fc1c400384ee2fc00060852f310002a880700809e5f009eb88048028008000e744b6c005e2aeaf000f20bac6401800802cff00e2948340020ae4047657d360000a08006df02cfac800c080023b07680c802408000d308000f106d77d000208014d5025178801c08000fb01aa90803c08003f1018858802a0803e8700054c803e08019b5064288802208018f500e1cc807a081d143001bd0801c0a04b80002584224001e08a958000c08000d332b82080282b4c7000480800f4f2e88408074113e880022082396b00006c801419b6d4002e08809230000f08104251f9800220800151cc1d4c804e0803ec5036eb8807a5fe1bc013e080064d00230883cc,
  0xa10d3d000014804808491c010c0803c5b0005648048b15244000c0800b4702e5fc80420ab1f801341809d00052332304002608005ad1f6ac08040080036d0063c0801e0800d8700906c80020800647002980816e9e56c401b008c041b00005c80100809e6f0011f4805408000a30277448092a6ef6801a454359002b6080024101527c801401aa9400e823961c00085f3dc4002e08007452898c0801a0802b4b000e448042d4d2a80054080815900086081a408002a1019e68800408052ab000b70801808046a9044ee08024059b98000605895c0006080009d02c100801e080007f06a914801803cb640054b5ad5400e059aa040046080463300a92080081dc3b001a80c2940000e08007cd0062548052038b80006838fb7001ae9ecb14036e08006ad077d888016094590700000c800e080098f6061d0809c0800eef0778e88060bfb508016c,
  0x8006df033d4881b408001c9098910804a0804d1b029da48046080c065000390801a080183b00f55c813c0551c4022a3718d0003623dc44004208013ff0269c0801801fe7000647aa618001e0b0ebc006e5c491001a20846b6b0003fc8032062e580036039fdc003a080092bd35ca8801e07de44006608169ff000c6080267e157c001c0800b931339a48026ad2f30010008100490001b081d408017b305491881820ec10400c008085a3004e5c833408013bb15ef648050659e9c00160831a810001508050080026b0cd4f0804808759d9000040804c08002a1c9fa6880360800959306f0c800e02c720000c19b0b8003a1f10f400a208018e5129b70804e02199c00ce0800133cfb668810208127d3000e2c801608053630060788012082356f000d148008782e0400b408014a1008e6c8048081d8eb00073c8016b552d00012048a74001e0800239074fd08062,
  0x8006d92426688004a2276000d808002e3008d30814a0802eb1002b8c84fe080a600062148b7400040cd8cc005035227400ba03368000b808005ad0098708008085ebd9000100807608076b700ea24800821d594000abc0c70001a793d140006080008908000bf0497f1002a02a34c000a080f911002ce8803e0db1fc00d60800bcf0025208072371d3c0002730df8004e08000f1080025f01bc65005a325228000a0800347146484807802d2f400d406988c003060831401e612cdd000c008015bb004e7080344320a8005a0801c45033444801208000b5080050b0365110032083145f0000dc803a0801f490195d8803c080fd6f001800814c080aac50033b8801c1496d000860812c1f001ae4802e49c81800180801d7b009378803e090fa4002e6b3dc000f2080277700250c80ee30ed00008c080ae6b00020880f408003cb0d2c0082120813c5d00259c8012,
  0x535ef8005a1a2da40028082868700021c8012080024b044100803e5a7f1c00400801d1b000a4480180805d4f001d9480ba08006070146a0804a0a3b2c001e1ac71000460802a970084fc8054164d840048080107303aa1c800e4b9ef0000a04b9540020961e8c001e080007103a6608052086ebc1000054802a6a2be801b80c2b48015c027200034ec9a68403181aa25c0016706c38009c08040bd03f1508018080065b022020803018894000f20ac5d40084081c277000ebc8006085426b0002a8800c08036bb002cf0802a0806917019e44802e08011e7004380800c09c7477000018801408001cf00d4c0800a0250d400060800151066ae080f008001a5080f408002080a5a700017c800a0806c3100e4488012058af4009c080025700a0d480c608004450f93c0802408000f138eff8802a08003d1016a948018a2570c00a80988d6700000c8006098068f0000188038,
  0x9b30b00034083dd8000c0800527023c708078b660a0019a04c30401fc08001d3133ecc802a3905a0000c0803c43003768803208083e9007a14800a080582b00057080186227a0000203212c001201bfb800789d182801380800f5b03aa4881f266806c029a0800611015440800a0b99dc000608044fb00ee20809013140001200801e491479c080080809d310096508012080018d018e4480ac080271702664c801201e03000540801c4f063d38806622745400440c78b3b00000480160908b5d00001880121b855c00568c74a8005a08c7a5d00005c823e08035410049c880085a6d880004080ca090056108008083cfc500004080120b5874003a8dab18001a08020ab011a1480760803f910089e8804e0800dfd2102dc800eb541b000360800bb900419c8046284dd80174080001d2c835083c20abdb40280080b7c1002874805c03b38c0006,
  0x5f830008208003f12254bc8006491940009c03ef88004a08008833ad924801608012fd000ca880120f58a400060802b55000cd882d60800bdd0035ac81ce02bad001ec0815dd9000468800808005d50060088030c82648000c0803347000a30801602da5c0008080c7bd001bec8012023b90004e59585c0016080afd50014288170d6d63801e4156ea0002004e5e0000608001eb08a73c800c0885a7d0000f480701962b40056080051b1f6210805808001df5cd600800e54bbc40024cfd61c00100800e1d002d54800e0800dfd0311608060c2f7a0008808002390cd7d0800ed414c4012c0808a4900d63c804e08003d1009680825603726c02a608009f505257880200772b80004080276b002c40802c1a2cd8001610683c0014087231f0000648066aa838800160803ba70255fc805a3293b8001a080023b068f74800402e2b4000e,
  0x8008533ea408802408021dd0010e080c20800827693334801008d691500003c803090fc3c00200843dc0046080006d03c4b08048048fc00038307ed000cc080bbc90001e881fc0468c0003e0b86ad3000004808428b7e40060081943b0000dc80700800c77009654805a08049d303a6988012ba615c02d8080157d00317c8096028738021c0e9ef000a00952e1b000030800e080a3b7003b14808219d1300008080ba7d0008c08004021e280006080249b0a8e94800808444d70002d4803408006855cb05c80303ca4f40018082487b00096c8048080401b000c84800608027c5005a78801e0806b2700b1e480e60810b5b003980807608004eb00cb94812208024bb000d10803408001df391098801e04509c003208024a10548a881440800af10021408298080364f012e70811008008ad0212f0804608008f977b26c8014080006d0800115ab6a95005a0296f802640802ecd0803c08024080010f0e202880060c092ef000004804e,
  0x6cc8b4002482178c005e07af70011a072534003644d1b0004204d7e4001208000e308002510125590062080325900166c8048080188f245114804e0973e51000028801e155234001c0800f3120ad5c80140800b6500980c809604535000880801faf15d6208026252d3c011808636400ec080d9eb000dc4812408011c300dee4826c080563f000514827408001df019b3c80ec10b41c0040049bfc00740805ba30024dc801c080005308001c9162ce500063b8a400090080082105f5e080486cc810008c308a28002e0800e59008afc802c080ae2b0001b48030b0bd5c000a0c94b000b0083bb49000070812c0e00180060951f5800300af4a800c608000b306f734814e080be7f0056d080264b86a400dc08016c300b90480960800af332fb208044085fe80162d15a84047a0dfde000160802e8505f19c8030080ce65001e3c802a029280000c,
  0x2a79ac000a0801db30016f8800c034fb000480800053080032904cc81006c024c1800061bf1a4007a0800035080033b166409005408000c50800151402a01019808007cf10af508064080093500b9e880383f0b180034080015d6bd4b0804808001cf0152a0802a08050290219cc823a08011591e87a885d60395dc0020080062f55369c802a0804159001b88803008000470800329032a290094369090006602a8dc000e07f5380028080c5db0077b8800e591ee4002208004c7003468800808015c5081088803c905830002a0802f09004c9c802803990c002008a6f37000034801e0800c07037210806a01dd6c00541add2c00a463df34005a8f6cd800780818efb000a8880640804f4902aae080383b7bf0001c081dd6b00010880140b1dd000e20800509066a2c80240322ec033c08344350007d48294080541300057c80bc21023c00580823e9100039c803e46b68000349d62a80032,
  0x807e610054b88010948018002a08554ad00018c8014027dcc000a0b46d800f80fce6803ae8230dc0426080e4b500022081b608001910601fc801208004930f27b080548d6668002e0801de1064bcc801201fb48002a047784003e2195d80034768b7000081b87a0001c08051a302f8c8801208003a98bfe24802a0919b00090080090511b470802c0834980042080da29002f0c801c080037700849c80122b6c68000c08080db004d4080080c9950005813098000480802b130bbe90804e04f4f400f60801085016b1880ae0be50c010428aa5c0226084bee10002e8807e080302903a4f481220c92d8019e080042d03aeec8036080055d004270802a1083f400060800409005d7080b8080001f18cc008044079bc8013c0800199010500807423d428009c082c6ed0000a080460802089000924800808006cd027644800401b8c40080,
  0x80f97700274481060800419127d70803217eae402d4080060700b22c8132064320003008004630117c08078080db8f002550800c080518900fbb880780803a630043f8803208001cd00853480d008000c58a7e848014c2675c0036080008908000e90720d1009601a1a400061e24c8002a09050a10000148004a84e24001a414a88004e0827725000074802a085d6c70000288084086b100076080d9b5000294828808002ef113c4c81da08002593345c083c002c940003e080006708b2348004066dd4001e080005959d900802c032828007808002819f1718800c055ae00012022ea40012d93618000c08008ef49a6c0806c1f6eb800520451d40012080bb690001e08008086cfb30000b080540802f75004c48801c1ea9b0000272dd0c000c4a2c04001003f2dc0068030ca400548b0864009608017a5001570809c083babb000098802806b1780050,
  0x80c25d0001b880780802383021958803608035d5004dcc801c08053fb0028748006088eb970000d880141217c000602cb18000100800a9705a1e080540e5728004e162f5400148c5db4000a081a173000360803e08005ab0038e4805e0800e2f0098e881f40e1ac000060bbfdc00640801777005a84804e1f8810003821a8a00016080008b143214810e09e77800540816eaf00021080267620f4003c0800779035bac80100800773288bf4800e080157d0499f0807040ac100056581bdc0184b02b0c02640842ad300012c81700803a0301a4948006a738d8002e941b8c003c114b940008080d3c9001604800c4157bc0016997680025a0800ef90d4bcc80540803fdd00770c803c0801b310046c4800608132001ae0e481c00a8080680300552c8008080006774677480180625c4002208003471e8a30801e18d0d4007a080025701b4408012,
  0x5e7874001e053ef80008342fe80066080089b722cd4805408afe6b00001c8018080ca7500045480f6da9b2800100839ca9000078803e7cabac004e0831a75000050800c0680c80048080ec5d003358804e0801003001394800608006832c3720802a2e6724007c0800125050f94800e08382490000b8801e08568750000448036199370008a08089fb00ccc4801c755d9c000c4e5f34002c0803d370077bc80460803daf01f3f88086081bf91001e94806608018b300c2b080542d428800221d32440006080954b000228803212adbc000406914400660800f173fc7808110080285b001be0803004f600003ab6f6dc003e08400b100019080360bf24c03700f4be40018028e0c00c801ad7c003408003d1008bec8516080050b02b710803c02e668001a08005d10bf0ec801816ef1400700801acf00e34c802c08000b3080011b0537d5000401d3340026,
  0x11cac80066083704500011c8102080082117d03882a40813feb0001808018a11e700014080029379ffe8801e08fbe8100005c80420b40637000008801651569400140800709004a7480348769fc007e082b9a90005d080920823ec30006ec809a080015b0202c8806e0800097080014b19dddd00a6080427d005fd08006a6eb04004ec4c3c80068080080f002588806610477c03940800481081f9c8392080028d028ae0806a0804be90128f480020330c8004203157c00400e325c00500800f250d5c0480c601b328000c080019967f58080520805b4b00039c800e03f1c00036059eb4002811634c004e809e68002608005fb00f74c80640800713029a8481080801867007efc800c0847e27000174804e0802c4100213080080800133019280802a09bddc000c0e16d4003c080fc9500343481de0ba120000c08000e308003d7011e090708058428004a08596830000c480227f4520004e,
  0xb31dec00080804c4b0002e48018059ffc006a087add1000078805408003d13a0b008012499014002a1dc7a8001208295b70006b48048085bd2300015c80ae08000bf6ea6a880480aba6800b4174a80014008000b3189200848c68f55800fa27756c00b008299c90001cc800a0800d8102aa80802008012b9007b40803a0c8eec00780800241031efc80140822af30001f48066080036d004ca880763515c4000e080023908003fd0174a10028b187f0002c05e0b80064078db0002c15fcf8000a33ca2c00200802abb0044b4800a080040900ba3080a80801cb501032080f80800d2b003e3080be0800b1537aab481341a4224015a11dfa8000e0e4364007e067b40005e08002334802f48054083a1c30001bc81020800b5d42709882a6082f507000084801e02a2d0000e049dfc001c08004b11c17cc800808017f302c7dc8006056020001e0800a853dccfc80c6,
  0x815c1f0014dc8026138908008408025970030708396892a44015008003770178dc80c4960384002a080906d00d4e8807a0526e4001c080083f01a58c80080852dc00160814ca70001208096067b54000c080048128d48480060820c1b0000f08050081e76900023080ae08013690274dc80460710880122037084001816b4540004184a94000808011a1007b5c800a08000ad075558804404c8a0004c22d1a800300800551030f78801e27795c000608009a92ba3a0805408f4db3000018804e100006dade83c80da08000c1016c788438b29ca8030c0801ab90045e08022054e94006208006df12db58800a284b8c0048080040f174e4c80620800095188cb080c00810b2f0001d080f00801a89212510801e0803afd011ee4800a08006d9010ec0803030156000ea01cd4c0006080316702940080181d1db0001e07ba14001a080169325c0608034080010104ad48801e,
  0x80222502f0d4800409aee400240821ab70000e480366c3738000205602c0004080035f109d64801e0800c2500b9d08018080006108005cf069fc1000e08004d5396d6c803a0800e4b011850806c0c26880020080addb00156880580800b9b00f31880a2296814000c080024102f78480a808003470196a480e69306700052080100f0cc9cc801e0857f25000030802a08032a700f15c80440800c77841ccc800a0849033000360801a8fb9e4005408095b900019c80f608026ad000838800aba8f94011c080092307a614846605c0400006080124108a744801a080042d60a900805408031ed001ca880281183c80014096c8b3000020805e0b7f9c006008001f71f8c3c80120808261015840805c1c8b180010080f7e7000438809e8e0ad40078142394016e08003d702e7e081a80800cb901d6708024da9a180012080070900824480061b3e580014081d84b00025080460802f0900309c805c0800c110efaec8154,
  0x874ad9000024815c100004720625c83720803c5300e3e8805a10389c000e08002ab42a208804808009f5012958801cd3ce9000200809787002210800a0800305006324809802e58c003c7fc78c005a0800bcf00616080b202969402880800191080062b00ae0d0032080059f00f2988018080741b000b3880124c255c004808050530018bc803c0b4934003c02914c0006080274d029908807c080402b000930809e03d3c40022080006d080028d09d231019a041b6c000608017ff061850805a102304003624b0f000061c93b40036b7d53800100801ea1007c3880087f3018006408c160001e08030a305781c801401fc1c009a08022a3003eb8809e03e38c00a80801543001e1c8004145704001e17d4980024085688b0001b080240800eb1007ae881346587800282073e9401c808029e900076c804e03dff000161163f401040817a1f0000dc8414,
  0x80364f002904801808087bb000aec804e08001a300aea88044081764b00041080cc73bfc801d4122f30011401f9a8014a080594b02d6dc80de0804045002d288040080280d09c2b880062d84e40014103204002208013f907884081b2099434005e0804739038b2080d2197ed40066080214f015ed080088dc5e000880342f002460801ab1002274802a08394750001508048217ce000120a4a81d00000c803e08041b701a38080e408b17030000b8804e1a804c007608002d7073e3081dc071f38017808016e10016f8800e08005f30bb1b480360817ad3000800802e1c635c0056085f1d700002880960803aa50026d480e4080300d001f1c802808002c530027c808c08000c101e67480cc08032f30009448094095c0400800801039002b24804c081a797000dbc801e042fa80030028698005008082fd00b58880d008000c5080049d03bad9000e22722400640801ddb00b1cc806c13ef9c0174,
  0x82f501000130802a055624008a0800445014f38801c080b2c70022b080f89ce60001d218c714048c3ad0dc008608002a501fd78801e024f4401cc21fb9400120800bf50684c0805c048548004805f6a800280800f1705785880da0228a4000a021960000835b3d0000401dfb8000608000c737b234804a061a780042090793900001480180801e8f0007b4801808009c7001bdc80520867fe70001e0806808008f9001eb080040b7a6800ae27b37c00320b1d49100000880780286d800c406fcf001d019f670004808006d90216e080240818e830002a8819008008db01222882b40801da5001190804699197400780f7d1c003802bd5c0066080560f034148804008001d30800269024ee900600800653152e08811608018f5000fa48048080164500df8480041a765400620ec050004e08000a31f4a1480d00803f6702f3f48002073cd00046,
  0xadd4400be08000d323dcd8802408008cb3fe580806e0800e3b1039ac8034092034006c0807835000384800c04fd64007401da3400c42c186401b2020108037e08005291f640c8012bfb9180094078d500018080970f000300802a082061d0004bc80a808006fd00bcdc80f28fe318007e2627bc00540811b2d0022e480301e99dc004608bfd91000018802609bdac001c08065f300c654807a2d073000540801ab100816881a20f0cfc00420800773003300801808015370169b08008080010f97d9c0800408000a7080035507b559001808004270353e8807e09406870000248096080036d303a208600081059d000960804e0800acf7f68b4809c19f0d4001e5e9650005608000470350d4800c08053230177448046100002918b1008026080138b00d0ac80540801c4f003364800406b51400560800853397298802e0801f91001e3c8014d9653400300800ed501ebec801e3ded180054,
  0x814def00041c801e4f6c280030c29498001602b9ec00120345480030080036d00c46881561c94c401b00877969000054812610000674aff4081500aa760000640dc4c0008080d289000e8c8066112a380018081715f0006c8803a0df6a4006008001f70245c4804a08244f3000340800c082d955000728808a0802b8d09dd5c80a8080599f00943481a4080275505803480820245b80110058058008e0801c8100113480360800871095310804ada738c000a0803611026b988002080201b007e5c802431888c012403969c00b00804c070035bc80ae1f8278033c080332f0132e0808212a584002a080696b00676880660801583042e04800e055ea0004c11a528008a0806d2b004d04825a08001c123114080220800301305ba4802456bc440018080025903be74801a01a03000047a5ba8008c9c0fd0007c080a9370008888050085018002a,
  0x3276800349ef8e0001408020110201e8801208102230000f4808808008cb00351c806224814000a6080a86d006fe4804a59c920002808022f7057bd080260819d2100224c83660800923022cb8801c0823d77000540801848fed000744dde08031c0611d000b027d67000460804eaf000744806c034734001e0274500042019fbc00ea042df8005608d34cb00005c803008042cb02d09480640801c99013c148074080046905f27c804051cbdc003827d3c4000c3762ac001618b32800260472ac00cc08004c101253c817207782001f4081165d000328806408016a90054f0808a0800d1f6e49e480ec0213ac00fa080dd0f00045080360800dc9004fa48062036e2000486eb8d001482bcc8001f80800e3b2beb108102aa36dc00560dc22000060805a9500088c803a0800653502fe0801a4a17040016080061f08ac00800e,
  0x80042d1fbf20804008003c7057ba080500849bb90002c080480801807000f708094a788a800561a5244003608f8b57000010801e5a709c003014d28c004e08063b30018b8803c08002e3005440801619bfcc017c01cbec00a8103b4400de073a50007208001b1080037701873d010806aa9c0082080026b006bb8802a0545c4006208000fb08001cf0f130100c008001f7033b808028bf829000b65d406400100a59b4001a105d30002408008f90529b88070080276b000fd8802a32b5e4046833f26400a808056b102b7dc80120dda3000d20800655009f84806e080010f04bd30800408ac97f000018801a592fac004608017f31bcf488032083e0c3000304801859919400700800959013be48012080092b00d590843a01bf74000a0800c6d0013f8800617d144000e0802b130110e080d2608c0c0054086ca9f00002c80400807baf00077480b63a4b180090,
  0x80020b033e108020b78ab00064080158f19d2988104265040016209b7d4029a0d73f8003a08098b1001c44805a0804ffd007f2080062b3d1c00241a2104002608001cd08001eb043601002818945001ac0800757002be880e812dea8028a059234006a03d320002a080020b00882c800e0801253092dd080360f836c00360838e8001208004690233d48012080349d0018d0802817ff40000e0803c710026b480160803cf10062588018086e02700004880ce35d77c01de07e99002a80800a991624a08016083afbd0001d48012080025100bd90804230711c000e0804be30004f080280802659005e2083c02acc6001200e2c20000e0567a400040800de5004af4803839bdac001866e224004208005bf005d58800a08028610c10ec80060ba978001408122890014508054083af370001e880900806bbf0008f880108b8768007e080a2b300d2b48026,
  0x80526d0032ac801208000e956748080124c6b3c000e106840000a548dfc001208001fd0352c8800e09277c001e082f8310008f080100b33d000b6019a4400c008082930008bc80ea0800eb7000f70800c60056800a201cff4014a080146f00e4a08138080036d0ad8f0808803eee000c22500f400640803cf700c05480180563dc001890a41c0020762b9c0060080152b19a30c805e08007bb346068802408063e9007710802a080085f01874480020590680022042204000c080cfd1000294805408006b900498c815ebf3cf8027c080d82b0055a08288047b100052081e340002ba6938004c0412b000900801e01009b70807e083131500017482a24cf2d0005a1fc70c001c8803ec001eba7db80008080cc2b0013a880363b5fb4000ad1d7f8001e080146b00609c807a0be268000408027c50183008018,
  0x82c13b000060800e085599900002c80040800611025eb4800608010b12ec770800c05566800c267345c002409d2d53000014805e0802e57001a1080180890c9b000060800ebb46ec00c61de7c8007c08011ef010d408326080276b0c06ac80ea361c6001e6b20f0c004811cee4003408023e30010bc801e08001bb4ace20802608e8a7d00004480a00811f51001a34808c0ff664003405034c00127040d000140800dc70a3b58805a08001af0c19b4801c0800fb300bbbc801809318c002408001eb0e8314808c08032090034e480221b0a68001201b0fc007a404d10000412dcc8001e082b9090003e4802c08008bf07e22c8024080a37b00282480540807991004a4482040802e9d00aff4820e2b2fc005ee033b4c0008080023b09595c80541eac6400240801b590113148046080011508004eb01cea900180806085008e388014080006d7caa8080641409b80080080271705b8b8800a,
  0x800827003398803408028bd05b4108038080378d0006e081cc080006d080009d3b19d9003003a5a8005008007cd003418827608031b100787480101dfe4400060800ec3037230806201d794002e08007c3018b10808c08030fb007b2880f408003730345f082040802b6f012348801872502800020808ce9000b2c803608097cd0001888012caf1ec00302ace840012b4df4000281baf500066095394008c19173400ac01f0ec009e5f0a2800c0045c58010606f87c0254024ff4005834044c005408032750221ac817c06ca1c000c0800c11001a24801c08003593c77f4800608082b5006618802a080ecb90040ec800809a741b00001c803c08f5b0100002c80a2039968012608018a701675480101db794049a2f3ab8002e0806faf000e94808a038e68001408007f728db40800a08005152cbcd480260242200012080510b00a4e4800a080c580024,
  0x8014b7004a1080980f22a0001601e9cc001817c7b4000e069a48006c08095e3000730800a01e83400ae0a12e0006008002930295e080685c40700132080011925187c803a080f595000be8807847f89800022ae9b4048c427aa400ae078a9000220800d2d001d7c800208004bd004478802edad0cc0032082feb70000c8801c08004d566897080841e45d80018519d0800540800d690b7d50801e116cf400180800fa10048fc804803c1bc000622b9d80098b6856802b808a0b80004082202d0000c080060f27b400d204fef000060833151000414806014319c005a083c6fb0000f0803201e62c0090080026b2dab1c80f4080028301ed14803c0801565007efc80480800469597c84800e663580001c2e5678002a064ddc001857bb14004a0827a930009d0801c15c408001803d5d80008,
  0x954b401c40803fcd00214c804017753401bc15fda401320c7710025808002b30204c080c00817c59000b40800e6a0eac003608006170038788024080022300c050808208073e70003cc80080229dc004832be1c00280762e400080801337001604801008005114f496480240806673000ad4801a0a0ff000480800dbd001dc0803a019adc00ccc16be40026081c703000278829215857400321b5c60005402f438001e163d24007e08001af1fa180803c060bf8002a0804b490005e482e24556f003700606300012025b9c00360800c6d089b808008da1b50000421bce80014022dc000041d722800844384b00008770e600004948d0800661fbfb4001a053c7801da0f831400d808050e30013c4801c0800359006ad48024080033700f3cc809e09e9680076080bbf7000b04801e,
  0x809faf00a2cc80e0041f4400129122b0002808013570030c080140800293010388802a0b749030000048006096d28007208003734b1c6c804e08003ad21ffe8812612a42c0042080611300aa7880040800097018ae0c0140800a39004598803c08001b708f44082760804c15001f8481620807b3b0032b08084329d5801ec08051e3004130842c055708000a080cd63001f2c800c2076fc0038401f24002e08000950819608018066510002a027bdc0012085128002c08008f5008c608028080283f04b27080420800fa7001a4c801e080042700fd50801e15ea6c002a9ca2c00054090c81700001880360dc7ac00200803e090006a48028aefbdc003c080042508d23480b623790800e81da04800c808002b361a4e880a0733998004a081dd590007c480ae0f9c9800580800959148ea88012080013d0162b48014175d8400461bbfa0003e0800883009a2480e8,
  0x80007103e6288056080b49d00161c80400728f401ee08011d700da5081783c27c00032b178ec009a082a18700031880063c8964000808006a100fecc8016080060d0085e080180c1cb0002c16a8b8003a17aad400680804c2d0004f4833036ddb40048695324007802d13400de0814e9d001448801c55fec00026080243d002a1c8012bc1e90001808002b3080031d024261002808036e30005d08030080011b8978d08036081ff9d00014480781e996c007217f3d000600801c8b1ae1d0802465218800140800eed00320080129fc2ec007e30f8200012081b4970000ac80dc0800e9515a07482f408080bd001b3c8036452bb005100800623003ff080060800d21001f1480144b2644003026a644001608000fb01827080061ebd9c003e0a4534d00000880109d3ae80018080071f009f788012d604340002080efb300017080128bdc24001c,
  0x801ec504464c8050081972f0002e4803a4fd2c80006080227f00810c80c20801079005738802ecbc904001a0801a6b0185d88028080019933f6a8808c072a100036bc630c0010080127104c3ec8062080008908001d30d90410052083f7c00c8b5d61400d20818775001e28803001c9b80054080434f00fc2081600809a5500bca0804e0491040026080109101a158818a08001df09938480fe025d68036a144f84015c0800d01276a8c8020087e82f00016c808a132068000c28c09000060d43a400040802f5106ff0c80380cdbbc002a0805c6f004ee8800429b410002c0806553008d3880600800af10d6928809a0800617080080f0037a500180800dc700261c802408000b508000c705c58d0036081485b000120800808005a7d405d0808214858400b62885e0003a080045d014c94801e08003710096f081ce08011c5003abc80260800de5001888803a30141c000e0b14a8015c0800dfd001cc08004,
  0x80773500726080087493f000880be2c000600824c4f000f008032023adc0028080074b62b1dc802a0805897000af88008080004725f6488016081272100086480060818905000090802a180000d4ec5dc801e080469d0032a080301ac640000608c7a2100006c801a08000490800067059d81004e05b5ec007808154ab000644809a285e4000320ca297500000480600800655923b9480540800a1f81d744808219065001284eeba000640e9748001e080112d0023f4801408008bd0159a480060802be7001b38814e03d2b400662e4a0000d20b3b14008608053001000806139011490844a044664001e61ea80006007c44000aa0834717000094800602486000180804c4b01db9080461fb6cc0036099c96f000018802c0930e0002a080074f002894800608015b500488080040800397016608803c08001cf4c74008044080321d00131882263d3c44026c08006a348d43c8094,
  0x81574f0008b881a001f0b802b00984a8006808023630080388070080079f11d4c88026080116f0ca58c801604db80001e19e1a4000e080095f002cc8802e0800b93016c2c801808002f53cce34800e9c32800064025db8003c03fe4000b40b03b801f408111fb000d30816008001750800373049951006e02ac340024b7d1bc001c277f44005a0197a000980799f000a80800a8b24fb2082ca5268ec00662bf64000a63e826c0014080094d0019648040072b7c00060800097080016f13344100e008004699d3a80801008018550014a080666ec49c00080604dc003a0800d2102763080f608064f700024c806208001b733a7e0803a392754003c0809ebd000a1480080801c1300e5cc8048082021b00017c809a0802dc50008a080780804031003450803c2e5ee8015208014330acba480160807ced0004088512056ef4001c358734008c0801e3d009a9c800a,
  0x5ba1300062080090703ddb4801e0c8e30001008004c125d7908036035484007808a39f7000024800c0804db1003e1c8050086843d00008c805eca950000a80247b001a0068690019c08006cd0fd81880480800b89753318802610c8a400300370c4014e080025f539460808c080bcd5005128807edbea7c001808490fd000044810c1ff7ac0320080662902029c80360bfd080010082a21d000348802c04eda0000a2010e400560802275010ae080520804adb0008c480080800aed005834801c3b83440066081ee800209926c8001e08010250b23c48012080386f00c698805408550630002e080040801613001b18807eb62d3400720807a7d002298801e0836a5500005481280803a1f024c74813e08003f500d37080481104a001a40800427034838813e04f51c000a360f48000c060930001808003f1007380802a08000bf061ecc806e0808bdb0004108004,
  0x1fc07c007c2c86a40048080078b002ae4800c08002b323dc0c809e0800241245b30828c08018e5000c7880120801aa7007fbc805a08003fb01a220804e0803d7301c65c80061817e8001e08004eb7a840480388df52c000421dca400b4505dc4003c0800cf7001314801a0801b6b00ded0801226c3e4007c08003f56f789c828a0800a850041c0819c039528002c0800371024550805a080138700464c803c053c9c01260806d61004b088066021ab400420800e87063998810206371c002a088f189000050824c47b25800160204cc008406c1bc000613eee800844ffdd00032081d33b000104801c059c6400687c913c00d20897759000020804c080a0bd004ba880722ec4c4000c080062f1679f4802402dec40008037e1c0040028d7c00660ac608001e080a71500770485a873d75c000cb41dd400640607140006,
  0x8000df0266b8804e0cceac003e08009071bd880843e306544025c08ad14024008028df00bd84802403f2340014084c5a70000f4807e08009590028a080dc080f5510016088014080003d359f8080400800287006f0080060801807012354803e0fa8f80064084b8030000308006083d0fd00026480180800859a57be4803808e7e8100001c80340ac1ac002c12644c004e1faea8002808001610857b880560801fff0b56dc806a808f98003c0806e8900606080080800af1003b30803a0808cf300fb0480aa0832a290002a8812a082811500084c810a10cf60013c61a7d800680800bcb003cb8802e10154400b6098633700001081980803fbf0019a0803008036af06ae80804808219a10001908030080026906e2f0821608003d100476c80640802e370018e4806c66ec34007203c3600012385404001a0800209008ab880480809bcf0004d8808e6810e40024080c4eb007a6480200800a3d004eac8054,
  0x8dbbe4010e0800265c892c0845c081b7ed002008804843e0280010cb32f800560811e9300013c801008011ab02a0e4801808006650034d480422d859800120960e40018080078d022314804203498000248db62800683d04d800a00800e59002a18805a04b00c000e7bfb0801060a4d24004a0801e490022a8807808128cf0002988028051dc80038080354100c2a88004080006d08000b538700100360802f6f0010d48002080064d348a1081022f6924000c01e9dc001c082737f00006c8026080076d0266b08022080f3fb00018c807e0800f59219030800c,
]

theorem S0 : RSFrame.seg 52065104000000 52065104999090 0x410400000110500114000114100000414410014410104104000000110004010004114410504004414004510004504404010510404510404114510500104400110500104114014110510004514410114510100414404104100400410414004510504514004010500504414400114110504114414114400500114410100010400510014114410004414000114510404014004104510504510414014410404000414114500504514414114500404114410014504514504510515555104514555500554504554555551555551555555554511455555555555555555515555515555555555455555551555455554455555555555555555555455555455554555555555555555555555515455555551555555555555555555555555555555555551555555555555555555555555554555551555555554555555555555555455555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065103991808 0x0 D0 7676 = true := by decide +kernel

theorem F : RSFrame.finOK 52065104000000 52065105000000 52065104999090 0x410400000110500114000114100000414410014410104104000000110004010004114410504004414004510004504404010510404510404114510500104400110500104114014110510004514410114510100414404104100400410414004510504514004010500504414400114110504114414114400500114410100010400510014114410004414000114510404014004104510504510414014410404000414114500504514414114500404114410014504514504510515555104514555500554504554555551555551555555554511455555555555555555515555515555555555455555551555455554455555555555555555555455555455554555555555555555555555515455555551555555555555555555555555555555555551555555555555555555555555554555551555555554555555555555555455555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065104 * 1000000 ≤ n → n < 52065105 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065104000000 52065103991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065104 <= b) (hhi : b < 52065105) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065104 52065105 RSData.cov b hb hlo hhi
