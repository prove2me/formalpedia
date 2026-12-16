-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065073
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:19:58.177912+00:00
-- url     : https://prove2.me/submissions/e424c867-2011-42ce-820f-420007fba7d0

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065073. Every even n in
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
  0x4f5d4400780850be10000b48020538c3c002a08087350002c8802408030b900f460804e82b4e400a2106940001e080064102998c8004019fec003808003fb285adc83dc3a33bc050a092ac00090080f4df000c60800256e87c0006548990003a0aac4c000e080002b08001af069381001c080555b01e2588002080018d0bcfcc801213a420003650485c00184fab7c000c08f5e45000014801c17d72c000223fb90006c426368000608069e50051bc801c08080030002c48008080096b1994848090080774b006334803602d6f8009a08002a50076bc800292a340000608004cd020ddc800408000e308003a1036475003808001eb165ae48030080094f06fc14802a0b894800280806673000348803c080016108d54080080800e1d02b850800c720a88005a0801d750121c480b4080b11f000604801c0211440020040bdc002a68bb70003401a9e81628,
  0x6a411800543e688000060800035981e9480020818dcd0012b0801e080aa5900040c801008010b10c48e480020802dc5041b9080280801bd10021c080083e1ad00006080a8d7000f44809c080091d1ed8a4803a08054530004f8809635ac0c001a08009891c75e88042025bd4009a28fb600080080215912c1a0807e026ca40016080077300c91880260807835017f9c804632c0a000560801993005ee4807c40c7f4002c08005030253f480060800745016fe8802a06188c00581a7c0c03ae080033708007c30066a9046e08004cd02472c80143690140042080019908003f102693100de080158f0021dc80280804043001f448002080269b018ca08088080010f08d810800208062dd001c6c807e0d9eb0002a0802b6902989c806c084866d00012480060801c81010e88800a083da4100044480260800bdd004f188006080103d047d04806a080016100a4288008080149f298e28803408006470056a080067463dc003c08000491005cc8078,
  0x804f87000720801a141c2c008406499c006c39f0c400426dd518003c7a54f0007c08009c7155c88803808002dd28c6888042241b5c004608004c1093eb8802008001d3009bf8803c080e66300482080300803a0302a58080580800047058050804a08000f1080013d0405a5008408289030000bc831202e8b005fe0801ba700158480681b274c000c09c40930000148012080e375000ce880280848a1f000138800c0800b6f0023a0804e126804000c081060700012c80d4082bd470000ec80340378e4001812858c002a080017503220880a80802c77000678800e0954d8700002c8010021edc0014086884000c0801c2d000ab4803a8b069800060802d3b005a24808608146a5000100801808019db019f30802e0800b9300188480420843d210003f08038080007f080027702648101020801fe1004ae4806a08004bd029e088030084ad2f0000488122123ddc002e07c00805a20800db7002e0481e498685c00ba,
  0x807d770033ac8004080425b003ccc803c04d49c0012080061f886a58809808001b705cba880d2033e2c01180a5ef4900000c801208004a901d4c0801207314c003c01afac005c4237cc0018080016100d9c48006080025101883080de08049df000d1c80343a24140446081f81900008081740800c8900c7d8803408008bd00639080087b7960001c18d51801ee4bb23c002a08009eb6068f88010080064100895880a808002952dc6d880182af2b800026e0e6c00b207ee7000c00a3ef001020262ec001e080026b083970801a3a616c000c01e85c004808007450113d4810688450804024eee2c00788d9e4c005c0b4cf4001c0800481159ce48080083f0eb000074807e080236312d0288058088cfb10000488026080215f078adc801208005770323c8c01002266800540a494000028bda44002a01acf80034080959f000d808030,
  0x81d02f000c08810808e2980004080b9dd000180800c01a0b8006208001cf01bc64812408001a500be8c817a08001e708002a506cc19004a17d614001201b670007608120f500015c8098082c5f70009c48016080002906ae18805c0800e2704c250801008000490800097031a1100c0327a5000f0281070006e080953500681480e208483170001b0837a07c5140070081406500012c806609140550000308002082dd730000d480100804d51003cb4806e710930001e08007c3005e9c812a33876000020a47f4000412d74c0024080157f0685ec807a084912f000038803408001b1145530808008037d503275080529552b4010408001bb00e1ac80060800097023b1880040803acd049bf080060960b400200827f2b0003a4801c08014e300567c808c14fe4c002a48890001fc103d58049a4a551c013625ea38000c026070000e080220f0056248012029690000c0801c2b0f7e888036,
  0x80ea5f000aa0804e02bea400241ef724000a08058f90013c8808608043a904a4dc820a081340500011881840804e91007c80800e080016f0106cc803408000ad03129c80140da63c00a6080302308ffe8806c50961002700806b2d004d7081f408028070026c8802e088314016a080ecf5006248808a084671b00004c801e08754800540803a270004c0804e094c88b0000148028080635f00c77480541c1454000e080021d02f9f08010080795d0002708008049e20004267c42c0034369b4c005a17bec0003605958c000e080028d0800517006539001608fbb8d00003c807808038c9002454817a08005ab02fa488212222a34001e080042d004b68801608294770003fc800874a22c0106a14000001e083cb0b000294803e0801999161198807627ef34002a08065a50081788050264e080094080384b001a40802610a1f40082080004308000b305511100c25e850c01d202b5780098,
  0x8054a900dcf0835a08028d900266c8096080146b03edd082442573b8002a080c385000384802002395c005a059d20003408002410190088072241c440048a8438c000e0857095000248801e51e76400100dc104000e04cc90000454d4880054080051547598082764db89c00060831117000408804a080097100188c806a0809ac3004c20802a0815b2900120c800e08239e9000070802e08072e300021c808a0561c002be0814863000dd480183800003a9643c804412788c000cc38b6c0030368674001c13356c00c8080429700b194803c080061f060874800a5ebb40004408007e100f9f880965575f400100d13f4006e105fb0029e0e63f4017002a7940094085ec4900003c80620e98d8002a0800b4702b7b48022187a10004e9709bc005608061c7014128800412a920001a0803ec900628c8018080132700149c804e,
  0xc20370001a088d5c000c09c0e950000148016c75ac800660989dc009004acac00d810e7d4020625c9d0008acfdb2c00221b2ef8000e0800281080037301f79d00b8a9d76c0024043d7c00060804f81017b088030080065b00f738814008047ed000a588034064770004a61cf040018080062f3e9a948094082883b000294805a0807f130011d080b608ffcc003a3ca05000e608001d309de7c8288080160f006bb4802e0800a970d48088030080041b078798803c29c2e0014c08005fb015c3880ee0842ea100017480240800b3f02a6e4801e08087850002b8818c88467000142005480064080ba070046e080d80816957002a3080140800425094fe88016030b1c00320486b8003408010a304b570808608012411351fc804cc52cd40006081037f0005a0800e08f36e9000034804008001b146c26c8176080d4630033388076080240b0074f4816ab7df2800e4,
  0x801b3105f6c4806208022bd0008c0803c08009f5003188800a08001cf08d66c8018080e0270009e480320800dc700e860805a166844019e084266100029080541f415800c60216c4000a080023b0156a8803c080836f0040b08084084dc0900013880787c03c8003c080246b004680802608005a7179d64801608007c34beec8805a02eb5400da332f20012c0800f4d0a7eb881ea08001fd85a5d480440f1c4c001e081e5b700139080042d93d8007e0800097080013329bf8d00ae080388f001290809c05aa38002c08e605300004082fa0800e7500425c801e080013d013fd0805e1160040054080378d07b204802401f044001401c2ec002e080004f08000951691a1004208126710041dc8110083bf8700009480dc0828b43000174803c08005bf018cfc81e808007cd67738480b2080214f1516088104027250007c1563d8000c53db40003808001910153108034080353b031c38809c08022a30017d0800c0805d3d0014288084,
  0x2327000cc080013d00ef78819c0874800326405664009a08001753d2f00803602bd6400740801ae300923c803c34c03c00645d2ed4000e0811f330002f08060386c5000100803ee700177080a40800d1f0a52188012080305b0009dc806c0800bb72917c4805217a498001e080429d051d5c80200800cf700a02480283795b400a40803ff10056bc8046080013d0150a881f4080098500200080b80800059080006d19821100080805a17000c808046100000dae261cc06e01b148004e080863900507481e405b0d400620b3a10000a4e413400a4080bb69000254818008003fd0800853004fdd011808000adb49ef4811a12f75000120800ef9001b54804a08078d300440881840802b1303fcf080480800acfba7fe08002080136d18a7b4803608007c958e3708016962f1c00122e24e0007e08732010001bc80323a2c4000060807dbd010f5480840e1d9c00d00806b5f0060cc80d408026150c271c8370,
  0x80020900be7880040d8990002608018eb0496fc80a208010690065c080400800d8d10c14081b202729c0070080035f08cf34801808015c1000f24803e01ed700016832b6c000808000ad080018502d2bd0030081758d0000ec800a291420000e18f9c40012083e0650000a0804607542c00300800f6700327c802c170a74001e0843c8700022081380800abd008350801c08014330a07888114092f52700003081b81782e000045803c8005c1953e0004602e41c044c26026c002808002ab09a5b480c24a1878007e0ce6cc00106bf5bc002a0891a8006c08010c100d3e08062554b6c00f4093a4c100000c8002090022b0000108054029c7800180806ee9002de8800c080a535008500805e0802ce90090cc800e04ffb800f00650f800580f5b68013e080061700516c80780831ff70000e480320810a4b0002d8801e0809cbb00b384800c08004810d622c8012,
  0x806bef0018a880060830271000084803e3586d0000abb8ec4005c111eb4002808017bf001c4480e60828d8f000158833c080b48b0016d081980800de5005f6080060810a7500340c802408001e712f46c800a08006230045d88054080a2890065d080180800d1f00e52080660800c5f007c748012c72ab0000ca7938800f001baf8005acbd93c003e0802a4f005858803a0800acf00468c81520537d0007010fb3001040c447800c016e0c8028808002bd948b08802208026270037ec801e08001992fc7a880320c9e133000004807635f9e800420802e850072848096698118015e0800397003fdc815a080011b0131e880240a5b4000fc50ee780006080747b00a2cc801484c71c00480800137080047f02ff4500722e502000880800f255102708030b63f1000500809ac7000d908084096d48000a7f470c006208000fb080022301b611005e065184047c080041b00f80c80d2,
  0x6b818004e08b30e100002c8034080522702a1a480ba080346303543080440842b81000388802a08c9bb1000014801820bb0402220800511005aa08316080025f1d3db482101185cc026408003590454d4800808086b70013dc801e3b05c00024196a48002280943c0090080018d01b9b4804209c930000c0800083086cb88008081e8870000b8800607199c001008247ff00021c806e0801d63000fa0805a8bf984001c080006d197484805a08139690000c080c207bd1c00ee131fa0012208032ed00085c80ca06b868009e080f4990034e4802a081306d000d2880120800e6b12a69c804e080032b007c288024080be93002ff080220800d8b0359048114089b911000054808c080144d001394839c07cd84002808000df080017501218d0072081406f000a80800608008bf56174480181895f40020080930b000614809a087ec77000030803608010691036bc8014080050900af2480f00801073002a14800c0800859008e048166,
  0x815bdb0000a88288927a98004e02e5840036072270000808001d3008980805a855d54003a266478002c08029d500b6008034080259f0020e8823402b3b0000c0800133080033b010f69002c080f7b1004b4080220801ec101941c806e0e0f20005e674a9c002a084a5000682cddc000780251b000480803f410010408016080095900692480620800ae50153b0801e0800125080026500d085003c08000e508002c5026f0d004808007cf00a504802a1af21801d40b9d10020e01b3fc00c2085dce3000130801c08005c9036678802001c32800e808008ef0076c88054080ab11000a80802c0a4548001604416c01340804bbf0008bc816e082edff000418820e1f5ad40042080391d05f7a8800201ab34003404035c00181167cc00180800419102eac800c091a1c0006080da7d000ca8801e592b6c001e08000a7082d70800e08000fb00f39480900614b40006,
  0x872b83000020801c080002f4116a8804a10e32c006a0803c4f006540800e091204006408006a102af548078080082300b58c80420801a7d08e96880c0080e8eb00436880020da3240022080063d0800683004f2100420800eb9020754801897a7b4002006728c008a139ac8012420661002a0207cf0000c08012df004728802c08745030001608036904654003008000970608248012081836d00011080525dbc7c030c080116901f11c808c0800419004e348054080163319ad1c808275a23000781000029490a408078080076d1895d080320582d400c44dc8440002074e60000c080134900e1f8806c080077995773080947abcc8000e763f0c007e08002ab07ad50801c0806fbb002c28802c080692f000fe0802e046e6c000e1df27800580800bb70c3d98800e080425b005b1c801e8f81600028080094f116fd0800e0a5c0400183a146402404e2e84032e,
  0x8cc8c80002084e0b900004c8204080111517ecb480ca08000656c0b88804e080067902b26c80b608039dd00659081ba0800649094314803205118800582c49a8001808014750276d8806c08001390149a08026932dbc003c0e4b9c001c035ba4001e095560b000018805a101fdc003815a0fc004c240dec006e080004f080020908ac51005a3bf9fc00fc084a8d90000448322089cddf000060800e02b834000a080240b020610803c08004bd003df880064578cc00360803d19000a80802c0808ab50003f8800a1ddd44003e0802ed30019b880100800071064cf880b650b3ac02220801127027fc881ae2616fc00e00377d400485d7534001e031ea0007c08002e722a868801e181c74002008032f3000d3480ca082c15300067880380815f2b000e188034080010d75c600804a080af5700298c807e086de3500019083360800bdd01f8f480281e6804003008000f1030264807a,
  0x80485b002f14806c0f67fc029e080001d5898008050029720011808065530002d080320801a050cfa9480160ac5600080b7f0200090087550900008080240804dd700039880840bd9d0004e08c3fc001608006110067c8800601f68c001a2827e800b22bd424000c0800c95005c4c803208004cf0165c880940801d4b0523e08042080006b1190c4801a080914f001148807e041974008208005292d81d8820c03b03002f8080022d413ee0815015a2c0006e082f7b3000064807c0a49b7500000c803013ec84008048f8140070080013d080018d00bf95014004fef4002a065a580064af2a5000060453e4000809f32c0040080095f0126cc801a2e72c00022080266901c0748026023d70007808015970e4d40800c04827800100800a310dace8803e080290508582c804015201c0026d067c000c4a29b2802724c6a8c011e,
  0x809bc5000a3880b608006fb008444816809b1643000014823808085b7011d0c80b04af05400280ecfac004e02f700003c080025f08004070155e90006083baef00018c8066d13850002c1d2d78003c08102fd00026080420802351057f94801c0842da30001ec80860803ca70064588024082b1ad0003108006031c340058045a8c013e080009d08002570255a9040808176f30001088020033ae8001201d47c00160455e80038081bf73001ec8800a08012470098948110162584012008006070026d480dc4c8aec000e0924801000040801803e930009a187e9c0024080035900732c80140819171001afc8100085b86d00027c80869d3f6001500800fe9002ec080880805ca7014eb0800c0809e3b002da8802405f9d00006080045500906c80080802f7500367c8078098685300001c801e080800b006538803405dd2001820978a9b00001481740ccfd402bc080701900024c800608001b115f990800e,
  0x80247f0ef560807808009ad8e02b080160800133cf3264802a3b52f0002608019fd00d3ac807602578801260802c9f00a2b4809608003b3474d808078080077927fbd080545a4bd801e083dd38003208017f50040cc80065488e80096080029501d8ac8178027d440072ad01480158080012501064883366127f4007603f33000aa3b3384000c04fde40028080c56b000834802008055ed0002a4800a03a920002a184f8c0036080116900192080866faf3400120803f0b010f9080120806c6700775482d4080006b04cc14803c1067ac004202a2b8002c08053db00193080a008039af002430800608004e1921aec80020850449000140808208036d1067ee4801808086e90001ec800e08000970a56b0802208003fb0244ec80980806caf0109c480a602cb50045608000ad62e8b4800202d9800046080139f00255c802008101ed00092c801c08014a1113394801408e3f2d000034802e,
  0x6dbb04001e2c788800180809737010728800608005d50061bc80140804c0d0153ec808e080020b0348a880800801115013f88830608007ed06f79c84143f3934005208044ad00339080620800c11042614800403aefc00a20800f17087de08030080074f1c19408062342d94002816d8d40026080199300902080540803daf056168804c08006b9083a60807208005cf2a8904808aa3a1d800120f72b4002a560310003601ae7400260350f800060800281005f7480040479040030080079f007a94806e01f3d8000a08b0df50000b4803002e8fc002a080017b11a4e080180803d0d02bad0819a084cd030000f4809c0800fd1000e24808e0b90e8007e08041590473048042080047f0694088060080049d083748803601e8040032080698900030880186b5f180004080071f01d760804e78f6cc005432ce8c00620800e87049838802e0f96cc00d201ffc8005c,
  0x14e4b4001e0803929000f70802e08000b303d4dc802a08003370091808032080184d00128c80420800869098438805a0800d4f01a4ec804608003290125b8805408000fb08001150189f1001408002e3ae230880fa2a4e9c015609a4580032a21acc0090080059302228c827a080038b004b30827e08005d100682480640807e5500ea9c805408156bf0000fc81500fecf4006e097b52f000028803002e4f800280808f83000198804a0b72bef00000480286df11c001a22d5c0000c0800e5d4a7d8880040800bb901cda080060818f6d00030c80200800355004edc8030080136900ca6c80220800c5f0080d0801a0801229002c24817408005db01642481320380f0021c04775800d29f10f403ca0a11c0017c41b1680052080022d0ba84c802c080f3050042c48004080c8a1006dd4802408000b342c3b480060a4f10002608023b10e86cc8004081b26b0003248008081cd830002bc8018080457702f3ec800a3ba5580042,
  0x8037d501ad00801a10d7bc00640800833374e74803802d424003002230c000c04eafc0034554d9c002a08046d50262e0802408000e5080017f019399002c080115f007840806008005270929008084080063d08006c5002409000a03e154000212eae0004608007eb011c1c80503eec6c003c46036c001842c61c005e0800da30066f0804808005c9b88fc0801e08003df02b35c81080804f870002dc80321af9b00006056944001c0921d9b000024804e566fd000140879dcf000028804e3422e4003c083877900007c80720800611029b70801603d4ac004ecf205800380e44e8007e941c0c005403c5e40376080015d1f6ed8801808005170055f8805408001b70242d0802608221db0007e4816c08009f70fc2948104080230b0122fc8202080013308001610fa5c100d4080364d07a5a8815485e99000301721100032321484000408005e70056dc805a0c33300002,
  0xe6a6c003c9cc42c000e3867e0008808028d90d7a908054311538029c0800191b95690801808036d10006808024081154500011881cc0804df9001fe0840a40801400300801b7f0bbffc801c080451300c6fc803c0800599018f9c806c04a52c003608361b50000a8807408025b10652d080463b2e2400560800175117aa880760804fbb00180c803232c6a8000c081f4cb0001708088080003d08002a12d5fa100300800bf504c8c0802008007eb004100800430f8580026019acc007001b3cc01f8afdb44000e0801c450205c0806c23ffc8006c300cb0001605ad5c005008142e100150480900801aab00841480820805579002ca0854c1316b8002c033290003008000a30190d0802a092044006c11ae8400240800cf701298c806608038e304ee3080220801aa7023964803803190c001608000df08002230114f1001408043a9015f3880660800ac108dee4804e209ce00010,
  0x3a86c00f208006bb126f88800a080463901836c805a01d010002a08007270076bc802a0808d0b00235880380802f5100a9d880403da448003808006470747e8801e081c62100017c8186080958f001ae081ba36489c005a08000c70146588042080059500edcc800e10ac68005808011e7002148800239904c0016080a5a9002cb880f6080002508002cf0a38cd009e08e41f9000010805209234c002a08002e70e0298807a0bcc6a1000004802208033a300d920801a08003fb049b7c80460f5d60001e0807969005fc4807e08013af0099488008088d1800ba47d0d4008208004eb00b760801408037f7064d3883a2080f1b700043480ae0800d130040a8826408000c554a970818608000c108001eb07c9ad00dc080014b011bd480188142fc000608009253c5370800c398ad800209026180046080430701dab480268e2820001e45925c00a20800599c97d20801c084934300010880060742a4001e374ee00096,
  0x80001d0b2bcc800c12618c01ec07728c007e080d943007fe080c01aaea00020098020006628414c004c080016705be3c80c208042050160d88018031d48001008031210013f88032085144005408b6d3100002c802a03edc8000c026650000617c1140048080393d003994808e0805a0d02e39882d6081736b00242483da083e93300060880600ee40800043dda9000082fef0000700801ea115eee080260a216c005a9077e0003c08064a3002938806c49d270003a084cf850003b480180802eb700285c8012158178005a061ddc001808108eb000dbc80360800751003ca8806001bb58001a08001fd1ad31c802a079df0000608062ff000f7c80240801b2f0018d48036080029302fd708084091168000a08003010f2ea48036d56798004a50f3240034615c9c0086adf32001bc08006d3013a088204083f7670000e08202,
  0x2963400081410d40030080d5670004c4800c08910c7000044802e0801d7501458080ba08000e5250c8c80363ccd200090080019908001f7013c81009608dcf1b00002481f45be70c002ea2bcd00002193da40040b8359c001a0634e800d20197bc008e0801ca500e2f880a80b5608000c0800c41006c9081040c2d88027481f9c002ca0881f6b00006c801a080017b0800293040769001e080006103cd0c804638c43000120800a491f1ed4803e40a150002208002efb38e6c80440801b4f001ce4801624e5080026087c95b00011c802a0e1cc80006b216b4005a0800b11008d688144080ffc70027508046080063d002394804a029a7000b8080b303000ba0801a17606c009c0800371007da4814a0801105000f2080040716e800544389f000f003e550008c0810237000838805a080152930fe0c81ae0808af1004638815e71ab8c01e60801741107560800a,
  0xb43d0400226fd71000860ee49c0048081ca3b0000dc805208024c501749080a808003a1130920804408002b307bcb880160800ab500182484760f748000a80804903000370818a2c7a140086080a98b0004d080040807939006df88026080836500166c801c0801369003384800208001cf37f28080582ae730000e080007f30aa9c80a0170bbc00620800c310bcc50801c0d8eb800201f85d8011a0354a401a20817527000b4080b608006f12ea8fc80781f51c40076080b3cb0011588062b1d03400160800ae7423858804e1ee28c00602c8be4028ed918b002f408005fb078e28801e08008c3007c5c802c08004e1005c54801e031898002a08106390002e480b21d21a000385be85000100802149000870806208884570000348054080067f009a8480ac081c94f00036c80b005245402ca08007570f8f3880041a54100072067884006e30aa500016,
  0x846eb9000200809408001cfd0261883ea080076100860483b60807e73000b78804e2fab5c00545312b40088080011b0717b4803005edc4002a0803c53017430801e08040f90049d4801e5e8a0800501aeca8003a6cfb7c001a0fb71000580872e7d000060803208097d3002734804c0800b030015b4807a0800cb52cc630800c072b98003408000c708001670361b1006c08005cb1a80988020080067f004688800a080266501421480540f6984001e2494200002080020b0098e4800a08002d7009b2880fc08e333b00003080b40f271800d413cd80003c08099d700263881a81501380068080b9b7002ed8800a25ffa4009c08008f90ae0cc81b0080358d001fa482c0080206300bddc80c4080023b04e00c8152207c10004808005fb022100803c1a2f48002207e96c0008080048197628c80be0835107000048800cd81ce0001208017e1000ef48024c1bd140002c54310001e,
  0x800313055e84801804df7c002c65eabc0052080006d029cd08014057ef800541442c0000c0801079254b588052060cb400120800199080055100d0210018547530001a084e2290003ac80580800eb962b49480d2080134f0043988056084f8310000448004080653900051c801410e77c003c08001f70071e4800408003b35602ec803255ded800300340a80030066958002e0cc93c0086049040010045aa4000140804a4502bd9881625b95040550022f5c009c08450cb00039c800608005930f555080200322f0000a08018070009fc8044080c0d9009b148034038f3400060801039271da080060800257080038b02478d002402385c00320806ebd007dc880b20800067080013313427500320ceb6000220801c2b05190c805a447d3800b408000e908004c701fd4100441abc88000c08000a78cf7e080ba53d344009a080008308002cf023509003e59fa6400ea080685d0193a88054,
  0x8023830149d8819808008e9004e6880ca080006d02dfb48054080ba550043a4804408003372d78ec8106080920300e838803604e0240050080051b036374804c05a1d400260801619001c78801603a6a400321ac0f801aa46c4a402bc080033509ca2c804e042060000c030b88001808001df00ec888072080087100d4f4801a08016cf0455c080301b1f6003648b6758002a08021b303db9c80380d8c9400420809f7d000310801208001c1018064800c0810d530001fc800402d9cc0014081754900018480ae0201c8010c05505000b6130ea40052081d3650019e080380507d00016172c5c003e08001752a02988042095f24001c0801a2d0c2d848020086a4e300006480180809ef5000fa4801208021f502fb8880ca08002ab0150b480ae0802ff9036ca8800208000df099fd4803a08006c53e36d0803c0800e090e17c88038080103f001aa88004262ce0086a0801bd700750c8048,
  0x817f8300196c84b402ac84000c03e72400129c24180036080099b40920c806208003fd003778800a550dac002c08cad4005e08084110007b0807a867b440084041ddc01b0228cac021008018a70035bc800c045b6c0024092f3cd00001480700803b5903fbf4802408000df305ba4803c080262900105c80cc370344003008001b70f5a3c806608000e503a530801e08006bba7a30c8002180000d1a2ff0803a08190f3000264809e0801ba71b6700809a0800a8b00402c804e080051588983080aa0802fcf00871c811e085eed70001208002024f2c000c08004a96039a4801c0c4cd401100c1dc4f000004815008019450009d481743ca03c01cc08008230b5374807208075bb00292880060800277006b94800e0a210000280bb6b0001208007090063b481ca53432800704483c8006c08000bf1979408086a9f0dc004e07cdd8002808d3ff1000018825a3b3f840006,
  0x68edb8058408000e5011380821a08006f70057e4802c0a1854000a08000c104a520802c72c778008e08009ef2204ac8032085d08500002880040756000072081f277000324806e080020b01cf4080100ee56000141b81e8004001c4b800b636af9c003a0823080032080122b0066ec8052083a9550002d080620800ed102612c80100a18a400263d93a00034080295d0b57b88044080051702b0f0809c0800f5901db18803603955c003a03c8e803380257c804500825d930000f8802e080cf61003bdc80b4026a24001841b7f400680800593716bcc800c1bff6400b223f9280062080023900e2f4803a080037100477080381f4f20000a080006d07cdc480387704ac0076130b9000361d8dac00622227c0004617979c012608007454e6888806208f9d40016c3a3c8000801c8e8001c0bb17000c2,
  0x4d3d780020024c8800b80574c8000e080b3a500059c802e080057702961080029f1064005408003a9080051700bb7d0006176a88002808000df0800515028ed900180af9c8008c0801a690013a0807e094afc0030083b14900005c800c08017d50063ec801608018ad0069c0805602cbac006a01d04000bc080025f2a954880a607ca1c001808001a300b01c821208508870001e8800a0801ec70097ec802a080007f090b408092080163d041f3c8564080184d12ebac803003e48c002208000e906957080060a850e500000c80aa0839a790000d0800a036c24002a080138101123880362937840018085b79500009c80020802429000c588012080028d0faa2480521000013430f8080720346140026156f70002a0467a400220800025080049d06415900b02725480024080074527bc30801c0892d8f0000d880180d4bc800c6080150b185fc4804e08001d322c3808006089b2c0014080119b172ae480e2,
  0x2f1270002a080040701a70c80080802e2d000d3c801008002a50331d480ce0801df5007990842c1b87280004a6ee70004208001670b9f948066300de0004a3af36c000a0809df1000f48803008002bd01dc888014080266f003a90800a02df54001a053618000424a92000d4080e2ab000908800a080226703300c806808cd1c040c080872b0006fc8038080552b004b8c8070019fec004e08042530013b080c608026050e9b1480aa6dec1000360873e9b000074801604a148000608028970e9ebc800e08000e32b2110808a323b54001c080021d02987480b4082fbd50000b48002094515d00003880ca080821f0037ec806808df27f000074803c50b55c0070080004308000e50de60d003645bdf000f80802263000ce08078080021d18b210806c039e680480107068015a5db58c002a0800a8b004830801408001af08004a301ae790030080157f01dbb8800c08842110000508064a5a4880048,
  0x8000d31599c08008080611b0006b0800c08f738001c08053fb00876081640800a21039cc885b008000c50800139404299000e040564001808005993dadac800a2e6248004eb7d914001e029b8000204c2640008e080111503987c812c0839dc100033c80727ee2c8002c080095f00563080120951343000014801e080802100f550800c0800107019dd88006300ddc00964fe9e0000c06c1d800a26e680c000612fc98000a842e8c002a080013713ddf0800e0804c8d0020ec80043d3ee4000c0802d65026214810808012bf000ccc818c080044563dcec825208000490b8068810a08000650f4754855003e8140014080224f0bc944802a080074b005d08806408033c100e6d080080801849025300802a0800cf71783ac800c90299c0004783324000e022e1000241135b800040836a0001a080085f07436c808208010733ed048802a01c2b400080815b89000434800a,
  0x1f89c006e081bbb70002f880d65ea7b40242185f180142080011b08c64c8042080010f0e40c08044080024b1e1cb880040952527000030803208c7261000034801008005cf0e2614808c19b29c01b408155150008dc81b808006530b687c81aa03df180012080090702912c808e135d08002c1ce4f000b2080395b01f4ac807808004553555b48012740298001208239ef00006c803e09663b5000028801c080c9d9001200803e080038f02e5a4801e08008db159de880d008005650607688054080016f109b00811a316ac400800804bad002dbc80603b5e1c015699a66002b008006bb00b700802a08010a53cb3c4803c080983b00030c80a2080065308edd08032080186700101c80a20fdd0800e208007bb0077c481ce0801bd9012be88020080b50f00021880460800d3f132c3c80680804dd700a27c80460802eb7031bc0802c080e4cd0064e88084080366b04ea6080540892cf50000b880a00804273007278805c08003592077408040,
  0xc5af24011608006fd02667881d237fbfc00140828d1d00014c80420802ba90007b880a80800cc700167880d0686e38000c7856a0004808fb459000030801e095ad3f00000c803008003fd14990481468054d802f234c0a400060477a8007e01bdbc00180801e6d0042fc801e090bd270000308032091b74001e08856db000070805e08001a30937d4803e0a5188000a0815f9100014480780800e8f3b66ac806e0a4488005e2049cc0056089f5050000b0806c08026cb0b0188803008ea275000028846008004cf0624a8805a0461f40018d17e94003608000b3768df8800e0805197007dcc800a08108d9000f188042081cd1100014480240801159011064804e43317000140893f8000c025910001e080156500128c80460eeb7800140800acf4c6420802e197cc400ae0800551003a38809e06aa8c003c34e3a400060301a8005a11ab2c0070,
  0xd8e0b402f808011c5003cb481bc080052fbcc4e4803c0e406c00620802a01006548801204b24400160f13f8006e08001c10391dc8016080013933aad0801a85622c00960801b73006a90803a0802d9d02298c800e0804729046a808028080017b055950802408592510001c88078082508d0000a8805608001c922194480121516d800a2081680d00032c801008003a900551481920950a0002a235194006208005bf007bc8800c0aee9000120cb1a4004228e9080024080183b009e80806a0801d4b00a35c800e08009ad00f77080460800f171ba1048038043c9c001e0807a11001298800a080062b00e664801208002c5127260806008be60000808000c107c990802a0800f4301801c8328080064101c17cc1dc06c284008e1a2ae800020832c4003471d36c00380800071026f5c803608066310008508018080380500db2080160892fe300003c806e025a08000c08000f107bec0808e,
  0x82d1390000a0800c080d1c3007348803a080548f002db4802a034c8000020801b41058d5c800a4630c8000608018ad0013748008080c551004034806428b024002008028c10025e4803c0810b2f0001048022c4e85800900800b993b4588803e0803c4f000c1c80b803633c00121d2668001e081490f0001bc80a2080035f035b0881dc080023b0be96080489074b0001208d464004608017cb0535208014082b53b0000c8817208bbd4d00003c806808083a7010484802208427630000c0800c08002ef05a7088048080db17006588800c0800eb700540080d8080010108004430199b104100809665000550806c0800277080030501f3a90042cc377c000435577c000c080001f15e76cc09808276df000124800a088e799000090805a080006d090c848032432ea8001c0806d0f00e2e0804408043a50019e8801606311403320e3248008208000a71240d4800e064798005a0801069001934801c032e74001208908d700010880b6,
  0xdbfc8002208032cf039c6c803808641c00160806253005b688030080078d0037088006afa97c00080806695000464800a057228002a8160840054817e84004a336b780088051258011c0800493003da0843e065c3c00540d9fcc0028a053540002316d1800285b9d28004408132cb0012d0800c03c728004c08022db000960805408005bf00346880180815d850000a88006070f2c0008080013701150c8030080d9a500035c801618be20001e0801dc501a334802a02a0f000120807dfb003b94800c0800d0f005a6c806002bc140044080034700c994803609bc200012080025136d79c801608002b33bcdf080f216eba400720803aa500420882160a8224007827514c001608000c1018b40808a08008e90023f480486109bc00240818e830001a48030080023908814c805a500f4000fc0377580158039f88045c,
  0xfd498001653eaf4001a080ecc3006b08801e0817249001ff480042ad074000e09eab800882e9f0800448225c000ca3e8914008002329c013811bde4018c11c18c00b2080285b000840824e0cb4b2900000480d818af840196062868013a05dfec00240802bf30013c4801c036384005a08007794d8f20801801b6f0005c083f3800280800de500289880300807825011a7880120806b57003cb4803e0803745001f88803c4703900094021c7800440807673011540800a04f734006008001f7063d5c80300800af100176480b65c0de001bc08031b1004bb8818002e348013220bf540024bce03c05280530cc000a080b4350049c8801e046b2400120ffee80012519c6c008c9d4eb4000c0802653002cb480060801bef046318802e0801e01057c0c80187ec864000608020b90009c0802c,
  0x800ae7032e808024080024b0212288582080d20d002cc4835608034190083d88018080028305b1388054b8f490003a0c707400140815bdb000424803008009fd05614c80221a93d0005a08000e3080044302e62d003e042ec00018080051764b85080100800ffd0c6450800e08016f70010848004025c5c000808007bb2d01cc80301e7dec001e08002231a8220800c0800a8b004ee880d21def34001808136250022e4802808058a300b0c4803808084110124e4803c400b8c005e0801b65002040804e080041b07e26480265f29b8004e0806f5300637c8022081ca150009a8803c458400003808009c70d0c9080ae999e9c00d80dabdc03c61a94b80130153fa8036008027c103c7c880b60801bbf0141ec801c28e7bc00240861dd100015c803e39e810003a19f56c00061be790005abc3fac000608001b71bacb080480821e6f000360806e0800b7b1db4d480421feec00054,
  0x8000ad0538f4801608011ab014e98801e5de1cc004424bcec004e0b0030100000881600800a57189f48810e01a9dc003032519400020907753000028801c8b3bf0003c758ec800381852e80024080030512fac080ea06302c003608e1800036034cfc001e24f418003001bff8004e01c5ec0016080002b080009d08e71142a6082d9fd000a44802c01c4740006080597b000d0080100bd2a000960872d1f00002480320805e4900af90807e069f6402d09735c400160800e870be24880da206b240162022b7001e408022250954788014080025947dbe08018a4707000060db64c000a080010d080015112a0510002044d7c001c0800d4f002a3c8032083a4d10006d0804c0999531000018808a080b15b00708c801208004eb225060805006f040001256708c007802306c00647323240002080a6510026208004024498012c,
  0x8005170bb4a8801c080094d0f2d00800c08ed4a3000048811a0802047000d74815202c9f004022d340c0090083606100019480700803037010854801e0801a050008d0801e080019900f51c801e08006f749a448802667f7ec003c08038dd00516480480811de500011c8010078a140012566c400018080546d000db0800808000ad04718080a008027ef00294080c8080022302afd080e8080078b00486080600800685033d20802a13fc2c004a0802807057548802202bcd400d4080d0c10002bc805892b3bc048288c3a8016808002a500d6e8804c08151a90007b080ba080cbb9000b4c8056080cdfd005f50801c035a18005608006470ae2ec80400517a4000c0801b590724d4804408d544002408000e3232fac8040066a2c000298d140000a080023b1064f4801e08000650249f0803e08467b1000044806a08002bd076c20800c833e9805b408003972b5b608022d1037c0042080201d00a5788032,
  0x6cd3b80132041b640238696b3400120800043058980c020086bc000607b7e8000160800313006d7481f2031ad0015e080189d1bdde48060028cc400b209db90021ca72c9800060802d7101ec9c80567027600006080017b08698480a2042410003026be7000a0050370003c080650b0039a8809008296a70000d88008a465880082db3144003208002c50186e0801e0801b8303390480420886e4b00002080e82782b0011004ebf0000a0ac760b00000c80080803413000604801208269bd0001a880540805ae500ef0083900828d05000e208028080958100045081263e535c00d8080401b002ebc80505a4a0c00cc080d48d000fa4807e01cee0007208046f9002b3c8138080078b00b89c8016804420002a06959400062aa080003008017e10361e0803c08009eb001cf8807e08151630001448182080c4b700174880ae3bac1c008a,
  0x221e6000940802e1f040938800230dcfc009a125100007469467800181adba8004208004c100431c801e0800fb3002a0880fc34699000940e599800f00809cc10016f8808c072fb00022086a70f0001ec80a408024d9000ae480540801e3d099d84801c0800fad01a2d4806c0801543024dbc8020030aac012605c0c0000a080152b00917480083f13ac0028080074f0253d4808a0800101080038f0762790002ae4de400640801f39033da480841fc914000805166400820823b001520944cdd000014807c04b86402c4080371b000c0c806008116590000cc81ec08000e93d2444800c05a90c001a02d59800340801a4d027060800834b970000c44f4580090080c27b000158802408003dfc2821082f208018e5167cc4800608052e501ad6080680807d590001f0804e09200c000a08006b9553da08020080035b0151a0801808010fd001570800a06279c0032,
  0x83ed07000384801e0800dfd00eb508026080489b00094480240800119080064d00ceed01fe0800cb9245960810808023830c92b08004b99aa8002a0800dc7069d2c801a08051c1030d4080340803d330030d880120819a0b0006cc803c08008bd0033548012080017b08002ef045f1900420808bd5011ff480080802cef055cc480d87baa2400180800be90491cc839a08004eb0057f080064a9afc01560827b3f0000d880d202ef740030083dbe300003c8188354c440006025b58001e1d128c00160800ac10060908030d3f230003e08002c500814c80a80197ec012405f67c002c0841b400d21234c0012025b08000100800ad90046e0801e0800dbd271c8c8020080831b00049c80580935db500000c802001de84002816d6f401340232c4016c0814363003a8c80ecab934400a0080405d0003b4802a080023326c118803681282c00d8080015b00c6fc81ee3b0800011e0803acd0524048032,
  0x8078dd0007b8805e0800f4f00bf4c801a08020a10028d880102bde68006008000e3373098804e09bef0300000c80180a335c00740807a7d004724801801e4ac0012044e3000d20800c89001f7c837c08075d1000aa4826c127e6401480800c5b0052bc819808008e9004dc48056083a6e500029080040800493009048806e8eb8bc00343c639c0062081e1430000e0800c10100800b40800fe9001360800a080187d127c4480a4080e16d000374803a0800a9333e4908026080058f0813bc803c0808957007ef4802a08005a7398db8801e08216b3000614800a08cbf800663dbf9c001a0590d8001c08001eb03c090800c1c3e7800020802ba90a4bcc805a080042701c720804608054eb0002dc807408c892f00001c800c1f6c9c01420800655007d10847c08000c1022da880cc0488c000120a1b84005a0836ec9000058803c08140210017b0808208001fd00833480c016152c0006382f20005a,
  0x8002ab29a78482c8080696b0002c4815c0803c8904824c822803720c013e01b82800363e235c0008080138700a9fc80160e1330004aaab81c003c0802ed3007ba480c407ef0c0062036458000c08008ef03b62080360793b4002a082f1f1000aa0800c24cff8002a023d04009a1a358000420800cfb01350c806208007eb00293881720809d310007d480260802d3b0005c880400812b3f0001c880060807eeb002bd4806e0316a0006c0807525000548808805a648000e08246a700010c805e08008831beca080143921f801f60800fb50041c483800806e9300b6e481a20800233013ba8803e20f06c0016b6a1e0006e08021f1000964803c02e49c002a0807f4b001a98801cbb5f000026080698301c71481ec732014000a2f3568001e08002f5080030502b0ed000608073e5010c80803808004d5541f908010080089f075030803c080247f027c18800209a60c0006,
  0x4555ac007808000b50800269020b65000a0390d8000c080139300fb40801e0801cf317799c806c05d8640078080061103a404802a08000470f35e8800c027990002a5b7094001a026e5800341b612000b002c800015a0818ffd00039c801a08003050066f88030081f3e50006e880060ff4fc0010c1be34000e08000b508002e30475f10118bcc7c0007e080357b0308f482e4080085d08fd7c83a008009fd0283748014aad284005408001eb00d5a480763dc98000780800d8d7ea1d08012080195b00759c8020080727f006874800c27104c007008c6a8b00009c801472b4a4001008031a90047f4805010b364002a12b818004601e27c0008080065b0437ec810648fc90007a558604002e0800049080028d033901000e08014710e0474807e08311cf00020880c002f2a800a60800c25028aac80180800a81007a048056080067901484080700800f0d02dd208044044c380066,
  0x800c83006404805aa612d001a408001b101afc8809412a680006e02539c001008001c9019ddc80920dd32000d80800c070064f080f0028eb00022098d27300000c804e033cf0002a085638900006c8024080049307fecc802008009430023bc807805d34c00161418b8002c08003fb08004fd00c02101145cd77800c413eed0009829f740011808003b300c3908030080152b0d2c308018c02d000096092b66300000c805a083f3c1000420841a0800a7f01257c808a0800653005598806c08012793ce100800208039bb001474802808004fd0205a48006080368b002a608002499f940018080179f04a1948024089a1c002a7fdb700042030a9c00460c36c000ec028498021a1757ac0080125f5c005206de30000823d700005219d8740008099f3400ea0802ce303da98820e080007f0800283035d5501a6217d5000fc0848d630000f8819e,
  0xc19b8003a080a81d00c42c806e0800337004da8802208070ab00033c800e74a118000464dfd001d408002c507393882240383000022080cd1f000d2c802a08007bb0d3c688072080038b0130bc80ba8d7dd0008a02d18c00140802441006cc480f60800dbd0030c880fc03c050003a1e1f74000c742854001204fd4000148834c8000a7c523400380ba5b4008a4bc28000100800f4f0247e0807408006a301a55880720801951054d6480280800e750507fc8020cdbbe4010c0800db701d214811a0a4e9804260804e170004d480660647a0004a080097718cb1480be47f07000061213d4003c080065b00e8a4800e080004908000532e24f100346ee6c80014045a60004e05ad1c003c08000ef215a94805e0800161080018d0a6e31018c0812c770001f8808c080061f0341e0809c0800067046d78803c0800c110ef39080467f7f6400ec0800223310f9c8054,
  0x5a630000c080629b017958801e08001f30dcb54809ed138c0007c08143d7000e58822e04bb7c020a082a8f90000d8806e080043fc1f0c48462132c38003c08038350142c080040801cb7018bb880481bebf8001e0800f470e9a0c803608022bd129c00802c237b080016080085f01845c80200800515002e1c8046080003508001a50838510032084742f000304803c080bc77005614802e08002ab029bc8803606a26c007403719c004208027170144e0807e07fae4000aaec450000c08305510000d880bc0844701000500805e08000c10222b480e021304401ce08256e10004888028080026508bd5880720acaabd00000c813208014a1066b7081ee080b04b0002848042080b33f0005f08016210ccc002a0800509004f50801a01ab6c001c08003471f6be4814c080220f08fda481126d876801b211a424000a080b729000c9080020c4bbc002803a5fc0086054e50002e0824dcd0001a480b6,
  0x819e2800020af834000c0803373000a24804c08000ad01ccd4803e080058f009088803c019910002a08020b1004034806008e60400ca2710c800f815711800b83b1eb8017c0552b001960808cab006e4c813ac5cb300012051dc400460819891001a40803c0414d8003608000d32c0c94804a168ae800220802ce3015d2c804401ae3c0004a09284006008048f70004748032085d84b000050841206ee8c008c0800335008414801c0800509a1becc800814615c004003056400ce08054110008b0807808b695700004080100800653004aa0807e08004cd2cb3d4805a08034bb0004b080140a26e8003408002bd0af0e0801208004a900dc8c801e08000a708000b3040b01006e1c0b74031608001bb080066500e53900260d5a9c006a080016109d9f8804a0800f5b00955c80160800cc70a40888008590a5800182adef8000c08002f9057d4080180800c9d00259080a0,
  0x8002dd242ce880247606800048087c30004408030a9077db88022080044f4db3d4817c0821605000814831805471c0012080986b000b7880640859e3d000030802408003fd086e688014082f3570004a08042080c03700389c801238ed6800e41206b00468731560006403a938002a080069d0c9f54803603b29800500800397896738800a03dd64009c06147c002008008db031c3c8028264ffc00620800b03038888800a547eb4001e08004270106f8805a0efe5c005406d74c001a05a5c8009a13a274004202c10003060806817000e64803801dfec000c0df75c001e0807f870018708124080007108002f5179a190132080166f03ba24801465e4ec002ac84328000a15acec007a05840000301ec160006c338c680064076200000c08fe2c3000018806208c2ff9000014817e0800af3002598829c027fb0001c,
  0x5dcfc00022361f80004182fd000387727c0002a1508cc005808290d70003848018080017f1bf2ac802401db8c00e0080015b4ea31c80222db94002460db81c01ac59a5fc047e080179b029760800c08013d90175988014080519700c260802a03cc2c003409957d900000c804a3871f00010b918d0003808001cd00e74080820876cf10000b48008080069d0e61bc811203730800240804a1d001740801a3f8bfc00100800175050ba480080800bfb0dd7ec80060802669001070804e080026b4f6b1c82640802051123dac81200815145000634801c08009ef012e9481ee17db48004c08018c7001e008230080326b061ee08036086acf9000044800a080467b020fa0804a08002e700f124800a0804b130055f88072080059580ad4481340504ec0046080223900db60801e080411500e9ac803608001190157c880380800cf1018718800ca1deb0006408672a700004880960800241035ed4805a,
  0x80006502c070810e0276e4004208000979f1a1086e04e51d0004608043e1018edc801e08db3b3000018804489e120008808314f5000450800e01b9bc005a0bb700001c21d518000e0bd62e90000048046080a63d000720800e08005a701ebfc8016080010718af38802a0820ba500006c809e08003e5003f9880a80eea78000c08035c3000460802806e3700066081f825000c9c80320804a03001ee0802a2284640024049d2c0036081af8d0004b8800a0800125080015103141d00801b557c014808002a1005e74803e080033d9e7098801c0807d45009600802a16b81c001a3b24f801ae2c5b240092083caa300008880c408002871b21f081740800125acc6388246083429b00005480064ec0f000085e27a000ea0665cc0172080336b004158802006dec8003c09223000107b5f700032080760301acd48016080089f0039c080140807655008128801c080134f0385e08012,
  0x80017500f9f0804a178aec00160f4290003e0802a730bfb54802a08001f7017e4082260dd9f400500c22d3d000004801e0d38e800ea0802a9d004ab4800c080265307914480280998f4003e08012af298fa080b29b2bfc01ee0cece0001006ae0000320801039280ec4803a08001070800335032149000e16f7e4000a0802acd01129880d203e49c00260800cb5004a38801c08c7f57000030804a060cc400300800239361fdc803a2abf5804140800fe95ca3c080240804337003558805a084d3630000848234123b7c00268709b0004809df0000424277d4001828b05c0016080109d002ca080181469700038080094300f08080180822c210003b0807e987f5c002208018b300d53080200bd790000c080022d16ba8880fc05e640007e08003011a95dc801e3090f800d60800abd6d728c80143bec0c0030a877a40094080015d02d21c804e,
  0x80031303410880240800355060a9080761800fc032ab636d000389e4fa0043e08051e301660c8046080007f08001511f1e6900140d5430000a08024a10177b4800208003ad005e28801c020ee00036bf876400060871c39000078806e0801073145f64801601fda0002a08001f70074ac800e4d063000480800469102f208036840464001c05a864012808523b70001dc801008a5a85000024800e08002e71fd110806a0800cb50035648326035cf00076080183b01905c803808024cb0010c480062b7708000a0817843000d5c804e01f54800321dc86c000408001519598bc801a08003d1080045d00aee9006a511f8c04140a60cbd00000c80920803ab70007e880d6080062f2252dc812611c7c000140804ecd00a5588058080550d0333d880140800665343b40801c080109100d42880d40a1ae0000c107b18007e080159b002b54803408000e9d143cc800e0d1ba802400f3b38007c,
  0x1065f002d208000e304612c80300845d430002a480340800e5d00155480fc08003df0071dc800627f480005077b2a0000c3afd68003c01f310006408005fb0025f880848f9b800140080008387fe0080c009a4800388ceeb3000065195f40008081d72b000364801c08009f5981264805a0805fd50080e880500801d71000f28800c02b1f00058080042d01b30081220803277000fdc828810ad5c00723a24b80046272574006c0726b400808847ec00220800233280f20802408000b50b572880cc08033a1091440812808082f900b4b0818a080532301ac4c826c081d1bb0001ac800c03071c009a100005936a488800e05273c002408107b70002b48016080038b0bcb38801808014b100b8f8801203ea540066266ef8003806b378004605d4bc003e080c2890003d081a204d9f400a408017330197548004080079f0a9014801e0800cc70104408074,
  0x69b67400100805c05007134803001aea4005a08430eb000228828a081447f00022482800de92400900805c6f00240c803802a49c0016080021d1da948800808002ab0269c8800c0801c09095ec0805423a418003019950800060aafa40052212f280030b0089800661e00b403920801877028588802e064794000c0634440050080c1bd0004cc8012c34100000cc197c800420808ed30005e480340801fd30009248162080102b468738804e05096401d608009f50645708046080424300720c806208003130083e0800c4cabb8002e0f5de4002c1cd5940064080281306431482f00811705000d04801c080024101751480060800d8b191b988192080015d08002a502a60d000e08009adb18ae8801208071ad000cf4800a2e6bf0000c0831319000498806c03a08000aa5ebde400304df314000a08096ef008d1880020828261000cdc804e08001df186a788094,
  0x1baa58001808000e30dc09880080800301060898802a080b25b0013cc803c0b64ac0036087ed3f0000208036080004f08001f7073c0d002e09a8eef00001880540800d8101cb90800263425c005a0c9958010802403800a208001cd060964814233cf6002ae5711bc01bc0800a85017f2481c2082b8490000b8808e13fa34006008000f117d5f4800c0851913000054800c2a2c34003608003010361b0808c08000ad08001e70519e900dc08015c5042840803e080e84f000e74812008021dd12916c80220827d4b0009c0803803301001322702240004117b4c002a080002905ebf080183f9660005a8ef86c0012081d3cf0001088006c28a6400380b1e5c017a083738d0000588028a688b8001208001b110c8cc8012582300001403701800100d2768009c7d4d8000480808a770024f0806c080011955de0880e621d57c005ace439801ea01c764002c,
  0x803d970176488036080006108000c1096aad007602d6900068080195b0468e0800a080223900dd4c803050550c001a57db2800340814c810000f0806201bee4002206b59800321968040148c5691c02060802ce1001528818c0801bd10b177080100ed3f000a20804e5302d78c81d6080321d004d20817208004ff00b6348006054b700122080eb39005e6480700800eb7050e74817601e020000608005cb135c04801e080028100ee48803408676b10001508020080116f00aab0801804b400000a082acbb00009c8056083ae6d000040802e080a5a90005dc803608010514c7dd88012080314300eba480b01265e400d608013570020b8808a032c1c03900802beb0040bc81b60800a935420b88120080015b08002bd03d27900d24ae16400b65f6f18000408395e3000090802c41c218008408dd10000408001c900e1488026123ac400160803b1b001a10803815f4000108391e50004c,
  0x5fa5400060854dc30000c0804208008e900e9ac802a0800c11019f98803e080335f0013dc803a0800b8d0e8d888050069d78001008008056a44488060080064d0927a880680291b80064080017b080025106eca10276093efe900000c80d8119d84000607d898002c080048b014860811e4c70ac043808002e700b784806e08035e7005ca88034039450002009fafc3000010801c40bd080020083f9dd0000388006883d6c00160800a6f0574808038080540d001f1080d208021b5014644807201e058000a03e8ec00240838a1f00042c804a6d28f800420b15a4004608003d7026dd88020080020b1b0ff883840802089031c408082149a24002c30ea3400781cec5c005e1ba57800180841bc30002b8806613665c007e078b40009008004cd00ca20850609522d3000014800c0b459c0006080263b009250803408036ad0027d8802c080db1d0005b0803a0805345022044801a,
  0x85f88500003480540803ee100d34c81f00800e7502a81c804a08007cd0096e0803c036d8800180293c8005808021c7000708803e1cb58c0010080016f00ba84801e0844e1f0000908018081b6cb001bc080740846eeb000368807c6e9760008c13bda8035892a4f8000e04fff400160a5210001275a97400083aa174003c05fd5c001e96354800fa19bedc006e0800e2703e008805408004fd062bd08058b477400024beff98002c0800083096e20815c0811861002d28842c045530000c0800fbb00845880120803e81001ae4800a08017e90024c0806e01c184004008189f5000b1c801208001f3007bc0802a8c0c64007e08049ab00417080842c2d8800780800fa1025a58801e0800ed1653574801208094010004c8802a084f02700003c80aa080f0a90041f080a082a190005c080067f002de8800c0802acd0030e080c402677800a80fd578001e,
  0x84755700003c804e080a8c700015080ba09851c5000024808008007db00700480be08002f9019c20834e05cfdc00200810a030001f4800408000b50e57648014085b1bd0000ec804eccc81800060800d0f36c03480040802d7100b55c8012080016700b7c0801e7b7f8c006e080121f18c47880480a6f8ed00000881980801d3f03a59883700bdc1800020e0a04000a08000c7080018d1266910020080064903a0f08018080009701a08080600800083080008902b541002e086263900003c804e08001c1669c78803c02bb900018154da00170026d400102080671f01591c802e080b465000360805a23b50c00740800cb3003cdc810230c4c0017897c95000425cfcc4000e0804531004bd0802e080082144ddec8072080195100603080120801591001f148020084f92100007c80040472a40006080ec690019f8802608012c1002494805808e000900003c800c04a814006c50409c009608000bf14bc2080a2c9ac2c02f0,
  0x6d5240002080078b0595c0800a1cdae40024076f140084080016108005b30203dd0126329490005602bcb4013857537404ce080305b005828811e10ee7c001a080386506492880540821ad500074080400800f530822c081a40804417014dd8803c04e6000056090389b000044800c0835ee5000064801c0804d2901c4c4801a10000131e4810800408a498d0000488050080022307f3e880340a8840006c080159b06d608805a3ad2bc00d4080059910861480180801e8f0062448004084e39100039c80060806295019ff8804a7467d4000402784c00480b88540018db963c003e033c700016080105102dfcc82ba0801fb50415f0800a08023c5093bac800c1acc7c0038bca07c0034080178d00d05c8090095203300000c804e08080410007b0801a08007d30021148016080564d0022b080cc081737d000408800e0803d370007248004080013908001df00f805006eb15b880012cf36040064,
  0x44bf2000020801a4d000fbc801818000170baf14803408116ad000d5c807a0d1750002408009d99b5a48804808022a3036998805267bad4005608001911e6ed8800c05a190000c0804be3002cc88064080010705acf080120800577003a5c81a41c320c011053fa440030352c9400340800095062f4c80248836a4009608019ed09d3f880742d83c0005815fc90003c085a33d0001f88050041a580118327f1805421661e4002859688c004a6a5b60000c08000c76c96b880240e5d800004081df990000d8801e0805dd302b9748024045114003241ec90001e08118cf00017c80580800751005cf480d259130000de040d1c01da4b7f5000328ca0a40018442f1c004c080023b05bb9c806008c3ac000e0ec6c80012080041b135fd48012475f4000344b1a28001a080326b00089c8066080132d011878800a,
  0x89d40500003c80260801e4f001580807008000c107d0a08032080037102b714801e036100008e0800c41001d1c805608007b5008878810033e9580134080011b24a1b081f252234400fc0800dd34c579c802a08d5857000020800615818c01128260b003203c3d30006013ca90001605fd6c001a080629b000970800a0808413000204800c0800aab2cd8dc80a2080085d021ba0807408016f7005308802e8c3634004a08026270026a8801608f8a40008081e6110000bc8010bacbf40072080373f014418803c026af000680805fcf0007408016080023908003f102a21d009e08003c70cbeb8808e1dd834030608038410012f080b00a1750004001fa70001415572800240bb5e00018c7cf30003c0f72e800700800125010608806c0800017080047f10140102583d1a900308a4edc0002406a1f80012080399b000d6c802a0800cfb5115808016082933900015c805a,
  0x55708001808ae68002e35e56c00901d8164006c0804de101125c80e40801acf03e1fc812208b3bbb000028808a084504300032c8022080125f00eeb080c00801c090525f08032081738300087480240800c31106e7c82a60802c93000d78805e7ed14c008a057dc80174081ff19000120815c08005ab030048804a159afc009008010a5481ccc80720800119017bd080b4084a10b000068802a114454000a543f000018165810002c4efa1800240807f8d0017908018084654d0002008058080008b8de19081160804eb3001c3c801004f44c0290520b34009608556690001188054026170000476c428017425422000020801b370d60dc800a023aa80008080325d027cb8810c17fee0006608070a50015cc80182710a4002608006d35c4508801e583e2c000c0801499001de48018083d80d0000a48006080429101176880ae0e3f3c001008dc91b0000248060,
  0x6d07400140856b1b00017c813608003b916d55080a8080062b059fa08084a372f80144080220f002c70801a080ae230001f480d65013f00068143da000522c5a4c00266fb1b000600982f0003a0800b2928cfd48302080268f005518802a0800b8d007de4801802a2e40004161f1c001404073c006a0800101013ef08068073a20004c0801105031c38809c08079d5000e70800e01b2fc00060800175022c28808835d79800c8080067f1773e8813e0804a5d024e7480e808017d5000a8c813a0d4fd8003a059364003e647bb8013e08652df00003480840800d3d0016c4800608000b308000c7027629001608108050001ec8006093f9000422fc43c008a08010690018a88080080185510af1882a60834b830003ec83760800025080086906750100242ef518000c080300d010aa0806c080015b039be880aa08ef940004080080500f45c80080804e0b0225ac800c081e9df0002ec8006,
  0x2bc2f8003a08318e50000848036080234500a5488066064164005a083f7a30002e8802c044780009c2c0848000401c140004a86648c00e80801ec1112fa4802c080a3e70086cc852208024050289c080a8126970006c3b91b80072ad6e6400247aaa8400460b1360001e89f3ac00cc1db11c002a08a0a80012b99e7400960942507000018806c08000c50dd31080c0061fb00024080030516b018800c267e1000080801727000f2080280801faf12a230802c080011b12f448804e0265fc003c080f0f700175c81c005cf040078039d740032080405d00a9908006101b3c004e5778e80006ad75840054126b7400240800f672867e4825808002c50064e4819245026802ce02388c002c08e555500004c800c10bbbc003a9e8b48000c01ea800024080100f020c88805408c0c070000308006,
  0x80565f008ea08006080206300d4a4802410b89c00060805d9501e8c081028749e402eec79f6002b80802b69008150801e080e1c10029b4802403172c00400800a1310608c800646eba0005402f388006e026644004e08000f11fbf4081a20800611060054803203f9f8006408001679170d08048080017b021cc0802a08010b100525c80180819469000a448032927aa8004299fecc0060781504008208000c17e225080120800455ccf084804a096ff800a016dad801ce1228bc00180815b770002ac80540801b471291ec805cd51cc40036169f0000b80a2e10045608018f500420c80b01f7e6400462e393800540350d0002603e95400120800313005de0809a120a2c001e08016f7006d508026080de9d001c8480180803c430086b4804c0800d876105e4803e080244d013fa0804e0803707001c0c80a21a150000d008002a1007da08014,
  0x8034450525988204081548d00290080be0801bd1039174808004843c00d20ad920021404a8c8001201b3cc004829aa8c0030c382ec002a080009708002590cced100da0800e6b02bc04801c080002f08003d705ca6d003e0800e212d9f08802471a820001699a1c400487560b40066035508003202357c001e08005030bd578801e282be4004e520f6000fc081241b001898803c08009eb581a70801c080003504bd6880ba0573e4000608006b90030a8803808098f90002088066082b67f00067481365c8ad001e008075d9004e9081ce1cb03c025208007571930b0810e0804ce7025164806604df5800b40c0a8000142ea10800460cdf8c0054d313c400800807bef0004fc80780b7cd4002a080da710001a08006081f10f0004c4800c1cab54001008021c70167ac801a328198002408011d105d020807c08005cf038ef8801e08000d301afc48026,
  0x67af400cc080008b080016101f1dd00785635d40078080028700e9f480021f32b8001c0800e59002160801808021a1001d708134080025100c2d8805208126890000e4803c0b23140062080063d005cf8800c51acd0001c08011270018d8806e109d84002a09ebc59000008804208012970f2414802a083ce7700019080ee27c83400980801d5300233c800a080006d08001390beb91001408039790166e8803c18317000cc08059750035d8800a0800067028374800608007c300a66880961d4ad40246072de0045608016130a95fc80020804045002bf0801298cc5c001641f6a0000e08abf6500001c80d267bee0004c030be8030c0805437000db0800e080049d468db4800a037ec0003808211bd000170800608035bf023e9c80163561d8004e17262c0020080095517cb0c8024cd1e0400407fad9c00120819f4f000e1080449b19f8000c080b4e5000cd0805a08024f50040c4817a,
  0x80305500066880280806f2f01a928803219247c004e0801a3f02d96882527459cc006c080015b0ddc0c811204141800900808d230077e880960802735051e3480020472e8001c0802629002cd080480279c0002612211c002e03154800b008009e3042e78802208000c505daec806208002231020108454719508003e37612c001008032cb00357c802ac7cf6800800821eab0000f880640250b0003201ca7400d2080b3a5007d988010080172304f3388090080060d00f64881b224a13c00b408001bb01e674801ccd4c0400180800d2d04fe3c801a08007c90037a0802203c324001e085dcad00006080142e5d58003c068c80000a08006fb0ee44c801806357c0042d650a8009c2aaf8000960800aa924930c806230437001680808a4f0002c0848a0801b9d02234480120c5d18006008007610614288032b189e4000a0eb110001e,
  0x3277401661fcf80002697eeec000a08005110259e08018080017b020eb080140802e37008cf8806c0806c35005ef0802a1eb5fc001801c54400ca08004eb069168802c08c3fc700008080280802d7107713080327879dc0072c0995800040803af303b82080507762c000581dca9001f4969218003a0886d4f00005480b60bbeb8018608000df0337848004080006708003df0361bd00320dcb5000105464b00020720b90000c037318002808013c31e1f0880c60802ba5001e8480f29b342800300e73c800ba1855e400040801c090018cc807e04e240001808001198b8cf0801e7c78d4006e01a82800dc080563f003cc082e208005ab010644800808002e303d3e4803c4958b4013048c7ec01c4031c9c004208130af001b58800444838000b408062830007c8803208006230a299480ba08000e52d8fc0801e0828001000064801e,
  0x872e4016836f86c00640255e4002a080a301007128802057a988004008002ab031b18800e06b8f400460807f6100a110803803370000400801c7304ed8080020802e2d06dacc808208139b50025c880120a2c5400120f7cb000183e4300000e088dc4f00001c802e02f7780086bad1e401360403b001f4097d6800646f9ea0038008036bb043ea08028080612d000390800e0801fe100079c80220809bbd006b708020068b10005837524000660800bc30027b4800608016eb001ba8804406f6a000340f29b8001e0800107080011b0b28cd003c0808951003f84803e528ae8001c0239100036080158302633480540801307070ca48054189b64002405919c00e02fc53c0048028004002e9a27200018037a7000260824fe30001e4801201cac000a008032c9038400833c02ee18002a25cac40374,
  0x800bb7218360802a1800007c0d48c802e06b9d000382d0e800030080127d003be0804643e06c002a16ee40000608000c104c89c808a0def6000180eb1d0008c7acc7800340800337004530804e0800a49018ffc805a021060006e08023c900082c83ea083fe59000130843e096a5a9000014809011c64400ba0b31a0008a08218030000d4800c08001c1080022d06aaa50082080258d0096f0803c296508001e03f2dc000c08001750681fc803070cefc003c0800e5900fb048002080021d069148802e0a5a7c700000c800c0b35ec004808026d5075744800c0802027000c8480080572b40076069ff0000c0813f61000a08804295d99c00062e987800720c179400500805e9f0002d48004080071f15b4e48006813db0004a0c06b3700000480a6080bcb7000930833e3a304c01ce080240b06b968805214f124005c2766bc00780c68bc0114,
  0x8008dd016e18802c08002f51a570080763cdc2c01460801c19000ab882a40801ef7014f4080442ed4f8001091ecd8000617c0c400b0049da40046080064901446080300987c0003e0800757016ea4800c09925400422af8d800060809cfd0004fc8024127ba402c414c79400f405fa9c002008cefab00001c80963ca13800581fb3d8008a08030cb0015cc800e0df448005a046024001c08000890356f4801e07293000120800c3100210c80021ed948003a080009d03d02c8054085ee950000fc816e08037030004b08374032f0800187bbac8000605a454000a08001610158e88032080546b001bdc804623263800080343e800dc08004ebbd85e0806e080d6af007324816e0800e7d00225880660d2c44030c080043f2e417c80580879b4100009c801e080009501c008800608012bf000bdc8008803b6400280890c2b00006c8026,
  0x8003cb00bfe0801e0800dbd08221c80d67e3f7800262a877c00060345a0002e08075a100c57c803c6c34bc00e608c60001ea0804393010fd4803c0ae7bc002c019dbc002819fa04012e061df000820800cf1642fe480620803b89004168827cba3c10014a08000a708001510b90e5004c1f95b40036bc5248005a05487c000608013f900c4688104156e900004080023b080049d0091090092b3563c004607f1e80012080116913ff5c805603c15800d25cb7ec001c0806bbf007fec800603d020005c0805b790009388028081d8cf000168812e0802c9304f4248070192d44013e08000592d25e083689d47b000420802fdd093134800a080a97f00025880120806fe3007c5c8002045b5000160800bcf12e8448002054aa0002208002c50088ec802a0800dfd393348800808034ff0073a880ae35015c00dc28c2b400660981180060,
  0x8001c91099e8809a09a824002a032190002a08161030003248026083dbd70000508012080029308002f90222ed000413c7040042024e400036080052f1d0a5481023ba8d0002a48926400080869bb700008c80ac1bda1c0174082c5a5000084804434dd7c00e404234c013e08a5e4d00002080900628c0000a08092d50010d48026080dc3100172081d8a8b7f000de080493700342c8050360d3c00640cef4c00360800191012c60802a3fc0b4004e08016f90243308174060d38009e02bfe4016802210c009c05658400460802fdb004f68801e0c566400b00801bf700319c80a2080b4f700a2e8818608003f5003914819808000e308d19483400812e6b00264c80080804819000514800a08000e50c78a8800c96d92000661351ec003208003c709be70800404da48005403eac0000618a1c4010e0801357040b48803c080187f0688208020,
  0x8001b19ab534806608001f30230a0802a042a5c01146800dc006e0800a210036e880f46a2d2000b62d0fd4002408405b90003d480040b40cc0030a96bfc00140800ac100cc8c81a210000173baa3881a603895c044801d94c003e15e3c0004003d440000e03c88c0052080033b0492008018b24250001e080199703f45c801e0807e3500139880500804db3008ed880042b4c7000140d1398006408077ef00c3c0803c25a2f8009c080016108002e7023c1100140801f1b088ca8809a06906c0084080003504617c8026080047f12a5e0808e08009fd002c4c8030094eed700000c8032080066500ce80802e0452dc002c3101e4003c7aad0c00c00fd55c00fc050fec027610e95004d8062c40000608007570030b48014924d5400460800167080021d07cc81000219ace400180302e400040f2424003c9c0c6c001a,
  0x112474032811531402940800c9d02da8c800e02f4800040080015d15ab0080b0357260000402cc2800780814011002dd8801e02aec400d408007cf4d033c80640802b8d00891c807202521800bc0950367000020804e0287e4004008007618708f4803808203330002bc800a080e25b001e00800808005bf02b5d0806008098810078d080460b291400321c42c002341379f8002808000c501a4d880140800139080040f00f4a10018040d5004fe02f65c001e08a367f000028803c08002e704ee8080340801efd013ed880300800b6f0124f8808a0817bbd00234c80381ec7fc0294336d540010080067905d9e4801e0802e3f013a10800c039768001206edfc002a080026b0209a0803208b324002808013812301248042491c5800240800199035a608050080002f080013311f60101260f421400780806f9d003754802a080005308000a713993100a007b1b000cc08016f7000af88036,
  0x80031d00ac0880123571bc0084080559703305481440801d95001d1c810a0800089024860805e08000651fd79c82ca0808fad004d7081106a13f000540804b65029168804c17ecb000c808014a100ece08058779670004a08b274001e080010f08001cf0140e1002808001e7080098f007dd1005c080187f001208806c09eb40001c080115f09eef8806208032ed006e2480180413b404ba2f01600048080059f01c35080262f9fb4001cb9b464002c01e91c001208028610117d081aa080c3110008ec802a01ffb80028085570f0000788192080010f010efc803208031c3000850815c08008152159a88046080016710c05c800c02a9fc003002e4dc000860865c005ab5e8f0002a048544004e08054b3033f20806408052e50027a8802408002ef080038f00f3910012080288100315c808404fa940008b58dcc001c08000c107821c8012080122302b8488066047c3400da0ab03b70000088072,
  0x7476b4010e083a23d0003308228080005308004d5066721006208020510026bc8016070950038a1ff7ac0144080049d00612c8008080116903e8c4804609e4d800b009ec3ef000008803419a730002c2e9dc8004c152700001808000d30e63d08086c981f40018862fac001008000ef0d43048098094f725000014803005a814007e08004a3003338803608028ed002f5c80540802b6f004a4480660806f790031b8806410b3c000260fa66c00280800101080033706b9ad00121d17800002486fdc000c21aea400be1ed1b8000e02751401b009477fd00001480a801b884041402aebc0078082ed27000484818c0fe39c003c024f5c0016080207d003e588020189b0800640a1dc0008c08012cd033538800a05ab3400120287d0004a31c24400585df5dc0096080064d0040808020080009dc5e840804615b76c0006,
  0x8091bd0005a480cc08009230029e48010080a1e30002dc805408000c702cb2c801e95f0700078022f80000808009a3007df08004083fb0f0002b8813e38634c00660801a7b0622e08032080108503e2f4801008189b3000e4c800c080442300239480144069cc001208011c5008f48809a05444400060541c800120804bf1000a44800608051790007c880260838a730000ac80e802ada4007e986d90012e5982d400ca0800fa10e46c080e00800cb3038b008024669ad802b801d85803600e8078002ea3b45c0012cf6f18009008024dd000ee8801a18b7a40052080018d01ec30800c143418003c08000470800095572b810024080d1bd00031880062c901c0018080430700b5bc806e235720001e08019b100149c80b808003472017ec802a0d326000140800ceb001e588028042b28002c0800a8b1941108024033d4800180a3d78011a08304c70006a480ac,
  0xa8262c00520808cc5000390803c080031d011e08800c080092f5ed400800608037c9001194805c1dedd4010249aa98001c0807fcf00ab0080d8080037738a3908144080465d003d0881680803f5f00079880426f323400243b11a4005406e5a4039e08000a70800683023f7900644cd880003208e594004823005400a608004ffb2d340804a29936c003c08006a300c8bc800c091755900004c805a8852380082082e3c100098481221e0160000630dd2400b2d0a1f0003208033eb006b7480a0080114500b55c8038514a2c0022080368f0110b8800c065040000e8eb2d400ee621558001a0225d400c4080048b18705c809008015c5009564802a08003e500dcc8803208006d9009de4852808039fb000f14812604db5801f2cffc94000a080007104b42080447b37e80040699fa8006001a2980012080c92f0079bc800c08004c100729c8008,
  0x800373004bd4805a03869800180716f80088080010d6edd08805052a818001808000e508000e90882b900fc082ba0900013080a6080050936d38c824201970005040801b650015388034cef19000260800fe900acac8028080025949218c8024456c9c001a080013900d8f8801085d838000e6c0614001c0800aab00267c80600e3424003c08c70a900005480720800989002c588062080139d141d2480467c102800080bb26800c4ab8a00013a0e5d5c0070080c96b000654800c0800f590025148002cf08b000180f81a001808562a0043e05437402ac082ec030000a48042080013300cfb8800a2a2a84004808043b50203648030080b03f0060848038080ba7d001f24803a080bc3b008820804808158c30003f080180805d47000660807408003130d4c68806408000e508000ef023c71003872f740001e080669500035c80de080033b11e1d880420802e0300100c8022080010f72fa808026,
  0x8000ad0800269039ef5015c080099b01bbdc801a080c691000c508082080018508002d7025c15000e08004eb6521f0801e0837f4f00004c802a088a0d70000a0800c0800029541df880343d6f20002c0805897001088800408005990195c0802a0859903000114806e082112b00007080367e259c00066b07b800d20800fa70050a480602a9964007c08029a1003a1480963acb30005a021c54002608089c30011b0807605805c001e082841d0000788014080197917c3c080a246438c0082080007f080010730b0b900020afef400a00801edd0451bc800e0805921000688801e375fac00660830191000370807808174d10000a080160800b930041ac82fa01e9000222080de3b003174804ebeba20001a223354012c0808413001c3c830a825180004861fd70001a21b95c001e2460800028080becf00a23080300b5d70008c0804963000788808808002cf0146e88006080188511286c800203b2d80006,
  0x8007cf011dac801e0805a95011c4880a0080213500466880600800b230baf1880200802fd1008c38801008012cd0370388050082225f00009880220806113008fdc80260861487000118802205b53c0008080268305bd3c801e080036d08004a90043b9008208010e70c6abc801a0806fe900ec0081bc080075100bbe880ac087cf000680937b07000020805e08086f50003cc806603f91800fe080986b0003bc806008016ed11a35c805e040da000e00802f5100f1a081b608682d50000dc812023f82402b6671d18001e08000c119a574803008000ef0e8f44804e1bc8700128081c0d5000100801c080254b002088804208ee6a900002480660800971d65768800e080683f00e1d4801c20b53c002a08031670062108086080384100b4a48004083dcb50000fc80300206ac02060800611002bd080520800eed00a3d48068082da81000074804e08000bf060bc08028026e500288080bf870001e080326c57dc000c174efc003c02617c0418,
  0x2332380002080210d01c4bc8126713be8001c0809e2300c480803004bd20006c03fbe8002008030590005c8804608002f900594c80263c2ef0002846d6a0002a200000d19f5b482ba4c2538031008005db006a0880b408817000060ad52c00060801c8d000e2880540812faf000210800205ba2c001c2bcd04005009134a300002c822204a7d001b63e2a2c001c080083f022f74806e080003b0800199050ff100040896c3b000048801849e8b8001408005993a43308036552d0c003c080cd150092ec8028113fc400425c5d58002c0804723003740806408056f3000f48800cabd3e000a80800b8d005f708060080006d1bd2f080140804a0300a4188088061128002c2e6840001008085d300036080067ce8f4015e080025704daf8801e3df1bc0058053d3c0072080013704bc4882100260e803f06e04a801e6080060d34c8cc8014,
  0x8000c106a388801218247c000a08030a902be908066035f3400622b2a4000a208001c900d4bc802a09f908003c0812ca3001cf0809c4931c8000c087f2a30000a080480ccfd0000a080d98b000d2c809608a69000b008045c700463080a208006b90024a484b408003f51d007c8132039c600002051bcc006675e9b0003a0a8500700000c801208006471b66d88014106c10001c0802c9f02d768801e0d13040024029eec002c08b7b6900001c80de080292300a3c081360800065b9aa8c801207185000841add080008088e88006a08050770006fc80e0081216d001d3c804c0a9dac00aa0b698e9000008800a36b4cc00081ec20c01ce080d0c100509881a408017f502b9f080224c1d5400420800853002fb882540845f310000a081d8083a565000330801a1cf474011a081e66100183880ea0802da9001a0c8006080f233005758808e1082340042,
  0x800647003a1480026038a800040800f67058f8080140851c290000588012551f140060256154002aa9fe20004608169df0004ec803e08031f7011ed88024080159101c5b08046719dfc00066abb880006bacc3c000eaa77f0006a080ce2f00030c827015ad94068007cc1c00221833d8003008012790070f880200803857015e38801c080005908000670819c1001404c88800160ed4bc007e080016f0fbc108048088c20004408038e104fbf8808401a810005808004bd9487e0800240e82c00840d1824000c02026c00120ac8f8000a58856400c8080062b0361e4800c07651400640dbe9400a806e28c003e0849b0700008884fe088cbab00002c83640800209080021d06f7d5001e08004b1006798802a492c840006080263b003ee88006083b74006c05a594003008007f71a8f7480480871ab3000174801ac8d860000c,
  0x83fe000181f2830005e080b4f700081c83c05c4a8c00380bda0350000048018020b7c00240800af10039dc80220eb69800060895ec0008a52a7c00120801d090c5cd8803c0800ef907d5f0800c0800397080046300a049001249d734000408013071e744c80380800fa101d52481ba22c4b8018e080013d080020b07c90d0130929cf4008a0805d6700049880c64a478c008001fb8c001801da940058054aec003e08010b1000f1080103cb490006041c010003c436ff8000e46381c003c02746c006002c2b400280800a970e0f3480d86e076c005c08006fd00be34801e99d010014a081c17b0005e4807e080030100844081ae080b5670010ec802a9d887000180891f2b00006084e8080079f13c090814a0804337000e9c80667afd100064572c280024080013d543ea08006080012503adc4809c0801ebb10ece48036087f1650000308072,
  0x800d4f05279c8076088d5801b808001a301e5088016080e8790017348008080427d000b44801808008db2208f480660bdaf00006223ea40090080079f02a844805e0800f43014b98807808018b90026b8800e080013d0418cc8046080025702ead0810e4941b401688e8a74014608001c10797a880c408e14b70000308024081191b001c9880ae2d98040006080008308000efbb4401009e036e9c004254f940005a178ab401660815c73002c4082640803eff003ee8803252c3cc002e08001a3019ed88068080cf6d000e78801c08062db0006f080840197b800080ebb280048081542b0009f88012b668c4007816df840010080044303dd7c800208000c5020210805a08091d900049c804e08025cf047c00800ca9bd4800280e1f7800140fb9500040080009d01a850838a06615c023c08208d90007f4800c08024f7000c04802e7617900030195b10004808009eb00d2008050,
  0x80263502285c8006070d60001601a43c0020026164001e0836f35000278801c0b7fc000020844ca70000bc80c002410c019001bb7c018e08055b1006f8080480e053000062ba1740030080352d05743480824a8c8000e08812400070080029511262082660feaa4026e086523300007880665f712c008017b5ec005e0710d0000e0800d01009cac801603c9d8000c08003373dd550804212cd440002d56b780036023c24005a3b46c800366300ac006a0800cb900dff88242c8db8c01ae08016b50011e8807e080131905df54801a087424900006880049fa890002c08010bb009b08802e7c2744005408005b301ab5c801a080013303b5c0800602384c0012080030505d3708088d7cb8000060fc5ac002c2e9ebc002462df4c004603280804e22cc6b4002e294ac80032,
  0x8009ef133af8803497ca100050080143b005770800c0be1a800366fd954006008020330053748010a24e3c0078080055d00ee5c801405422c006408069a30003fc8036080550d012ae080c80b335000d202d99402340483ec005408207670002a4802e080011990d380800608001b10166ec80540867d3900002480180a0093300000c8032079d78001e0877441000124802e080082100d1a0803c08001cf014148810e0800727001ee4802002b0840216081b59f001ca0822e08001af2789e481f608008e100dd5880141a9e700022280b6c00022f4298000c12407000160800b511e974480060800c25003318801811ac48005a6e5efc002c080e7dd00016c80700801d530160bc80c0080150501817481c808002dd08adec805c01e44c010c08009590c467481a40be20c00423d56f000802ab8f0001c2eaa18003c08001b70169e080720828bbb0006848008,
  0x229ec003e49ce380048affd18003a0800851c4c2b481440835f8f00032480aa0800f250cc008801c0478e0001208000c704446c80aa20519802da080061703b9348210080020901e4bc80c0080885100b69481580746fc00580ccfb400082eac0c002806c4bc003c1efc6c003e03e9600024080c8a10002d8806608001c115280480d0080319f0162fc80743618ec001208005d10f23e0802e077d3c003c0803dab00144c800e08005b30080b08034080db25000c788044083312500020080e208c7fc016a1aa5680102c79f04006ad85df001ee080b07d000a6c839a1800007080003b661981404808001af2abc7080080820f890000a0805472f508001038a88800da08007cf03191c8004080008b03a70480b004fe74001001b63c001211602800240806b870005d0800c08047c3005d48800c11694000d4080f2930005d88010080669b001e788050,
  0x8000e901ce00801e2a62ac002c0806d7b00be54805e0802d07000bd0803c0800a67002bc8807e08001390819e48086080438d007ed0825e08077e10003ec809c0803ff1000c7c80721ae0d800880800515011e98801803661800781879f80006085254700008480720800fb3015dc8801a0802443006b7480a037e234009208001d30092e080dc020058003608074ab01b4d480560ae650000c8f76080088080030508003d7009cd9003c0828ad5000450801a02645c000a08006fb0025c88030080413500cbb8803008004eb066648805408016c3002b8081260ba3fc00500a2a34070e0947a800060803631010504800432dec4008008016cf00c58c8010066414005a0279900068080092f0173c080604a5300000408005fb002d188006080a9850044c4800c14f1cc002c080445100037c80720af1f800d8051008000a0804261000894801e240eb8006c47d6c00006,
  0x843d9f000034802e28b768007a0a823c00286e4b64008464605c003008001af021174801e1a9fa0001e0802773006edc8158080154100886480883a041c00ea080006d02f6d080ea0e7dd40002080308502c6788018026218000408036e9002c4080ce08014590a7804801e0800a8b30aa388112080040f0c51cc804a080041b008b90807e08032b304100c837c080025908003d7021625005a08089f50027d8800e08026690224cc80582a14f40014b4ea8c000616e5080010094eb790000188042080023b05337c806e0197f8000c0c8b3000100800d8766f1b0805a08000c7080026b012ded00f20809d9f0002a8819008020ab08464880aa020b0c0118100be40248161ccc0012023f60000a20b7f40026019a0000580829acd000db081441062a8002657290c01300800e870020dc8006080004308000efae62d100c20800f670012ec800433674400145c5bdc002e,
  0x8054c502a3b88012080a5c002220eaa00032080176312b9a48010081830b001284803058d334000604023000a808008cb006de08150080bde3000840803203c0d4007008012370198fc800c927984001e0e833800243b3820005c0a0078007c08109670003308060080005990105080fe08972c0006080060d002fa8801e87916401ba0d1f5801280805dfd003268854c081950001c0803c97002d48800c0f5b80002406a33800140665300004080366d00b058800e270724000a25fab800f008004a3058e1880b40800a9f005c1080320819b3d001dfc80160800035055500807a080094d002b2481e00800fd100907c800608000e9044a4080220760a400840800edb14871c8024c6b5ec001eafee70000e08008050023fc800a080704f007a40804208000c5080011902ac9d000c9b0484005a112d10006608002ef015e1c801a0f4d300246,
  0x1a47b0012c21eb680024092fd690000308078080111500c720800e050f2c006a218c100162080232900a494801411203c00a22e9540001e0801b590019f483ca080035b015b10801a08ca92500008c80301b283c0046129ab000744621d80040080059f0b5638800601989c01140af88400502b46d4002a08b737900004080700c5460001a07ec5c00300bbd0c020a1467980090087fb29000038805e0f8cf4007e08038e1052e6080060d1cf40044080189d0064f4802208007cf0042a8805a08022e101829480200800337008c5c8012080b79100a81080881b50a000c80800fd3004d50803c112af8007008073e5000438806c08008c310c860802a0cc54c00c2080018d0800313037509024009790bf000028804007a448006008038d7000438823c190f700076088abef00003c80d4ad269c008a08008bf09d378811a0b86040096,
  0x7106e40042080e183000260813208044bf00487c80d6080df7300015086180800301008820807470e7d80046081ac330009e480c61963e00012081689d0014dc80180a884c001441ad7c0030c426dc001c23355c001e08017b31448d0805c1080e80030037438001e081a1c500008c80b2080044502c598807a08017cb000d3480ac185c34001451fa6c002a06c1d000100f6bd0005c1d3e88003ca2dc4000dec8698400dc08003df08c2ec829a080078d00d278863008000b528b318808a94ef54003e2889680006273274003a080c8810033a88002019b04000c0cbeb9d000004801e3c553000060921ec002a080153d00703080522820cc000202a0680004080089b0156c0803608003010b988c801408004190800595006ee5000a080c349005ec880082d6568005e08003b90937a48062081ab6f000bc880f606d03400d6,
  0x8059f3010f4c852217ba780034080057733d5908042095754005c080572301218480120802513001090801c53aa680006080013d00bb2c800608017a500456080080ca6900126087c14500002c802a2a85d0001808009890d9400801608001df2b5ad480020802b3d0031d080820801003002de4800608034370032408036069c3c0026080821f0023788012060e84002e10cf0800600801e710034f880681bd4a800963485cc002208051cb00436884200800463110bc88474080090700b3a0800801a570001029ba70001408003a90072988022080025f01824c805a0800581002d90806c080002b080009d11e15900260801a6b003c3480180803dcf007a8c80160800a7508109080261c6dfc001e08179f5000418801609b527b00000c800e0800dd3003740800c0801d750059d88030080061100ad6880460803ad504c2248020080007f15fe1480b408014d500b05480e4097ad400041566cc0020080108702cd8c8030,
  0x841b00008080020901fbe0803008083d5000280801c08933fb000048801801a058000c080678100090080180808ddf01221080020803cd10642bc800a0800043167628802a0807ba10002c4801208144850003c0803608004e1011934808a0570c0000c081467b0005b880cc08017cb03b07080c00805beb00f2d0801e1ab83c0048080082930f114803206f3e000a601c7940018080161b16f6a48012b64540001e0379ec00300d1ff4005002f4c40082428b800032bd2a64006a0800095080009703256940423b202c0012021d2000140825451000098800608021410d77a48046b57e20002403f138000220b8ec00300800d1f00c8148022d6c8f0001e08001eb0a8f6c801204e210004208005653bbd94806605c1c0000c08003730bc658806608004cf39a53c804e03774001320800b033ed7d4803e0807d9f000320832e1d832c005a022ad0004a,
  0xae3b0001c08092870034f8808c06de20004608009eb01064481b808090250001cc8030081250900050c802e080564d000d088012153e4c003e08065710002788028080075102b0688068046af800660800c890ac24c8076a5e6d0004281e9ac03f60804c93000300800e051f8c002808002090404dc8074199c9c001611d780005a1500cc000e083c3f5000350804c033978003c0800b8900ee20805c08146e9000178825e0af2f4005a0a7a02100000880fc08071ef006680810636ba2400fc0818e29000d44800e1308a0004001ce60000208363c003c0800d1306283c801e09ac4800100cf828000c40377000920802c2f02dddc802e08007cf005fd08006acf56c014008022630010048168080009d08555c80360800e2f0019d8806a0809da9007a94801808009770ea51c803c83361c0194647bf4037e01a7c802821abbec000a,
  0xcc5280042080043f34931481743757bc01580805e31003a4c801042bcc4004a08001fd01b59880065f701c004e17d19000d808000c5080031d01eac100585510d0014a90309c00081e071c0030084e6d700011c8004b35644006e08030370008d8802e0241a4015e0e5f900054028568001009c99f100001880ec0807c1b00d33080d6020de4025a1627900040080038b3d9ef0801a50026c000c080197909afe4803a0800923005cd0816a0cae8df0000048102081806b000a78809049a618015002f96800160800b6f93a1c480120800337004998806208005fb0bf084805408006530fad3c800c08002e301b0ec802e0808a190048a88030cf0a9800780e30e80054080017524ef7080120258b4003c0803b7b0004ec81701dbf2400e2080078d003f9082d808003df008e6081540800d87010d58801e41c7fc00aacb15a80034080055d0525008008,
  0x5ae85000800c6b300046080015d02012480080802bfd01c62480360827e4b0001a88006083c499000064807c53d6fc0014069e8400a00cbd2400380d73d4005808005ad64b3e4809803e60c00300baed402260800557007680845c080a331000be8801802f5980032080047f074dd4802a1fe3200082080959f00d3a480020545480012080152b00404c80a00ee50c000208020fb0101b0802e0ab204000601bc18007e080094f008d548144080006d02dda480125500e001a0080049317b4608084080259f000848805205d8640020090d04005e02a1080072080038b2ef4f4815c04c0a40008080153d0199b480060a2ec0006c0b1f2800280803a1f0028f8801e080332b00905480026c35d8001e1dc534008208008e906b5c8846e02771400500373cc006a76f488001443a060001829c1500004,
  0xac56c004a0ac3c2700000880ba03604c00343bb4f40032080020b02f04880f00a6f8e70000088028055998001e0803d4300b3dc80380804fdb013f848016080014b00ce40801e08003d700adac800c08601010000cc80c84fdcb40006080045d0043f0806005d77001e604cf04002a0800b9b021a90800a18aa6400080802ae300b57c802808419e30000b4809008009ad1c029c803601ee70000c7b2b68001808037450004c8808a0800a9358253481ce08000531289e881d408d61ab000030806613ded4000e08927cb0000988022081d8af0015b48020082dac900013c803a080146b001d708048694f200074080031d004d0883406082c80210080201b009768800e080810d0002a4804e080052700a760805a08005e703b0cc801008961bb0000548014561d7c000a08000a31c7c708032037c24002a08000e3032fc88030047be8002808000490800089645cd9002001df38004e03035c002e,
  0x1e73000ac3fe29801220b8544002e0be5d8001a1c269400a0080074f00a13480f60801f67001ba8801408009eb001db0802208038d502d1bc8054080f55100234c82847d5e14006c08c6d3f000014807608003a1035538802c0f58a0003c0da2d8003a1a511c00b6080018006415f6c000800803821064b40828e0986b4005401987c00520800f430d83d881340805d3d01151080240824d310000888028038c28003c0800bcf016aa080120825127000084809c08004bd08004e10075b5001e08047b100d938809008007cd06c588800608e3923000024801e029be000200800cb3039ee0802808001f300be50804408008dd4a405880d6b3970c004226c628005c6973a0017408038cf005278800c0800371033ce0805a024efc001e456e3000040800d2185cf0880f60800427008f9480180b694c0036080109301b06080b60804fb700c524812606bae804c6,
  0x2e5f9c001a04800800361049b4001e080038f06a2808004080032b0b94a88090083a0fd00004880ba080b3e30054548060080c9b50076ec8104086288700002c82c40801bd900476c800602d81800340800115327120800e08009430019fc801c08013d5000bac800c157134003c0eb074000602dff00012080534701337480961baf20012e0805a1102dbcc826404a7dc00a003f7d400f60b0f1000182bcfe00048041bb0001e3e8cd4001832ff4c00321b6a000016298074003c08032cf0066e4801ea38360006808025810058108022116cc4003608099fb0007e0808c080d7d1000188802a08000ad017bdc817808001c908006fb0107ad002c080180701a09c80721573d80024080281b00e44081fc08009a9009f7882ba82abf400820800c77298a108026b2321c00e25ba64000ba036ccc0044ba7bf40018086f5390000348012,
  0x37e800024225118000408001f7008490807201f0bc012208483c7000328801e0800da30157548066080a985000d00800a20e2b400440fa63c0006045028000a080055105fff4802a0837f3d00069080200a6d899000010806c0801b5501a518807c08004090121e0808008004450348e0804c01a448005c0800599089f30801c8c75e8008c0801da502d2c08034083927700016881ec0800223011a008038434ab0002a080207700187480120c7118000a02d6fc003e6d7f18003608000c508817480605095c404f008011d707620c80d2080848300163880c208002690fd02480160818737000168804803724800087ae888000a047d9c0020abe594001c08001bb080028d04ead5001208011c30010c8801433a75000ea09e81c0208c3033c00141390e4002e080081508bb188090080109d009798800608002f5012aa4803e02a9e0001c08040250015788006,
  0x8079cd0192448034080036d054cb480201d6aa40010080004f042d7480086a109c000c4807240016101598002a0334ec00140805a850004ac802209f3180072080132d048c3c8014080013708007c900f1e5011e08007cf08008270026410042086690100009c8008080033d01297c804e08000a705f05080fa031254000e08467ab00020080f6080dde7001b948408080a5fb003c748190081d13b00009c80da09515000180802ecd00310080186fb5f0005e0801a4d04ca9480d20802f8301e570803858000027d31c8c016490d7c000c08038ff007eb480440801ea109a4fc8082080001308002a50eff11001e0805989009114800202e610006408008bf002538808a0d4a6c005a9f3c60001803cd50001808003fb017d00806e6ac604003c0b84cc00a6080160f248be08062080102503dc0480480800a6305ef8480460aba8000240801529119bf8802c080052f2da7608046080281f08922c85a6028fc80044,
  0x2b44e4007810000d310119c8048080317f001af4800e3847a000220973a4003eab5ea0006c180518009002f34800122635f40052080039700876081ac0806ee9016d788094085cb4f0002a080f07b5c40002008002b336308081020800e350067e485ce0f73e00012087171700009c8032080085d4e642880282b2af80030083fa2b000168800e0809deb000f94800a045378002c08006413a1da080421279ac005808021a10265ec80029f5ab8001e0417ac0022026a780014d43740003c08001f781d6b8800c75ba7000cc082ea470000e8806a02bdf400141c6de4008e024c000020080141b026740801008005e70497a0808c1f4258000a0803ffd04c914806e08000ef080016f0827f9021a3244a4000c080bbc900486c808402ff04005a080013d08002f500d591015c0801fbb002aa880300801df516e55886a4080042705a8f0802412b1e80042,
  0xa0400c000c0802dd3008a04803608227a7000e68800a0945c8100000c8006080dc9f004e78807801cba8000808001010191d8801e0803c8500682c80280811f8d0012b480660800f6b02a9f0805a08038d70024e480565a48d0008e08007f700c72c80c0080040714808c803201b83000a8080135d2b4060805a0812dc10002ec802a23c4c80030082aa81000c68802802b5a800060800595031a7c80240801a2d0140948338080be5d0048748010100003508000c504a37d001808000fb01f68c808441c184000c083a33d000054808c165b44001e08033c100d420808e0268ec00140800c9d00322c801e30e2a001da0800617025ffc8034080049364844480f20800aed001a2081485f0370017c0801337001a18808e0812565000174812e0800175cf75e080a80803419015f5082aa0804f8500d2e480426e8ea80012080085155a7b4801e0809dc3000c188014518e900064080289f011dd880181571b800620caabc001c,
  0x1bcd80012396f6c003219a4d00004089c5800300824163000ac8802608002e33e20cc8028080c6a900564c801a0803199058cb88010d1adf80026080055100971c803c080062b067e2c802a08000b508000bf032961014208017630583ec800201b028001e10b514001c0849e4004289e260001a080223100118c80d61704c001d0338de00424051408030c08012af14e44080924c2e5c000c0417440022080061f01e9c0803818ba50000c08002cf01a0a8804809ebe4f00000880040801eef0008a080c006612000264674ac00881fca1c00060800b5185cde88036086e02900009c80260807b5f0030808012d825840004230a6c00ea472080009608032ad00423c8098080048100727480486b50c401380800a7b00239c81300802287020d24812e1608c80520072828001a01c6ac00100801613000dbc8012080033b0e94f08032,
  0x801a690041c48062080158f00d160800408005770c6f78807434fa30001808000d315b0c0807e08002bd00d5d480280807075003e94800823108c002815f3b4000e080148d008338800a0800b99008acc8044080127d004204805414d4840082aac6d002a2080cab5008d4480281c784400360800d8b0e3cd08210082a3b50000f0840808001b19345008008080010f036010801808002dd0fc1408022080759100c00c805008023e301a894807c06b6dc002a0818e6f00021080181c4ca00006178cbc008a088ed590000c0804808001af7702508014081ad5f00009880060801a4d08c794803c0805bb10003d480220800e8700aec08026080cbd100011c80600b911c00fa0c4140002a01e474002ca957c400063a33d800760801c2d0a28c4800e08000290cd90080160eddd401460803bd10100b8837c08153c50001b0816a7809a400369aeb3000ba04f5d4029e080091d031e608024,
  0x9c0ec003c3a90dc001e080040903d87080123a918c007008005d5022be48026094dbad000020805a4326a4008401fe94012c1fdb8400e215376800c608005ab8f592c80c82b16e400220e24e801200808f15006b5880de0800fd3003114810e279e7000260801faf08e094800c0800b2d07985c8064080041b00d1dc8008413264005817c7b40038a75384001275ed50001e08ffddb0000448052082cfcf00009080620575cc016e0806b890020b080884c4400012608005c90d52ac80b60805c0f02cd0880700804e790012d8832a080160f001e8480ba08001d30268208014028d780024cca690003008039bb036e90806c080044f6de368800c604ea000340804e53001308801808b48b700004880740405e0000403ea78016a0800ac100a30c80fa5b149000b608943ab00001c81780e28b400984875c400541ed2d4001c,
  0xa5580401aa0f67d0004603984c00180801b41000dec80440231a4005e0f9a5000260806e95000a84806608642bb0000688010020058001e0800a8b04e0848054080047f010cbc8012080071f30297081ca01976c03c4b9afe4002c0800b290038fc807c08049df00200480f6080134f106488807a08001df042f7c810e08008211a99d880340822f210000c081041447d801ec08052eb0016a080102e3ec0001403824800221fe15c002c0de6bc000a08351d9000468801e1aa81c000e0381b000460804327004b6c806608101ed000858800805f97801420830a4f00015c8072080036d00d14084760829cff00006480b408005990086ec80160800463005ac0803c08007378b95a8801e088134d0000cc8060028fbc001a19cc48001008010af006888800e081981f0001e480589ba90c00300e1c6c02580800ce34a5074809064497c0056080b9a70057d08036,
  0x1368d8004e0800b470b14a4802008106450000f4802406732400460804859004608800e05c32c0028103f44000208091bd000aa8802e0df14c003202096800640800425004920803c01d08801e8d14aa801a80d32a80140080013d0200788034026ee0003213084c0004c96aec001e11f5380020080215f0011a880340801183066e7080fc6ef5f800da08001cf33b70480884e7b9c00c80809505000db4804008014990134c4809e0802f830078c882ca07e0bc017869db9c002c035984000a0821889000f18801208005fb09fd5cc026080125300f3e8808a05c5040004080adff0005f480980801b6b011ee4802e2d8e8002280801b9d0029d081dc080841300024880161e6b1c00480805293001d1c802401d19c000608023e301fc08804e081a4c5000a2c801a08003290c93e88070080027704bca880e008077cf016da881620234340108,
  0x2411040008080352d000cec8030212104000c7d011c002a0800151014ad081080800a5700f5e080c09ceaa00034500148000819f8e8005209780c00080ac33c0046034878008c06af900034082fd2b0006d8800c0800017080044512693100a802d9c00668a3f9700028082c6b70002a0800c08078bf003708809e08070ed00dff480280800443341e8c80122c1bb8000c08010c9041ac0805c40aff8002e05328c00d2080010d018d08803c082eb310000f08014105ec8001e0d753c000403c144001a080019908001e7074591000a080201100bb44801408506690001f480360829ce10004288004080021d00f0c0800209198550000148012080d3eb0001488042080de3d0016cc818417a93c01a40619d4001a1d2bb0002201aebc00980c6b0cd00000482d00801e0b003de483165724f000180800943006a2080201d41600028080183b0183308084,
  0x80214f114cc8800a3035ac00120800ed5002a30803c733bd800120800cf100858c802a110580002a042a140006080022d05166080e0048d6000d808009a31a5250802808035e70039608048080d69d0040b0802a0800049080011b05f40d00440a1e0f500001482ca080b82100a2e081de085e1bf00015c805a080010f05e5908060053e50000cd50318005446c470005a081e4c0054081b09d0007ec800c08008050130ec808a08008e10032e8806e04012c01c206e01800fa0800d8d03aa1c801823c5d4005c0810ba9001c0480100800af10e0e5c8032080004f080008b2bc119005a1cc564000c01ec5c001c08019ed00b7fc803207a44000043caa88001eb6514c00360826e3d0001b0800c08005c934be58806801fc8800040800b650fc420803808001334a3ed0806a080b33f003b4c812e68ca8005b0080015d040620800c08021350241f8804801a23800300343c80126,
  0x80055700ff30800804c8200012080150502d244807608002a1236f10802c0278480012080e4c7000244800a1b7ec0002002ed80008208006a325e5c482fa0299880144080099b035d00800208001b103fcdc801608000b50d5270803c080f4bd00574880480800ed10126188038080038f3f8a688094080062f017130800608001f3039dbc800e0844bcd000298802e080cc190009cc80c20b5c880132405f4400883a4724025a08014a1012e008082080969d00c69c8002028a1800180799580006086d2f100005c800666427000280801237002b20808601cfcc0022080084139cff0808c0805a670048c8801883d7a800160b5794006e08095e90010c0802465786802520802c570212e481800d02d4001e0f29380028080da8000608010251c6dc480181d2cec005008005a700ae7c808808103cd0001148014081fb650002a480880ec8ec001208075fb000900802c,
  0x6b8d9c005a6a4990006408297b9000c1882a8055c780028082379b0000d8804e08006d900b00480020802acd000d58803008006a10052a88030b4821800040807aed000240807a0868c9b0000448024080135700a42480366a1458007e204b44009408021b300234c836c0ab2fa900000c8014080013708001390f8f6d004c08002a108002d700be8d005002975c008e100002b832ce0803c4d458800601215180024080008908004550649e100e41e97980024023010002a080345700119480200e827c0012087cb610000c88030479ba8003c0800f31009a0080060366ac002e080046940099880322b1024003603449801da04c60c0202080041905a9f080f208003590074b484866430a0004e8c300c003611b6580004aefed000600819895000510800e2cc90c001632dc78004e1c7f4c000608052c30067e0803c18b508001e08039bf00042c801e,
  0x800e9b018a8c8054080cad90033b4804e08004c11287c080140801837005168801808001cd1273788082080055d01a8bc802c03da84008213e25801e6022404024c0419f4007a080217300f590841836eb800012080ae9b003da480080800f5300b974808e080008b01c4d0806208008a50025f480480809805002bac8040249f54000e0806bbd000340800a360b340014080e71700022c801e08004cf0eeb9880a60800f2906210c801e08002ef08006f7008dc1001408083b1000d188036080018d14e1848034080250700989480f201b520007002e38000fe1849b4007e08064850159e8828e08353dd00004c800a66cac80078080032901264881be08024b50069f4803a0815bbd000108803c080013300ed0080240802263014358802a080062f18603c8026587a080018089a4230000b8806c0802f450554b0808208283a300012c80d206e2f800540800fd902bbc080266459a4002e06c88801ce66e07c005c,
  0x76084005e0848e5700006080fe054104016c0dc77c00d80def9c004a0800c0b023ea8806c08004eb003890814856e260025808002810153f080600800a3101aeb08056048a1c001e0803e63009e48803408528dd00012080d202fba4003c0af11c0002041440000638c494010c080028d01a6ac800e080018d423580807008003df12ace0800e0836b2f000224801e08028db0010d8804c080317f00d1d0802625693c00b405b59400a8080619300060482f20801f49008838804a0898cc0016080b9830018d880081680e8005a63a82c006a080025f080058f012e1100bc081edf900009883be08eecc004a1d49c8007c080215f084e70800608002817f65e4801e079fc80030021a3800082527b800703076380012080163300d50c807228bed00086080025738960c8022333c00001a08021c702b3fc80047de2b40044cc068c001c,
  0x8c784c005a082f3150000608002080057704d83c80220800fa309cd68800608015d71695cc800cd0ba2c0012080006157891080140891075000028801c138450002416387800065e78ec006665ac3000b608007cf011854839c08000a708001df017fcd00660a3660000a08085870004ec803c08036ad04a1b48032066c1001b00800c890054508042080017b04ba6c802e0cf6f000d2122784002608001af016480801608176930017f4800603b35800960803ca700297c806e0931c0000a54261c027e080280d0150d080480802159000be0804608047b100729c802a08001a3034140801a0800c9d00697c800a123168001e08055850051fc82402d3ce4002c08fe76100004c81e6bd5a68000408505cf00033080600431d000240803c1701f068803c0825c43000c30804408048cd0268a880420800dfd00198480040825f450008dc801e0804729002c40800c0804bb5017958806e2278240078,
  0x242c000780802c23000910803641923404027c5ce002bc986fe8000c19f830001408053f5000418804c08001c9080045502199100240800469048e888036080550700087c80c0582b0400540800eb1007af4800e03a118002201cf74003842b2f4001e01cdf8001608000c70a599c8030084bdc003c08033830009e48002c241600040080005967e66080e0080b8a50018e08036381f4c00ee039828008a030ccc007a109550002a0802f290795c4824c080febd0002e4825208003b918958081a4080d7b10001d8804601ceb4004202bae8000c0804283014670801ad1933c006408027ef03828c80d808006d9029cc480181c8b04007e08009eb01c2d882060808ed30014e480600805a4d008d64800409e934000c1815240036080061f00c2a0804a080555b01801c8046c927c0006032490000360b328c000c08012b5009bac8054,
  0x70a61c005c08051490079e480180819c930003f4801e725f3000543db368004e080095f00f4c480160800dd50395a0802408010c9146868809208dcec00300800e2f01bd1c816e08005cf137138809c31f40000c40801541001ab886de080c56f000354800608036cd000630806c0e88a8000c08000ad020ac080740800d5500d0e8800a081e9c70016bc800e099e18004608489a1000084801e080004995472080081da950004e080413b00e98480045ec47c004e080d70b002310802a32be5400060802d1d000870801808000fb1ed8008014082c75b00006880363fb89c001e05879000244ba5b800064ab83400186eea44010c0844fe70000cc801455ca0c001e08029650145d080060801543001f6c804c0800a9f03beec80500b58f4002808037f30245ac81ac0914cd1000044802402915c002e080191b00a7a08008065e700042036b5400040695c40062,
  0x80016f014b4c80b204f8a800806f7a6800a208097eb002bac81a8080059900942c80302a9c5400260824cf10000c880ac0803ea10198f080b008045ad00437084bc235348001c65418000e00a8a4000280800af10016b0801a08004eb0046c48064310fbc000e08044bd021b48800a271e84003008001fd08352c803e153ae800d808001a50133b88016080058f625e6c804e08000df05049080240801a890177d88012080253d00948c80440804fd900d804803a09bdcb100001880860e332c0012085903900011880de1b2564007008007d3002ab4831208003c747a2e884d61081840024033514005817220c0044118f3c00b408348c000a08000671a33d0802a04083c002a05dd38001201b17400500801271006574800619bb78009a6e6b74000c83ab4c001807d01c0092080080501d7c8802408089b9012610803c080004311b7c88052,
  0x80774b0006e48050305144008e085d35f0000308086475064005e080010103d938800c0804f6701e1b08012080015d0385ec801e1b4dd000060a07ad900000c80720800035045660803c08005570396a8804404af6000720800d87001fc481da08011ab33ce38801008015910131e881080295f80002310d6c005acf4220008208292330001a48012023c28001808008ef0b7b58805608043e10032cc80fc01cafc0004098d063000024805408000df02520c805407f254001453245c021c0abcdc007602db4000a808080ad0033f0814402dfa802a0083fef90000a88074088690b00014081600801c8110cf8080b406eda8002a0816eaf00018c80082549e4006008004c103fb3c805a0800649005440801e35f45c0006080524300baf8804e01b77c008e0809a8b0006c080360802afb0015848002080020902fe908030080963d00067080160801a21000d5c802608912430000988036,
  0x80345700c19c807c7d462400de080310901d4c080541d87e8002c0800a1f012a40805a8da484006605e9c0000a08007550b40b4800e08019970008f0803a080097116f37481be034d2001ba0800fbb096fb4821e080010109c7d0801e0806d0f00fac48058080003b04aed480120842b29000360802408b587f00004880fe115024000a30a3f8001a08005952b074480ba0a7da000d20904ac00f408001fd0ac5248026080252700212881744bc0a000a8068f9000100800f4305cd30800c0802605063df88054080020941529080120800593466e84805c080079f00699480220800067ad9970800208063c5004484823a4cbe6801a20837ce10006e480360800dab00e02880240800a7f001560804a08028610024bc8006080eacb0005c0800c080219501e48881d408058a3002900827c0800bfb0b0038806a080031300533480900803b2d0201cc804202e3b0000808008db04ef8080340340f8005a04b654000c,
  0xe58e4003608586610002e880080d2878003408116ad0002a0801a08cd0cf000014807208011470cb1f8801eda54740042080063d0058e8803032297800060866a730001fc805a0800c890013b88040080201d002658800275808c00280801181000dd4800e1988f8005410c2700006026e64000444022c00060805f990032108092080008908000ad588f2d00480bd701d000004804c7c6f44000c5090c400124c4418000e0800ac101cde482aa8e003800b00339280478415098003008008a584fc18803c0b39d00002755b4c002408002dd006a7c8094080052f12ddac8068105d0400de080017f09b21080a60809f2300099c804808025f90238748006a48f9800062f7a8c002608003590173f080240982480042227a44003a08001cf0141f0805a080178d02fa24802a08043af00c6a8802c096bc77000010807c86686800ba03d4c40308,
  0x818c230000a8802a080bc6f009bdc80440815ad50004f4805208002d7728148801e08068ef000b0480660809715002100800808007db00451080aebba41c001e4c2308005e084386500005480201001e4008a088ee800040800a99059040807808003d19fcd50803c378df80096080d559001d34800672c1e0002a08000130800065ba70d5000817d544001007b9fc001a16aeb8002a027ff400a62afc4800c8080c29300029882020805d31000f9c80f26dddb000a8080398b03028085580800455029770809a080f8350005ac800608012af001770806e080206302506c8004083d4b700057c80e616efa0001004d1c000f20802f5700d1fc80060801949000a908016080988300c0e4804408010a300d33c800a08b0f800140800883b1e4e0800c08003d10054888016080062f0079ec80840852e3d00009c804a080001f078200805201f6bc00140800dc90011e4809a12a800075608d168f00002480a8,
  0x80071f00f020805e0800ad97b567c80020623e000360800bb900816482940393c40186052cc0003a0bb50c003801ba04003608326b700007081aa0817d0b00082c837ec34be000460a80ff100000c800808000c708000d3017e950016048d08002418ad10003c0803ff100691880503709e8000a0804fb7004bfc807e0202980006080076d0061bc8018080d49500015c8012ae0a08002a08fa540042040a10002c02d6e8006c03b78000120801b8307b14c804608003710168f080203177b000a608000bf034a048002080babf001f40805e08008a50df2548012050160000658b354002c2b3f24003a0c0918003e0801f9907e1f480300291bc007c0fb37c00b0092a91f000014803a662fa0005a06ff6c00360806949016ec08020081447700188080ba08000c1db7f04810c0800419109944803e0800d8500147885b80a21e5d0000088040,
  0xcb5d04000e080f7e7002ae88022080159100341480560800ad903f068801c09135000380800067387e60806003d66000125ae00c00061a719000ba1cf31c001026e314003e080a4ef00322080780803b1b0009d0811e083fa2700011480541a04e401505c1204003206c4d8008420d14000ea01c79c00545684a4009a100006b4b237080ba04b51c00180800bdd00f2dc81a40d9e9c001408007271270e480063be2d0002408001fd05ef288012081bf230000ac801e0819e0d0022a8811a08001371dceac812608021f10ef048803404d76000080a6d9000160800115014c9480084e37c4001e08004b19155a880ca080006703573c81e00c2fc40216080009508001a302df49022208002f502ba34803608003df0967388018050568000e08000b5080051b02656d00420809829000688801e08000c5024bec80060f6ad0000466c0780066088a84700003c800e,
  0x801dc5005a9c800c1148c40066be7dd8003008004b114908880084ae79800700a6068002c0800ef9001d20804623088c00780c54e4001425af8400b40825a47000164800608035bf001b08800a0815f9700065480320800bfb00d430800a08016c305553c801e092f4000aa080010108001e7028d85002a0800773637648801c145aa007260677dc003c7a03dc000c14c52c005a01c5f0007a0626e4000a08001a506d6988006080e363004e8480a8082dc2900045c80360801951042f00801418bdc8000c080040f7b514080300806a2b0042a08034080076d01eb28801403dc10003a08013c30e502c805a08004eb15e9b880f608070c300024c803e0801327408440801208003c7030c3480160800161025170800e08130c100040480300e632c001201d650027a080025100a944812602e5f0034804668000b41425180020080116f001568801608c1643000054806c,
  0x800df30452a0807ea7561400061deab800500fe8e8003c08b0e8d0000808028080077304d3d080080cf2e0004e080dcc700283c80220804e37000e40812001aa00008c080e837000dd8853e05586c02e22020080056327974000c0800167104884800c08169870000ac8012080085d090da8802a0800ffd061334802a0809167004d00803a08003c70053f48060083844003c2efb9c001a080040922fd208004083a5e90001c8803c080574700e0a08018a14810003e028cac00940803aa906375c803e099568f0000108004080016722dd18800e13ba4c00340800137013c448056080016100b01881b00801039000ec8801208304cd0005b4884a08003b98c8b00800208017cb0038ec802e0569a0001203f4d4000c080937300021c8002080363500fda0800c03e348000a080078b7172ac805a271f8000060802e3f06552c803e02441800641dc7f000382f5840000a,
  0x296910047016e250009a0801f7b000a5c801873b0fc0110080da0f00046c81de1056900032029564002a05783800287b976800067b0b4c0002080686301089880940820a19000690806208024a102f144800a0802a830031f880140803ee1000bb08088c42e4000620815d49003274804e026f20004608038c905c724801208004e1492ed0800603a11c000e0a026800880801ad500085880380800c41002d2880160800a13002a24801a080af570010288036576b2c01de08030a900e88082b499858805b6080151f2001e4804e080019908007e100ee510024d98798000c01ac700008a485e0000a08020ed000e0480ba0817a0b0004f880180800e3b01a238801408001df192dc080be08046d5000f2480ba0827b210001b0805008001afa561f080243c77d8001c03b4f00002219364000c08002e704177c801001b00c006608006850597188050dacbb80034,
  0x8008c30085b48028080029328d43c80024830a00054abea6801b608000f151a5bc802402be5c0016080035f00b658800c0caa4000126751740008114cec00040703440008d2eac4002208002e31f5b70801e11a534001a385f40000a17ec74005408027a7005cdc80120739e0002a08021d7033264803808203a100123480160800257012bd080bc05156800766503ac01562e626001e0083fb390001e0812e0800067080095502abed02680a77cc0048080017f2a2ed481c25618a0006c035b0800143705e00004080006102d5e880380802af101b99880240551600024080380b001a18809a0823bd5000d8c801410cf6c00187c8dc4000608009490022c08036080aa150001b480220800be108c9d080508eea70001608000530fb91c801a03c5f000360fe2c4007208c681b00004080d201eb14004008007510268ec80f6,
  0x8007c30314c085dc0296a8002808010f1001e78805008018d9003d18801608003e500bbec806e137350003ac801cc00360803b45026af0803038b5f0003201c874002447c014001017c274000e08002f9a33b98800a1cbe64002c95e97c0160081244b00024c808a080051100349880240800d21045ae08042379104003c0972c550000248036080023900abd881a60dac3c01ce97d5300120080005308002c50315b100484521400034031de8006208016c3004ec4802e0feef80174080030101a4f080d408009e3004118802e080132d002d24805c16e7fc0004080013707a934803c0b3db400060800d0f2ec90880501fdb280016080006508000e942ea6d001e0802d3b026a0080029018ec0024080074f032384808408007090ef21c802a788108004e080316700955484a8080aa3b00ad94801e3f7650006e080035f883fcc80ea081d66b0000808340080175d004b008026,
  0x3231100028543c60001873d1f000240800347039be8802a0425c4002a086f40000650eac400300800c310a80b4801e05da680018114d08006c08000b508001a50f2fd1003209fe26f00001480465317e0020001b5e000a0080017b036660801a31459c001608005090f528085400800035057c0081e655bc0c000c08179050011f4805c0d642c001c0814a1d0001748006080025f0146a080b608104ad005a6480340800665029db480021de828001e05a41c00107b267c0008080055100763c8096080d3c9006af0810e0f90dc00ae080102b0010a88060080060d272588800608001c1846244801c080038b02438480080e0e8400160275e8001e0e4d8c00aa8a6868006abe15140032030d70007e08036bb052f6481840800de505280c8042225be800d4080061107c60080de0800a6f0110d480060a30305000008801e022bac00de,
  0x1e1228012c081e17b000170808e0801d7b000cfc801814f1e4003e080202900093880225ba22c0074080029504f2a480280f0dd4006627e1c00006080280d001ecc802008011e700e63c8004c2d234003808051c100706c800a043788007203a4c40032c203e0049808078ad002ad0804608000654b846c80120809c49000fc0801808026ad007a70802408017ff0675d880320806cc031833fa5400188447240058080d727000354802a0802d0700720080ae080115900e6f4800205b9a0002ad44944003c24ddcc003408007db1871ac805a08067270010988008080016f0800617011609008a0800b11007c4c80160800fa3298f08806609783c003008010bb003e7c804208003051474c88024243a50005a08081530050f48006080003d34fad0802a08148a900165c801a07b7b8006001994800049f62a0000c0ba1f800120800dd300e304803c080082701cb6c803e,
  0x8001670164dc8006c90ac8002c08014bd0bf4e08012080028d08002c5009d6d00400802ed30020c480181abbb40042019818010446eac00198059f5000460cc87c06f608002e734cdb8800e0800f6700118480105717340036080642b01a4908078080010f119700802c08841d50000b8805827f858000e08044ad002aa48024345ae4006cd4363c000c0d0cb40046080005903ed7880840800517889170806c1eac08001e03591c000801c924000452c9ec010e08a9a2d00001880300802a25074bf8801402c9c0000a08001d3c386c480d4c7f4440030080029381bf1481da6ab470025201da3401fea1a2f000700bfa90001202b38c00060801f0104f5c0804e08b869700002480440807d6300044c8094414774001e0802417022fc880428006dc00b0881864001e08000bf080010108c16900160800af100ed3c80c009d1940062,
  0x2f570006601da4c002a2cab30001c080a5a30001688002042584000c03b29c00820810399000dc880300fe2380032080033b01e7b4805808000c708001c90283d500bc0800e170343e48034080add50044ac806c080521f015b4c800e08098870015d080d064839000020802ba506880c80244ec73400160800115039738808c47590000f049d0e002d0080125f009380801c080015d03c19881dc05b3d0032a24542c00d808000e904bc1c812a082a61f0003188006255324000e08355990000d08046d414ec001408009716fc7fc80160800047080023343b751002c08002d700daf88010be0fc8001e08d40b100003c802601bdd000040810e71000108802408001751ac760802c0800c770017688012081044500067c805e8c6e08006c04629000e408002e3006c48806641010c008408058c1000bac805a08001f7080023900b8810018bcaa5000de4313f4003e0c1258000a,
  0x800e6b05574c80c23ecdb8002806be0800060278dc00260580d0012a0800dcd02dec48072097bd8001a0800a8566a0e4802a0800b3f0016f08052080867d002eec80e001d35c03e40803e65001e34803608009a3bfbdf8800ad6c71c000208002d711f800804808012af1347708010080acab0001b080240800dd300c768804a26cf84000408039b300a98c807a13767800360800cb903aa3c800405ac5400b0066764002408cd36d000074809408859b100009c803e0801a05003b788010080003b0e8b488044c1c210004608007ed016a7c80de080890900115880c0417ca800f00b5a88034a080147117de5484060800cbb00c8e8801e08002f9134574806808026d5022dd480220803bb90031c8803813de78003cd93330005ebd995400a2041f100014a562f8006c08023a7007b50802e0802beb0c1a4c809c0807ea700ac8c8014080b0cf000734806a080017b0519008008,
  0x8028070765f48066608698002e080201b105d74801208016db002028801e01eaec00560239e0006401f278008a080230300504c804403ca3c0120204afc047e085805d000300800e044654002a080e53f00067080760800eb90051e4802608090c5000c08800a01e8ac001208001eb026e2080420800e9b008a54804e080025915060080786d0f50018e08b120300001481245b5354004820f8bc001a0354f80004460c20005008003e5080051b006bc10004080021d022b18803205b1a400a001bccc0060080113906fbac801e5b027800500800083080020b04c559003c08012530c2c80829202013c02967f33f0001803500000822a87cc004a080280d001618806408083b10004e0801a1874840004084364f00018c802a04041000380801541000aa0809608001df00f2448046080a6cd000348802a080370104262480b6080139f147908802209c42c0024,
  0x8190090005108018080017b57d260801a081cbdf000b74806a082cdd10000788032080103f003f34802808030910066e48026144b1800482e0b0800040805a2f02f8808024080032b342df8808c08023ad02a6208124080082184cf7883fc080009703762080240fd428005a0801c8b001d94804a3c65b00042048a9c00660800d8b004600801c0800043044f288066088cf9300003c805a080056504387882700800833004ba880f00800b571bbec8801a01d36c002a0c1f0000480806a4b0041b080900256d00006080a60d00101c801808027b900059c800608038e1000d28800608005ab003b2480120800abd01121880720800935038294809c080a18700244480be0802bf30057c080020bb33c009a08000bf08000c51c5c190068080026b01f828819006f318003e042cac009a09632a700001880140800d8d011ec0803c0800329022a6880180243c8000418f2d000aa0c76c4003a080da590007f88014183b200066,
  0x42600000c6808080102080fd51005364806008495d3000054802c468d84002aa1d30801f808001a3080098500932900880800be903847882d80801597001aa8802a7a164c002208001eb0623d0803002c430005c0b0528000a149c9400c6022098004e080c5d70007bc80860db490001c080c5a1000d388008041c080004717a800060080004303ffc0804a05867c0006080bc5d001d60805e0800cb503eed4800e212698001601a5a400962abf7000303d85d0009c104da8001e080009d025dac807e0800851af3b60806648804c0002157a50006076f9d0003c080285b0b768880040800b1b004c5080240800e0909e59880bc24f5b002b80805e5700d12081d412599801ba080004308003a90a1c95000e0800b9b908098806008536030000e880d8082b6af0001b880780801b4112ff9880280805a95000e888012035ab4003c08098f5009c0c8006,
  0x84dda1000034803a0288f001be0ee18c00241c498c006c02228c042a0800e6b0013e08018cb6cd00066019ca4001a080007f080008b262ff1000c03713800300800493008cc8805e071acc006c0807381001f7480a8758fdc002682b6e800160f9e34001287aa88002c08006d3091220804c080029508004190213d90086086a5fd0001fc80b20896e8026c03d040003401b528000808016eb038018800408001d38bcd4080144908080004019a70004a0ab3f4004c1035fc001858a604011ac03c000056026e94004e0fc8f8000a08005ad0486b4836808016d3013dbc80281867bc0044046abc00180de34c00166137a0000e080590300a96c8064080015108003b902e975002a0806fcb0007f88054080002b096e4080780800407ca97d0819a02049400d008043af031554801408152950007cc801e0f56a8004c,
  0xa68b2500000c808c165884032a5f22e00138080098f0214d081ea0479dc0014080571f000d34803c080078b00256c801802f3bc001e084450f000070805e03f564003e3671f8000a15c804001237a520004a19aefc0052080478700634880300800089080010109fc79003c81d470003c15e8c8002408007cf0f6930803c0800a81002fb8801e08019db01599c80d4097f0d100001481bc08001371160a481b492f4b4001814fb140018031464003e08039b30183f880160804ee90019a4806208960ef00002880ee08128dd000894841653f44000cc01ee98000a08058f1007254800252be3000408771d00036099268500000c802408008c3006744804e080020b0a5840805c032df8003a08008f903df7480020800fd90120b0801c08001c1bde0b88050860b180006116974000c1d531c00b822e744032a244ef000a40e93380042,
  0x800d87005910803208020c30010cc80780263a4003c08005810700e480de080a5a700dcb880100cb5f8000207b3a400220e86e00078082d77500057080184cfc80000c08006530030488020080064903f6e8801e08078d3002e9c8016086040008a28d3340030080032b08003fd0140dd00fe080e90f00035080a808012710241008168022270017a0801843000a6480360800cc700a5708024080013303072880dc01d01000480811ec9000240810408058c100059883ac0b25600014bd7528001c08008050052808014080078d005ca88040085044d0002888074080a099000d70801c08055630008b8802c08007e100bf60804e6811f4001c744c84000e080009508000ad085671000a0802afb001d94802a0800373028e78807405d7a0004610566c005a080038b02d9608044080bc23000cc88214630e70003c08001bb437bc8803608014b7007b9c802c19e2ec0006080056501b728805ebb41cc00f0,
  0x13394c0028083a3030002dc80423e04f000540800eb1004578805a0812f1300077481320800b570335d0802c0802dc5003208808883aee8019a0806a7500991480f61e8e2803d8080363b02661880cc0805b8701e2e08030605680017a080268f0a6d0c80160800bb700672080300806b9f0012008054081bb590001088026100acc00305d42dc001044634c0024080004f038b448018122e140012080060d0392d080840802d6500e4a88146080b165001aa4816604389000180764a0001208098bf009c54805c08daaf100005c801c0faf8c0012080051b0588a88048080b56f00016880deba08f40038027e8c00180801b7f00356c80824e409800d4a22690029a17a2b400de69f3e000160806d5d0021b48032080094d12b53080d0d30470020002bb50017819c08000204370c000300800a1f09b6e08004080a745000408801e229ecc0006,
  0x12839c00285e8684005402499c00260a2dc0000c0282c8002808006c501f6388014185ed0000408007b546af8880ae080303b00351c80440800c411097448046080064901777880c8080025f0ad27881da082e68d00012480d208d0d0004e2b6054000a08008a52b33e0807808002e718225080c002a510004e0807211002d9c800603d788000c050910002a0800f470d67ac800608009a30056d080781f956000020805cdd004a24802a080cc91000178806008002510077f8809c08001c901891080a04a08b005f606a2d4014e080008b0be81880320801cb50028348036040778006a495cfc002c04f544005407ff4c009406084c00360805deb00081080300800d2b00c930803808002a1c423808016080180700d1c4803e0818a2b000478803008789d90000288028080000b174378802c08302db0000b08018080074f0a196080100802ba3000a80806c0805dad007f388032,
  0x275bfc01ea080151f003d388002,
]

theorem S0 : RSFrame.seg 52065073000000 52065073997426 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500105451410100551554554111554515501455554555551555515445515555515555555515555514554514555555555551555555554555555555155555511555555555515551555555555555555555555555554555555455555555554555555555555555555555555555555555555555555555551555555555555555455555555555555455555554555555555554555550455555555555455455555555555555555555555551555555555555551515555554555551555555555555555555511555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555455555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065072991808 0x0 D0 7598 = true := by decide +kernel

theorem F : RSFrame.finOK 52065073000000 52065074000000 52065073997426 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500105451410100551554554111554515501455554555551555515445515555515555555515555514554514555555555551555555554555555555155555511555555555515551555555555555555555555555554555555455555555554555555555555555555555555555555555555555555555551555555555555555455555555555555455555554555555555554555550455555555555455455555555555555555555555551555555555555551515555554555551555555555555555555511555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555455555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065073 * 1000000 ≤ n → n < 52065074 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065073000000 52065072991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065073 <= b) (hhi : b < 52065074) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065073 52065074 RSData.cov b hb hlo hhi
