-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999979
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:22:06.760419+00:00
-- url     : https://prove2.me/submissions/f925eca1-0880-465c-b5bc-f2a764a66867

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999979. Every even n in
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
  0x812a87000300805c08003ad003fe880780800685005a288030a34c98002238be3c001a123280004608081a70006e4810a0801837015ee081f019320000440801aad028b58801008bf0a5000048801a0816cdf000244801608011f501a808805a080012508001a30295750002466fc000300801f010036e08048080008302473080040804409006dc8801e0804a5d0192b48020bec864004808008f500e4dc81c80c693610000048586080116904b2a080c0329760014a08250a500006c804208001af1cc2a8800c080188f003bd080420800c6d00b814802a02104800200fd6e8001c08019a9001fe0806208009fd07d4a48072053f18000c0812ed7000760800608002cf03befc80120803d750090d08064080f0bb000288800c0802dc500483080aa10f6940058080012500e0dc801a08125cb000bc8800608045610348148012025bf8000406c36000bc0802eb103cde880480b0318001c5b40a0002a1077fc162a,
  0x77c64007408028c1043acc81cc0c40440408080009d080012524e51500180800199404b8c800e08002a10469e880825684c4002005a94c0034080049d08f2a48092584e5800dc080215b0010208168223950001a0800f31003e14805a0861511000058802e080016139b304803208003474ee1e88022033cb4000808b9e4900001c80e4088c1f5000064800a08000f108002650151f9000208038e1018e9c803a080051108005c9006541001e0802a6b002b5c803e0808a3500b1b88066097db4004203b5d8013608004a900e0c4842608002c50ac380800841c03000a80800ad9001fa0800608006f70043fc80220236d00054cc7a28003e70fdec00100800529003804801472a4d400160365e800da08000611e2b3480ca0803aa902697081d4083adb7000078801e0e478c004e08001af01c230802c810428009c05e7600042061334001e5b9e2000ea083bc0b00007c81a8080d8230005f4807e,
  0x8002f5012a2080202adba00070080187d24da408060080020b226c8081ee08002cf011bb48286d13f5803b603217c000409a187100000c8012081819d000600801208007cf01c67480141e3aac001201e31000060811ef30010dc801201d8600052217c7401860806f1701a910804ea035e40032dca090000a080011963498c801a0811351001f888054036ac00078507f70002a080029517a17c8006081470001e081d77300071c805202d270005a0804fcf0176ac80aa0800abd02459881020802ba9089bac82ec1f38fc01be08004fd080065b003191004e01c0b4003a08005ab03dfe0808c08014cb00999880780835a970000c88030080249b000a188066893f8c000a54e958000c08027b901e6c0806c0342d8000c080078d021270803050613000120800be903c84c802a08001b101588880506fabf800a0256818000c080016f03f0008002295294001c,
  0x306f4002e080254f001fe0837418f008034c2db460000c045ee8006e322634008481751c0046080040908006ad0057190030080136700a848800e080139106302c804608015170513f0800e0b2e4c002a083bae90000a08040080019910c9e080247c5d080002093249900001c803a032460011a08181970007d4804e15ced000860802b4f016f0c801201df2000240800e1d116ff8804c08000c703b1c0805008011f501d4e0838a080118302eb44839a0803b53002fe8801208002c50066e4802a080029308002ef028021000c8f548800380800c310384c88078895eb801985a94d80010080195b1482a880500ce948000a0800e95038d6c8006080022308ec388002080dd9b0009f48012d4dd7000400800bf5002c70809008156bb0026d080020802479000e24805e080de9700015081320803481076e6c8068da581c00400801f850013a480783d65fc001a2fda4800303ab188001c,
  0x80064700433c800a413628002022f0d8000a02a774004e08012b5021be880060801ea1145b6c804a9f88480016082207b0004748066080003d08f790802a3447e400120808b0d0003d880065c0fac00484ed4dc004eaa5ce000960802581040284805008039e50005e4803c08d08c0010100003b1b8a848072080491f00b7d8811073e178020a0806e150002ec855003a6bc000220a400000a01d3f4003c080025f008d9c801a08131c5000640801e29c8f40016080d98b001308808033452800406ca008000e0c2b9400040804e4f0159848012341610001e05e6140018228c5400cc26eca40048cfa134000e430820006a08003357c0164807a08002d756750882b0020418000809d33db0000088010080015108001a500f379002c08010c1067d5080340822e830000788002bc699c001e08196b7000548802e080201b0830948038,
  0x8004fd08007ed002dad00180824f89000bec805208001371c00b0815c080079d0c3df882d0078498002022994800400800a8b0028088002080319900341c803608008cb009098809c0801f85041b90803608000e5080017503c575009608199070007e8803c0800bc3252d60801008000c5085200800e080028d00a274809a0804297057a50829a080098500699c8054080022d0149ac80540800097080042d05886d003e10040eb001210802e89c04c0018080008b03188480080812dbb0000ec80120800ceb020ad08058894b40005c067a48001609d8cc00660800595087bd08014082f0e70003388036081036300334c801e10000593514408004081da170000d8801a0821e8d000074801808b800d00001c802e08093b50044b8835c0800b9b00c740820a08007550206fc800c081b88300110c80160823f3f0002888044080a1a50018a080be0800427003a2c802a0801a7d0ad8b0810a0805d3100c0448048080df7300036480067e4720010808014b1005bf0807808009550c11e0805a12d5bc0060,
  0x22c920002408000df055e48801e081567f00057c802c0800d2d002434804c0800db7008e8c803c0eb19400240800a6703513c80b408415d900026480b408003f10143dc802c0fb774001e0728980036c35984000a08131dd000408800c080038b004a708038080022d601e4080462f1084003e0804705001348809c08016390c08808028080138b111870814a1e167400240806db100d314804e0a6ae8050a0800115013df4802025d84c00280800a85002304800808c061f0000a4805a08000fb04c2b08016080035f00870c804e901d8800020800a1f00d6e48042c20b0000d00800d3d008b2081a00800239078f208010080006b030c00805404d3880024872a300110082bf550001d0803a74e6a40018487bfc00e608031030030808060080239505e9c0802208025e100f42c80b00c6c1402740800d870054b48074080298705614c80e24f9818004814c538001408045770004908006,
  0x80008b05f3c0803a080a4ff000c5480020801c4b015ce8801c0832b0001a0800713445eac801c08ac4d7000024804e08004095fdd6880140a74e0001c3d0b1800846d97a00030081133b0002408524398c6800e201eec4002a08008f90020a08038198cb000043797280012080243d051e648018082098f000cfc803c08000c11fa814803c08007e120b7f4805010eafc003c4a302c00045ff9ac012c2534ac001a0800511069368801c4c0440006e09d30400a2092cb4b00002080c40e87880030a66ba8001e08000e508001af01911d000e232f60006c2f87f8003c08001a308001eb07eef1002a0832e55000494806c084584b00008c800c0802c81004bec86b4080404500a204800c080035900439480220265c8003c925bf0004415f368001c3264f0003008023290013508018b0244000c66a1ea40018080eb07000aec8006080153700b0b8800c,
  0x20f280012661404002003f22400060800fe918d558803a0800a49001c8c802a021a20000226e1ec008e8748c0000e0437fc042a09273000b436fd98005003e158002e0355d4016833228c00ea9374b8003808f22800663637cc00d01ddd8c000e080019112ce9080100800067a1a090802a51774c008a08bb7801080803ed7040ea88006b432dc008608004e10041e0802edad66c000201a0c000280813ae30001508014040a48004208008590383bc803c05fd44002207ce180098080a1ed00332880420c6d7c00fc120424035e08075eb0177608012093e86f00000c803e080110553f800802e080044f2c6b2c805a080006508000b5324c9100fc0c1668021204e77c002405a184009a0800101080010d014d1902360806c9b00232c807808031450007cc8006020270006a0cfe7c006e,
  0x801b6b01325c8010080094f004c5c80080ca0297000004807e0cf9e800100854e7b0001c8800e0200d40022080205100082880620800b7b00e7a48096080091d8a05988450080016703305882880804dcf00c938812034b2c80142b917bc00a80f0ec40018080f463001b9c80260801f75017dc8801008a5847000018808c08002950915d0805e04074c002a08004a91e54c0800608005170bbfbc801408014bd002f6c8022083883700037880360802e7f0130448036080b0b1000150802001e0b00024d9cbc8002222299c002c06e89c020a080553d02177884620801f1b005ad4833c01becc002208005992167088008280138002a024c8c001c271c14000208004b13a731880721aea2c008808000bf02109c806c089345b00006c801e080151f135ed0801202934c002a0805c870014888012080071330537c802008071d100038c803aa233c0003c0b61480008080045d02c1988010,
  0x8019fd0045d0801c08050e3007d8880802c06780018080017500b828804e080405d04d36c805a23c6c80042080f779000b8c802e08002dd1fdc2880860c679c001004edd4008a08032770006a881ca08ca8c0378790ebc01b40803c1100231c802604af200034080028702d6a8803608003f1035e14806808026cb000dcc8034080399100a29c805008002c506a44480548fe1bc003c02d19c003601c2e8000c02e87000283687c0003c080018d09592880240800337b676008012062e2c005402e164000201ebb0009cd99a18009a01c464003c08013eb00c45c80720219d8017408001eb029b808102080025101a8bc848c65d5dc006e01ef38001e0807bfd00484c80a008000a74d280c806c53fa0c000c0b544c00380800eb901594c8052080050374bd28808c6bf7b00028080019900bd608018080036d0e4090806e0803e1d02aa848018,
  0x9289ef00002c805403cfc400160808923000d208012080058f1a15f480422489880074081600f0009b086580f26a000920ef6b400160804ffd026370804e08018770052bc803676b22800fe08d81ab00004c80544416bc005a0247f0000c33545800100b2908002c6a7ba0006a08002cf07047c802611a340006a0802d3b00fcb48068081753d000ddc802e0510c0005408002950434e8808410ac70003c02aaf80008080296900341880b4083e4cd0005e0801820a370001c12dba8070208120a9004a7c804a080e9d70003e0800c08034ff00098880469e4c2400267b775000480800161023d2080526d0f4401980759cc00540911c0d000054801e024b880008034c1800120dfb4c002a5ed320000602029400187a659c0042080277301a92080040567d8001a554414004c443dfc006e,
  0x858fa30001a8809408003c7010f8080260b1224008202ed10003677a7d400ae2d7ab8003803cc88004011a5b8001e094e42d00000c802aa9f3f800085ea9c8002e08002c506036c812608816070000308002080089b009c7c809a085d479000048815e08005ad003acc807c08005d1026cf48006095c691000018806c0809c350004208006080321500db3c800c08014e3005ba480080fd4d4013607f74002360823fc90002ec82a608213a3000b4882400813e7d001b28806008001912a218880180b9c980052080013d08002b306165d0036b440c80012080028d0062c4801a9550900010080009503a530800e080010f08001250242b500060806065005d3880e41461e0001c084025300007880303d8eb8003c08000b396603080060805441000954803c0801615001dac8074336e54001608040450227e880301a4ac800120800b6f001ac4800205b81000be1d999400a20800e3b004ad0803e,
  0x809fc10021a4800c0d0f3400040800f313897b4806e0800b5d0028b880ae08192130000bc80c49cf8ac00da08007c301e79080ba9232e4005e08000bf0706e083e6080da090003ac80dc0801c8d0121ec801e0800b0364a460801ecaff4400361a3388001408002f50133f0801c0800ad90cd2488062122dd4002a0822dcf0005808058063e70003c04fc680014522970007608002a100561c802c08000c501849c809608018df002240802e0800f0d00174c82300800cf715ad5c80dc0891a09000024802429184c00060ff6180072080096b0b2c5c804e0806c9101d32880081961f8006681373c0024200d740232a7fc10003c08001332b6a88801476b79000a00811e3d0004b0800e1f83f4021608fc7b700005880fc1292b0015c6ae7b800de0c333400340800bfb04df04800608020ff0ab828809c0802b33008b50807202337c00600f36b40032,
  0x8004098caaac8114b41264032e0845dd3000240803c080052f040578831408071db00fbe0820808008a50024908044081a7d7000128808e16d4240030080cb3b0007a4800e2a7d50000c035378002408037c902a710800402ea2800120800b47004674800608004d500c2b88042080064117e11c80620800493005590804e0815e470003d480460801073025f08801408017e9013c4080dc04693800860800a63001fdc804008002390800269007d4d011004020401c00b0b8c0050080493700064c8078084871b00021482342ec83403f0080269b010964806408009f500783c801809aa9a700000c807e0804a4100f0f0801e57678c000e08021fb0372b8801c0800ddb06a800803008000c7253e60808401f78800128b02540036080020906445880080802b4f007048801008000c149b7c8803825a9d8000a0801de10018b48006080002f08000bf1086790122080c577004a2481480800083c5211c81a006e33c00762358780092,
  0xb032c00b4428e040060080540d0005cc8702828f28001e03143c00c40a4c1a500000c800e080015b08002390560f9005208000df04436480323f4150001808002cf029f00808408de7800300f31a8005408002a108c350806c080013904c388800c080026b0328008010080008b080031310bea1000608073df001cec807804d7fc003005f874003808007554b6fbc80040d46940066280d40008a0a9fc1d00000c808a0822ae1000528801204353c001437cf4c036a08009fd035d7881280814b49000ce8822c023010002408182710006188014088ba450000a08090080481d02ac4081300ab8a000720800cbb03603c801ab4645800340fee20003e083680b0000d4803a08049e50055508012080047f289b0c8038080007107dfbc8030080138724fd6c8024080ae7100a9ac8010048b0400ba0800f7f0169e080320902cc005a8bab28001c08c371b000090800e020f2c0078,
  0x6e19500034081607f000378800808004930d2668803430bc10005a5ff6ac000608003b30c5d30802c080684b00edb8800a085da550001d48012080017b0d3fe0800808000bf080042502b0310048080016f00fa0080180801d9500ccd0803a080004f08002d70b0a25008008002872fd79480780804f09010c3481c00800481053844802c084b04900011c80760800db7009fd880023e14b40012080044f08004fd009381000a0801139004bb4803e01f730017235a4a404f4080127300862480f4098a5e900000c8006080253d0615308002080748d00020c803a1c2f78003c080025108006fb006cc1003e0815c8b000cdc8058080023b26d48c800c080013d3fdb9c801202a648002011b2b800242a4f30005e4e0aec00200802063021374800a080100304bfc0807e17f214004a08002f9081a30802e080016f16da3c800ea16948002408003d107751080486a4660001c080014b38be18805a080003b080010d0ace5500182cd90c006e536e180012,
  0x3d094000c080031d08003c702228d0012076d4800483cced80036082bd1b0004f48046a37430001e559c5c00de0833aeb000078807a080137b005d4c801c080067f00e754802c0805f570002d480400e5ee400a2181d70002c0b85c80424a4a0f0008021a670004208049ab020b24801e6ca150007805c8600024080065b00c5788022240a740048041ab4005c080a5110059fc807815f2ec027c0800f6b4a4014806608043bd00534880220351cc008cad2b4c00f0931a74002239184800200801639278f08803416cd70003c080144d0b1108800208079f700fcec80041243bc000c0800a7f0131dc80300800acf00188480783e055c0104078bfc006a080031300b8088006080224b0323ac80441b442c005a0dbda0036c0807415008678822602244c010a08e6480106105c9c001208006fd2876e88014,
  0x31da9000da17a9bc017206e02800aec20304005a08008ad29374880440c58c0004603ee74002a08024cd024de0801a034e0400dc080006b06426c800e080ce1500054880180801b550ec038805a08a29a300002c80721954300010577590000c08000430800049051d3901e2035ccc02a4b0d80401b23ccde8004c080810d00fb10808c08017f51179c8800c081f65700046080281dee30002a081eb2300009c804803ba84003808022bd0ef4ac801c080014b014874801a0800065080006b0b94d1000608054fd00076c801e1e4678008a024b1400b80a82ac008a021570037a08000c7390e548036164fb00006024194000439e154001a080507700066880220839ce5000174801e08012470575b880440800623275000806c01f5b800ea0804945003434800a1c1f40001408013070014a8805a6465d400dc08000fb01f5e4827608001f708005170089410026,
  0x5119ec00266e88400028081669f002a30803e0eb70c0210090c451000014802a72be00001c081e64d0007f8800c9e4db000a8080016108005290104a1002c79e50800460887f11000024800e027020001e026a1400880dcaac009008000290f44f48096bbf2180018080141b00d4288084373cb003b608001e70206b4803c01d1d400046831cc003e19674801bc080007f0218f081e42ed658015e08001856bd3bc803608052eb0037408048c6cdf0000653f9bc0004163eb40056080281f0b6d50805208187f7001b9c805a08001cf6a270880029bb6dc006a0800c1100fb408002c65a8c0028376044005a08006550049f8802405f6100066080bc33000294800208074e70002e0807008002b345cfc080260d201c007e2a788801f60c653401b206c48801800800119089c1882081a49a8003e33949c0016,
  0x8007270117f8802802bf38012008000a70412f880200812b110000e880de04ac74000a080146b194ec8803005329800326c43cc00480817ad30003f4806008003557218ac807608020c30f3fa880020802231002a94800a08017cb002df08068081f415000160807e080017b080025106faf50022b2f56000120808d9b002034808008001a302281c807804642401620808ec7001c5883a00810b950016c8800c03fb70006c0801e71000c78800c0298800030080045d02676080380964d61000010806a620d6c00381a138c005adc24b800ca02559c01e20289a001ae669084001e08000ad08000c7065ad900180800bf589daf880020801a35004754801e080002908000a3266c190066237644003a039198002008068630009c880880b9388013808296d1000258817001a82802ca08052a501e8cc8114073684005a08099410002188036019ea40010706d1c009651c8d00162,
  0x1e23c0034080144d018894804a0c4700001c4adf180014080201b0408a08012080438b00058c801c5df06c000e0801b310024e8806408010870622e080780444f000200800e2f3831b0805e0835b3100006c81f808b3c690000248110073e440166080029308004eb009dc900da05038402e255c72000100beb000032ad809c004c08000a308002770896ad001eb26e48000e0825e1f0000c481bc02077c0034080760f0042cc803c080051504c0a48002aba5d0003c23f9680010080365300f498800e09cfdc009c2687cc002a0800fa712f070802808000c73f7140800c080089b07c698807e052524002a0ea588003c6be860000e0806791013db480d208002410295a082bc0bd9a800e408092ad0029a08032608fd400fa08002c555d98880de08006170026648204080433700803480022983c000d208303e90009f4802a2cfba8001008289cd0000788020,
  0x4c19000dc0be12800ce921dc4003c6bbc84002a081c83d001130806c316d08019e164d4400e406845c001e080486d010928806c08004cf08b360801008012cd00db008080080ca4b00200080fa080792b000954808c080293f00089c804205dd100022083323f00017480446f29e4000a02b1100030ab4830006008005fb007fb080aa205ffc018c080075500a42480e408011d104e43c80480819d650001048034080265300141c80662f39b800420cc81c0008080cb3500070c80240800c2f3c1c4c8046080215f08577080065d0a5c008c09183403a0080b11d000cfc821e080151f142b7080400800599005a9080b408006d3003018805a0802f0502f0c4803080a384002625bef800180801e950fe9a8801008005d10a336880d40848743000110806608051c10009d4803a6d55d000320805c33004acc8006053780005208004090247d4810e0800be90fe4c08062,
  0x98706f000018805c0801a690795b080120836283000044803aa80318000c0360c0002008000ad08000ef068201009008030d100092081904c8cc0007432a7880154080041b0800581006331004e047ebc00e4080193113331482a81164440214080024101e8648170a0e22c00585d1884000e08035b7011438802408001d31c6120800ab93f4c00720800d7913e768808a083bff900003c803c08000ef04dd3c80200812d6100020c804214ca6800660821a910003ac805407ce8c000a100002f4125f08044022408002a08079cd00029c8064080089b17c07c80c8080202d05e1748018183b6c009c113e0401d202b6b0006c08136e5001b48800eaeb0fc044802409c018c08008cb01911c807808050fb00ec34805608170bd000a28800408013ed09ec108008081057f001100801674880c004a08001990464c0804208014d522460c80120800c6d3dc648800a6c0cfc005a08071cb014bb08050,
  0x802e1f003dc48012081adef000190804e03899c028e02b888000601c2d4009a08015cd01db68803c04a760006008000bf01b66080aa0807b3b000cec801e0801393026470800a078084005a0a1e98005a0a1574002a08011150825008044457778009c06b5c001360800053269e148036038ef8003e080445903c49c80360492800046080472f00071480ba080076d018d80805450b818003c08012d101afa080bc0800d81069f98800a398b14000208061f10004d0818403916801e6318cb4025a080119b2617b8814a08002bd012b24802279e03000780800f070130808014080003d07a0d8802e080e027007bfc807201fb78001e08002f931827c801e0800e4b786a208032168e2c004e05a3a0006008016f900f2e08220080275f028860818808008f53bdd3080b40800905006d48817808005774936f880080a9828000a9aeec4000e224a380028,
  0x8092d50001a4801e08001f723e308801e0801085006edc80980805453008dac80d00814e130001a482122dac58000408188ef000330862a08008db5dd71c801201aa18003c08001b7023a00802608279dd000afc800c08007c900ab2c8046080240b01c4d0800c080f30b000588802a21a5b4009038000037e0e2480b016f07c00060c0e1800181a5bb80040080e329000e5880420800fa343439480080f6ac40016533268000e08002cf008984801808004d56f97fc801c0800049083f7c801401eb2c007001a7540020a21184018408001af00f96c800c080011935f79c80720c2598001a3b480c01840b616c0192083ce9f000048827c0800269543a80832a0800d8700b2d4801e08001cf03435080620804177000374800a08007f701e1c880680801697007588803008003d1573a78803a0800dfd19a664801a836540000405c5380002083f90b000424800a18f06000900d53000026,
  0x800071206028802a3336fc0030080a8b500060c806c08000ad7d1c0c800e0800b1100a7e0805a177fa40532087f1800443dd6c000e8080292102fcd08080030b50001e100000d4ba1e48012080009d0237d0801c03a8a8001e080061708b37480b6083bc6b00005080c0080a40f008410820a07c75c003c3d52a4005e08081050011e8801808136ab0000d880120810c3d00102c803008004452717f4800c08022750008ac800208259df000538804c05868000c01d1f00004a08017b9000cd4809408024af0fb22c804415ea8c0040c0b16c01a008483c030408020fb00180c830e08001070a2fb8805a13954400180916b190000448018b7bd34001e080172702cf08800a4bc39c005008025070569fc800c25e944000a08000b30d9ab8800607a10c000c08002830878dc804e0e94a80020081306d0011c880de92e33c00600801ae303fd54801608010f105df00804e,
  0x8032c9004eac80ca0800a570d7bb0806c32cc8801b2080712100031c80a608003a1093eb880080452c8006008004eb00a1f8805e080015d0b2c2c805403888c0020080aa4003c08000250cdcf48054080051500ead4808808006110eb38c80120800d2b0085e080140803ae1005fa8801c080026b00a500812e19249c002e051318005a13763400200805e210002bc807c112584003208007550021b8802408002412f5d50802a08000e332150c808e080004704c8c0806e0800ffd39c3d4803a0800623003210802008084f70003b080120c58dc100000481fe0947ac900001081f2032dd40078094f39900001480160805ced000b70807808005991af0a080120e496c008c08001d302847480900800be101ef5c806008034a50100f480400800dc93d76648108082481d0004bc800c080681100387c805463e75400900807d3300e7e480ea08000c71d304081a6081395d002d74802208036070047d0800205d034001e1321d00034,
  0x43cd38000608004eb0044848036395a1000760235ec0012ad75a0001216770c00180806e890002ac81a01aac7c014a0805a290099588004a8a650008402be480030080118d061ba8805604630400521324c80072058974003208074b901abf080fa19569c008c08009070044ec8040636894014c08003557ec64c802a08000a301bcb881c00806e330009d88026d4f63c001e03f3700082081a8e1000804804a177dd80154041a300008088ae000341bdf6800060818167000c0c812608071330034e0805c68fbd8000a02b434012c06501c021c0806869005964804a67dc300004074e38004408000971252a0801e092c6b9000014803008047870132bc801002e3a4000e0800611055ec881cc080179f0063908272090e365000034801c2b06a400240800b9b015c2480ae081b4cd00129080b008001cd0125908066,
  0x844188000e14e1cc018a08000f1013878809808105f50005a88094d8cf6000080801625006a9081ea7ac9ac01160802d0703a0f081087e9ac0001c0800955006f1880900a1c580018b567580060080119b00130880d2055ddc00c80ee99c000601c7c800a81a4448004064fbd8003e08001fd00930480424b20a801d40806c29000440817e04482c00a20800257080064d009901001e0aa9dc00d4080015128ad44818608086a5000a30807e08694450000648016020f2802281e1458009213469c001827c2540046095aa8001a080efdb00193c803c080258d001c84803429732400243867840098080051709dc4c800a080000d08000959d7629003e26bebc00704ad93c003c0800053080007107299d012015b31c0030080068501089c802c020234008a02a308021a0803401015dec8062268ac0029e080022378f8c480ce,
  0x70abc000a0800c91005a7880200806751000458804608270e900008480ba02f35800540800a210035d080de08064210002dc802c0807a1500200c8070080074f016404806e1ab4e000d6080041977972480ba0800335016080800e3d5e0c00241009640030136abc002e0800b6f01a520801808008230030f0807802cf400038080222500793080180801d75016a6080d81e5b30007c08001070800161028f9903b008008cb00d7688016080043f015ccc801808b795500002481dc080e3c5001fc4825e08006d908b1c88004088c6f30000c08024080394d01a2988008d6d248005208027b9026c64807a03d55000ba0804c55000a4c805a16e5f8000408001e70080a0802a082226b0002f4803c083256f000954801e080127d000c18801809434b900001880c208c638f00001c804208021410128208040795960006c08041770016f88020217dc8001cc875d0001e04b3fc001208129af00027080200820a550002308004,
  0x853328000608010b1001514803c2d1c6400b80da0c4001408000c103095c80180814db500046480067aff20004808000e30800191013d31003608001b70438d4805897bb7c00f001cc44004802de34004e1f7388002a08008bf02fb8c801a080002916b1608036071e340072713a10001e0bd91400545647f400dc08000b519584cc080082f90b00017c81e00800f6b43b32c844210000174515f0806267d434009008012fd000c34801c6f32f40008043e5c00280800ed115f33c801e08012cd2c4528808c080309501e2e0816e080b98d00032c8018086e54005a080268f003b208052080031d006aa4800c08097250018b4803e080040f02a7188028ad26f8004e080010d055c7480502a0064002808004b1037df480840812f5b0004bc804207f440005408001b70286f88036080763f011a5481f409a045b00001c80601c29f402760808495000a8882bc08002dd021360801a,
  0x91dc8004008048470061c8800c13a790005a08088850007bc800209eee800d208257db00064480a82000005955b1c801601ac88001e1255140012048558002007a548007850eca8001c0278d000a208000950256a480ba165b5801dc080565d002c80827a1ed0a40174080b201004d1c800e024bc80060100108001c6e32b00056080024b09e6fc805e080a153001c088092033ddc01fc100004f61073480920800b9b002ca8801e08002c508b564804c0dddb4000802378c00a0084b04002a499d10001408010f308f128804c0834d4d0000f08014bbc3a80016083a027000144806e047a800052080004734e2c4801a08000d308001df016af900220864585000024834e08003774021f882d089f058026c3187100016080032900525c80442e4b7c002208064db005f888060080e8e1001608814408002953361b0800808000c70200008024,
  0x8038ff00f89480440483dc00ac0800f6b157a7c80240805fb3023f34804aaa8730003a0825f510000b480120843ebf000048802a0800a13007fbc800231550000764beb140018080a87d00824480180264cc003208031db0006d08040080103d3050d0809e08026270060f48154080125f083bbc815606c3c0015c49a86800ea080094907cbe484b00802a5f001e9c8072049050000c0825d3f000078802a033ef40002080150500d3008030087074b000020809c06e5b8003c08000ef430af0801e080012508001b702a99500240803aa90013ac80300800d870077a480060802011007a0080540804e850232288030041bb8003c3f5480004008003cb19440080143f38f8001c1b4aa00024d9a2f8024e08ac2df00003481a80811a550004bc8188082625100016480cc052304001031bc84017001e40c002a08061390009708058100001308000354325410008369d9000cc08003f50531f88078,
  0xc67aa004e2cd1c0c00120800be938ca5880340258f00020081a981000cb0800608003478fe084802e3896580068080d513004eb882200340c800420b7e7c002a023dc0001e08014591192d4805c080291106c1cc80520800a6306f43880800812239000ad8805a08003730062bc8070081a99500009c802c08182390001dc80060801777004a5080a028b030001447706802100800101045f58807e081b5c300016c8070569d0c002a0800823003fa8800640e21c0018cff63c001a4ed3780028585be800f20802737000ba4839004b52402460204f8001c08d2d03000030805c6116c80004080065b010a10802a080059f092acc808002107c001e08006ad0033a0802e5d9c6c009636bb980012080217d0075b480320d7770002e0800c61002a84802408511c0012c51a68008c6e67d0002e7b03e4002a08001cd05cd00802a,
  0x2ca60004e0807ebb002a3c80380806109001b2c8094080052727462c831801cc74003608055a9016c5080320b35dc00a608000c5146ca0800809fac5f0000108030073730001c0811989000978802c080013d080049301166100606a8820006a08e85130000248248080bdeb00020c80821f75f800920ca5ec0082b4acb0007e080f0670026ac80de0dc51801521203a4001605fef8001a03cddc00360bf5a80084140660001e0f637c0006023cf80112080055d0074c480e60300b800b818d39801620803d7b033714808a080f881000d208212082869700017c802a080635f0225e880665f24ec001e0ef9e0007e7b58cc0040080058f0032048132271500014404f69800080c06f8006018b78800fa97da3c002c22334c000c04a55400580801c091d4d5c80080802513001acc801c080024b2f5e848156,
  0x8003e508003f10048bd001ea1ebb8000c0807a930004d0802a08051a300032c8022091b1ad00001880060800d2b01c0bc803c4c8b34006011ecd4001e086e09300007880b6080169300fc74808206cac8000802bd1800520777e4000c08003fd06672c801e082494d0004808024080003b07cb78802a096f240038030ea4006601a428001e1519f40022082cc5d000108803008004b103ead8805007f16800a6d07b44002c080028700c4dc8058080a3a5001284811c28bb0c027603583000d8145a00002a081c07900118c813e06c4d0010e028c1c024c1747040028040d6400c0080049349e60c803c07d064007a55ef40004c0802593000828801814542800240827c170007b0801808001f3020400807aa2f95c001c085af8300018c802622f358003a08002bd00ab9c800c0c2a2400c639a9b0002a7deca4001e,
  0x8012b3064d10800e08015f700c8ec8138080a9370007cc800606989800160800fef014d54802a08492fb0002e8813e105bdc004208000350800239047e090024085370b000090800608000d305a74480180b9d6c0006080a079000168802a16044c002a85d100000841db50008234a69400380828e1900037c808e08005e7428a60802a90a83c001a01eb780016080103d00a88480304aae64025e2939d0015c022ae802cc080296501f640802801b0900014680c38000c06829000120b2f04003c40232c01300322d4009802db24001008453d900003c803e0aa21800300a3e5800fa08009f506f57c804808093110006248120020e2c00121fc620000e3f1f7c002a0806511000710808a0801f0103c14c80600801d9f00088c80360acd90004c080003b081828803608000e308001af0b12ad000208004cd008e78879e3e98f40024,
  0x80040f01080880a6080084100603c80200800107054fc480040844ba500050480261a0e18006c080011906c7f081fc08003cb0800557008209004208017e900d7c48006c6eb980050080056500e498802a085c940030080bd1d0025e4803c0816e4300080c8012085c815000038801e08a2fa100002c805233aab800ae2bf644000e498ec0000c08025e1004cb881a408181010000a081c01a6a6002cc0c3a48002209eb9d500000c806008001f70267cc804a0800bcf0083b0802208002514cd124804e0800da3005550801408003d7159fc8802229c76c00060800c6d7a6ef88002d7fcb4002e080d9570002e88114080266f002430802602b81400161c8bb8004e24360c003208098bf00054880103b842800420827d610004d48030082577d00009c80660807f6d0023b880300812a370002e8800c72117000804157f0020a081316f0017e483c0644774007e034d0000485422100010,
  0x802cb704e234801a0801ad51092f8806c8474300078080006d0800517029d210118311d90000e841b1c006a34af40007a0814ea500076c819e0298d00078516220001008001f70f6180803e080016f00ef14805208019b1023ca0800602f88c0020080316d060614803a081aa8f0001e081bc0800edb0a6728801408003291fc400805408008f900ed88805222fd94033e08000170bdcb88180080892d0111c881ea7d721c0012042840002691579400040c3c0c00121a0808007e08142430003248098081fec000a119928003e0803f7d006604810069678c00ae24d23000501374b0002a088c41d00004c80360801e4f13d9f0802408012d10f3758802401f540002a0808f15010b5c803c03e07400580802659017c64800e086c83900006880405e1658023403b94000aa08b093f00002c802a0802ba5000878806a08327eb0001a48384083c41300030c807a,
  0x801e95000ca880780813d2d0008e8800e091aca300004480600d442c005e01d6d0008a08004a9014fc48066024d50005608e3b4071a082d0e9000070800c01db78001c08008ef66c000803208ac8950000a48046080023b0e11b0803804df6000b20851d1300006c805601b83000a63ea6240026c4a398001e08005d1d8dc3c802e25542000fe08062ff000b8c800608004bd041ba8800c080c41f001540800a08000e908002d7095a25002009b3b400161848c00036084784500006c8096268a58000c08001a50267f080e036ee10001c080b17f00b17880f8080007f01fa1881482780e800b4080007f05a7508128359ba0007e2cde54000c025a1400100801da5068ea481383b2eb40374080594500130c80dc080170f00897c800613b870002a01ab2c00140a26c4007814411c0034839c7c006208007e100a688806a0807b4f0068f48024,
  0xa4b560013408003730ad27881b00ad544100000881b608001cd080062f00f3350012021ab80004179700006c08001e700fbb880540856a9d000180801448e048002e100014b0133bc808a080769f0015a8802a34e0cc0036080120d0a2528800608014bd28a06480969af65000260b434c00400800ce301ffec80020acf60005a8535bc002808003d70043a4801e5f86e0003008027350f2880803e029d3401303944ac023c08111df0045ec819c0819f270005ac84fe0804b0d000348803e0803cf100088c800ab9a888003c4af070001a080c24b00031c80160800025080016f2177d100020829d89000284802a984a48002e2f7f9c0008083ce9b0000bc80040800c830069e4802608001bb5412f8805a080be270001f4800c0411ac001e27d3700042596ac4008808004eb12948c802424d77c0108080039705109c80080475dc001c08442c005c02594c0076,
  0x22344002a032b98002a081006f0026f4802c16b04c003401edd40020d17bb4004e0801cb50cc5d8803c08013af0932b080be0802a6d00de6c80ea0805a29009c00801a08001671ca9e4808a0806341003298800a5ec86c003e080089b0031d880aed495ac0046080033575f9c0803c2a4788004410484001fe080161909c64c85582627bc0034b9565c0006080011b02cfa0800c382098008a089bbc00569c58e800280800617004c3880aa080005316b3348036041d5800640800d792609708006025944006e08006f700f968801c0801cf9002130800608041110138fc8006081e77f000858806008016c30c0918803e02ccd4002a080181d006878812003bfa8004c1c4c700006080045506a104800e0803a6d000bf880780805e8b0006e8800ad0b30c000c0800aa9523104800c080114702e44c8030080085905067c80360801d35001e4881e80805a0d0002d882bc,
  0x801693005514803e4651c0001c0801ca3104c5880300800ad92eb2288038487958001201e5bc0034044ff4009c082e32d000b04806e0808ed30022888040306048002408005290eee308044821c780064080eae5000180822a080134907520c803402048400e0a4274400ba0989ff100001080063bd88c0070082cd40230b102840174080025101352c81bca735940066080024115fce880040801a7b000b7080240801aa7007f08803e01a35c000a080015dac57c8804202b224000c08012970bb56c801801a8bc0032071128007e0802e010011bc801608281870000608030206e80000808017f3009d908090080578900065080460800f590b7144821e08005cf0192388298047b98002458b9f0007801bea000322f543c00a00801565001d7c804a4434880130532f38005a07af4c002a08000bf08001c911a1810030114ba0008a,
  0x245c800520802897025b6c80260803eff01f328802a0278a40024080137b03c58c80283ac71c00cc24eb4401fa02558001cc080c989002d788320487b28003602b694001008039ef011cc4802c3b1e54003c083409d0003bc801e08a3b00004033dc8003808206350005988010080046901222880a2b7f09c001a080040f7958008018080585b0005b081f6906c840062080085d61e520806a0fd6d4005c0413fc005ebb504800c615746400487f49c402a681b5b0003808008adcf6b00803634ca840048080064900e7dc80180800d8d0011a480040804963002844800808007f71457e4800c08058c10071bc800cc1157c00ae01cfd002da080b1b30057fc80980330f4000a7633380080025258002e08060790005c4800605799003c8034cc0000c021db800581761a800d820f7480006,
  0x12e814019a080ac5b0004608030080018563e8c080840887a4500002880ac080158f0043e0801a115aec0052080dbcd0027d88072080010700e364801208004a30ae180802a07fca4000613e6600012080664700078c80d2080069d05cbc8803e30c8d400281e4d94002a42d968007e0c2d0c00fe01f2400006080863f00b9fc80220800853045bd0808a084ce1700003c800e059b40002e03ff84006808169cf00011c80a69eba8800ea0804d0f005f9480321305d004420804393013dac80140bd65c015008438c0034080022d201bdc8066513ff000fe080178d062954802406167c001008074fb00380480f205e6d8000a27b2140012032af0009818b660001c29ae28007a08004430bd7c4801223cad0003463bcb800500201b800ca094ae1100000c80c6080017b15ac0880b44f2600003c08051f70041888050,
  0x4c70f0016c100006ba116188006099b9c100000c80060520e0003008018130378008042868ee40002077d0800040802e6f0024f080a8b6dc6000960801d1b000c5480500800515051dac801675c5b8007808001b113561880ec08424f30000a080de051a6c00420801aab0148a0803408011e700a6688032066cec00cc029dd4019e0800dff00148081420805a2f0014dc801e99e94001260834a6b000054800e0801c3d000818802e0922f270000248014132fc4003a08317a50000608014080146f000c9880300e0858000464d790001e1319ac005673ac0800280800d0f0036d8808a080026b02f25c80d4082aa6f00026c80be39f120009e08017f500119c800c0eba14001c0800b4727fdec800208003a96d9b10803c9ef22800400800011204d98801e08013ed00101481340c5084000c2190c40186225fd000880802573003c00809e08001c102adf483b8,
  0xa90c800240f50a0001e0808491009dbc801e08100e1005208819a080618700970481486e3f1c00320800d3d00718080189a90d00070080060d0035d08006463fd400440863b950000ac805e080bd170007e0803c22b4c80014062f80003a080164f0044ac802a0834d1b000288801e328464012806230c037c080121f28eaec806e200000b39bf98802a08029ed039e7480340801433021054801807f1c400cc0c72e4000608001a301fc38809c08002090126f080180bb8600014080359b0024c88028291e88001e05cb2c002a080028d0e72e88018080da7d0002b8808a022d7c009205ef90007002e1d000b40848c3b000078819401a9800036080050909d49c800402f6040044090efc001e02c498001c0800e1704de508032080221b00362c80480b089c003608001a301165080be1b309c006e080246705b13882d00651e80234,
  0x970b0001e0801a7d0f872480080805083001a548066b75ac800783ba238001c0aa910004e08120df001104800e080a3e7002398802e0800f0d001794801a080006d0e781880100218b800080d0d98003c02d020000a087804003e08000e318137080540b319800be9fb61c0014084a1e900004c802e1063c8008c0805c5100131086ee23172c003808001610d4f6c803408058c700d4ac80ec0d6d3c012632ccc8002a0232dc00240ce4dc0016069510006606d20c0012080092b016d40800c0803e0f017c8880500800aa900a598801008003378d8f88800208007f705ba8c80280c05ac00020dee30002882a1c0001202c91c00240803f67044b8c807a08000c706202080ae08048970006dc8096080110515e908822e30515c002e0810a2d0002a080200801319008f20801c08019ed0538f88024069c6000060800fb50026ac8036,
  0x228f00012080013d0192e4805476fac4005a08393290002108006047694002a080010d080013901551100240db4c80020b72ac800160308940050ca77ac0174080358d00923c80227e399000060800a5700c9b481aa6efaf00512080007108000b30201bd008208d0ebb000018805a08bf5c0042080457702d810805008061910003d080360800f47016244801816949c00480821d8d00083c807608039950015d8804203450c000c080160f0b610c800c30731400aa11b99000a80800b9901306080b803ba30003849a84001da080082301cdbc803a03f0a800261c307c008488c6040094080362303a3a480120811abb0005e8800605496c00320800c0b070e3880222b8354000e42b27800580800e0900115880320801675005d3482200801bc5003294871a08004076e6ca080607034a0001e1f64c400020801a690109a08054138f880094,
  0x2b710001e08073bd013104807e080029308002d70066a900c8080132d01a7e8807c9fab30001e080933b0001ec800e08006790694a88042025c3c00065ab8d800940714c00084032b6800020baffff0000048042080a757004030800c083788b00011880120885e470000ac80160505c8001209a889700000c800208000890420e0800a0824ae70001a4800e08302290000708046081a5f70002f480d8028bcc000c084abf90001bc80a8080077902aabc8036080364f0029a081220996bc0756080e9a1003cd08066d172b4008a050270002808005bf006e4080800805c4d0044c0801e01dbb400529f4260001a5c00b4003c08a198100002c8034080059302360480841a7d8c00240802501006fe480020807bb30108888028029a18002a08004e103633c80420800a2100f0908020080006108002cf036011000402cdd800060801b4700f3fc804a7946f800060802f51006b4480b20385380054,
  0x801597003e4c803851b5c40046034ed8002c1e9d60005208008f900783c8002080aa5d002c68801c377940000e024a94005408018d10042648084082d6670000648226080006d8e22b881f823b698000e080778100022c804208fcf80024bd803000180841d1d0002e0802e080191b0025bc803608038350072a880240803a6d02c970804403c7e800dc08002a508003b300eaf100ae0daed4020008031d5022b4c81da0800bfb00d9c080361963940024083783100034c813c08008e102550c80080800251066af4800a080751f015a50804208bd779000024801e0800e210cdd10800208002e700dcb4810c08de9402a20573b0003cba8e18001e128ffc002a0803ab7036fe8803a080030108003b90097ed001408afb4300004c8016080017f08001f30d6981001a080169f00125c80043c501c0042041dc0000c110a78003080e1e800fe08a973f000034854a0800071043cc8808c0800a75003fe08088,
  0x801b551317d880ae080064103510c80420800fd31392a8800e08002390c93bc806002a074006c080c9af002974810608002a51afb3880e60bd6c09000004801c728f4c001a0eb670000c080091d22c0b8802208042c500042c800e0806b110095f880480803e0500363880543503200004080138b002c28805606678400460f3960005a08070ff00cf9c80ced7a19000ee037254004a7bf46000a20abb74033c1bd814003408064f9007fec801208005030161b8806e080a0610001e480d008001192090f480f208013af0f35188232059e1400720802225000750803808027b9006a0080600800dc903e440802808008590020d080260daf140004048c84001e08005d1692520800c0800b7b0043988074064fa000360803b7b0084148010080094d01703480ae08b35a30000188032243a64003a080083f004e6081c8080061105bf5081a6090d6c02c8083aa0b00005480266c79d8003a,
  0x18c6fc007a08364ab0003c882b86b3cf801c6042bc4004a0800c5f092e18803615f0bc000608032e9015f7080240800595016688802808004cf1b7bd8802c0803979000e00801e3c5d1400640802c570037a4801a032bd800b8080043f042eb880600801517002a1880180c5388005a1dd99c001e080410b0558a880320800f4d01619c801e080127d028fe88034080028d0069f08048080006708000c5047b21001a080010d1ca344807c1243a40042080018d071fd08122137b0c01540800d1f001794812e080bcab000e38800a17594400300a071f900000c80ec0802047055324802e08040f90003c08014058688001608016af07db7480022e400800040801475001320803e6cdb440016d32ee8010208007ed01971c808022d35c001e100010f03de58805e092d93f0000248042384f18001a975fdc007644aac8018235fe54000ac8808004bc5004d80090,
  0x8590390001b0804208000c7080013701cc5d03800bfac4002e16c0b000f0503430000e080524b000b24807c0b874c001a2ea968004e092a44000608003df9d6760801008001a5c12a8080080801e8904b5b0801064b57000142cb2680040020da80006095f64005c080567100071c80ae04f7c80184ada180001a0d844c00048b8054000c0800c7300690c8032080183b00bdc8803001e3080154080afbb002c4086f0080091d0a81e0800e01c814001c03276c004808265c00420332b8000209a64dd000014800a01cb60005008023a70017c080180807f4b009850800636a22c0004080049d040b6c8054d9212c006e0800a9f03c8688054080002f080003b3e3e3100660e3474000a0b8a70002c0804f4900893880340821523000e10804e08010f1021ce4801a245260006a080a3fd000294806206bc080006038d1c0328,
  0x80002508001670694b9001c066d20003004a88000620804fb7003334807008002e7298074801408785dd000064805a093d00000408000b3021c48800ed5cae401780800949002fdc81d0087fc40046080042d0144c0802006b0800004033f78006c0803ee7029e20801e0a890c007e9947b8001a080648d0027048024080928300035c819e021cd003c008566fb00017080f4080ce4d0001c8802c0eebd0002808006850025208030206ac0001808006830042f08044056e48032a5aff2c004c139cbc001e0800d21004e60801aae11fc003c049c8400dc10d874003c2c1ffc000858adc4000a080013742d62080200842ded0000e0803604bf4c00160a0398006c028ad000660813379001a7c8014084ec0d00017c848c6257d4003a085295b000030800c0800577017aa880060800b7b0892ec80323ef46800480804a0302f8d88064,
  0xa9bf18001e08075bb0003e4805c0878641000064800a086f1370001e08086145db4004c080215b15ccb480020800d8b0079a8837002620800200a9c9dd000008800a08003df250c8c80720800821002160807208072770004a480f85b255c0108a7c234009c037474017408000350570148034081147100294c80240800a755c0f94806c97335c00060801c730de7c8808a0801f97001fd480b408062dd01916480620815ba50025a8808408107ab000ac0800a8b2594004408004ff01c2dc8046080060d003d6880cc4453800032082bbe500040c803c080127131dcbc803608022750097d881ea1e870c01681d1e7c007408030c702b07c802e11bc5000180800d3d0059a0801a0800101080016706b045001c0a155c002a08003f5690d20804abd3c1400280f65ac001a081faab0005788136d5384c004e03d140038008055ed00814081d48a8818003c083ebd5000160801c08006bb0dc8488068,
  0xd6164000e0364600028080035b13c650808a080258100ad7c800c08011c5000d14809e08024bb000ce88006080d8290015bc80180887fe300002c801c08006fd0508d48012864c90007a080222100080c803a0f262800380a4ab61000008817208005fb00ee44821801db3c04600801d710528b480c2053da0003ac48cfc003c080009d080017b0364a500a8043a9400140801b3b00b66c80180b9120d0000048036b8a960001602e5cc003e08009d91068f88048590198000408011d1001aa080140425f80042069694004e08200470010588046d950fc000608003710800397004801002a08004cd0051cc800c0227ac0080b84d04007643c4b8001465548001c849801000781c0300057c4ce8780028080d1170001f8800c5a1860000c0803d3700415880480fcd08001e080003b0800191110fad00260808909000490809c8df7780010080254f0007388018,
  0xcba4800200800dc90a883880a6039d2c00480936fc00141503c4001869205c000618d0580036796fdc0040080016f080029300b88d002c10a0bc004208046df008b7080040203e80044080059f12b380802a0803d7300052c811e0801a510140d0801401e818003439c060006e08006bb135484809408000c7080013301b14500021cc618002a1d0ce400120801d890a532080182058b000046e1bb800545085000008de26f000467c778400143212d4003a08027b900880880140800ec30a23e0802a02899c008a0800551298208802a080d27900544c813e0802ec3000748807c69d9b0002a080e6570004d480540800f2948f96c8074080329f045ecc83ba08042550015888388491fb80002084b0fb00019c80b801a3ac007aa565e0005808001bbad5b908014021628001608006f12fafe4801e045f600066024e04006c,
  0x802a0108cbfc80ee080092f0f7698801207dc7c006654cd38001808004c100a638801a09eafb1000014804008016250109a4803008025e1049404801e0801a170317588026059ac400e80805df100ab3c818808079b7008c74829a05efd801d408061c7000580806a7a3304001a0839a870001b880049545100096080122b001a4c800e08026690107088024039020008208004cf0a3b6c80427120c80026485794001608000a708000e5415e61002a08e71eb000054803e0805f35005ad080a808006413af3c0808464e90800ee081768100048c8030763284005007579c0048080615b00d39c8016080f3410001208012080075701d19c805a046ae8004e080474d000834801e08000251148108048081059d0015608030080328d035e8084da08098a700a9448288313ecc004a0291c800c408025cf000d20806807429000180812fe9000860801e05203c009a0801d09096030806208005fb13c7fc800a,
  0x8012710c45b0805aae3d2400ba1ff688011857b26800560830af90000dc80160800a935e32c080665afd8c00300382a4006208cb6a7000050801809352c5000020801e0807d3f000214808208015f704de20801e143f94003099d014003e080674501949880c406e640015208003c70fd1fc8018421dd4000c0ce0e40018449e240078034ce4005e60a54804340804327003a9080700800a3d008f70803208004a909e8048084030544003008075b500314c82b08671d40024715e54001a035c7800300800c83796ac8801608ba4c002a07b498001208000a708001b1022b3d002a1321b000020e9c5400b4c63bd4003c080bb430082f480d608007c3011d608320b3cde0000c4c0bf80048086965b00005880240806c05002a5080420809199000224802e0800805003ed080500262f0005208005ab01b1748122080aca90007b8805a,
  0x8000971466fc805a0804243002240802488b058000a0596640002080429d0103a0800631528c00880932f4009608005998205188038231ba8009a080058f1b16d4811c080a7fb00197c832ab6ce58008e080020900d05c80a808001c10800371011d25001e08ea4000d2080070900bc4c801e08404e7000060801401a5e80016571fd400261f1540007e8006fc0064080057713e90c809e0800a6f05edc08066080229f0012bc80944669d4007a0800119059a58806c089f0001b6080691702308c8028080102b033aa4803e0fc02800461c0c2c011001cd0c013e02a22000420800a1305dff480043eea4c003c67e444007e080095f021ae080065585dc00122b149000120800dff001824806664c68001fa080143b024d64800408010b1072e0480240800a85003774800c0808d0100102c827608001c9094f988104023ff000e8059be00038,
  0x5a16800de03d3a400da100010d0cc038814401a5f0007e080021da79cd481ced298d8001618c30c000608003c7004560804e0800ae500a46480540850b910000548012080143b00214880a2080011501223483e6080425300c7d8812a080024b08388c8042749bb0003c030fa8004a2bca24002a0b9c30001208616810000c480040200f40042828d80004a099194001c4589f400860800829b95ce8803c1820f0005404bb48002e084a37d0002048032080103d032ae88028080028101ec488006080026901566c800c080595d02ef8c826a080001308001b1a4cb8100680841e3f0002f080040201d80074080005317d140805a0561ec00400445ec0056080008b1a93e0802209dcfad00000c80381ed95400723a5aa800b8a533a8011609dabc02ce1c0410005c0eeef8000c08009f505cb4080420807e0500025480041294740020,
  0x805c0b000b2481200ecd4c03ca05ff28004808997510000188218bf2288001003a8a80008080321506e0d8808404d7d0002e0623f400d40cdf6d700000480060800233025b80800a080574d0019d480060b6a6000300800119aa40008032083c9fd000164801c0a986c0012228b40008c0354c801f608003b901a8ec80aa0376b800ac0800af31ca37081e80800de705104080cc1566c8000408538150001208002092c13900001480400802d1d00522c8036b456d00020080003b0617b0804808000d3010ee08106080224f028ee4816208009c7019a7081940800e5901cf18800608007c3007aa48054081d04d000be480340801fb501d0348008088932900005c8142083bd8900022880140803feb0250f0824a08001373fc5dc800c24966c00440814287000b2c80fc6a32ec008e08040f702e458806e085247500019c80760809a13000480802009d840003608a5d3d00004c800c26c03c000a,
  0x19f6c00060800f430419c0801e02dcec003c08a25400100e60ac0014833714001e080c2e300693880060803f9100ebdc80540806c19000664837873651c001e3e66a8006408052090038a080420806f85015a7480027f6228002a0804efb0006ac8052031aa0002429b4b8004e080b051000d74800203df18001e22dc24001e04268000400800a613e190080260800aed418e74801e0800209184118816e10000614a72ec869608037ab004b1080d2618754000a080007f0482b8801a08196390003d4807625c668003c0802e7f002520809c09a041f0000188006080018d3b51648008080453102f944802203ee3800080805507001748808e3beadc002a0800a99019b788012647b8c00b408382090004a48008116944001e080041956e1908040080d8fb0021f0800622d454005406fe1c0068080a057000934800ac7e1c800020801b9103668c82dc,
  0x80545300151c80060381b8004e30f4f4001e064f60003a0806ee9000ce480e001d2c400280800b7b00d3ec802614887000601017500054110108002ec24ccc001e080048b003f30803665481c00c6055758017a0800047120a74852801b1a40138268dc400261448c800160803607001be4803e081c613000ef0802401e2c8004c0803aa5051ab08032090424003c0804b3b0047b480a008ced05000024805608001916a2728801654b28c001a080009d116578805a0518cc00420800dc9001330805a0a118c0036100004f227a1080a201a84c005202cb98008c080610f003470802a0801e1717d77c8004184a94010a6a772000280817585000f308008080156506b000807808001eb038bf083b2080091d16ea8c8264080582d00030c804e080059f465e588014901ba00016080085f0f468c8014080087100ae4c80967fdaa0002a,
  0xf561c00840802dc700e7cc804808054190036cc80064996c8004a08004a959e31c80120807ead0036b08028647b20004804c0b00098080062f0b4e2080304dadc0000a08002950058ec80620fb7e80322659ff4049ab030b000b2080032908004cd00c39d002c6627d4006a080110b00a3e0801a0801115001ce480cc08764f500005c80240802a9d004954801c3768540012b199f0001208028ed000edc80780802f4502aad480140803ba500f8b48018a6b70c0010080546d00af2c800c067a3400d223f9880072544e9c001a08002bd01c9d0801202c78c00340800209014c1c8008080102b15beb4805a300440005e080fa130005048012080116905e1a0806e080025700ba7c81020800065027c808018080094f0018d0869a27930c005a080052969ffd880a22528dc005a081bbef00009080a40803145012088803408013f30551408050080768b000320803c0800f531c2cf88012,
  0x542d0002a1d004c01340802597002ffc80deaca5a803522287740020080019900d24c803408252f700011480140805d41000464804027ed9c00020804e9500046080ac03a008003208004630f7174802809fac0900000c803e2efb980040080050b021b5880060805777000f54803c088fac1000084850030671c0022404e500048080002b4f7040801402c128001e20e43c019808145cf0000bc801837b59c00160805117002190801402e7a8000608048cd00583481ea0b7c7800a408000c7660500801c08004cf00d93880300802717004c68805a080138700111c800c14646c004e080033b004b0080b608054c50265e4801e26465805c416ea10002808051c1001080801e080e7df002e8c800e0800241035588803a0802add02e7348030111a44009008512810000e4802408003b90c12248006080017b0f1f2080140800e0900f6988024080031d236630804817f0e0006a,
  0x8012d100ba7881686ef3b8000e0f2d4c011247dc48018807ca4800220800d130057b4800c82c4f4001208037a30007c8809c1a6280005a04e99c00a804dd2404742fa45c002617dec8003c082d4c70004108016080baa1000c9c800208000a308000ad106e21004208176450000dc8012371a88000609070c00221b4668000e058ec4004c0844b0d00027c80027c23100004080fd9f00010880320802e1f0074fc810208001af00e18080ca07224c045c0e121c001e082814d00034881565a660c001a08019b1002ba881d80800cc7093dc880141cda400018049c30000408013ff016e78807a01ca8400720db350004c08059e30018d88002083ee9900004c804e080001f550ca880961e107c00a20801b6b014048806a088104001a6a07800018080011902ddd0801008002bd027f30801a325b2c001e080469d02a1c08058,
  0x8c461300002080960955d1100002c806a257520000c03b268002008007d30035c8804619679400800468ac0030a64be40016c35550002a027ffc000202f498001c03b760004e080007f08000ef04c98d0020080a23100286c803a0b649001c408019810087f8811a0830c3b00007c8010080050948d26c884208a425500007080186640c0002208011ef005f4c8038d23e9c001e710590000c088c48001c0800823006000800e02b81c0012080819d00adc080042a63a8000e08066b50007f4800a1dcef800060800d0301d5d48030218f1c001a08006d91f4b78800422fb60002403c558000c0c0a80005a080037700c2c48018035dfc004a2c38d800c4080146f021180800608010a30147e4805a080007f0f4ec0804a0806f9b0105ec802e6e57d0004808160550000c0801e18fd740006033528007e080d97300011480d2,
  0x801a5101a1488198d35fa80312080d16b0002c480320801d2101eb50807e08007f701e5848022363390020c08058b502bcb881180800fd14179a8801a0800b1502cd748016080009d020d78800206569c002a530650001887a5e0003c080017f01fda8800c0804e8500037080160835bf30005ac808001e2e400040800e17003c54802408013c30015cc80e608002f5008bd8804e0437d404c604f1a0006e080ca4b000fdc802a08005a701ed1080de05218c0010086dc0d0001a4802a080034700bd00802a080134502dc0c808c0802da9003d9480420a9b500034092b67100001881f421d1c000120823fc00040a0b7fb00000c800608111d3002b98802a08028bd05673c805618c808020808010c1050088809003169802fa03009c02fc080072701a3d4800608173c90006a08010080b82b00384080020802519007d6c803c33752c004208003730af0c0802e087d44002c052ccc0036,
  0x71680c000a083621b00009081380800821aa2f808084a77b8800b4080049300e9d080200800d2d065bf0801e0801f67005354801208006c50220d0807e720be401e401bbf405b4080006708000b3366345001c30bc7c00300801a690318cc802a08086a7002c888072480bf40006c4b28800260800305005d14810808001c90b3a1480280933e4d00000c8020080d18100235480540828907000134801808011a103629c80120803f79035980802208024b500258c800e0800f4d003760800c5f48a8005a0d960c00f45c1564004e06a29001460800cb366035c80ae2cd45803ea0d6964001c08004490317c480440415dc01120800bcb4388d080a843ffe0008a08c89ff00003c80980800f4700192480880800ab50042e480e608140930010c0804cb0e6c8003806b738002a1a9d04005808043e10191f480180ca4c40074080079d0a72c48070080010d0db4a480c6083951d0004b08054,
  0x97bd80032243e14003612d94802a052aff8001608040b10022bc803c192ffc003e769358000408007db1adb70801e0800f17003294802a0804b31040560800208014330c7694801e1079e000641fe4c8005a08001b7008c04802a090dd6d000030801e0805e1b00048c80aa08004fd14dec0805806867001b808db8f90000208352d78be400300800617014f6480720801a2f001848806c135ae00002b3099c0036876e3000b80817d4d00030081021df4fc0116087a6b30000b0801e1fec14000a118380001808027ef001a70802008004cf22f6d0808a9a8644001203c208018641a2bc022009ebc4b00000c808016bd0c00e4031d440118080398b00198c8036080a55300040880f6075594018801a03c002ec10650000e08174e5000134801e083d28000a9aa6f4003008007510ce16c806e0800b6f00cff88012,
  0x95595100002080340a228800900801855000a68820608007cf00b17c810c1cf6ec00720835e090003f0802652d5e4000a02a450002a0800da3001584800608348170000f0800808152f3000a40805a38acc4005a0805219000cb8804c08052270006c08038080013702ac108040025890006c088f3510000a8800c080010705f3a08086194f14000412ac4400a80801ab90013ec808c17d8ec000a041550044c08030a9007dc88082081692b0007bc802c8b929400180801f7b00416c801012f654000e0800eb10014b080880802ba50046e0806e08fb5400247ad2e400660804ed70048108010086b99b000030800608cec4500006c80080802c59000d6c802e080148d002b08807a083c1bb00017c80a24c57600142a56ce404a608028d903a4f080240800287a89aa8801288a0740040c5d15c000205836000900801145395a40800a0ebd1c00360462c0000c,
  0x80139d0031488058296ec8002a0800d8b003894802406ea3c002a08000df08001b701f4b900141b1960006604f8dc0018080276b000c74801678b38800120801147017e5c80ce0800b23046888800608003359a6e4c8036080085108c90080400800481003d80800c100007f045df880141868c000280801fa5002df0801228fee4012c85707c00aa0f1d2003d60aa1cc03b633f428007212329c001858a1d4002a0a92e0005a0800eef03ed14803a0800175083778803852dc18001c0895c930000308006080a6910004148006080e2c10005b8803c08000fbd0554080180800017080008bc8aed1004a080125f02e4a480be080002b0bbb0080c008029f3001c80804e09438c00140804c1b03df94804202450800960804087000a7c801e0800af10033b0801017d15000148af7b8014e0582540038373bbc04020802429005ac8803c052d000022080007f08ea64800e,
  0x8085f900141c80562b9538004255d9bc000a2c51a00066cb3b1401c208000b503e3d08008037280001c09cd97500001880380400280064080006b08000ad870c91027c01d808000e03341c0030081c805000184804e080035b02ad008004176a1800926ef56400eeda9ec8001e027ad4005601f730001808001f71c1d2081b4808f080252080332f05b6ec805008005b3052b7c800608001af027de8800608025f900d8f48076043b3000025f6d4c005a2778880078047f18004801cb28003c080dbeb0008808060092bc0000466c6480012080071301935c804e08998800b05e9468002408000130c8e1080ee08018d9008ea480064b89e8007e17e47c00c26d17c802e2083adb700066482e073c9d400020272e0010e080151702856480162579b8011a54a5840158081ad07000e148006,
  0xaa3778000e1cd12c003a08002e70ec5f8800c44be90003801a900006408002bd019a28801208024410011c4800c05cae4006c080991700072c802c08000896df85c80701e546c0012d2c9d8000c0819fab00123080ba08037d5001a7c80900800d8503a4ac803c08009892ed4b4807401ea6401660800df3001530841c01d99800f40b57d00006be01f4004e080240b00bc28800e09ca94002806a9a400300ee584019e37a220000808036b9017230804c0ea888003608002a1a0ca04802a0803853014148806e02546c001e1148200004080158f05daf8801a980dbc001008028030042cc8102a1ea4000ec4d1418006c08007f7015e30802e25794c003e700fa8003c3712c0002a080091d0156f482a00815bb10002fc8042080017f160c8882a00805e7300ba88801603f54c0090112c8c00180800d87016a648024,
  0x80026b77dde08006080388f030684807e0806d0d00bec8807808001e70ae2b880ea0801d230990cc80c608066b9001668800808050a1001b08804008024f7000d08801808003e500ece8801a0810dc50052f4801c8fa75c006e08154d50001008012080266f00094c801e080467902d0a080b222a1540006080010d014df0803210001e704915c80a80808ed3001f0c80120800a13019348805208009ada26474800208479000ba43f9cc0028082395f00092480ea0807f3d004cc8803010ad7802d254febc047a02c420004608000c50800377031d95003c01eb04002a211c08000c05511000602f8410000804bce0005a3a3b340072020cc800284db9980066036cfc00a4059c440100080023b1c2ccc80625ac3e0000a0827be700006c8002080026900dc48800428e900000c0800295080030500a1b9003c589350003c0801f9d001338801208000ad03369c80547fa304008a,
  0x800977024888804a08008dd23fa74806a01e5a0002a08007cd00eb4480300807b550185c481d6080478700f500819c0800a750088c880ce08020e7011e34807c08019c7003234800c29019c0014da79dc005e4bc618001a0808d5b00580481542508e40240080014b00b70c8284080683f002cd4800a0621c00068080e48f000f70803c946828000a51ca8c00420809d310044a08012080031d01e27c8006409290002c04c07800100812721002988800e103744007e027e60001808307ed000110803c2a48f8008809f884d000018802c08011273fb210801e0c23daf000004802ecf2fe8004a08587bd0002cc80160803ae50105a88008050d88006a0809d5b0060e480743b3294001e0804549000c708022080088347c43c800208016c312cc0880f448d08000f64f9b240018056a3c00a40800fbb0913b480f009d225500001c802e0800fd1022b60853c0251080004,
  0x802bfd04308880340800ad904f83080ae081131700197481040800c2f33257c801208051c1000ab8803012ac28003c844f900244080119b0019c8821e1f91ec014208474250002b880080801ea1000ad8807808006cd0049b8807e0803a87001ef4802208090530002e8800693cc24008c0801c81009244806a116370000808000c1225fe080a0428520000c0520c8006c180000d1e8d30806c0fa57801ee08018d91bdc0480360648d0001608001f70f4e0c800e11be9800240800013080018d5cddc1007008013ed0af62080ce7c617400a2081381f003e8080ae05cf84017a080538100b03083363a031c00580803cbf04ff8c801208000bf1e11d080483902a0004808000d3322b90805408071950006a8802a0815409001194806e08025130077d8801608002bd0303fc801402bcf4002e90aab80060080ecc3000a08800e5e21c4000a0819f43000888800208d4605000014803c0acc4c000a,
  0x6047d402e829b35400120801307008750814808003730089a080180801a2302b7d08030c94b90004808010b1002a00800c952ed8000827f698001c080078d0e11e0802a0812157003fcc81500801a4d006ffc804a080010d0b1398801e01e814006a096198000e037de400d0080334100209480265f590000480800cb300a7308016080add100015c80263fb1c8001c0814be10000c0816a0805563003afc803a660e580084080138b0a9fb080901bedf0002608027b90005a4807694aa48013e10670402f408046250017f481aa3bf6a00032082a7b700008c8076085d1000ba080032b235f2c8008080016704da4c80060800dd3005680804803683000120800a61002f9c807208016390027e8800c080009d019f70807e871cac00b8082e28b0005f480d808000bf13572c803c0800dcd03b5ec800e100de0001c0800c5b0067088014080346d0004c08012080015b00dcdc8012,
  0x2ab4c009e083cda9000118801e08002654a854480044a4204000e080027708002f50357b900220808771006a5c801e080015b08001c1035c59002a95e734011408b2a8300003c84aa2ef728000e08030d101bb148072231628001008003d1c5a018802ca98880003c2723c8002ac20fd4001e0c8db8001c02e74001647f0e5800367301bc004e085b8670000508058080bab5000540802a0802d7100b2d4808c155e6400d00800ce50170dc8282080183b000c30802c11dfb8001231f99c001208004eb0063b080b4081814f000208801c147ed0002c082266100009880160800a2192aa5c801e19509000440850971000038802e4d85e401a60802da904ad808078080002908005510cc651001e13801c00d6657768004205b11c008a3175b00014132cb800060fbbcc006a09490800cc08006410146d080800d5190003c27ce4801aa,
  0x800eb1001110803c08065fb022098801e04d22c034e080034701a340841a0800f5b090e1c80360800dbd0220e08032080aa3900031c80d20818e4b0001488034058d700068080109d0010608016080867d002c4c80620800295dd80d0802a0804751000a6480040801da5000f0c80320391d0004e3682ac0082080157d005d908012b89a34004a31ea28001808005b3004b08800626decc00903d576400167394700192080a41d00c294807a080006b08000f110c6790018071bb8004208030a30506ec804e080016f297398801e081bfa70002ec8046080089b115fe080240805f11008c88803e07e1e404c808007b5bec7bc80941155fc00b00925fad00002c811e0800a1f01555880aa099094001c080670300a9a4806e03b620003a0800fd118dbfc803c08001d3805674803e086e353000098804c1000053059820803c92b128000c080065500e3d080142d36380018088c86700012880943121b00096,
  0x10d554002808033f107b1bc8038080093500dbbc805273b018026a08062db004fbc80d80808d4101095c842c37a6c400ba0803217097638803601bb040038206b34001e380380000c0800b6500a7a880d008dd99300001880e0bbf43801140800f67006ce0801608008e905f424800e06fbd8001205b18c002a0801e8900b06080420800565b2ba4c8046080006108001750847b10036080387d0044dc80140badc99000004807e0800b5d0e12808070021ba0006008000b59fcc608140abb56001420829cf5000b7c810e080029500c6c0833604560c0014023404002e080468b0058508038080103f18752081200801069470c6080d80801c330f823080880f2e20006e07f39c00220878b210000c0807a329ccc0030039b6c008208004d50586988038024d48000a080135700327c819a0802a2f002630801c04b798006008537df0000a8802c08023590027a080240800bdd049e288004,
  0x80176300379880b408000590cfcc080ec130528018008198910000f8820e03e13c025a08006170a60b880ae02d13c004c04716c001e097f6800540858c0000e092e7a300001c8010080070900711c808c52364c008804cbe4011a432fa80002084ac3f00025480120800827029600803c080e6ab00108880160827b0300006c801e0800823001b6080502a3980003a08002090e6a548050345d1c00ac0225cc003208000f101c5d0801c7a3f5801040800355ad5f30843604a7cc029c08055070025dc80ba0800c070316188028080574d0022f88008028be8004c3298e000140b53213000008802205784c00380cd324f000004800c0800a8536248c808204f7b800de389cdc002467317c003803c044003c08030fb002744801c01b4bc004208000490800359167641000208016b50336448030604484000ad0ea6800065b899c00f8,
  0x7ff9c001216c420003a0797f4004a033218004c07980000360806601005b8c8050080044500352c8016064608008c651970006008008832bd770806c090778001e08c9f8500001c800acc06a8004a4f93dc002e667a58001a0807255003eec80120800d0f3924808084080170f001fe8801208072e300bb8480425c0d7001ba22eb4c005c703eac002eca6f08000206aa2c00169b3898006e019ed4003c1f7f24005806a64400200807eb9000fc4802e0d60f8005a098bd7300000c802008007450098e4823a08057470005f083ea033e44000a08003e5080075700496900d4051080003608080db00025480340800fb5013c2c80183af0a400440802af1002f5c8048043ebc001007227c006c08000d30ef19c806608064a301e1e08026080028d0dc96c800408001af4261a4802a14239800140249700094,
  0x2c1d00028d5b580000e08006a118f02c80162706780014080374f00451080660842f9d0001dc803a1074300044a0bb180100226e78021c0802d070073b0801208066950103a48272080076d0895d884f8080003d03b85880160800985001b2480060800fe92df4e0802008003c700b360801c08005c90026b8807a0ca6fc003c08103910003d4800c051f8c00240804e950019ac802e080004fbbd940801808018ad0063f080144beeb8002a08e05cd0000648048082605d0008a480880a12f5300000c800608001af150fa880720803c6b00b154802c081354d0004dc801c08001df01e1a480320e5010000a6330e4003008220db00018c807e5477a000360f07ec00aa0fd760000c080d973000118806408000df357f008048139b90001a20bcfc00160802f5700b310801412e0a8008a0800101289a3c823203c2d0010e08009892807948450084921300011480c602de280032,
  0x37e10001e083e6ab00008c85bc08002f50be5e480547c7e2c003c1c470c000c080032b00708c8026463a1800700302880042086deb300012c800e080f5d100027880060800a1f003e6c816c094180900000c800850231c006008003b90057a48006080b885003848801008011630078788030145ff8005408c2b0003e02770c007609d06800600803e77005dd8806808534eb0000688082290b74002608012b511b1d880180802135065f08800a01a90400aa051050010c116d4803002063b802ac0804ffd00f240800e01b2140010080568d009a8c804408195df00130480280802fcf00126c805c0804a7d000a0c8240080037108003730156bd0040723a2c0050080151f24fb0c80042b4484002008055b10098bc801c06c114000679e738000e084c57f00007c8042080e767001468804208019c7030fd4808a028fd0001e0800449006ea48024080020b03afe4801e,
  0x80026b08002f903defd00609b47440006080007f08003df03a1a10050038bc000220801d9500e0dc80fc0800137012ad4819457671c00b8080d5350002dc81d608010f300194080f608ac1c001c080134518f084803006822c000c3d4e14008c0803b81000f048160080215b00d40482ea0804ad5009d588004080025101d6708008045f20001e080076d07b79c80581629fc00540821d67001104800e082f1f1000130800c0800cc785c0288070189a3800240802719000810834ed3f5e40008080586f015404801c0800a932a3f3c800208a668000c164ed0006a080230907d6f4808409b214000c0845d19000084807e080044502f580803c080009d05d4f88048563aa8008a08006491658dc800208075b50021a0802a08d327700002c8072083526100017880420494d400120800265019180802408056b100e4c8806008ce16b000058801e2649d400e405d4ac000c05e88c015a08002ef0d3158817c,
  0x800c830076f0803c5ae31800460adfc4001408014b700110c81902b263c01b008005a70bd5c4803008060400180988a23000024804e87e718000e08001df04d1dc805416a29400362dc208001609009c7000024800e080160f004fc08028080060701a1f0803e6c2bcc00542b8f5c00060e45c0007c08000430800097216cd900d849d47805b8080008907a988801a080adf50084448028080202d04f4ac804e0800dc9001038800c08006c5004fb0800e1d602c004e0800e21001238802a50b45c00940dcf2c001a074128002a080101f02f954801e089428f0000288030b4c428002202217c0098036d84010208030df0264e081c80806f79000cb0802e3f0aa400bc2250a40006224bd000d64ceedc00140818b29000484805208ccf5f00004880065cef2c000c080c57500303c80420801aab0259b0803c3d297800020800c61040ccc8034,
  0xbfd3c00480800269080041b00a71d003c0801d3506e424804831c1ac000808038c5006d4c802215c94800800800f7f0028b8800c2a4550006c08007452d2df8800c080645d0003e0801209716ef00002c80100a0e8f500000c80780dcf44013265fb68000808037ab04e48880be14e35c005a024c780014082aa2d00026084027c803403063e1bf001c2080222100092c805208000c10917e8800e080a52b00022c801603b6a0000c0801ead000918803008002590064c8801293e3dc001417b4cc00220813e0d0039d880241381b0000609d7f4004208010f101be40801e0825a290007bc815208009d9171b20800608014452cde6c801e084d1d10000588054080006b8d7790804c08019450023e88030021918002a54f7d400060800f530fc28880fe324ddc008a1c733803f0081c6bb00098880dc1331700110471d7000280817371000180801e279c54001a,
  0xe1194003c081c3cf00010c800608002e7080044f00e559004c0800e4b00303080600808acb000e10803c4060c8000c2296e0001eb0e374004e08000a708000ad5104c90062d6066c009008398cb00007c800a0801b550671d0807ada882c003a0800065048e5880300825ca5000ac8805c080008909427081320592ac03d60800335a413c0803e083d7ff0000ec800a033990002a0eb9d400420800047080007f3fa18902fa0800a6301b2948140080672701150c80100800907039c84800e080f85900167880fc08000e5080017f137931001e075664005e08000430501a8803801a588004c119310004a03ca54000405d5f400380803ff1010ba48004080491f000dec801a061618005e01d7e4004a0bf318003a97a5a400624946e0010601bfe400181378d400260a12a800300800bfb00183884d20839c1d00005482ae09d05800a004c428000e0801ab90073ac8004,
  0x8e1c4000e07f640003421a2a8000e0801c09003934800a100002f3d15388086080026b0a6bac80480800c310026bc80d026a1bc009808020630d6b7481ea1e934800c21dd89c0004080864d008544803009105a900003c801e044340001e08002951eec04802a0403b0003808005650caac0807203137c000a089c9e900004881020800371017ebc803e080035502f7c8801608337db000414803008000c708001a501323d004e0801d710097e08054080788b0082f88116057ab4002e0807621001bf0802a89d0b40018afba8c0042080254f06691880300801b9100ee088056080035900a82c81d408096fb01073c832a081d7710002e0801c084589f000168802c080193300589080c6098942d00001c806cb6f56c00340822ef50008f480060800359080055100c6a900aec4fc2c0024053c7c002a46de80004436f908002e037ecc002c0e24fc024608023c9000a7880f001d4e80066,
  0x8003730592e0800e05692c01f20800f430102a080de090809d00002c80be0d3038000e0590bc004c08133810000cc806e08037c90005a8807c0800a3105dae080c8a4c7d000720800e27022ab48166064e600048080006b0c1530803808007551a12e080460485c402120800d55029cf0817e080065303357c80ae01e228003c2e9560004a08021d70054a4800a08017d50d89a88018080033b01960880562274f400480804d33002e7c803a0802507000768804808ec3800681b3748002e0304bc019201b1380312384da4002004423c00160809cd700b44880141445c00010180ae0007a080c83f002d648030080150b007c548060466124004206402800e408000ad08001f3025b41008403d79800a808002d7005018823a894634003c080187f001c7c804c080018d0a9a7c80968606580012b526fc00240a7953300000c804808000593c4f748030,
  0x80146f14f9c080a02d0600020008003d7036e008004bdb9b800ba0810123000114800e080444b0071d880881c3f38007208178cd0004d480540800e21004af48060024ef400500810cd30000f48016095c4001400800c5f002440812a0f87fc00a20800161408918806e08293bd000d0c809008009ad00230c824c0800a133802cc8124080005308001a30b226d0014138d340004080fb93000bdc802c08028df045f1480fa0802b330410108012d94ff400260833b93000220805e04cb54003e08053990007e880600800dd501bff880400803c530154388054080016f873e40817c0cef08042608011ab022d6c812408f75400322c1e3000940803161069ac8802a08001f303569480840800a1f685f44802c080759d0009d4800401e11400800cfa9400840800133080065b00faad006c08008f5006cac805e2cb4d000240897d800260800bfb01f30c80ae080007f08000c119fd61004601bf24011a08001c90800419020fa10060,
  0x837dbf00069080300801183025dd08354080442900061880e6080835700026c80400804451046ca4800e0805efd0013a0800c08038e1004a38800a19779c006208265330002b08016080204d00288c800808052db003464803c57c74c004c01a2bc008c0573c40004080071309ab0c8284080b46700a9dc815619b9d00076025254000c01e0240008080567100674c80940b1954003004da3c005c338e8400b445d954006c7b0e2401b0080205f04e8a4812004da8c00c408094e70065c4801482a98c0144080254f01d4bc800413bc840030038874000c08013d509dc448012080826f000780803004b2a0003e04cd7400ee0800185583968823c44e5d000120254e400c4080271705e2fc809c080005354ccfc8008080743f00affc80e208180e5000af8803608000c101ed2cc03808068170011d4801c11307c0044944b34008a1b06880054,
  0xa74b4002408011ab07b504804a08371650004c0805aa91fcc000a347838004e08024cd03431480300807a23000f9c8054080690d0032f4803c02e4ac000808009492a5ddc80d003903c00600802d8900174c80180814281000d8c801e08014992ded00809208769c900013c80420800503007738803408010a3026fd080661edaf404dc532f9400820ab438022a0800655098824800a0800745003900806608e419300006c802c08005271fad5c80160955b000e008080cb000350800608023a71219848058105fb4001808012df013b0c80020801ba700310080040800e95288708803e1909c401a80800a6302205c8012d5be08000654693c002008007cd00c8b48012058fb80010083712f0000488012091f3ed000024809ec5d1b800661da0f402740a2e0401ca043690000c868a08004806be880064080025700d4a08006080aac900282c8018080de83001e0c808a,
  0x8e118008244478c005a581d60002a08010c10c3b7c820008004fd1af92c81d408004930030d480840804261000374801098c634002a080f2330024188012085c9c5000234801808088850030e4800c6fc60c001e080327b003f00800e0800b11013d14804c080424004a7cf31800462ce7ac034a080005908002230494a9000c14eb8000240800137011ab8808e3d12ec00e402cebc003c05a2c400482f8c440008080aefd00746c80d20d58d8000a25f434000608006f7002d18804408eccb700001080420bd8240022074b9800060846fc900026480e00f5b6c00be08003010b166082780800943090e5082882095a001ec0800a49c6dd4880180ee198008e08203570010a48096080001d08004691374f1004a08020ab0018a48186b0a410001207b17c0034058bb400380803821006e8c801608000f16abe888012022c2c000c0802d3b04d0348078,
  0x80045d054150801eb91cfc000208477000a2030a7c001245d8880012034fe40016088c80f0000a8800208576bf00002c8010080095f08334c800206b6b0003008000b322f3d08072080027703b5b48030086149b0000d4800c14a704007e0a1e78000c08205390000808012099584001208029bf000f58804808013f907d7588048350b5800ee0800c61013fec801406096400e801c3d400c8088092900005c807e31c558022c080012505526080e69c442c01129f5c7002cad48a040102060108005008054410002f88048080cf1900015880060542fc002408041cb000c2c801c0800a9301ae44803008000a301836c801855da9c00260800139543ec0800c55f91800d208008f5009d9c80464c1628007e05328c0002080078b0102288082257d3c006208007cf0027b0812c04391801804903e8014a0805d6d000c7c8036,
  0x8002cf128504801e0879895000050804008160f70001508006080003b176a24812c080103f000f3c80020801c81001d1880fa66a05c006047a8f400b6101ff8002a26b304011894119c007e4771f800845269800012092c1c0084081f8ef0005648170034b7402e60326b8000c0871b0001e023b8c000816be6c005801e3540042080059f017eb0810e08001a5027c3c802c0da2cc0036075550003c0800ffd000f988030080032b004bc8803c05d3e0000a8cc97c004e030990000208007eb009a4c80de02743000a812c0a000d010188000ec084a9ad000268802e08f87c700003c808c080c95300017c804608001fd6c54a880181616e80038080005909bca881300803c7100bc88859a03930c000208145f3000410804e080077900a4548004065d5401a40800097051da480420800815015c00801a0802635028574802e,
  0x10000b302de4c8062081ade30002f0802a080351700067c80121b79b8001e253afc002a524f68001e09437c004033b19c00c211c37800480800fd9074d38801e3452740016187530000808000650913c08084085954f000058800608002a5005404807c08030a9003a148014080e68d001364802420608c00ae140ea8024608a17c00760c06f000060404f4001e0800b1b118d58809013e6180140080fd31000458807e080e9c0402080c919000358805401cea00016080005908001b122f255400c080124103b634806608112b1000390804e080076d03b16c8006581e0800980801e2f000c08813e1a8f1c001608000530379b08014080a0b5006b0880820804b1f002c4c802a07491000300808335009510801408006df192d28806408000476c7c8080a80800359092eb0801e41c994000e0800977002c48801c08013d507e360801e0895b8500003c805a080096b0444308032,
  0x892e8001c08038ff000cf080060800ed100132c800208003353ac1e0800a0801f5100e5ec804e0800e59006210807a0802231067d2c844a052b6800280800827552318802c080035b266980801608605ed00006c80620942e2f00001080300bd970009403c2e8000c0c5670001e08013ff31dc4c802a0bc5e000381916900016027e3400360808a7700d128806e3cf5e4002e080008352e720805a080819b00065480120800ae5319008804264d7fc000808002cf02260c80760802e0305b1588044080071f5a02c0804c08e7feb00001880545c4c00006608002d7080038f00bff5008c4fa2f40148066b7c002a068e9800440800bcb001d3080fc080030514d0e8804808003a1012968817e08020ef000bdc80f0054fe4000608005f301194080bc0801db703c23880cc1273d0009c0800841404f08808296a41c02465596c8000c07f7d0007e1b01a400b6080076d0020a8800a,
  0x803703001d10805c041818001c0800047080009704812101ac32c1c80376081d4e900141c804a0e2258002a080cb650010f4803c02aea40052080259d0008588066080050b5d04748032848158015c6311b0017208208510000cc8026080024184b840803c0801a1101272880362741fc00780800977015ee480640800bf579d5d4803ca46b5c00080806b5900439c80340800f4301530c80320800d6900aa30805e081e8ad0011dc805408046c900bd3c803c080570100a85480480800ac10158f4804a03ed10004c08237ef0003d8809009bc5cf000018857219ce1c013e0802c81051c98801203652c000a08003fb00a2008024080007f080016f2166490030135a98000ccf5f400014028a38007268eb94006a08760450000608032080160900496480e405f3a4001008049b500a2fc80540800c730042fc803c110cdc00660809a750014588030080091d101598800819ae8800a80350180060,
  0x80b4e500103c801e08093e5000a488012032224002408043ed000a4c807c080306700195c807808077c50066cc80981a1e9c00582eef0c000c0800fa1002d2480302de19c002428ef0c0006080049d058308800e0b8264005e0800a310184b0807808072070002a0801e0802bcd01014c803208017cb013340882c0801db3002b6880320802da10009a4801c080340100050480260800c77051e0080040805da3000a68809601cdc400080a8a9c00060800f1703113080180850d05000080801208016f70078148028080043f08004cd003b4d0014080a44d0060f48046083371f000258801255af7c00f208000e908001bb0974f10018080172703a5a0802e08014b7001a048014082358b00044c801e406fa000f008009ef14fc80801ed3afcc009016a9ec00300820eb5000cf480100878e89000054800c5445fc004e35b590000e0457ac00ee0800815a26c78805a08025010615e4800e0800f29002fd88040096768000c,
  0x800c91846a00800402cb38003e995c3c001610edb000500800dbd014830815c08009f5032848804808024c50da0188264080b4950018e0802808005ab8095b08050352070004c08067e50008e8800e08d1340028080079f237e64804e08005770281108024080c8d50001988066083bc2d0003fc802a080014b04ab688020415ce8000608009c706f784803a08039950011b880f0ace468008c200510010e11ce04027c08008dbbfd80c803c22322c000a08dac6500003080240802c410057a88120087db070000a88006410cc400065e56f00036080103912876c80740e01dc000c0803a0300056c80580246e4002a08000973cb64080420806085009b1c8002b100f800521c016400123635d0003c4883e8000c067aa0006c08003fb115e188066d92d8c02ba080eea3005e8882760803d7b012cdc816c213dd40036080121f3c4a5880020801fe700319c8018,
  0x8007cd2e4a288072301bd400900afacc011202cd60028a024884001208003ad16cbc8805a067cb4002216a73000562c002400281b975c044408f4103000024816e023a3000323e113c000a5a66d800661506e40002024e48001c080026901ca70c02008002d75a6610803408047fb04018880ec117dd0001c03d908001a1ccb6400300741040028a7b2cc0080835504002a9f54a0003a1ff46400c80802f41014b5480120685480222760844006c036f6400a813b42400969315200148080413b001ad080ba085b90900006c80260800cb3002230847401e038007008010b1069288800608003cb07d1cc805a074748008c080bb430005f0801c080096b041a48808c11b8a000160d3cd4001208002bd029eb0803611ce2c001e084c1330001f8808402bc200050,
  0x6ad9f4003c08005d501b35482900801c2d005b1c802208000b58751c0800602bf440020081e6fd00017c8004080038f04be04817a3e7a680066080340f000d44800809a49c0006080013728d4b08016ad2c4400320800029070d00807808032f90110308030040b700040085838d0000308104080127d1782088034080686b00c0c080120804ffd000444800c93d77c003208000b303952081540800287005f58805601a55400120e08b8000c080107b00e15080640800257ab0a6880b411b02003660800ce50383c481b22929f000ba0802ba900134c800a0802d4d0027d8802c0803637001670809a0635dc003e13a7e000480803cb500ba70801e0800acf01ca2c8046080017f163a5880145a75a0004e1460a4002202844000d209bab1d00000c803608de2e3000030803e03f82c004e08002e7080037702aba900d24541b400421000025b3daf0800a088c4eb0000248078038c640092,
  0x80107b001a1c804e080020937bea0802005e0a0001208033d3001aa480040805c75000a44801208007c9012f308042072a14002c0800d1f0229f480460800af11590a8818808067ab0033e8807e08000c50ffdfc8064084ae8b0001a4807206555000420800923011db480080a54f400962b6e100010080045dd61bb0800e08003e512bd34841a080c385000200836008050d5001340803a0802443001824801e080049307daf0801eba041400200801c3d1d462c803402121c003002c4e4002a066d68000e0800e573bca648016080aa3b0011d0801208009430836dc80ce48e9300028080013900d6e08018080122b000e708002085651f00026c805430092c00360470d8000c0800641060a40809408021d7034c08800c080001f0e8800807818fc90001257cf6c00a24ff5d8007808007db16de3880260800b9303aba4805414932c0066080420503bc388030081f7ff001138846603d92c0018,
  0xfbfb000a0238ef0001206fedc003c039d8c008008035d5000aac8156801a8801da7e84bc00d006dbcc0096080312d00b598806208008db4ed84c80760871f2d0001088072080038b951da4803808036d10388cc801e08004bd08006b90035390004082fe0001e0ec6dc007e0800259033d0880680c7e880070529fc8000652029c0014080908b0001f480a84a481400880801c8d00dca48312407f40011002cc200076086fd4500003c803e082ef79000358801c08002cf05a780802a4216ec001a01ae18005e100003b26f874809c08003a1630a8c802a080017b3d8c90808c080119b0697a8805896613803540800b8d02e2c0802c05e5e8004e080184d0020fc8046080018508001d300b1c100380d7270001e04468400060f8378001c1000053059c7080d2080085d0aa4b4805a0800e17011da880080806db70178b880aec07f9401200800c915c5f048028,
  0x6c8c0003c0811a1d002e78813015c0a803fe03fbd40010080e1d10004ec80680565ac0042080050b080f98800c01cee0001c08008277409288018080315d0008b8802418ed9000181ac880004a0802351014f4480880e6a6c0038081066d0003d4800a0800b1100f9d8801e052ddc000e10000bf06e60082b0080010700d9e0800218ac9c009c030bec005a02d7d001300740d000606c79b0017ad7538c044408030e5000bf4801e0802e1f00ee98800c057cc00002080026900845c8018080b1190002ec8036080012500f5e0801e0f1fe4001208005031e4c408022a82ff400320677a8003c080035f068fe0802208002e3030684802402cb4400c8098896900001c8010049fd4008a0807e7d0033308084681ac8003e081e50b0003bc80a847980c006442041401b20ccc7000180813d93000860806608015c105512c8192,
  0x40c040022021b58001a7f6da400660805455000db8812cbf4ee0003c0800239093ea882881558d8004e081196f00025c804c0801f0f00197481280800f4f01aaf4808a0804789048b80816e059fcc0036036878000c080017b021f2080460801d21009f9c801808001850279548024080010f1fa52c80cc080210d000c2480420e790000300800407b4b76080900484800006080033d06d9448036080022d01cc9880240216c0004208009ad166be480380c5404044208021e5029478802c08004930269508028080055101afa0803c08d8d4f00001880120826bb700090c80142bf65400460801aff004230800c0800281043278808671bfcc000a0c4ea800683bb0a8033a080031d0bcba4800c08001c900bf7c80360800277005c7080360800679011fc4800e08baf800b20800e3b00576c802009d0ac004c0808231000624800c021f84005c3d604c00660806697000b308018,
  0xa1c400006080184d1b0054803c0802513038394801806450c007e02f1f0003e0801d7d001fcc80281498bc00661b7cf8002008016e50013188210568d68017e06434400a80b259c008002033c01740869b400a808b280500008c80340cc234008086680c010c0819d27000c2481100ffd34000408005ad01d70c8012080235900073880141844e000700801b4f03f6c080362eebc40048343014004ac4e490004608002c501be3480540a544f700000c8066062d90000e7c89d400a0074334041001a854022c080033500495c8036080038f07767080380803c1f000c80800c0829e9900071880881036f8000c080a1c5006cc0802008002bd005b0080584aaab0000c08395b30000d88008151418001c04b7b000480800137268fe0805a181b5400140857b4012cbab594001808009eb042d1c8060,
  0x8004eb68dd50805c080c15b0045b8801608000a706366c809e01cd500030086e4490000508004080246b00de78801809541c9000018804a82fd2c004608000650800101119149005003d9d8009c080572300e4e08048080007f3abf1080362cf5e4004620782801c89a18980158812378003a14804405fa080004f08004a3046591002a0833f6500075c80140861f8700002c806a049f20003008000890ecac080020b8f2400040800e59002e748014080c01100191c80060800fbb017c00801e0949161000014800a146130003c066cd8005c01a3800058087c6010000f081700801639002db08046235464004201d160002c18935800480865585000028808a021424004208002814503208042020134021c08003970045c4807208000c714ccc083640292080062080006d080083f029eb500aea739f80028080008b080017f029d49004a10e49400520801e250492f0803e080649f0011a4800a,
  0x979f400040f7b9c00241d1114004e083064d0003a8802608000f10800259020fbd003008009250f6ea4802e080085d0e3c4080240800c61045768800c0805a0d000360800c756e2800120a79c8b00000c8042285ea000380804531000a1080580800049080004f21d801012e0b55c4001208008210033808424d867c802001e28d800ee080580d029544809608003e51b8310802a6b6634001e1d5c20000e322ccc00de2b1b7800940835bdb000720803c08003b3008298800e080001d0d144c80ee08005db1695908062080e1890006ac801893b954000608037a3002870801e29ea540024ce96ec003027a634000c03665c005e0829ca1000a6880360800da3001bb480380803c290005e48046080010101287080a2080109d07b9e48096080023900906085700806751007d4082180804ffd00517080420808d2900019c8046080007f38d4808030594060005c08005d5005698800408010b10208e08048,
  0x80b1050003dc804c094e6c005a046de80054080700f00a440801408006b9008948806008001670800199023579003c08290870003208046080045d00abcc80a40803a1500200c823e08029f30163b08398080039700a6a0801807a51000060802dd30021ec8004075714000208048b900b848811e032e74002c0806d3f00059c8040081290700264c80f20801f510caee080340804bcb015d0880ba08035bd0033b4801e080043f303b288068082536d000068800a08002230454bc80660817fb3002718803008012fd002c588002104a7400a00811d650007d48006091758000e080399b00079c80120802ff901d8488042114e2c002e080003510d1a8802608002c50394348076081b4730004b0802c4c07c8004e08240730005d480ee0800db70c300084d63bc24c028e080361102a65880d23daadc005a08010af01d12080126ab134006408012bf004b3c800e0e2b28004608097cd00822c80141114dc001002439c0068,
  0x11708c011a497cb0001c02ac48003809c18800520e022c007808000bf4640c480cc754254022ec0fae000d408334970000b8801008000e34cc368800e0f513400420e8fa8001208025cd003cec803c09889400600800ab5001ec481660808c6f002190812c0413b8007408124b10028308016de0e04002002273c00a60803d37000a38803201f904006a08002090074a0805002e600000608039a702132c8046028de800140800b470436c0801e08007b534699480527ae1a0014a01eda4002a080058107b97883146900b000ac2fc14803242874300068899960002e8b78bc001a080a279005470804207754c00840801241485d7c805209282000440801d95009668802a0c25b2d00000480a0073dc400241c26cc001408002e303b59c80b23eca3000e0080269b002c3080760745a40068,
  0xd519400880b8c2c001e0dc410002a08001cd007fa4809208003470aa0a8802a096a64000c599be4010c0800a7f0153248084b8782c0044081505f0000dc801e08878410000c8801208ab7df000044821c08005cf00b3cc81540801a2f0047dc82a208015f70131e0803a087b03d00003c8008044cec000c8cd3f400ae08026c9000bf8818c080c7cf00997080120806c190006bc8046080013900c7e0801802967000086e3f2000660801ea101ff8480e80800133012c54801a06ed7000224217dc00120801c8b00a2d88030080fa3f00601880360801999000e0480080f415c00a00805a1f00668480fc056bd400bc565184007e08003b302a1a080ac042018009e01c3b400a20802777008638813684489c046808011f504acac800633b70000260d1a0400120844339000370802a179dd400124ab6b800168c0dcc000c0800f5300333c8008,
  0x231764003ab211c0005a88e33c0032048098006608008a5004bac801c0812f4f000114803e0804c7f0072c8800640dbfc00360801cf301bb30800686225c003401a664014c0bb59df00000480ee081ec0b00031883200850a5b00003882f808002a164d928825a0800b2d036a6c802813edec000e08013d9000b388036080151f002cbc80060800a611b140080060807a27016264802e0805ad30062e8800208082930024ac80100809feb000c5480180543b4006c0a29cc002c0800cfb02b66c80a00de7a4004e024df80006080286101394480140801f9900082c80460664f8004808045af000348801401fcc0009608020890173cc8064080b417000474802c03c8cc020e292818017008054350283d880fc08095b9000280804008002d7586500808008010910062008148080009708007082100815f85000990801e61530c002c080074500245c80960a8ad0001008000e3080015d097b91001a,
  0x8005f302f44c80520b5158000c08002650add00801e080f02f005304803c2b1c1c00b61501a0009402c838006201c0ac000401b924006c08001df016824804e0800935037398800c08003df20a5a080424d190c0054d38ffc0020080f4db0033c4801e08035bd0844788028085c7890000d880a47b15a000180807a0f003fb08042080106900dc4c80400806c5b00063c8044080003b080036d0411050186797c7806d60a79f4004a08dd1800b408010a303cc50804e08017c900376c803401d3c4004e316fb000060800cb5394d64801a6afcd00022ba26ac000e0aaef000300805da300041080305a2050001008015cd0012f0818c0224e80066080022d028614800208011a102a898806a080013769e04c8002080028700ac908010052c5000480801d630014a0802008002090a2aa08042080046914b0e480b80811fb300114c80080346fc001c025e840038,
  0x8001510733e080061d0c7c003e04f9b8003a6e34e4002608029a1001058801008014331131d8801808000d31d7b8881260827e1700024c809c3d0524002008001f30186648028080047f01287c80080f7c3c00e803323401c408016250019cc81f211f00800280800419178248807808033b900a668819a080028d0579a4823a0800aed1f7c00800a01cb9c001808013191e318c80121ffcc800260ca01c007008083cb00a344801e080017b418dd080140a00d8004caecc900002080132d0073dc8046080e3270005a080445cc90800400800653003df88032080023b23bf3c802a35d8e000dc08000c1080014b0a8dc900800804e0b00b58880f09e1818014a080b82d008954813208001a3015730842a080637d00216c80bcad3624000a0800b8d0124b080bc080077903b588801604da9c003c080166d00186c808008002ab080098f00544d000a0800071080035b02c881001817ca90003c08007c9020bf8800e,
  0x240240006229c98000ea241ec002826c2d4002007b7e400220802209000ee88014080d823000c10807e6ca33400583dfbfc00a20800293021f6080121b8c340024080009d01905c801a0801efd00bfc0803a065244002a08006852e9db8803808020ab15768881d4030a6001c608062210026c485c6080029342a298803604d2040100080031d0a896c8030080035913047c8024080013d00e58c8006283818007208001614ee664803c0802a13002a84800810bbbc001c0802975015f54800ecbc2d800220f1494001a080ec5d000110802808011a5005160804a08009eb01a23c804006e754005632e5a00006080101f0351ac80fa080251904a160805a080524b0003b48008080113902b49c8028081c98d00018c80a8080122b0213cc80c208255010003b8804208032cb01ca5c80306d1684000c01c444039c081a07d000674810e0ab3459000008800663f4fc005e,
  0x309e4001208063770038288096080050b2c3d9c80360842ee30000608062080031304eb9c8016079710003e080156b000df4805a08002090800a4900704101e40750780002026b24041203db90002a0f6aec00060810339004a10801808008ad02064080b0041e60000c15f3f8002e08035710009548032080d3930001788022a906a40056dcd288004008031ff028ea8800207e36402f20800067080015b031051000c0cb2c800027d231c003a0800c5b0b54a0801e093d8c00f8089fdcf00002c8028080dfb7000504809c08a0c73000024809e4b3e50014a08000d3080051702b8ed00160d911000440aec90f00000880160c863400ea0837a8002a309954000e9a376800cc08003d108006bb005f61000a080f7bd00284481d60800a6f03a3a0805419694803f01a9a28001608004eb00903c814601de600070080001f076980812e08063b3006bcc810608001f303ece88012,
  0x8003df0a62888006081201d000424801808018d70009ac80128534a800100801b4103c228805a2bdc7c00ea08002590095a082b40800167016a98816c0835ee100006080a208000b30e147481520809025000548803408000ad073050808a2415cc002c0852045000034802a080b1b900079080cc0807183009e3880420cda6c0010b4c7ec01040802afb009e84800c06ed2c00062462c8000c080025172bb9080540dcec800180810f69004418808460905000661c5c74004c3db36c00380914ac90000348004078eac002a08000c108002f9014dc100860800ad901af8c810208001df0128b081000801b3700b9d080ba08072d9003d7483740b6f9c00f008002938c461c80420800745002950800408012472ac6d8803c0800dbd1185308002080010f00f26c80040808837001a4c80a80e7bc4000608003c7816e28800c080010d019050802c4db7980240080041b006298807640e4ec0042173d480006,
  0x800607402ddc804e080051b02f96880a80416a800040405c00030080022d0497a0803208000e311e2d48040080063d0136d4801a080062b002dc8801e72c02c0018037414007c173d0c00480809c350092048036080195b014ec8803c08008238d2790810e080142f00528c808602eda80118093888005a05fe5c00668c6ce8003c080014b033ae080d21afff400020ca2e8000c5b07e0000a0800c5f007644807e052170001e585bc4001402e57c001e0804dd7000410800a080043f0079a480320dd79800be4ab8fc011602c87000d2874bbc01120b29680396082df9d000b0480020f9dd8000c080804b000400801e2037040054080033d1bb8e48084080090701cbc4805808001af020f7c804808018d9053034800c0800125026f94802008005a704a1ec8102d0ee7800d0184188002a08007130076bc810e033b880020,
  0x80010d08004250459690004090db430000308066080045500a65c80929a1e6000fc08048470226a8800a0802a8b000abc802a0801b6b000900801a08037030512d4801c05202c001a08189dd000c2081260801cf3000844804c080268300c5048050c6600400123f4f88001008003b900cdf880540801a4d02b470802abcd744008a0800edb006cd8804e01b6fc017a0c304800900517c80204080002507953082900800aa914431080100800a6f002df08048080094902340080201df0c00088083f00d0000f0824c080a88f0041b881580941a80024080332b053320800c0800a7b10b508801808012bf001528803c08007eb1a66e0801e03dc64001c0827cbb0002ac80260800e270c03a0800c080ac610081e8803a080009d192abc80c0c6a56c00300844c4500012c802c080167506ec5c86a0378f840026082c02700035080040821f650006d880440800e4b2803c0814848c87000a4363c98002a0809ba70012748030,
  0x80993b002d6480040815e1b001adc805a392a000068080749b000e908070082f7ef000870802c021298002808e68a9000018803205e19c000601dc68000a080015d077844804808002dd008c1c81e20840500012081b4e70014fc803a071ef80002080360700595c80120800313006770801c02e2d8000602049c009637c4a00006080a5a70047048012b2df70012208006c5395a7c804cb22ccc004e08028810009a8801208000a708002690358a501a408061870114548360080023b04e7ec817c5a9e54001e1955d80042080e84b0015a480c60800cc700c4a880ea248354003a0803f7d0371408002090ce6d00001c8058406adc001435744c000a08000710c7650808408000df0abfd8801a17476c00cc08003b900796c801004163400b0036f7c00425a85e800341444b000960800ae50a91c4803c2adc14008a0800017715458807223295c000e,
  0x68e1400360278880038189e48003c0801ad7000b80802e081652900033c8012080001d08004eb14ac0100ce1f687400700bf25c000805d554007e0800209034a98802201f23c00cc570534024c1494840032036560001e0434cc0012083dead000040800c081745f0020f8810808bbf4f00003882220801723132c34808e796818002021df4801660803263002afc803e52309000be081ad490011648050683f3c0082081c5e9001650800608001cdbb6e6c801858163400620805855003c70808208053fb00036c80500800c6d03fd4c80100800e7d005afc80422610a800420800d8d003da480b60539d800e20800119080036d0174cd00320ac330008429da880138b9ed38035a04f4d403d809c2bc000a01aac00030c18c60009204373c001e0805e9f009800800408008ad1ae9c8801e080394d0080dc800608075b5000510807a,
  0x800f6721391080240803f8b005798807008014b70a3f98812c02d4b001ca01eff40064080175d01a4fc840207ff5001daa758cc001e824d00000e8d832400160804273004d88803006865800f8c47c7800282c85a8002a03dadc004e080503f00fd98803e0808c3b005b0c80120b0518007808008ef01178880720a4e7c001233f050001e94469c004201e53000f0080006d64d9b080282b7760003608003e50491dc803e080574700d108802408315d9000050805a04d56c005494b1cc001e080340f01aca88012acfdec004c0801529105bac801e080096bada9608038290b90006a03c1a400020803bd104e3e8804208066470021648138038914017a0826053000cb0839408000a308002bd113dd9001a04cc34006c0898f40010080644f000fe4801a0674a8003c0802e33015d10805a080259f000cbc8004080204d0d239c8090,
  0x8018d1000b4880047d3490000e614f24000c0800aab17266c802808d0b40018080010108003a902b62d00140d46ec006419a22c005a080a1c3005e688078270b58002c0802c93026b308150080022d00e5f080180802d7100056081b40807a2d002fe8823a0808e7300152480d808003c70187bc804ebaf4680150253f9803fe0806efb000794804e02f000003408002cf00b478802ac7f134001244fca000080461f000062f216c0006080085fc56c78801c5e92c00032081b2a700183480100e26a40026080310901525080b23f7014002c01c4b4001e084f88000423a810001a081b8750003ec804e08100f1000160809c0801241003c9880180800b8d00c45880c008540cd000098803c0800f3100b8c081200802fdb05498080a008002d73b1240802006ac00003a08006fd02f5d4803c0808c8f000954802a08001a3080022d0b4e4100060bef140086106228006c,
  0x83b68f0000a880d208007bb002eec8110080ac27007b348504a37414005e08007cd059b80801a0c23275000004800a0803a2b070f9880420800c5f00e934802609bcbef000008807e32fd1c006044a4e4007608004cf1f884080ce080055dc65abc80366493280070027b280002080d3c9006184801c0569dc00540ac18c300000c801a080148d00154080a00801163069780811a0800ddb094914800c0c6054001803e58c00b008002b3885974804639d1880030080170900b448800c08023e3024f60801808001af85c1108018056ac0004e080082911bd0480900805ed9003d5c8044da2fe40024107e4c00a00800455005c4c80f201f27002ee03a91c021c08007db007e7c806405e59c002a080a7950006608006081a02d0001148048080e2c1005064801e080571f000528802a65652c000c080118102972480960255900014080021d02ddb88010039198003605c2d40032,
  0x1a498002a1427cc00280a8d51500000c8042080008903b100802615e09c01503ae78400cc0815f970001fc805a0d4f9801740809ef9000320804822c21000161b9ad400560885680028080007108001670d3069001208ee2a1000024803604cde800c00ab228001e20a1bc0488064f1c011208082b5004f088078080006708000950ac399001818664800123532d400300e38d4002a0800ab55e191080a2b4c66c00125456280098080832d005228801c24ac20000e3c331c007e0827be30000c8800c082583100007080840a5ad80030a02ba8003a19bb1c005008003a1890ecc803c03767c012a2b1148003e080051bc9737c80b8ad8cbc00300807beb00e034805608006df5602308040080bef3000150802604b9ec0046036768003c08001334dac60812603002400e0082e340018081e15d000094802e,
  0x800a4900bbf0806608000bf0161e4806aa25fd0006e203b04005e0800083251e9880084fc6280114080e875000580804808477a9000050804008108cd0021f08074080006d08000c7022da9029e080025708005cf01188d004a0800655065098831c08091f1000780811c218cd8009a2137ec000690b448001e080004308005d1060535003003c6e4000c3800003555ee48056100ec8007008484690003a8807e080025108004c10089f5001a7f46c8011239d8e40014096f08700002c808808008531264ec801208017a518f28880020798d4004208cad15000050800c080044939fec8803008008bf09e908825856b64801b0215e2800a6080004907086c801808032290066fc80200801307039c8c804c24552c004403524c02200800de70058a4821292f318003a0803037022efc8072080052700ab30808c2c2618001c080028314c9a080023150f40082b42958009008003fb2a4638805408000c51542f08014,
  0x810337000480810e08002b3006f3c801a526e70004c96ffa8004208007cf1e378c80f24c8df0024a0816dbd000bdc812801fc6c003608017e105f3e08072083765500019c804e0882b250000a080581803f0001e07ef0c00960bcf5800362960ac003c0804c610131c4801a08016190670f0800470a1180008080606b02096880a0100006b4f0e4880186ffaf8003c0807b3b00c0908096466b8400060802897001248804a0426340040080aba700051c802473a3dc004e1d5200002008178ed00164080be7d62bc0158080b26d0001648028156cfc0006280bd800240809d27000870805408093dd00022881583f1558032e0801f97002ed481886d84e4004008001eb08003d101413d000e02b490003a080428303528c80f03a8d7400bc11a8fc002e1a3e080012080074f009f3c805a425010001e080486d009564800208000d308002650343310030,
  0x47fce8004e056a3c000e08dad5b000040804e622f3c0016036ac8000208006110108dc8004033714006608001f72b8ae0803e02b9dc00c6087010f000028800c0800ab5004700808a135b3c003008089ff002cb4802272ff480014c14020002405526800242b15f00006080e7dd002fe480b80800641002eec803608025bd00e328801e0800d8b00525c80ba080336b003e8880560824c7900017c808a33edb8011819d5c801b2080e48f00019480520c4b00013e080118d184a048032070fa00042bba63c003c50a0ac00064487c8003c08001a3039560808a0e274402d008c0be100005c802e08000ad01bc30804808000251bd500820008001af08001e7018d010034080144d015ac880240826a23000e108008081112b0004c08048033b3000403fd8900012027e0400602247e400ec0809af3001f9c837e08005c901f958806008004fd04d338801c,
  0x6770b803ce080041b0202dc80e4061fe4000a13ecf00078035340007a024cc4013e08a61000580804e4f007b60800c08000712de9e8800c08004c101b630808c295828003a08021e90012fc812008002810081cc8054056724007a0800d690037d880180804ed10012c8800c27b3c0004008026ef0006c08008080083300655080243e4cb8000408028d50055e0802a03c444008c051d3c01ea2c36a001ca02a25401060e0b8000c20e5454002826360403180802ce300d7dc80c20e91f8005e0800161033dd4801a08006fd432f288012080062b44ca04800c0803e2f0038fc800608000ef0800377049ac10108022c70003a08017f5001f448042080032b010ae88036080011b078a5c80120800d55248358803e0801529004e448006080871f000220800c042c980082815394007814b11c005a089b2001ce03a164027c0fc36c03ea,
  0x3840a8003008002b308002e3027af900309b5fc8024606af140500123bb4000a307ea8005c080af13004de080220800e2114477480fc08004a35b4f6480200805a170009a4800a081320b0029708008080162506d600805a080033b01c5d480460c8dc0003005e0e0002402044800620da21c00600801c4b0e9b1c807e0801feb0009588078080035b005d58803608036ad000f948070080000d2b61dcc014080028106cf34805e0825361000108805608006f1baa1bc802a0800cb323447882320458f402c008006d33884cc802a080026b04a9c08028080bc77000ff0804408001f300f4e880e8081cdc30004388050d34438004e3607ac0010080b80700032480240800067080033d03a855003c676ac400441e616400061d65d800063a46fc00cc08001d30a318c808802f45400180a593fd00000c800601c638004e0807685004ddc803208051e3001ac8800a0801a69004a7c800c0800e9547a6e48012,
  0x80008b021db0804a417d3400160800dc71054b080084498c0008e056184008c0803a79007cac801208114350018688058d62a6800c008234c1000c1880501883680066083940f0001e482bc0800e2701353c8008020eac02460800727367378801008174fb000348800c080f421000180803201ad1c00ac7cb3e4003c080005908005bf029095018c0e0844002c080024b1212bc80ae08f7800228080026500c6708016083240d00045c804802aa2c0042080017b07b1b0807806ea00002a080046943c58480260da7a0002a7ef19c031260954802b8080b40b000238807c0806863017b80804a0211b40006024560003684868c004e080b80f00534880480da5a8001c03d1d000440818f6d0024e880a208377b9000064800c39529400460800fd3101fa0800608514570000cc803c027264000e08009850c550080280b1570004802c76000b4,
  0x21870000cbb38480018080037700a0f8801a2141d40040080289f00233480360803a5b029118807408009f5036940818c7c8a580406692ea401084f0ee400140c7129f000004800a080741b00fb108062774a24001608000b30e166080541c9548001402885000160802a4f001c5c803e08063410033f8800c0800e4b0010f081fc0804e370026b8801e02361c00080a77c40004049464003c0840d8700054c8026038fc0005a01dc0c012408622210000e4815c0804a6b00110480981a0ffc000427d9d40024080615502478c8006314e80003203640c0030080d7150042948040becb6c00f2022eb800ea0804b3b00e0a48174098656b00001481feb163e001720800b9902c2a480f80800bcf01085c808e055050000e1c2ebc0040040fa400a411f35c00280803335060f9c80620801a6b000b68808ecd4d3c0006,
  0x38a5a400460f62e80068d8d7d8000a082fb0d0000cc800802bccc0046081b601000108801aa6076c000a085808d000150800208002570800269019a3d004e5a8ad0015608b114009a14be30012621b25c00ec0802d4900406c82880e6ddc015c4403a40028019f1400120800515262ad0805c08112610001b8801c132ba000b41f5dc800906c976800660800347cdb87c804246bd3800023bd0c4000a08001f30a68f080665b37340050647e9c001e2b63780042080032903bdbc80a802475400cc083a49b0001b4813608007d300b55080b008270310005b084c80800d8d005a8080241d240800220828697000e64802408055a90138b4802008017e10029cc8036405a00007c08002f91b82388048cc97c8002c080042d005420808804b0f0002608014990021dc8034080051b02619c825808038d5000a14803e08001f700a2b08010,
  0x478e8000420800295074194801247b2f8000a080305b00408c802408029750b13fc806c39eebc01f405c63c039608005b30b03b080de080be790001fc806a0800083258c0081100806e3b007b208054080005908005510633b901e00801ecb0009b8801e4ce89c000a0849c850000a8807223f454002a0800097080037702607100086af12000180e921000240d26c800a0624858000c081f363000ff0800c08006550e12b8801210782c003c70aea400320801297000f28801649725c003014ec2c004e0804ded0016b08060080013d044f108018037620002aa1e6a40044056e9400220802da9000840806c089b1ad000078806c0815767001e9082640801f51009df885d0053dd8006e036064002a53cde8000a02295c009e605378000488a820000601fb0c000e01a8b80012081616500094c806602ed98004e08044ad030ebc80b4,
  0x80178d003e308012080325900acc4800c080020900808480040801d9f02a20480bcd0961c0006081267d00410880240ab760000401c6c8005a0800de502d2f48024031e54001e1a1d20007e08083a70018248036039df8001e08007bb294024801a0800137080028d0876b9000c1bd63000700ccc30001a08072e30012d4805e1c6620004a0314a400100802273001b548012b71cf8000c08011e7006a50805a1c5c5400ae0820f270004e0805608000b306a51c8036080e0530006f881500908d9100005882700801d2104659884082db1f800520802a1300b0dc802a080bcd1000fc0801a0800e71004ed480de0801675001df0802a3728e400460802ec301803080141361d8001024a248002a32271c00a20420300086080375d0221cc80700800821006054815c055e3c001804c104007a08015b5017c38804c080071f01077080e4080092b0158e8806008001d3080059f00baa90014,
  0x801b5506f9148030463a3c0006d1d11000a80800a81001a60800a0800fb3007a04803c08000e54a8bcc8026087668000a0800b9300828c802001a14c0028084f32d000114803007a2ec0018080010d0190bc80a408024790072dc80ba02ef8800760801b3707b024806e0803ebf02ee1080e42cd058007c02e47001be22fde401c201b8f003d85755a001b408004c1028de880140800cb50af73080040484f800120800a7505187c805024c134000caeb9cc0022045dc80036080b82100b0948026124030001c238cf8000c080a12900ea60800208083ed000344810e08011c50014c08028080008908001153cccf1000c067fc8001e01ad8400260800761047d70803c0520480010082a271000978802a302514006e0889ebb00011880480802501101fd88010080384b0095e8801819e618006e08001910099dc86d6142e6002b20801591002a0c8026,
  0x806e9300021c80200b9fcc0016b476b00060082a0a7000c30804a03106c003a5a4bd80048080052700625880322ca47c001208000a701c0108754405bb800240800107080029507464100e02b8f80003c548cf8011a0800277009de480160e7fd800200801e0101fc788028159108000608010a540c3ec8044081dfed0012a4806008002ef03535c804008004c102badc804a2e6bd0006c08f728001208001eb1056d4802a080015d025760803a0800463b20dc48002081755d000a28803ac771cc000c0886dd30000b4800c191814004808098b9002e14801e08124b50038e8800602cd6c0048359e74002a0f04f8001e48f0840024082525300056480120802b7b01abe08212080085d3e2ebc802e080148d18c0608798161790001a080563302b34c801008007090204cc800c056b5c0006085909b00031880061546bc002c080205f01027c8054023d4c00a8,
  0x84cafc002e808650003e08003cb44e454801c0807a590002ac80b6035a700022572064005408027c1002c1c80ea0800751053970800c0800755271a58809252dc44015601d288012c60c23000be080040f9c2ff4814604c31800ba438e54041a1c3ac0000a1d59bc0060080088300666c800802e0e400162cfd3000301496d00018080019900a9e080600803f0d004c208042080011b00fe1c8092080040f24dee8800408047a500495080ae080421900110480b008009ef0608fc800a4000200026080c9cb0058f4801008012cd3a93a480020800071080011b03b151003413e6a80326080486d000554814a0801d9f01a048802aa0756c000a0801ea1005640802a080bf8700015c803c3187bc002a23dba000740800a3917c9d8801602ff64002ab0abb8002402661000f201d0b4000a10816800c8080c6a90009b8800a080c6970013d4806c,
  0x16079400140fe87c0028402dd40132080014b073de8801e08001bb0266c48134048104000c01b83c00047345d4001e035748004e07f35c00840853b0f00009c806208551150001d08664080013d0218e880680800e570030088084cfe6b0006a080c54700021c80620677080016080567500873c80ae5eeab0008608002c508005810055cd002a0800251008ed0801c049338003602f82c01321693980018080375d067c3880920c912150000048034080083f19ff1480141cbd94001805c12c0018080033700578c8018080041b051544805808001f3011e2c810208042f1000c00802a080013d08001a504025501380d23e4052a04cf280010080553d000348807a60da0c001608002590800427015ee900060801fff000b04801408070190053fc803c11704c01c6080061733d1d0815e42ca6c003608121af000148800608003f10074148028080065500429c8006208320007a,
  0x72175000840801e7100737880040802e97002fa0800e0813553000c7c8066717b68000a080029308003f500d8cd000e080377f019a18804615e5a4005a0c70f8001a080074b006c34800a081b14f0003c080620815cb500149c800c023adc000a03ec10001e08016e10398dc80cc080035905025c80081612840078080119b01a29c8030080034703d9b480ae5015c000062e5b44001808a20a1000074806a08041e701b3f0804a08005110938ec800a04513800420b27dc0032080024b04d26080220ad814003808002095ad9e4800c0df2c4003002a29c0180081e75100022c818601e9e8062801c90800140802dc506f8b0807809bf000016081432900161480120800a8105ae10801201e9cc000e0801d2300a6308016080d943000ccc801e08bc9800ba08004b106e85c8098b5ae0c0030080002f072934802a3b6ed0001208004070ff5b480228f26c8005a,
  0xab57c0314083758300007c80400800df36b5b24801450827c00161326f00090082ee5b0009f0800e6e138c000c2a755c0082080ce930007c8800608017b900c774800208040bd0302188010ba28380042ac8aa405780b3ffc00040800dc7001b3c80aa1cb87800365ce3fc001e0802f57016150800c0801b6b00aec8802208001e71da17480840803e4102e4dc8048373164003eaa52a0001c205368022e0800f2501163480800c4d2db0000048036091551f00002080062df05c00720970ee70000108016044bbc00445aea2c00600402bc002e765ba0003604404c00240800e5975c62480560800469055dc080e41b90880168080b687000f888072080108700cbec802e0288780078080145901fde8800e1e9724003491263c013e08033f100211881fe033c9c000604bf90043ec9105c000608005950ef35880bc,
  0xb8ffac004605f508009c0807039001800803e0f85ac003c0806305000e9c80cc1d5a4400be036e580212176134001008446ef00003c805a08018a7017700805c080b8cd0005d8801ea8c07c002a4936e800120a21f400122313b0005e7c649400724ce6f000c804ffc0005e08011ab003a74800c08070e501b2f4802601dd20001c0813801000e8880ea23d45c00ec38a9dc013808469e10000ac804c080e401006ffc80ae0800a7b085d28808022ffd8005408047170008b081960808891000c6c800e666b68000a410b5c002c080268100468480162be7b0002a08046810008f480d2080246b000fd881a60f2e9c02980805723009d74817c102a7c000a0800fbb2adc50805c08a2877000028804008021af030888801a12a214003608e8fcf000038805806e1a800bc04a2900004755d18002c082824d000b308052,
  0x2eb9d8001201bf0c003e253858001242979c016006735c055e08340e100037881922ba37c00260ed4480022087581100009c801e01cf08009e917f6c004e0817fa500025080600a118f100001080180800593005a8080160807f6300657c80ea2c298000380796d00016080f7e70019d480205e64fc001e0fcb08003a7846a402300d54f40106b45d18002c080052fa642f0800c2416e800a0160e1800660a2204003803f00400fc080116f009f7481200801723008cec83243ee174006608a7d53000070802208000c503789c80900800fa100aecc809c080069d004464800e0443d8001629514c007e080003b05f3708036080ad5f002604801401f6c400dc080bdbb00339c80cc080396b023f34801e0806fbf007b3080961a67e40068059ec400b40800a3112261481ea8ff89800080567e800a2,
  0x5f64f000300b7c9000989c8ec0005e08012c100225c804e08015651b5f288006029904003e080028114c4e08046080015b04f86c8054080b3930036b4809c5dd5cc00a40804465000724801e0804819001d30846e81268c0106080003d08001cd04bac9000c082647f00045080120800301008dcc80480aaa2b300000c800288b4a8008202f66400920804e37038270800a0a754400320a412800780804b850007a8808208137e100029480620801a870034a08034080009d08001331a3cb902dc2afb40003e0801c9908c7ac8012841d600046080040700aee4803c23f694001e944a6000147c1e28025826fb48024c13051000c05ee5300024081d5e50006c8800a08012b3005cf480ae080160f043ea880ec0806179023620800a3b68a40002080160904193880300800335044248800c08074b1011710800a08013ff2449ec80441f5ca4006a0822a93000c60800663c2ac00ae,
  0x65a81c00260801d09004e508006125fb40040b6bbcc007e0d2f18001e0344dc00500807e9d00237480220a0f380006083e0330000e480aa15de58000c087e1bb000050801808a180d000080808a03a97c004608016eb047be0801e080314b00e304804e266358002aae7bfc00141081e400280800ae50c285c800cd3e09c006201cc60000a0801f390222e480560801b250b67e0800402e878004808003cb186f488024080002b08000a342c0c100c20800b8902d4dc813caf3e6c002a024c300062080f8d100643c81420804c8d005778818849cb980040080031d00718880e60800ed50015948456046c60002e083814f00005480380bfb6c00220a1bb0000808018710ae200803404e708003216b8b400c49175bc00e6180a60006601cf6c004c41a36c00361215f0004208008272efd64807e08003b3005d308060,
  0x146b40000a0800fa3001f8c8030080029301091480483a0bb4002a08ce197000018804208020b908046c803608000ad08000ef1785d9000608089f500f4ec805401d544000608015c1007b48803c080094d06aa40803008103db000420801a080f7870007b48024080c57500062c801e0875b45000118805e0801f1b07a37c80300800dc9007104801a080040700d70880483e4428001c1fc230003c02eb180014086df070000b08024314a3800040a03e0002a080047f0040ec80180803ea100150c80ba080013d08001512ba1d900ea384b1c01f4161f44035208013f3001ea880da5d9cac000a0801c73008100801a02c15c00220828057000af8801480b2a0000c080080f050d38804c050af0000208037a900046c8034080006506cb6480062cef98002a08001a508006d901148500080800f4740badc8034085eb400480801aa7000f0c805608005fb002990801e4ac19405aa0800b473980a0833ec112040004,
  0x3fff001345b2d58008408000b501942082e8d92e90056a0800cc7006fc4803004166c00109e940c002c05d31c000a088dedd000090803c08022a30f9168800c080a099006c008008081f90d0001d08046080026b0076ec8014334d8c0048082ad790000c48036c20a40006408057d30005e8800e059d4c005209d128000808003df0911d8804c0800c7321387080240a0428002623714c00c01e31e40010080016101e3fc806608001cf0bcdf0803008000611e4470800e08003c708007cf003de5002e05863800207d11d8003408013570081f0801a081032b00139c801686edd000062869a4001e0821475000c78803e27ba6400280800e1d0143ac800c080397d022e6c808a0801dd705f910854e71f8fc01c2353d50002a4524dc000a0828efd00016880140802b990adfc080400801795045cc08024022998000c08009a30089a080060801df500e1e4804a,
  0x1819b8004e7366b4000c9076fc002e317a180068080f79f003418801c0243c0002a07980c009c080031300af8c80c0235be40032050c50001035d210000cd88718005c0805a5b003320801c083de0700043880668c250c006e30e78001ce0a15940058080994100f26480145bac74005a069ec8006008026c909e168804c3bbb0000540845e8003c080062f1342e0804808138eb002fd081c2080083308846483384cf454002e08000e580f700804a0800283080044500d2a500301eea1400100800683034d9480ba6f83e8002602045c000a08003b900a5a880480806917007548800e0800455098bdc80240263240018685fcc009660618800160802d490174e4803608046c90005d08072a4229c00060c3cc00078027c30007804c9e0008c0daca800120804d6500041c806a08100070014708060,
  0x80016f1d960882ca7e78c40028101f7c00480823c5700014480440800083080032b050af5003c08009ad05435c81660800101080024b02b81903aea0f674000208011c3096fe8800a019e6c0014080cff700089c802408007e1114d248004ce3db400540801421001b24802c02d2cc00120dd97800220806673000354802c0486ec00463a9e000006083682d00069c80c6082d0a90000d8809e085e067000244800a1e39a802fa216abc0134080813b00044c821008004d500e0fc819608001eb42fe70815208004ff01c6fc8078079e4c00162965b000140a09a9b0000088010080004308003550c217900020806ef300ed04804c0800d81002ab4803201a6d8002e081524700273c801406f164002e080ae130016f880c803f4a800b216bdec0096080006d10afe8805a0800a931764cc80180832e3900008480da0800c5f0695f0810808003cb080048b0087410474,
]

theorem S0 : RSFrame.seg 52999979000000 52999979998016 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100410410010005455504510445514551055554400551555554551454514415555550555554454514510405554414154515550515515514554555554515105551545554415510550545555550555455554515555555551551555455555551515555515554511515515454515554515515455550510554555155154454405515555555554455555454151555545555455501515555545550554451514555451155554554514455555511555554550551554505515415555551554515514541551555515455555551551555555555554555555555555555555555555555555555554555555555555555555554555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999978991808 0x0 D0 7592 = true := by decide +kernel

theorem F : RSFrame.finOK 52999979000000 52999980000000 52999979998016 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100410410010005455504510445514551055554400551555554551454514415555550555554454514510405554414154515550515515514554555554515105551545554415510550545555550555455554515555555551551555455555551515555515554511515515454515554515515455550510554555155154454405515555555554455555454151555545555455501515555545550554451514555451155554554514455555511555554550551554505515415555551554515514541551555515455555551551555555555554555555555555555555555555555555555554555555555555555555554555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999979 * 1000000 ≤ n → n < 52999980 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999979000000 52999978991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999979 <= b) (hhi : b < 52999980) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999979 52999980 RSData.cov b hb hlo hhi
