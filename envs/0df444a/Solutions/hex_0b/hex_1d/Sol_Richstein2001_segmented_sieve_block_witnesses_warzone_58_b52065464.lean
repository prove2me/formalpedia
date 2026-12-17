-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065464
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:11:28.694091+00:00
-- url     : https://prove2.me/submissions/98ab4aa7-497c-4996-a8d8-bba02fcb3f1b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065464. Every even n in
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
  0x86a2c00360801eef002ba080e80800aab18a650807a08c7c4004608002f90052b08044bca818003c0802fe708d310809008000fbc5789080280800577143be080180855e43000150801e0800e17002d848054058c2c0026080032b040600801e08008a500445c8018060584000a2a408000a8534e1000141a9a88017a1b33ac007614da38050a0459b40230085879900004c804c080771b0010ec804a080f2a700017880340bd060001408018d100278880ca080b639000d148012a5ce40003e08039af00160c802808104a1001f44801a071b40004208009eb0ecabc8004080ab07004ee480480800eb900ecf480620801b25001ba08006049144002403019c0016080786100156080080802a7302c0b08034090669f00001880080800f31001ec88004080079f277b90801a0651bc001e0800053176560801c083600d000498807e067bfc0012080b2f9004098805608001fd0427f495f2,
  0xd134c0096554e08048808013ed004888802e19286400c216ad68001e05f9cc009408000ef040df4812808459b90002d480cc23498c013e08020330139c0811205673c0012b0ba88003008001195862188036061af4003008001b70717e4800822aa74001808179bf0028248022439e48008608000c718ee24800a080ba1700013880200801871000b9881ae77ed34037403afc4008e02b458008cbde4d0000c081ad2300012880822e5f6c006c031434003608024a101cef0804a02c974004c0a101f900000c804e022bd8004408008ef065a40801e08000650f0eec80043b3d8400440802f81004834802a0800be90471a080105e2900010453289800360b98d1900000480120800481037858800aa4ca6c003c0800b8dacd55c857603e49000bc1c81e8005e0807f13000ad480561cbd90001808000bf08006d901d4e1002a,
  0x80cd5b001548805a28983c00200800a930055e4802e037ed8001e0a3a3400a8086378d000174829a39a488011415342001980804429003b70802a494ae4007a01c8f8001e03e76400483ebf4c00180800fad58b76480185b768400700800ceb0371c480b0080c1ff000334801c15ea6c0072080065b45b3a0804208051a7031b24808c080033b0c7ec481e008ca7c031841e7a4019808001f30077bc81d80801445003e94803608218570003a8803008004cf004ed880080804a8f000f2880769258b4002a08208970001688012080281300e0dc8006085a4a90001988074080001785f7008028080007106b0d0802605b994002ad16a50007808009fd0413208036080118300cdc4801c08002f500735c806608004635765d08008084d4a10000e08060080020900736080460800e870a1844802406fe0400248468f400180802063001314803c080bd3500357c802c08005f301681c8010,
  0xe7a0800b001ede80028103e48000e01b8cc00e20804a0f001338802c080026b12f140801808001a300fbf080540800167013d4880240801c9901c1e0804c08046b10016c88014080246b0337a08028082147f000150804208354730000b4801208222df000dc8801808008212b95488020080b2d30024f8801c08073e700d74080c608018c704df1c800e9cf5a8002e08005fb67274480e05b70a40078081b4cd0000c4847a06579802520800af16f401c804c08033b9048a448048091cc4d0000248030081ebf500012c8048022f140206080037731a510801c0800aed018cd8801a0802875000b748046080048b080064d0060d90038327058000c0800c5b005fb0803c0801b7f00ba888028732f78008a07f314004e0801ebb00c108802c230c0000240c98680006080009701f8348030019a54002807ed8c000c0805e130008dc80ba0801e0103723080bc09c71801800800355054f9881843d79d0000c,
  0x1c3ec000180802635011d30800c08000970443b8800e02d07c002408014cb08f08480780d6bdc00366bc0a800460807f790002ac803209ae080006105c5c001608002dd05b7d080020800bdd011264800601b80000b40800337093238812a027f8405a20800971002300816008000ad18f3c0803c080748005c080179b009d1080180585a0001e080974300022c80b40d89340016080563f000ff0800808051a300130080160824dcf00012c80cc08f8dc1000054804a033d280016080715f000a8c800c080b807004404807808007370f50f4803034e6e40002176810004808000df0a3d808036120bfc000c0804219012f34804008008cb002244800e08037a3007ca0809c08001c19313488046081a9f9000324806808029210285ac807e08016af15ded084720805d6500a5fc8380b0e0340024d313740018080a17d001d2c800c080a74d00bf5480280800049030da4806208068570007b88010,
  0x83834d00047c805a034688005a080121d0eb07c80760325c80440097fd8002e02c01c002608051d3019de0809604848400a005cf04000805828c002208308b700042080420b87f40054080008b046f44801a4ee6c00012080f8dd001c54800a0800425206388801e7db53c00de4209f000320809589001054814a08065ff0012e88252bebd8400360806ff50045b88004080033500b700800608355ff0000e4800208011d700181080c0146cf0001c975d3800182d040801d6080952d000c5c80e41ccc0401320801a7d016010810608000e9047004805a714f300050082fb4900023080640259680090080665b000eb8803c082059300009080180800d2b0d4ac08024082e180072080b569000954802c08053db01e304824a081d47100013881da15bcac001a042c40000c08000e308003f5047a690070080143b2dc8b88008081f73f001838802208193790005ac805a,
  0x8023c9000c1080c4080041b07c0f8801a046ffc005428dd14001603b6a00008088e441000110800c5e1848004603078c0012081f98b000318800e08035c3010b5c804e080091d00299080041c6c98003203de4400220d542000360816255000f9c80c808022e100971c802e08033ad00a698804a6c645400300488b400d0c8ea04016a0801655005d20827a08007f7009b7c80860800ed55bbfa0804215826c000408027e3000c248038066dfc00420805d47000e6081c008011630256e0826c100168001e02023c001643cce00002080478700ab948010080b8bd001014800c022b3c002a08006490046b0807408031a900f59880ac08077cf00177080c008d210003812c560001ea34d2c000a08001f300873080540752e8001a0c0d1c0064080eab300078c8084084150100003c82c6024ce800960813381000154800c080368b03fb54803c,
  0x800be186c4ac80160800a1305f19080e6489a5400820b94600018c9465004be022c3c000608003fb0800593009509001e3632a400060d82200030080009504180080160812497000924803208002a10cb11080461485840036080144d001cc88024186ff0004801eae0006c29f748006c081330f002a90805408059f5027978802608045050014b480524ae1b8003e08020e3124934805e01d8e003741eb218000a0814425000c248002080130d086de080420acf9400162f15100008080b91d000460803c080e3ff0001b8809408722150000c0802067ef800082081267d0013ec8050bc7eec000c080030123086c806c08a240d00006480640301ec0072080010d01164080ae08191150017c4811c6214dc0094080005903e01c81acb148ac02f20ced180056235fc400481a0e3c00340800dff00962480260800463033ce88226080039704a7cc812e,
  0x25dfa000360800151080052701bdbd0006080004f08003050733990068081c07900062881906b8b48031e0800959003b1c801e0a440000a8082baf30000f08054099dc8010e08005f300a38c804e08000c708000f1025771009e065f5400129ad0f0000c0805dc7000cf88048239c7800300813997002d2880ac0831e6d0003f08006169cec003e0800eb100377880720dc18c01020ccaa0001608397af000054806c06324c003e08001c10b786080040285a800b0080049d00512880b808001991b1308822aa64eac004c0813cb5000fcc81223a70a8020408048b9000830811209e7fc00b60800e2703a700800a32e434009e0805029003b30805e08007790d6494805a0800b510018c0802a080ab190071648018080064101644c801a08035b700f4588028080312100ea1880680800445921de8803408000291d880080260802a890056b4805a08006fb004300800c0800175020788808215093c00365f2ea8000e,
  0x84602100003c800c0800115012684800602e308001803ddb8002408843fd000090801401d468004c3e295000260800be9001474800a119370004e0800a1f03177c805408001bb015d2c8006080004707c380803e08016af07e59c800c08cef0500001c80e208027b9003f48805c084547300029080480626e0001c0800d2d0136f8803c13d6d0007a02e75400040802a83000d14802c081c8910008bc80104cca040068049ed400d8080a3ff000274806a08022e10078a883da080efe100076c839008004cd687d54805ab376a0008a080402b00193c803c0816e430002bc80a008aa2b100003c801808012d112d6d48060080011b0249b480800800a6f04a91480d207258000b40801c2700fe6880040801aa70aae508008080170900e600800408000c70845e8803c0800713024d8080180572d000240800f0d1774c880060800e87001a7c80960807a150024908048080009d08000b370674100060825e4900009c80060c3e580024,
  0x80f06b005a20811e8b422c000e08071210007e88096081ad17000db48024082cc0b00046480244be7f4009408013ff3495248002080008b08001eb087e61001c0800295192528803e0825baf0000dc802a0f6968001601a1b40036088877d0000c0801e0826dd70000fc8018252b94009614e9c8010e08018c1002c7c82f006212c01720a2318009e01c49c0048081a2f30003748006160c1000340800c9d16bb5880420808fd5000bdc800e9efe88024c9fecf0014a08002591af6e4801c0803941000804805c0800641006b44800a08002cf008d18800c0801181176820806e165d9c001c0801127002f1c8014404b9c00045bb32400360317d0000e0820275000c7c800c1f8b74006ab77668003c080195b154d70823003b33002100802581010390804608004272088e4805a0f7050001e08000ef08005ab02703d00c006bc4c00484546bc00602c60ac000c,
  0x806e0300a448806c19a1e0010e08001191825548018109afc00c4080b14100021c800817207c007e04e8c000be086e63f00006c8060080031d18a9d48302080028d022600845408025cf02ad388006083e30b0002ac80785fd21c0024080085315d9d48066134f280014080048bab922080600800a1302b0a0801001a640014a08000ef1b3aa4800602c6a000444815f8000c032f00003609f8a4003c0800bfb00778c8010080019901863c8044080013d00ca3c800c082762b000ab4800c08553ff00034c805803d37400540805bfd000984802c5c294c0028080069d00d4f480c013c02c00e001faec022c20673c0260084868b0001948090080207d000784801c08006494a0b1480200813627000f74801c06f2340032146f680048080428500072880280800c91003528810a08023ad080dd48048080854f009b3c80125c7230002220ef8c001e7b44700038,
  0x8004cd06aa6880a0080e6810019c88504092ca000068b62e40048074b5c00440811aa10018ec807c3eadd4001808019971096bc808408ad57900003c800e714a100006067da4009a50f9d0002408001af05c058804e08117df00117c801a080227302b55880060909cf10000148018081d6e700009480221749d800741c14500028080000b08004a94e2a61000e08149d50005cc808808012af00f02480061f27c8000e1ceb240040080254b00cedc807209b508003e742ec400a832331402800844e0f000054860eb12500002e08372a9000054800208007371997e0801608370f700008480080a56a4000a08069e500a4108096055794002c0802975000d54806a08000c10a97b8803c080184d0e9e8080327a13040028080011b01110c801258f608000608082d50024fc805a037908000e78347c00b803c174000c3c1bcc001a149650000c,
  0x8002a16cbbe0810e08110f5003c9c803803fdb4007208014d5000df0801608083e90091748014d49fbc00040838c77000264809008008210111cc80141b5f5c001219bb08007c08018df00c8d0801e0803dab0044dc80440805da9000bb480343ca74c004208003290fd200801203b43c005c080e98f001b94809a082e9000140806631001d78801096afc8004846519801a4080030508a8d083443519f800ac08008bd831f30801204599c04b65cb1a000120800a8173911c804221253800329b8934004608002d72a8298800c080085165f130806e08000530baf04801e080005908001e73cff29002a0803a5b002464801e07305800421eeef40048081127f00265c80e4081dab3000ed48034021b4c00021a41c0002e080e5a30001148050141adc001808a2b7d00002c80421969d0002e2189340006080089f01bdc880500808f2d00467880b40800b47074fe0821c,
  0x80076d071e6480f0080c88f00704c80700800425158db482f60803ea1017428806c08657ad0000a080780817ce700091080183c6d40004608016970d42d4800808023ef083684801c94f1c40030080028705a9cc80980800eed0020bc804e08002653f24408070080071f39d32080302c2f80002406f67800085c6708006a032ebc004802c39400020c3440013e08007eb00517c83be080460302b4888024080048b1bd980801a1b506c004601b6c0000c0c7278002008020ff04952880220801e9500168c80360625f8011a01b18c0036980178002c4700c0000c0806c590007488042080a2070003d4803608002e30a2da880281279c800380800c832197d8803c0800ceb0011808046080244d0b2ee4805408003e5021a7480ea08055c9001f3881ee044d14006c081a6c9000adc8018039f040028080139d3d329c808c0392cc0144080259d007ab483ae0bace80034,
  0x800d812d5be080681113b0001808085f9000ee08004080c0b3000d688050080139d097e888034080025f0f33f0803c0d1f580042081e3530000b48048089304002a0313b0005a0800c5f00383480360803a2b033210803c0800649023568807ac3d0ac00040837a6f00009c805a0800b7b02a798801408002a1063e0080a647be54004e08001a50876a880420dc86c0008029d7c003408179ed00017480300d8894004e268c200084031ae80060080139f16f0c880420c945c002402709c0054037d04001e08019a3000d3880f63ec2a4006e0800c5b13d260840008008231ab0e080ae49ec840036080004710d4d880024b640c00220805bc9004950802c8655e8001c7c2cc0009e24d5a40054084ec9500018480240ad27c001008000b507cbfc801208db5030000308024076578000c06153002d80a804000a007cf80000e,
  0x10002b3058e30800c0804c8d0051d8800c08125210002a0803007bcc000240800cf11a06e88074c4717000220b8f440006055ec0002608106d90000ec803a080003d083400800c0800fad34cc9880140fbd400030a2a76000ee232d7c002008ca6400180809f0500af8480820800b4701497080ae1a45f4004a55a2a000d81ffab00622089c3401b81132fc0024080057701167480060800329009628801e080010d0135c4802202de28000808799f3000058808219b18c006c080015132094c801e080009505d840806c080630d003eb88032045e9c00400800b6fadeefc80c6081219f00034880140800287080032b0356b100300813913000bf080220800407a7c07c8006080006b4f83608042081626b00084c80c808125030010c483dcc6a77c00320f077003d204540c004e4c0ab00016080138b0047f480660801f4b0ebd2880500836dc700021880161523ac0006,
  0x1bde40084080160f0235848022080247d01cfc880021e1dec007804b3ac00224572900008080002509f400800c0803ba70093b880040808911000360800201dc2c00720810d270009b8800a08000fb080031d00ffcd0032043180009408098b90013688014880ed0002408179290004a88028080015b049d288024080a9390019b081d002b510027c66077802769bad1c0312080eaad0015b880522e065c00420800dff004980800c0b41680036074fdc002607a4d00046080023b00e6c480240800e590012b48056080138b012a30802e08002e306ac5c8008080548f000efc80721a1460000a886e3c001a0804e85001d98800a093afb900000c80200808f8300292c8022b4b100002c1248b8007c08003d7028dd08060080300101f410800c0803cb504b61880a22689a400a82a176402420801bf702dbc086240801e9504a2b88018247a08009030456800ac,
  0x800ec30087e080466d53b400380803ad5001744808a02e6100288080af9f0008c08052189abc006e10fdc001661056e40108080cff70023f480ba08302570002d0803208001bb06ae1481ec14f864002e1eea780036373eb400381f720c0016056a900032080035f202ccc803c08004cd005c4481a808c0f3d0000548030089b9630000e480260a13d801de4a2494005003ccac012c3fd454023403e914000622b4d0000408c64c9000048801a02f2ac00220a29f000d80800517007560808c080a1fb000aa8800a08025cd000cfc800608a81bd0000488006080005908001df0950c500204f53c4001ca6cc8c006208006ad003e2083409c8a6000b40800bb9231a6880a40fd1f00042080043f004394811ac88018001e080034700d8ac81cc06ea9c01f20800059080009718d801001808709000380800833035b60805e08001c11cf77c8008,
  0x80335b005598802602bb74000a08011d70051188026c0310c00ba063b08004c082f02d000870802a08000d3778d048038080202900d924820a08001f308008510098f9000a0800cf1002ae480080801a2d07e29c806a65a9600008080184d10df90808a02a2ec001e0809df1000500801609fc40900000c807e302298000c420cc00078142710000ca71918006c1784a0000c1b79c8001e21a19400f8080016f05db9c84f60804645002490804408005b3003b18800638236c0040080011908001af02483500860a2290001018000174914308078080040f142380806024b640001281b04c01f411192c00280800b4705daec802a08006fd0021f080189b7a200020075ee0000408016b5000b28801a0800241023f8c80d2081bab1000140800c0bc428004605e914008c157a1400ca08004c708008830034b101c208c4fc004e0302d0000808001390ab0408030,
  0x28278001e68f3f400660800427b8038080141ed408000c0803373034f408012080467b0027ec801e336260000a098904000c0807a9b001794803c0834b23000054808a08ca037000078806e4593f4009a01e7680072082c49500009c82540800a7b0016cc8018023f9c0604080059957b6f4800e0288f8000c0822cdf0000e0800a0800cb53276e480621efe68001261c934001c029db4005426886c002a0801327081870803008092ad0001b0804e402b940054080011b0800329033dd500260812239002b00801208001750736cc803408000b5080044301ad0d006608000c7ad64188074080bc6f003ac08018b47f7000546f249800720859677000034803a08023f3065310809608000290fbf04818808004c11e44e4813e48acd800400802da904129880a408002c51867108130119b5000840800737233f28811c02195002d494fe1800aa08035bf00097c802808001f300afec801e,
  0x9c970012a104a0c003208002510c789880340800233200970800e080089f8fbacc807e080c5750001e880060802ed3033a0481740c2824003c0c898c0486a89f8000280467d000180800c2504980080ae082fb0100033c80382fa6dc00b208027a704c650808c02d068002e080100301941c8036021ab0000c1a3bf8009008000e5080063d015409001a0800c9d042e4480104990440020080222b000fc4803a08002dd00d1108014080095f31c3d880404b265800e4080a5d3000840809e0702ec0004aace740012080137b08908880306677b80008080246b036f28800601c1cc0078080002f04fe448006080006d08004c1077421005a0800251007bd48004081d8bd000084806e330c5807060801e490054e4803808984bb00004480660802345062480805e08050a100834c80263657c8000c01e3e0003015c500001208024c5001f54802a08000952eaf7880ba098ca40046,
  0x4d440003f60ad12c004208542dd000050817a4beec4002e08107c3000840806c55d47800140475c00028077f70000223eafc0058427a64013e08002ef00dd40802c08006b90302a88054080007f080019927c7410060080243d02b600806425b7680072080077900a824800c08001af3ef094843815cffc026a0260880042080116f051aec801e01be580026176b1c004c08043e10018fc808608008414e3968800c0804253000790800a17f90400ce08000590c6e80807208067c102215c800a0801169002e9880742539600040067c20000608034bb02385c8026080032907ea48807e080021d00cdf4801e14dd10001c080002f080042d09df99006e08000a3025124802803e5a4001a080ab800660801c190e0bb4808a0801f9902f7288046080374505daa480060801093005b80801408002590556d880b20800a9900276c80b60801d1b000d1880e48c00c00034081c6ed0000d88014,
  0x80132d18ee3880f6080c7bd0005ac80b60801ec70007d08234080295d000db88004074a60007203674400385ee0f400364bcce0000c0229d800c4080013708001e709e341001e10145400720800c11005220801a08002233d9c6c803408001a503b37c80620800119100cc082ca0803a6d036afc811e019b9000c05ca270006608003e5029b74801a0800167012bb0800a08006532201dc80021772d8002a58d3a401a201c140007a080061736962c802818b22c00721473d80018080238f054b58803c080009502e53080426e190c00f6080046300be8080e6655ae400a6180001115ee388018a3a238001405ea50003606358c0036080077901157880120c450400ee0802419001e4880b40801ac902a69080020806a7500049c800c0805eb700171480b40fec8c00480805d0b0009f480220e761800608c308800b4191790003c0800b3f00415880ec,
  0x82c9fb0000c4806601db0000367223b4001202bc900012081fddb00024480a008033730308f480ea080079d008e98829a080006b06318c814c0d150c0064398bbc0026080378d0021e880122bdc9c000c0409fc00180a330c002220a798001808031ed02a1f88218080281b00060881600ddfb8013e948b340114a28784001208000970615c0803c08005031094e8803e0862e2d0001c4803c0adecc006a191b8001f408009073a3b58818408007d341d63080020549d4000c128654000a0800b2d18d3e0808008001a3039260805208006fb00d6bc8020080040900f0c4809c039454017408019b10029bc800c086ff23000044803a89127000840804f870007c881766865ac01d80804e910094d4802c0671a40004080a29100018c811a080963d000e88805c6d6a2000d0033cc000d4032728000c0ef78000dc08051b90008b88030,
  0x80040f041ba4823c08021b30052fc80600f5cb400840800a8502ed2480160801c130b7f008006087e8230001748018160b3c00140800175ae7264801030561c003c372c3c00a225224000e6a98e540004080006708005cb02f305008a0801f75004ab881c40808c1d0054d080120bb4c29000004807608097cd010a4080e4080056500aab8802408019790030f080f0084348f00033080361209540050080d74d001c24805a0494b0000c080181d00e4e8805e08001d308005d500ab3d005006f49c001e030aa0065e02b86c00420800b656d1820806c080046302db88803869fb9800182cef18001e0532fc000c0800959a575448072080775f0047508022c9f53400180503dc0026b1aa3000460b5eb4000811170c0066391318001c2f55f001e025bd50001405bee8003608004e12c784480a8080e58b006a5480a002efa4002ca3a51c0144,
  0x3c83f002041c57e801b40530a0000604895400024c06f0001c0801835135a38806e080268f00148c803a0800fa3001d58801a080260501ddac805e08000b5145638803e08001bb00800c814e08002090f9540803c08485090000a880620800d5516261c834e080010708001251d1519016c084851d000090803208050ed01a4c4803001d36c000a080100f0017e880a40802b7b003dd08078080037700bc8080240863ef9000118802a08061f101348c804601c2d8000c120cc0001a632a2c019c08021b5041034804e0242e8004a080694f001ebc800a08007610fdef0803008002932125b0801a6d74ac00100801a870bf934801802568c0014080207d13bcec807c981054015208016b5018cb8802281dac400120800a3d8ddf80803808001330b71f0809c088643700008880be2d4974044077d6a4006001b124000c08034ff01f0f4806c0804c0f001ab480041feabc009c08015112c1cb480c0,
  0x85822b00022080460800b8912498c808404bd5c011a03b2f8060667c224001e0804fbb003990802c0809c01000278800c080c2bd00172080841471580102091873900001480460821fc10001688036057eac001408023350cbca480120801db700a6308030080017b01b49080040824d630000d8804208a8de100003c802c08008bf386cb4802409b520f0000148028080563900030c801e080025113c248809e0812641000f94802e080055d0546608062ac9d44004601b3900020459e90004208aa8400e8331d4c00ec05276c0112080292301668081dc08126a7000158809014a638017a0849ab30001f480ae0800305008468838407f45000300e7910001c01cdb8002a080006b0229ec80123bcf40004e0e77bc0024080166f00a7f480080886e1500002c808e080060702b650801eb3afe40044065774002e08006830b2cb080420ddc0400366838e00068,
  0x80da0b001734802a0800dc70017408078080146f000bd08260079630007c080135d003a08808c080001f08001cd316481005a05755c002408003f11220b481aeb3959800206b8fd8000a080016f08001eb0bde1d006c080023b0216248002b92f78004c080771b00d920800e0807f310025b48046080061f0863b8805c241900002208010a52bbb34804808b00f300003c813803dc2c012208069bb0028b881ae01a57400500800aed001894802a53e6a8001c0feaf000122715b40044080010108006fd0142c5009a080b23f00015080063f1f5c00de16e2e803740801b2f001ca0804e0824cc000a080254f00567080780800e7515fb408038041090001806e86000bad8bcd40064082daa30002dc802a080021d0c25b08044088fbdf000068802408001cf31d2c0806abe6194000e0801f49015e3080a001f0b0006e0801b6b007a5c807e0800ddb578258800420e11000301d40900038,
  0x8a49d7000018803008003b3025de8804808002a107c848806e08014330a9ec481b406651c00260721e8001008001990800445021019001208000df065f34804e08000c119f488803608007d301b654806e17792000181d2690003c02f4880018b21e5800280800be10013988026080063d0033f4802a1a4658000c0801afb001a80800605cf6c003a08001c10b010080060800665006ce48078080b04100057c800808006fb0ae33480d8080035f0e7764807c0800b11009834833c54072c03cc615f3c006e08002ab0580a0806c08009a3015338800a0806f3d007c74802c13a7440028081dcc500027c809007769400a40814c1d00043c8012486ac000126ab9740034080d01500012c81040804bf70024a4800c0801c27003ba480120ef6f0001c0362280038061808000a080139f0642b480120800e1d00291080ce67d53c013608003590122b881a0080150b27150881260b45bc0034,
  0x1586780070082996b0000d88066372a2c0012080febd000858801408017091186f0803c414ae80030469c18009a080067f03a8e4818e0a81e8001e0399ec02766ec420001e08039b3000cc4806a142290002a089e83d0000b4806208630c50000b8800601c56400c408cba4001e0800e95005c58805408010f100dec0801802307000182922600020431e6000600806b5f0006e08036080957500083c8130080480b00048c828e0801e2b006618812e0801a11021f9482a418243c003e01f898002e08012710034a4803e083c7f7000280804008000fb2ade00805408009f50027a880fe0806c91007f9c801e0800ae5101a2080300803833000dc080520ac89c00d4d72114000a080a2bb0006608036080136d00453c801a1694c0001203be7c001e0802a250cffe080467b9144004e01b0a8003c0f29400026080013908003b300df6501da16a2c0055c,
  0x802615029eb880a608299ad0003fc805463b034005a080011b05e14087ce08043f900180c805608007c9a3ac088006c49f040018157004000a0801ec50024d8800c08004cd1491f0801e08007e1015cfc803608011a7001818804286ee6c002608008230ca1f880160f6054002c08006853bcdbc80061b3fc8000a4b79a4008c080001f080002981d455000a01e7f8003c080009702e590805ab7dfa40026080025100d73080f682124c001212dfc0003013376000ae03cc8c0012080019901a1a080120802485005384801c08000710a2b64808c080008308000c50408ad00ba0800a6f002938809a46bec4008402d92404c4082457b0004c48072080016700b4108006080285d00f67c8058080009702ef74800e0a17b80028297eb80012080001d315b64801408018551142848078080254f0b872c8064bf6ea400cc212c3401b617a420007a171bfc0022080429700e5c88020,
  0x8000a30209b880660f3a1400141580a4002e080020b00c978800663b904001802fff400420800d21001db8802c0802f27000c40802a0802011003854800c046f040028080f137000fcc804e0408a8006c08005f303c9f080180800b297bc7e08008080160717d310800c5ca11800ac0800f7f0046208024aef1c80066051ffc0026080015b00c080828008000bf08006d3017e810048080ad53000f3080440862180016080af9f000534804e080575f00672080ae0809f430001d481aa0800d851ef690800202d194004c01abec0096080060d0adc88802c0807277006c50809c0800ceb00bed882f20800a6f051f3c80ec9f0f8c001e098120700002080280803d2d00fd50803e080010f080012512d325002202a1b0009e03d634004e0827e230001b8803c080b61b0094c080480800a67001d908012080461300454c81b0ce314c004c3f7d7c00181320e40024080038f0b039480183c7c5c0002,
  0x8cb18000049bfe68004e08028d90243e4802608032090050f0806c038be8000a3c5394000e2eaf38009468be60000c08002f5031398805a08018d900117c80843a208402ae0800757008ed084ec1501a8004e05c024000c0814e130011bc8046080078b020c888054086436d0000308044080061112ba588034080363b021a808030084a653000360800c9f5148006c08021d704f3b0801e0802eb700e85c800c06e3dc00180296f40060c6b25c0008028174005808010e75082b4805c138d6c00940803f7900407480329d19f8002aac1d34001091980c001a9c164000821927a400720804a3900058881d00a731af000008842c082ab8f0000a0800a08045bb003084802a227aa800980800c111b5d68802801a0880044080010f080017f00ebd1001c08001cf5a0ac880180393d800a40aaa40022808002f9005230801608409f900036c804e,
  0x7cbf90004e0806601001fd480420800c11008fd0807e080f1b70009e4826a080222b001c8083fe0800abd03bd04800608082b10031d880524c8fb4006c093336700003c8072081289b000498801808001850800269025f39005a08003b9006dd4800224f1d0002208000c10229148012080b2a90001f8801408002bd23812080420b3aac002e080026b080040f00d2c101040804f0900eff880280800335080044f00a099004a0804c0d004714802808edd09000054807a367a90009601c7b4001608005cf00cc1880120800f25005dfc8014501be4004e0800a75173e1080180802ecd007d208012080035f04c4b4807c0bd6cc000808012df001d3c82322b4af0066e081af03000f6480366187280006080017500bbe48016ba8cd00014be0a18001e025e9400100221ac011a08017b91c85b8804e080026b006ce4802409a4a3900000c801e501948000e082fcc00780800a6f16c1a4800c9d948c00280829740122,
  0x5c7300015e0198f400c408011a70666fc809808645bb00011c80d803e53400f60801169056870805408016e50069f882e6715d7c02520808b5700f7c88018270a08005a08015cd000a74800c094d7c002c01bd1c00583135fc00200801cf901181c80600801a6919fe74801e08004cd013c18807c080e58500012080442c4338002e08002f901fb9c804808674b300003c8020715424007008000a75f6b14800e08099c700089080ac0800d3d00c288803e26700404ae0828c0000e08016391f991c804008048310111cc800e653138009608002830d6dfc823a01c9b800840800b8d00ee60801205686c00460810763001710802008063e9000530804c019ed8008008138eb0000b880703a8888000c08019810044a0802008033c10015a0802e080215900f21c8012080014b01abe08054387888000225202c001e088689d000098801c2694000006080035f009e648042,
  0x62e8c001420dd9c0006080004f08000e304a24100041ae3f80036080247903acbc808c1ba474000a8fc160003e0715ac002a55e170002e0800161080017500b30500180800281168f8480080998cc003a08009c70330c0802451850800260804561001f0c8034a807ec001a080044968bcd080040802a1d00130880900800d2b00bb38804208046c700063c803608024df0011e88014261c50005a080828500d77481ba0802665001518870a08002ef07223c803a1103a0002a08030b900711c800c0800727005ed4803608001f7080028d02fbf90032081019f0002b480060bbce800640a59f0003c4d7ac8002c080552b0005c08028045810003808031390034008018076970002219b6b40014036eec006a412ef0006e12b834000c083be400180803bad0017ec8036080273509ad00801e0804135003b14802801eccc003e08013df003098804009f2e77000018803c,
  0x800259170d248006156a80002a05b92c002a082ba8100064880541c5f900002080092300fdac8030080035f014bdc80060801147000ec080100806c6501bc6080200806b890030e08114834ae8002a0800551002ddc800a084bbe30002d0801879872000443432b80318b519c8000a08005033065ac8050080f0e900065c80768baf28002008b8b5300006880f408001eb0130e0824e743edc010008005d105c03481340816e7100011c8034080008944bdac8108a9b4a400060fea7800140800bc3006550801c08006172e19288014072ef000460800f4300831c803c0990b4003c0803c29025e24801e14c868002a0800cf719b6fc8024071a0c00d202acd800fc08000df1705e0822e080002533831c805c08028c100e00c800c080061f092bac801e0803daf000c38801e08030ef003544809008011e7000d94801601bb7000081b626001801620200384080b069009a788052,
  0x9219c00301771a40014513b14006492fd9c006808024cd013f5480100800751006054801204f62000500805c29004000800c01d3a8000a080005908001390a6a05001408ff763000014805208005ad003108800808260170002a880300929680070080146f0046c8804e08014a106870c80360417f0001e081212b003d14815c08001610508d4802a080078d2e393880e6108dfc0208b13bac05341762440012080f8f9000900800808007130025d08040081103b00051080141266b8009a32e5fc000218000117b949080462e7214005c2ec75c00420b4f691000008803c080028d0cf3d0801ed45d5400167690f800ae431d0c001a08001b100d318803a0258e4000257d1e00046080cd49002f1c802a0e9880001e8409e4002608001f3080023305f8e900c0d1b888025e82c2bc055c0800b51041e7481a63a7888000a0800713181c5c800c,
  0x8009f56d570883480801f0d01351882dc256b00008c031228001c0800cc7031890801a080544900066480461c4d30002045e6b000a80800b15004ae080040800233135168805c08002ab0455e080f4b9ce0800540806e8900759080023d45040006080007f085c00801808008f5028fd0803620f144003c080076d01fef48018080d8e900010c814a21ce48000c0f827000406cc4500020080085103eb70803408045a3000d68801208858cd00003c805408000df080017f0e6ebd00b00800de5001004800aa552f800084d6158007e25d2dc0006112b50003433e2c8005c080024b0180508006080130d000e748168090e24d000014825224d0d000b48b6dd802da08bc6b3000084813a0800e35009da081180800fd10c243080180824ec5000300802a1000011d1fb74805049ac0c0024037ba400ac05439c003e0958f270000108004097c38001e08058df00237c8054,
  0x22e9c03b40ca3a40098080529300a984802208057b502c77880c2080655f01cd0c802e081cb23000a0881d60802db301f6cc81322792a800d0087e6bf00013880240223b0000e08044090529c4800c11d4b4010008502550000b480140800f29038af48036024cc8004208005cf002d14800c05417c00160801c2d001800808ac535d4004e1832100018080a7950017a080aa082925d0000bc803a0f1e18008a0800833018c5480aa08010a30106d08190d23390019e4ee1e4001408e3c3b00002c802808008bd003b04809e2d6160032208004cf1b689482600801169029624801208000a30f9da88018080144d00ab88801e7308a40028080f6670023f480124aec3800481691e8004a08000890522dc800c0800af107f33c80460807633000ff0801403932800403b21280092080321700a4ec801804837400783df654000a080023b0811b080720801ebb000dec8072,
  0x80015b0800511026171005808044ad002c40805c0802113082648813608000bf10ee34818c08014d5004f74834a08029ab006610800c055288000a08013f923df3c8006080a55300052880140804e2b020e9080400800aab094770800e2f7fbc000408000b3022be48012571818000c080031350d51080140800aed00d898807002abb8005408001bb008580800e080067900a39c802803cda400503a860404a4a115e4017a0800d21001aa880c00804d29003ae8800468ae10001e2a1974009008052450005f48038080128f032494804002de9400060800cf1155da880e408001a50d3cb080060800233531654803c0bdc84002c0801777003784813202651000105a16b000420800b0300189c804a441688003a6f5484000c080092b31308c80180806ee900024c802a080ab07000348800e080059303251c8042080538f000398801c08026830677d0801808036af00900080b4080023b1b7f68801e2c64fc000c,
  0x1a784008408010690914ac800608007bb055e48800c0804be5014640805c0a1e72500000880ac080307102e2f081980810b8b00018080563815b40018653a8c00644c632c004e0818f2f0003c0800216cbd4005a0800bfb053b18801c0800265a02b70803003b490003c0800683022158800634f62c0018080f91d000ef48024081d701000a5c8006080810d000438801e1000043b74d6480620800a63118288802a08024790092cc81900899aeb00003c810408001c108001e701b38d00dc07434c006e08044ab00fa7880220adcac00180e9a240132080002950e200806c43b3d8031408000bf080013909fb01017a04082c006408dca4d00002480323637a0001e04375400160bc95800983f96c8002a10239400244312b4002ac7ce98009c080001f3618a081f041a9c00090080a6d50030608096080cbc30007a48018085b59d000234800c0800bc301583480ec08031db01106c8072,
  0x8000e504161c80ce027418033a0800517006edc80a80800bfb0019a4817c21c044009c046d2c0076127b78012e0c2d7ad000004802e080eac700456080180623d0003808028db007300800c0800851179218809c07def0001653fc64002073ceac006c08002b382e1648054041e0c001c080032b3ea90c803002a684002a081690f000108803216296400340800abd00ec64808603c70000ae0a72b40078080093503b104848608001d3021f9880180ed11802b81814d800040800035045000803c080d09900049880060800ce51e7d64806e061c600054080a9df000178801008004190353b8801220fd6c002aa07760002c085798001041b0680020037298005a2222740010080224f0920c480540809a1b00cdd480a227acf8003c7387b0001e053cf4000608012bf020418800c08003e554e490800207d7f40010,
  0x800199080037103d4c500140802ccf0a3114805a087f54100004080360800a67001ccc80300314fc005403c9940024080063d09dae480941214c4024e2dac40002e758a2400e0071bcc00d61bbd48006c692ee0003208002c52f8ec480160803a79001290808408016f90036a88026081929d0024dc800c083119f000944806a080001f0753f08086997e2c0028039024002408003f5009dbc808c080037305a49c8084080120d1f55ec808e0f1bf001700a35b000c408003f108b8d8801a080850d0013ac80280957b401fa080004f0464b0829402d89800180800c3159f6a8802e08127fd00030c801e08002871896608084187ff800300805077017a4880a201aba4001a66e9c000ea08109d5000c348244080109d0059ac801e033a38003080ad680026080c895002f148016082602d000ff0801e08f91c00080808e15000d64800c0800d037bcd3480184e3ed400f4,
  0x81acad0000b8800a04a12400ec13df8400c4080060702bb24805a43b0c00002028cf4007e08f597100004080401f9440003e080210d0025cc80720a80e000284170f001b8ac26e00064080006708001f71a99590050080730d009608824a08002f9021c6c82ea08006a146d75080640816c63000168811c01a4d0003a0b5f5c006e080568f016900804220f6a4002a22233800040acce000261ddb24001c0800b8d04455c800e4f6d80004008011d7001500805a109a4c003e2032d00066d09b2c001c17e314000c2465c4002a2ddda000b489b938008c080be5b00026080fa029a0c0168055bfc01aa99d6f802a0cd0e4801ce08048e501bfcc8006080025f03dfe0800e083db4100014c8024434c0c001c21c96c0002080076d0931c0801803005000240801a2100921880940803577002a6081c2,
  0x80ce65000e34806e7d04400016085bfc00143aef5c005e0802aeb008850803c1b8478002a080fe05000474803e080118d006808804208c7040004080e5cf0001ec80320804c3301bd4881fc0800137251e80820a08028db00383481a00738c4002e081f9bd000210800813dec000240800551015c3880844099d000d60803cdf0003cc8056080151f0010b881020835b270000748022080366b0026d08012669d740032080101f01ed488096080551b030854813e01eb2000820792cc002a08001cd07249880489ca368000201c7540072080033702489081da097ffa500001c8028236c4c0012047568000c08011d125f1d080480801a6b001b00801a08006830965b4850e08002930ceb5080240b29f800ea08008e10018fc8056332098001c0800617008910801a1061bc00a8084f7a500004c806a10e22800a471a2b000580315600002080044901153480ba,
  0xb41f0001e029e24002a080052901cfc080041570f800180801163004a28800278bf2c001e0800aa987c008801c051870006e08093dd00112480902e58d40106080862f00a96883960243fc04e808016d3002df4802208000ef5d04388032080a82b00091c80060800bb7003a58803cb804e0000a081dad100017480ba08000ad2784a8807e029ff4000827604c00040803f3d000e1c80380627c4000a080014bd44840803808017ff0268d0800a11004c0018080fbc5000fe4800e1dff30008a078d34003a080088300fa3880e001bf38006c2319500090188ed0001e080246b03efd4801e080082308b648801c0802335041d00800c0801ce1000b5880620804f75000b248078086c4a90000ec8154080927d00e37c86021306780058080044f00406880142fb450001604d88c006e080148d1dce28807221b804000a08005ad08005c9004d7100800803d7b0039b0800a,
  0x80247f00201c801e27ffd800080bb8980072080e44900064c802e3a1ce8008405fcd00080080efe90019d080660800ab50909348084478ea400c432361c049e158268003230ac6402ec100004708000ad040ecd003c02ba64006841ec9c00061d7ae80018080042d087f0880480801c0903c6288088071ef8005a744ec400505877bc002808001cd00891c803eb801a80010080011b080035b00feb9000685af4c00120912e91000018803208425f50000a4802408597530002ec805408131390027648006032ee800480801da7002968808e0322ec00660805171000f30800808022e1005ce08532042f84001a67e958004008015371b7fc88032d92b9c017803893402840858ec009424543c00080d52e4004046b0e4000608160970004f8801a08009070066dc8010080152b04610480120802c690016b0803c0803275000c188014,
  0x226f1401b00811e9900057c816e062c400014b9f76800400a77780002080015b0397cc802808075970015fc801408002510ee77480a00800137080017509993d04ce080062b00dbc08042034b84000c080080f059a8480920822d0f000080800608039cd05a194807c082ef7f000054801e08003290138c08020080018d044200800408008ad00955880921c1524006c080099b005eac8006096c3f900001080429745dc003c08104c0022130710006208116f30010948034080223100123c81020800133037f80810425382801ae03594c019a0800827acad9880acb389b0049a08091d900910c802a0801763001da8805a20b3b4004e08018c7002888807608000715177dc802a08002ef01afe8801a0800b7b0a0d54802a080092b0a3b10802802d1e0000208003473854ec8024238f4c000408019970041f4802aa4b9f8001208358c004264e210000208c3fc004e66c7d00016,
  0x800a21358cbc8042080da5f0010b0800e02e1a40048078334005484c5fc001cbd74f40002087730f0000e0802208013f900603c800e082c03900008080a008259bb00024083ea08192af0018fc83d20ab0d80078a54968001a24d6fc001e0645f80072069bec00300805873000ab4800c08016eb01c54c813c08003351c64c4800602b96800184636080050019808009c083d0750000808006080833f001d9c800a08001cda2ada0800e08004e10d4354806415027c000e0835a490001a0807008032cf03c780820003128001aa0802ab905dde481602f0b5c02de080048b09e690812603eac4003c080021d340334808408000bf080016f0172dd0076b00988000c0ced60001808043cf04b45080365dcb9400780370d4003c08000e52fef14800c080007107f74c800e023dc8001c08000130fd3b080620800abd162574801c08018b3152cf480c23a7990003a,
  0x65a55c02da17b72800d8080052900d36880447e90200162075b5401de4286a0012e05f0d4001c86b80c000208005b3a8d14880100817aeb0000a8802c6704b0007822e9a000428a21340006080332f0006708072399d54002e098370006c080201d0190f8807e04a6c4001e08000b3041340801e08216af0001448002080021d0800293049701005474d6080024045dd0001e080016742fcd48012453d90002201e5ac00060800d21003360802408018d9004d88801a08006d32b5854810c0802f2709bdb481440801a2f0055a4851208039830019a082b6080159b0656c480b068a8e4002208100150006f0801e63fb04003208198190011f08018ad3ec00006086103d0000d48004080189d0127ec808c0c2774002406c7ac003a08016bd000a38804489e8100054109778002e08049df00074480140808293000884804e08001bb028b28800a,
  0x5c80440036080076d00352880420a082ef00000c807a0803c01000fa0823a08001c908006b900d87d00820800709002c88804e081ecf700024c802004e764005e0805db90124b080563de85c001825ae0c00a81a7064001008013911042ec800e08051790008f8800a0803c1700ecdc800608003f515edd880320cb39fb0000048112149280008409a518010e0ed4bc033c08005650171fc805008003ad016d5c80062d49d8007e9d516c006a0815f2b00025880a8080416b001a28832a85464c0032080edf700016080180820ec9000070803c0dc56800480351e800600dcac8000c149450001616d7b40008a5d61c00063cd3e80022087baf10000e4802013357400245252ec001802d10c006a08009495fb9c8800e0723d4009a08015490425e880b608016e51453ac80226e8a58001856fda80092c2cb3400100805da300c9cc811c,
  0x84df51000094816c0800c0b3d94f48102ba637801c20802027000ec4807a08000c5080035906ea4100480802f1100f6b080ee08101f500582c806602017800ea0800a8b2a0da481da2f83800062080546d01af2c804e08004192013a0802a39dfb4005a91ed580130080142f2a010880084a570800e4288020007c0e64a8009e081eb7d001924807e080682d00251081540a0d88011a08029a70005dc80148d5dec0016080095500df80805a080015d02145c804205ac4800180800d1f001d588014080003d07e7f080ba0838cd700004c80dc2428d402480ebed4011a08002a51fe200805a080227300113c8024019dfc01d8080146f011c048014081a2bd0001ac8034a3b4bc00d80800c2500c60c80684fa924003a05ad5000300800313052ad0804e127a4c002c1809c400dc080010d04f2fc821e3eb4c800540801cf30320208106021d2c0036080722f0194e88072,
  0x474c400465f05680006197f04005a08014e70036a880320806f8f00020c800a08042cb0003608036080298300222c80680800e6b002af480780801c09005e6c80a00804dd700c204807408010a51efaac822002bc2c019808018df00819c80720800dcd0237d880080805323007928801c0800fa70bb8f080660b640c006008011f5003f6c821802ebdc002e080107b0035e880080582b8004224b554025664bc78018e04ce6400120deae800341de110005c09ebc0500000880340803c970141f0805035d5f0033c083ec53000188800608074b70046e4804c0800acf659de4807208007515d8fd0801e096b23900000c8060095eec001e0bed28001808001a51a929880240aa940000e0db4e4004c10538400061ee88000182065b0003808000292292a080820800035075bac80080c478f300000480d208002650063e880062740cc004c082b5400f8,
  0x851aa0001639ae54009611d9d8005c0800bcf003d10803a081b2ed000744801408006fb00a92480960810073000578804602e734010e0800359056d60806808074e100367084e6b4ab1c00061ba5c800060459d4001e08075b50027b0802824b7600012080cbdd000894803c01d33400060803cf10027788060054498000e0c5cfc002e0800cbb002940801e03e9f40090090f77d000024809c01dcf401520270f800c00438c800580364380002080e42b0021ac8094080ce47000d2c812608004a3a169a08062080156516aa9480820802627076548801214126401580800cb919a894801002fa3c000c080051708006ad0031ed001e080f773000690807a1ef75400b208004e164a2f881b0081054300262880d408011451288d0821c02277801b418ef7000260f84ac00160800137063a3880623054f4013208080ff00bed0810817ae20001e,
  0x7eb5c8009c08002510800679006c01003201dc9c0078055054000a0801c090a834880020270c4001885643c02bc715254008a02eea80024251af0005008000b3065bf0808872726000240822625000168802c08c7ec700004080180c793000e80837b550003c081800800c0b0906c0804a0800eed031a8c800a11d5b8005c080a8050003208054034fd80040029a48007a080882100698c82147de6bc009e0800859157520801808002c500b7508064089b13d00004880440acde0013808033b9000fb0819834a0c0002808001a5821a3081ac080021d5f5438801c99d560001408007551a4fb8804032440800300803ee7011b9880f008005cf0063d88068080089f003088801c080036d1ac31080e4080010738c598802008003d70040e88124528420015808042f100817080ba0813c010006ec81ae04ab2000246ae0780012039f84000608030ef0006a880a4,
  0x3617a400ca4cbb4000a40802f0b07a07880d2021814006a019f8000ba081aac50001a480fe0800f5b0016108154080649f0034c880864edc5400420800bcb5aa1f880d6080230913638c80ae0800d850fb7f080e60818b2900034c80240801a2300118c802808013ff00267c803e08006490034d080c003d190004620d2dc04680800a810870b48018080122b07a2bc80500800b1525e2cc8004866a84000608d74f700003080380da5c0000447e4e8006208032d1000db48034080430700b30481583fa58c00660803bb706739080d6080e4550025ec8032269b0000068a77bc01da0800d8b010240810c080bd1d0003a8802a3964d4005643a738007017b3c8000c08001df0b25908042061b84020608011ab002920830601b6dc00300805dd3004eac8064080041905175c800c2a6ec40024217a34005a09f2a1f000018801e08008831d0e14805408211c70002c4801e,
  0x80314b0019dc801c08005950673ec80020800b93016fa8808a080392f028c9c808e23d6d800e00805e0d00105881000801ee3002d7880c2034624012a084c421000030803024ccf0004e08001d3272db48096080363b0387a8820a08a336f0000b480440a397c0096049cc00006080e9e700025480a00800151032a5481ee021dd800fc080906d00046080660800dd518c3dc804c3f6f54001e080bf930037808036080d1990004bc80020550700004146028000e0c1c7c003c08001af043d2c808208002ab08004070064b10014080300d0006088096082ffbf0004ac803a25e6a8007a084be69000274802e0800065080011b2e98a90020091175100002880360800edb19e83c813c061cec012c082841d0000b4817619e0d0006414f778001808006b91fb1f8804a08039bb0308748136080108704cd58802608021af01267480d208003ad0389c880b80802e570011b88018080a5770090a8801e0807ca300072c801e08018b900c390800e,
  0x34584001403a88c00781eb5940130075dec007e25a1f0001408075e5007228802e0802ae30b3994846808025010416dc80fc08032c9002ebc838408001d3080044f0126fd002627feb0001c08000a30d3608801210da84002a080da15006900800e0e6ecc001e08016751d4e38804e346aa40058080020900c9cc80020991e8001209e174000c0800a39684dac804e080e8e500028080844de318001c08000b501e3c0802608806f300001c80960847d37000068803415cde000540803865010e48801a08e9509000014800c080b1a90002d4800c08025ab000e5480180804d8d000af480ae08001cf016388803a082aaaf000924814c2b4e9401500800fd303904c828e26ea0000640790f8005c42f0800054024db8005e081a54300060c804896b1840092094829d00002880760800043069fe480f259954800de560c6c0160c7a694001802064c005c,
  0x800a970095f0809c0f3bf8001e0801795014c2c807c080477d017a3c80020ae740000a08063eb0008ac804a080016f02e0888058080215b001218801a0800d4f001ec4800a08000950184e080541d01d800c60807d5300713481343618140010db6894001208003e5423540801a080013d0118ac800a1300c8003608007c3008d0c801e0802add0274b080e4081045d0035e880cc066870049a02275c00300800cbb026174800c0398ec0048080344500073480908d1acc01260801ec1000f6880ee08002ef4bc7ec8014564d84003c12c244001808001f394db4c806096a1cc000a079248004e08fa84f000024814a06ca380014030530000a1b7764000c080c8d500012c80c287d0400004080b7290018488020086e480030080071f34ac788016080648500cabc801403e29c00e83b92d4000c082d8e9000264805428f38c002c080028d05393c804c,
  0x86ed49000158804208004c701811c80040804ec100170480783642cc001e080008b14f430817c080033d1dade8811abd392c001e0814b870000c880780788480004093c3000562da03c00d253d2200168057530019e081b08b0006bc82980800d3f009b7c801e08048e500031880680803599037a38803a0804e9b0003848014019a1400181dfffc009608003d70044e0801c2e4bc80012802adc0002080036d00c980802e080023308003a900933d003208014b70923c0805e0a032c00a8080001d08002a52112cd005a037500001808012b90045f080789202e00054080197900df0881f40821bff000350804601e53400021e67c000c02c62c0004c064548003c0801d7b00b37082ae493b0403e4080028300d73c804608002ab0061808002080148d061f3c80b2080036d2b2f78803e1284c400120804e170022888040100002fb1a57880120803637000954806c083f6850001a48026,
  0x41094004a207d4001c204407402a6080247f027fb08502d231a4001a44010800960894ec0046083c1c9000480800601e5c4001806d1f4003e08000490c9fb880160800aed0019ec80420800e6b093138801408020ab000bb0802a0bbe7c000c053ecc003401e78c0032080051b0067a880281ace3800120801f75015fb4800608003e54ac2f880720824157000444803002afe4003c08002bdcd8da4807a375b080016ac5dec003c0800209d491cc803805b70c0034080014b836eec80620800a611590288066080b1b90006bc81840800d1f62334c854021c08401020697b0000608095e90003cc802c08287470005cc802a3a4df8003c27554000b40af5361000008816c0800f43015480805c0800a390024b8800408003596ff3c0800e12381400460804511004a2880660800137080020b00f6cd0014080082115b864800a30bd30003c1651980008,
  0x8018e518bc8c80d608030e50014588030533478000808070f90002d88010108228002410000176d7f40800808013df00b17080422aac0c02160801ab9013a00810e0ec984008408000a7049fac807c08003b3013cbc802402f094002a567e28003008097d30005288072047544003c08fe1a3000024804209a8a8001e08015c1050b2c8018080864d000324808c0246f400466056e8049a41b0ac00102cd624000208220df0000a08028080003520af3080300805b190005708038080448f01898080360803c53001f9480ae03048800420818bad00009483180800047080016f1a8c05005404480c00581219ec0080080094d005d34800a0800e352d16f8802c08082d50038c080b211e794002001c3b4006a0591780012d3ca4c000c080df130036248002080d4150011188012080074518d7ec80280800d810183e48030080062f33000c809c080116f013c148036085bf0001e,
  0x638434001c21b064001e346fe0002a45ec04005a01d5f8002408004ff32e650800e03647c00400974b1d00000c80b40800c73396e648084100007f185484805409c212100000c804aa2cc0800fc0aa7d001186820e0000e230a2c005a08007c900ad508096818a1400580840e710004a48006a311d8003cd24950005602b4b400a608033b9018c18802c35bc6002da3095c4004e08003cb004ad0806c0a49e800020800dbd007b4c803a0e0c40008008140350007408046235194000e3fa3e8001c08248770001e08018080048100df5081d4080036d3ca1e880260804d5900215c806608c63000245781c8007e132fc403a208007cf019b2880240d7e6000220800251011c04800ea3ae40007008001bb2455e08044191ff8000c15fa4000180801a05019e7080100800e17002a30803c0800509017ef880da,
  0x22d85400361481a8006a08054df0071f487c208039ef00486080d2082eb4000e0804955020ce0805e03ea24002a08001cd08003c703a5f10036080003b08002b304bded003e0800cfb004df88018080015101c988805a03dbf40012151f60001208038a700148c8078080629f008944802a0916ae5000038801c0ac44000020c5baef000004801c154c44004a0c3d100012032fbc002e080015b0bc9708020428bf000729413ec00240c8ce400180806c190141d4804e0800b57a25d9880100800e4b00496880380805683000718803c080184d0b8fd080760813aad00096c80ec080cfb300147481800819b350004e481320811a790000e8865408000e308001df0284e1006014e6600006026b2400160809881000a08801e0800095080010f03c3b50048080044508718c8050558e9c000403adac001e08002e7afd988801e080eadf003dbc80240adae4001a08c500002208037f703254480060800265016710800e,
  0x8008ad0037c080ca070ee400d20800d79001e48803c080095f4bb850851855646000340800095080031d0d216900200804283001678804e08008f5005474800469a854006e07fb38004c08005b3026520829c0800e3b0b6818805a080636d0083ec80dc0399e4000e4b2aa000100447c000181b3ab0001a08d43f900004c8022081c7c9000108801a02b3fc00100801b5507a67c80080d992400a211791001140800a67001b088052849ec4007a08324f50002f081000802eb7075b7080f2080189d056c9c801e02ad3005ec9cc828002c080bfe10012a0803a0801a232254d4815e18ab500012080130d00451c8010bd276c001208035dd0005888024192180004808014d50011d0800c08018e50030d8801a034c040016080349d0206e88090080094f0464288038c3ee48000451a020002c618d78002a097b95d00001480180801b8300094480120800287301be0807e,
  0x863ecb00004881fa2a38fc0154080010f080044f016045001e204ae0005c081771100168880de0808a0b00566c802e0800ae5002670800c0801dc5001c3880927d86f40040ab060c003c01ab2c00a808002a501ffa48246080008b08000b50c88810014086848f0000888042022c9c003c2146c40042057448001808084f7005548803c08002f52381f0804208000b508000c10a7b9500060800b7b3c96a0800408020290aa3288062083db590000d483ea47110001c00800449127f80803c0320b8003067ccf8001802e368000e0804efb003424802805f124008c08012c11a5d5481e40801b370026c481ac08001eb051f04804e0805471001618802a049dcc002208018b305f6a0800e1d2ec40046c3ed1800ae54894c000608582c700003080a408020c300153880340449a00074291008011a0221cc00120800bcf004ba080460800a85957c0c803606be38002c10e6b00108,
  0x1c37b8001408072250013c080102b332000740807ba9009628801e093cc4005202dc78024e56f8940042302c48002a082f62300015480182bfc9c0022031c5001da970b0c015201a248010c0801e89143400809208008bf01c51c80cc2330b40022080035500c90080020823b3f00067480d0080014b080046901440d002a08025010096d8801e0800071049314804ab76e78001617532c002c2c959c00a8083b0cb00032c8076080123100151880262915540048029cfc011808019ab011c4c804e374a3001d096fcb000f00a1ed0007002b1d00120080b0cb0012f081ca08000b59a072c832470bd24001e082242d000188804608056390108cc803008040bd0091ec807e080312d00e2508014081a2c10009e88004080cd3d001b00800212462400180801619055cc48004025dc4007e080916700103880143fc020004c091786b0000488168,
  0x803167014f4c800608016eb02e0b0802c080075503a7a880d20808777000274803a080005929d60080f0080194500096085ca04b144006c08000ef0258b480c80ed4f4002a08198410004d0802a08004490120a4800608032e900073080120ee45c002e039810005408028ed08aeb880ce16e9c4000a08003371289888074080b0e9000370804004101000682817e0001008002a50095408006080010d675e1c8062a423f0002808003df8fa7e0807e4ee2a4000801da8c001e08020ed0076a8802408001b73d2190806a0808a4f002124801a331288003c40fc90006602db8402dc081400900022c82860806803005280802adaf10c00300800209021c3c800808b8eef000074802a0800481237878802804cf680054080d4f9002f70801e08e4bb900002480540800b5d00441c805c019fb4002a10948000460831a0f00006c802608003550165f880640800a57013ce0833808002b315f5f08004,
  0xbc2bc001208bfc050000188006080092f0114fc801a0927080010025b4800b40801f7b00627080e60ced4c021a210c30003c081b4750004c8867e08009a3016b0c801209ae66700001880022ca1b4003408252cb00059480446d23c4003c092602f000014800c08001eb01dda480840801da500b23c801c3310ec00440800a31004894804e32c9f000a682578c004a2659f0005e0858b4004e0800107762708800c0813bb30000c0806e132764002a08001cf127c7080220804ce700cd2c808cb6d84400acc41ae401ce0823fc500024082b219ac0403fea593a00006098c929000014800a080819d000b408008ccba70000a0801fe70b553c803e2b5f20004008586e5000120803c5761f800740a49c00004179fb80026080011508004630271f50048184d84008a0801d350034b8807608003770067d48032cb8b5800721dd0ac010c,
  0x8011c5015cb0801c08007d300241880aa52ab340034080018d00ddc4801e223a400026022394003a0805f09000900800e0806b87011c54801e08001cd080026500c9e9000a02804400aa0800ce51568c08070be9e60004e08005ad002c0480a80cf684003c226e9c022a5c10f80040080102128a5f885d80800269005d88806a43400400320800d2b0332c080640800043094ae8803008000bf0800295014569003c9823e0005a083d237000204804a39c988001c0f7da000d208001998ad464804e0800089035a6080200805b01025120800c0808b09003238808259f4b400123dc0200020080049312eea080600a282000463d1ebc000609d72800bc8b0310002e080001f7e1e84801a080d0cd0003408030080291100cc20804c081b1c90018188002080599902380c805a080319f028730808a83cb5400100805b2b00033c80962edaf0003808001e7059240801e0833ca30000648004,
  0x4ba168005a0a8c6400dc080010f05f9c48078080009d63b9c4802c14f95c0010080045500ae9c800e03bf180010286158009654ad1c000e080b393002fc080104e3ea0002c080061f01dbe880366f7f3c000c08005e705bc0c803c0800d1f003e44800c19d81c001c0800829005b2c800c08070270003e4809e08000a308000ad9cf42900d008001af00da28807a08001070392ec803607bc08002208098c30002048056080010d010b68802e081023d00111c8018435e1c0086080052701f8e0800608013f90aa78c80760801c19165798802a16ca340126080033b02be48801e033f240066080004708000c747388101680817a370020d0802601a9fc002aa45e7000ca08a664300006c815c08004433bb5b482603fdf9c038e01b018007401eb000046019eb4008c0800eb90016f4809a0cc5580032080187700190480420800e5d0406c080720801727007ff48004ad1fe40032,
  0x5bb7c001e080b6e3000260806a06a71c00120802d4d0148c8801415f1c0002ed2af5c00240811f7d0005f480561ec170005a08020b9001a54842c08007e1002d34823a3995f0000608000ef162fac807e080049354a178805221d25400320800e75002f20806408024bb01075880140803d750015108070080112d046590805602d2e400e4080eb070003dc8078345a24004212f6b8007e0800a990378ac8012080048b008f08802208000a3023274806608005cb5aedd880180803aeb00e5f88006081596700072c803c08010691f99a48012080062f0e36a08006080015bc55854807e0900e7f00001880120800c31053fc4801a08008e901f6c08016618294003659ec38004a02f7d4002e080ae6b0008b880cc8456a0006608006c502268c80360ad20800545f574001140803af3000c188272ccb4c403e208000a70c579080080dbca000060800a930018dc805208004c71d2770808c,
  0x800b8d0190b0806e08016cf0012c4802e1800a800120811449000a74801408002875d3d1c80100803cdf0011ac806809d27c021409300c0008873a04001c080149f0def6c800e72afd000100800c070a3c50801204a7fc008c0200b400340431ac0014080122903979c812a08000950256b082726032e401f0a5387c0008080909d00f9048036025cd000100801763001d708014080020b00e7e880600808617002bd8806008013d5032618801248b374000a08007c91577708038080010705d920804c08000e59392e8821217fb4c012408009a9002a3c816a0801c130076588046080797300b76c8030121b54000c04740c00b00800a390018ec80820800b993eb020804e61bce40014199804006608000e32e2d9080460800209010be4801828c074008c0377d40054082758f000ed481d801dc0400900800b2300825c816e08b79eb00007880020827e090000948024,
  0x800b89003368800c10fcd0002e0811a550010d4803896cebc008a0814f810019d0813e1a552c0082080007f05271080189c84600050080152b04138081201a33c000460d7f7c010a08002bd05bd20809a8c3f1c001e08008510406b0819808005812643008404080332f0041088054080752500b9308010080cfcd0007508036080e8e100084c80020307c000100800cc700762080124c2114001499989c006a080017b02a780803202f7dc014e27708000ae080006d0cdbe4809e0806a93005c08809a0807b4f00d014800e0800a9f0057e88036b0654c002407ccac009ab915d00002080008901e70c8046d757a0000e080c6cd007054804608062830069a880e05756a801d80812faf001e18826c08029650b73b08268080002f0f546080bc08012230106e88016080019102880c806601a0d0003e50f41c003c71ebdc007c5e07dc001e06d0f8003c,
  0x28538005408006c501f2e0800a09678c005a74a8b8000e08006df006c1c81748fd44c001c482f94000608002f55ebf90803e6c32fc00221a76f0000808002414aac80810e04b764033c0801073018ed4823a01ce5800ee0567cc01320801807000f48802c08a0b5500002080040800bb72e8b58806e08047bf001da480100800c0b0f2cf480a235ad680012086098900005480200800eb731da1c80160d1fb800440808acd000280803401b0d8004e08003a1021bc481620f1ff80026080071300890c801e0802ea50114d08016bfa5ac001202ad2000980800409007ab080460884b410000cc82ca09009003ba08004cf00ba0c8026082f01b00005080183f8e600058080804700f9908078080085f0e580080a808080e7017430801e0800049096c6c800e08271570001d880300bfea8009c080458f00e8c0802e0854340014080d96d0004f480180b135c00a2,
  0x80059f00e08080aca710a8002608031c300263c8024093c1c0070081108100102c8068080119b0177a4802e08000b50a291880ea1d6cac001e080015d89fdd882d81890280010082e37f00010880a208001d30191f480bc080037700d6e48202d25388003c08002cf106110806628f8b400f608000952e9398800244962c00461295e8005c204fd00010d1ea70002c0f3ff800883d19b8001423a140004e0800fef0d9de4802ea02bb8004e080112d00a5548044080047fb6ea54806608001e7072bf8801e4d4b14005805510400440812e69001544842a081520b002af082c6080a0d900493c8118080017b00a8cc81fa0546a0002808002a5615b70800c080091d0147788026026f0c003a0805fa1011298800c0800043080038b13362100200800d01002ae080100a224000420dc194002c081adc10006748066024a18002808001c90133f8803208003e501e6f480ae,
  0x8169ff00011480021ad8c8002801b40801aa08013f902ef2c80bc080867d0035148016080003b1ab800803207b64c0072080090500aa988040080021d03c018819a08004fd0069bc80365493f800344db9b000320845c2300005c804208001070800557031589004003f3d8003c0811bd50028b08026080075501726c8016196f38005402bbf0003e08013eb00501480e4080b10700036480a6081e637000360806208085d5000854804608005fb276030803e479e8400060402b8008208202930001a4821e0811b63002ac880dc92d270009802812005680617d0000c0809e2d000348804408025b107573080100800577056b508018057a20002408f2980006090f9c00081d846c00484b98bc001808151e5000994803a16fe48001a035f9c003c88a984002e0216c0004a1bd84c001806ffc4007e080006d087580809c78abf800e4,
  0x80010d016a00800408075bb0012188018bdf0a8005c080dabd00011080060807e610001f4807c0801391009b1c804202abe803c208000596540a481decf9b58005a4c9e24035a040260001a080062f0085e48036156f40008804e9900068087b157000020802468c93800300a8d419000008800c08001cd14a9e08082080144d29975480360809cd90007b080140802419000cb88024159d4000100800083185a608002087f3d9000034801c0843aff00003c8078b1867c0014701d04004602f1c00098443a50015a3e408402d208002330800259065ab9007c0801bc50e064080420800035080026906f1bd0032080012508001390411690018080067f023318806445e2e0003012a500008001f400007295fc6c0196289470008c08002a508003fb016149021408006cd06b8b08012080141b08927480260800071033bc080f01a33e00070019c8000120204fc00180860fcb0001d480f0,
  0x1c179000020801c1300cd0c80122a8938002a025ed4003a0800dc7049980800236107c006a0b3328003835841800220950fc100000c800e08abd690000588028019ab800140803f3b02306080240b1d6dd00000880220807b3b00642c802a08224a100048080f00800f2500a3e08036080a3e700b45480c06f23f401880e209c002e0800bf50021d8800608005c9006f0c8032032fa8006a08043eb02d564800c080016704a46c8032028f880088080055d8cf95881b8080144501910881c603f9fc012231fa080276080154918e2fc80a8801fec000a1e72d8005c0802ab904d2d0801c966108006231942400340800b152c3364800e080002f080045d0c6b51001e02ef9c005e032d780020721b68003a0814515002484802c080078b002fb480160801acf000a80801208005db008904805c08005930fb74c801008007610491c480680a2f140046ad4f780014,
  0x2a594004a5afb7801aa01e104003c14f7940022446208004245252c0008080399b0003f4806a0800a213fa35080a8081d2430015c080c60bb5e4004a08026c300086082700802fdb0004c0800c375488031e5b314400180802b3d05345c802e08d120009607125c0006080bb4b0003a8802401a5e000140800dd5009f8880223853440042100001d389af08012080159b01155c801402a9440028022644000c0209f4000c08017e11bbcac802408008db0360cc8150a43f04007204f06800ec01de0000360c334e30000048046080013701c5d880980edf58001208003b907cc1c82aa080375d0196e08048080628d000270803c081d1310000d8801a080195106eecc809a154a10004e080015102978480028677d0001c02ce98003c17c46000680264b00198080023bad4ce08132080198114d1dc82d41d5f140012,
  0x80059f15681c8060129684003c080ebfd003ffc802c492bd400a816155401660800233006b5880bc01d7d003d808013d9000d0082440fffd8003205f354004608066970002b8808a13e87c00cc0800515016734804e08021c10f7ec080420891b4001e020b8000020d40bc005a0800aed001c4880780a53e8002808003770245b88008272c78000c080df69002260803008182ed0011008036080188500889c800c042c4c0024080010701afa4800a08016930023a08036088e3f90000548006082ebf100052880143b7b8003ba09091d700001c81080800e87001d54853e6e4d80003c6758b8001e080175d02cb148018c5a18c007205b188000608025f900450c801a0812afd004178801808014bd038738801c080089f0028b0806208004a3009e0c801c08006411a535c8036118218000886fb780004084b2cf000090802c080ff850029d88066080614b00959c8028,
  0x5832480026d3e28c008408006410024f480a802746c019204dd5001a80800ffb021ae0804e6f3b1c003221e5a00016080358104407c804a0802ae3001ee0802e0800eb900ea6c80120801faf000a2080ce08046c90211ac8022080064d01b9c080d8080c623001ad081a0080645d0005b08364d5ab1800060803dc00241c57d400625cde300006080220f001894803606d4f800640813b3d000210807402ddb8002202571c001202e860000808000250800061061271002ed741ec005a2481c00018210810003808008ad1ccca0818c0800b9902ffa884a808076b7001de880124fba8c000244551000340868edf0000a8806c08008dd041a90800219638400b4080003508002ef258db500dc097951f00000c801239cd3800260801da7039a1c80161629f00062539c24000c0807b9b0001e480280a31ac00120801981125ac08002103a840034,
  0x8002bd021e48807208202af00077c8066849b080082087ea7b00012c80300802be701fe548032082d349000250804808036e300d2a0803008002a14155408222121e4c0030081df1b0002fc80640811a3d00053480561de3a8037076c5d8003e0805d79001144801e0806c5f0019f08040087a8970001508042080d5c70042cc8012080041b0d20a880aa08003cb018c1c800c0802add00701c801c08002f901c71c802c080037113fd248328080017f00f3fc803e01f0a000343e7198000608007b5779bec801402d6a4000408015c100110480240800c61028bcc80508628c4005a91d7a0001c056b68005a08004bd02e224802a0803d3703606080320806d27000794800436f57c002c03ccf4006a01aef8007820d3d8000e051c7c00a01b153c002008006a100521c80720800305065ae881aa080308508cbcc814803fc840024039a140074d8b4a4003c080046900620c800a,
  0x81cc490013188436080094f938c4c8024080112d03e13c80380800071080016714ddfd00a811bf1c0006080015b08002b300bc39000a0804c0f00789c8018080189d0091a480141d119c008808002ab422acc802a0804c01000348801e025134003c08226df00029480500f4c7c008e08058f10064f880027e8b9c0004083c2110004d48050080057700fa6c806a08035bd00088880fe80a574030408002dd44b9d480b60800a9f02fc48803a0804a6b03e01c805a082140002c08023dd000ab8806c29bd30001c08003d1008e0880121c92e401be080031308004a3011c6901780800cb3004998817c0801645001450801e0810b9b000c94801e08015cd000de88016081422700015c804214b548009008b3b27000048806ca2369000260800aed002e948042c66ca0007c6b8d28002c080015b080022d08ae5100061894540028080300d000c548132c66090018083163001a40e8578002408099f1000540800608000a701692c8086,
  0x805cd700131480d4cbd79400d60812fe5003738806eacc7fc0174080009d080038b021a0d03ea080f1a5005990801e030e0c001c1daeac00c029f19c002a6150d800420800d3f00585c803c0ea024002a080228701ec488002919ce4000a0800e210017a0802c09e767b00000880341000013080009d1deb61003028f0800006628cec001e080090700766880607fa8c80014053e3001620b414c019e173cb0004817f0c006e40801b4700b1e88018080785300c47880064b3d94000a08656950000a8804a0800cb302bb7c809a080092b2442608024080cb530004c880060864423000114804208048310009d8800c03c570001a0edbcc001007251c000601e87000180804f91001ce0801e08013ff012c0c801e083adab0000488024080220f0c1020800c03f978005a08016c3001524804408003597ea694810e0806157001db082e208011a100835c80f408008f901056c80b6,
  0x80064101d214809e3ad34800580800281008d18802a0811327000444803808008ef003004807c0fae3c000622ebd0002a08053e9002e2c8002080a3af000998801c08086ef010e008008232ed00006041704004015636c002c0861ed900002c80520802f090069a8800608035d5002184803008d54c0066072c9000120801517316fd48032080038b13ae7880f00808ac1000328802aa4a8e4001608011691def68804273284c008614399804b0ce5228047408006ad019d50801c08071ad0026e8800e01d30c00400658bc005a08012af001038807a0802c9f009d6c80160ae048000811fff8003ccd47400070080006708000e925c4a1001a0c1d240052282198001e020ae4003266c6c8003408005514f4b80803008001b101392080aa6fdf4c017e0802e25002310802a050ae40018080077318ff6c802a08000bf080018d025f090098080041b00baf88046,
  0x800101080015109b641001808cd4350000308024080094d01f518808a0801a5115a1ac800208002f90070d080467023e4003c01997400120803209022bd880149b25e0000c7bc3e8003a093606d00000c800687fa68007808008e9001a588054080006b08002ab0e4691002408001eb06e9e88038ae35a80076080090704e6b480ae0800133051e708024136f38000e0804d65015ae481180800b1b00221484e2080973700b938838e069a5c003c32a1440002082a0b900074080282f787000180438c00056080335b011aec800608001c9464c18801c0801e170155d0802c028aa8002808003ad08007c3004b19000c0251d0002c049ce8002a104d5c001808174a90000c4801e0804ffd00f428801208016e11418bc80280800ad9012c5480143b26c4002e0801e01002a00801e0803d1f00e4cc80020800de5001040813e0800dcd006ecc80a606a548070408001df01ba3080960f65cc002a0822b00016,
  0x8a5ac100001c80820809043000e5880485369e8005408026f50155a0806e0b4b84004e1868f80232080035900473481eed4b418000a4ee7b4000c08002b39929c480a83341c40036091e0000c808068b1003e90806094757000fa1f610401380802905012264808a069b5800fe0805e270006ac80100800d134631dc802c080076103275c800ccc943400467bcde000c6043fd4003e027568001016e978005c038440000a15419400320802a1d003ff88024081cbdf00008080100d5360000808004cf0106f0800c080187d064f8880100803bff0016f8809e08010af001384804208000e508002390489c900a808007d30326f884440800137a3f78084b01de0a0001209663a300001c803a08001850b92088050134f480058420378000c080183b028320800c1a1e5800246f4440000e1e1dd4002a0800047179a708028080f9a90003008060,
  0x81334000520354e4014a081451b0034f8835a08039fb0380c48020080028303037c800a100010d5be00080aa08257bd000104806602d160004617f1540042078f90003808005f30dd920809a080142100143481380800c7702252481bc080b1b900015c80262069780016230db4001a0800095080011b2e93e900481683b8003c03c8f0004e03c6f4003a08003c71f0380804a0816381000c74803005a58c006c08205ed0014d480045ae61c0012080080539e658814c080110b0060d082be08015cd0013ac8088a07e2c002c080083f08a794801806667c00f401a6c40008439e1400900804555018d34807c080016fa20c84801802508c001e703da000741cc3a8001608007c30c2de4821e0800edb47f2d080e40800f950230c8804010000470349c88042080071f015a2c802a0800209007a108026080023b03b86c802208001a35e8360806e082d65b0004b480226728400032,
  0x1715f000de0a2f44003a080085f00c360809c0814e0d0005e8808a0ed4ec00240337bc000c08000c703ddc4803e02b7a80078080c8f9000908801e01cdd4005202fbc801d408000e5016b00803c19c938000c05b6b00036080064700d014800e078098012a080029500e754801e080202700601884da08000a3080050b020e4503320802a9d00ab40800c0804031032818801e411f64000c159a0c00b80352bc00360803b53013d2880020b72101000004802409ab061000014814a084128b00020880300800a636dc8f88016080095f09c48c802a080010d08002590547f900660209ac006838eeac003608003ad0cce30800c07c028004c080088337b180800c0800233605d48804808014590189788026080115f0daf9c803479e2dc003c080538100101481700800dab00c8fc81c203d118007e11026400d60800f4300192080261cc8d4002a7edf000052080064900360c800e,
  0xb8f2c00060800f175b0f38800e08051710075c4804217fba8002e080033d2802e4804408ee640024080051b44f7bc82eea30d80003a53c2ec02180800529135b2c8082080025f7631b8809008002810786d8800c088a8e9000060802c2823e8004608009a90681fc805401e57c001a08004c7015920804601d6f400020fc0d0000a1d586c006e49a020000c0a91da9000008801e080062b0028ac805803d4dc0086ac5050000a08001a5045cfc81a40852a950000cc82d00803c0d00131482841c48c402286bf404000c080014b026b04801e0800a131e33c88052080002b806fdc800809a34c001e0843093000248803a0800a6306a20c80120809247000ea08018132b70007a08046c70023bc80a8025f84001e08013c31dd2f080160790bc006c988a1c001a0805411000428802804e738001e17d38400020816d71000208805208001eb00a7ac801a,
  0x801dc50387d481860469d800224f13940042080004708002f903408100028c665c0034228aa4005401dacc001408006a196bfec80880807dcb001f748018080684b019f748068242e9c006408018a709b0c4805a037368006008090b9000f48811c0814477000c4080580800a1f3db03080bc8b32c800700800b159ad7d88086081b9830000f480100f9d44003c0a5384003208002dd08005170140f1005e28811400606cf3cc0012080055d0063f080540805675001f98801212375c00b4080035b062cdc802a34c1b8006e0821d490005a480520800ab51eeb0880ea088126f0000cc802a080022300c8a0801eae8ea40008139234000c69ea4c004804999c002a030248006009710800460889ef30000b4800c0806ee9000354804408374950003d4806403f26400c60800c61002a78800201fe1400c03c95bc01840803055077e5c81b80806ef3000d348094,
  0x8000ad02063880dc08000950483308012080222100120c80b6116cc0000a08003a929fcc4800608000971407608018022c50009c08000c103421880560b966c010c082711f00027c811008001b70dd4ec8004080bedb004c74802a10000350b7f48800c374ee0001a219e5c007e2a76d00010029a9000480bef80000c0defd8002c16e3700004080d45f0031f88008026728005a0d82d4002a9ec47000600803bd1010f70829e96c8f4003c04f83c00180803e41005ae4801e404b5000b0080040705c5f080700a9fb00068080096b003b0082b2080a8d700037c83c0032cfc000408001eb8e505480180402b4002a0d701000380808245001ea0800408026dd000b5880240bbcb0000838cb40001608004070156e480120807c19003810801e08027b30027cc80185bbd4400d40800a63008bfc80640987bcd00000c806802041c0138,
  0x395fe0001e080011b08001f7015b1500360546e8003401bbd000ce06e03c00400800d2b0235bc807e08015831c4e68801e0800dab00288c802a180001197e828803227814c000a0221d0000c080044f1a23c8801a200ecc00780800eb1245aa4806608334970000b880780b25f800700801085056b988038080082900fcf8800a5bad2400c603b11800ea080fd51002c64857608014cb280fc8800822e1a8009c42dfc000040800b6512b1d88032118b1c0010074a84001a0800833004100805a0800209034864805a080003d2b0e588012048e9c0036080051502b6e8813c17aab00036085014003e78f638001208687a30000348024a16adc017e0198c00014080da7d0005c880182f15a8001c08162b3000210802a08937a5000024806208005c900e668800c0804369000e808028080d3eb000450801a095e0c023e07ab8003aa0800c770dd68c80d2,
  0x809851004b8481c40800da300178481020728e0002a03f46c0016080959f0007e08074584ab8009c0800509026680800a0801e070440f480fe4d3350000a02688c007e42846001a0080008901aea0809402aa680042080159703bf1c801a0811767003ac08016026c04003c0425ac008c0808d0d0005ec812a0804c99000690809608041f3029b44800208033ad002b00835802775000ce4bc1cc011e03fe58000e046bbc018a0625c8000208005d500319c800c0800223a70bf4804c08028810b6694802a2862c0000e0801087015fec808208018850017a0813e0acd63700000c801208004c105f280804a0829501000374801c0806f83006a8c80060801d390f5bc8802c1086b0004e05f26c019003cce4004816cbe400500802f7d06aeac80480808747004b5c82e2cd6b5000820800af30e985c81e8080602300116c80760bbb3001b2080454900091c8006,
  0x80085da336dc807c080058140f674801208087b3011d78806c0801e6d002c70800e1072ac00e40802fdd02c0ec847203055801bc0721b0007e01e89400660800acf75e388802c08003352f461080248c9c68000a08593810000b48228080062b224ff480f80860c170001048004080534700081c802c0801d1b03058c8010080363b0752ac804208004fd009e70802008007cf0071f0802e080043f0185648002080d1ff004150803076c0d00036080637f0008bc81e018ee9c00940803b590060cc800e412ba000a67f08b400800800c6d00182c804c0800bc309d9d4801a061c880046080064d11790c806c080045d00492c803608054610038e8809c0285c000d8cbc130050608c12c00c00801ec10009f480644f56fc006e0539e0000a099749100000c800608009adadcac0800e0800a8b048bcc8012095b000046082cc2f00056480621a687000220846a750001748032196b68002e,
  0x80136d0032b8813a0800b2d120d9c800c080032b022aa48004581c94005001a92400b8b174f4009608002d708003a900b26901a4080010d22f680818612c144043e1636980038080794b00e4c88006040b8c00466f56d0001476dba80072202ae4001008317750002948026483b78001009d46b900001880140b59d000d808002f50084808054082f8a900047880100827601000078802c040360005e18cad400200ed10c00040800bdd001c44804208011590153d8803e08002ef0117348058080016f7b4ecc832a7e15a8002c0713000114080c6eb00453883c0080e761002eb8800c0304c00052044c4c000e0801a0304e380804016e600007e0800821002acc8006438ee8002c0804e170269208064027eb80104080204701a8d0805a080445300248c803408a41a900003c8026b3e268008e080760f003cb4800208059ed010828800c080188f1aadd08036,
  0x806bdb00b8d8803608032c900acac80226df90800180287b800ba0801655005bbc807808011a11944e480d8080082900393c80e602471801f0080009d030048802c080109d1787e080188ebb90000c08055630011f8821c080046900c3a0800c08071ef0021c8809c08007270c13f0801608006f704ccd480664d9c58007a2c9d4400d0032a9c00140803fd3009a3c821c01fa6c01d439920c000a9d76280026080c9af0008e48022085aa8d000048800c0800ac12ba9408006908e2c004ea83fa8001e080137b039114801e0800c310712e0800609972c0038c106240004080043f1cead4801802d44400502a168404eccc7d8402520424d000e40969229000028803c04d99000284c7340002c0810799002308800a08050fb00105c8018026fdc0060080094f60a5b4801e4c5828003004b3d8001408011ef00286080580800c617a8f50806c,
  0x801d8900099c800803793400160827f3100016881106827d8001c09cea0004e08000e3cbf514801e0807fc30005b88068031198004801f988061c08016a9000f9080180800c5b002700804e073f8c002602e7c8001008f729500004880060800301358644802602a9a0000c03d5b8005a1cbfec0028026bec008c05387c01f6068580007e051c3c002c1a0d2c007e064030002e08014d5000dec800e0813f61003998803c785e40002e29898c002609dc0fb000008800602ee7400a6c1c7400312080065503645c803c080039708004a30052bd0156a67c8800987a9938007e0802b8d0011e4801201edb8001e1c5634005408041590014248010182ba4007e54b26800260a204c0042b55bd800420b8df5900000480400801d870010bc80506cd55c00a00a492e700000c82d69536580038,
  0x82f9ff00061c8004080631d0011ac8050082847b0000bc80c00802b3d0115cc84d4022f9c013003f4a402880802e3908b284801408005c900810480161682e8004e08010c10a16ac805008153e5002e94803408006110c290480120802cad04e9c0803808dc97b000010802a082eb050004248004080052957eb14801e3c9f78002c080091dcbba20800a08cf82f00005480ce03abd000460805341008514802c2157ac000c168f14000408005cf304cbc8012080159725777880502729f800520546fc0012080ec7b00012080b61b78a4003a0800aed0048c0827eb982dc033c080028d073fc4804214fa08000a7dcc1c00260881f35000098800c08f5d0001808001fd01322080ac0800eb104c158804453504000e808522950000f08018080142f01b9c080ce5b87cc003c0dbc7c01ba08003f5013878805606edc40004080006108000f11994c5003c6930cc004e0800a210020d0801e,
  0x19e9c0008a07f3c00340800f5b00ac44801e080125f004290809e01beec0036080103f003a288016081131d0001ec804411fe9400120807577000af0804627ba3c005408000b308004250539c5002c0a151c001e0806421003cb8804c03f5d0011431bbb80396080008b1dad1485521c3ba8002a08190fd00009c800208543eb0000408022657834002c8d2734001215a1800054aecda8001c0801ae3000f60805c0801583000a588054080c7bd005440800605301400420800ae54f0c90805a3def14003402433c0020184a3c006c0833fe9000044800a062bf8001e08009fd245754802005641c00280996540012043f98007408014b1004db080660800b2303721c807208004e1030220801c5e4bf800020802b4f001bec805426a704002408043eb000374805805c5ec000c1221fc00060800da30088e080541839a8000e,
  0xc78bf4001808039bb007af4804e0800871021c0080200d36c00028080001f08001cf091cb100e6046d9c01b03bbdbc013c08010c90103ec801208811270000a880900801bd7062838801e08008e91bd434800c0803e570026dc808c0bcb76d00000480a89973cc01ea0800a5700fa9880300804db3000618802c491e4000a050a60000d20801f0107490480f805f49400700801c0900e01c8018d33bcc002c67c774006a0801b9d075570803e0800a6703f6c4805208004bd19035080026f185c0004c0fe9400020800b89005f00800a0587dc0002103d18000ac9cabc00b60817add0008a880a8178fd803848ccb900012c4c19c0058c1868400149a8194000a0801997009000807e988a4c00120800c73002be080a808283df0004b080a4081451f00378880780801091000ef88148087be6300013881c209d7ac01e8080010d0126ec80160736980012,
  0x8455d0016208096e50001b480181ca4d4000a0802e5b002358802a0801003005c1c801409ed09f00001480d0080068501023c806008004bd5cdad480120d97e800b408000bf1141e0806608031db02ac8480a8cded1400920804c55001de080c0033c200004080097100943880a84500a800480801df5108348814008037ab000f9880d2070b2c002e08001df2463788002088e34000a03afe000085b4e10005e053d3c00180825fe5000b64804808002f92ef824808a08080f500138080744abf8800280800133126dc8803008008dd081be880304f43b8001208000d308002770a1ae5006008002a52aaf8c80ce080157f0a93a881fe08002d7157624800a28714800a8080003b082428803e1265ec0076582fc0001808190510001b080304c54500066080019103e0dc801e0800b15805e1880260261c400120802fcf0085b8806a081033900033c80601c28ac003c43b87c0030,
  0x8010c100100881c408107c3002b70801c043cf800200803be30204b8802a0801fe7000f44806608422690000b8819e080067900455c8036323d70000a18fc0c00780802479015c3c803c0803f0b0329dc801e094f173000018806609dcd40018080290302757c812e08033b900776080520800883198d74800c01f53c004a033e30002408000df04e30884ea01b474008c08839d100002c803a0800fbb01add880120806e9f009084805603e8b80054234730002e080133719e5ac803c08018071e94bc80d80804f91001fa480500800d4f155054805e08014210071d0801a080033b06c14c801603213000489ea960000621f174009834318c003401fe54003c022f5c000e8b91c8004808117d1004588802a5afd54015c55db9c016808675eb00006480360803b0301de9080a6037c4401440818ed7000144806e6787a00012391a2400a8080166f0f742c82ee,
  0x8047ed0042ac810c03573c009004029c039808001b708001c90fdf1d0040459c2400602048dc0006080006108000b518eca1000cd112880002781da400060801ae300d4a8806408038cf000c30808008004c104ccf082da19803c011a0850eb700007880a80800ad905dd08801a0404140028080017f01cefc804ad24a20002208b20c002608069df004010800c09fcdb10000088030080015b02f4b8805a08000bf04ca2c8034030744001e080074f667a40813406d71800fc1ed720000a0800a6f011a54801206d4e8002c113b7000100801cf9004470816a020c84030a08001d308006110099490032080013d00bfa4800a080227f00069080200801e4f0079f080460801c1900a22480142fefb4001c0801b3700623480aa1d1230005208021b5014acc801e02bdd0002a08057d1000ef480560803ee7001c708082035e4401b80803373000794819808180a3000734816060b364008a,
  0x800097056d48805408271c90003f080067cd6f40042100001f8019c0805402f59800080802d6103abe8802e080022d011dcc805a0e5ed800180e9118002a08111b3000a5c8018080020b28fb84801e28cae8004849a3b8001e08003c768705480300801cb5039ec4804a08078e50010d883deda246c01de0801b3114ded083486fedc000204bbc80002808000fb08008150107d1004808002570257a080380803ae1014d70801c0806601002088801e0800b5100156c8018a808dc00500801069000e3c80120d53680018080170920e5288082080077900d10480060802b3f03f8b8800c4956f0005c084edbb00008880ae1f82d4002231ff080026080103d01b47c813e4955f0028608000e9080019102d06d009c0805f270006cc80260199c000240800b2d1036b8800a7b78e4000879e494000c080d169000344808208f573d000018800808044bf0015288030299cf8000c0202f0010e,
  0x8010850112a080100241800014023f78001c03e0a0000e0919719000034801c0801ca500549c806e08001cf20c8d080486f3e60002e08004c1170a9c800e081133b00017880100a44d80006081082f000d2c807214ba280014081eaf7000d30807e04906401fe0a8da5f000008806c08000df056060802e02ef8c000c080063d01fa04800c08000c10b68a4800c0e762400aa080669b0017688054174a40000a133bcc001401d69c000a144e100054095ef800b4020160015e145e2c01c801a7f402b8702ba4003a0802861002310804408000250ebe8880ca080336b0007ec801a3a6460003408012fd00d54880180800a1f01279880421dd7ec00900889c9500009c80a8da4f5400d4081ac29000124812c08052090076b4809c1ec92c00ac080152b00144c802407c11c00021cb0380012081c4bd000704801e080109d0012f88010,
  0x3e0ab400320811327000ca0800a0800b470b9d248044113e6c0052019ce000927a96bc0054080457700425c81c808032ad00067c80127e48a00028072750000c081c0d5000168801408033790172f0801c05f74800de0fc8dc005a080051b003f48801883fd7800ba05247c003c080206300308486ce03f0d00034080008b6b6208811608054fd00590c801eb30e6000760d91ac005404ec6c000e0800d2b026990800a29a90c000e419e40000cabb908010e0800a8100ec3c800a12f558000e2ddba4000c08002f501a054803a0fed90000614f754003008026b30225fc8012022740010214eee4003c080232f00d7348090a8993c002a288f30000e083078100036480040809073002394810a2f5bf801e401a910001a9372d400403a1f04065008602ad00016480c00803bd100229c80ae,
  0x80634100f6d8803e08005570123f4804009dac4004e0800b6f08736080320812cd90003f48016510ab0005609a5b3d00001480340823dcb00015c804e080041921ba6080324fed54003409b242900000c806c0800fef17b68c8012610b78000603dcbc002621b440000c09d6ac700000880a0080015d01fc688126384f0c04b00806ca101104c8006a7b170006e71a734008208018d913bb708044080017507b93880060801f510016048004c4cfec0048081458b0002c48062080273502cde0803c08055e701cbf8805a0ced14004c08001df07b03c803e0cfb2000400802bbd00a62080ea080b10500039c80060f5ac0000808044f90005b08058080001f0ccd808002487774000c23093c00240d369400040800e2f00237c80602905a4002c234644001e0d9f40006013f100002808001cd01f95082f60804e8500118c811408013930018948186082c09b0000d08046,
  0xaf5fff0000088024085319d00013080460228b4009208000df05a8e080100800035268e00802c3503a8001c08000b30800133042931008a568614000c1e76a400ec081e5590001ac80660415a0003c0801f99005ca880840804261011420805a4ed67c013c080028d1ee0ac836c0802eeb0010d480322dba0800d602208c02ea29acf8003608000ad6f87ec811208003b9cb1a68803008019b1004c6880089469880046080060d007eb4800c080018d1d53bc80260bfc78000c0805d55025c1080400800427020f1080aa0807aed001b74803ab15bc8002414cbe00020080080f02e3608036026d4c003c023e94004208052730020a88012c05f8c005e20ca48002a082062700018c802408001f3cddebc80200ac324057a08000f119df5880120802f51040e54814c6d594c02ca0800e4b1cc67880243be850001c01f998003e09064400040f9a2c001e,
  0x800517080074b003af100340802e3901165880560802e25071c3c819055f104003e08001fd0655c0801c08005570064c880180800527aca8688092080030101339480ca3bc8e0017c08112370041688280079de801f405d6400006087efc00065836b800780312080022bfd264000c732e04008613b790003c08051710062388060080048b005a288004027c30004a084eab500004c80343ce934005c07922c005859309400444e1474004c080da7d00026480240677dc00aa08030550345d081ea08009ef0125ac80d436b05c0024081577b0006bc802e02f7f000600bf4f000300da130001808043f901e300806608013430031148360080002508006c5080c4d01aa080013d63d560804402c75800060592e400069efa80000a080a5a7000fcc80440c5ac4029208002ab112ec0802c2dfc28002e0812e9f001a048018080026b00f0cc8062,
  0x800edb002e80801e096b9f100000c801a08000e50412f0804c03a578007808003290107b8803c26b6b000a80318c000600800e210ae300805408106eb0012a880ba1a138401d01fa65c026a083c5a100005081020801f010025b4805a080049d010678802a0ef8e4000a08086d70013b08018694860006c08001b7011e38804414b040015c09129801cc080010749c830803c080c911002118809c0802b97018e4080120842e330001d48006221670002c089b533000058801620d11400740b9b04008208045c700ea6080260809bdd00497c803c472ef4003405e4340020456eb4004604069801aaa0f314003e0800c3191d548809a4f73ac0024080ac4f00030c8126080408700039080bab5863c00c208077ad0046a8801c0800ce5002220807a080018d06c0bc8012ae87e800060808ca7002e948054080319103cd2480240b521c0072b5f268003c,
  0x8022ed003890801808007bb03f9a08028d88070000e74687c002e0801cb50024d88050080041b00a55880540812d870017b080240800469423cf88022081d740032026da000180fe5700010083466f00009080020804bb5006be480dc03690c00fc1b6ec401e810d7040018080f2b100020c807208024af0018f880245896d000224388dc00ae08000d3080038b01a2510042080006519f0448068080336700163c828201c47800d20828115000164819e080085148282880280380880018083d4ed0000d88006080149f0044dc80360800be10037e0804208005570800833002d6d000c0802051012ffc801e66190800180b0b98009e0801e0b00216480520e2cf80008020c68002859653800bc02896002825e9b04004803d6c40064cf0a740030068d3c006c054dbc00180c17ac001e0800b230ac0e080149c2be8000a01ac640012,
  0x80142f0018fc80b408009a91b956480ea080385f02aea0805c0801625006a888004d216e0002c08001df04683880520d536c001a01c1b000a8080089b22172080180a0d90035e2ab6040302080166901c370805a09c04c002e0800209024ae0801e0276b4000c0ace9c007808252b900054c8056c1cc90010e08006bb00265480cc080222501986480ba19fbf8006608bfcbd000014801c08178c00540c2a84006c2aa3140002b021c000340838c4b00046880a8111648004e0800e7d026d54805a0349680002081174f0036948028cc3ce4008427b16c001a0844a4f0000c8809608001cf4dc36c80fa0800aa90048a880bc04fa500118080006708005650254a100420800755563acc8072b13f1806320804e790004648006091ea3900002880124aed6c00360800191046fe8802a0a228c001008001b7080038f01746d00ea019cb000a808754f30000608008,
  0xc675c0060085bbdd00021c80300800cb500f02480180805aa30002ac803208115250000f88082080030122011c808408055ed0004bc801801fcbc00d20800dff017cb880480800f4d092a18801e7e084c003c08001cfd0131c80323d9e100022080033b02217c80b404b0cc00423fe1c0001803e8b0004e08000e508001df0588fd001a0800e0903d8408052cc540c002004b19c00060800f5b33ab10801e091aa40010080008304ecfc80421a9cd002be0804a410011ac80060802f83001908807805ca1800021f2c8c003014ad54000608031c7000c9881a8369f1801821571cc00640803d79007f5c811c5a98b401122419b00026027a2400b20800b930047a0800c22b8e8009009177f7000048815e0829c9f0000ec801070c7f40026033d00007e080c7c10007b48018080139f00649c80480ad0d401c6080fcc5000ee88008082087900081880a6,
  0x80183b012e1c803c08012c101548c803603a2900072080c38300018c813208003593e15b881ee123584004008011c301b26481fa154a9801c2070dd4001008024dd02d9b48014696454002408053b90037dc80340b58e4009208004a90cc4b882504fe0480068860018003a080eab30028ec80027c0850000a0845e5d00020480729f82680054080139f29ea108110058150007e08001b709b744800408004493638ac81bc1034f4022808000df01c3a4811a08003a1004f50807ab54b6c007c08000a33c00cc800239ddc0000c083f3a70000588060080035b0079788022080037303c60c80121e7800007a15f2e400fc080179502365c802e080045d194e988044051bf00174080020904db4880120829fa100031c807073e4d4002a2c69d0004808002ef038be0802c08014710d6d688036164fbc00fc54ad2c024008002a11b5e7c8432d6e140000a,
  0x80394100042c802407fee4002408021c705487c80060803e57000ca8804e08000bf0d0af48006080b3cb000ba080300800b7b01bcc08008080679100041080160862be1000144807840278c00a208001330168308024199f380014081bcad0006e08018080cb53000a7080044aa2e8008408000e9080031d06f361001e08002f5021f0c800c080147100609c80123def780012080048b00b154802038b33c011208002410f0f6081d008016d9008a8081f808142c90000d0817e0803847009bf48164080002f0ad9e480664800002ce2940c02e08002e367838480c0080017b062e44803c087ab8d0000b4801234984800d8c4dce8007e01971c00840806371009564805603dac800040800a97051960806c08001852b978880c80fa7a8001e45301c0066022690002e08000b505834480aa3de400001608003fd0223bc808c080077308726c802a08001a3027148801008007f70080888014afc96000066b6ef40010,
  0x8e215400ac08000250800139167cf5000208005955a9170804245ac34002208133cd002dd8801e0381b40042080243d000d68805403744001be08006df139dbc8642243ec000220816d390008f4803c0389340042080006d048a8080020668bc00304ba3ac000a080070902749880c6080031d1eb1b480060899c83000030814a08030c7000e04805a022878001212200400140908ec0060055cf40022021f180008132478000c08001cd045670802e080a7450001ec80064d76a80080228158003a08016090010a4800c82f4dc00aa04755800b4080011908002230a250100a6080132d009b04801a080a7e3007880800608f6e8f000014820a0803e4101f4e085e2080189b006e24805458c094003a0c6480007808739bd0000f080300ce9700002d69bc4000a08003011543988026040964003408000ef08005f3018a7500200594ec0082514da0001e,
  0x800a3db51fdc800c0800281006c0c80f801d734004614ee9000860802bfd0a39ac802a27e3b002d0040c1002a47c5a38005c793cf000763781ec001208001a502a7e0803e08043e70006f48012082d8b700074080042feb48000c1201e000087e4a9000240800a6f759668807e08b8cbb00001c8058080f94f000144805a01aaa800c6b750ac00d4023984005801a07c004eb69ad8018008106d9000468807e080038b008c0480c20aff48010c0e7db003020803e2f058124812c164a2c0076790ea8007a12355400040806e17000264801e16329000621373fc001608037070004e0802c5b6cb8000c08d32eb0000508052080010703cfcc810e080a931000bd08002051394009008086390070848016080064d20f760805a08000c708001c101827d003e08004a9421ed08084053ed8004c080085313f29080080839f07000200805a,
  0x51801000f00800161080017f00a5f100441285e80004080004f09d02080200806b39001160801c08010c10d7388810a0800b2901602480a20800049080024b06419100a03f453001ca039c8c009c08d9ac021c16c5bc000a1c4a1800380d482800fc08020fb03b6908142719cdc00140dd5c400400812e0b0002348066519ca80050d095080016082e5bf000054803c08000ef08002950d494d009808b7a3100004c8094080064dc7c52481380803a4b03bbd4803c08001f70800257029d5500180805a5b00c924800ecd9c4800281e3528008c08086b7000da081b4080090700478881ec08010b1361e60817441d37800740848eed0000708004080570b0002e880021bcd64003c080017508001b1023fed0024a0add400300bff479000004808408040df00510480d20800565006fb8801c0c66c0006008001eb00a8008026080467b00ca7c803431083c0014022f34024008009771efa3c80b81ecad40018,
  0x807b710008408054081a4c5000468827c0803fbf054ae08150046200014a1781dc034e080107315a59080080840447000040806608012230094348046081452b00034880260440cc004203017800060745f4004608037df001e008008a5c470004c08cb080008bef508002a100003d3f621480040a4d54002a08024c5030a9880084beea80024080023303bfc0804610fa9400140315dc00880807a11001f2c804a0800e9b002ca8800a46ef6c0026080439300f818808e0fdcbc005420562c0038080753d015064801e08000b52b3f28803c08002c5021b2080100803b2d007080800808000e508000e903169100360631c4001e08447b300018881c025a508008042d28801f608023350ef04c80360802f510092d0802c03b0c8011a0800df3145ce481bc14be0401720800ffb1127e88056c6a714001c08b2e2500009c80cc0f1f8c004484c7cc00fa,
  0x804e9b00d3f4801e2432e00570af4f8000641d87e8003c5dc9c0003ebcbb7c003c08bbe0700003480b25f5818006c08003b99c0270802a08005930cc7ec818c3e25e4001a08001610bf1b0800a63600c0042254388004e080003d086ebc80aa080042d0800529004049007e0de2fc000408023ad001c14803e08eaf8001c080c88100021080560258940018082801f00023c8010ad6e2c007e080032b007e1880fc0800bb9049ec0818e08000f187319c805a0807c49003bb08046080010700f03c80500e054c01fe0802be70005c883240802ecd00520080b8021e70001401de78005201b4a400860b090800cc0800b2d0cc9e0801e08058970048f4805e0801efd000fd880662faaa4005a3f93d8001441308000040f7998001a0d89c4001008006cd006cfc8018081708d002a3c80b4080bf5f0008f4804a08117df000268804808017bf1dada88094,
  0x63998000c0571900076087bffd00012c802a7a03100038044a8001326cb05c02400800b99017b2480480801ab1001034826208000ad080011b0348a900300442c800141fa2c000520602f4018c1353cc022804860c001402608400840da7a400640802f1100860480de080031d011400806e1d357c003613e2f8000a084d453000144803c12c414001acd04680024080023901289080822b742404d605a10000240294f80018788668000404488000080840417000050803604785400100806947000b0480140800ce507984c80e409f02c0010080033b0095dc804a028ac001d8080050b1102b080c60803ae501974c80020800011186a00800a08500d100003c8036061c80002687ac54006c292d2c0036048d30007c082b0ab00010880421c48ec001a08007cd009ec0801c08d4f800b6,
  0x800b9b01f1c08006085ea400462101f801400800c9103a6a88498081f819000328830c62c3e0000a0d24d4001208003e521b208800c0833797000810800604f7040030081d49b000624805c6b87e40076215d00002c034178001c0803a2b005cd0802a842ab4002601a630000a08002f90a65548032080061791c918807c0801b37007fe0800e081001b0053bc800a089250002a080109101cd7c8020089520d00004c804608006490231f080a27d919c030c04a8d400380850ac000408003b30f1fbc8024080006502529c801e7952e800200c36c8004e0a4024000c0c1ef69000004807e067c58056e050a24007409ab4c004606ffa8007e0801fff0741e4803e146300000c2a8b58001008000e959c478800c0802cb300eaf0801409bf7070000088034080052708bc2080420ff8ac0062080086900a408802201d2140026,
  0x801105002788809a080058105aa748072080042d007770809c087817b000138804e08032590011ac80067f0c5000029797bc0036068aa0004e080099b003dc4810208ed0000cc0801e25002bd880b208000293e471480200a1cb40004080312d005f7c8002080020933eb188028080055d442668806c08000bf01995080386c2da0000a080058f00548480d20472f80044068ae0000a24126c00120801ecb002058805a08014a103170480664499e8000c08006172211308030080c937000510805a08010390016ec80260804601045470848026947001c8080010d06056080de080217d0063ec81a80ff8dc0006080002f080006b04e139002c0806a930053908018081f800040080760f0090008006093cafb00000c803c078bac000c0800bcb1b1764802a080725500b850801a0805e0d00068c801eb6f92000040801b73008e98803802daa800ba08078bf0008b4800a0800097080017f03eca1001208378e900006c815e,
  0x8074b7002d9c800608009eb040ec080a20801a05000e1c800c218d6c024c030f6c03a20bc898003808510c50002388018080009d080016f076f59011e0800f250aee4c80180803bcb00156c8050080353b000644801008015490448ec807a060c9800042accc0000608005b3002db48012086030d0001b0800208f83a1000014804e084f100042089909100005c803c080b015001f6c806008000292324cc8052080201d0007b0801a01a1ec003c080109d00318480180800c2f0030748196080169f05116884500804ac303ebf88120080723b00e9e8802608383590000f4800a0802861016cc88020080e8370004d8806c1816300060080050b0125b080540853a47000068800408012370bdfc08020243800004c3052c80062080063da7dd6c80883425f401bec30fc8004e5f5f0c017e08008f50a938080327e76c400ac08c8e1300005480123b60a000022c258c003c0817d4d001c4c810e08010a311d5188300,
  0x800dd5080db480420269d0007a081dc5d00094480100849f4f00039c8014089548b0000ec802e080001f08002d708f4790050080150b1390288726128a4c009008108b3000784802a08e2507000028801608002f500a1c4800c04f46400541843440036080007f08000b3022981003008001611e8ca080360861cdf000054803c080266f09852c803031e45c001e0802267004e60803c68cd18001a01dddc000409f21a500000c800898383400cc084ca7100005c8004080015b01788c802a921828002a0802f57000da4801e0957c1b0000188008084c1330000c8805808733d30000d8803e84461c00280802681014334806628e900002a78fd74000e08000e30321b0800c033fb8002a1ee9bc003a6fe730000812ede000407c12e000260804771005f14801c0800089080018d03fd8d00020800d8b047ba880940800a9798e8908072368f4c00b43fad6400440e39540148080032905a5c48060,
  0x64f490009a080495502b3d4801e08003f500e7c0802a08008cb004e3c800e38297000180806d730096e08142080205100a8b4804e08001370800373018901000808103a3003a70809602650c001c0800a7501ed2c80660477c00086080060700b69c80060420680034080095fcf8f40800c08176e3000318801a270f740082087c30000c0804fb7000378806e0821b9f0000748454080006506ad4c81fe080edbb0027d8800e080017f08001b10219c5001e08001250e3200801205e8ac002a0811c710008c8801e115b74000406e274008c04ccc4002a080793f000398807c08010870017a0810208004c100894c80da06b878003a7ed49400200800c9d080d0480400800095027edc801a08038e1000640800c033fc800100807d630003a8801a0800af30099c4803c0807057000efc804221806800901bf778000a02514c002c05a61c00a00aae8c001a08003cb47f4e880541d8810002e,
  0x80013d08004a901b3fd007402eafc000608006a32ac290803c2d11a800ee080118103ff9c800c060f54001877ba7c001a080092503f980801e0800bfb0b7b748018080048107db6c80400803dab000774801e525e880050080025f03447880960801877000fac802a0914d80094080017f141c90808480608800120801541002244855e09df26100001881b008005a7039318803c080183518d05080120825bf5000fe480c6b0f220000e080079d00244c8012080a53b002a2080425395840040084a97d00026480300800dcd014c1c806601b810005044cc9000241f856800900210f8002401a7e00036080332b000634800a0801d5d010560806e08005ab08007370046e5003011cefc003c0fd0fc005a08005cf08c618806408002dd06897080540800029097e18803832dae8003608017a50c64f4804c18e73c017c080fc4f0001f480ca0806fe3000eb880ec0aadd0034eb6b57c0072,
  0x5e0e24000e080044502c30080420c85ef1000004809c8b7404003a25ca7001400800e590cddb0809408001cd080041b015b5900182323f8003205ccd40006080006b278af88054080577d0297a080284f17f000180b53e000500803d0d01ffc0807033ac200138030090067a0e21bc0040080013d01f41c80a808009f7004f44800251b9380006081156f000154808a082090f000c88802807e5e8004a080b2d30051ac80160800d790ae8e880726e4d74001a151d20001e29549c001e9baea8002e0805615016cec8012061e48002008127bb000118803a083997d0001448018030d5c00140957ec5000034809c0803119046acc8100080300d010ee4803008094450002ac80fc2fd84c02b2d9e078045e106574004e80edf000580524a0000c173ce8005008006fb094fe880541e1300004e14f2f400060800a1f269d68800a,
  0x83d6970000c0802c99a658002a07db5400220806c35002550814402ce68007e080040934a37c801a17a1d8001284cb2c00061bf728005a195de4007802c5b40018080282101a2dc80520801ee306cb10801e212dfc010e08005270307c88014d90fd000a20800233007004807008194810000e4814a02977800624d701c0042080307d005dd080420800b6504bd7c8046025aa000420800f59194a2480260ea310007209447cf00001c8210080031d039544809a080181d0031f881f40802f57048250800a08077b9002ed4813e08d57930000608062080074b08008050029cd00700faa9400f20801543029678807c080f0a300222080540807439003678801a02066c03420801537088780800a0800bcb04d76c801e148710002408e51800240800137080031301242100540800cb50d64b8803e05044c0016080114500219080087b7dc0005e028ddc0068080c3a700802c81cc,
  0x844b090003dc808a08003133f8c00805a080004f6c4064800a027a08003c080008980094080b008008210069e0802e080818900057c802c02648c002e05205000fe0800d2d003814802e093168001208017a50e4abc808c080d54900136c806a1a212800ae6cd164038a049f08002a080035b96d67480020d0d2000781fd2f00142080357707caf4835a033a080008240158001e5579cc00162b8d800008080065583699080580845d1b0000c0807a090d1c0036145ee000100801ad5008340802008033c1001a00800c0f437800f00801b3b00267880061a7304004008001e7155cc4808c0542e4002808b476f000024800e08001850304b8803608003d11372dc804c520884000e08015b5005468810202803c00f4057d2c027c080015b67e684810208024d90070b083362a8d840032080024b026a2080c00801f51004c60804e080160f04feac8022,
  0x800b1b003ee4807c7c041c027e1389f8002e02258400488b6c44014413026c000e0801093572618800a0f9d14003e05dd180012080a2290004e4802e0801a23119778800808001852ba87880100800ceb013098806e0b846b500000480520800089080015b01d629007a0813a0300013c8024a7cef4001602d1e00020080148d0067a08060080335f0005208024080258100b9a8801226506c00d230ce9000420809da900244c8114086fdd500005c80cc2968f405dc080b449003cd480241cca5c001c248e8c00080800503025d3c807c0815c730001d4801822c86c0048080062331086c80120246d800060800f0d00ae6c8006080026972cbd080200802d9d0006708016080011500d794801e08007ed00b3588042080085f007224801e08234430009d8801e03555c007208000650535f880180800679868218821e2bda2c019c023304000c2921dc008a89f1a800f2,
  0x814543002a908030252ab0000c087cd390000a88048945ac80008047a280046080943f0026f480067853400038080195111d43080047f85b80096ae77c40024080028702d1d4800608008ef84d0c8802c081c5dd0012b080a00800623147c90801263b094002008090fd006c948030080236b0024bc820a080149f2d3338800a039a2c00180523d4000ea66ec8005808001a500d368805a081640f00012c8054dc0824007e1e80700044080163900b7f88460080671901ecd881ee0800e210010e4802408c00e300007c80100804dcf00063c801a12a610001e08000ef09482c805808000c103e6c480068f7a68002405d570000c28270800120802429000a1480660800b990106c88002b5b3bc00d60ecaa800024291f4001e08000c702028880120802ae300fe8c8016100002f3ab67880780adc2804ce080058121c29480ae0c6b4000080ebb100012,
  0x800305080033d00995d004e080003b08001011c1229003608027d100111480300800e170c8dd48064210f84007808006fd6071c480146b6d040156031940002a14dacc00906cd3b40016036ba0006c41824800902a47b8001e0804847008de4800208005db0d45d8801008006df05b518804e0854ccd0000cc803c028224003809f41c005e04f788028408074a7003b0080ee08012af04e00c800204c7e000de01b49c009408031210025a480960804ac5000bd08366086a5400600803f3b000c24800e24606800120804109000dfc806401af04001808017bf2a153c80863f6d40004202944400360801e010019908078080055d0331a080400406200026d65d94007c08002cf27a14c810208008832cbba880240800c91001b908230080102101d81080fc099778010808319a50001e8810208013eb019e1c844a08000ad0c64d08046080fc73001a04800e080051b0f74d8801c,
  0x4e8b5c000e082475d000860801631407c00080800655006c4c8066081c96d000368809a191a2400ba2cbb300038020f800252a7923c010e613c40008260d764004204c9c80008080004f08001e7089b190088360b58013e080258101a604801204b7f8002a08001c108002dd00fbc5003226b640005808000472633108018080009708000c10310e1003c0800527d2b5f8802608000fb05ea84807004f6d400360800287986e50807e0800e2100bc4c801e08006851cfd8881320801a7b0029f480481216d4009e0800f431e8408821408023bf001440801402a538001680b41c001413d71c004010d1cc0054c32cac00140807187005f24801e080008b08001eb045399001608034d30335dc800ed24190004608989d5000084804a08d4d00010814830004a080155f015b14819002b614013808001eb010cbc804445754c01ea08025cf015570812e080032b08004cd00dcf50150,
  0x55479402f8047a6c000e2438680054081fad50007608010080524502cb80808408005fb62d4c8815c0800eb703c840804830a4d001406c593002280801a052175e080e40801b47000c58804e08004fd008f2c800608006ad0926908022080e3750002dc805401a9f400200800c41006b9c801009d4f4000c0269ac0050061f5400100812ea500044480480805c4b01287c80080201c4010608005ad1bd32080120208ec0014080364d009fac801001c554006e2b2d2800900804d4100867885e0080260506976880240800dab3fc510801a1c9d44005e080013d01a940802a080ab4d0001a480120800455004cf8806002503800560a20921000014808e080007f03f9c0801220b32c005aa193e8002602fb6400040802e5b00fd2c8020940b14004e080037108003970075e90010080015d00bfe8801a0c59b400b408006fd0380e480ee03b160001203a7640120,
  0x19a58001a0808dc50020e4803004b77c044808e90ff00002481f80801fe100450c803c02e7940066100005953d360801402d668009004db7800240ad890009608834c014208001f708005150118e100e61db3b40024080b69f008554801049ff2c00600800a1300396c803e032a700052080044305c75480626038980028080139d056b68806001e10800020faa14002a026e6002fe08013571bd7648308291dc4001008001b7062fac803cca6df400660802441001e30809227951400a208000110d9b9880044e3f0000a4b1a65800229fd98c00a2080a3e100ddd0801e0815c95001a6480320800bfb066a7080ae082aeed0000d4808208016ed01155081c408002cf21e878801c0813dcf000390803e08010a3008cb480f008013bb09ccd4801808029ed027b2480420800713005e608022071ba400c60801d4101d8508030080002b1f95f0802a08012df31d73c81c4,
  0x80118d004cf8803810547802161ac9b4003a068f280122a8b32c046c08018a70077348014081fc15000614800a0800ceb111ff0803c026bc8002402ed100086084872d00028c802211964000d214e32c00020800119027e98801608a2c4002a42da28006218472400240806ebd00182c801e0809343000970803408000fb08003e501bfa9005c095ff00006953804003c24dd2c00282bd634003c039534005408016c309f0cc855a08002090800233016d3902dc08040b70269f08006080931f00044c80c6080006d07742880180800dab14ca98803008028db005708800a02036400080808c890102f48088048e34004e08000b3a03218809608000ad1f50248008083b603000604805e080088317a720800e36916c00460811e870027a8802c0874791000020801608001f70764c4800608003d1047ce8803608005fb9974dc80ba08008ada1d1c8806808045af0419788046080161b0039cc805a,
  0x2cbbdc00360c871000420d592c00342a24fc010e08022e108590881ca0800281051434814a080179f1d8c0082fe0801a2113d39480b00806191001784801c0802c3901487480680800823c91b7480300aae24003c037c9401b0077ec4011e0810d3f0000d8800e0eeb34000a6977e8000201a2e400240a8aac004601b8a0002ad63dac000c03afa4001e080060d83b1b880cc08105830008a0803e080dfa300076c805822da9c001a0800527ca5b80804c08024df009768806c0801147013110803c0c931800b63b4bec00360b794002d408002651de48881320800dab00da1c81580769cc000a0800199086eb080b03a37300030023170004609ab240020191d8c0082080472300396080080800eb1021310801c08000e3080024104e7c9001e080071f43920c80080b4ed4007e080077382bd3080061b3c94019209220c50000208034,
  0x80003b48ecd08012019f44002404a034002a0801f0f00e5b08036080077900f4a4809c992c94002a080163d0055f8808a0826de900021c800208010252bf3a0806c039f5800ca081e1cd0009e480120800fbb005eb0802a38f0dc00080831aa700008c80ae0ee0300004236b3800920803067004bf480fa33d950004432f78800940800017133440804e0c7b9c005a080368f001f5086c20800d036a2ab480060802807000c208018083029f00011080480800463780460803420959800c648bcdc006e36d99000640e63e800860aa56c0082c16ea80012080d9a90001748002080e639000110802e1a99c4005a0800d4f18a7408018093cc4f00003080c82a820000120d83ac006c9327f400b4080d9f70024a4805809fcd1b00000c820c555e5c000a03dbc00006080064927057c800c08018fd001cd480143026540046080081500a1b88026,
  0x80082711adfc801c06cb1c007a082930003a3d4844000c056fac006c0801c3300d6a4809e284ab00040081b65f000630815808007b512ad80835213551c0096082ea3f0004508054096054f00001881025ff8d40072071220008a080899b00302480080800f4f00b824801e01cac0005408372d7000128804c080092f08778080080800755001eb0800c080017b01718880182fd68801ea0803b45000b4c80080b090c010e08058d3008be8815c50c030000a0804e8b0071ac806e0800e9b018880800a0800b99035b7480200613e4003c0800b5d01fdcc85a6270b1800160800d8714445c806e21caa00018131110004008030bf01bcf08006080f02f00117c80360724c80002080023904f18c801608098b100d7e88006474fcc002402d77400120801ce110d0d0804403fdb80058080ac5b000228809608af6c0048080011b27ebec800c8ce83c002a,
  0x69e480184080033d9158408032080e6ef000c4c801001c374003c081262b0001d4801a08016b504b01080040802f5106f0d8801408006ad009f2080040800a85003d08803c08303830000608056060044002e08c91ab000018802408009e386a150800c08005cf02f1d880080aead8008e1e4314000208032f3000a4880b21abbe400c008001af0781748014052de40004080107b0041c480900716f406500aad74002208013430051f0805a554d24014a05578800420537240098629bfc003c5228e4004010000350c4df480620809bcf0055e8801001f4e800145f26f0002a73d674001602aab0000608005c9004a6480380ddca4001e0805897004838801c08015cd0b55c0800c08017e101135880ea08001cf080022d0112a5006608035b7025a588144080003b03cd808008205eb0007e080028dc4900c80060f0d78006c0800ac13038908096085765f0000348174,
  0x70a1a40028334e0c00020823867000cc881e40819891000300819a84048401f094926c0086019ca00022080493d017f1c801e084042900012080500800083281440800a0800623767904803008005fb008afc8048094cd40032031a78002805d8580330d02c180002b91a54000c23e24c000c818014004c7010ac009808487d900031c803c08400a900010c808a08000d3029fe08016080730d0002dc8006a0ecd8007a080006508002a505233d048c22e68c00a608000df4c92308026081fe530000ec801001e18c004a22be900016100002f4627748018152bd4005a08000490a5a80803652ece400b65dd97800c602306c030411978400020800a1f01bf50802801fd40007a0e92cc001008005ad01f28480082c1f5c0028080354100113480540805c51006e7c805c0843f070000ac80c6038d20016e01c484025e,
  0x801159006e3c800a081159d0022b0800c0f9d3800061b3804001a0aacab70000088010080008308000e90b1199005a08001df08002f500864d004a080177707829080180ab38000a603126c0042127f50002a0800a63001b84818808000e3023ffc819e58c9700070080006517ddb0801204236c003808021f5002b04802806909c0054080486d02b8b4801a0806053014b30801250842c00100828bbf00057c8060080074f023904806808026c300167c80a208000bf148a9884cc08029750059408068080402b006470801c0801f7b02a648804a03b24c004e720f2800346eb62000060824c79000a14808a120000003608012b9010f8c804409dabc023a0800fd3019708803a328dac000608149270008b8802608000d30d3864801c01bc9c00200502fc00340824cf100024c80909b1b7c00360800c31001920804e0801c3d0016bc8018080d76b0022bc805a6b1ba000085d1750005a,
  0x8001cd44bb308002b50d8c001e0802f81027590806008000673466108048114d40001204dc9c003407f55400425b3d10007a080eb090001048034752db4001201d0100036081c5290009b4802408191110000b4804e024ba0005a0441cc002408005ad0fc03c807803f6e400a80801639000e1c81520800233069500840608003f50094d4813e0800e214a6b0881e08c9b68002a105144005a4cce300026082925500011c806008007d30b42848024048ae4000c0beed27000004800a0801fe1045e10800208185f50000c4800a0f8238000e18b5040006031450004e0803f3d00289c801208005ad01531080660804bad00187c80060808ac700033880341a1b70008a01fadc01a608001eb45713080300801e95000890807e0a910c0064100002b1a718c808a021d38005c08001750800419029261008208098dd005b4482b20852d803620805da900062c8078,
  0x81e76d00157c805e0801543009870801208107a10001d480c650a960000e08006d901172c80460806e4501126880144aa61000240fc0080016268794006616eab000300903e6500003081320802a8b0011648144080eccf0003b48026dbc478001c0804cf30006c0803c080008b080040707ecd900a2080788b006edc8072066a2002fc0824a5b000178805e0752dc00440803e1103d7d4813008002ef08003cb01964501620800c0b0cf0c080de0802e7f0346d4800808001af063824808808002dd04fbe48008035f2c0012080044f110350802a08002592699b48030043904003c080217300fd0c80222d1bc00024080771d0019c8821607133400081d73d4000c03cbec00360804ac5018ed8802808011590092588054080025f27264080960e1cb4041608010bb08c33880244a9fe0001812b6900082080391d000594805409474c017c14edb4008a08001bb012ef8800c080052f0320208028,
  0x80489b000cec804e038378006a080392f019d1c80600800a670325ec800e05b1380006a3131400060810f7b000e608030080103d03cf4080280804f850026108560037bd00022080253d0035c480a2086c0cd000078802603565400ae08006a305770080760d085400c20802b6f000710800408019b50429188042a4940c005a1557300038084032d0000a0803a01b4ec001408053f5009c64800697cca8001016e4c80014080166d0041f0802a0802a89072e1481000800935016b3c807251ad580128087f8ef00014880b8019e480122080170f0011a4835a6ffe0000e40cf26801fe080864d00275c800a080044f0074e8807408000a302eac0800416c4580006080e00500195c800608018e500096080620874f400223800003a0c5788024bf6370000c080377f03b628800c080017f6c996080022459ec0028085f28d000054802633cb0000e82433f00092,
  0x3e5454002ab34158008a0800f0d00123480180800fe9002074807808001bb00d1e480041527cc000607d400001246eb7c00200800a4903f5a48006208190004608008bf03a14c80c808072250002bc813e1d7358000a24e55c00600801feb17a75c8024cca434005c0800b1b094d0c80462484a8000608027730824dc801e08006838408d0801ec624b400aa084d87b000040857a16fa1c002608000b5a13980805208004d5064974803e0820bbd000520806a08002c5080038f0219cd008c08003d704ec1c80100802f8300080480240802bcd05a7bc80020800e9b017578804c031a700002099821b000014800c064e2c00ee08004a3004128802a9e09c401c8080b4c1000144811c0800e35051fc4800a08000b3015f78806e0808e250107e4801e0806f61000c10804803aae000420f9ac400580801247014094808c08058d500a88c8052bb977002dc0811da1000138802025bf88005a,
  0x803581028e74801c09cd0e300000c803e080e4eb000140804e08043390030dc807e0801c2d0034e88076098c76d000024809801fc6c0040080134901851c81568d91e0009016f2c000c60803835001224811608129fb00011881d40806bdb0063e0839c01d87800520aa272500000c806028b9b400200811ccf00056c80160bcf58000e0452fc002e3cfde00038081fea9000190804e20adac00cc722bfc0016080002b08002391c19d1001806dfe00018198f30007a080085f0060c480600836ca700008c801208054a90050d880103c4788003c080121f01dac080060800949008a0c804805186400060819bdd000d08805045d348024a264f240018079434005408027c1043344800208016d91ff4a8807c0801b5503591080180e5020005670dbe400161c45f8000e080b4e5000a2480280801337008f4c832a080075700c76882d8080582700531880e408039fb015c70805a,
  0x800347010cf8801a0805c87005bcc80700836ee100008480d4080025908443c824c0807703000c64804e0246f800040d5d80001808017950294308066080496300030c801808007db0021cc801801cb6c00682f04bc00880801a6b00312c81fe04a1a802ac080045d25b6f0801a0d75340070080148d020814800c0e663400200897fe100003480f645b0c80070082b06d0002b8802605242c004608009ad002ee0805c0800815002728800a0801159190d9480140800a1326fc6c800c0263bc007609014a700001881685f5ae8001e080cfd10013bc801a909b78002809d21800060803e29003bac804a18a6a8007e4c078c022c080179b0468fc80bc08067e50038e482220801a7b028e68805429aa0000cca4820800120e194c00181c88540012b53d90001c249438006c0800cb3009360801a08036050633f4807206840800040725400026,
  0x6dafdc004e767d48002c08015830047f080040800be1037e18811a0823321001284832439cbc4027208000470e3fa880126c841c00520807e910079e080020805323003cf4800a2da5d8001a086861500005c802e0803857049b78809c080970f000b408120080044500d80081e002c1c0002c08013ed297028809408031c3005dc0802c026de800361f77a400ae08005d5094be08070088ad670000c08014085b933000238801894bcf800162ca2f401ec06a77c0198074f7c000e240788001e260474001805124400a208001672a6f98800a08021e50062ac81c4080309500a4cc804208018e501b518800c0800985002f30808409d118700000880160c19ec002c1988b4001617158800023e23240066504668005a3c5a44000608008530057f8800a0800f4700189c801434a864004e2fb310001e194e6c0018080043f0143148016,
  0x8021af1241b48018801964000620326000048943a8001a08394330001b48046088a8e7000138804404d9f000100801cc90064b0803e080035f0106e480540807a9f0010b4801876bee4000604621000a608046010007bc80300800a751354ec8042030c60005608000d30df91c806c080bc6f00091c807213b998051c08092c3001cc0815c0e8fd8019e1c15ac004c082326d000abc802a085f20001808005e7164d90811608018eb0095fc802a01c97000040806bef0022c8804204fe24002605eb58001c08bce0004e080143b00cdbc802a0800115138f30802a0802d710b1a8c802002383c00720a0d180022031a94000210000492c41f0800491885800a2d2657c0008083df150004fc801601d538003011c7480018080867d0097c880786a4298002008001b70d4a38803a03630c000209c6b070000108006141a7c0070,
  0x8016d9005a908306080568300f09c83de08000c7c6d9f8808aa1b134002c,
]

theorem S0 : RSFrame.seg 52065464000000 52065464997676 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400514510000014514004514004504100114510414514404504110410104410500500104114414104114000114510410014104404500104010404414414004110404504504504514514414500514010404114404114500110114510104000414110014514514004404010110510014114114100414504500510004414404514410114514504514410114504414514510514510514514514504554554555555555554555555514545554555555555555554555555515555555555555555555555555555555155555555555555555555555555555555554555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555545554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065463991808 0x0 D0 7600 = true := by decide +kernel

theorem F : RSFrame.finOK 52065464000000 52065465000000 52065464997676 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400514510000014514004514004504100114510414514404504110410104410500500104114414104114000114510410014104404500104010404414414004110404504504504514514414500514010404114404114500110114510104000414110014514514004404010110510014114114100414504500510004414404514410114514504514410114504414514510514510514514514504554554555555555554555555514545554555555555555554555555515555555555555555555555555555555155555555555555555555555555555555554555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555545554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065464 * 1000000 ≤ n → n < 52065465 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065464000000 52065463991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065464 <= b) (hhi : b < 52065465) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065464 52065465 RSData.cov b hb hlo hhi
