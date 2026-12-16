-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065101
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:27:44.589763+00:00
-- url     : https://prove2.me/submissions/8a39a48a-68f4-4272-96fc-c20a8ee1f962

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065101. Every even n in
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
  0x4e521400b6333658002a06e22400881f460400aa0810fa3000fa080ae0b2184009c08032750009ec801c85836c007e084780f0001c8801a080562300224c80fc08002ef3afe8c800662dda00016081066d00029480020806c5f0013d0801608018b9040c8c80ea0800eb7007c508006083012b0009cc8108080020b06630c82b208f22d50000308534921828005c05ef70001208003471e521c800c080c77f00617c803a0801a031c7be080140800e35078a28800a080006d17e1ac80120a5cc0002408001070b938880142b8350003008051110173f08028031b60002008032990394a0803a080434f02402480260f6220003a02160c0036089e2490000c0801e08006fb002034805008013810013948030080448f00053c801816ebfc0018030eb4007208017630016c0803008003df01fae0802852deb0000893e800004801f4f00018082d40f0002c08030080092316ffa09634,
  0x61c5800160808fb7000f6c8096241dd0000651f9b40032ccc68000400801ce10060008024065658000810dbd80034080005308000a315c0c1006c08009fd00a638801a3cd8ac000408013d90499a4801479ad8c000a086ed9100003083e424d0c801d40800059080018d054481025e08348dd0005948006046728000e1c2cc400183f7684003a8542380014081070f000eb0803a0f5c7c00020800a7b3f6628805a08002f90060f480ac10023c005c0853f7d0002d4805a0806a3700e3e0801808033470020b0802a0481fc00220808c3b00022880440dd930005a01aadc02380800c5f1194b48018056dfc00440c2a6eb000004806c30b54c005e0a176000ea19d9c400180b4e1c05be1348200002080205f05039c80300858301000094803008005951180b4804e5fdbc0009608003cb28b76c806a0800449d2ccc0800e4a35ac0070,
  0x8018d702328081440eaa6803b63bb8ec004c2839440054080480b01490481940800c310047848016c8f89800aa08000970beba480480314b4002808e993300002481d60756380150080fa7b001168800a08019ab00363c800c294744001e2ac150002a0800af30abfe48002080edf7000cc880240800257007a3080480801813188d20802a0418240004049ddc007a01a63000220a26b4100000c804e0802027005fd0804408000290bd35880220fe4e4010a0502d004320801cc90fe8cc81bc080024100b4bc800401dcc4006008084f1000dec80780a638c00420806899000768801a7ce3f4008411292400a20802419045a18801c08012b904590080e403c708001808018550036788018080009d0b5758807408150e900077080580800b3f0051c080480f9990000641f604001e0812175002418805408002f5059940803649554c003608008270ce1188050,
  0x800923002394808c0807a5f003e5c804e0801e3d0946888004058560000e4e70f4000c080b11900017c802a081631b0001d8802893d7e80042083efc300018c80240fd38c0026080b659006350800608039cd0013e4800a08001390d71f080180248a0004808028c104bb7080c20b986c002a080c065003278807008b12e900001881fe3f9b1c00260803d85000af0800a1955dc00262f1fb0001608000c50b97e48018081d5e50001ec822a080024b010d00843e08011c30f2ad4823408015250c16cc8004080062b1ddb6480148c203c00520800dcd0016988024028500000e08007c3151d74801808002592723bcc0221315b0008a080098f1bdadc8048080033b019a948032194eb8003a0800e4b00ca448018030ccc005aa96c5000920973c400227cc188003608006d3016fd480020803dc10004d8800a08039a10008ac800e080315d012878803a08008a501563c8026080467903ce388064,
  0x80694f0049a0801c866fe800320701e40028134f940002c475d0001008026c3042db080720801003100f4483a801a8ec0192080094f5432b8803e20c5e40018069ddc00064000002ac8e2cc04e0b75905000004801c0800dff0e246480120269e800c8070988002408287b300007080820800373009b7c83fc0800cfb3ce34c801a046000002a0814d5500040c80061617e0000c03c848002204cddc001802b44c004a021f80003428cf980014085bb47000250802808c76000861ce95c02280daf5c00fc05033c006c16817c002a01c9600028983f100044081016b000208804e0800409b421a4815427b5a4001e093c18001e0802975012d74802a08026270305e880480618480006080413b0201b4801416184c00e802c574003c080076d0070bc856608002f5011660814a3b57140118,
  0x1d5abc002208039bf0005588006080f6ad00108c8050099fc2500001c80127ca4380078583d78011e080ab71008c94814c0802ea50090ec80460423d8000208005fb663cf4801c891624000c0c6c84000c03d6740044080467b003ac4804e3776980036080f68900031480120838f6f000088800a08019ed001a34808a05136000f208008213db58c806a0800a8ba7ac4880c22be34400420800cfb00e8a08036037c0c00a2080020900ee1080100800f6b0590108096080059597e0b48014080a4690008fc87383dd7ac0028080335b0006e4805a6d5648000c470a90001808004bd3b3f40800608337ff0008ac802a0a4ee000080801a4d022970801203f9ec01b002830c003608002dd00b1a080220800a9300fd8c8006bee87000066cf4bc003608019a3001728803c080096b004fe08018037ad0006008074a7001650806008002e7009ab08062081a8b70006bc8006,
  0x36e70009e117acc0046083b84b000378800e0800493012664802e081a82b000150800c0fa2a8008408000d351b73080446dbd4800047513800026080cd09000cdc80f00ada64000a47244001402a6dc000c608000a308003fd0386e5010629aaf800b0b87008011e0a5c43500000c80501932ec005a08031b1053308835a0c0721f00000480d002c66400540800425006564801208060df00031880ce08000351c039c8048037ec400040816a510000e4806e0801ee3000998803a59a744008a0811cc5000780806860b2f000ba080033501ae64800408113ad00366c8096208f0800ec08012af02e8b08102107434001608011a7170700802a0807621012f3c804e08005fb1cb3308018080009703d620801249e354008a08001990208c8800eab8374016e02ae90005208001af00b2ec8050041d6400e20306180372080075104f1dc8108080b9b7008cc48014,
  0x8b800001808000f10f3f90801408006f12e9dc8804c04e990020c766a78024c0808e01003520806c0e2348004008003cb0125588038022388001e081853b0002cc807033b724002c086b0f90000a4804c085a76100003c80a20802a8b015b888024229b0000365ff37c0084091302900002480fe080041b5b84d081e45c8c3800c66e56a4001e08000672940008008292cd0009c0802173000b48807e14e36c00220683280044080743f0046108166056d2402520803a5100468081040801aa7005c6880580abfa8001208013910f8cdc800e0829c990005a8805408024b500076080540e655800160811eed0004a4800e080e1cb00017080b808007131f218080ec08096a9000e7881c8080143b0069688022080060d0900548002081debd0002308030019a900070080023b020c10820c2f079801a808003fd0075d8816a6f5f5400b407718c00581a89bc0066,
  0x3be05c006e0800eed5653888066168b0c00eea3d04002000d0dc002aa080095f017f7c8182080010d0acbe880120808945011104804808004fd08f9e48070080078d0632dc8030081222f000294805a08059750003c0803e0897cd30000748012b63aa0005a08261d70009c4807c7c4ae402520804bcb01e7508014ccbd38007c0800443006510801a0801aff0033d4805a0802e250033c8802408006110779808046080013308001f70fe73d0032080319f027d1080a66113f4002608dc03900003880700803ae50072d8809e0807d3900020c811208184e700274880082375a8000a0803c170013ec800208107990009d0804626af6c00800800935012c64813e04db780250afbb58005c085d71f000070800c03fb18002208197bd00066c80543a8f8400fc302c4c00268921a8012476f6200092081768100079482c409ae4400520f78f00014081e0cb000b18805808004c725a898803c,
  0x96ba00005ccdaa58002207d5a400b054a3ac009c6de994000c084715f00007c802a0e1e0000061e62d40054601d5c003a08091ed0044b880140800869011230808808010c1002520816a0517fc00ea0b6d5801300518280002080022301106c806627c118001c09d350008c082a6d10000c880beb811cc00802936ec007e0802ddf002f00807e0801ae300d87c803a48171000840801091004f38802a0823f530003e480d27f03b00236c24e2c00540805e5700b95c801c0804a6b01c14c8002035ec000660805e0d004dd480f0250054000a124980016e0802303000d5c808a084abed00003080b41054f800de080010d0a09ec808614a8e0000a02492400800803e2f001b5c800c15203c006a080c9af0001e08012080064901062c800208005293d5ba8803c1fa540003c08faae7000028802a08033b900497c8058,
  0x71558000408006d348a9508032080317300db1480ac08004d5009114800e080035b08005c900b189006a08000c75ef3bc8072080009d44fa60810e07fbcc003604060800240882d6f000030804e1003bc001a080029301f78080b412ca880222080b047000bb480d0080883d003e4c81c80806c7700cdd4833802e78c00609fce9c007e08002bd00aa38803c080800001c1645f800060800cfb00654c800202f3c8000a08011d10717b4806608003df004cc8804408014990027108028080035b010e0080900805cc30142e081a40808015000b2881d070c108003408002f5648ed0802009f1efd00001080341486c80014b2c9400006049a5c000a08119e90023a08096082265b00021c80ea08023c5057420832a08625c00726b89c8005c080017b096f508036080325d0661e4805abe44b0001e01b1c4005a096c339000020807808013430365f080220800503007434803261a0780004,
  0x2aeb800127ebc6400243e253c0176229460000a126abc008c7d227c004c056c1c022e0800083047dc081160204a4007c08006df02f964802406596400085c8f940006080026900c868806c0828def0000e080300804d41018b00802a080068508006bb002f9d004c0802195000714829005d7ac00420807f4b0167b0801608217bb000984800201d540001809ff70002a0806f85007a4480660809bdd005e30803c0807079006bc880521eb94c00568c2f58000a04338c0012303cf000660319d40008d7fd7401240805e39000fb481260838ac1000480845c0560b80014075760001608005dbc286bc803808076b500e7d480040801cc90c0a2c80020fb258001008009fd03bcb8815e87b93c02fa0801d950007e880060800493040334807c086b39f000204803808058bd017164800c080002508006a30eafc5001c02db64001e08005650047588038,
  0x8282f70009d0815008122ab0000d082760801c0900223481320802c0f018e2080d0080002f08000530ba78100060801aff07aa9c8030080013d1b8c7c8006080010708001cf02a529002a080009715be2c80961181b8000c08001d3020f7080740800e212121988036c203d4014808000bf19eeac80500838a0700008c8046080064714406080d4080308500879880c6171efc00b408cb50300001480a20800377004780801008520a9000060800e0802fb3002e64801c0444e400300801613000cb48176080150b044240801e38e14400700ddf340036080003b080016704e619010a04616c00820870e250001208132080855100092481ee080457d001ba080040359e8001408005bf5144f081180827851000180811451145802a6267a2c0044080015b1aa3ec801e08006d30066f8807807f328003c0801c330fa4608004080022d19de98809e4c8e6c001008003ad0a35b48002019c5800180883a8004e06bd5c000c077234002e,
  0x80e17f004c4c8010107c6401b60803a150008b880741800007609d40805e0a615f900000c802a01bf30005013f7900018c1c520004010000137c9aa080c808001df00b0508096270cdc0294080058f0065bc832e080012522dfa08030080065301af40800c13fba8001a0800cc77322848040095c64004208114bb001470807e08004cf34d094801a01e640001c080044500cca8800208074dd00157c805493c83c00360801273000e90809a08000f10181bc803e080c775004f4080300804faf007ca080a80801ec7000730801e08327e3000064800c080ec4d00025c810008a1b3300002480841b36cc01f8393b64004e08010f103d96880200a19bb3000008806c0800293016cd0803c0e978800580416b8000e1c767400b80801fe10e19e4807408018eb00111480b2080c23f0001b08044083cb3f00011880129e506c00720804dd7000880804608010850443648254082e1270005cc800a0db4380014,
  0x80145902a20c809cd0a70400de081afdd000938800a080281f003e9480620826c002ca080c57500380c80660800e953d406083c099b2a0001808005ab05ff308010081a02d00081080720af85400060805999000360805a0ad3dc00380804f810241e4822eafc16000221af334004e0800eb72f4540801808e15a700003080905b0f50001e2b590c007e08008c3ba904880181351980038030f08004c241f8000480803635000750800603b4b40084055b54006803a814001e080377f008590807c0800511004de880140a2f50003c0800acf393628803c0803d1f00c74080ca0d5b4c000c08009070ab624819a08000b5080017b01d4a100160a154a700000c80920802ccf045f10807c5818c801e00802911006ac88074080017f018d30806c0e63a8003608002e3026c24802a0818f370001d880460b112c001a83d7b800280834c5d0003488036083059b0000cc8014,
  0x202a7c003208066410003c880f40800301077580802ad8096c000887fe140016d632f0006208f03d100001c801e02b510003a08024af0aa604802a0942921000018802a0800dd55a56dc800e0803eef00bc188018080009d08001b70c6339004c0800061080006b397cb100c27fd0d40030080758b0128a480400829ed5000264808c0d8cc40094080008908004a307d2a500b407797c026420aec4005a02a10800060571d40002160018004201c2a400540804c4b03b51c80be0800af3002e508008613be00096080018d00e9848004080067f003d44852e0801c8b023af0806802b1c000300801115020d20801e08154f10005cc800603267800700800577007698804a08059e3001ccc80122e8a00003c0800b5d229388809c080161503e6f080365515dc004608185b10003d880022cd014000a080d6ed002dc08018076230001e0e35ec001e08079d900220880360888c5d0000fc8050,
  0x81f5fd000928800c0802d490005f08004080492b0394c88006080026b120804804a08215050004b8810c08030df019c5080140b94580394543ae0000e3a2a0c003c0800a6720e2ec802a0800c61007e38802e08000c708001193a587d003267e238001e01e2e400480b8c5fd0000048094080268103d89c800208088f3000680801c0806f3d00a578804a2427bc0012080ada1000fb080760803b7b00065480140252ec00360800593174130801e23e96c004c08000c1036ccc803208022b7014b1880300801f9900c958800405ee9000065e34c4007408077ef000df4815a058bd80032080118308f50c80220abd20002408008ad02a0a8801208017c906af14805c08020e706dd448030d46bb400184e229c00de0804a030006b0804e02f27c005a080c371001c60800c0234f800ae01c31c01ec080112700814c802833abe401f408001af01903c802808000dfd544f480e608071d100154083fa,
  0x100db4003c0804847001744802a098930006a08017b900c9cc802c08021d7035fa480600805bf1014f3c805e081556b0000d88038080097700930880ea01d044001208004e10800557005c610012080010d314b24803c1f3c540502087dfed0000c081040a1b7e3000008820a0802875004f7c805e080e65700277880140800a57027dc0803c080380b0006f8802808040a901cab8806612195c003003723c000201b5f80028052f08003008147a1000648801e080c307001344800c080050309225c802603aec800d2080d5df0014fc803ccbec1c00fc0800e35028eec80120a45400004083b7790000488012080568d0004ec80180809bc5006a448018080f0e9000d2c80206eef9c001208001c907dcf08010087670b0000308038080056501aa40802a8f941400d20800f170014a88052080019908001f30106d5016234d76000d8920f70027c08027c1000f78803c08000e3080046900fb410014080064d0ac7d880a008035170140288008,
  0x80062300efe080a008556003de03f4d402fc0968e2d00001c801c080b82b0001a4800c90eab40002081e9910006c88058043a88003e08068e10031b4801e11b5b0002e082585900030c804e674da8003808001a300b8e880c44c824000da094bd40054308b0400240800151029524807c024f3c0020034c0c0004080011b06ce4c801a0803c6504e3c88010527808002a046224004e08006c521b8088020ac5668006c0800bcb0282808160080006d02664080302bff20003020160004d408007510088f8820408078ad00069080500805047000730802a0d39240010080095f00816c808408023dd004ac4806c081684d002ba4803808096fb000bb48012084cb79000178801e0800b890deb9c800a0800d0f0387188038083ed65000328800c0802aeb013d30800c08001eb0bf588803c0801349004220800cc4fbc8002e080071f00ea24802c0806fb500154c802e0861ead000168803e,
  0x316dc000220499ec0108080553d004104802039cbb401069de060005a0b0bec00202edd8c0030080050b1fe97c801208002ef007f58800406eb20019a0a1b84005e08012231193d080860812973000f34804608020c5032fb88006084b9a30004148084086d36300012c80300695ac001a0ae7d0009608005f32c5604807e140c080120100003d7075a8806008057ef01c8088198b5016802dc080675b014ce081b408005d5009df8805a080037700a08c804815bc94000cbf65140032019d18004c0800049080006d0e5ce1003087c3c000500800515002c208022080c18b000b948008bffedc001c081f7f300048c80e6c4ed88002e080078b06d6bc801e0803bd70092108036080022d011754802c818f8c000a301d28002613a18c004e021370008808010a5002220804401e6f800be01ad3c01826f1a18000608d598b0000348036,
  0x1aeb0c0018080096b002ab480060801709001e90805c080010108001f30a14c9001c0d0bc000540801633012ee8802ab46d5c00140800ec3001a3c809a5a5d1800240801fbb003ba0808c0802d61007a3880b409c6e000dc259d2801f4080110b0c1100836a027f3c000231c5680028547c9800020d4494001e07e718003c0800233080065b00d6a100be08510eb0002c48014080527300065c804808006a104887481f20800af10ff0388060080909b007bb8808e08001df73bc84802a6602b8001a0800b6507becc800a2b497000180800f6b0760e08024080039701d95880e008049970075c8803008008274e2438801c0702c00006080193302f5d4809624d27800f608000c5013e84802603857000a608065f300101480063b18e8003c0a488000020805d4702428c801610e3900042080032900a53c81389049140008080683f0010f48154102d2c02c4107544012e,
  0x806e3b01f7e0801608017f511ee2480900abe7c00720801ec513df1080300802965003570806e18c20c00460802501007d28800eb4a6640004080179504a034809608001011b62588006054cfc00180822aa7000264802c08063c500040c80b4149954002a639878005803e8980032246704006a361020005408002cf0099d88014073390002e4358ac002c685a8c002e4fa4000042080050b08eca480360801c330074d0802a080092300396c8090080024100635480380801c7300a4748016aa7900026c0800679009f28822e080089b8917b480280812dbb002094803608009070047d0809003bf70007e0820cdb00024c809c08000f1090dbc8036080b46500015080121b6b1c0042456408000203b254000a0800305019410803008003a9232ef080860805bfd00256481c824afdc007c61f1dc004205920800141a87f0005a0a7fa40028,
  0x800d3d155058801808009a9c54468807e0800d8706d734801e438b1000320237d4001c080037700b85c80307274dc037a080006107ef4080ea080018d02785481d40b19ec00e40d20dc0094080259700b46c804a2864c000100817905000360803808002410779508010080dbaf0002d080480800239080023b00c601005c08005cb0052788010cb5188001e1dce1400360870285000180807223331c000c024a2c0048080448f00672c805c0802bfd00085480f0432e7400461b93f0001e3fbebc00085ae5840042080afab0025008004049008003c08077cf000a8080662843f400ce0800d8d03888882ca080022d02c2e4817808003d100fc6c8048117dec001a0805387000950800408006f70146588078080181300e6b880421263fc00360800a6f001cf8800208c73a500007480303173cc03c60dd488002e08052c3003f6c801e2234a0002c0800c6d096d888054,
  0x8400bb0001b88082083f85f0000b48018080241700417c806808168c50003ec800c07b5d4012c038dc40036522c88002e0829f93000384800803dfdc00b8c39b7c009e08000bf618730802a8e354c00160b6130001e080457f000594801e9dcd28003608001a50104348036080052900ae00806e080010d03a054803404a25c004e08120790002a080a80800043080004f09ebb10570080a5350003308024080142102cbf8800e080c7fd00086c80660800e170028c0801c42d188005a2fc61c006254bc300040022cb0001e04490400441731ac026a1ecd7800580bc088001e55113c005608006cd0386208018b11f10005408211bd000458803c08234b300031080c406faf8002c818d700088488d6000de080201d015c0c802cafe8cc007e080462500311080fc084453100006882d00e5b68002808035770007c880388742080010,
  0x80049301e5588074202790013e044fe401441fc414002e01d43002040bd5e800a40800337004a808180080316100068082e0081aee7001740803e0805c8700026c808a0808e8d0005b08004095e905000018801e0804c7301401c803201b628008e01b384002408a78c00304aecbc002406788400301d6724006246ae88002808001f701e25880686e1418030a08000fb01284c807a0346f000243ca02800400e5bd8028a08004a3036554803608071ad012dd8805206221400180ccf6c003822f934000a080144d31ddf0808c08034bb003ef8804e08001bb00cb54800a08015c50073f88048371568001408029c3081dd080a00807e01014cd080124f925400420800287006ca8801820b578000e080158f08303c806a0804bdd001c388014650960000c0819b9100039880c09e99f801ce1ed1540486027020006c,
  0x256728008c4ef5c000120800f250026bc805408009496abacc813c06a7f4017c17a644003c22bfa4005a03f9b80006080007f01e4cc801008000e508000f1028f15002007ad2c004e3379d0005e08035b7020ab480721f01100002080085307592c8046080236b001860803008009eb090fc0802ac90fcc007a08002410f57c8802808058f10004f8800601be1c00d813a24400f0099787500002480aa0db8d8039421cc300252086b25d000084815c3c88ec0056080ce93000538801e026b7c000408080c9001b9c80803795ec001ec8f8e8001c0811f750028b08050049ff0014a080a3e70004ac801e0800dc7001820800608025e1004d2c802408027190068ec80d00f9cfc00240695f400385c4be4001284d3f0004608125990009b4802a2a477000127f701c003208004e1006a888070c55968000e0800b110016dc800a,
  0x800b9941fae08006080540d00091c800408032e9004bfc805a40f158004425c3d0003a0800c83002acc816402129c011e56cc28007208006653faf44804a08002f50086e0803408002dd0bb008801e04536c00683ac0240046089d1b3000060808a08013f3000bc4854e0b059000161b3e9400020801d89001c00801c080443f00c978800608096310004a480c8080358f00ce8480186a21fc00060801fe10008b0807803470000900810805000520801e080063d0090948030518e840048080496d03313c802e080016708001f7089e39009c080340f005d608080086767b0000e0802e8e965c01dc46a32400100804b490168b48026080141b002860801608001c100f744800808048550008b4802408018710019fc80240d143400ca0800eed002ac080126d30bc000826e66c00160800139cfde60805c08019cf0d6b58820408004270800755004221048436b74800380800aabbed138802202fe5c0006,
  0x80025712be0c8022088710007408140090003e8802808000df01303880d401ca5001e00f2dd0000608034f100979c871801eabc007e0803a2b000528801e05a21c000c080aac90001748006218c88002a080174104232480ae080016102dd38800805b198000c032020006a080059900864c80080831a7500056c80960a7dd00006109664004c080048102b14c807208002c5008538801204e72c002608003a10e4ef8805419615000302f6510000cb19988001801aeb8002a6a1cec003005776c008202859002226922d401689ae7ec03ce0834b650000e0814457ff380012027b1400ae0306b8001c0800083043b608024080188f004c388032cc66dc00180802665047a748010080803f002bbc801ace7cb000042854c80036093a76500000c80028325f80046601d1c00060e86200020,
  0x800047062370801a081b1210000ac80060804bb30221f0801203eb9400a08675dc001e08019db01f410803e080113903c7e4801c08b724d00006c8006081344700021080787b64e00038021bb0000a15a37400120d864802f4085864500003081800800e7d011d30810e0808ed3001c4480660818b9f0005288014080092f058ac0807204dbb40006136cd00078080411504f060800a02547c002008007db1d50fc801c4a3b5c002a0800683871080803c08011450e7ac880080801f490012e8807201db0401ea0453c000bc080202700236880600800e59033d188036080307d0479a484cc080100302045481ecb232e4003e4308d0000608000bf2521dc80400801d35006384800e5aec38004608009ad00327c80240e50d4000e0be14801180800b29248c28800c0800a75002fd0801e080c2ff002f948002080490d03a8708012752e84000476338c003008002d70071f48008,
  0x80080508a29880420800cb90030ac808208322000aa080654b000cbc83de0804c0f0009b0800c0800a750018b880280806c190009a88024088eadb000060803c08023d5009b58801808462410000488012080227500d7dc8018080037302250c8014083594001e0800329027980807632d60c000808001cf00a49c801ccfb844009285d0d8008208038e1014c04828403e2dc004c0802eb101779c804208002590bb800808a050b4400200800455003a8480340800c2504fc74805c11663c0018080063d055714800403f6cc00020809311010070802e0801163018ccc80145759cc000a0808e1f002058804a059f540078041a4c00100807759006edc800e0800a8b002948805a080b9f9004f1c804608044090331688042080034700f12c80c808005d100ee0c83960838f0f0001d8816c05a060004e08000ad0d12a480200b9bf3300000480820800e210063c0801a080489b001a0c80d2041b7800b4080bc330099808208,
  0x5ac7b000020800ce30bca14806a08001df0d597880060a734c00260800e3b028cc0804208000fb080013901665501ea0800f470025c8801404cc40001e080033b00be7c809c08031c7003254801c29ebb4007e086a79f00019880a408031b100dff0808e080045d00356481ac05a8240010080028308002b301bded005a080b82d000c18803608c707f0000248002080337f01b958810e3026ec009a081b27d0009a88240080478300085881b68ce62c00d2091e7800380351f8009c080023b0f7cd0804c01e70800260c235c50000048028080246b0029c4800e047fc000700800b8903c66080062a590400080800e2106698c802a197e90004e0802fe7000694800c15a07c001e1f6d00033408000a713b7f88026080189b028904800a0578e8012e08007610c0134800a056dd800c8089b5610000c88012319edc003c0854b17000134802a2516d8003c0816e07000eb080369b8aa4001e,
  0x60b06c00180800095080089f01fabd003a08002957bf6c0806608006b9cb0b5c8108080121d056b14801e0801d41015af8800e081dca50001ac80d0083c4d900003c80c6080051b0b61608014047e18000c080017b37942082e808006f1004eb083640805c29003648825408003b30250a0802406e588001e0f034c001c01c9a4000c0f3b1c0006080013d00d98080320943cc002a089230f00003880c408007c918384080dec6e3dc00140801d7107b124800a080acf9000348808c8500700082080038f01629c8002080710501aca880302e01080072080083f0097b480060468e8000a01e384004a0801d5d000e508090080010f1d543080460327cc00480800c5f006d7480900fde9c006e07e2d800b208003b300b2a480b00236ec0240080f5f90018ac80460801a93000d38806213b65c003c0800db746d52480be080e375000330806c08001fd3f6ee880ae0800dbd1e9f6c81dc09e8cc000a,
  0x806e2900644881d4260810004608000a306c45c803c044f4c00800831747000154800a080004707ce48803e09844c03d26aaa68002808073e70007088050080012501b78880543959c00006080078b00382c8016029358001e0800d010030e4801e08005cb0becb0802a080075500d17c801208000b31854a8806c0800c2f014dc080b40386580018060ee8001208005bf009fcc805a0805a7f0164d08012080103d0078b481580802b990009a4806008222a300053c800a080241709e5988020061ad800e2886ee4005601c5c801da0878b40142080224b000b40800208089ef00d1cc8046080003d08000a704d191003205654c002e03369000421bc42c005a0801fe70012d88054080047f080051700a89100660805e27001d4c80500b76ec038e08000670334c8812c089a30003c08329e10002588012bf61cc00500801ad50807348004080059f08005b3003b7d000801e62c001c14acfc0020,
  0x8010911c245080a8080011b093000809e02e93c00160803a5b0110b8801e0809805002afc80662522d003200800f6712b170800602dd8400b408072110017d4808e0642c0003e01d60c00280800371715614804408003a102ece4804c981d14000e071be8004c02856000140ab9d8d000008807e08060d90027048060175fac001e080002b06400080160266040056036a58007e089edc007608000bf08000df53154101b0080844100036083b408000f1080032903f349006008003df004338801a08156bf0001e480300805b19001f0c802a080150b005a70803c083e8390002c88006080010d08001f7012765001c43283400484c1724002603e438000a0377ac0014080132d004b4c803c0835e8b0006d480e2415a400008080d44b00011080520801c3d0013bc806c082239100054c80080de224002a080033b0a7890800606bbcc005a08005658e96908132080c8b70001c4821c0a598c001e,
  0x8eebb0007c080d7b10079f880088e3078001608000b52aec9480aa23ad28000a08fc7750000248074054b9c021c080160904f16c8280080017f00a9bc8038115484011205e2c00074084538001808823d300003880727967bc001c0754a4005c82ad4c00781781cc001002a504003208004cf12aa608168080a175006d90809a964bfc003c081159d000444800c0800b570036b48054080036d4ab86c804805fdfc00f208021410013f08076070404001e0800557006d38802c08040a30069708196080c9cb0001a48002255400010c082b457000ac8802a0af494003229d6d0001e081a70d000134801e02fb58007892d6f801aa22c4bc01da89e6c000580503700180302c7000aa32825c005a08022f70a3b0880543f0da0000a08001c108001d300d105003601ab20000808dbe8f00005080280800c0b0043808018,
  0x8002e7078ea081dc080089b0bfa3881c008014bd0040f8823c080c41f0067d08010080078b010d10803c1d72e8005c09b2af5000020802803ecd000260819b7900053c80280b01e4003e0658480030d059f80066080058103dafc801c080a13500756c800808059ed002d2c800a023790003c39acf80006a8c90c0038080013905c314803c0800de50c0a94819250c7e002040345c80022080010d080015d01478500261bfd780028081510f000bb8803008000c508002a1023629020c082399f000980829e0870c5d000054806c080039701ca34805c0800c9d003c04801608104210009a8805a08019db0a2504800808058a3021be4806004b40c017211bda000420854b0b000084801a0800dd54d01988054080020b0598c0801c2b2b8800020800ffb0e8cdc80ae08003350eed9880220dce5400d82a6dbc00a40214f400160800bb94e1a4080cc080050b2608c8803c5e16d0004231b84c000e,
  0x8000e9014394803203a8080060a7c788007008001f34ddbb8808c059330005814f9a0006011f9a000b40319380014a7165000300801d41019070804c09f487b000018806e08437d700021481b40804d830067bc801e08090c5008268807e4f3224000e080017508003e5013701003a0802519000cfc80240efacc010a1901f0001c080078d01a4a880020a3b6400100810ca300030c806cc4158c006e080458f0021e0817e0800d1f01d0c4841a05a4b0005c080c6a10009588058028668000e08005030873c4801c10000c1020424800235d4100004daae88000e080009d0d0f9c805a01b4e8004637707c008a13a2680062465394000409a7c4002a23383800442a95f000060a469c000608005570ca26880240806b2700217080180805f11008f8080060800d0f002bfc805a05f3c0001e082c3d100071c8066042f08022c,
  0x807dd5002a18806c084fddd0001e0800e0800923cd6a4480040800359080061f0076bd003204dfc8002e121cbc00140804e53011c8c805e080009d080022d08809900ce080538300d4b4806408000ad21b7fc80181b5d0c001e08016bd021468806608001a34906748098654d9400060808dd300eb4080160802af103816c802c0801f3901391c80180800047080062f03d2ed00520805579019938806c080acd900c570802a08026530024cc8266080010f1d9db0829e2175fc01442be48c01320a5ee800e011ffc800ba02159c001c089a89b000024804e080239501f2c0800203494c00421d126800fab82f2400ae080071f0051a8801a080cf8900016c80364dd42800300802419014ac8800c0801da50020b0803a0812c49002094803e0a84a0002e4a3424004a08005abb71610816e09741ff00002c80c0032b54034808000df080010140534500160801945023d1880320ba56c000605dd78004c069db00012,
  0x8009e3697494801e08000b501620080540448080032085d3110000a48022080010f080026b06951100320805215000d6480300801639016bd4804052bef40018023c7c001a08002cf01a588801e38d40400400801ef700c41480720883495000048807e08ed7f900002480d416fabc06e407cc34009a5c88a80090088ed800980cae580004362b5000141223a80028080a5dd007cc8800e056abc002408011450037f4801849b1fc001001f884006611140800444fd6900028080001d0ca0208018080044902bef080140800eed097618801c08025b10084308008023200002ec8774400244a5a4c010201d388002c02270001a4396f6801a408008f90245b086d20803a1500040c802a0834bad0007a8800aa5e934001e08004092bced8803c08806d50000f08066462834003c080004706ede4801408002a103c4648028078ef4001e,
  0x203b9c0078080462501719480fc08000fb2a556c8058497c34000c7cdbd400868d0800000a0800089070b54801408075b900179c804c0807beb000b04806e0800313255cb0800a6596f4000c1be1fc00380815a690000bc83d0024f2402a86acc9401de0a0068002408014b703654080380800445014ab0800a1fb834003c0de66c00aa0e5a500006041ce40070db6e94001a0c5c300004247d88005a0802e9d0039fc802a080493d0009c0802c7e6a88000c0809ac3001270801c0800c0700b508806e08012290a7af480ae080035f556660802a080019900ff5c802808000e308031c804208138730011588054080016f097e9081289ab640003a0800ce30053048194080420500038c867c08276b50005f4801436b38c00300803f5f000f8c801e080102111ac88800408001eb0083a0804e082b37b0006b4803e0801e0b0025b8800a08098c3005ebc80261c2ef80016,
  0x54abb0006a080ff9d0010bc805a2950f800140800acf015340800644d704001e0ab9079000008803c0806c6700058080240800779003ae8801808e8561000038804c080062313cef080200276100046082288300117c8074636ddc024068fe6c01540953640236081081700039880ae33f2ec018a0c48a800200826cdd001018804008005810e8a88800804db580016080051b01ed7480080b012c00580da37c001e87924000d255995c00a20803fcd000c78801a0800359004534801e2a2b180054080008959684080520800fe90ac9bc807e08004cd4dd96080200b4a60000c03bc980012c16b7400dc080021d08003b900900d0398033c740262291c7801b00800d55003b2880740835591000050800406d728004201c584001408054e902c45c801e3891400036080217d0026bc80040800ae73d9af4801a080092b00d628800a5131ec00a4,
  0x39abc002ac0b460004e0804e1d0024cc8002144680000a08cea40026080210d040e20805811e8f000240807aa1001b48809cb309700020032830005805550000480800ddb001a10803c39b9e8000608007cf00ffcc80aa0813895001a088142080050300819c81ca3e7280036abc964c0032092558003c689770005208fafdf00002480920802fdb000848803a064f2c01e2080043f0bfef0803a0800c2f002514803c02db4c0002028820000a080254f02097c800241e298006073cc78001e0800af3004b74807003e4cc00140d2b5400b208060d900342080a208026cb01f464802c0801acf00c53c80042cd4ec0038080226306d30480360e31a0014e7fe8ac006008011a12c47bc8066080025100dcc8860c3a00e0005a08082310003cc80360f3d80000c08172a90000a8802601a4ec006a0804be30019f8802c,
  0x40572c003c080009708006c501f73500e4080908b000b9483fe08061c7000cf88012080159100ae7c8168080015d0b64d4800a08004c71358708038705f2002c40800419012f88800615e4a4000c08000e901a7d4800408001010800115034d1d008a08024af066c7880440800ac100d430803c080a4d100af7880287120c8001e08af3eb0000b480300802d490005f4802a08000a70306d880660800d1f018234801e080728f00255080de08cf203000054807e03379800180859153000048801808043a900037880500803c17000688815408015970072f0832a080203300e0f480380851b450001ac801c080060d00321c8014096d4c001208003b91273e88004080044901c1a0801ab54bcc0094080317f01ab2c80e02d3b54001e10af78001c375c300008080146b03c08080e825b570026c12e0f80046035fac0002143c6800de0800a8b048524818019c0040010080ef1b00179480ec0800b7b007e7c810e0800f950aaf788082,
  0xc6bd00032284cec002e08016a915d1d08018080023b047fa08002085ac9d00013480d60801a9302ca308018080010f016a408006080de9d0005f4801408071d1006e2c8028080be93000504805a057f48006e0807d9f0007fc8064538524002409551a900000c807e080044f08004810050a1003e080017f00c3d480701a3ea4004a080595700449080660a14c9f000014802a080c2ff0001708012025c4c00360801a7d10f100800608003d73b252c80520800a63001710801a3bb0ac003447afcc005408003b3009804805405b68c05be080025100a5d88380039028000a2ee69c00320801a35030c108064400a5800420800115080018d07bd2d002c6de04c0060080e0e300134c800c026d1c00124738d000180808dcb011060802401cd68002808000c103739880020804945000bd48024531c44002802c72400662c0a600084080008b694d888012080166d06aa7c80020801223001f7080ee,
  0x2065b0002acc8bd4003c0cc54c00541d86bc006808158c30001c48064a4e70400aa034db002640410c80076080045501989c823a0801a2f0c001881d05eea88005a0878bfb00011c800c0af724000a0a834800d2022794000e07ac98000608133d30029ec805801e5ac003c07a9dc000c08e3d40072082d0a70005e880b40888b0b000090802aaa9f4c002a08028310008588056159ac4003c08150a3001abc809a0a3f50001a0802af1000fbc80040281ac00080803413001acc803423586c0110080363100267481360800c2f00d23081160807e9d000d54804e50cdc80034080007108001a30ea2a140300800013080009524bd01002c10000e901ded8801c08002b32630d080140804771000cc880060800db7017fb48052c003780080069fb8001e0801f7500b29c804c0833e4d00006c831a09e5baf00001082f2c4866c0080080016f591a64808e,
  0x628164007e2033d0000e0808cab00040c807608019fd011b9880620287fc0078080137b02f41c8138080074500376482d0c09c3400a2080015d0556a0800c080044902a80880640fc9c000140a03d3d000008801008008dd001ba8802ac289bc002408000b550c07c8078080310300063c807e1da0f00036080348b01c8fc808c080021d00ebe4827a0801ec10dcab88114081b4190008108138080008b0800425060ae1000e529d6c0028317604000608023a70126d880080800595021358808203f21c0086119a98002808046df007518810a0af7ec0264080c91700213480902fd9140006426cb0002808000e90dff20803605b14c0006981d68000c088ca310000908020080fe4d005bd080cc080c09100344880040800043080006dda3911010a08013bb007a0c816808018c100139480ea08007ed3f6c8880b208000c702c40c800c080a2890003e4803204317800e40622f00016083e60b00008480ba,
  0x5bc8802fa08000490b4424801209b0b1d000010801608699cd00003c805408069d30091a480180802fcf001254806608007b5db0420806603fccc007a080008b032fe0805402c24800ac08000490aeba0808c08013910318f880220804f670023f48012040b6000060b4b64000208001eb0634708070081ed0008c082bc03000448811e0800c6d0107f48122080006b0800355031e8900520800ab504de2c80720863ded000090805a08057050152c480f0067374003c0a7ccdf00000c800e0848e57000088801e08ab44001811ea5c003a0dbdf80444080b50d000840822e080028346d6c4802c0800b15027f648022029b98002008040b700c3c8800c080002b056570801207af6c001e0800641007490802a08086d1000344801607fbf000ec08bc603000028806408000e5080015d069ff10116080044f01495c80ba01c3f000280801a2d003a8080060a8ffc00300287dc0086080180701323880e8080413504def880c6,
  0x801fd3003f1880f00800e4b0d0608807286a2c4003208006fb04db608012441c7c004e0801b8300652080248cd248006a629c4c02e80818e6f00048c802434d7e4042c08410f9000054806603b718002c0800be1006d90804e080f88d000364800c080d94300745c803604b3500084080064d0040d8803c080297504c4f0805e990cfc0038080251300233c80480800dff04355c804677356800060804adb00180c800e084b6c5000220802433f4b800240220d000060800515059eac801c080e1f70038dc806e0805bc90041b0801016545000140d4018005408002770af840804808055f300c490803c0801615000fc880cc0803ad5001c60804e080a5110067b480f00806fd3001594807039af2c000e080a5c5008c0880160f35340012076a280002022dbc01260800295006278804c08002cf0087f0810408001a50bc81880160800a8500510c8080a1674c031e0802659018080803c,
  0xbdc724008214e5a80044080017f3df750802a0804c7300108480b208002f5076cf88014080329900cd10804803d300006c080220300cf9880cacb7bc4002612be18001609576c00ba080002b08a6d8801402698000d008002514fc56082a20809c67007964803066cb3c010204cbb8018a991b6c00140927ab100002c81ea084f1530003d8824e080594b028844800609d780001602edc400122242b0000c0830ed70000788020080ab730003f8801c1116600008d0a3500046cfa3440144080083f003dbc80de0800a9300984080bc0805227001358808a151a4400720801ce10600d0800a08002f552d5a480b00800e0900150482ce10000650fcfc0835c45d1f800660809efb0001f4800a080264b005e38800898289800221b558c001408025cd046e2c805a080015b5354c8801c08002390e5ec0805a0808341003e94800251153800820801c2b00bf94807e,
  0xdb6d0000a15bd9c00020c6458000c08045f702048080242fba78002e0a767c00aadbcb98023e15bb1400a201bbe8002c234f50005a080210d007ebc80cc0849ea700034c805a1178b004d213eccc000801976c0022bf8458001a0802d9d00a0b4801802e06c00180800a7b04744c803c2b98f4005208020630bd678800c02043000200801cf901db908012343a44004247d458003c0800a670053b08016785424002a80fb50002a0803599003e64803c082d9eb0000cc802c0818c6500013c80a043b1a400200808c7b00a49c800c08000f1117d848046376fc8004e080268f00846c8036080058f00be8080620800ec30032ec800603eed00010455610032608054410048948012bbdf200006078c04001c065274008a2f0d78001e2f51ac00b408023f90077c481521ccd800042,
  0x8079f3007524800e0d0748004c77b470007a56ba6c008a089295300003880a00800fb5004ae882c008028f7003718806c0800ddb1ff9f080040961c8000608014bd00be8c8044021ae400180831a2d000574801c08014cb188db480260856d89000080804215b20c003a0803071002ce8801e08016e100d7ac801a1fab480028080075701a8f880500e8ce80048080160900de0880287954c8000208096310001dc8064080f8350001748062080041906d8f8804608016d91e2e2c80660803d7900a4a08008080e43b00023080462154e400300801565088e0c888808046d5000cb4805a0801cb500606080620800cb30158ec801e0e79a0005a08034c902851480121b29c80064084f000014025b08002408001cf2a23908030132070002808001850156608050031dc0003008003fd0042e0804822f090001c133878003606b2a4000e83a1f00052080010d10abbc809e,
  0x7519e0008c0704c8003c084c96f0000d08022765c54019a021e680216080742d00290c807808075f50110548016080006103b1308036028e6c00380821491000124800a080050b00372080720800cb522767c81a609147d300005080340805fbd000498800c54d9b000920d1344005a538ec8003008030d100111882aa0800bdd001cd4809008029650043148132080bc3b0027608014082a4d300020880181402d800a81e9e18001053d4f80084123450024c080314303bb088074080aced007e70803008173870000d0801202b55c001e0802501099610808408037d50034288096080d6870043b4805a0810bf5000c28802e0803a63007e0c8042189eb800da089fe1d00001c8058105c0c000e0801da50033e88028082ddaf000a98804408015c102c7d0800680911c001608000950f29b880720801ca300699c81320775b0005008013df000eb0809a484b84002c08010910e9f748550,
  0x80ed3d005cac800e10b388002e9623ac012608026b300b700819a08083210002b4807850d6a4023e08107510001208230257e00001c02f7d8001e08001c900cbac8026080028101564080a2085988700017c804e08001370d2b20814e08039dd0014c4801208000c5080015d1cff21000c0800d55045d688030080005308002330c2179004a08000ad5426d480302bd1ac021011c59c017e080d661004848802001ac680006165a9400289329ac0018435c3c00060804043009240802001f7000034080006b1d758880180800b113cc8b880380801307007f7883ba080041b0109e4802a0802209000af081260815e35000284802208002392b2a20800c080e4c7000ac8805008050ed000c08808e080a4ef00027c801208002510094988012093766b00000c80060565c8001e082a18b00009c808609e2ee700001080400804325001a10803808009a30743c082d4082338000c159d800036025d34002a0308400090,
  0x80332b0022d0801608001af320904803c080260f09b0c480540806fb501155c8002080a897003b60805ad96ebc001c8c9814000c0ffce40012080007f09e5c88054080063d02abd0801a668684004c20d7ec00360800c95002fb8801a080e807001da4807c080166d037914816a5c1e08006404ecf000320814cc900044c802a4a69a8002e0f5db4014c01e1f40016080037300ff48800206cd1c00cc09871c00640c9a44003c0800a67be3344802a080139d00dea881ee9802ac0118082245d00011480b008020ef0033f4820804f95c005008012fd0284ec804e3bd610002e069e94001e3920b80068c8ed78005a0814705000f7c8048080bb4f007f9480ca0804f91039f90805008000b302b030805a09e8fc0244452544002a0800c5b05eda0802408021350488288068080118d0063c8803008933800340800a3d18720080120e880c000c,
  0x5fb6800200812c7100077880420803b53002174803c01e464003648f5c00006080a5d300095c801808000c508001fd1c252d001c18117c02d28e4cd8006408b1bdb00006080b00800871002980800603764c001c3d5c6c005c0800761be4234800a08001a50119d082ccb1d7a802e810302800ee081b487000084800607de20001401a858004201cd3c001c0803d1901c1dc80260800071025490801c0802cef082ff88024100008907da30802410d9e80002102f74004c0cc99c000e0808ff9000a30800c081315d0000e880d208000c704fcdc80100800a390419c480186f0ef4008a71c5b0000c0802ea503ce5880300800de5001b1880080801b25000c588012080e0d500136c8096081a20d0000b884bc4e25000046a88f04002a08000a7067e6080121ed6ec005c08aea8500002c801e3518d8012c0833a2d0000b083122b67bc003491134c007a,
  0x5918c003a16011000020810f1b000a6480520800047038958803e4cb104000608002a10132e0802a0800aed00ac348046080cec9000240818c06edd802f40246c0000e04012c003c0807efb00065c803608003fb03b3c0803c08069710004b8806601aa3400043819b4000e0805cf9009aa8800c080f69b0016408030082064700112080060c09ec0048186f14002204ff80002608000711ce9bc80289ca3a4006e08021f5002ba8802a04eb5c0090080025f4309b4805e08c35800f8080035903cb1880960800e2721785c82340ad164007603ba18001204905c007808003fb031d948086080028d0136b88036080149900370c80360800f590179908042160ccc002a0930f8004608def1f00003c806c02729400386fa0ac04cc080295d019f4481b010000c70c279c803806278c000401986c0054045b0400781cdb8c002a,
  0x80202d0086ac80240819b910001ec80900802c9304d6048066019f20008a0861e4000808044c9019dd480120800d5500ce48800c0813b2b00014083ae03805c011a0801e170062f0800a0806ebd008a24801e6196e0000e0826d0500014c8004080033d00afec803008024dd0255e480bc08003fd080064100739500240a2194007654855000088b9160012408004d5063138804e0802a8903869481a408000b308005b3014b2d007208000e908002690396f10008080147500a48080640801a9300d998803233fa9c00ca08027170159c0807458112800526b66f4048608009432cd28880120cbd0c000c085145700003c800e04255000ea080016f0192c4800c08005a705e5c480220f9120008c0c549800180800d1f01a1c88010129528006e08006df5270b481125ec188019e5271fc00e430ea6c006e0804b310152488052080118301230c802a05a660000e4c3cfc007e0809e8f00e9d88042,
  0x802851000bac8062513f70000a08004fd0243848060080119b348c248014081eb390002b4800407914c00240801af300ee4480320810ca300016080046e3838005c08010fd009620803a08003730d0bb4802a08125f50006a88014095270030c080061f003448801004927800189d1208006006f3d800480d7d1801340803bd7032410816608000b512f384802a065e50000cd1b6080038041c38001608052c7000ce48054083ff550000e4805424582c011a0800065063768800c08112a9000420801e0816f0f0006e4806e08017b31485088006b25efc005e080022d513b408074080444b00221880160822025000c6c8260080e83700010c800c080038b02303c803490bb5c0020d74bcc004e081e007001a30806c080283101137880780801159016e68801c23e23000c208019310022848190083cd2d0001d480c808022210030ec817e204f60001211469c007a0800b57013828803a,
  0xa20b2f000008821c080f3730004d0810219d5ac004e0859c210000708022122184001208ca78005408002f5080055d00d0810024080021d856b7881b208472f1000044805a080a2950059e0800408028610146288072353f3400c8027544001608288850000a88434af375000580804c4b000ea08018080017f04e990800c0809bb100163880123dc9ec001e027438001a1848c40306110b88000a08009ef00c09c80260801675000a78827acd275c002cbd875c0048080010d0abeb480180c555400120b0d2ad000008801c081002b005af0802a951354007a0eee3800121ee7740016025ba8002408203570000f080a801e18001aa07053c0086096410100002080220800a5700347480ba07fde800363bbaf40042b6fb08003c02220003b005b5a0012c04f59801508013880004111c60000c080059500ab48805a,
  0x2ca1c00640c9f3c000e0803d0d00b230804e08005ab0a544c80b21469d000500802275104a70802e0c126c000608122ab000258801e1bffe400260bf7400006084b3ad0002a4800403f9b400a20800c83006c48801266780c00020801f390033408052080a2a900471c805a081439f00046884bc0803b5306def0800608007370071ac800e0804be9001ad8804c080134304b2d0800208244930000ac804c08189b30001ec80020803e7701bdf0800408001250261788162081692b000174821e0800b113439d880b4080052f063ce080b8080022d021db0805008034370445f080060800dbd068984807208a8d7f00002080760eceec004e08006170236b8804a31e814001808017951b9bd480e810dfc4018e083a547000068800c08084cd0072b08096080058100517c82261d7b58002a0d3a4c000c081000300423c8056557e40005208000f115a6a4801a080174111d4a8802819c5d80098080f97700593880c0,
  0x8ae5d70000b0802808000b38427008060080358d0426c080740817d0b000388805418deb0002a0808a4900fc94801821182c00100470f400de17ce50000207c3040018080ca9f00109c803402ebe4001808070e500c50480f8080006b08000df0400e501660801ab1000ac883a4915f80038e04c79400620809cc1000460801252841c000c0803a630137a4800c059d4c0066080002b08000950ef98100060800c6d004a2480161089a8001a01edb4000a0800cf7003600800c080022d050208802027bf980030080de83004cb88004300e40004e2fc2740008080018d00bcfc80300c7bb1d000004802267ee7000080801acf0013608046192d8c00840247440078084aee700006c80626cb3a800400801a11002298801e08073e7015444803808000a302685480d2cb153801fe50378c00dea63e50046c080009508004a902f179002c0198e0005219986c0044,
  0x802861000ddc805e080008b97f3e08006080022300f59480b0080480100166c801e0943455000028803c080008305bf40803417c9b8002601a234008a0800067067c5881740835fe700005080766b6ed4020c1b34f40060080139300b1f483c62fa74000ea31553c0016130ec0001e0803eff05085c803c08003b9782e2c803008001250c65048024080059f0ee17c80240803c850052bc800c2babd400261e1568010e0804e8b003b24804e080118d002c0080720f637c001008f4d4100005480180800ef907ef0c80060390c000240816b3b0001c880060921b8b00003c80986ad4040070080b7c100044480300e41a4029009094c02bc080035504afdc803e025fa800160479f400240a61f400061392180026080c3d1006a34801c1d51dc00d28604c0005404768800c815b21800880800e6b02ce9880360998c1d000024809c0809929001be48002,
  0x8042d3007e80806a019dc40006080009d04cfe0803045c0c00068080151f02d2908258082b6fd0007c081b0084ae0f0000e0800402e5a800420803bff002afc803c080004904f0a48006080663b000c3080180ed1e0000e763bc400041695b400020a87f2f0000088004081018100171081824aae9c04927957a801080e59a8000a61f4c4007e2101f8002408000e9023be080780800257059010801808001c902c7c08012081d84300078c8012080011500ddb880da22e35c013608000610a111880e008001b10d56e8806c0800d1f0035c080640a4f8800300e3778005c08002c51e1ae0801208015bb0014d480362463b0000a36f084006c080006709b94c80a45465fc011809f75c03de2a027001320800ae50d6efc802c9fdb7c0024080e09500175c8012085e4bd000128801804a548003497b45000120e2d0400300811bc300012c8068,
  0x8003554fc000802408054fd001258800a08014b703da94801e0834f430000d880060810e530004bc8102080a129000f4880b40800371080055d009c31005008007b508007eb0030b1004c08004e10800515009e8900240863b750000308078080002f05da80800608029750066e4804808016d3004974801405407c00240802173042884802a080093590916080360800313012bd48024080c99700466480c04b5f2c018601bb6000fa080116f0052d482ea048d4804029a524400c408036e9000564802608002ef0112c080048853180024b5d85000780800397072000801a0801c4f004a2c805e08000e93353708002080178d001c0c807006a974006e08000c108000e3097c91003001b490000a080041b00bb44804e08000f1067a408042515ebc00240804db102c664806608023530053b880028151940040080615b00eb4480360800d810070c88014076310015aa46f7c009008015f7000fcc82ba08011c5024478801e0cd3ac009409eb440032,
  0x8d36000180801e070e2a10801808000610800445033e41001e08c70ed0000548018034d040020adb6ac002873f34400300814bd3001a1c8132082e499000180801a080006703babc808a1a78f800be4915d400cedb25a0004896875000b80800133018ae080540827c250005b8828208027c1044b7481da01c14002ccb05fb8000a03537c000e1dfde800720803a6d00f52c800cca3c1c00a8080443f037c9c800a08eef2700001880500804fa50198f8800a6cf57c0002749e60000a29232c003e0510100052bd4a4c005008f9e0b00001c800608000b3080014b093801012005bfc00046080124704d16c801e08012b3090f4880500800377052448801608002810075e4803e159670012c36ea0802740804219003cf081700802fdb00c65080220809841000bc48098a1d364025e080033d004a60816808005d1010090801e04c4b4000428ece40026,
  0x800ce5011f688066019ea4000a218aa80038120598004e0800c2500af6c80ae1ee1e0000a1820340066400e000092080009508002cf03172d00162baa3000c008001fd0800335009631029c1da658019008000970188288024574a1001ec59e18802dc080004f08000e519770100120a4c7c00260800061056d70801e8ecc2400360806a3d0004a8801e0802a970005bc804c01a4e4001891cd34003822a74c0004030b04006c08000d3080013904c6450014070ef40012080526d001b988066193034003c0800f4318b7bc801c0386c4002c080692900490480064b7b380010080503f00d698806c0801df900f5d080aa081d18f000634833024fd7c05281ab84400c008077710009c4802a0807d8f000808801c08596590001e08054080078d0024788024126510002a0a3fc0b00000c803c080402b001c8c801a022030000c10e02800b2054ce4002a,
  0x801541025cec8086375f880112080f7f100044480202876fc003a0800bf52cd4508024080161b2cf2088122214264031246bb80001251669403d0081e6e3000084803008020e3000bac800cbd4e3c002c0800ed1002d7c80ae096c2c10000108076080058f0030fc802c36b48c003008065b900038c80103199140002288ef8006c51a7b000780800049080038b035301001006f4e0006c080010f08003df00f46900120e41ec0062098420002e97ef0c0012080201b0007e0800608328a50003e480140241cc0016080099b013ec0800c02d588000c01d6d0000808057470098008024101398000a78dbe4001808010bb009504803008640c0050038f2c021a081f65700174080500801d4b00c8608004bb65a8002a080a8050005ac800e080b0510001a8801e0800fa7000f4c8028086a7f9000024802a080315d00976880cc080264b002310803008002810069908014,
  0x81d59100009880be085aa6f0002ac805c2fd46c016e080246b001108806401bf300030033510004808003ad008520800c097fc8001e08019ed08907c804e08121570011d08044b7d2680078c7187801e40800ed11ae1d0800c08001c1b82f78802610109c00100800fa10037ec8018387fcc027e050c8002ca080af99002ee480600800a6300247c8022ac2438001408020ed0901c0806408062ad015468800608001af01890c803e08686a100013080465df6cc0032080e4d300068083300d20e0000a08021a100bd6c805608e7359000020802eb41eb400180802a4f0009cc80300a88ba700000c804e0e17f8000e7294c4003a0800f0b007ab8802a0800685052614810208013670e7e1080843a68d802360804d6b01052c80fa081737100016880a80800edb00c34880fe529ba4000a104bc80002080aeb900056c803a0800dbd6a06b0801a08216490001fc8024080364f0139b48010,
  0x8024af0006e480682f5e3401900800c950337ec812c0938c3b00000c800e405cd0001208010e70f83a480820804fff00034881fe080a3af0038f4803608081af0006c080385fe970005a041c44001e0451a0004e03deac000c08013570ca9cc803608005095f1ec0804e080025903a504803c0f1934001e02d0100024080004904b808802a08044f9009efc805408035b70008cc8018087bd0100013c803c08004ff00686c81920738200090327340004209eee6d000014807c08000e9028b0c80080805507001a9c801c04d3dc008a0310c800180800a630030d88044146ef000280800233015ea080481c3ad00104076f880300080098f0020a8801e08009ad00323c8052080cd81001cf8806c080085f001ef08012097134008c080705701ad64800a0800eef0027c0800608050fb000c548054a44aec00d4080151f05026c802a02fc500046080083fd9592480060241c80068,
  0xb7450007808003130080a08012080cf8900051c81dc05550400344e89dc006e0800301042e0081b60ca84c300000481b42fafb4008008546a900002c80600c1746f000004801008a81310000248014081b619001c04824a0b79300012084159f00059480600804de10005348056080ea7d00230081061abe24003ecd14680094024cf000f00c88b000120804c1b000b0480320800137080016f06f339005e01a09400140800a7b00fa9c804e332e4800a24b723400d80801a170018c4802808000fb1ac55c8044d8545c000408089c30005c480da080d4dd00046082e2019a24012c02a064005208000a3080023914dde1002a0bd054008c22f75c00ac68c0c401f403c92c004c080006708007c303ba25000e8c6bc00058080010f07d07080144dd44800880802b9709f64880a208003cb0040ec803e08052a5014d38803a08007458b7c34803e0823a47000148804608002ab0098f48174,
  0x803d75000b94802401c94400140800abd03785c803a080008b0800161019b79002007e06800f0080183b000b68824c2ea9c0005e0800f4701f43480969583f801ce1d17a402e8080555b0093fc8096be8b4000d80801025057cf0800801fa000058080001f20fdf080680800653006e808024080025101c3b8802a16e38c000c0801795001a44808a082a7fd0005a8803a6cfc3c00140802d3b081e8480180800a85180334800a082374300019880c8cca2e8001231390c00a00800827041694803e0806c9b001178802e0802629000744821e0485b000b20a2954006211cc480066b2ef94003a4afb9800b60801afb06499c807808006cd098a94802a04c358021a0800283080042d01728d0018020574003893254c002208018d10665a0806e0808f2300244480dc08026c30068ac810a08000ef0800199053549006408128a10002d08008080b3e10001608040286f2000320801f510241248016,
  0x15cdd4005c080198100490c803a0666780054080046901803080a208002ef0cc9e482ee08000fb08001c11a0f71004a020b640042029ee800a809162570000388058080035f1f696880ae24684c02ea0839511000118811815781800f808034af062c98803c08001af046310800a0802f290377c4803836ac840046080006106f2a080300800053ceae4080980818ebd00085080040820f27000198802c080006595417080120806fb501afcc800448eab4006e08002c50424d880a6058c1400e00800773002cd481d21e28c8003611e6a400c605160000140b2568003c080017b00ad60801e0806c590030148064028f44006e080035fc660808384080333500185881327a52d40010020a3c003667f4e80084080032b14c5808008080189d000d908028038fa0002008000f1035020800c08007e104688880d82d01a80004080051728a1308048080465d01908080ae2190b40024,
  0x8044a50448a4806c09a5fc039e08d5d8002411d280003c0354f8001806f6c800f04bea6800429a26440070080364d017d848150094bfc018808002cf00611c800a422bb000620378bc0016080c1bd000d2081100b2dc0001632dc54006258f370000c0825a750000e880602c382800160813b790003b480b4080080505c004800c23efa400600497dc0020080204d05b8948426080049d505600806408000a3041ef88050cbd6e8003c0800049111760803a120c8400800800161080017b0d7b05012c2cd634021caf01cc007c0804bf7003d14801e7e31f8000608005cf00369c800c0801e07011ff4804218fcc0003803a730015a08024850823d4803c25e75c000802729c005a01bce0005a04634c009a4dcfb800060804e9b001f148018080042d04e7bc800628845000060808447004cec8090,
  0x800fd3004670800408018e506e50880021e7cc40016080006b080028d039df9002609a7cfb00001480ae3bd730003a08526f300008480fc080e6ef004a3480360338b8002a0800355004ca4801e08001f394db08808408059b3004b608024c33a68000202f13400400800dfd003abc8054080636d0058ec800c02808c000c0811395000e64805c3c28e400281e48cc003208002dd005750803a0800283084a7480d20800a81001d2883eaae921c003c3570540008798e74002a152eb8005e0cc9b403f6080002f0e98208008c539b0000c7b46a8005a0807ba900028c8028b44fd4000c08022db06d14c801a080055d38f158801e1664e4003c2f984c003621a3a800420800f6b164fa48030080a3c70001b4802a0800a97257510802a02f1bc0006080021d01687080b80814507000240810a05e034000c080499700e5c480400801345004794801ea15098007e,
  0x800ad90bca088010080035f4ff2d8800c22d85000200805cbd00395080100801f970043b080020802897039724800c0807a2d001174808e070458001e080115900d02c81c80801e49000ec481b2080462700b5588028033dc8005a044184000e07c318004808007f71237e8802221e1e4000681e1d80014080491f02134080b80a9410000808064150007408132080042d06903481b009d15c02140579b4000c08020c502991c81aa08004cd03ed78806e0803f3d018c2c80180801e0b111284801c5e6374001410cf9c004c191b2c00b61ddb480046080015144c33481b2c933e8002808052270058c880d2045144004e0800313019bd8803e1ec8540010082414b00119480f0080a09d0001a48096053f70000e08011690510bc803a47d84000440800955002be880663615ac0276080050b25ca00822e080038b05425480e40821fc0174080059f002fbc8162,
  0x90948001e0822225001284814a080009d01b288804a12e084002208015c500ac2084fa0807dcb0088ac800a0800b470047e882e2080006dc86f7c80080c1376d00000480040803b9b0169d48002a3599800280801d710111788014080011908001cf011ec100108ea76000260804a39013d8480480801949090c7c80c0ab33dc016008000e508000ef23465500b43498e400080803c5b00a1d4801c08005ad0078b4808c5c16c400220260280024142530003e0810aa500389c804c02931c00320800fb5382328801e01a534034e09256001140800cb900200880280804c8d00bb088048b0a678006008003290800371018a6900020827c070001048036080002f108748800610f324001c0805789013ee4800c080473900102c800c08029ab063ffc80f808023dd01a05480be080015d01cbd884220800cc70063dc801e0806fbf00ea688010127cc8005a08003c705a9cc8042c19cb00012037344005c080e84b00017c8156,
  0x800935001e68800c23cad0008e2af12c000c02642400560815d37000af0808a0277e4001e08004072404c080460ee47c005a080029303258080c208014bd0d1ec480fa080268f00a278806c212eb0000208c6f2900001c804608004cd11d4e0800c0800655b3299880140800ef901dc20803a097b76b00000c802a32c83800a40954d000c40494880036026544007ab70a4801728ad98c03b64672d800fc08000b3049720801e08033d300066480a60801367006858800c1a8380005a080021d00792c806e3c7df000041d53680050353c68007c07539000383a3d20011e035fac002a0802923000db0809e1a417c00040805a1f00063c801208ee01f000018802a0802d1d0b88fc805a0801c27007ce0800e08036ad0801d4801e08078bf001ef8800601a08c00ea08000ef01a048800a12741c001e080003d5e87988014567a900034,
  0x33e5800080800e9509c478807255cb74002e080038f080041b00601900c608453f500032480060801d5d0107408018082bb710001508014022f78000c08bb3bb000050804807eac0017e0802c570052ec800808015c51d9bf4801c080002b08003710b20d500260802c230024508064082d289000828800c0803d730020d0801e080099b00b16c83de10e078002ca4a6800006099b74009a080007f08000f109a5c1000808004271d7fb0809c0800ceb5afae88004080036d1afd3080f80800bfb00140081600800f1702a3c08080080025f008d408058080174117ea1080180418e000380803ae100089080062568bc0040046fec00ae083328002a0811ddd0006248056224098007208009891cddf4821c9918ec0468475bdc001c8c27c4001e080472302d8e8804406cb2000a667afdc006c123da400481ee4cc00720802441007398800e05482400ac09bf5bd00000c8042080011b3891908044,
  0x6edf58011a08009490026e48006080f8c90016a8800a06930c00961cc848000e106ba4001c081a30f000264800808003df003bec80f40e895c008a080164f084ee8808c05485000b252b00c001408004b100cf1c80e40a26bc00400814075000594815c0800557002f1c830e08004811084d882b808014cb004a688016080013701154480440d3fac0054081002b0047d480060802a01002b908064080044f0049388032353b24004c0309b400a8080045d0b9904800c0800dff00132c8008d986ec005a081e5750017e0801603575400a8080102100750c801206234000088898b000820800eb1044ae4801e0c74d000c26617ec022e0801bc5021890815402f508001808138eb002a78803c0800443273cc080380802d070009b0803c6d0ad8008a01a12c0022080009d080016104c5010066080664003c081297d00384c80f001c1f4006e08002c522ff0082ec,
  0x8000a3018cc0804293a314003e036a40001208001f7021d7c800a080ecc9000ca8801829e63800080802273003bf8801e080b5a3001844802a080326f008e28801008000671585388122046d8404c25d5f300070080013308001a50361510012080060d1694948056080217d024760808208016cf003ec48006080023902e9508020240d9000881d5bc0002c080337f007f88802a080040901126c8022019a10000c080011b08007c9011b990026080064900afc4807c089c1c0104080138700b35c801603abc0004408013ff003158811808004d55e37e880620803941019f64801c6c641400600805eb70009b48068506f3c00280800151080026500fef5000e080017504e73080340985569000018807e0801a231a11d4800e087d3001de98c2d400923daa7001780804541019bc083060800329654e7c800e08004ff18e6788024080457d000d90808808028d90087c0802424ae78008402c6d000080825b5b000320800c,
  0x803b2d033a18801c3380700068087b000208a4109001980804a5d001a40800e1fe4f400183572fc006a080e48f000ba0802c080033b03e948804c08007cf33039080a8081eea7000720800c0801f7b00e028801e080157d19d79c80626fe8b8007008437050001388062080010101388c808208001af3efa60801a0800b932c1c34800cc2016400040800b6f001524807808016e500aa04811403d11c00260673a8001e38e66c000c08006c500553c801e0801a35025eb880ee0848a3d00009c80180801aab12548485660800dcd002380819623b6440066192bb8001281c75c00080f93ac004636304800e602608c00483f6d6c018608454e10000a0800c598f480024080026901870080900afee000340821e4d0003d880300294a8006e3db7fc002e0813d2f000420802a01ea14001e0834de90004b080180800dbd0a76a08074b19068007c,
  0x800b7b0923dc802c0800d130e08ac806008003a10b8ba48006618e00001c080049d01f0088030138288007804d6e800a4080011b399e9080420818c970001f4835a019c7800041140f0002a5434440086b3ad70020208001fd03903c810e09acb00002080753b0001e480c408061c700092480121c0bc0000c080bfe1000258806852e6c800400800f0b46531880a40839dfd0003108060080082116871080220ae00c00243876cc001abc6b300046072fb4004a02bab00244080020b11137880b008000f108dd1880e2080010106defc80a20804d2900198080c008025ab001b0080140800269034bc880363eab24004812bf9c000408003e528389c807408013af006fa480960878fe300014080180815869001af080820d9944000e0801a51012370800c0801bbf0067e8809007511803ba01b374002e093618003c56db100030080c7cf0003308044,
  0x36516c01160800b6500c0b8802e08000bf0800119117c85004206b02801766b5064002e0e1ea006900800175080052901014100146c0748002e080015b4f71e48008027944002211b39800a2095454f00000c8044ab074c000a08cddf500001880a8081e0f70007088002111a64007e08008e1872ee88048080004708000838a19e9001e043634000c0800427167d04807008018f5005214806c8e12ec004e0800d815a5a00801408004093640e8805a080018d08002f5013f25003408004a31a814c803008009f534146c801810000d31bafec803207a5b8001c8df75000060800a97002754804216d700007808000e36e7c30806c080012532bf3883a8080004f080024107b6a9005a0800377006e1c81e608001b100904882f609c254002804d34c001208498d300007880320800a7531063c808a08008410036508028080082922cbc08020081100001849a8700010740130005a080a7ab00605480320805fbd001b08803a,
  0x496f0800440801e071a38908010d350f0017401a5680014668aa001cc0530e800023f1294054c08003a900476c800601d9e000067d52bc003c08000e90e5e34800c080006d14e304801c0811cff00120c8054082b5b50000548030080008b0d74e480204c50c4000a5feef000c207f91c00224c9008005a080cd570024fc80b0019cb40082080185500237080543ed9480030080275303dab8805c081abff0005b08064080003b0800565047599018c6589b0013a17c5340030057ea402e808989c01f07cb99c00e40a0da9900000c815e1e6e4800180801dd7002e58802405a11000180848023000080803c0802eeb0033c880120800fe9000f8c8016080030502a6d8804e08c58c002a04aa78005a08031ff00da1c80560227f80040041fe8000c0801b4f0cbdf080560889c0300008c80460804a570124088048c60d08002a,
  0x8010b1002b80812203066400a80805eaf00095c80fa080397d010e4881a60736e400c63d2320000608036370007b48004080738d000a4480260800c0007608032f900306c800c04f34400723682f80024023190000c205c6802120803d03026f9c800a0800a85016d40802a01cb3c002408000c50b60948008080059f00484c802a031c4000042ee4f80006080108505114480300802ba300fedc81a6080007f157e8080300800a7500242081120801b47004f2c84bc0800fb518e36480140cc3640006823ed0000a034b840014096a92d000014801c0814e6100018c80200800815120b9c801c080112d39d86c80f21ff180003c08003f502fb48801e080094f001dec80780801525008aac8040080238f01c5cc80140820d010003a48058101e1400069d9cc8006e0801b371ab6e4802a08017b900359880120b9bedb0000048028a7d624002a229980002c20a1880028,
  0x856b4025815567401920800347021550801c0801e7110e408809204c76c0004500d54001484a07c0052080014b00d74080a45afe6800dc080152b0345c0805c0d90a8005e08008dd0081cc800608004092ce5c0800e2ac274000a08000a7017af080560801a89021cdc803a373fb0025424b60800242800002beb518c01608003fb37c41c807e0801591060738800208001a303ba4c8022082814d000cf08102036ce402a6080013303d2c081e8c674f0001808083d7000ac080060803e1100100c80480800955a5bbe4805a0800a81005c30808408dff8000c1ec650000a080091d192f2480060a0050004e081ea45000b64800608002f909007880066a03740054075eac0042080000b08002813bd21100a208004cf0147cc8020080691700c8fc801e1b27b0002408001cd347a88807c0800b891b4a1080300801afb0540f0807a0925f9500001c8150ca38d401024edeb8022c,
  0x8001b19847f480a608028bd00c828800202a3ac004e0800d8d0020088004080006d08003710f90c100140800655002ab88030076b98001c080004f064c80802a04d8ec000c2e87bc00e00801e2f001894802a08006fd019f00800463e568005408001bb0a98f08006145404001a40637000180fe3e00022080169f04c164800e697280010e080cb5300217480300803b23001c0c80cc080d63100110c80d217f67803c697fd7401ae080038f06a860806cd3b498006603690c003602811000380800c250029e0804001d820009c0800a8b04bac880020eecf40048080060706349c800a080015d012600804a080df87000acc80fa085d88001e02adec000608041f9007ef0807251a5840014080d37b00019c8018080023308005db007a9d0082a525500084080006b08000891099f901040800bcb0dd1e080c422b528006e899284012402427c014c08004d5082cfc806c,
  0x2b67400180800a9900bae48032080100314e4a880180807ead000218842008011830066e8808a08000c508001b701bc2d00120815065001310800a030e94000c2cdd2c003008018d1152ebc80180801ac9021924807e08007eb04a088809034c5a800060808f7100092480480810975000dec802408000ad305844804a0800047040cc080300802c35000be080780af55001c208000ad0e895482ac080485b00ff0480ea08006d301064081a80879bd70000908024080051105dd08800e08001a500e5b4800a86374800120804601003f0c80080802e0d00f54480ac03654c001208017b3003948800c6d1af0005a0801ad5007f44801e3249c000bc080008b08002c50320f9000c08001330f23f080040943380006069d5c00b60805d6d012410801c0811d3500016880aa0804e17000fdc808a0801d5d003cb0810008002bd04c7d083981107a0009cc2346800180801ff3009818800a0803d850078848024080c17b003ffc813e080fd990016e08236,
  0x80055100405080360802507000b4c807408005db002a3480720801115004fb8808e020e2c00260800da3404b7080540a7cd630000088028559cc8016408732a700013081d206e81400ae1304d000b0154b50001e0801f9d010c2480640803e2f00cb1c806002100c005a0807d3b00070880ea040a9403745632b4011808008f903326480360800251c71c40803c08002bd03655880023cf5fc002e235b18000e08088fd00109c8004080006b112fd4801a0800137080015d00ba7100240e8af8000c01edd0005249860c010a080c04700872881b00800f4f11945880fa0800d210167048002358ca0001004d58000360814011002a548090080095501cb6c801a088d7ab0000408114080004308002b32478b900906e1f5800ba080023b01ab9480c008080ff00146c81ea058a1000328efd6c0010195354002a0800a63d22f58803c35142000c2cc4d4400060271f00082,
  0x4d8cc0010080030100d6ec80666d903800020803d1b0010c48022080121f0177c0801a08005930034cc813c080004308001f308bb3d0026174308003c02fc90001e08027c1051fdc804244cb30003a68d3540128080d3150022848060030e3c00300852ec1000254801c08a0840002080092f03371080120801d890985e4801808108d900019c8076080004908000595e635103084ced60014208003ad09467482a2d391c800044513b00038080a35100aca0803c049fd800409da80800840800e95077e2080121e405c00060800cb9416bb0800e0c496c003c088039900004c80a2046e38004855b7a8002842ac68001e081dfc30000e48240080052f02a21c8158022214013208306f7000058811204f734037a0800161d153708006acdd1c0010080b71d00020480380803c71004844800448390c00320585f800b20a79c400061799580024,
  0xbe8dc4027c16549400cc06e05c000c080075100574c800a0810543000138801218660c004e08001c1284da8804808002ab04dda8800c2920b000180f49e000200818daf0000a08052044f640002033e0800220802e0700086480f008007bb23327480d4ccec1401c20dee1804542e8c00000e0881f110000d48030080bd9b004024803408028db008544803e04dde0001c038d780002144d6400280803bd701185c803c01f08c002608002bd00a07082d605b82c00468780580056080ac15000694802e080103d0d5cf0800208311170003f4807e0803445010550804cb1dc6800140800e17001eb080820800737ac4b148054211a340066093fa800d4080b4b50001d0801008003137e20d080060a285f900000c80a808002233e8a04804208000e505ac90809008003050085b08170080002b054010830408049df00d7b8820a244af4000e0aa54fb0000088042,
  0x2b4a00020a86520000a080082306c06c80240801bbf04941c801408008db4406ec80465ffcd0001208e5d47000024804a0800c25002b2880161e29c40056080135d0037008034082d08f00079880780821f7300013880120810d3500012c803c080027704bfb4813e6bf91000320843de900010c8018213b8400d20800281005a5880060800f4f079084804208009230022b883ca0415ec036c0800515009894801808002ab00b2ec80747c28ec002a080246708db90802e02e52400141ba81c00100a1b5bd00000c80080c96dc000c082df5900029c80060736b8017a39edac000a080009d7c2690800c084a509000078801e0800295072eac80681a6ce4001207a57800460a998c006c08648b900012c80e60801c551714e880be08001af09cc0c804a051f0802040b8d80036a08039830017048006081bfef0001e0804808007f70153f0802a08008590f9f84801494eab40030,
  0x8026050338c48098080856d00031480600800f0701eafc800c01bf44000ccaff24000a4c7298006601bf84005a08022e50066d8815c080038f00888081be01a49400d8053c5c00649c8e4403922b56b800ae06ea2c001c081494b000654800208153c5000df0802a0802c87000724803a0ed10800e40806fbf0111c08014080067f05ea3880040c18f0006c0803a630014b8803ca419c0005c0809053000268800a08aeac002408011ef01a70c806810691c00120865d9d00003880660800c1102f794807e08000a766a7b080c608003f50073ac81500805d550088c4806a0822f37000690801808069bb01df40805a08099f1000b1c80ec08005b3002a1c80284dcfc4004e0995b890000188018080035b06e8c8802408006df067bf08032a59e2c03a82086fc035a1424780034081eb5d0006008042080310300fc6c81040803dcf0009ec80344dfa54001e080059f0030f08078,
  0x330c4000c4968bc00be7c83f0005408002b308003b90062b900800801a051d1f3880ba19fea400420879ad700007080120810ad70000d4800c0828b970000ac80243cac6c0054080f0e900685c800651e2a8000a08001e702709c8030080050305a7748038080509f0316c480640801cc9000cfc81220800be9007228823a0802fdd016ce4802806b7e4022a08004a30076f08010088c13d000030801a20d1f400e8080b8cd0030548012a681c8000285a22400242d4fac00546fca3c0012080112d007990800c080031301898880700806d31001ae880120801e2b0015e481c80ac7940326067f18015a196eb4002608007e103f1e8804c0450c00062080673f01a1f4801e3bc840002a0801d39000f0480580806193005fac80d808000d308001193aa3c5007a0809521000a28800c0804a39042b0080240ec8a80096080004f080030112b1ed00720349580016180864016e080031311e860805a,
  0x3d8ba0003c080050307a50880080805afd005048800402dbd00030081fd3f0000f080680800a8123d3a0802408001a300a34880664899c4004c083b7d900048c800e9f4988018403fb10001e01f4dc00cc080b82100848481ee0527e0039c024cc801b009332a700003880640600c0014a083de3d00015c80a408002ef029e3480de0918d09000028806407c920002a20526c00200800ed101c324800408012730015fc80180269c40024082b8710004a4801822389c007a08002f900702880220800b471702ec801a0815f3d0011f08006080565d001ff4801c080aeb9004c8c80144d304400160800a1f09b6b880127d001c007a08002b3385180804e080015d2fd23c800408052430168fc8102077da804804e5ce801fe03cda4006c0e5c2c005c0892a97000074802a080019908004cd013c79000a137f4c004a080170900b0b0806a080100f062784800807b0640024,
  0x801727059034800c48a74c004ec326d000062882ac0044080019100a0548042080033b00b188802408e27a1000010801808043a9014b60801008006d33c570083f604bf6c00f62a9d9800ea17412c00200800b2d087e248052019a100020023990004e1bb8940030394784007018534c004408024d7026b24800a168bb8006e08dcfb7000014800c0808f6500118c80065478680054080055101eb30802e0801181045d7480a4389f54004608000a301c1a0801208010390018248020048fc40024082a6af00031c8042080c0650071508030080002f1000053058851002808004eb360000807a0ec1ec00060813adb000500805a08ac8c015ccfa20403a608003a102dc78803c08037d503db908008080078b02b0c080700800e4b001020802608004cd54923c801808139b50018048040608f940002082df8f0003208030085bc1900008080720801a11124e64806401a01c017a,
  0x3fa54000a08005d5247008803c082c43500006080080800ffd0041f080ae165484001c083d6330004d484bc08005cf2aff54800e12d418004206673c0060332854001c045d8c00320800757002ba88024080030503014080f4c0ce5800de07173c025208049d3001c088080975d480030024428006408005bf40f0b08014423998004008197330005b880060c7344000801e5a4000698d80000302d1520006c0805b79000cf8804e080bfe1002e0c804808011c3017cb4802a080564d009788809c080a1b70008f081960827e9b000cfc80b0080e1970002e480f0080028721e42c812408057ef004014801a019eb8009a09ffb3b00000c81d60abc4410000088070080cbd50006788164435620000a08012313b6dfc80182c81c400120800c2f006b88806e045e74007008003b306c4a4806e89fc2000d2428c9c015a080014b420e28816a5675cc0088,
  0x8000498172ac8022080e747000cf0809008002411214d08014080207d03e578818664a4f401aa0803109001058808208005bf00c9fc80ba0800047067890858a0801da700119c800608b3f0006c031d38005275264c002c0803aa500212c80180383a40010080089b01472480061821000030d77420005a0d5924007808001bb09c08480600815eef000c5480320800f2909d5c880360b8d5c0034040974007863ab0c00380828a8d00042480300800a9303a61c8022080153721210080085c5f30006683529401a408042dd0005a484ea0800191065ec8802630db2c0040081ddd100011480080f1acc002a06b1280006081473d00014c8016795720011a08000ef0a41fc807e08008053dfad0802008106bd000410800a0800a57001be48036086929500003080900801b7f1a70f0801a8720cc0088080f241000b04806c080003b0558e4802408000a702a98480504d591c0030,
  0x80585500840c8014081745f000d7c80700808dcb009054818c59ffc400b60808dad00ac8881a20800c9d003cb483380b8cdc00064f5448002208904f10000e480a4cff76c000c031024001c0800b9305f0948002080091d002e18807c0800c5f7d0520800e0824209000e14802a0800c31003110801e25f2c400e45d2aec00a2080026b00cd7880161b1a7c007408165bf0002d480ba79c420001c080857b0003a8802a01ca1c0030080009703549c80600877a4001408f38fb000044807225fce8055c08005ad040cb0800810c96001720826189000c8480420800d3d00c978809810f4c8002202337c000808009230665b48012080277308d1d0802a08e0eab00002c80120438c8003408014b7004ef0806c080138b0e3f58802a08026c905e74c80f008017f304fc1480602f36ac0002080030101f720802a30319c000a0809b770002b880060809efb00330c805008552fb00005c800c,
  0x1b8d200054082c3db0006088030080758b003308808a27a2f400641bacec008a08007bb02fa18803c03cd500018100002569ed0080080a4290000a0d9224006608030b900bcd08020080035f58cf908076084494d0001d4800c080ae6700087c80060800ceb0021c080021cbb0c0046083c3b900009084020800133080028d0404650036080118100ccc0802a0801faf1418048012080166f003078803e081bc910004948012028828006601d80c006006663400360800df300d7b0802801e4e0008608003350aa6748006140818001008005295232a880ae230cc4004e0997b00012ae7824022e4cf83001fa085a8c007e2218c0015608001d3198bb4808e08039a100d6f8803c080ed55000480800e297424004230b9e0001c3aa5f8010e08008290bd41482900803d3700e8dc80601c5a64003a0800c773725e88026058354001876058c001c,
  0x7aa57000680bb96000e2080553d0323dc801805adec010a09f0b8008a081079500011c803007e824002208000ef5d3420800e6f10fc0034d0ba7400360c4bf00054036228001e08080e100084c8090a76484003808ec4530000348064080738100087c840a08008f502626080340801e2b0032e88008524b28008208025b10732b4805c0802fa5002a5c803a80215800140279b000240e09d8005248d3d40242080cbdd0004a080fc3f63580028080004f22918880ae15575400d808004c700a62c804a1b1ec8009a0800be9004d4c80243aeb640012080042700f8b880622d274c00e4080273700793482ee0469d000de0800dd300970480120248f0004608283d500078c8096176dd8005608221db00055480100800c1155341c800c08006fb9c74f4802a0815a210024608024080030534bc78803602c2d4001a07bd18030c,
  0x80009d0d954c806a08049970063608002040cdc0028080380b00630c801a0819ff7002228800c40c540003c03ecd8005a08001df009fc4804808000fb15c9dc802410e83c007809655f500001c80d224779803ae080002b11248480160802e6f00f66083680800bb7095950801c08002cf6069a88048040cf800240811a25000b40800c0802ee7000a9880486c60a8009c0800bb90041a0800c08002390a0b78802408246a7000d80800e080311908ae8480b208002dd0d4d0080663f324c0032871b70000a0935ac300000c806c6bd4ec002a080020b00ba30802a7bf48c002408015830032dc801426dff4007c0253a4000e13b328002801a7780056080025f08004490155750036080602f0006108106080349701629c815e080351700c23880a2080025700980c83d21707a000be3396cc001e07ad78006608062170002c48032080064d0106e88060249f9800a00800f6b06f8e88024,
  0x8e6a40002420dd38014c080ee0f004420804e08003d108006a300455d005a0800ddb30a4b08034584508001237cdac0018082854003ea8e438009c080048b03f1608030080006b0800191393c41001608170db001dc4803e08005bf0027e88012080047f0062d48036028358003a0801f7b111aa4801a08001cd008ce080a602625c013208002d715a3b0801e622c4401440801fb500251481a0080103f24a1e481ba08002e30981a881b00218e8002684ba14002485f09c00a01e0b34020c082b793000374801e1b9610003c1640f800302b27a800284d677800200800e1d04c268802a0c76c4100000480240800f590c6764803608dd55d000040804e080061f05818c80760801a3f019ed8801208016af0014ac818608007f702f118839e080395b000fa480a018e85c001808001750228fc806608000a31dd99080ea4746840024055a640062080058107edd0801608006b9005e748068,
  0x312e3c0192080484700132880960800a7b248494804608012370151b080a207b3e400360808b57006a808042080205f01d4e4801802403c00682f198c001202ad28000a08001070112ec805c05b64c0010080073704a7848038d0606400248d1f6c003c02a3dc00760800bfb005f1080200d471000161f14b400840801d69013bcc8044aec7b401721be370012208000350c3f2c80940800305839a3c8068086a1450000bc81ea0801639046ce080ea0221c400320804a8f0004b88004080006d026e20807a080df130002fc80220c65b80018080092b04bfd880aa01f2a400e208000892fcee08002081a915000104804e0cab80000608001cf00f28c80100686640032080040704f6f0802a0443e400e46a537400cc0801f4b011e3480fa0800a81006138808601aa1c007005823c00c008016550051b48480080045dcfeeec80082f36bc0046,
  0x8029470b46348022061c98000c0808fb3001b30805008002693a6970802851c0c00072287394001a0800e75099ef880543ca880002497c4f80036c7e9dc001e080092b090e3080429b54ec003008f7151000034803608137f5000f408088069bd00014080017f00fb4880062e8c940022ba1248002c080157f0057e080c40542e803fe08001a328882c8346aaef5002b4080027700c508802208134b700015c8026a0ac18001c08000ef73f6e0800c0200b800380804d8d02cbe88010080007f01cf388012889524001e40f0980008d6c018001c387ab0002a080025f0800337006a2d000cb048c400240801625001b54801a080594d00f1d880180393b8001e05ce4c001e0800083124b4080240802f6f00bde880cc080061700b3e0833a08000ef080021d0234e50054080018508004690291550054080132700de84800c033e1c00320802c39002fe0804e0809d010019ac833c,
  0xb26b0002008082b10047f0804c080b9890049f8801408e57000660246bc00a801c85c033408064c7000984819a5748e801600800065065dd88030080141b0017b8802c08009c70b51208058080049d08949080a45ed278003a059ab400383d2964000a08001cd0113108084080191b00b748807abf1d4c00a6089ed2900001880560804fdb000d04801e15c7c000cc6f1f780004119b20001a081be99000164807e08041cb005510807c6f07c8012e100001d2947e4805ed54fe000140804e17000728807608005f304a004804e080006703f390802608378bf0004fc86e2163320000e080010108001072cf29500640804e190009fc801e050e8000ce0802b69000604801c3bd534000e0804bcb004bb080120877f3f000104804e0cf230000c08062d500f02880820801e4d12807c802a08000c708000d31c842100380878827000070807208bdf89000094802e0800a39002010803e30091c0054,
  0x8011a5000ce880c00236d8004c646c200432080028302f7fc8008082f1c001c2cbb540014ba8114001c185cdc002c0801d7d000efc804808000f13432a4804e0805df100121080460802b3d00591c800208c4f97000080801c0800ce5011bf88038082e115000aa880462a50ac000e3f43100028080060d590ca0803c239aa8008c0803acd025b50800c187648006a06426c006e56943801a20338dc026c0386cc0022083457f0006d88008080016100f48880220f3f9c000e0803a15012e4880221000bc002a19a8e000bc022e38001e080080f02212c803a080004708000679fa3f9000e02c4a4002e127c8000020805cc30047ec82fa897698037821c7180010310ed8002a17190c001806402c003808004ff1985fc802808009ad29e80c80120801f750009f0802a61559400180aa9ac000e978d100070,
  0x8004b117c4c080300802f270259e080501462c00108ac3c90001c0800407004a28800c0800d810092a0800e080172300d7a48022022e00005002dfe000340c0108000e08130d900045480be0800e277766a0804208031a900174c80fe0800527005620804002f0a0006c0800047040128800c0807ead00657080920802dc7000a34820a08009f707a91880f0047ba801660808f4b0009fc81c8084471f00042c82d00801feb000b948032033ae80042080c22f000dac802a08057b502de20800605807c0046123f78002a08039dd03e6348026bdb27800ac0800c9505cc10805008006fb00a730803c21ca2800840800ce3003710802e08004fd004c14800c453ef40072036a68007e08000b508001b10e25cd0026080808f00eb10801e9c22fc002e3de018005003ccc80294d08a1000460801e3d00e19c804e0801bef0013c8804e0801da702e89c8002082cb3100051880340800e71009b408044,
  0x800bb70584d080780800d03003fc0807a027c740010080035b030c54810e08005510069308060084e1b700003080680871873000100802e175eb4007e01e8e8003e082b58300014c801c100004f22a22c801208009c701389080426b59bc000e6f4f70021c080ef450010d8800408000c7343890800602a4bc004a08016d30440f0813802a5e0045c05cc3800900261f80018020fd8001008004c1006558801e0808f590005c4801e08000710c4d40801808014d50014d080860834adb0001e4802e08000e91337e8803c0803c010005708078030cc0001e4875e4001e0800dcd00f67880660802681000924805a080032b034788802a175c2c0020080456100070480be0cf25800080807d330091588030080022d4af6c8824608054d1013dfc80640800d850177fc80120801c81001b30803c0800b15047fb8808c08001750166c0808e08187570002c4812203316000b40803d6f0009f88490083478000c,
  0x800773149ca480be08057d1008d18803c08000ad0648c0808687a15c0040080006b0256a4806e090119b000058804219dccc009608008dd49a0788154080076102568081e80a3f900006087260b00004c805a09f5e2f000010809a08028130044c480060809cc1001230802a0801169004fec801e0800233080040701d6a100780800a7b028f50802c08f8f0900003880b80800049080022d03cdc901b02d0d9802fa038814000c08014cb006594800e14ac2000220803277008a6c804e08008218d3600806e08003c7080091d0049fd000c0800cbb0a5cac8088244ee40020422c8c0030096d64000408152950012cc802a100000d9aa70080120800239136a1c812815250400c00991f15000014808a0b6318500000880f670cab40546064b80000408019a907b7f88036081276d004644804e095f10000c1607b8002a0d9cd4007e080366b0082c88014084995b0000a0803c0800151358798801c035e5000a40803275004918801c,
  0x80023908b92081b803b47000a808001d305a0208004080179b0ae528800c0bfa00009208031ed006c5c803c08078dd00ee84802208209c3000ea0804a08993a100007c80420cb4c8003a3f65f40008114c34001206f32000046063d8004208015910084fc807401ecdc007601bc00001e05eee402640801b8300ebd4801808002ef0e6214808c08009250018bc80a609af0802c60800fa701d6a4827459f784014a54192000200801de1002f60800a02e95c000608021b3000f00801e0805efd00af8c8050080033b32c3b4805435268400060803dc90025d0803a2edff40050080006d08001f303cea5002804bef4000215d1c8005208002410897b4808c46d404007e0800c6d0046d0802a091a361000014805a3a71b80036080963b00b3fc806c08120e90003dc83700a22040062087ac170000a0800a0800ed53bed048026080002508001370de10100521897140014,
  0x868e0002017faa0001208008bd0060c4801e1dbc40019608061550173948002080e131000230802a0523ac00a00803d91060f9c807454a034000a11fe800066080006d08000a30382d500d208006bb1e933081ec2fa408003c080360701f44084a408040eb00d548815224f764001647a7980050080018500c6e8800c0806ac9000ad080100802ba90038108020709130001c036f7800142eaed0000404114800744acb4000dc08000df08001251bba79003808400750000588042080019101363c801c04fcec001a08076550006c8804208033470320b4801e0fc058001c03cab0006e8be9dc00180265540070080264b00597c8036186e58000e0800529022e2c800c5acf7c00649a2834002c1661a4011e0800089172f08803815b828003a080c18b0088d4800e1e311800c4029ac000d40739d802101530f8028c,
  0x802e93000d2080128fdf9c001808000b3080010105925d001a0807ded004fe8801608006a1010e3c801254a548002c0f0b30003a0801a9312c21c806e081205b000320801c08009f50456a8807e1c001400bc0c895c01fe07e2180030694d0801240801f85000930800601d42400200223e40120081ff8d00019c80340800d870c73bc802694819000f031f1b000be720c9c00604d65a4000620a648004835f14800bc05eba0007c019c3800080809ac3009c98808e0364ec005a0828da1000b88800608002f908003c700a1f5002c0802501004ffc804e030838000a082d763000234803824e02c00dc036c3c01fa080059f0034b8837030f9d801040800959008090807602bb54000c02eee400082514ac00600800a7f001c64802e019e00007808000293beb30817008004a9003fb0800c0800f0d0077c8800a080240b0dffbc8012,
  0x9217ff00001c8010688f44000802f74400169d23a8000e08005ad033d6c808808019cf0efa24805016c7a4007608001af033a508038082b97f0009408012059da400420ad6080036080152b001a5c81720daaa800bc081284d0005f08054080024b080027700bf39002e7b087c000cbaa1f400300800a7f08550c80120804e95000810844c08001a34153888124080016719dbb0807a0cb86c300000480640a0c2c00e4054f9c0054496884001e0800aed267018804a0800e59056f9c80220800281019b30808a0800ae523e1dc800e080207d0d74e080060236cc005a11e9a0007237c154006c3feb1c0012080041b1007c0800a0800223080094f006d7500cc0804cf1000e348078509afc0234080026501b72c80501b023c003c2424f40048c7b0dc0018080a2070005248012080017b080025f00e0c10030080009d128c2080900800fa1016dc080f0a7afa000b408004b1027868840c,
  0x8000e308005cb01560100320803a2b0127e4802808018e5000dec80565a0b2000180800101016a50806608040a90045dc80240800f3100215c81a40800047080014b6475e50054080078bae382c80c60528e0059208001e7a9a79c805607b530000a023ea400120800bb706fdc8803c0800b5d010260805a0801c2b003204801e048ed0007408047390028588006043f9c000a0919f8005408000a7032ac08032080051b13321c807c18e93400080877c3f0001548016210a68000608000c7a2d314800c38becc0026084cb8007009f58800120484140072080045d009570802a4e87b4002408016ed010194815c0816ecd000264803808a8de100002c80d00803cf701f71c8050053e4c00c408001cf07b12c820008004e100385480b20801343059460800208019b10f814c803c08015111c99f4806426262c0200080eadf0020248178081a02d0007a4804a08d3e8001008467a70002e8800c084120000e,
  0x2c1b001960803a8702e14c8668080e917000af480280801e6d014a6c801a08083e90001d0801008005ab11b6b0802c24a7f8001226432c001245317000301e169000cc080d405001a4880161b7b6c001e038910003601e984001e054a6800600dab080014080160f003ee0801e05a2ec001e0801655005c1880ea057764013005c55c004e08015b52abef88026080098f20801c80064f7800001008002bd075120800ec14f7400106dab8c00c0080052900a83c809809b27c007c08260990000848228234f240252080467f01990882a8080045d36c698800a23016c001a08008bf00749080902013d00010080001f08002dd182311002608b367500001c805e68ffb80014070900006a0c57cc00f6035940000801db3000120800d21009b8c802808054eb01b2c480487a28fc0002080b32700035880880804679002aa8800c,
  0x80002b53c820800e080a2910034dc80360907713000038800c08018671023408066dbd93c0042080028d0f62f0800c0800455c6afe8803a0c996c001e5c5428004a294a0400880800065164a6c801a022f700054082c77d0007e8801008024c50a0158802c26323000c008009eb0182908064080007117d3d8803608c6dc0056681190000c09450801b60840e130002e484ec040a9c00161e3288007e09093c00668a390000900287a000c607caf40062acf210005201db4400320823545000bf8803a74e35c0026088f32f0000888090080258001201af2c016c08002c595460c8018080005312ce948014814dfc0016140f2800300800805171b8880681a7358001c08020c30c8dc0800ca5be38001262cd84011a158cd0001243a904004404e3c400180802089000a9c803c0800f4300202c8096,
  0x38fa30000262a19c003a0801ecb011ad8803e0800161141a048012082aca30003f8801008000a708000e3036f49000e080153d0847e482c838610c0026080012501010080420800dbd0010dc860008002a508002ab0280b500b414ed6c007815598c007c080016100a05c8018020b44002a080cb710038b8803091b3a800321b0fac002208000530901e0806007fe600054080127900d6c8804ea3929c00720802e2d002a18800808003b378a568804e08002d706f98c801c0802cff0230c48042080074b4c8db080da208db4000a080002508000c153adf9001267ec2400020941e00052080ad5d003c84801e080003b054780800e08237f70005fc800608044f9001088804c080020903714080023c272c008808001a500867c801e08049000060800c4112f1a481c802583c03b05dca4c04ae221b38004e39399c000c0800713080078d002245001412319c00340226bc004e127ff8006c,
  0x35b5a0000419f5d8000c08008c30c504080121cdcdc006208167ef001748807205b81400b816ac0401da0808891011eb0831e3b595c0102081198d001290820a05fab400020813381000c6880480801ae30076788028030cd800621685d4006601d27800f608383f900008c801c2f6cf40068049c6c00280800829b72544803e0806f65005098800601b74c003413c9d4006608001bb009d38801a080038f592c3480528c5ad0001a1ca6d400160800161080025f053071001408001af05fb1881448bb2e000cc0a0898700000882d60803413073ebc8310cf609c01c80abb99500000c801e231570003051ed90006c08000c1074928805c08045550017008012027d1c003c24cee4000a08025e1000690801e08008f94ccc8c801e12a908008c0a6f4000a85b4bd00036080db9100064c8010399a5c002a08000650622508030,
  0x802441000fcc802a08002ef01fd10808018c5b0000602f654001e080067900edc88004080011b15f660805a08014e30c1b0c8048080755f007a1c800cb917bc003c080030100897c80060800a7b003540801a0805123002aa4802258222800a2080032b013d1c80020800151124b80800c030aa80010080a937000258804a0800833004b2c801823ce3c000a01daf000200802267022f10806678734c002e0817a4f0000a880200805f0900683882102dc24801bc080246b013c1082fe08497a700006c805c14f79400301cfc7c0174082888f00008c82a601bdd8002e08da440026080033d021f40800a081abcd000fcc800c0800de706cb648012080d88f007c50800642b3340018080089f12f27c8006080059920b7e8800e080163d003b0c801e0801ec5000cb0802a0c5f2c002803a1ac0014084fe4f0002a480100800f0701f3ec813a0a4f23f000010802808044530208208030c86dc000b0,
  0x24ad8002427eb90001297b0ac004608018df0009c080500cffa000ba11bf6c000c22f63c001c1910640020055a14000c0804e3500041c800a050250003c1192f8008a080e0f3000fb4801e306678001403ea800018037e70003c08005ad2ab3788004958c500018080025f39cc60809c080010708003e501093900720609cc042c043b0c03fe025e50000c045748001208006070d814c80be03a5d80042083ad830002dc80564a64b80022065c4c000208004ebc6f7008040080281f000a80802c08019b10180f8807208004250036bc800602baf80022080d63100324c80320800b470b32308066080aa71000b0c8046080b1d30048d88030080109103df0880740cff70000a080130d006aec80203da93c00401aef4400083c1cc4001208003d108005ab00b33900de08000c702a3d48438080263b00482c84ea08000a70151f88012,
  0x8004c7044928802a2148b400c60800d2b006828801acf494c00641b3f54011602dc40007e022d3c003415e85c00329265a8001c0800265117fc080840e09e8000e08543d1000164801008097d30004ec80e60800f0b1373b0803008000970800377017ad100a0026e5003ec18452801380e34980166089090b0000cc8048080003b47f154c0420800a3177f44880804bda080036024ab40006bd5e300004081a0ad00022880200a3d08002e080004337e3e4803c2a3834004e083e6650004f8802008034af03b998803c080031d048f8080940807a050005e88048083561b0001688008100bc8002e0f762c0060080011900d2b480361995900006080021d010c5c8018022e6c0012080285d01c5f08008080b13100064080041888f80060080012556c3b880fe08000bf080016f112f6504f63ccdb0036c080048b6f3ee880321a055400280803095002e2c8026,
  0x7e63d4002208022e1019fb081700801a3f082eb081380800f9513a2608276b69f8c0264092c1f1000034800a34f5480078190218001a4ec334001c0cbc1c00026ed90800040d0770001269db8400560813ee5001a608052080af9900083480e608005032ef630815cc63e0800105c5158001408266570001308046d7790c005a01a190001e0802d4300711c80e408018770148a4811401cc2c01b8354a24017e7f61880044054f50002e084261f0001bc8054080029302b88481580800f5b00eef4805808013270038f4800e08815b70000b0803c5713e8004008003c7007ea880c8026a08003608b53390000ac800c02ece4003a0372f0006608020fb0178ec80301b9534002a0800a63005b508008574940002a3bb9f400281ab68c024e387080019e70efdc03660813e770001488112056c040006,
  0xa8ff400a6080011908003c702a781001a0820c6300008c8022080064106b1d8801a08002d700e90c80549fcae40042080050b0374d8809a080102100ff9c81288e108400dc32759401860802e7f0637e0800e34906c00040850fdb0002f4801a32e11800300804327030c68806402c46002580da5b000aacdf73c00a008007e1004c44803e08005d5037f60807208000b508000f10e58a5000604465000229ab95400c00802eeb01539c8050151f6c01e422341c0050080290300f4048118083cdc0170080004914d8b48114a5f0ec002801bce400384698ac00280802239071b14801e080044901812080e00259a0009c080e369000b98807c080016f1888b0805a63b9f400680800595aedaa480060800059058960828c083f7a9000078802c08011a100383080042ae6280024080303701c92080120813a8f000984801a0a1d5850000088052119d9c00a2080161327f1e08056,
  0x8a0c6c00480800529393f0c801802ddec00840803a670054248054031944003208009a90db9408004082b3eb0001f8803c080221b0da7c08048d2f4b001380809d3d000cc0811a78c21c01eea2151000ac0803235038928806c138d80001a0800745059684805e080010f0800347037ef1005405b2a8009e08016130010f4805823133c00d8099dc2900000c80c608072e3000e4080323befdc002a3788f800400800ffd1672c8801448b120001808018e503bf3080ac080031d02362880140800935a07770801050ac300554080009d03033880f40806e15000300803605eb0c0080d450e4007808008bd66c68c803470e99c0024092fb3f000024800e3fcbf8001208001af08001fd036615002a5221600082080177701f9ec819208004cd02827880260800dfd0a9a3c804e0419b000760a303a500000c800208085b7008a20820a0800af31a0dd480460802221014c4081d6024fc40024,
  0x325cf8003c080006103ec108048080042d011dc0806e3163dc003a08012b33d9d70801809ef4000620801a0300cc8c80121fb87800a81402280034081ba250001e080481aacf000120823c1100012c801e051090003c080159121fd6880120e3dcc001e080748d00b9e88060082097b001458808c127c00010e08002f901317481f0024b94003c080055d0204cc852a02b02801489693a80066035c94001a080031d00aa688042081a0fb00013c800a19d7900036075dec00320800f311e0340803c08056150004e8800c0800a570066d08018020680000624172400400361d4003c3e898c001e080035b599f40803c0807a1b00f5b881d6034c7c0022021678003808003130101c883c608007db40fde480b40730b400a815d87c02d008074390016f480160fa488000e7d37a400360804997001a30802a08021970c2d948034,
  0x8040f9037698801e03819c0018083ef4d0001ec81c21ef2e800aa02176c00100805a130020f4805a080155f0a9170801e0800251005fac80240800469003ad4800c08010f300366c805a080129701bfc0809e2e3c0401e002addc000c08080c900195484c23fea08002a087ca40058080149f00102c8020054bbc001c0826cef00099c802608006c54b81208090168040005a51a84400d027a9d4001208001d32463d880140f79600034080004f08000831146a9002a082209100009c80300869c7300021c80307219bc005c081895b00017c8016081091b0006c0803008000e30203a0801e08180af0001a480540803b71007914800e080018d163f60802e080bfad00552c801e0904c8002489d0000096080023bbf6b5c80301b4aac0476080502900098881ec085f95f0001f081600801e4f006cf08042080037711f88c80020800683014198801608024dd00d4dc80a43d41c4000c1c190c000a,
  0x803c3502ba84804e2dffe80022080072703afec800c0801b2f03d83c8042576e5800080809527005f9883b808e1e800d4cfd8400070080031370bba0801a080a3510030ac801c0800aab00a85480060801cf30128e880260800eb706fbd4802e024fc0003c08000df679cc880020746e4001c08a65d3000024802c0801aa7000bb480a0080384b0077dc80b022105c0004327264006208019fd0043a8804e080082300386c811e080039708e470826a11f124003846d2e4005208001390aed0880500802fdd0014c8804803bab80052081589f000ccc8072080cf19004c5080600264f0010a0805e2d002d64803c1a863c00540801855156e14840e02c440000c515768000a0409440038080be5d0002bc80d0080844100033c806608c74290000788036080017b0f6bac800e03b870000c08349610002f8801e08001b73827b4801e0800e21024220804603fe94000c080442300a464802a,
  0xd2ed60007808056830003f0802008024dd00ca30807c0b6da80018082a0890004c8802408008710060c0801808027af051930802a1000017659604804e08012470068a0821ed642b400120800cfb02f7408048080276d0011308012118d6c009609d7e00052666f0c006699915000487cf26001d60800101023b6482020800101064ad0812e02975c001c080008309d3bc803e08004490523a0800c189088008e084409f0000e4808a023178007e0802467043bb48018cd8e64006e0729b0005203cffc000e080c9eb00013080180fde2000fc0801b730b2ee8825208000e5080038f01fad501cc0800c3106909c80ce09f16f50000108022081827100017480480800409018b64809e039b00003408006ad027fd88302140294000c0d892c003a080098f0bad38800e08849fb0000c480100824d2b000294806c08056390005f4801e08000c743da48804a08015c102fec4800a08001c91387508116,
  0x8001e73ffca880180802c9f00b6e8807a08001df0138a480307081dc00100800139186bc48056080044502c248800a89430c01260802f27001f0881c21d8074018c080094900c45c80260800407021be080340807f6d0001c8800e08005ad003a64802e08000950579c080540804d33001c38803c080024142d620800e080b11f0007f4804e0800f2500b2e8801e08002a502a7c480181879340334094302d00000c81580802c230197848112080029500b1c0803e18dd4400c65dc87800ac0800f07100260803008007d3093c00805008000df51d1e0800c06b7b80088080354100520880b6080079d007d7480600c85f4005219b888003e17c3bc00b2080153d0705a880b419b720007a080201b085634808808cc6400420800b65035b98821208061b5025a0c83a626b9c800a4810aa000120855c1b0001f4805808000e502496c80022e902800480846c37000268800a1f3734003208001070c3b008010,
  0x288a800a2080bd5900111c807808013190015548036244c68000e5d28c4005a082601700068880c008002ef006e78800a08107fb00326482960a32580198c2a8a8000408009ef25a1f080b00da11000487b614000780800199280a90801e08039a1000b8c80301db4ec0040080346900465c82d0080463300054c8032519470003c08056ff000328805e79ba74000e0803d1f022b2080160435cc001408002230089248006080b34500370080400803fcd01698080fe08a1ea900001c808e08000c51de9f88002080029501030480287a226c00120251700054a7833800b00dfe08001c0807d450003f0801e122f4c006e1af638005e09486c0152080058102d5c8821608005d503c61c80ba16ad28012c0b5cc000d603dca402a2107690001608e40400083f6154012608000c50a6958800a080002b9547bc805a1206000024,
  0x1a0e4000434710c00ea0801ecb158f40810407d7880030083608014a08001af1167dc800a08034010791d080bc0245f803c6619e5c002e173e500036080276d0cd194806208c0e000340f02b800240804643000e1080180800025080004f06fe41001e8190cc00420800ffb00618080cc646d580062020bf4014a081054300467080a002a0f00008080af6d0008c0802224ef7c0068080055107432c802a058d180040080b855000408804e080d4e70006e481e008018a70df35c801a080062b248d98805208918400260800c5f06fe4880ba080582b0077fc81c60802195120b28815e6e1eec00345b395c002a01d5200042881934048e71794000be08006410083c4800e255a4800540801c55004480801008002f9009720802a0803cb50017ac802a08818b10000d8801e08000df0127a48096082bec50000908002809d94001208002b30d09d88088,
  0x800a9f00426880ca08025f906b75480122159d00054030078006c0a6290014a0801ae30358748030080663100056480200827c6500016c8006080939700f29080b409e7d1d000008804609e7cc019404e1dc02f40815745002c2c8052058cc800361db22400720984a8002a08002c50535d4801488c80400040805b0f00867c8038081279f00035c80ae0849ff90001a8800a080015b015804801a08002e342fb8081ae080010706cc3c8012185400003208006550032fc80520800ad90027d8800c0800043131a608020289d6000b8081d64d0001b081740803c85005208802c06ddb0006c0801aab002ba8803c09b005b000020809c247eb8000c7302d0008e08041f900389482060800bcf00f4d881c60342cc010208000c705e18881c808025070037088078080eadf000798800c0808dcb003c0080200861789000040800c080504700077880f60800a9304b49c802208004ff0103c8806808001d300cc688006,
  0x1a9730004408029470119c88022123624006c08009c71a5374804e0800bcb008df080183cb46000200ccda0000643c894004e0800985001a48800a1e219c007208017a51314c08024080065b36c7f880062b74e400b07aa9a400660800ac100454080600800043085a8080040568c8001e085770d0002ac8044080235104bfdc800c08987d1000044800c08005bf15ae0480dc08002e7864d5c801e08014cb11a8d080241327980030080b573006168805c08001990a3bb0812408027ef00b7a8801a37c0dc005404f03402b208002830d895883cc0a14b8b0000108028080007f06bc40801e26b7940036080919d000a9880142f4430002a0915eeb0000148004082946d000144800608033a3000ac8815e080413f036bb4808e190110009e038374004e0803f6500d7488028080aa71000318800633ad7c006c558a2c000213bee0001008002ef0052808066080055d4ebacc8116,
  0x80c623000fa480c02d6f2c005a5abe780496048c840006080260b007ad0807808029e300c4e0847c080006d04be48805a03f97c002408027b300262c809a08214ff0013088020101968001808095b9003ad880540821d010000e08036083899300004480466a0d58001208016550187a4804a042370000a02a30c004a0801669001b888022044d24000cb169fc00320ad8bc70000088006060d240046081bf370000f0807895b8c000020638b4004e080004953c1e0803a0833bed00015c80020800ffd003778806408029bf00672083fe03c66401560800c0b6afda88010041d4803c20ace94002a08002bd017a4080b21a172c00060800b47001830800c0480a800a808120df0031c880540802ff501d940801e0800b2d007f7480660800a1309ff18804a0847a61000034803408007eb18630c8008086476f0000448004080003b084dec805a01de500026171074000a,
  0x8022ed04bb008082055f740018024a5c001e08ca925000090802002e4f000340411a800480801ab1012978800808011d13b7028823208005991847ac8260658d0c0204163bec002208008bd3fcfa8807e08007b511f7e480a2080313900061880142800005512ed0810c03bfb80038080017f4ca0c8802e02b9bc000c080092b245d3c8030086a78100003c80660208f800920306bc0010080683b00ed24802c8704dc005408006b9008834802e081a6e7000678803808006a3002c98801008005c902d7088068039178009c8693900270047b9000c415a60800e006ae6800460809949000c24844a0800209021708800808021fb0007a8803606281c003622ca20001608004fd60480c805a0800aab005a00800208004bd00e83c800c01bd1c001808239110001b48034082b72f0000b48018080bd5f000bc480900b84040020080335b00f1f4807691101000aa,
  0x8199a5000290804608002e334b24c80660802b3d0007f8800c92820000260802203009ed4804ecb0bb8006408014b7003bd082ea11b724001c08001eb0771cc83f81f6bbc0048080c919001dec8004080013303ec34803008005172ab2bc80a208011a1001a58803808478800700437b800c840e488003c08023f90149c0801c030c7800841d6b80004846d01000c808001df080050301d1210042ac11ec0040028194000e0745c000820c4974001808dd4400f6089fa0000c070b4800680801f9901df68803608008bdb94e9c8016669ae000a2080091d8a0f9c80fc08649250001bc802c10e13c007e2eb3d000d608001a501311c8048cc5a2402ba01b86001500801e2f003140804e02a8cc0016081fd4b000108801a210aac005e93f4f8003c021f3000740800fa73e6a9880302a2b48000c080010d057cb08018,
  0x8001bb0c342c811608002e70b28e080840c96b800762f001c00864977e000e4a3362802140800517ab3e1080aa478264003a080006506da28822405faa0019e07e83c003a0a0cb00002050774007608001cd01a34080060803167002fc4800608070ab000828802c04f9d0000c050e8800fa300000367f8cc8002080632f013fc0809408026050ee0988008cb7148000a3c83340018080325d0743dc80126a00e0001e9f7eb4002a081e1430017d08038081d1430018a081e4080e53f0002288296080214f05725c803609c4c00028290850009c08003d701ecd8816408001010ca67082460810da7001b0480ca151a1000180813b2f000c6080240801c8b0008b8800e080fad9003dc480163bf3d0002a0ab6acb00000c816a24168800360818a4900055c80708f1ccc0012021948001a0802a5f0025b4804604024800560356ec004e,
  0x80028300b2fc801c040adc00a40ef864001e01c990001c086ad8004e1b41040002080022d5b4ac8800409117000080800f0701b3408034470c58002408000e50220b0802a08003730d407c803c1e842400029c9c40005885a2b0000608135e900027c801e080230b009318802c0813c870003b0802833b460001e9c16ec00fc080032b04f73480c8030d1c00dc0cf3e400080bf744008e035bc80044094030012ad04f9401e298991801c008016cf0adc2881b804215800be0803dbb02bb9c812008006530043148086385820002a2ba20c00247a5bd4005808003df0280a4800e21b848002a08077d5001ec48012cc19c0000c94b1e8004e080030102fc8c804608012c103120080a80397b0001808110bd0001808018679a1000724239e4003e08021d7070b1080180801d89001e40809a,
  0x8008410c7408802e08d864001280cc88000805ade80094081aa6700024080180a509002d20ff7dc007831182400244a6bf4002208001e700a290805a0248940072081e2bd000198812c080610f006c00801e44810403d81d198400425b14300078080161b00afe0802c080049d00a2b8803a080485900855c80a46edac400300820c1b0003dc80240801b31009c14803608000c1071c98810e08001f303bfbc800c08755f9000134803608003a902bc588024080064d6dd450804608003b301b714800e0800115080024b02c27900a2042004007cd0b08400080e9c740012080a82b00020880480806217027d28809c777cb0004207f45c00120fc8f80046080d0210043ec801e08009fd0071408008ad0ed0002a0a5704005808003d10060cc8096047400005a1a55cc006e080015b33fa9083b4080008308001193ce139015608090af00213483f04114840048,
  0x891ac00c08273bc000a0761e8001e0801565348bac80080800a31001c3480300808ed30004ac804c04a82c0032080062301679080060803b9b032834800a08001d35cc010804e08005d100d8e48014679c5400ca1035d8041c052e80018408009f50b9e38809e0e2dd401360800a7f017cd0815008004d5833e50804a0801a87000d4c803c3130640010b008d4003c10c70400620383f8008214b9ec002a080792b002a9080260801f39004f3480100bec2c00020800833063100800c01fe680076ce430c002c0973cc001c5850e400b41b6dec0236057fc804b60807a4b00f5cc8210080024102554c8058080a7150006cc80320800f0d374948804608000df0800133150aa5001424458c005a088310001e080430700b48c8040080429100093c8006080d48d002238802c08025ab0e3870808808012df0398a0804a4f6c7c0028080146b03b43c80c2,
  0x23ba10001a080001119a53c803c61bdcc002808000df26021480c8081886b00044c809603351800fc080030511c6c082260c3984003e3d67f8004e05642c002ecfc1800482133ba4000c080094d02e034804c7e2b74006eab6a3000962d904c00a00800eef3364a4802a08042970007b0808a02574c000c0800be1001d648032023ea0007e080002b080004f057d6d000a8d97b0000608002390473f480069ade68003e08008050053ec803001b1fc000a08032d100160880140b3560000a080c15b00468c805008046330153c4801e0f0230000405b548002408000ad0695a081d60800355007774801ed1e138014a0800649010a54801201da800018080032b009d1084489b73c000480429f000203c7430000a0802089005b5c8042022818026c080376100568080a6652104001408d7b51000034808802b0d400c8,
  0xb126800040802ff901f2f0804808006655e0b008020074140000c08000f10800469025b89002208601d30001148090080109d004f44802a155cd000ae48444c04e808083570143bc801c080475d03381c801a06b068001608026c30defe48018080836f010974804a0dfb0800d2a2e614000a08010933db930802c18dfd8002408064f101b2f08016080298f003f848032080572300398080720ceffc002e08000b5785640807208040b7007d1c808a0801ead01d028805c0267d001b60629fc010e0800449059c48804621cb9404520800fef002ed8809a199dac00080800f07003b9c804608003e56a8d08801411a2600028299cd000180807d53008b20800674a93c004e1fb67800387340c800040800ef902bec08156080090513520480901fca7c009c0671c4000804954c00406f0384006c738ad40002642af0004608001fd0277ec802a,
  0x81c6d500016480160800581002dd88006080b5ed0003fc801e042f9000300802501038f70803c99dcc8000c029b80002008002f50c2d40806a3e031c024e1bdf9002ac080310900311880a80d4788001c08072f50037b0801808002c5bf0940800c38b5d800080804091004bf88046129e9400060e0a0000b032a620008211c6940036023070006608127790044ac800e3db988002408055a9000a00800408003b351edd880602d62e8008c08001195640a082560238ec011a080e33b0003c080202a7d00001c08030290a1dd8804a08084a900034c8024687d4c010608fad3f000060803802cb30005e068c3401be687308036c02a0a0004c08009430029b8803e83681c0010116e5c00663f192000200490600024086a4e3000038800c0d12400004080014b090a68801e0449c4009208019970018888360,
  0x800955577a34800e130250001ec950ec000c1f39ac00180800445018b0c8024081b9470019dc803a08011a1030210807e0a6b84001408001f30185cc802e17b47000500212f000040819c93000fd880080fb2b8002417d47000105cead0003c3e10a8005008009f7019eb88024080002908000fbc7bcd10066d5c1ac0030d46b4c001e1e24b80022103aac001a080006d080020b02d5f1005208311a10000548060080a693002acc800209bca800b4081ff99000c8080ca0810b7d00531c816a045b48003659272c00dc08005db08687483c20830c7700019082760802773004f2480400808cad000594800e08116a1002098800c08005ad004790801238f43400040805c5100089480060803e0f000768801a01bb8c006a080033510f7708018c39d2000a809d6b0004432b4c80012062adc008203b760008c4672280186083653f00007c82ac,
  0xa2fe80046170b140078080aced00044482c6470f30021403c2580398cf7ee8001808001d300f7488060025418000ca142b0007ec09fec002a08000e308003f105a501000408009850b9b0880320552f40004080085907a2a4800c23b3740014081880900035c802808018d1043134800210000255906988042095688d00001c80460801d390aa17880140800095022dc0808408007bb003db880160803d4300cffc803c08e53c000608013bb056328804a1e499403300a660c018008012c10034cc803408004bd00324c8038080023b01d95c8144085fee10000c480ee0a3b1800b408009f50794708008080224f0215208018080446f0145908040080011b139350807408007db0071f8802208010e7011ed4805003a16c003c0802f2905311c804608002e70af4a0803c082278f0004f880180b4a9800320804339003934801004bf540066092b0800a408014a1085ae0810c0806283001128867e,
  0x81d473001980802c0800137050918807c0808047005b50800208040eb0035ec801c2fbc5c001a08002810703408028080771b01521080d803c9c0001a080184d023ec4800a08016330152e88008a91af8004c233c100152171d6400a68dc060002c216298002808015830cfac8801e214074052801d3ac01ce0800a751b49b0800e082bac0018123e2c00de08052a5018c388004080003b6b610080608139c000320fea34001c038b5c001a0830d5d0000d08024080b82d0001d8805a0525ec0028083074500006c8062078b6000280e66d00002c41654001e080ca730002f080060804f670101bc804808008e9012ca4801e01d5a80034080296f00189080a415e60800400801f990015a880660346a4011476cc4400140800bcf2461ac804e0800c11028a90805208002a5005c1c800e21ebd000301a1d30005208e64ef000024804a,
  0x8bce5b0000308002020114006404ac94000e082945900014880640800ad9018000807a080152902bebc81d808087bb00105c820630403000480863b4500004080484cb29002940803e770016d88240080553d0002f88034c1026000140822c5b000e68802e03f7ec006808002810bd7b4800a491b0800140cf7d0001c8bcab8001808006fb341118801a0808eff0001f4800c08000bf08003e5015225004c9195fc0002058840003431615800384f9cb800520802f0b000fb4803608af7ff000018803c080074f11a060805408036cd053b688084080038bd15290803286296400ac01af6401f208000652dd2f080c208b57c00e20a3548028208032e900408c82c608017bf1818b880060807a590012c4800c0ed18400ca0450000008045f10002235cb44000802644c00120800185009c6880360812dd5000cf4802408117f700391c80160800829010c68800c,
  0x822717000a3c801c04e57c002c085d58f000134803a08001eb2aa53080360800101080030102e1f5001a14bdb001e408057050009a8804402ec400006196a5c00040802011001c8c800c0801319001134804a0800047049a008072087008b00004c810208000ef0ab0b88054d4809004b60815cd7000f8c80520804f850035a080f01429800038ad8250000c1c7258000408000a32963d0807e08002590bfa5480a4a368ec00be3474f0005a099ee3f00000c804e08002810b316080020800139029a748018080dc490001fc805401bd6c00b40800c2f009f94807008003475bf6a4816403b9fc0162080236b115db082980800ceb00f90080960a30bc02965bec5800120d9784000608000a30800137394d0900763e337c001a080013d011908802e09c65400240fcf6c0156046458000c0806c73001230800602e914008c080118d01eb54801217ce280070080348106db78800c,
  0x2577c401f6080018d07467084560815d13000e0480b40d200c001a0839c0500011880460800017080040f30da7d004a01b02800d80f2af8001201f81c006033db3400121c8550001c081a96b000168801e0805b97003ad48084080099b0aa37c820008011630036f4801008021b300111c801208004a901c350804a08003df062bb48012356948001c7426e00068098ad7d00001080e80826f0f0000c081b89fbfb005100803dc105b1308094832c9800140fcd60002260f60c00140800b9b00245c803a038b80000e10cc94001001eb0400083c5f74000a08008db05fca0802a14d174003c5f3a0c0066096cdc900001880240819499001ec0800208033d301a144803a0800257057d6884260800b031e344480bc19bd640004019fec000608003d100add0801808016cf0009c08078a32f3000ba1a415c002c08248cf0006d480160bbed80092,
  0x2a1ebc0052080333500046880320800b1b1175cc80888227a4039808026d500239c80220800397032ca08006080003b080024b08606500960804e050005b881e2b241ac009a88f470001a08071d10082dc808e08091f30020a0819a457894000c23545400420801a2304f510800a080055d4d8c448014080cac300952480364869e80046567ccc00240803e290003fc808a080696b002c408018080114502d8d0801e0815b41000984801247fc70006208051a702af6480421048b8014e1efc3c02fc08003a9009cc4833a0800e9b0011a0801a6cb2c4004231daf8001e0800b111a4d8480284f8d14003c3082d400800617d400224d7ea00002170e340010080d65d0051cc8012585e8800f208001e700e2048166c9faf800720805d5b0014c4803002603400360647e8002408009859ad490806e0803b2d00251c8048081412900070c80840800a9701b8848030,
  0x8054190047c48074076f3c00184c49a4003c08a601900001c802e080c7570012008002030e6c0028080014b7efedc801e100000dd600b080da08162c5000d3c802a080065530b5d88012080067f01378c804808005db034274802803215400025c3020002a5b240c005408103c30001648018080174109755c804e1ad998004e3eb1a400060a1830003c056258004602dcb403560800ffb0d33408124024798000e898f84000608028bb003a7080360800d1f01765c803c083403300025c801c080374500498c80600475ec0006c870780074dbb500015408006a16a24f8828a50cddc000a081bcf5000ff0800c0800f310038288026082ab8f00008c80480564f4001e0c0a00010c05854800980ef79801d4050b9000042c3f8800120801cb5000d2c808a0800259016710800ea4d4dc019e08079f700d2f8805ed9617c0008,
  0x800115080059500f231003081e53000b8a893c0009e09a36c01f2898120016e074dac00360805e2100d198801858aa28001c374b500030080095906b6d08096083e371000144809008000e502931c81dc083807b0003a48180506ef40058080082923bcd48048786dd4000604a1c000545207b8009e032474003c01edfc004008003356171848038085dc010000648058079df400180801d3901437c8030080028300963c801801ca640042019c80001e0801549001464803e03bcf8011801a86803de08007bb011694800208000c508007e1012119001208062ad00b33c81560b45c49000008804e0e72e4003008008c300e09c80040259ec001e0813a69000288802c56fc900022166bcc003e082893f0000b0800a080016f070bb48006080019100da7080ae0416940006080229f0988c8801e080468b004524817a083bb43000138820a080173304b83480fc,
  0x1c7984000408003b90283ec80240806f11001344800685d850002408003b31b7c6880446beb20012c0800abd3555c887120381fc00360806b270004688006037be400500802d1d04f33c80180c69ec001203ebe8001c0b1c000036080057713ad54801ecae0d800b0080763300e96880420805d1300076480060816c87002d28811a0801ddb0015ec8094080986f009dbc8020080dabd003244800a0802c230329e880083ea69800400801b230edc4880421fd574003c08126410001a4806e7774f0000c080028d8b7f0882fe080091d005124800ed41220005808034c9001d10833e01b83c019802afac005e08000d30b167880144ca1e000160806731003b34801a1a1080005e6b17740036ae07c8013207d1240104081caa5000ae4806a08000c1080011963fdf900320825cd90003ac80041fcf2c001e0b90d0002608031670681ac800a01e1500080,
  0x80a6bb00592482dc03146c00a038d00c00120800509203c58800c0c9690003c08002810909a8802408001cf134d3080d411c9980084c2bb200010080032b142ec080420801d8900f24c802408020c300632480b6080092f0040a8811e08004eb00e5a480560809751001120807e0800a6f51638c804003210c002c,
]

theorem S0 : RSFrame.seg 52065101000000 52065101998214 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000410404400514510114010114104414414510114555155555155050551455451555554451545455555455555454411555550551455554455550415551514455451551545415515551555554515455555551551415555555555555555551555555555555555555555555455451551551555555555555551455555555555555515555555555555555555555555555555455455555551555551555555555555555555551555555555555555555555555555555555555515555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555455555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065100991808 0x0 D0 7564 = true := by decide +kernel

theorem F : RSFrame.finOK 52065101000000 52065102000000 52065101998214 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000410404400514510114010114104414414510114555155555155050551455451555554451545455555455555454411555550551455554455550415551514455451551545415515551555554515455555551551415555555555555555551555555555555555555555555455451551551555555555555551455555555555555515555555555555555555555555555555455455555551555551555555555555555555551555555555555555555555555555555555555515555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555455555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065101 * 1000000 ≤ n → n < 52065102 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065101000000 52065100991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065101 <= b) (hhi : b < 52065102) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065101 52065102 RSData.cov b hb hlo hhi
