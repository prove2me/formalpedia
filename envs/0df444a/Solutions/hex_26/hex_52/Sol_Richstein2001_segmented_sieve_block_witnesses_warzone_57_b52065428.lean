-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065428
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:07:00.07873+00:00
-- url     : https://prove2.me/submissions/2f218a75-5a79-4869-8f90-c59298cb0ebc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065428. Every even n in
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
  0x80047f00b4a08018080526100365080c4087bb800200802ce10012b8801c0803637000e1080123fb034003e080648d0075d0800a081473d002f1c804808006cd99fb04812e08a85000cc12b5780054b98a50004e043b5c018a08000f10800223015061003c080020900c0d880140813705000100825e0802c7700240483061a88b8001216726c005808013eb0022748014080927d0029a480be05a3c000e0029200002242684c003603e1f0002a170e8c001a378c2800341a0b20001e080fbc30027b4802a3119d00060080018d0294f0800c080028701cb18803005b33800260808eb10097ac80160801ec5001860811008000ef00f4008016047bec001423adf4000408083e700224480481000053c4f6bc80f008213cb00012c80140801091009754806408000ef08003550128f5001e0336a8003206f5a400040801915184e3c807e378660007a08383f900043495da,
  0x6fc63c000e080fde5000538800a080046302486480fc05d00c00682686c4043e08020b1005e1081980e8a200078670f100010080010701d0d0803601f2e400ba02a15000425a6c8401d008f8e91000034804e0800841063610800a07539c002a081357f000138804a1d779c0016080051b0a4448802a02a78c004208002d70108f080480800f5300f1e0804ea87eb40024032ebc005679b6700004080e48f003738800808001a3072958800a0a929e100000c803c08003df0b3dfc8096080013d0b30408030047d60007a080043f04fe94801c0808f5900308480620806c910003b0810e10000175f4d248034080285b04fca48156081c4b30000c0855808006831981b080de35090400b00801241197e9480040800449010b2480b629b000000a117cb4001a080006703a3b88016080457f0004148024080dd7d004d34804a036e90003ccd67c8001c08000471626008050,
  0x3dc140036a0c200001a15745400485daa84002a0801d1b000ae8801e080044317c3cc80160805435005e80808c6f1cb8001c08021fb005d3081e8080fa51000fa08004043db8006c022680021c5808a8006e493b2c002808006d916080c80080805e69008e1c802a080025f0309e8802a0bc26c018c08023830027ec800472177c00240803dc903e63480bc0411c4030c080031d014fe48046080036d484260801a028bac007c0801ff30064ec8042080015b00fed08042080013301d844802c980d2c0166072a98006008a3663000018804842c13800b401c6b000021b638c005808011e736e214802c0800d0f00d30c806a08014e318add080863711a4002810da0c008cac67440030086076300003481200461cc00361833d0005e08002cfaac43c800208003f101f4f08052089654700009c800208041650008f88028925128005a,
  0x87e64f00011c804209972fd00001080160806193024504800e0676e8000a084dff50001ec801a0800359016b20800a08029110cd4c480a2080110b026ce880323500a403ee209e68019201cfd400840800a751ad444803e0880d85000020800a08087bb0002f48026a80680006a8e4f9401740802e9d0606e4800c08026f50257dc8038080db6b00011c801808000c708000ef0758e5002e080031d274dd0803e2a27f40162081e83f00013080ee08006fb2341d48092093f33100001081f608008e91ddc9c81d6369e080054082d4cf000890802408005932636f8808402b8a0000a704034001a08001bb1bac7880f001c1f800100a954800ec1e2e400082094b2400540787d4000e080020b00c71880deafe704001c08001eb035c1c809620f4a800020840a5700008c80280e9b74004a054e5000280d37a00186c31e54004a0800e7d658a00823e08006df0020ac818c,
  0xae3d14006c13092c002c080062b003fc480060653f00066cba4940054214934001e080010f08002810c05010028183e70003c0e4e8800f80415a800d8604598002e22a99400060800e7502283080080fbd20006a0800755002ba4800e08002b30106f0801011dd5000440805d1702cb18808a08001f703495480720800b8972b3b08042d14a0c00042d1bb400960800ddb6f75d880a8080a691000c4880087bd1a8004608008c38334fc8050080146b1fd72c802a01e1e8008e2dc4ec006c081b01f0012e48080082122700008c81682af65c0318702ae4000a08001518bbed08060090b3950000308126130884009e080d745002558800c080119b04bfd0802e021a2c004808038c900e1b48062080006708001f733332100702a99000086097ce4007643e408013404e160014208004bd6b21c481e2b9a238001008071c900b4788002,
  0x10ac1c007808007b50fa1dc80149eb5ac008e0800c771fd1a8807208029f3012dec8074080576d00034c813c874f7402ba01b5e00112080747b00041480f20356a800460601ec0056080006703e260801e03e6d40028c811bc004a31a000018c117c680004081716d0002a080e01cca200004085869f0000d8804208005170d71b4801817682c004e080857b00f70880b408002b3036060808608585c002e0805a1f00e8f88180239ce801ee1b6acc004208019fd0081f88004574dd00264042e280044322840001e98efdc0018080353b002f8480420800065054670800c02e658009a2476a400a8094889b0000248026227e28009403eac000fc080862f00034880e608037f1007b34805a0820cff000b18802230150c00140a25cc0006156710001c0801381014b988054081f00d00027080d2070b6c03f0,
  0x4c5d9c00160806fcb016ce0803cbbfea8002408152f3000120804808002230d9cb08110d63f700006081ef290000d4802e0385f8001a033824004608001c108001cf015f1900849f7b000014126bf800108aead8000608ddfe900006c804e08008c3023070806608000d30ab80480b00800d810021d48070649134003e3ad2b800c60ca65c100000480660805ad300a0108162028dbc011a080376101362881b00e67e8022208060df0221748052199a100030080008b01b630804208000f101544480ae0803ee10060f080ba459edc001e08011690039008006080160f1cb3e4801802a834009c0800949012d2c802608010730212c080041cf3c8001a080315d03083c800a08009070cbdf08006080094f0023f480b00806593000334801c09029400060802513001440801a08009d900204480ee080e37d0026108018384900004806d71000060830f4000208236e1000b20800a,
  0x801b7f001e248012b46ea0010408015b515bfa880848a65f002380801e891294e0808603236c018c048f1c005e080015d09cfc0c03c0809f230021a88038173ba8002808020270009d8808408011272d2b80807810000114969b0801a0802405004094807016dba400c2080280d0006f8829808002a5006558800c0800053505d70800e0800d55004ab480040801fff00165c800608003735365808068080044506dff0805e19523400060800287115188815e04b4b4002a05205801020e92c400d608000476048188026092405b000014803a9413b800b605f9ec01540800c2f5718cc804a0802e3f08c5c0808a1676bc01ced26e9000d80814129000320808e0800ab5001c2c80aa08005570599b081840250f80032330f7c00280801bbf012714801878411c002ccb7c5c000a0cf888001802227800088bb02800d6084ab6d00011480780800b231db9a483f8,
  0x8000bf09e96480200800bcb1875bc80361a3eb80004038c1000380809ba1000a608006080ff71004c4c80120801c4b0011b0804801eda0007208001f30078ec800a1a8de8001a08008cb0416d4803a0291c0002421361800ae38a90c004203d6c80078080009d8877488074080285d015640805802f55005fc0800cb5002948803608007b50387ec8048080a463000ba4801c082a0a7000b948066b5b288001876edf8004e7b923400020801b3b0035a8800a03ee4400120268b00060053190002a0800313105c8480aa0807c3700089880a856d41800700848a09000438801e3e8d3400c00807f4b0025148152035c78001c080022d007320804a0809749000c7480708032a400180800e9b00341480c2080112d004e88822c0800805b25ea0801408001390f44c88034080002912f39080080800d692a7340812c2172b800640f6420007208005171a2fbc803c,
  0x8013df13a4ac8012081f5af000160804c084c39900004880608b21f801e84c1ab800ae16453400d008010c910bd148230080010f121024823e080f4df003ea080080a06753000010802a100754004c080011b018984804e01dc28003c0800107020130800608031ff0104f48042080032b083040805008016e101aae080120776a400460a5cf000420e8704003001af9400321832a800240801591002fe08034082411f00007884880803821042ec8801807d9f8018c080281b001ea08004080645d00f1c880506a19f800907411d800364705940034080047f1366bc804a080d4050002b08004623c5800424e90540066080013d08006410156a9005070e33801660800c77001bfc801e0ebd1000660804e05035f34801208676070001808006071184009e080063d0063e88034080ae2b0002108030080017f01be10800c15208800421cdcac000c0687e4003c,
  0x8059d102bcb481ba11a9d8007402717000600801ca301caf080120339c4003008001b70318bc80340805d5500134480500804c57001204804808c386900003480ccb4802c002a099188002817f8680002053fb4002a0845869000040803a696e94000c080163d011fac803c08083570029c4801808008dd11a6e4800ec556f001240d4a18002c08010e7007b1080700801fbb00e3d080680803a310039e081200803e050017e080580eae70008a0252e4032c52c27c049c08a41c10000b480c63c3900003225c7ec001008000971731cc804a463ca80004081c3df00012080085a9f10000c0b43bf7000008802a08003710109fc80280856aa3000054807e084a797000348803630b304001a0203c80022080033d0c35ac801e080470f014928805408007eb019a70802485b9d8001e1d2494001812279c000201c0e800fc080d343001060804e,
  0x592b0004202607c00321b69880022029f64001e081b389000a9880240801e4d00e04080060801475018114803008000ad02910c80b00801d990015ec80f008010510ab50c812603062800220800b930508a4823c089106700007c81d408017b317ddfc800a687a50000608079250145a480600802737000a5c801e0c2fb8000611306400440bde2400160801ae3001428806608060f500024c800c0801aa701c224806e43f9a80226080005908001bb06ab3d010a562318010204b2840042080139f001c60802e0804b070034bc806c080df8500014481580800d2d0182448012080008901aba8803631a7dc002e732990004808002ab579600800808283a30001908142080132d00165c801216d5c801267d610c0044145dcc00640800e7d0096cc810e3ebd70008a0800599003c3c8198080244d0231848050db3b1400720338f800ee080a87d005eec804808dad7d00002481e8,
  0x8051a3011a9082766f825c012608006530302588006026ba400d421433c004808025f7000de480d00801241001374800208ccb1d000070803c0801c270023488006080102b0079ac8046085680003e080555b0036c480663c288800062a96a40036022fc00160080031d015c0084040e6308000c08002a100cd60801c0800599053928800c0539700018080035b0550e080020548bc00222d2988001a01ed0c0012087c879000040802e080041900438c80500abb8c005826931c002680ea08001c0812b870009f080200800827003890804647b65c006808846a300002c818408035bf005fac801a080016108001cd0a82990064081b6a3000c908036080277f00e8ec80060800a7b0090488056080368f016ce480724bb308010008007d3001e4880ce08c8b3f00006482ee080011511a530807c08001cf064428801203f54c00b408035e7008634801a080050909098880482cfe48001c,
  0x17a6f80054080181d07cd9080520424ec006e020d7003c608072cd00dfac80900227b4001e08010b10266c880040800101080016f2a6f0100060803d430075548108080094300303c802a1af13000c006003001c408000fb080027703cf69002e08006fb04e264802a0800f0d0159a8802608001cd0185ec80960f56e0001210784c00d20847797000038800a0807991012f3c807e1032a8001208012df0073d4809208b72cf0000408042080135703d8bc80a6080389900483081a6080041b1a728481180800a9700c71480de080045d009798800e01e12400061009d000040ab34800665175fc009002fd2400540800ed52496b480560801ebb060f58809a080d1d700018c801a080015b067760820811f3700024077268003602366400681d47ac005408015290026e480288e7c4c00422b245000720818833001e84801208004eb0274988080080028d00d478819008001d3020c58803c,
  0x3142402da041ec800308dbd78049208b4ab50000b480a20f95d000784200c00026080229d09ce3c80120800f07010970806029465000360801ce100216480340806da50026ac80b4061f4400200805a7f01b874801001b7a4002a0805ae50005a0807a0800a9f36918480240c4ae090000048006369e18001c080060d080065b002d61007473668800340805f350002d08048080887b010bc0801417db98000a0803865015d44807a01ddb00054111a2800660800c25026df4800aa19e38003c080512502ed108036064a1c013203f8400392080ee730008cc804ed4fd80001e033ee40052080007f01fb60816e0800a31198da48314069cd400521b0198001408003a102e270804e08020ed0068e4800c40dcec000442897c0026080025f008e48802806364800060800529003c6c801a080059f113e28800a04172400743adc0c0012,
  0x26d750003602ebb400600785c400c208010510018e08094080540d0034f88018028308002c08469670002f080100800eb700117080140801d530051c88004080346306a56080200802ea5032d20801c0802dd30155588036080131900267c805c0803d910010fc803c0800641bfa124800a0833c59000198808608000a302316480ae564ad0001639ac5c00301ca09400080815ba500049c802a01e3a0002e2125bc004a08498d3000070813e08000f1015be480a0092578900003c837a701fc0000a0237e4031e03ed3000d8080085d0089408158089f5000340801a230052f8801208001e700daf4801a080101f003b30803601be84009c0800dd307c46c804008002e31504d480140800f6700abbc800a08008a5009450800c080064d0b8218802c08006d3007700805a0812503000b3c80600800c5f27202c80281bf3b4001855275c001207c33800445cd0a0009a117e940080,
  0x80045d011594801c4bd46404a0080800b0123748010080070900876c803e0800f472d13608004080625100346880560800eb709c004800a0800a67172fc8806201a41c000a0802419000d80801e0880f0900009c811023fa140064080864d00047480c2083652f0000f88006080bd19001d7480644c683c00200ccf040046080511700637882060809ac300ba2c809acf4c38006e27d63c00360809ba70006d0803c080510d0122a8800c080008b08001c1128ae1000a0cc1140078080062305652c81d608010c905447084a8286e600050022b800010169e60002c080073700be88801e0802285010fdc80160806b95009720801e080267b0f98348080080116300946c80700800115080059301d2450006080056507ab98804a0804a41000b8480240abc34008a01fa0800100ddaa800060817a3b00030c80260804dcf0018d0807801ada00070401640002a05f2d400800802875007f9480cc08055a900177487a2,
  0x2904240050080452b026ca480160800779097770801e080f7bb00021c800e103148015c08001d304f6c0803011b2a00070080080f00240080a2080044300ff8480080882f930000d480cad0f1e8002408313000180817a0b0007e08006080008308007d30302dd00080804c990066ec801e022bb8002e0800355117534800e080035b048d3082ca6a54cc038a04e518023a03efb40010862d1c000e02786800280800a63175cf8802408015d7012ba0800609051e700003c80c601dfb8001e3c488400ec600b9c001208000d33ac0708010080848b0085b0804a0800f0b00a2d4801c04725c0020080035f033904807008000833c92dc803003033c0026c6b7b800160804ccd000c3c80963ee200000ca01418006c1384b000060800fb5001cec800ca00bcc025a0b181ff0000088046080038f3083ac80060800347193260803801985000220a7694005c,
  0x330f04000a153d08002c08014d5027400800a0804e0b00035480321c91f8005e02b53c004a0293c8000a10c254000c03e87400060800c11005a0080141bd6b800460800593011e2c80120800d6902d558800e143f24004e0800c9d151f30807277d8bc01f0081a99300038481740801091495c6c83ae4cbd0803a8100000d08000977cc6f940020802d3b01cdbc806a08000e9016ec08032080b6db00029c8016769350000e080ff2f001e2c80060801271229f48800c0801d350289d080160800a6f8c339480188dda6400200353cc003a0ffea0000c08000831f18c88020080057700a448801c0800b6f0568b080540802ec300bef8801a0801fa502b69c8022069630007203faa400c803e2f400a208000e905ccd8807213178c0076066d68015e0800bf5009d0c8444067c4c016c3937a4001a080529301e51880540902cb30000108004080044f12a8d88006,
  0x2f755000c608000f10310c48012608cc0000cb7d1a8008e08046d301998c8006080006d1b4800805cc18838008e0ec39400422478d80456086d4270000e480e008fb59100002c80a0241434002a02ae880054080010d0b79008060080116f122ac080080802467011650804209355ff00001c802e08012fd000ed08030719b50030809c7a00010d07940000ec9558400280800665cac32c803203c8f0001821704000422204a4003408004e1466fa480329a9570002a10db0400600830fd100014c801e08009a9002320801608171e5001f2c804a0806b570199a0802808005950f03f0803608001390e20ec800e236a8800a85d621800760807ebb00305482e40bbce4040808204110003d482a60eb2c800160800083311c1c800c0df62c0008992ce4000498a984001e08001b102145080307e7050004208086c500ed3c8020,
  0x801981000ef0800a102324005019c264001e08015491c4ec0804c08057d1019fc880360543cc00063725d0000e0803afd00d754801c0b5e840006080042da88a30800c041d480018098797b00001880180801c450010388084080359b032cd08054080134f1085588086c30a9c047408882a300007c800608025310020c8804c080247d000e1080d4832f5803fc033a10002eb05e54000c08fe44004802133c000c6224f400360806f9d0003788002080e705004de4803a08041110521d0803c06b1a8000c052260000e0801951127d8c80040803b210024e4801802a5f40078061c44005a080015d049d288008065978000410a5b000420801ec1115ddc800e080060700c3d080540801ec70008388004080059f00540080600f87c000b03405e0000a83f7b4007e081fe490004b080cc1e97c801220801537031bd4804c08000bf05f67c80b6,
  0x8003f503e044801608033250072c0801a080033b08007790078c5000408005570936e480f217402000180f81700054080008b06e828835a08117310002448118ad4abc002c08016b500dce4803c08021b306dc1c801804e77c0018085b56b00005c800a258de0000c083fe51000048804e1fca04005a08003c700871881ac0803df30019a08036080700f000a0c829e7c1088018e06085c009406813c000c036a2c00982d8e04005e080026b010470803c08096d3000198803e93fc4c00360b773000b2083934d000084801208099f10003488036b88624007208611c30001f880b408055fd00b490807e0912b40008080b3e3009f0480a208001e700c400810c512ce80020040d680024080034708003fb004a6100220800aab0cd25480180b7774004a03c92802d604afb400c003dc3401b6084e6cb0002c0828e080cf0b00182c829e1096f8003208014cb00e57c802a,
  0x801079005aec800a08047dd036ff0803008404c90002d0805a080be8d00a10480300802a83000c54801e0812469004860803e364a5c005208024410a5480809c17d49800684e794802b20ea88c03640826dfb0001a48066030180000c1eaa580050be919800b408b55fd000020800602bd2c000c080aee900040c80a80810d2700166c801c0c375c00180804739000504802449242c005a6465d80014081a47f000860800c7b0ae800226f807c0018260de4007a0c5c60004608009f785931480300801f990b42dc801e01b588007acd11940034080338300f20481b008bccf300002482ca08010c100760883980824c3d000248802a890044009a08bae6300003080c207a2cc00340804ee90008348002022840000a088dac0006caa8e0001a0803a51000694802808004190082ec806ecc34c0000408001f30ff0d8813808002ef08004b1012f49006e,
  0x80011b5bc980804e08000a7022ecc800c0801c0900c7ec806e3bc09000480800af309fee0804802b73001001a1990003e66e69c002a0800a570329008004080d8ad000b28801e080023300711c806602eef0008a6be41c0408080002b08005290766ed00e4080026507c8fc805008016c3051bcc803621d768004e08002410169cc8018113854007c08079ff00024c803844803400600bdfec0052430b60008408006ad92350880320803bf5002884805a0800be9001c4080420802231019b2c806608071f5001010800a036b34009e040e200052080020900df7480d4080785300083c802e023d4800207bb708004808ea48044a4223b400b2080010723c2b0803e080618700653c806c02626401ba3d1d18008c9f0a9000060809e230001ac805e080010d080032b017359000c0811ec90001b0801e039f0c00320814aa90008308028080bf0b0001808176080100303f7fc8018,
  0x1a1c400821e54c0005008007730066a084b40531a8010e08000df08002cf0ac8850012095cb8000e613904000603953000840801367032588803a08000e3080020b11ae05000e0810f3300164880400800df3011ef8800c04ae200014155d88000c1071a000b20804087000e4c809e1ea540007013a2e0000e0f181c005a9ca5100006080a42100314c80165e9b480026d4fc24000a071e0800bc08004813c6580802a1712540016d1af0000205a9d4000ea0801faf10954483ae6788b00210182b700004c33ac8007a7212a400ae0800b4700158880067a6d8c000a1fb108006072760801080800e2700a27880546d6980002c41fd5800880801e95000c788068080055d005218800c030ad0003a08004cf00450c8012080006d0fa3988066088e21100005480800801d8700367481ae0399900078,
  0x802c410176c881c06fcd68002a76ecfc0062080074b030bb082760800c61002bac803a080024124a4d081822258a400182103d40064080015b02a624801e08004d5008e9880fc043da000bc2749d801ba08008bf04b30c80503d340c001212b6900018080085d031180803a08019990031ec807808007550048e480200809de7001db480fa08242e9000c78802a0c8574028e373248013a46be740012083187d0000a0800a02100c000e7d5d30004250350c01120db9d8004208006d902a42c80500801a230c3a3c8054080aed1001804818c08033410101e482aa080fae70007b0801a01e94400ea03b008001606d92c001808002d7015024807408097330003648010080768500030c801e08037f300115880140801c4501220080725a295c006a08025e1000bb8801808001c1026b0880aa0809d2d001e1c804c907824001e232cb00110080089f078a908006,
  0x8001df86e1ac806e01e4e8000a11ccdc003008000a308001250e7bdd001e0800c6103d128808416d580005a0815940032a14a88004e08bac4100001c80461ae2c000060801d5d0023348078080076d012e3480180584c4005a080162500822080500807e5500e440804c2d48d800600800d1308c4488012080059f01a514800c080050b0053f480069c64e0007a08008232dab1c821a08002bd53da6880e49dd0d00384080fdc90003d8806ed91794003608001250194e08088067230000608003971348bc803805341c00ae08012b5001088806c08005db1774a08028080038b005c108044081da80040080089f001cf88024080844f004380800e0e128c00060807b2b00aca880d20ee5d40064081b415000b048014080e71f0009ec818a08007b5015cf0812c3ef088007e08210df000384802008001e7080055701259d000c08263ad00032c8004080169f1b6b1c803202bb28000c179f8000fc,
  0x80136d006c90800e08005cf079d6c801ed54c28000a080115f0087fc802c0800ae700b564801208001a3058d188048073388004c0804ecd016320803c080268300607880380801eef0e2d4880d008207d10003d8805601c6ac0010d7fa5400740d44f4028c04adfc007a1cbbf8001e5dd024000630043002920800ae504d0648048266b1402e40b7304004608092c30014288044059e400036024d6c00ca08018df02f3408012080f47f001cec80060800af3001fb080860803373003f64803a0850b9d0000f080b4151b480026081556b00011c800608016f90946f0801c0809e6f000a38800208000e5080057701594d0042080013908001910e6f5100122e8584002208000c7039e28c08410182001160e6f24051003f1e40186559418000c0803dc901a63080040808d71003618802610a24c0030080517900733c80583d878c00380f1b7400120800283006d288052,
  0x125ff800061f780c004e063370001608016d9000ef48042080000b8a6d80801e06db3c00182a306c002c08014bd01ee0c8046057330002008003ad02adf0801c326aa80014080184900a430806408079f3000fd8802c080222b0520f0837608001c1080038f01a7b50050b4f494004c0809ba70011c480920800a57045bc88028a11eb8004e08045c700b72483de2a1f80000c08019a30015188032080001727dd1481185cb23c005a12a0200030080015d01d640801808024d90040508044080edfb0057588016080017f0d0044801a08013ff02513880180f33c8001e0477a4001208002ab1f97a8808408022b7004bd080480800b7b471b8080062637ac0018453754002e26d5b8006e2c6884007808001fd25d88480f02a66ec008e0832b6900006080200800d3d019ca0825803401002380804681027cc080e4080132700ff7881ec0328e000840809c7f000eb88294,
  0x8000c7117bac800808007db0192bc809693f3c800160814e61001c8c800c08021a101455c801e7b5f58004a02f444000a080033502f010802a0828223000b7c802a080015b00dfc88006065e44002a0f2c88002a08ad44007a6afa2003640faf0804e0179aa80018026d7800260803bb9018134801c080002b0800223677335004a1ab930001204b3dc000c4ad1e4003c0b8c4bf0000048022338bf8001e0800a63023a9c805008066f500a5048004030d44000613c0c800201ac90800040801d210f73e0801835faf0003284b2c4004202bca8005401bf200036b2292c006a08001b7a450e080ae081b6230018cc80020801c1905b00080467a85cc001a08012791570c0808e08013f9024f9c826c0edcbc06ba100006511ed188036593f5c002897281c001815d554005a033dc8006c04e2a00044,
  0x800e3500409080a008007570075f08062056054013009c1f3b00000c801208b824100001880120800623002e2c800c2357340042314da8001ab1b464001231ed700060121df0023e03426c000202b690001c068fb8013408013af003070800c40ec68011808000e5080011b34f4290012080015d033504803608345eb00046880740800dd5037e1080360792a4015a030cf001d40800277031758808c08005ad0536f0802a5569dc002a02b1180034080810d004500801e0803605000aa4800e08005d10027c880340801cf9004ec0808006ddc000340800685762168802a09aac3b00000c801e4e77280062080011963c28480581052dc022a055580019c08002930123a88230080610f00dec882c40726e0005a08172b7002d04800c11880400120802bf900a390805a0814323001b7c80700a04ac001203c88800020e672c001802fca400b8,
  0x26a558004a0818b9900055c803008cdec100001480cc34503400a043553401b66fd680002408d9a8006e0837a0900034480c0030c8c023408005d10162648132080c455006b308036080030100c55c8010482b14000c1a1e1c002a02b6c8007208006d90862ec80c81e47d40294085651500025480cc08049e701d20c8028028bb4003c08000ef013b0c80240800e7d0b1d5c807834dc6400c208274c90003e08114119d98001e039f2c00049ac94400300800c9500f99c801208003cb08a0f080540800c5f028e4880a8066be80036058014008a08209a500013880a808018ad0017e880307ff39801261f3fbc001e080035b0042c080aa080127100649c802a0c5bb8010808022e10007288024173140003008071fb010160800c09fcb89000008801e631a6c01ae0801e71004ad08072025764026608001b10b0c00812a01ee4c003e,
  0x2468000340838fbf0001f8803008034ff00061880260801ca51abf4c802a1372480004808e90002408008218d0e28808a0800f31029a24801e08126ad001848804a38aae402740800c11003f84819e08000679fec40805408012cd0012788020080015b055ca8805801bca8001a0ce0fc00040800b8904cd1c804a0803b9f0261f880060835f0b000074802a080480100b3d880700817e8700013880ba0680dc01ee08011f51a7ce8818408000a304434080660ded74002a0800c61004b608074080022d2d9538801c0800059070380806e0df89400060616b80022080071308007ed002e75003e0808e910001b880be0800a930029f480c62aa5f0003ebc965c02104fc124005221831001da0851d75000264801e08bcdbf000060800e8efbbc006408015490182dc805613fcf0008a08073810005cc802a088fb1900003881980801f01001438813664e534015c2d891c002a070b000024,
  0x5063800340801349041a0082f6c16904006608000b50ef7b880be0ef6dc0066029d0000a208001b71bb24480fe08037f3001340820a08113390019dc801c0a59cc006e08005c901cc48804011c3b800321e10ac002a080fbe30001a0806402deb8005a922dc4006002277c001e08013d9055fc8806ea69b0400160800761233be08024024fa8001a080059300500c80220800a0003608000bf03263480d80a9e24000c080035f00576c8032080023b182ba8800408008dd954780804e0fd074002054373c00044285440018083d9df00059480920800185080038b043e9900040800065032ac080060d9cd40036079f08001408010af001ee0861608005c9045dbc80180807d0900570c801818255c001a08316030009a08012086bf410000f4808802f25c00b404da3c003e080015100f5c8800a0800425009204807a08001af0178c08048082d485000a7080d8,
  0x8913000540ba5580066090e7d900003c8140080033d61ef0481f60800083935d30806602cbd4000e0800a391e91e8801808a77a3000038804c1ac100012208038a7025b74804808104bf0002448142052bd8002a68d834001e08c0fe5000048801a0805df100643c800a08000df012750800e070ec40010c3fb04000e080025900f54880640895c75000090807e04da6c01100eeba40058080047f033fcc80680807bf100e75c844a0801025000e80830087e38000040805b49000b288038080298f008f4880700348a800601b24780002080db910003d4802808010210259a480441c1eb40106080010f0c648080140801b3b1829c8c03a22e294001808009eb01e75c802a4e86a000260bd6127000004802e032cb800a43f1630004685524c009208003df007ac0800c0849b8000a0808c9f002ae480300804d59019a94800608051490043c880060805f630003fc80da,
  0x21c55401a208001f7080042500a429009c08040b101569080fe445a6c02469a32e800d2080261501481c805e0807ba9010b488042081c579000a4480c6080123100eec8801a0802ff90008cc800a080524b003690818008001af080026901b9310062080908b008f5c802a0b0408000a080100f01fc4480020800445004f40800a082f62d0000cc801a0592b800760b3e44017409f7a401220801bc5003160830a0825063000f6c804a08906ef00006880240801a7d07da70818c03f788000a07d574003608b892b000048807a2b19d401fc0800761002e8c80f20800aab046e38802228881c00548414dc00060800377281610802c7e15380034080b3e3001590801408010a31f94d8805e0d8b6400060803cf1025da0800808486cb0000d0807202e8f40030092824007c0800199105eac80548e965c000608085b7000f60846408006f705fbe8805208011691cd0048032057ad0002a2446fc0016,
  0x6118700046129b04001a08014210018108058080082132526080180c1590002a0800b8d0093fc801208c28cd0000188080080605f0002a8804e0800d8b00c4c4807c0802fab0083c4800808476c5000064804608006c51c6c688018084630f000138801e080139d002844802c0412840004021ef4002a08004c70ccbe880060d9cec003676fb300050cbd05000880800a570111c08266080b5e70003c4800a20bda000500801c2b060ac0801008000b308002570b8ce1007208009c7021e64807e10001cf5dd2c0809e081af7b001c64822002f154040e0800647017688801857adb800627df1ac001c080024b02538c80500805d130007e4801201f598000a080166d002a0c801e7c5c78001408152ef000a40800a0c0f54001a08002833bb4f880720801d5310ab7c81f6af50780062080033508bdcc800c388eac004e08494bd0001f08010080de3d002070801808003fd155b208002080023b008e1c8018,
  0x80033d0fb4f4801e08000711cd690800a08000b502cacc803064b78c004e3a50c0002a048aec000c0507b40012080091d006a508026080a061000334810e080004908002090439b9000408001bb08001c901d7c1000808111eb000350806478b628001e890cf401a64007200064080061701282882a608013870be43481ce08002f9006ab0812cc40f98010208021c700351c80ba03b3a00020d098a000960801877002b34804802866c003aa18dd0008c1ec508004808021970020d8803c08017b90080908030080f4210048d08016080b6ed004674801226e9e00002d92a34003c0812e2700263c80120803fdd00280080120c9614003c5ac76c000c0a22dbd000014803a04cc0800680800427453448803a080092b0021fc8014053a5c01ae078ff001ee06574c015c080153d0c8584801c01ded400b60800515043a7880c6080069d0207ec81f21d88e8018c,
  0x80d6c300051c8042080092f002760805402a9d800062a7ca40008032c8c000a10a4a8025a1adbb403dc085d51700008480680803b2103a4d4800a5902c800de08006df00d9d48024080025f2952848044080685d0002ec80842456bc000a080120d038e508036084a54b00036c800808c90c00462141b8000c080006711967080180802da10006c0802a080010d6876e480084e50cc00ae02ca8000160753fc00e0080289f0b7dac807c08000676caadc80b608132af000a3080100801e95059790802a080146f00c36c80140bc9ecb000004801e08002ab0068c88046080032901ef24821e091ee4300001085563c0f3c003e0800c0b001e9880060f2af4001e08019c70027a080a608024af00f1ec80120a7f70000808000350ae2e080221b4fbc0012080044f07f488805008003470800443005df9004201bd9c006a08001850c6b4080864ef2fc004c176b5c0032080238f014dc88096,
  0x30a4cc01b4080065b119d6c820a01b9900098ab85a0011a080191501252481664fafa0003275f4ac001c35f73c00140560a400d00809c65004aac802a08006d301ab0880261b88f400160816957002df0802a0801cc90012b4804401a05400160debb8000843e2980034080eb070008d08038084047d000040814201d84400122a1d88002008004cf004bc880280bcc28001808009d921850880c20ac6dc068a08043eb040f40804c080025f056118800613ad54001a08005e7004da8801c08008e9773790809c0aab9800387c3c88001e0807415014b0480401cff7400cc0800dcd00375c80681dc51c00a2080dd17003ce08028063c3000680b240000223a505400660800af100ac50803c082737300055880180813153001d28805c08025cd004c90803004d810000a080023b0296ac8038082814d000094802e080009508003710361510036,
  0x95d4400460bb698003c7237b0001e08008230e9cdc801422a86c0072965ae800600800685007418804e0229f4005216ef18000e08004cf00af6c801e080c0d7002b10801c20fad80014080a5a3001f3080960805f7b00112c807608001011a272880120dd04c003837985c000a0803feb04ce9080320800bf505dac4800a080012508001e70179b90018083fe8100037880e60738f40016ac1250008a0683f40194309cbc00e408020fb0cc524819e0c0cd0002e0802b7b025134810808075b500020480c208000a302212082ca08145130029e4802a4dc2780046080276d000ccc8012080142f1ced08805a08032ed03846c80424c1bb00018080115f00c720801208356f90000b48014080161900510480280e54ac0012b3c2e0002a9ac374000208005db0388b880164a1c240006056c70008c08017f50ff6b88054a21eb000ba080c1ff0006f48228,
  0x19b55000b444af2800e40311e002f80807361001710829c5967f801ec8705e0001c0801229079608802a71f7fc004e067bd80036229b54000e0801e2b052370800408002e30b1258800c0959ef5000030805408000b5047598801e083ceef00044480483541d4014a0801f490da0e8801802f2c8000608003fb66975c80a20800c77002ce88008082cc050001188030adb2e8005a0ee5bc0004082569f000264800c152a5400620800e595dfb00806408004fd125ce880f80efa880072080159b00d7cc80540800209015214801e08001519b5d80808e0769bc004e08e505700001880142257600024d48478002e08000970a0f8c80960802513008250802cda924800540810bd7004670803c11472800b8080358d03f0d880624e23fc009408001a5027c3c80bab81ef8000e08b19c043804b47c041ebe6d400024196b780002,
  0x640bb0035208037a300b7b481c4081e31300008c8186645a2800cc031720002808061570006f080241399f800f008000712bcc08804a4bb83c00f4637704000e080229101b470800a05b10400307f7844004e4c8b4000140800a4906c1e8807008009ad525af88008080558500258880600b2dd870000088030081359b0001e8801e16bb0c00581f3614002a08006530045a881886ced68009a080264b02c0648204084861d000054856a230e38002a05fea4003e0827e9f0001a88018080184301bb3880c008051170350488076080004708000c70bea050014080f94f0034cc800a083fb7b0001808038080147126465080364818bc000c940a5c00580a83a9500000c80180802669046b24801255b1f800d2024a2c001887d3d40008524f8c00480a68dc006a0803277015cc0803e48d31c001e0809f2f00279880120bfa040022086078500012080c8,
  0x8cbf000c6080634300322c80300809b950001cc807047ea34001e080019100b778803c7bbe5000f20bed6c000a0810cff000c1880da0801e0b000acc8010530364003c32e37400a20800b65011b9880800824701000788806001b958002203d10400181a3cac006201f450007c94cb78010897aad801922a90cc00480808261000594800c0f2c34000e033340008408002a50113c88028080b1b9000e8880500800737002a588016080024106c89481e0080070900894c818e067fc00048098f1f3000010804e0808bdb003b24803a0804859010920806008049690008a080243270a8006e01dbb40046080019957e31080b40f13380032080ba55003c14807608008db013d88802a29c82c005408007572f43cc800e08024430aa7e0802430cb7800129cc0ec003c03e71c00481b277400fa08020fb014dd880440802ecd01dad08060,
  0x66e864003008042190014ec804e0801163011c60801e120f340138113c9c04cc02bc140066090cd0f0000308038081ea570004a0806698399c002a01d0c000782f38f000062aab94001e14f96801cc080229d0060f08056bed5cc004008018f5014814800c080032900765c800e080029300c29080960800d01244dec80182c94c40004d90674001e080065b011430801208003b301971c806206a26800820a069dd00000c80720863ca7000120800808001f30d237080400800d556b57d0801a08059570005b4804e080074f1940c0800a05b9d4000c080004f244794806e0bc728016c0800167264de0802c080355100eab8805e080006735718c80380b4b5c01f00800e3b007c1482cc080083f00634c822e08006d30044c8802e08003059d985480180801433000b3480208c9b3c0016030510003c0858195000108808a08a104b00003c8012071be0001a0800d3d020a6481fe,
  0x5bcec00d8080392300099c807a08049e50009a0801008007bbd8f000c050635860001e0b6834000c90f22c005415fd0c002e0802a13028fc88020080c7fd00038880a80399b8039608007510d05dc83360deb20001c09d15800020a50140016273c48003008092d500ac0880b4629670002c0822d1b000ae880100803341003138800208001c966c85c805208473cf000150806008048a101167080660ea1bc0062080013308001cd08b241000408016f9000eb880440800e8f00d450801e49c6940016080011b0387a880060fd764006c1eaa7c00cc025f8c01d4080cd570046148176221ea80022080824900f0cc80ce0801f97000ab8811e6735cc01b00800971008bbc812c08017f30032f4804208017b9008a60800e0802abb0029d4802a080746b0001f0802402e6a80054080010f013780800601f0f4002808008cb88fb6c802a09ccf0000c0813c870005b8806e,
  0x265a400243d643400487f0ecc003208005cb0a43a8801c0801e25003030809c030348002c1f1e00002e6bfbbc0036031a58000e1aa8fc00de08001b7068f20816c235128002c08009a90036d080100804783003690809c0803cb50013c8803c0800463072d20803c080b22d0004988140073ce80652086f5b700018c801a041510005408001390e3ed88006afd24c00180804fcf0009a48052080235111a1f880061aa5f40012080044f01f0c8802c0800871293780800a0805803007e8480120802e2d003228800c0c93900006080ace10001ec8068a6f13c00c602c5d80208080045d1780688066255ce4003c080025708004810112d500320802a6b00709080a6080150b01d214818208007f70089c080ee08038ff0656648012100000708001b16ad4c100180f675000a8031bc0002008011e7003800807c0800107014658809c08008f92e7730802c08060ad003118813810cd180022,
  0x7b447c000808153e300040c806608079b70058e880460800269006234800203c748005a0821c0100128c80160800d1f0012a8802408004bd005be0802c065768007c080015d080024b05f3d1004808004eb38784080120902a6f000024809279b98801c008008f50558d8807416c9f000a608007bb2c168481440803fd3002244808c8a0c7400340803023000564822a12296800900803ea100339880fc083226900005080220800137401b1481e8198a1c0012080075100e67880941f7130000c08012712a8028806c02d90000200d0340000a0805b0f00387c80a404f80400240a0619b000014800a08001c908007cf00b839002a02d2c4005c080b05100108480220fbef8005c3a6100003008003c71625e08444095d0a500002880ac068640015207d30c004e0802b1300748080040806f850028f8809c5961c000b41e487800203ca168001202d494004208012790054708076,
  0x273c20001c74164800b4080000d10001611fa401003c08009d96f6a08800e13b2cc001e914b70006008000b311d730800a080f9cd0014dc801ecef9a00080080cfcd0003a080160800f5902d83480542b4e8c002c080a1e300040481da019ac00070736f200026081c7cf0002ec804608430090001c88236058a9c001617acf0003208018b90f01cc8048700d2c05100811db50000d4806602297000581ce42000180800577007770801e667b5400600800623027d8c80180970681000024802a08009f738f070801830f180000caafd48007a048434003402793c00060800b2d04ce008020080026508005bf006d4100523a716c0014274acc00240818b9f0001cc809a01aa7800b004f9e8022e2dc39404b40800c5b0127bc803208002510141d0800a0fc78c00d81fcf44005008053e901c10c800c0801f0d02141c809a080e4e9000fc08006,
  0x8122470014ac805a0805aa1001560805c08d5155000038801e0804451003ba4801208110e1001d0880060801a2f1f88d480460800fef1e4e90800221c8d40084047e7c004208003d137b1a08010080159b1ddd80801e82f2cc007804b87c008c5df224004608001fd2828d0802c08006110598b8805e088884016a530ff80024568d8001720807cf7008f3483ec0875d6700013c809401e00c009e3bb820019c080006d89d4c8802608334bd00017c800c323b64003070187c004008e5faf00006c80180801a89000a2c80ce0808cc5000778802208001fd00ec4c801a0cfa6000040805c80050124d6800ac0439e0007227f084002608009550339b0801e91f5440016084ffaf0001c8804408d111f000080813c0800bb933ab788188080295d00a438805e08052130014ac80f00800097023ea483661ae83000240804ad5030a98805c0800313007970800c0a8ce79000008806c,
  0x801d1b08d61c801c080013930c174804234f03800743d6b20002a080110b00a98481fe080096b025ff08012084554b00008c801c021fb4003e0800dd305c4688004025dd000260e966c035a562bb0028008000c1017d90811605b2a4001e0859d5500005880400667f800440800223092180805415990800040801f3906783080480808c470003c0801808000b51d7c30803c08171f5001a8880061bcccc00960800c2f00546080c202ebd4007e08038ff000e6080400800fb52519a080bc6b8418000a082b6df0004448044080018500b98c80724d75780036080413b001d8c804c08188c300009c801a0c64d0008e2871cc000c0805cbf0046a480f00cc9e400d830440402f0080c5ef0060448094ad703c0282089ca0020408005151289b88002080c8530028b4803c080258d001964801e0805873000aa0802a0818749000694800c082fdc70000a4806c08054b3000fbc8064,
  0x2ba750003c01bb9800160803f7900057c81e671904001c4d26c98001e09e3ddf000014833c0803a310018d48052080018d00a6e0801e0a493400540800b4715396c805008007610135d480a002d9b400801a173c004219b9e8000a0680640038081a3d1000a24801c260c1c001208001190109c8802c0800c89007420802808014d503e9708090083af000147ed89800ba196b7c009c0800b8d005c44806408021af0026348030ac05b400380c09b49000004806a08000170e9f708048080157f018ae080a226cb5c020449f494000e082069b000fe8801c36ea00001a080013d080037301708d002a08fb41f000028803c08000bf0fb900801e79a324005408001c9080027701af3d0210088964700002c826e080f89f000660801808000950800493036b71002ac57894003001f17c003e080115f001040804e080022336703480f4097fd4000808240190002e4803414103c0080,
  0x22b8e800806ce21800101d293800060800a6f0103ec80901897bc002ca53cc40048024464002a080aba70002c0803408093a70001f8806808033350005a8801608002590c97d4806c17f87400aa20b45000ba0803fcd000c2c80240855a1b000064801c0802bfd003894805008003b300a5ac802408004b10037e4809616f3a8001039bfe8004805b2d8003cb65e0000c69952140008081473d00021480460800c9d05bd58802008016db003db885820812947000604815c09d8f4001e41ede000700800955049d40800203572c006408076c30037bc800c1cc47c0072086dd0f000138805408001150369f0804808005db10b84080240800abd048648801208021e5002a3c801811fa9c00300940f6f00003c806608d4f8003c5a5b80001a02c5ac00c4422f04002c022fe4004608000df26ca60802a08001a541e9d480266d66c00048,
  0x80244d000d0880360800eb7006c3c8062080083f080091d001bf900180800373008708803c9c3080004e4810e40060c77da4002a082069900041080820951b400540825e5f0009cc800e17b1180004080f92500060080d847bef0003203fd34016c082d3410001148026080f0e9002378800c037b10003a0803c4f0013ec800c08040430004bc807a08dc6d90000708012080028300c074824c35bc0401f20800a7b01b010805208004bd19c40481d60802bbd03cdc0812607061c01b42d4c2c00182e2894001e79f560000804ae10002e080c1010006fc80240800b1b001b9c802c08036bb00651480ac223fbc01580800301015ae4803c080015b028e648022080038b00add0807408003fb1adf2880240800be106482080160a51d40006080076d00b7a88014080c37f002b4080407f764000423f900c003672b6d0008c08001cd0d71f8842a93b18401c4062aac000a,
  0x806c8f0013f88038080050300fa188012080103900393480580803d9d002544800208014e30114d0801274a7ac000a0802c9f00a398801408001bbabd5b0802a08004094590a48294080ca4b00119c80fa08061b500b3a08002d1017c0076a56c30006012eb500018080a5f7006e4080200801387000f8080220816cc10000e4800e0570a0004c3797e800b408000bf1bb220803c080abfb00082880fe09b644020a0346180198080015d04d9488142028e6c002438d204001209070fb000018801408605000400800b4720d51080b0080158f00cc7080340930a800440b1c800064080481302b1b8801aa6b3bc004008016db0025a481880a00d3500001480300802e0d0025fc8004096d8c100002480ba2708e801ced2030c00080800455005ca480060803325000860800a080006d0f9bac80560814141000320816c0278e8051e028324003c08091510003dc80467774380018,
  0x8020ab00528c800c0800959010dc481040eeebc0174083655d00023c80462413980024cc2910001408080f5001408804008010e7001ae88002035f2405a02e29dc010236dac0005208046c703ea9c800e263380000a082e49f00005480020801e07069898801c08005090056d0800c051d380068080f9a3000a58811e080139d003804802a23ce38000c080015107c7a0802408077d50021488062b6abe4005408008e90044a4801c0801a51001c5c801808436d50000548090033c5400540478bc000608052a500033080240800fe90042d880260800bcf00b7dc810225af080028081bec9000258805a081069f0008ac801ea3db08002a112ecc003001af04001404540c01d4080170900370c81a4b213b40370080023300aee48072092100f000018800c0235b00042024144002a080025f01d2c880120822945000834802a1166a0005a08001072e7bbc80ba,
  0xd7bfdc0012087e355000050801808053b900c5c08010080002f274b60800801df3000100a077000080819eb30018a08016081162900024c800e6074480018bab0c80030081066100354880360803dcf000bb480a820d01c016003f4a402a806037c000408017cb05c58c807e08066b500b32883e6080013902473c80280810127002e74800808004ff02452c806408011d100b70c8036080f305001698800e01a44c0042080169f00762880c4080002b5c733080500ef4700070026d300042080cd09009324801e08000650800101d84d11004a87583c0048087b4e500010c805a1ea9e8003602a844001608000c7211b0080c66dc31402b4080623b00673480220809aeb0002b88096052df4000e21a58000c0080c613000500810208006df0085dc81d251f0d8000e0800301020b048016080002f15b670803c080013d0979c88044080582b004610804601fdf4001e0208f8001e,
  0x803821004ee4801a124a20002e10e774001a3411b0002805f2800066080b1bf003f9c803012bc04008c080038b00a56480821b433801684027980048080017b034038803ebc8f24020e02724001621fdb2c009c0800d03076f5c8174094cd40020080004f03a6dc80dc0582fc00540800b9900af7481da4cb588003852cc8800480803c6b001ce8803a080006709a7c4807a62aca00012093a6400060a2b30003c0800067080022d14f7290024080085f18f1f080280401a0000208146690002ec80460802ac502043080140804705000dd880660634e401fc079c4404bc05af54009c080337f00120c80364725a8021808034bb0045888028080009515d3f8800c0801b5500b0d08038079fc00004777858002a08a01f30000248054080d9eb0007148074080355102c28480780801a69097d8c803a401310000808016550701208066,
  0x80006102dee88008080013902dde880c6080033500653c801608017f5002940805008000e90ad6608016622eb40060080033d0b8b0c806608007b50026e880660804409027d2c804211ede8008c0801d6900350081140800cb900816881da1bdc54029a84743000be1d9ae400800800f6709b89c8114183394018a0800283005a48800808084e3001478804615f234003c538a7c00180c893400260850183000058806a080222b000894810e080125f002568803e080836501435c801602bb90004468fc1800040800a81004080803808011fb0b5630800a080160f0cc45c806202a928001608155d5002814808408058bd0066fc829034ed1c03ba080f58d000e9081ec0801a7b001ca8809c1686e0001e080105100afb4807208032c90290c080d8141e5000281ff2c000483a5b7000660801f85016c44804208000b50a956080480800337005d3080021b28b40004080586d0025ec8018,
  0x1bf24400120517c00066768304004e080151101b5f8800c08066290011c082680804f07015f30802c0800ad900509881900a3ba8013403e3f0005a08000c108001af035e9500302216740016080058f51f0908066d89c3c010abadf3001065e923c00f209d90002688818b00020a1a770001c0b3e380024049e90008a0806c2b00cedc8012080051508f2c880500800679112fd8805208000353f902480b6080057700ef488010073938000e08000610b9c2481200a57c400ee02733000f2054bd4008e09dd70001a3c887c0082080006703f5e88054080f865000e708044080166d242ee880a8080254f03095884003a6de8001e0810f1b000b948018080041b041f04802c080a223000b4480880801f010124d4811408002771797fc803008004fd00c4448002080019108001f709e24900a8122138002a080034700edac8012036d700052081b5bd000c848012,
  0x3e47d402b20800d2b2c6988800e02703400060800301187630803477a8e800aa8f76c4002a0803bff00308080420cf4cc01300804553025e248030b44e9c005c04825c00120c3f20000c0802ed30144088012081196f000704802a081573d0017b082b081c3f0001a1d2ad4002e0874200014161a88001008002e300e8f8802a08015c1015c24803c3b265c008c08003e5d11e5480e21b501001b8080046903fc8082bc08100a50017888014080904300c460801e24271c00820fff6000a223b89c003e6689e0000678962c0004406f44000c0800fb3004d0480422a3870037808000c50204c0802007210000180d26d0003008000a306b9b0804c1c6f68001810cf080014080002f286280807808018c1053dd0800a7af48400305a16bc0026d066d00004080222100b5f88002214e640030,
  0x800d810014f4806c0800059080065304dd3d00720800455060b888026318bcc0078080673100109c802e080260b000660800608008a567250480320800eb70030d0802e0800b2901da24804844a7ec002a04c230006e0800d3f07613c802e08027c1000ac880440801faf010510825c05ba58012861a678043030c528008c08003e5009fb080a008458470004b0802608abfbf00009480401e04bc00060a0e180020078c58008223d78c008608021b3001178803009e0247000008805a1955ec00420822c5b0001f08064100002f0ab918801a0805197001f0c80040a69f1500000c801e0800445110d90807e0800cc711facc805608172390004d881728f19fc0080080061f060614800c0625ac0072080045d12de38808828da48009e37d65400e208014e700ad5880365c0a54003692064000021d35dc003c0800ab535baa4802808001c93ce4b4800e0e7e08006606845c02f8,
  0x588b0400320800425003a30809c0d01c802f2080e2af0010bc82ea14b12000063f16b4004608001df343fc8801e794d0c00140801a050c13cc80522df9c00060040500000c080649300c0a880a8023538000e074dd4000608096ef0021d08028080015b2d1ce0801e08082cf000624800c08002410092f4802c17b8dc026208002cf0a0ef0802c0800061080017f11e70900180800653017dc8801c1adab000540800f47004d28808001c078008e82a574020c08000fb08002570ac03d0504043c94001e14515000240804e1901d258807c08002ef008a3080120800a850060cc800c01a7b400202bd14c001c463224007a04fbe80022080c365002c94802a0804729003cf0801408007e10ab8d8803a080ada5001ca4804808000ef011f1c802c08196d300041c800a080b0e9005c28801e2bc5cc006c06393c0002059620001008007c309a380803663c7bc0030,
  0x86efed0001448024080001f07e57c807208011f504c200801a047144001e080a4d50050f08084086ca2b0001488078092698008a080c9eb0004c4801c06bd8400200800c0b059c2c80ea2e7e18012008002ab17b1f882dc01b640002e027e3400300443dc0032375020000408005d5adddf8800608004c11bb694804a0532a800ac080085324a260815802063001f6081eebd000fb4802c33aa3c00284321ec00380800cc700305c80300805ebb00025c806604b140001c08023c50010988078080017b00d3f88054080078d026cd083840801f75008f8880600804483004ed8805c40e9d001e40801855000f48800e0802987001934803408001cd02f454802a08013ff0502508006080018d15ab84801a6977f000360850e370003a4807e70fee800880233e80014082cc0300005080220800097433434808c0800ef9025e8c80ae42b70800480801d75000fc8801808af280022,
  0xc07958000a05cfdc00a80800125015b4c80066ca1b800480800607ca6db8800809163e10000388004088aca10000608030080067900528080802bdc8000042240b8002606ba440036080014b08001f30d1fc102ee08031a9000b8c8018080101f002894805208001af0649b080aa029414006c037b34030612bf98000a01e48c001e2ec5a800440802e7f00eb008120080440902264080400801b3b049a4080385e1330001e6b6a4c005e08010f3021948802008001af0932688010080049d00697880120800683002ff4801808136bd000114803c0ad3c40024080088300d1048036bf5ae8001a29815400c49ebadc005ab5f7b800389335780046075e7c00b408001d30ac92c801e0ae0d80048080a3c7004158803e52811c004cbdd6d400a209ff0002180800abd004130800408004c704e1f8807a08038ff016da480c6081716d002458808e,
  0x1eaa4010a09635070000108004080008908002c510a4190030080020b0540d8804405b7e0003628db8400300d4ecc00965d7e8800a8673cb80006080062f0800737004a85001208004eb16fef8801c0802c93013a108030080064d03ecd080aa0824b33000074800a029238002a0801091078b04804a1428400076080063d01d94c848e032df8002a0254a4037c042a5c00200800905006adc80100800d2d357ce4800e080004f080006b72d371000407576800180800dc74190b8803c080015b00ef408044080099b03266880160574bc004e56595000089ec660000608078d9001bec801812195400dc080017b07340480d80801307003594806e0673a0007e0800eb903f3a4801e035098000a58f23c0002728290010c080034701b6488014080625f00997080b2081b181000084805a080550701864882960734ec01a80800d3d174c84800e0804c5701942080de02f29c0036,
  0x802417009a5c80022ba57000161b6d5c01340d9454002a08175f3000098849c08000d3b6f310804e79edd400440801b37003244800a2e9c680020019ca800340871e6900009080440804fb700bd88810611a4ec005a02f598000898c6c8005abe5d8400300f0d9402be0ad4f8004e23a3bc00280800d6929a02480141776ec001608004ff0232f8801e08001e74080e4801806da34001e10ce00007e08001c912026480320801d210176608078100002906e0f0800408010b10063a88006080467f0012fc805abff5680008022298000a080246b00c354804a07fe10001c0801997036b288048080e1ef0038e8803e09140f500002c80d008028df00485481140800713043f7480720800557722ac084f8083190022e216aa400aa083df4900052080060f744400065a4838001c080130d002d30801208001eb0fe9ac806e08010f127fdd08016,
  0x80016f02bf808138d222b0001e0801e2f0b796c800e4a8a78004e0805cd700219480e20805189015588806e080010f080033b03babd013801d54c006409205d100003c81222d820003a608005fb00ab3c80c208044fb01a1b080a00800d210020108024823d58002401d2e0000e8e7104002202f1000074173d5800907bb01800360301f4001e080074b0508908048080c9890005c080040221e8002a08000c508000f130fffd010e029a18000c5ad77000740a484800369f64dc02f8080ff4900020481e2ad38a8006a080011b0236f4808c08027d10b039c80360954b0d000010807201a08c004c080079d050a0c802612b4b8026e08006b91138a4804408f13a500003480120800e1d03c2808028025ad0009e2042140028055ddc00141af984002a0800397008728800a233a0c00c626c1780018088e62d0000a8800621252c003c,
  0x1f2da4002008021e902561c801c0802acd000bf480084171e400240803a27000bbc806a08050fb000348801e11810400020804291012128808a08000c108000f101b275000a416220008608060ad002a34803c0290fc018a1783980284048500026e0802b330031bc820c68476c000a087415b000048800c01c3e0000c081085f000a08802a08016eb000e04801a08000ad24e140800a080151101f4dc8008019f04003609d0b0d000010802808001b106d6e080f208008bf0049b4803008007bb006d348010080026901efe4802a080011b02d078800e0800239019754800608000171c13808274165c18006e08039250042648172080ca01007488811c0804ab1003c208456080c54100040c80a008001c9079f148026026ea8000a08087bb00074480080800b8d00bcb480220809749000600800205302400188c953c00160802c3900096080ae087c58500002480180941aa500000c8018111f540074087bbc00be,
  0x800cf70061208044161cc8000c083657b00008081d402e88801f2995adc0022080401b036a5080202f3ab00040083ec35000150805a7d2c4400c268b44805f208003f131d28c801a08035510275608016030d8c000c0bb86c00240800ffd0033cc801e080002b0fa66880020bf74b1000004802e08004630b14088006117654002cc2416c005207977000120800cfb06c2f4802a08056d500e35880480800c6d01b2588044080de0003408007cf1dd4388116080b6570015f480040802c2f002cf4800e51df18002e0805d650072e480e6081c687000100804e0801cf9000dcc8024080122b00493c800c080107b04298c800a40821000360800679315c0c804e0808be1001a5887d6085360300002c80240b0a44002e8ca528002a08003775e2084800208000955077c0801c08000df15526880480802f090004f8801e0800da3002c648006080005309a650805a0807e43000294806e08020a101bee080fa,
  0xb55db0002c134a2800c40836f8f0000f0803208076c301318c801c0800b7b012fe48002080119b32159081b60807a9f0002cc806a0800cbb01f350817a06ab2400e608000c7080022d01e8310534058468003a08006c50154d480243c4aac004a0800f0b04b6e8801c1800005080003d6bcd6100540803b9f0003d8807221678c000e6deda800766f8574000e074e10004e1b22340012807550006408041f900043881580cec180054090bf29000010802aa491c400700826b6d0000cc80840e5c74006008001eb00f294802c0827d390007b4808a080b111000db881060800bb7003d8c813e04b7e003ea08785a7000024801208002e700b718800c080009daaeef0802c0849715000038800c368da0001e0809a1b00094c8058080065b015e34800e038368000c08054b30038c0800a0699cc00083e5a54001c08005cf008034800e064f4800360807a5f001fe4802a08011271d76f88034,
  0x75382c01062aed3000382553a000840801b8318a738801250558c00700801bd9073ac4806e53dc5803d0080244300103881d02cf228002a088b7c004c85fb9c002a080a53b001908800202764c004c081f2770013748062bb60b8003c08079ff001ba0801e080606500059c800685ab28006a579e64005a083b9230002d0801e08069b3005fdc80480801df50d35fc8044080af5d00035c80be0800e4b004380803c089fb59000078805405592000720800fbb31f04481d60800259080050900a51101620852d400e408079af008fd48046080003512856880660802851001254802407bfe4000c0800a1f00972c8014080f367000154800c080008b08000b5410a7d03ac080004305b4ac80747480fc002261cd88004e080043f00b5a480320f048800ae082270b0003f48036080025f0130008028080080f001fb080600855fe500015080a80800097041760802a02f064000625e5400078,
  0x8008e900399081c20a04f400b602c300000a080b747000b9480e409474c001208006df116700802c41f55800180c6f8800480800b931d774880f40801a4d001800829a08750c500003c801e0800097382110803c0800cb50270d8800e080abbb00149c803008008693d4a5c800c080150b249964805a07c8b000246540c800480ff6f8006c04c5e0000c09c1be7000008803406b82000c8080100f00971080a0a54350011c0ae27c7000008817451f8b000dc08011f5029298817008049b500eff8802e6604ec003608118a3003c9080423afd34001a0fd7c8000a063dbc00180462fc001a080134f005320807664827c001a0bc30003a202831c005e032100000c0800dfd0080e880320788840012075ca0006a08071c30004bc80180800a853e48ac8020081ddd1000104800a08003fd0188588018080c8cf0013988108080103f0015a88176,
  0xbf167c002808050d501a88c812004fb54000240f918000420e7400014086978003c0aed6000420a41ac000602ae90008208022db0a7634831e82a8b0010406035800040806e3b00c3c080060ab737100000c804a08586450000e08030028dc000b408195a30006b8801c08033a302466081e2435a94034c02aad4000e0f8218003601cf4c0046082395f0000908038080002b0eecc0800c080010f0800125115af900040801271026e20809c0800c910bbb488050085a713000028802808024b50b5ba8804808000fb08001911e2f29405a08009770879cc8044173234010c080009d0a1ebc8038080218500074c806c08009eb08a56c823a08a968001e92a904009c080091d27fc148022080059f0044a080320800e8710a44480820812c1d000798800679bf0c00660800e754a4a20804a10289c004008010fd00216c80f208083e7000a28801c03c45001a008001f700a07081c0,
  0x80baa300076c812c9a009c003408005d10055a48020080037703d0e4805a0212980058082a2590000a880600801e2f0030a8802a08003f50175d4848208014cb00c3b0819e02842c004c019a04001418670400040800e1d1e3a2c802a313b48000e08002c53c1e7c805e0800b93001380805a19c89c000c025d640014080038b009fec81d823808c0032481738000a5d1f14012e04aa28005e0804c0102508c8006082903300024080969083ac0068022e44000a08000b3152370801a0cb8753000004803a0690a8012808008e9002438800c08000f10d84a0801c080bfdd00217880600826cbd0002b8803c0800859001f5080ce080003b18437c800c080071f01db3480160800779007d708036080041910d9648002080006b08000c505c8a1000a0810cd5000b7c808c0800a9302092c80040800d0f006114809616650000440238d802ee0cc67c0046085936300003081ce02fc94008c,
  0x800d692c3c4080b40429a8002403e670000808000296c80008054081abeb001e68808846b9d80014080015d08001f300b421003c030a2800422a6e84001051b2ec00300fb904004a3f2ed000345a2da80092040d44004008001752b52ac80560f165800660801f750baebc801c620b7400480813f87002ff48030bb218c005c08029c3005404800c72db44005801a5ec00120800e173ddc408030080356f032d6080b60826bc1000064800c080beb70007c4803a033c48004e0801d39000bc480a451315401fc084a1b300003c817a080279b01cf6884a00654f8003a07920c003c080061109a074805c092541f00002c801c042144002604b7f0002e08063430007d48042081fd6b0013b080c8065cc0003a038ebc002a1d7a68003208017e122b514801208011c300a6d080541f05380034080001133c5a0801436e1c80006,
  0x80ce2100127c80180800d8500d85c800a25821000b008075970022908006080166f0018ec80b40802e3900053c800a08005cf05ce68802642b0140018080051b29a1c480b40802519006b2c80340800301061adc810e0800bcf0c67808036080184901b054801a0802f570077e080100800043039e4080020822591000dc480060805c75001970801e04b20c00060f25e800880852a6f00034880180e9ce800261ac5b4025e0857c1900022081ba2df5dc024e0800da3713f90823808016bd0325e0805621886400dc08039bb006624801a47fe28005802caa800c8083868d000068804604cb3c003608020890261308056081f1410004348052064c80000e22c06c00100800f3100a974804808016e1020c648062744d700016a0856400b6045158003a080013d24a074802a14d27000b0180f100058080c6a1001f808164a265c800420a0064013e0810a6f00024884fc,
  0x80003508000bf14cc3900de0baa8f30000048078081b121001cf480100802c7701770c800c080e761001c5c802a080011508001cf12ccc100021496e40010a877940048080285b054c9c8002080068500a048800408000b3032400802408dc180068080283d0006e88138080b33f000e3885d07af4f8000a09420c000608007f7003d9880240800a3d01ec30803008144730016b08018080665b0083a08002143f4400ae076a800144020e5800a60800d3d099924803e08002574f9570800408010a30396a8803c080c7fd001050801408c5b8002e08013ff03b394800c13bcb4009c24b61c000608018d1006d50801e080016101635c800611569800320b22dc002a0226d0001e081cc4900043480700ac59d500000c80120801fb5003030803804856000be08004d50043ec802a0811eed000690848601e02400020800a7fa86c4080040805123000558804e02571c00fc40dd9c009e05c0d8002a,
  0x96d31700000c80540800e1712ee5c802a13d580022403b0c8000c08010210236e08012236a1c00169d7f100048081ed3f0000c0807e024b34009c090e9fd000054805a08000b308001991b3b2900bc086794b0001a0815408039bf00fbe8804806ae180006099c3c00125ab178001e03a46400f03927e400560804a030008b080600dacf003ba080161527e884818402304c002608073e50031d8803010eb4800c0080afb7006158800a08008a50ce61c803c082a7c30004ec8018082231500051c8032080d2fb0029d8800a01dacc003608035c3008568803ea7caec010808001c107fad481f808001cd036d64808208000c10e2cf8803e02ef54001ca052640054105084008405550c005a0804b43000630802408001bb730b1880500267c800580802a2f000918801a2332fc00880804e5f000a148108052b6c0074051a7c00e42a017c02be,
  0x3027540050225214004c01c44c004208040a3001578802408010e7041280803013b360000c080521f0007f88054080007f08be60801212ac74003008007cd247fd4844c32873c00900801d7100947c800a08018c70dce908080080158300fa9080fc0804465009b988004047550001a18355c0018bc3d3400068e74a00004080298700bd188018ac3db8002a0800b1b007e248030080031d08817c808a695fa000080800fa70040d08048080010108001bb1e46010028080b7c10002d08078080006d1d9ac08072080010d264f54800e0509c00052080017f011ae48032019ac80034080009708000e50319b1006e082dc2900032c80640801d09001b9c84ca080028300ac48816c080801d0006c0802008000e501880080c64fde0c022e4491980018080611b01595880420803d7500526c80120805aa3000bc080160800097043a1c800cc58eb40048035f640018080472900ae3c802001cffc0040,
  0x8015912ef0d88030191fc8002e01f4ac001a862948002e025b0c001e2000003ac800080e60fb73403ac080049d26e4f485be0800a7548daa0800c08001b1051b288078083868100004880240806727000bd0802c081de670000b880600424b80004080220304dcd080500804bdf00bad0803a0a1784000e080006508002f5114dc100180d619000040c5ce8001a081397b000bb48004080181d03b8ec800608039fb0528c0802c081e0d30010488016080903100426c805008129af000314800403ec1c007a08191150006e0835a01b934005a0800d4f0011988022080549100332480420c6c30000c0801e890f95888090080094d003be880ce08026ef0063ec800c080048b012e24801e080399b00068880060852d3f000034801808005cf00fe14803c080f7eb00041c800c0c1ec75000004805408002411d7b2c80c001adc4004e1095e8005e2afbf40024080708d0003b48086b177780348849f08000a,
  0x82919b00016480ca080010f0800305071869007a09332df00001c801c08000650484a4806e080a7b90005f080ca276fcc01c8027d5c032040e4dc00ba1eaf4802401299680016080028d7654d4800c08106310002c4801e080067f0040f8801471d5b0002849a7c00042081c50d0004ec8090080337f01eedc801423d74c001c03012c00560bfa500052083b46500021c802a127218017ca4d4a000303f994000c60800935004994802a6a7de000541ed7080022080f79d000fe480320828a39000d10800a0800c5f0018cc802a080004f033d3880a80800c6d1163e88018080082300b238803c0800745009210822285406403bac010f800806b31b8001c08131390000c080540801ebb0025c8800c043c80000e08239d700098c805208000a30191408008080335b0006d080183d4980002a03fc4c00303df714007808003df003b14801208b4be90000288018,
  0x80238f09f1f8800c20ce20007208003fb0e3f0480240511bc063e080219500ea28800c08015bb004a60805e082c1430001448018080017b0b3dcc80546351fc000652a880005c0802737007198805408004270db8e08096081289b0000d480721e05b0006a7c13c4001a081990d0000c8803a0800dd30588e4801a8a9c200046080014b0104ac823a01f62000140f43d800c401a6d0000208001990dffe480e451359c001608005cf07d9b8801a048604001e083053b0000588006036364002208050470041e8803e3e3f8c01ce107fe000240800209006c8882260801f0d03bf1c803608018d91e4da08020080c2cf002420827a08031c309288c81dca13e6c00360802573000e088042080020b2640748012028720003405140800543acd10005aa47aec000c08e494300003c8036080026b01d4788096080013786d054802408000c50f5f64806e08543290002a8804e,
  0x8ae1df00006080200809c970015e0808208000c1036bdc803e0d0a60001609ef0c100000c81520838977000430806c859dc8009643423400c6960740008e080045547edac833808014b704771483a2d520900076080affd00075c806002712c00242e9614003805675c001603d3e0000c0359e800180d6ed8001802f3e8001aa0d84c00040801d1b004a648048080142f000f0c8036081b03b000090802a1be7fc0054277f140056080663b015158800a080243d001374800e01dde800180801a7b0074d880280230b800cc0800907004a4080241a1ac8002c080558500062080100821b0f000600804202391c00240800a13037974801210000530ae210801e0eb9a4002001bf1c010e08013d5397f88800a080364f067d7c800835c74c0016080044f059718801808001bb430998801203c054007e08003d102347880ea24555c0006,
  0x8001e701174480341c8c54003c5b15d40018080118100246c8042033e1000120806b0f010e0c80980372a4001c0803b7b01625480380ebbd401000802d65005094832a0800107080011901332101264b82d4002c080059f039e0c803c01d14401200800c890bc6ec8082080003b076980805c08154d9001a98802405d580000a08001b7bdce04800c080161311dfb480140804ee900058c80a8080aa5d000194816c08010a500a5fc80782df054002a0800bb7075cc08012080103d042dd4802608008c3117dd080660814dc700011c80780806d7f001d14809c01f0e4000a22c038002c0254b0003c456b98000a09873c003e0808ec700035880d80804f75008908844e0800bfb043794804e08019330f9600800231093c001e04e6400042080059301276c80180803e0500857c800a1c0698007e09d929700000c807808000ef1a631c800208059e900561880520fee44000c073bfc0036,
  0x80017b080032b00c045002a05de78000a1a28e4004449f6c4001604a4f0001e08001af0094a480480800a1f84b52c80b0731dec00300ae64c000c0802113020d8c810c0805707000894821808006c500a8dc81cc922a9400d80800f675a9dbc8216046350024c45aea800c608005110232bc801e080109102e77080440801541009db88006080975100e1c4800402dbdc0014628e1c0018ace814006a081d8430000d8802052299800120806403008554800caec07c00300803f65036adc807c0475bc000259fb70001c08056390061688038080085f001eb8805208013af00111c83ba91bd500122080031d01a8b480c610000430395208066019aa402f2bfcd3000ec080137b069f6880580808a4f005da88012252894001201d0a0000e0375d40070080092f15b2d4801a01eeb0000cb4c908007e03548c003c080e0f900032c8090,
  0x7dffb80008080434f03524880a8040bc8002216fbb400082fdb6c00fc0846e4f00021480b4080332f0014bc80e20800bfb07bde0801229973c0006080013970a7f0801e2bac94008008000650276c480e270e2d000380802a83002ec0861607ec3c007408020290f584c8024080a4630002a4801c08000e308001a5107a55006c01c9bc0054080892300b57480063a3fe000c80809167006310805a0839fc5000064803c2b285c00160800859466a8880140cbdd0004205479c000a8e996800382b25f8003a0800119080015d00fa5d0012080101f044250805008014b1032b90801c08018550d9c08800c080296f010e00826c082cb970000c880fc5402f0014224324c023012574c030c0815cf100236c80104f20cc001e08008330057a88048080830b005f88809c03e55000180800b2942de608060080009d0710a0802a08030a907c95c8044080061100b044800408003d1059d0c8008,
  0x8066950116b0803c08014e71124a8804c180cc0000e047e34000608525c5000068801602144400da08054a90032d880180897f8003a1053240062083cb0001007ee100032d2aa5c003c080460300064c815077108c01382b2c2c00340801c55009924801e080a10b0043e08150080033d079e008002ba5dd400160801cc9005d30801a08006172140e4803004d714007e58724000886027f0003e14ccbc002e080128f0189a8803c082537b0002a0830c0800065053e688164080848300a9008004080044f103f688006a9ab7400066ae9600030080004708000c107fc81002008000174d47c0809006f52001120315fc002402d984009e08008f902c978804608a7a4d00006c8254081c79f00041c804c080097716af0481220a734800126b2d54002403095c005e0660c0003c080298f000ee8801a0806ca10015d48018157cc40016,
  0x22a7ac039a06535800422d738c0036b494f8000e0801d09183d34804019cdf4004401e58c01f208004810b203080841fd99801a40800043080013706a40101200801bc504ad408022125f94000c0804bb300cf0c80068d0a6800360ecc7c0006661020001e08adc2100003c80140800ad90058ac801683b5f0001a95c5ac000a120dc8006604a8440012080076d006ee880380800313016768801e08011fb0014fc80040800a5706789c80068f39b8009c1040a0002c0e92d8001008005db015b58802c1dd290013c08008dd6fb4188090075a68007808018fd0014b88036080768b007cd481e608a066100003081ee0fa61c00ac08006a156726485780e2a540046080028708005a7005be1001406a10800661c2aac0010700cd40048080007f0dbf248018081cb190019d4803208009f7002668804e0800cc7001304801008001cf047394800e,
  0x61d64005408004b10189cc80a85ad2fc0048080024b03ad64805a10425000140800821004598800408048470341a0801a66b6bc007286b5e8034c08006cd61b3f081f40540c8001009804790000188006080170f028c7480502ab66c000a44ab28006e08019490307948022080166f020628808408000895a438080200800b93003940808808050ed007dd0805608003050156748054080c7cf00016c8004102d8c000c13ee7c00360815d0002a080025f1c34648012080023b0800313008749012218b074016e081192f00078882340a6156b000010819e080051b04c9548228237d2400fa42efd00008d718c0003001d06000b8120c900024019a28000c6e3cd00006082a0f700009c80b608004c1006fb880341d86b00006083b01b0005c480180811f4b00309c80080800ac1005834803c2650340046202560003e0bbf5400b20802cb70007808002,
  0x80138b018c7880aa02d0740046052e48041a3473dc005a082c6830002408018a94b500020080123100e8d0800408003e5080062300a069000e0801b7f00974c800a9fbf5800a4080350900cf70800a123d5c004408062fb0002e480660801acf00ef18810e0803b1100925c804c0800d8b004824829608001910800679011b49012a9ff0e400a4336d940048080029300cebc804208057d300cc3880160e0f7c003208003350113d8801c0807e2b004830800291d16400120800d3f01da38806c02da7000d217312c002e084a7fb0000908248080b0e900b000821408043af000438800c0800ddb082440804401d4e8003008bc1e900005880340800e7d2838908020085d3910002b0804e23869c00949ab66c0024117aa400e40933540030088eb8b00003c802a088d05b000048824208002b304bb548144081947d000aac80360801c5506d21080100834d09000090801246854c001407dd74001c,
  0x8026650ae71c816c24414c00506bf6bc007e080003508001f70b7c71001808e1cd100002080be1c2f0c0018080102b0f150c803008001c916632c80a4081e07900110c800a01ae6800b408000c505cd30813a0800b1501d73482dc080047f00ddcc815408008ad0152ac8032080371b00c8c88078026ae8008e0800e2f0c7e3c80380f1b2c0034080031d00ee5c80182f5434002408788b30001a480120800509003ca880480800593007698802082bc28001608001cd00f0fc822e1ada8000f208015170016cc804608093e5000210805453ddf800c2080bab50049cc803a1387b000fc080015d00e8c8805a081246d0001bc8074091391b00004c83120825f07000698811e08029a1002d3c800e02b9a0005455b6e80046080dc3f00456c80060800d81006d2080180b32b00006768f24000608043e10017e880263ca90c00660800293017fc0804808011050013f0808a08c907d0000148058080582b0021cc8132,
  0x207b6400020fe798004201c814008488edac002a0a251df00000880280815d2b0015a8803e080279d0f20cc804c05544c002a080c509004260804808077e1006a5080389f39e000040800bf50015788236093a1c002a5964b8001208007b531595c800c12196c008a080561700935880fc080018d080075100d67100780800ae700bce08060080dd0f0017e080180843eaf000290803a080071f00989480500801b370035d480120252c800c00813e8f000d4880f4080112d0061b080600926d0000293527c00480805c2f00a7fc801c08f7cc0120080cea7000dd4803604fa280102180000b7c569c82760802cff00d3c8814a2f0f4c000804b08c002a129ef0001c0800971017c28803e080049300b23c8046080daf5000f30818c080f6df005c88800633bab4002608000350bfc80803c0b5d4800d069acf800320800f7f07e07c809042154c007808053630005d48078,
  0x4408c01963608a0001a0806601000b9c809607150001c07f9980000c0e9ad8003043972800140803d75003ee0804679ddfc002460aee4005a694668003e05bcac003a053b0800aa0801efd00094481185bf674000e08058bd0091188192081bd31000d9480287e3774003808006a301ae6483fc080181301fcfc800417c13c001e23aeb800ec0800a7b0063b0807074de1000122c7fcc00120807f3d0003d88066082d4130004ec800228d038000c080154300134080d02fe3e0001e11568c0030080048101190480b60d395801aa0800eb902e73c802208019a9073380800c0800337005bf8807e080af9f003bc480361e8400005a08000c76550748008080cea5004a0c80480800407005d948046080064701bde0809e22778c0106250f98006c08000bf08000c113260100780a2930016808132e90000c082d608024cd02ad74800c,
  0x91bf94005e08011d71e06a88006084d75500035480740801837008384801c02e50c00083911ec00220288d8005a241b240036a7dfd8002c13b2b001060800ae500f054801a21f110000a081b6cb00021c80c8373624000a9980b8002008095810015f8806a080398300eae4806e04ef5800b408098b9000700808e0b4ce40572206300004e8370640046bb435800da08003ad521d7c8082080279b007da08090080010743e000800e080f2db00074c800425143c003c10308c00260805f110004d8803a08006170329dc800c18656400141238ec000c196de4006608723fb000080806c080489700c90881360800b032d1fbc81040c93dc000a080080f16cf2080300803e81000b4080086f68b0007e080224b0038b4806a08001c105cb20807a01b08c004e080253d006c70819e080035577c83c80a807f07c0094080081500c15c8188,
  0x8001c100cf6c809e08004093f9160800483c05800ba0800c6d0018cc81c20801f01028ce080681121b00076081d8270010a480da1b5a50025c06e6e801400389080006b2e914002a189a4800166f92340102b178a800840800a57002a60816a055d6c006c081f69100023c802a08006651a6b60802e69d05c000e01f67800280800e6b00f9a8802c117c80003c13bd88001003fcd80014080065323954080c40855b55000078822e080010d080032901e51d0126080044305649080aa080484700169c80660d9a5000f0082d001000b508324c1f3d800c00db0880040080018d00fa0880ba1ded7c000804d7d40022082358b00018080020836d6300020c800605311000220801ec504311c8006080033b012660801e08042f10003848012843fc0002008002c502968080701862a00024080008b471528805604799c0018080246b000fac87bc,
  0x80051507efb481705d49ac009c087d5490000a480160df18800629c202c0028080244d00333c80b4b2353c001804f734002006461c0054080062302656c80100dab2c01f2043560019a281c54001c0807baf004164800c080ac9d00101480a801b60c023c085980f000044803a080046305ffa080260806e8100c344800a0801931024e40803e1caad4010e0814afb002e18803634afcc00042cfe8c000e0ad8d800fa0801e2f003c54801a0800c4101d810807e089a9af00001c8004073224001e054030004a045b5c0016b9ab7000140800e4b002128816e0cb1ec04d20212e800260801241001bdc8006026ad00004086dd81000138803c08355d3000450801e080c46f00062480300803d0d0025448002080026b015710802ec83b2c0018080025900d86c804408000a709a45c801e055a00005a9727dc005a01ea7800be,
  0x801c99000ad48240d32c9c02a067fdf400660ecb500026080004910c5d480281fe21c002c08019fd183964806c0803d85007d54803a0800251019d708068080481d0018a080a6a8b13c003001ac1c0128488cb40006080033b2e49d8800a08001eb022c2c8014080739f01122480120802ccb03407880040808423000e7080806bcc900058032ac00014080e27500530880701ebdd80044080c9cb001bb0805408027c50060f8802a080a56100383c80f6080031d3c77388084027bc0010e0235cc044a080be270093d0809a080b25b00141c80604c7b74003e080642b001be08016080c0370001448096080425b0007388056080fd9900010480460800c0b1fb7b0800ed657c4007c0806b5f000444800208000ef080015b0782a900160801945065274803c05723400b405d4ec001e321870004808000ad08002ab014e2100240801181063c18805a142f440050087a91b00010480e40800e1d08632c8100,
  0x36f6000481ea6b0007a8b532c0490080205f000a7480c077d9fc0042061878000e0b15a4002e080000764dac0c06c080062bc509e88020555c080036c50d5c004c350e4400b608110c90008c881840801ead004830802c04d10801c0295968004e08011d102612480325a3598004608009a34b20948002227638000a0a383c006e0868b8011e02b614037a286f7800a00800d2b001c68801a080f7430002b480187ac6fc01d808002e3021174812c080006b0ba6e4800208102df00473880240998b000240800815008a5880a8955e6800ca080092b0e80d480124a2b60009c37834800a201d22c002c042ee400120a0e633000008802a080065b0093ac80724d31d0002a1a15bc000cc4565c003a08331000320f292c001c080003b080058f058345001e08006fd0097f8807442e090030a,
  0x823887000108801a080311900061480c4037df4000804d89401de080007f054e7082e4089ed43000028803a084745300005480060801a7b042af8806c080059f0066908074082059f000b38800601d67400be080004f08000590bb741006e0558dc00300812b7b000d94807008008db003aec80180db3240084080175d002094802a080089f003b58818e02e6e4004e03d060002a6039340036020e6000060800c1100afb4801209b3b830000108004080222501ec488062095eac00780487c4012003fecc040208002a1009c10803a0800151d6b15c80780801e1317eefc80245e5fe4003208000f101642080283140d0006008000d3019290805604022c00580800529c00ccc809c344b1400620801cb5023d68809608004b100548c8210080021d5a87148022080008908001a520d5b900240800bb9af24e08078080017b129d508014051bf8000a08069df00576c8066058158001406460000d0,
  0x441188022c0800161029b80802a04f65c00d40feb5400ea0821fa100031083940800e5d3d3ba880440814cd1000800806a081231f00060c800e0802e250004f080782b2860004c0dcea8002c080201d001f10804203934c0010080099b2c6e5c8012ae19c800600805ebb00646880020803941053aac801e0802c93023258803408018d108490082fa6bde6400b0719fbc006408000b508001bb20538d01620801fbb005d6080420222cc002c01fa9c00300a6f4c00120801475002bc080523b93640074080b201001b4c8262080786d0009f081e002943000900805551006330804e080425500ab548020085448b000034800a08003f1231de08008c50030001208024df00083c80220800301268e18801a18a354002a64d020005a0805f9501a91480b2080341b064d88829608004cd078dac8012071f780072a1eb74001e080782b00fd88800c08002ef023b008030b12e600064,
  0x8015f700771c801e0b3250003208272570000748010080fde50004d481e00803b39001d1c82340800aed07511480083686fc004808003731ead6c804e08002cf0ca7d8800a1c401c00200810f1b00344c806a080125f027fc080060800bcb003e648056080214f07fbe8801215dd9c0072cc6e800064046bd80066081bd7b000b6480f808010f100b17c802a080166d00d378805a507574033a080003b03c780800c0cb208003e080035f01328c80121a58f8005a08011d7432d648024080c1e100013c80dc080e8010001ec80a4020b64007e08148af00155082bc08010c100181880e008003a111822880160800287080037302ad4500360800e3b13440080aa084c1c0004ba5454001208001850106808072080655f00d35c800e0800305009f8080fa0806d7f00ce64800208104cb000a78803c235cd000040de4080090665b6800840803f3d00186080b408012730831a88176081a61d0009148042083fe9f0005c88018,
  0x80032b0a88f480780800d8b001914831e08012b53349c8802a903594000e0800dfd27b2b8803a0ae42c001408008210e3e1c801e0803f7d000c4080120806c5b0042f4802a0be3880010080442300d0f8800e08aef9500004c800c08401a700009480b2080067f01d9d0802a08003d709305480420800529395418803e49850c00c65e35d00022080920300c5f4800e08000df020150807e06b63c001e027748042c18c640005211fbec00c2080022d080044300bd0901741090f002880297a0005e080fef5001a1c802a0800133026490808a08009d9003b04804408029e90035fc8012c61990003c0a0f7b30000088006104e3c00104e1524001e047a900054a35d38003c5b5ff000060800eb1005244802a0800a1f0a3d70803c8e5588006e05f72c01f2081b9830002a882bc081222f0003c0800206239c000a10eb880074080139300134080520801ef707ef548048,
  0x14d16403044bbe140054080962f007adc800808dce9d00005c8028adb2fc0008143354001e0800337018f38801c080002908000bf2e0501001a085cf7d000074809c08369650003d480b20800e9501c5f080560800a31026a7c806009e634100001480d608013450048d8809c04f560000891f57000960800e8f01ec8c800608007cf072a4880460801a4d0008f48140027e5401363ecbe000060369fc008a677400003c392c88004a080632f0043ac80426a21f00126085dc97000044838e074958000808001c1958c8880760818ba100009c803608458b900006080380800577004cd0803408b3f800840800a7f109a40803e0567c4016e080166f007dc8800c1610f000121298140004061bcc000e5e854800280801d230033a8801a01b2b4031c08000e52405f4802608001c905b100800a5cbac400062006a0008a081cce500014480a806668401a4,
  0x8011e70013e8802a08005db016acc80a00a8654300000c803871726c03060800241547288803a161e140020080015d0293e480be15a698001208015d718c654801a19150000221eed3c008a080075104b2588020089101f000068804e08008ad0178cc80220803ebd001ea880c2080151108230480220800dff00114080020802c1703d0fc803601a4b0001608021f502e5cc800e032e58000a08002bd01043481f809ad0402e86100a402c408060d901101c800e0800abd00a03080303a20d00064351138005c08000892bea9080120800617018c8c808e08016330466b0809608003a1005304806008007b5016b0c802008001c90098b4802e043d58000c33b850002a0776f40128081230d0007ac80460805efd00042080201ed160001e0804ec10029cc801e596b1800120806dc1001894809c31a9cc006c0800463118c4c82b0070ddc01bc3a18ec0036080014b0749d0806e,
  0x2a54e4005606c9200034080a4d10036d88008046c880004213660005ad07964001a03a53801bc08001510800257020b410312080069d0aa14c80160801fff000a50801408001b7041cf880043a9d400018084c3bb00003080186f3a20009e02ca7401b603c3c8002a0829c4000c080088302ec6480d0087e3b300012c80781753a4006c0802ecd058d4c802013b8fc001c17c88c0066080000b43d460803e54040400123ad90000e80800841003030804808010b1233760813a0800b8908397480220d6458000c08188330006f080420800757019b5480080855fc10000948046241890003e0b5f7c0058098ccc700000c80428bcb0000320ae79c007c08001d3c7a88c81680803379059a3c8140240ee4014e0801ecb007b18819a01b33400c608009c70030e8805ed74e94002452f0bc002014177c000a18c6600104,
  0x31b208001208126190008e480cc0800d0f0d9984802e08451f10000908050080079d0440f0805a0a248400d88aa27c009a080240500b448802008023e300273880520800259006fe4814c33684400ee08000c1019bc0811408104bd000408807e0800c4100287481321a2bd8021c08023f900780080a808106c900153080de599e44003c035a0c003e253c00008a0f38a4003008495af00003480180d966c006c085fac00f034673c00220800101024f60800808022ed04d750800a080366104e66c802608009e32ba11080ac080739f000c7880920803f5f00d514800a060420006e083437900021481080807f1900ba7482d00800e4b6d7704834e693d4800040805189001b90807e32d66c002a100c20002604b97c000a6a398000780800aa9049e90800644a45c0038080156700107c803408002bd015474804e07143000180898c21000060807408002e3d8ad388016,
  0x8015430046dc800c1729e4020a169600001e09a50400d0080085d0021cc80140800acf4e964c804e081556b00046080040800eb90c6bb88026080765500c764801029a36c0038080023b08003f5007f3d00102477dc00180800047229b0c80ea08018370fad8880380acb280012088412100001c80640802ac50c798c80660824d8700009080122d347400800803d7b000b2c805408001d3016fb480ba08024790012708034081ffe10008b8803c080183b0009f0801e16490400a20800869007b30805608000970cce848046080008308001251371a902e2082a1090001ec804808004ff08730c80027f570000600803d0300c640805408003a900fb08804c081442500090083c66a698c027008022f711478c801a03c9a0000a080b82b00048c80420800e7103f048804808000430e61d88002090a6a700002c80060868f3f000028805a0804111007274803a6b400000320800c770045048042134ee80012b440fc008a085bf330000a0803c,
  0xaf15b0001e148a94001a019f400012625954002411ba1400ae0253d800ee097644014c021a940114024e5400600a2c94004602e1700050080202914105080069b18ec0072659f80010c080098f22888880200206c80004065be0000e01a3540034081d6f9000f2480a4080490d0063bc807c2aede4007e080010d41b26083c208009f779acfc8166080033d01c170802a0302dc002a09b9d57000018844a1cb6b4000808000d301ec34801003b16c001a080065b5522b0801801ebc0003a33a014001a080031308003fd00be19001e081208b00043480244abeac0042045d30007c0f9798000e04f3f400100800dfd065de4806208002a500d65880580803f8b02cda8802c08ddeed00001080cc0ab4087000008807c082a403000300804808000952696d080324d3074013008016db0018e4800638c46005ba,
  0x124268004604983c00780801a21003e3480e408000b383b7c481da03dec002d6a3652400543e37cc0008085b2d300004480420803a27016bc88018080035901ed288046081c61300132c804e08f70000084c09300084b8ddc8007202483c002808003c757b90480608dc87c00eab5c620001a080020b041e24805a08000e5080019905edf9003408000c7080010d01b631005c08029210016d8803016467802b02fa4680020160928002a08012713d847c80460801543001488805069b948005861279800260affdc0022080097101b6d88008080357b000ab8801c08000610ae510803657fc3c00fe10000431ba2288136080223100243c828e0800fad009c60805c08d8a8000a080037301116c808008070bb00056c80480803121000d54809a3102f0006008007ed064a1083b0080041b0ac07080060877a49000034803608427e70000388004086965b0000308014080472300b738804c,
  0x804eb300e290800408000a3017028808c0802ac50075b0801e08278c00181727fc002e62b7e8006e08003b900406c804608005270310e08030080016f08001cd0418810024068778005a080047f00393c8014080060d03bd64804c399d4401b208013d5017260837e0cd8bc000adb1110003c04f668004e09071f700003c800808191d7001fc4801601c200003608001b70283ec80180f174c009608001a3046c6880021bb14c00520820b3d0002108434080277300161880d6080f7a5000144800609c3900020064370005408000df171898800615ee9c000465a624005a08adf3b0000c080aa15139c00360801bd1135200802ecbfdfc0008590abc0052080035903909080c60802419078bac808a08001c908ab1080987875e001b650a2e400c00803833001d2c812a0800029080018d42e82100982d5770001205236400045579dc000e0800851004bf88018,
  0x80122b1076fc8028080973700afec80069beed8005608009071b434c8082082b9b500007880bc080059f01c640815408002771b46c8807a0802fb300053c801e080e129000cf8801c042750000c0fb8380008081737d001738801008007450087188036540c3c004a08d6357000038803404950000a40199e8009aca03bc0656236fd8004e94aecc008a32b568001c0806139002250800e73574c00342b7c3400060807dfb0032a0803208000c708000e90e89f5004638f4f000140867fab0000c8801c08001e7089f10800e0808ce9009244803c51b074009c0805cd7012874807258fba00028432e1000a20800949002d0c8014080faab002da480280827bbd000534801a19a6e0004808010c9013db0804e080a1c300c404814a3104200070331c8003e40801f4b012588802405fe500054c341e8001e023694010402ef94000a08005fb0193508020,
  0x80b9f900a05c804402075c01d40889365000064805a19a960002808002690c963080800522500004080696b01aaa880f60800053905bbc81f40f33bc005a5f7d40003401b1980008082fc7100005880400801ae3002808800c026fd000740800f0b000ed8800a6a271400023e579000520805b3d007c4481aa320b68011608001c10085e482da0803bcb00d8a8805005fa98000c0834a0003a08007eb01896c802a08003ad15088880e07ffe5800881cf728003e76a30c00a8080615500035c83ca0841425000078800c08049690005d08024080671300118880144b4fa0001808007091d8870805209d20c00aa080060d00e0a8804cafe4200008080085d0251b0807c080363b05a9188020080221b0099388018059638002a093e3430000148022080871f0044d080860800089d0d1148072080153d043de08322232d340114080179506fdec816a08398650001a0816e,
  0x4dd4d4005a01a3d000b6771f8c003c0801b41009394805ed2fb70023008035dd000470801209bd4c000a04e34800084436a8005208001b1008b14802608008ef1259a8808a5682c400221010a001320800049056cc4c3200d29640130080a5c1005f7c80140800eed0021dc804c08012d10011c480480800af10be35c8062080006d08000a30677490004085c39500024080aabeeaf403a81358a401140ae44c000439abcc0002080a60d003278802808004936469c8805a080157d02eaf4802c17765c003663fb60002a0812ddf001414803402502c00a241bce000300810bbb000e40812c0a16e800300811ecd0001688032021d540004080138b001854801a080c0bb0026488028098f58008a08003550356f4812804945400f60803b2d00435882f20803c65017ff480240800ab501c1c48002082c1a7000508808a080011911056c802208001070e70c0801e,
  0x11f1e400140801445000ecc801c080c7c10001bc804e0d0ae8007a0803cdd05c08480300d2c1c00960800b65003958832217430c00b408398b300006c802418cd5c002c08026c300c25c800c19e7dc007c3c195c02480800d8100e1ec81f20802aeb061af8802a0800713086d34803a08060730028508036465bc4001408020330015d4802e08022db00b5e080d230797400080800665005cfc801608000c72bd400801e11a7ec001208010791e8fa0801a3aea0400420800a9902d3e880c60c463c026408151c3000104800a0801945039a8080360e2ecc004208000533da6d0802a08001756c93cc84ee0807897006da0801808001371f253080285101e0005a172aac00180800e1d362dfc80300a977c00080800b110418f4802a57ab98001c080370305850080cc86ee78003e0801025002984816e0826d7900023080301007f000040800425023e98803008000672ddea88012,
  0x80032b177dec807a28a948005e08006ad005c4c804804eda401522a7168010808147e3000508815c028a50031808007554a5de0800a080016fc1718480600829f6500024c80020800dd3005578803a082c2870009cc801e054a980038473488010808012310bb0288070087ac800a8082134d000a9880060802f4b07c05c809c0800359004ac480080801369011eb4800a0800029080046913f2010002156f44001c09fa8c100000c80540800125aa89748062ad56d800223a8cb4013e0817ef9000288801408016070103d08058028140008c0800d8d005d98803408007c9002dc08032080026b02636c802805ccf400140a81cc002e08026c90f8838835464dca000120b5c7402a00800209080021d010be50206040250006008024a10019d080362583140024045284004e01fc6000120817abf00033480760800617346cb0800e08084050002a48070097ecff000024806806d1240010,
  0x80a1050005e8801201d61c00300800a7500d8cc801418914c001c0800133017e7480540801e3d17bcd480f2080146f05f7e8825e0804e3500247c821058ab1c00403d421400560cf01000160803be1001464807a080aa71008c308006081213f0007048016080245f000618803eb166f40010afc6140006080092f0106b08012081057f0001448030035cdc000c054c24009c08024f5000804805c0806c5f00673480700a13dc00120800923009060801209d3c1b00000c801e08091ed001440804208007512f4a14801210ddd800963783fc00fc1be3640036067ba800f2b9fce400be0800df32b0f98803232440c00300814ea300079c80b80800287080034702ca5500840868b09000024806819de4c00cc42901c02e608050e300091880420835b310000b48018a51a4c0056080005305bce88004210f30004e0801c0913aab4810a304ea00072080033500595c80a0,
  0x50bab400100800c11122d8480ea0581d0001e0a841400960800359465eb8846e09734401f85510ac003e08000ad0800239038c61005e024c240002080c24d0012208054078808004228fab4003a04770001ce0801c4f068d6c802008002dd0072448006acd018000408240a10001b0801208003d100bd2480180800295181cec800e0801fe7005920803649171c0030080012508002690d564d00eadab400009c37ed5800b20800cb90bb6bc80f208015292bd6808016080030101932c800208000f108002ab019751001e3da764000a080e143000300802c080705100ccf88070026c28001ea409ac0158080312d05f9cc80f0758ac402940801f1b004edc801c0802cb30027b4805a043ab8000c02499000300803469086a908014080096b0039288048019c28025203acac01c2351f5000040802c23028a8880fc06f8d0003c08015b5026478803807bd180040,
  0x871640002e1a56bc00486a67640006080004746a508802408052db0003008008d061300028080062b06e22080248eca2800540809b6f0001b0801a08008e106334c801008171df000c9c8006d6c9500072689724001e10863000ba06345c003e021640005a1178fc001c08104a1000384809047ccac0036375e280018080180700130880060b1264002a10000ad46219880180a46b8000e0800f0d00208c807c08012bf1c071c801e08dac6500001880c00800233008e38803c080157d04bfc0802408076630002588078019fc8011608000890463c4821c039c5c002ebb966800620802c5700243482280815b1d00023c80061efb68001e08022b7001cfc8012211b880010019ea8001808011a100226880420865abb0000e4801219b69000c6080063d010284800c296754001250cc8800200801c45024028807808050d5003478802a,
  0x1dd560001c080058f025f3883f00809a55002b988014080018d026a20803a8d63cc00d801eeac000e08098a70039208018b51ed000240803bd100380880040800059060a20806e082eee90000a48046a1c6b800740427f0007208012d1000c648064080b377000fe48032080bef3000700807051eb200090080051713cb00820c9193b8001c080002b2b7cd080a408050fb00a888800608002ab07c66480f0080009d08002a101cf3500de0800fb5005fc0810c080002f08000490d027900bc0800761040cf080ea08064850002b480ee08002390331808104081a80d000c58801c3237c00032033aac00220b6a78003c08006110157e0800602b4f4002a0605400098189e50008e0808119000c5480380800a613227ec801208008bd009be0869008000d308001c103f741006608000bf671d1c80040805a0d02307c802616f1e0005808004fd27f15080360a4b78500000c804e0800355024708800635511c00a42d6cf4002a,
  0x7ebb40030c4163c000c09a1240006092974f000028803c080cb05002bc0802206f1a400126b97a80006080e56700027c802a6b82a8004847fd48004e0801d9502916c801408011450dc3ac802877121c002a08006fd052e00804408000f1013c18808a0669940108080013d01aee480c0080079f008b7c800a081ef77000240803205bd6c01d4080121f000e14849882537c002e08003f10a1d4880120801349100ddc80b6021878008208007453ea084806c334d6400061131f000420800e7d44775c802408016f702619c803001aeec003c08018c102b37480200800059080011507aecd0082bf3628009615f75c003016536c00f008018c70a1d3c805a08d5c17000018800e0771ec00061d188000360802c3502b48c802e080001f0b5fc8805408001cf00c3908062097b9400ae0ce35001a208002dd02507480d4333e6c005a084256b0004908078,
  0x805d3d0012188038080004313152880a0080051b0813a880c6080275503e4b48024336bf4000808002f900509c805804572c002608017cb10c418803608029e900575c805892c99400720800d0301c5a880326d6b6405760df1a802a6084ebe90000dc80460801d5308ddb080d2089f67900003c80361abe00000e0803b89000bb480220ee1a0000c080563f00f738800608006530059c4807a0805aa30006e8800cb01470001831e8c0005aa852ac00ac0804c67008a0c80901000011ccaaac800606cb88000e1f726c00041f65fc0018080acf900131480620b5e50004608000674787f4803008009f50064ec80020803ed7002300804606776400120337b000ec0abf6e5000008807c0800065080008919cc8100180800cfb016dd080246698e800508b19a8014e0804fa9000dbc86cc0aeb1c00020801549000fd080062c2b44013e08149e100069880be080a49b009a8c8038,
  0x802bcd001898800c0216b000121c497400be0803d97062af08018023580003c0802615033648805a2e60ec002a06d20000180803c35000b70800e080370700205480ac0939ca300000c8222080003b080003d044779002008049ab00e9788058080094f05c1488018080107900283880060800b231725b48018089d0c003808007db002a94801e41f0f0003a5cb4c400a408000a702096c803a08000c54f84e0801892bef000a8080006b89b26080480800dc90058b0801a470e3c001c74a96c005c08000c70bd59c80c61aafa001c608015b519b00c801a080089b002fe08046286674007e0ed3d8014616c63c014e08006b92de730807edb513c005c0803cbf0052fc807804fe4400fa0898ad90000188012080d247007044807833444c004a2dd63000462a6bf4001e01bf780042080169f010734800e0a1f475000008802e08031990007bc80440800e5d3243a4802e,
  0x82a98003008264e30000b88016080325d02d8c4801e01b240000e08002590785d4808206af20007409c38a70000088018080015d042f2880340800ffb104be0800c4100880030080078d0028c8805c08005c9021fd080ba026d44002409edec001e080083f0936c8818408052ab0075f0837808000ad2a46808440080dcbd000200800ca48e680034080001708000f111088100080802ba90af6908004068d780026a12cf4001e0800c0b0041208058080062f1ca7f0805408043c700abd88060080531d00b1a8800c0803ec3029cd0809e080055104009c805a2533c0000c0801f9d15e798803a0800fbb0029f4800e0d67c8009c05c26000120819b9d00013c8084080678100024480400800db70159cc800e2a3148001004d83800080801d41035d388034132d80017c0800d8b258808819808087710010d8803a0804eaf0006548054080d4590001ec80560800a672f93b080286acd4000f80803eef0049308474,
  0x1c59400034080005905ed588018190d2800ea080098f0b0ba48002cd7d50000c08000e900f9b880640800a21002430807e20eefc003206241000640801915002568800602753400680800137ac89dc8016757ec000121c308c00060800fb51a5050801808000490800139a52d6100320801693001ea48040080033b080044f004f150042085d59500004880c80804fdb000968802808007730abeb8800c080049300ca8080120802e6f003a14804221b928002408004cd30f93080142e51a8000a1616c401ac08005db0058b480220842fb90003a880240802d9d00237080060810bf50001bc806008ac3c002c08000470e376480820826407000138812808012d128c738807008b61190000488386050d2c037e0644300028080026b006e40800e8e1294002e0688380002080013719a21c800a08018d1050af080480d3b60004e087f45d00003c801e0806901007ff880800c1ee800360eec94002a,
  0x2c2a64000e317f38002a1143ec00721b52f00022080118139711c8072080006d253f08802408176f500030080a4080253100ff88814a08260090000d4817e39e958018c0800059080006d11a5d1000202aac4000c0814e73000ae4806a0805a010097e0800c0806db100a15880480c57a800301733e8000c08000891299008044085b89b000038816e0a64a40366080317f000970800c0494a8001608002950a722c801202ef68002608021350015d4804208531e300005880460f14940012575cb8001401f840002e0801bf704320c807801baa4000c080391d00173480860801e13002230819e0c80a4015608057050057088234081b4f7000400805e08032f90252fc800c083bfb300003c8030c829740006af3bc0032029d080007608498110001148024080507700051c801e080074f0047d080860800b1b031ad480a031a0640032248aa0008a0824feb0000dc80c6,
  0x8068d700d248803e05d19c003a270618002a0800ce50077c480307d17ec003e01ae2800720802c7700086c8046080d6030005e88038047d880066080011504f214801608039250177c080da08129fb0007b4800c080230908cdbc8040033384002048731c0016080bb9d0005b880420800cf10059dc84d407a25c00781613340030229af40042081761d001188807e0241ec000e1269b00006080156707b70c801c4aba1c000232e10800180801867007cb8802a06b0bc00343ef64c01740800d21300c6c835c0800949008234803c850b2c001008053ef00fa8c80320800989023e60804e1f6844000409972c003e080240b05f680802e03537c002a048ed0003008026d50f5370806203485c00848f4634003008dc5c5000044811a0800b7b0095b081ae393834014c8eea24002e081ab4f0018c08050042620002e,
  0x2d2d4003603bf7800e81a64480024062ac00008080008b08002f5032031000a0809ef900156c804a020408003a08b524000208001010841f0801e0805a7700061c802e081390d003a38811406c9f001083c68400308cc46f002ee55ff04009c1c9cc40030080013d02ce9c80100241d4007204d958003c02c7c00006081a1cd000894805493c234001437e9c4000c09707c003a08003d7003af8800e05204c00e806d3740012114c1800320803e1d044ec4803008005db04978c800a08202a50000f080e609d5940022080d8e9000120807e047964001408004ff01480c803c08063f50005b48262020d00045008005d5002d60813a08014bd000c0480f40b0214000808040b7019f648030080a469000f948090080024104b64c80122acfb0000a9c32f4001409e4403000014807608009e340fb18802c08000b3080017f345131004c,
  0x7c2960001a08027370009c4801c461544002c080085915ad2c800a0801e6d009d68800208001fd5cfdd4811408000f1080011b01a1450034083b3650000cc806208005d520f21083100802ec3002e50831208004cf61121480a203073800ba08002230093b4802c0e5b04005a0a2398001e0c7564000ac01d280062083050300076c80461aeb18009008002ab06e08880140831c0d0005c08058c75390006679a8bc0014080782b003664803012713c004608000a3280ef0800660468c00500800755502b8c80220800b5700aec0825803531001ac0801d71012bd880340800251005fd080141e65480006021b3c001e08007275739208034080021d25df2880028734ac003c04d4ac004e0fa820034803985001d808000bf080024b026a610030063240000c0832b5d0001c8805a04cefc00ba164a000068be1690004e09e94400040aa324b00000c80a4,
  0xce7798008408002c511760081f2080b66f00582c8216080634f0132f0818208002c50a2acc835273a35800ae08483b500006c80240800d5513890c807e08000c146e43880380819eeb00066880040800f5b44ded080560298c4001e051658001e02e5f400127acea800487fe608008a08057a1015d94800a083f1df0005d08018080472900c6008024be420800028e114c002a080045db7c260801c08003370255a880088c77e800040877b250000308074041108002a2af634000c183f7400240802263009a64800c08005290725ec801c2ae37c005c08003fb0e978c80361c8a00006c082268007875c5a8000a08003352a177c83c208001850141a0809a7270bc005c08002bd2f1d5480360800359009328804c0800d81072c90805c89c5e8002861b5b8002606e47400d0a14fcc00b61468100018080049d340d60806008000bf020da08040,
  0x8be5f4007a8ab74001ae61c59c00080da914002e080003d11a108802602791c003008c6e950000148058760bb40024080326300059480e60361a80004081027d000180800e02602400a2080a6e70004a0803a0805035000fcc806007374c00502a3f1c000405df5400d8080efad000504828404223c034e08005b39d94b0821c084570700005880401be598000c08003f10800445012061000e080dc99003514800c08054b300b734801e08000a3162470803a082cd8b0002dc807a180000759d6e8802208001bb6ece8c8036080061701bd088002080155f000e74802a0801de104294080d0022920001808000b308fa30801a080279d024e3c80c6080063d0027d0800c85adb8001649f16400080803995005e9c802216f57800363df08c001a037948001c08017f3000cc080240811aef0018188014080391d01c8d0800a08135cd0016148024024e7c0030080cf650006248006,
  0x8007cf00482c800a33f2d00074036e98000a101184001221b250003808016e5075b80800490dc6800140801433005db0807208002930080bc800a081ad23000978802601dd940058084202b0001ec805035462c01d208000a70d1058802619f4fc0258080178d004d2c817a0800fa7011dc883600802dd303a7988004080128f04ad60803206f64c000408063ef00777c800c0801a7b1594a4801e08008db028fe0806cb591e800122dcb34000c0800bdd00414c80425092f800140b9120000a0800959012924804808000590349a48030184a1c0006080016101da3080320815bd100266c801c228204009e08002dd051fb880340800071923e50812e01b7cc0018a4c27c00640c6474001e0800013080018d18f001007a059f24006608000830820c0859407050800040800209017010802c08023d5001d78802406f350001c9cf6d80012080068506cb4c8030,
  0xac3fa402d6064a88003cbce0e000127042740150080611b016efc800e7996c0004e332944001e30bd080018429358005804b3a800207d2228001e08316310001648036081072900272080340246a80066082e5a300011480f804c0f4043008011d102ff7c805a0197e80008080061f2fcdf88012080023b0214b4800c083e5bb00017c808208001af02e518808615e98400b408007450021148112d7c40000c80800bb700265080c4020178000e08013df3a5f2c800a6f8dd800140e4530004808005fb566800800a08002a5017cdc8014b1bffc004021309c00c6080bb4b0040c880300befc8018839fa4801c0080038b08007b500430900080800a6313c08880522916fc003208710210000508034082a63d0000a881dc17695003d60807633000294800e0800167022198800a080c98f000abc803c080394d03fe34801a080021d08002810084590072,
  0x801c4f026ee8801208008537d8bc481ce080305902291882680800be100dba8803c4923000020100016703a8408052038f4c004413a4340058080095f006fe4800e928c48012a080136d01d8bc8260080a64b00031c8088086efe300018c823008166e100016480761d4cd8000c080b9830086408014687a48000a08015f700126c801a080115f00a0f08034047e380030080006b08000a70603d90014080001f08003130bf721000ab637e40044080189b278b24800c0803ba501a2ac80220802ba5005fe88008080071f00227880c626654c0078092fc2b000014809608374cf00005081fc0cf49800c88de858002a16e4640004086dffd000054806055bb1c004417bc94002a08003df004d30806608009890041bc807e08006230046a8800a08005bf153c24805431641c00620801b4700db8881ec0250900148080091d00f000801e08000a308000c5022a4d020a08043f102e6b0806608005d1069a2c80749492ec001c,
  0x30e6c028008000e9046a64805403cb94045c072a74013e0634e000324ecbb4007205c9f80024083dde90003b08048080001f136000800c01fc78000a087152b0001448032080032950c4b080060ad8e40006083c31d00005880720804c010006ac806481d53c00480800059064b54801e08006fd597360800e29c954000408018b90019748074080017f08b8ac803a0283e00114080002508005110c4b79001e0802a25003d5c80b608004a9060ef08054061a1800460800175193d1c80a408079b7001e74801ebcc738007024f888022a7aa784024a1171500216080080f00206480c2080a30100e8a080541bcc0800641219b0000cba37980006087190900003c8084080366d052f8c80080802e07081bb480480800c1108630c8084082068f00043c800a2871a800260f53440006071e70000a0800dbd4d5f7480060801583001350800e081997b0002d48036,
  0x813d8d0000f8802808002330357d8803202cd7c01b4acb654025801cf2c0062600c88001e2b9c8400060914f0005208111fb00030c80540800611097c2c8012080a5a9000fc081980804c5501a4f0803c08000c708001d313468900086b5798000c03d0900012c63ab4003608eae0008a081a5510007e4801c22b2f4055408329e300007c804c08018d7002f04802c0e3e9c00120802615061dc8805208261a700024c80200800c9d005174806a080002b080013d0dc6e100c61f2c54000208004fd01667080281818c0002c0855b0d0000688010044c28006e0800a9f00c3dc800c0805cc900040c80120801e950999d0808a1dd1c4007c06554400060a2bb8001a372d7c00220800ed101a2e08002081295b0000dc802a1524c800109823c800207aa4b8000c1e62f00024080023b08002f50266a90010080009701d118805a42dc8c0108080122300435c80d4,
  0x54b28000d402220800646c2850000608049e1008604804808002b36cc1a4803e0800ce31a3e28802a08017a516b9ac800608c16b1000028803a080015d080018d0529d5011a0800053041370816847a720002c084354700017880f616fef400460a6770004a0886d4300002c8010081ab430000b480660802c57005a3080380800167b420e0802a38426c008a0802c17043948802a0bdde400520a8f000120283d40001803ced000565e270c0084080307d06fd9480e808012b900122482760801e0700882081280809509000910800c03cfe8002408024dd000650800c044bd80046082116d00012c80120800133010098802a33156c0122081564700019080040800c2502b1b88050024d48014a095a7c0022080254f0c2bb080860808a2300a724819208019c70009a08184080142f0938b880780368b80002155c2400420804a4502c1a0801608014b700e2d48006080017f0878588050,
  0x800859006db080c88137600004080098500d5a8801e4eac7400304f929c002018e594002803d2cc0026080042501c5a080be01b54c001a080036d0992b0802a69fe74003a15b1a800364eae84002408020c306c7a4801e308c2800360ebfa4007408213a3000134811e08001b70099a8813e1150140050081daeb0000bc822e08194bd0007d08298ced1800018080388f06e850804a08097b700227c80340800f4f00596480066398b800080800305005d08801606defc002608001c900cc408004080004308000674d8c9900060a85dc0254080b80f001024802205d9c0003e080055d1adefc80cc08044a5000c8c80cc1de72c000405835c0014d47e8c0058158b8c00840445ec0056080017f04018080ae080064108b0e480580800a850029f480a8160d7c000e0a3ee2b00000881c0080160f01e168808408011c3034c80825e09875d300000c80a2,
  0x800359155f18803404dd30002a080044300da1c8042083319f000528806e08001390e7a7c80a240d6080048020e78004e06c49c0142080017f4a96e8809c0800eef0e9070802c080d8a1001d68802208dc565000024800e080618700393880a808001b702307880ea08005e70234ac843e080005320451880840800dcd0255b080ca0801afb0009fc80060800283972570803608129c7000624805402e104005c080032b01a05480becb7528000e067ccc004e08009a9046ed080106991b0009208455ff000034801c43221c00120800713054ab0800208007570373f4801e08015291aaeb0800c1c5ad8002e049a34002a0800185026f58809805de980058081b761000a68805c08004ff0042b080460879d4d0000248012080007f080009785da610096080185500480c816408006850800907002d3501aa0804d59000608833c080006d8a2660805202a27c00060802e7f063e7080180801e17003a80803ccad83800560a2209d0000148316,
  0x80002908000a307280500200800049080011905f885003a0802f7d003b40801a030e24003a5c6418002a0c801c0008080065501352c8006081dea5000218800408346a3000060804408004250089a881d40800e5d0de7308054033c28020801c2480012bd90fc008c922f0c0036084eb000185b0420000408027d10098e8801408001b754cf1080a8cff9e0003c080a98b00386880220cd7ac001208000ad0800115201901003c0277c80020080009d08002dd022a1900d628c674000c30825c00720800281d6a2208018057b10001a0350540166c09b7004b2082fa1f000094840c0800251254bbc803208ed90b0000508004030d080024080000b15c0c0801208001fd127fd48002080f7eb002eb88004311970000ebb8224000c0802507034db480401e480c000e08004a94741c0800c670228004e36f17c001ed770b000280dfe00005a0780cc007a,
  0x80028d0095f4800e08032ed0013e88034101c40002c7eb048001008014b7000c78802608004270046f48076b08fb0016808004e10a80c0808a0f7d04019e080043fae7e90803e05db0c0100080015d04d6ac80f20800779001df080160833ba50002648032080455500f10080ba044944004e0a795000063e896c0046145278001e040cec0030080114500543c80381f06f40018080014b080045501e8cd008461d0bc006a2ea7c00050cd546001022def8402ac12a574010e039488001c0df6b000080801cb50132a0801e0800233011074805e08000c5296dd880060800d3d0076bc80201196e40022080177b07e468802cac130002680801efd0765f0809e401dc401c84881640016030d680096080554f0019148062045988000423e140002a1a53a400300f1fec004e0818d8b0000f083a4019da8015a,
  0x8001670363e080120804bad0004f480ba0800a7f00c908801008101c9000378824e0418dc03fa1eb7d8002608012df26924c800a08c707f000078803210d18c001c0800ac10222fc802009a90c00640800e7d006cfc804e08002ef8d9fd880501610f8000a4c9aac002a56f130001808059db000d80801813f350003227c31400f6080357d000e0081d408224e9000158804609e784f00000c8066080002b080024b06750100240808341002508802c20eee0005a08011ef00283480d808002ef005dac80d00d1a3c05a218a5880028082490b000348804435e3c000160983dc0012087322500003080245ffd7800321e23bc00120800463006be0814a0d700c006c08001513ac604800a080049d01cf2080b4305c28003c073140002c0800755149ba8802e0800943009dbc801e0801039002850800ec9fd04004c5c8884001e08076210005a080260c518b90000048028,
  0x8003012c93cc80a8082664b0004e480061f5448002e11a2c400de08006c500a080804208207670006e4864267ecd8002622118c001e0aa2f0001e682624001608055b1005f288036080124700ff54807408028bd0055b480fc69148400d00803a270556a480c8080349100c364807603d92000183070b0003e0802fab01f214800408009eb8c68a4802a0885027000078808c191e000274385a5800383451d8003a086e0510000e480120800985003750800809a000002e053ea403e4080016108003cb00e8bd000e080033b6155c0805e0804417003474802c1e3934009408001b7027ccc802a0800e3b3b30108002770ec400120661a800880807dbf000738801a0800581012a4c801c080966500d404802099b7dc006a080f3d1000618801e080009716d94c8044cac90400043c9abc0152019d4800c008396eb00012880ee080018d115314805c03611c002a,
  0x801c2d03d86480460801381265f80800e08006a301bd9c801c08002f502ab3480c0080020b0218348044260174003a080006108000a70844b100f2080108707af448244027d4400860a8e480006117b3c0078080022d007724804e0803aa903bfe080280829bcd000210801a0a6f24010e330d00000a4fcdf4001208007ed002bf8802a27b5a40036080020906f498807e08005cb03e3c4805608011f502fda0806c0f4958035e0804c5700201c80b403933c00a2293d60000808047230052308018080e5a30014208054080044300344880acd97e20000c080629f000b588060086f7370000a8820a0822003000474801e08563800320802c9f00a384803c11c2cc001e08060d90141e0800c162cf8007004e6a8001a080a7e3000b54803609f668003cb511b001c6080082707e02480e00807669001e7c8034082b93100008480322352e800220992f400180810d890042e48008,
  0x804f2d0002ec81120800c5b0180788014138f700016084e43300003c801e027fd800263ddf8c00040825f81000984800c08006f70021e4800e08064490008008036080585b0004cc801e040d980058021f48000e01e50c00880800ceb65214c80360800c1100903080b01ec71000166a87bc02a80c1ef40292a690500018080507701ea2080240805c7d00a2a8802008093950006588012aef8bc001801eac4001e059428025c2e9ad003380802bcd021aa0800c043478003c0803dc9005990801008079b70011d0801216383c00900837ca90004448062080103f0070a8801c9391b0000202923400181916b4016e8bace0003408008db1708f8800804a5d8001e0801639011d14802208ccd4f000048826a87b6dc0074083679d0001e480484e35cc00400320f4001a080010108001fd03e82900360948140006a1cb100012,
  0x9e024006a0e5b3000180801f5100102080a207db8c0062130a48000a92ca240006080009d1023d8809003562801280880d801860802d610018a480b849476c003008005d5040d1c80183959dc0030080766f0068348002082a7f300026880460e3b2c000603cf000014280f280036080610f0071b4802222d0e800381430c8001c0810b5b000d80802a0828ead00009c805608001bb098f808030080049300626080180801d3f006b508028ad9ca0004e31653c0008080836900280c802e04c908004e0801d3503993c801e050f400084030888005408557e3000030804808018f5003480801201adfc003602ac30003c0800277009d3887a60872de5000064807c3f95ac00560800ef93012b8803a2cd924002a0801da7000b40802605aafc000a080013308002bd04bc610002081f84100166c800408018a700dfbc8072080a9eb0019b0801a,
  0x8098dd003914804603dce00006031a4c0050080028d3c2e04801e094318004001ec7800142303300040093eee7000030805a09dcd5500000c80425292a8011c081477900166080400804c7f000420803e0cc3b65000004806a08002b3013dd0803e082038100020c807e3ada580018080c893001528808e08000fb080011b01f26d0030080010d02c16c807806eed40050080023b00a52c804c6d3a3405fa0801867005490807e0a8144003008174c50003e480140d658c00060801a2d02168080401e0900001e08006cd06522c810e0307f8002401bea000ea080069d009a8c801a0800685043988800402b830001a080568300e674801e0800df30090a0801e0804bf100ac3480421506200012267aac00b2c338b8006e01e014000c084f6bb0000bc80a208000e30800199167d210042048904002a112a7800706ee7580128080191b0216388270280a18026a,
  0x3b130001201d57400080470bc00280f29c4006659f4c000f2065f24014a578b2803a220a514002e0803c5b0224b8805a0538ec000c1486ec00aa84d258007c06a8f0000608004c1009dbc802a0801d8900a65080600803f0b002130800e5247bc0034080083f0d8d44803c080c9890002ac800608006d908b038800811121800466171fc000261f198001608000e91dc9f480bc081231f001b1c809a0832c830001b080f8080b73500350082a001bc40000462632800060b15040006030de000501000017080006d6dc9010034034f9800023bc1ac004c11196c000c08027c100f78c802a081215d000450802c080004f080011503ec99002208001eb84f81c8048080010d0260c480bc6b6ac405700801df9027d24805a0cd0d800588585e8000c6c8370001808005651e86a08006047d54001208002810139508002,
  0x800f310277a480360800713157668804e080008308002f9024f6d011608051df000a008414080009d0a7278827008007f7a4fe18807e446234002e0802d490193208026080285b004b7481921b69d0002808004431a4d208012163cec005a1dd678002a081acad000564803019476c00540801271048a148048b0b71c00260233f000280800151033780800208054a9001a24802208012c101c488800c0484e00002046c7c004c1cc85400ba0931e7b00003080360a661400920800277022b80834c3095880006085534f0002c4804a08000ad08000ef026439006a2e9314009ed3a21800be8dfc5400062f78100002080198103857c8046083796d0001e0806201caa401c80802ec30324ac8028080a6990002dc801a6c45f80058081e6710000a8800e18871c002e01c56000145953480004ce38b000300800f07108330801808018fd005e20800808614890000d080a0,
  0x801ecb04197080ea0801583001c14807801c89c00b0081d6510000c480d00b82fc01ce038fd000780800ac119b480801408000e504d5488060080147500278880308c2e8800660800edb01205c80fc0268ac01ae042e8802045a8c1000fc080038b06097880020800713002a34801c180001313a664804e0802ba3001d4080020c934c00461ea4100012073fd4000c080023976a19c800e0b08b8006c4847800012080094f01686480480cd2e9b00000481744dacdc01fc07d87402240800fbb00175c8012080055d004180803c0805b9700b6688022080050b00411c8080080804700026c803408148c30002f480801b146c01440ef17c00f4d528ec011c10f064000a0804253001320802608082f10038a4800a01a7c0000e0800223009f2c80720220c00016080e2cd00416480869d1a2800040835a95000600802a6a7cdc001ecb2410001e,
  0x228b3c001201f1a800360804b85000a048102081c7d10007b881a208001c10697bc806c0c339c002402019c004a7c2c80002a0803ae100a2bc812008014a103e00c803408000e9147d1480024b2680003a0392c401581bab7c001205fe7800125953e4000a080291101d100800e97ad2c001c081e92500018c80200805f9900029c805e080009708000c7066c310024080120d41bb78804202b6ec01a4080446503d20c83420800397019e188018080157d00eb38803e082abe700017c80a806beac001e080366b07b320809c0e5c2800361bbbf401aeab74a000c2080051b017be48066700bb0007208003732af30480062891e0000408006470140e880600800119038358805a0801a3f0020f4801e080201b020e38801207c88400f608007c903f0788038119d5800781fc178009c08033f10071c0805e3fdf44000605f7a8002686113c002e,
  0x804d9500495c8036575bf8002c081dc5d0004c0801e080a1ab005e64800c080018508002090704cd00300b12b4001e3fb450021cc0d4a800220801df901be648026081e9910002a8827a08090df006444819a08ba82700002080040800139545f28802a2b8f54002a0800cb5003db0801408003351e0f88804c080050901e9f080540808f4b004ff880440b4dc00022080025100b6dc827e05378000e408013f9221d988018081f90d000338802208016a900630c80740524ec01f2080092f0038a8804c8cce20000c087b1b7000078802a2deea4005c08c854002e0804db10187e080200ed22000520df9a4015808010e73c497c81d20835f8d0003188012080060d09ad6480ba08009e30904508084029298006c55035000325c56b400060800ce52a67c0803c067a38001008006070cf828808604ccc400a8027e3c00a65349000066051b9404460800509019058804e,
  0x802cb700088880b60378ac009a0800683d333c8801a08006f7003c64805208005ab023b80803008009f7071520806242e29c002a080392f0040d880de02440400342c043c021809e494022806630400282e30140032741af00006054964000c16a9a400d0035ab4003808000490c670c83a0080006502cf1c80780953ff70000248032502b08002eaa7c0c000208009c700246880640800943053ac080260801cf90081ac800604ad98002e0800047080085d04601500660816f7f0000c080028bc80400067da910001c080620900cd388002081c2e5000424805a080005908000df11b3410036080009d080026b03053d000408002e306cd5c8018080422901a1fc80f62236b000cc60f7c801c2222ccc005005e2c400be0808dcb007a88805608001391303ac806034f85c022208004cd004cb881125b2d14000e7fcf48000408045ef00048080600800137019ec080de,
  0x8fa14700004c800c0c6a2b500000480041d976c0096059370000e0a6f6c004e026db80078554038008e080242905e46480ba08003e539eef881dc080013da2a60080ee31001400e60823e550000888402032a9401c208018f5001cd08070174b70003c0803c6b00f5288078080042716717880020ffd9c0012080fc370006e0801623af540006081352b00388880140800025080024b4cc401407e08990c00760811eff00169880080819be9000988803a083adf500005480020803ec9057490807008003df08b71080200809e0b001010807e095f131000014803c081f2b50001f4805408064c10003c4800a082e4d50006c08038080120d02f8f0809a081f555000234809608010f352d4908054080236b0198788036080ec2900078c847a08000a321ff78801482a54001180c411000720854ef30003248012080720700bec8800e01ee3c010e080013901d810805a0829909000c34804c025b0c00ae08451db0002888018,
  0x4b4e3c005608001bb029458802408059ed009290803408017330f70c880c80803c43007ce8801008001750172988074080386f000c10809407972800560ac0cc004608077e9002190807e080002f1d2854800880fc740006254828001610a0f4002c0800a7577048c8012b348500028034020002611128c0012057950004808009ef06e96080662bd5b4002803b6ac050a6b3970006e08125030006ec83e40860b5700010c80280804f91019b84803e180000575e000806608004ff013994802a08006230144a08010080028101734080e40803ec3000cd8805008006b90d59e880460800071029f34800e0800b65079330802401df1800040804c79027de0803014af000044b3d29800185cd688000a084018f0000e4803e08170bf000698803c09a840000a0877a310001148024987d44008608019b1036f68802208001c1080045500e79d000202bbb00004115fc80026,
  0x800455930db081140802581002c8880f0087708002c412b50041e08015912d8f04805c0342ec001c,
]

theorem S0 : RSFrame.seg 52065428000000 52065428997580 0x410400000110500114000114100000414410014410104104000000110004010004104410504004110504514000514504010514414114410114514500104510014510504114114514514005515511144515555414514144104544111551544514505514140514155054515550144500555114514114550505114551500114514515501554514115115510144555514114545104511455115504514050451104414504510544115555114514501104554554415515515150514551554114414504511504114515504015154514154554515445514504544550455554550555454555544514515555115515555555555555554515155515555555555555515555555454515555154555555554555555555555555555555154555555555555555555554515555555555555555555555555554555555515555555555555555555555555555555555154555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065427991808 0x0 D0 7602 = true := by decide +kernel

theorem F : RSFrame.finOK 52065428000000 52065429000000 52065428997580 0x410400000110500114000114100000414410014410104104000000110004010004104410504004110504514000514504010514414114410114514500104510014510504114114514514005515511144515555414514144104544111551544514505514140514155054515550144500555114514114550505114551500114514515501554514115115510144555514114545104511455115504514050451104414504510544115555114514501104554554415515515150514551554114414504511504114515504015154514154554515445514504544550455554550555454555544514515555115515555555555555554515155515555555555555515555555454515555154555555554555555555555555555555154555555555555555555554515555555555555555555555555554555555515555555555555555555555555555555555154555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065428 * 1000000 ≤ n → n < 52065429 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065428000000 52065427991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065428 <= b) (hhi : b < 52065429) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065428 52065429 RSData.cov b hb hlo hhi
