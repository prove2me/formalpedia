-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999803
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:00:56.051121+00:00
-- url     : https://prove2.me/submissions/362afe3d-593d-4127-9559-6526fbee73a6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999803. Every even n in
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
  0x8024fb00aca480260803f0b00057881a4080008308000a709736102be0801517002dc4811402b40c004c08005ad5298e48014080108500e53c8022080001d1832e880540801ae304df10801e0f525c008a08007cf01158080540805567000b88801808a085b000018804808016bd008d188072234b340036d6363800140800125080079f0169a100540800fe9001f2880340812c01000390815808152000be0803f8b00f4d4801e0843b3d0003d880cc47b890001e059c94000808002e3089bac802a0801dd7004e1080be08b47c0050080575f00c41c8480088a7df0000448180dbcbfc0006081d7f70012688058a49268000c08072a30003008006080033700a53c806c02e26c00200afbf4001e0344e0004e0801b2f016754806a080010f00f570802c02d238008206f77400320801a9301339080061c3654004c0c9f54011a02a5e80006024f6c00c003c38400c608092cb001c809584,
  0x80134300274480100819859000174801808027e30006b480480804a8f001f2c801e080004904911080900800949012150801401ba4800042eddc0000e080061700872c8082080051102b320800c080095f003708801405b0a0006a08046c70062ac805408001c104328480320d670000e22d71ac00bc165b9c0016080000b1c081881260a92b403e64eba8000164baaf40008582b740006080017508001a300e4890060080017b0179d8802e080045d00747c8066082b80b000390805608258290000ec826277e0e0000c08006175ab658803c01a310002a05b56c001a0800c0709a0a880340800241054f6080c829bdf0001e080015d0907cc8012080025f04ba70803c7364980264080d9790009b080cc13c8b8026a080010f092204803a0318300008080011500e440802808000c502bdd0803808125cb000680800a03defc0012080b0cb009828801203f0fc00c608020c31258088072,
  0x2415ec007c073524008a080157d1f2660800205d1e4002a3fbff800222bd7b400420ba600000e29f4f4004808002e77a3fb4801208004d507537080540824df30001a8803c1fed300012be0a8c009602ecc0001c1a467800060810ec50006848012080213501be28802a08003e5011f4c82360803f3d03fdb8830606671c005402083400340801efd002db48054d7d65400441175cc000608b750f0000408028080bb3d000bd081640800a93741628801c01adf0006e02bd24000a08006f10333008014039448017e080b37d00399c80c84bbccc0010080944b002a6c802a080055105a498809c08012290016e080420800db70627fc802608f0c9b000010807009352ff000030800e232ad400dc080ac39001bcc80380800fb504ca14801c08ac0090000248288080004705d624819a080011510b8f080c602e9f4007208000ef120ec0837811bd900012,
  0x8a4bb500003480180819c37000194802896d11c004808b6ab300003c801418c694011a0800e1708f1e0803c0800257006688807e3faa24001e0808ac70073908016080011b026a8480120868e000420836ac30002f4800e0801795005240802208163810003b483480809b6f004be480069754e00434080116300bdb8816c080015b08526080d408001f301fb0880ac0839e69000120801a080037101f81c800608030df033b20807c08225fd0002b88060085c91b00028880422231ac0014080abd300017c802808004c1b73cfc800208027ef0015e88024857c60000c080123709b52880040b0340003c08001912aab188018082fcb10000a88042cd0cd400261e19d8001201c5ac001c0812409000da483cc080432502414480442bfd5c04a28f7978001832f4a8000e14005400120340a8001c1e59a0001808009ef00669080b008021c7002290803c5ced7800480806f61000208804e,
  0xe5efc012c08009ad2f1da4837e0800bcb003f00808007a200000c08486710003b8800408020fb0015608002482a4c00ae080048b0b258080a0020ac0000e08009070e392481bc06335c02d6080368f066200802e2f5194001a15c7f00004080f8f90001c8801e080422900312c80240802987066d8c802a0801867015150805654b134000aa96cb0003e080ae4900017c80e841145c007e08003770099188024107dc00062080092b036ea4808a0987380028185808004408004090f78b080280899b050000c0808439bd18005c0804045007e80817808006490fc75080cc08001e701b108808a0817375002db481da0801cc9031cb0805027e17000d2cbc3bc0094080d6a50002c483a808011d7004644802404326c000e88aff0004808081a7004d808012a51cb4001e7dd76000362cc1ec003a0815bed0003c080140c294800900807e79004d388096,
  0x19cb9c00a2080319f0108f080240800e95057fa8802a080038f105d2c80621423f0001c02ff28004208009e30ce01c80863ca4f80022097cd2b00000c8092080658f02302080901de3c000281afcd0024c4f6b18006c1d730004da1fb8dc006608000530c2e808092029a6400787d867c004208021d701973880f4080023302e200802408005db28bfd8800e028dcc005e0800871022860805c080064737655880420800d8d00cbd4803c080213500385480720800af3012ba88004028bc000202986000022589194001a0800ae5002878803c034d50001c08005d1095b088014080457f0011b080a255490c00360800ab5003b00805806e07000201f10b000424173dc00b20801f8507bc4881fa083c78d0000ac807c08007bb7c30a480380800f0d10699c800a08011a1001c088006cdcddc003249473800280808bfd00340880a40800133354910802e,
  0x8007cd0040a0803c08001df2e8db880dc799590000ea5e5b406ea877cc00004080003b05de88806601b2dc003003c48c002a080b9390018a8801e1143b4004208089f5011058806c0801e130313e0800e080055708aeec80460833280006a2d52400381d9a4c0028082449f0000fc80360801c2d00fe40802a070a94005cd2875c000a0829d35000a208012080068501b33c806808088cf00c944803021746c009c1363b4000401e05400d807c92c000e05c24000b2080002b080003d1f926d00681490e4005e8117700362086fe8900004c83c0091d3bf00002c800608002c500fc8080220800551002e5c805a0802f4101732880541b64e00002080b4e3000794809a0800a3d133998800808023e3002ae8800608187750000ac802a08001852d8138801e042af4006408002a500830480266954c8004618521400200cd30c00160800c77020b50801e,
  0xa254c004e3eae580014080085100335080c0046390053808001b10b41e0804405f2d8015014d12800cc08013d51a32608060576ee0001c627978004e08032cf0013ec802608008413d4800802a209dc4007c080031300a4f48024029b44000206b5d80006027f7c00220804ecd003828800c08034af001200804207038c00500805bfd000a3c80b8054e640018028a04003602f9700006037a4c005a08027b90439b080e037db70049008001d3d30b3080e40800373011c58802a0801d63003c3c81b6080004708001370e0fe9001808008ef29a5e8805c08044a5007fc0805402fc180054080060d03c2f0801e1d7c7c001e01d248003408000a3367170800e080553900293c802203ddd00062080013309fe0c8126080103906cce080400803b5901c62080020ebdd400460816aff0000f0804e0a5d74001408030010015dc802a02f5a800cc,
  0x9a38c009e0800049080015b2ac471007008001df0f5d90803c0801f0f005478800605538c00020800f4d0094e8803c0802e0d000550804008006f125c350800608011f53e1084809608004bd0143e8802008001c908001cd0109d90012095498b0000148142617d900372132ec400620d3ee8017e0806fbb000eac81b808016d3081ba4808a7e734801060801ad7048834801e080d3a5000120804e0c855c0044876a7c00525a6498000208024430664ac80400841f5300036c806e080160f001ef8806a05f784001a14af500034074148006278b14400526880e00092080683f00a5f483c00831b4700010c810008001b7080024101317d02160802ce10026d081b008000a708000e91bea9101160805ea50005fc80060bcf6800402ca168002c0824193000b60800606905c00543ca9f4003c03a4ec0006080206308eec880100800b6f001548802601fa14001e08004a3003580800a08010fd00309c800c,
  0x268380030080326f00289881ca05529406220804bb3008070807adb0fbc0034160e8400da027e800028125310001e0877959000024803e08011a700134880181ed258001618000050800097c5e6d50002241898006608059210002a4805e0800119357bd0809808069b30015e0802a6fb9e4004c0800d8d0129fc8006272178004e0800ed51037948026087c80000a08001af08005f300e22d003207d0c800340274e0006e080010748076c8082080059f16d9408050080175d00fb20812c0800dff009548807e08009eb014df48018039a0c025e046e2003a8080013701651080d00890bed0000908140080153d003170803a080078d003bc4800e080095f01fca080640800d2d2dd48880360800dbd1fcd4c800c080474d0036248096080346d00ccd8804e0802335002574801404fa2c0066045a88001c08028bd04176080020804e9b012fac80044f755c003808004a30f8d7c80462071c80066,
  0x805d65000b2c8058080011904131c800e08318470000708052084796500014480240bef14000e1dfdb8000a55338c008c0913cc018a08012df2a57a8800c0e79f0002088e710002a080285b0039c48040353f4c00960801b2f00273080ae08064db003c8480621c8770007008006790169b0809808003b9043280801808871c90000d080101bd290003c08020270070c88036080010707d91c80ea020ad8010408019ab0a0ed0831c0cfbb802840259d000a2080076105ae8c805e080014b0a75508006020b8c0006497d48001408018b3008750801208036b90285a4809a080191b02c2c8803c08001c901686080800800e7518b6e0804e0801fe70007c480c00800053080014b1d30450004037c2c004204a628002c30eba0002e0dfdf4004e08101230041b880a20801f4b04fe84803e0fa0e8003c0826b3f000070803a08052eb00030c802a10cd2800f611708400ba,
  0x8006a1014858801c96fe70001a4f1f8400c40805b87001bcc80f6080063d097c98803e2eba64000c1796bc000601b4b8001608004690d14cc8030080dcc0020387f140556080052767aeb081ec08001b100b1a8800c081b395001f80801e030a2c0020081a231001bc4800608007d3001e2880be30735c000e12e560000a0805e2b025a6480ce0852f6900005080481b7a20000c082ffd10000f8805409c160002808002e30327f080ba0c471c004208001d30cfa0880cc080129701fc808038055af000780812cd9003b60803608008dd019a8480248ca4c4001608005e70273c08014080084100290881142b8410021403e238029c031c7003de0809725002c6c80240806a930004b4800a7da4f80014082705f000a30805e0800065080042d02979d003c0803259001d048056080517100bc3080286f726000500802b4f00c280805808005f304587080c608c298100003c8014,
  0x839ec001e235880001c8d64380056a866ec0460080115903f9848038081cf0100036480ea057e98028e0367e4010216c3a8000401a0700044080019908006d900c899001202b214000a054e70001e08001f703de3c801808009a33581dc804e1dd408001a48b79400182cbebc002e08010b1005b98800e08001df0f101c8046458f400120d81800001408002c504f948809408045bb0189908140023ef00022080058101f7f4800c0801ef700207c80c8080558501522c8028080329901ca1c805608003cb48bc78808e08000c103c95482ae080022304c2b080ca111174000808005ad0044ec806a47041800ae3a47cc00180801db3001aac801a143ca8002e99fbac007208025f7003258802a06282c00320800cb5387b608004089d793000018805a081fb7f00011480ce08008e10040d88018028628016e080017508002f906df9d00be080037302f1c0802c,
  0xb3f8140012157cc80032081089d000c1c800a02c4c00036426d5c003c10ebc400188ad74c000e2936300006081e2bd0002ec80060670d800100800301af2be8803c08096fd00b22080b40804bdf00034880d208003e502ac2480b60adac8008234284c0198080013308002770276b500260802a8b062c188034080d44b00708081b008000fb0c1260801208003f10049d480c8080b3090038a48054080e4e9000c74800604d828010e06ae14008431fb2c022c08341270003e48294080060d0acb6c800c05445c004a08004ff0441c88024021160003008069e50014c080220800d131fcb6c806e080468d0478a08042080346d006c4c802401c98400120801d35001070801008001250bc670807a0827fa900079480540a9cdc003a050e800030a96aa00012080132d1bb1cc80061d553000060802cff09ae84800e0800943002038809c0800d030dd590805408012230b49e88096,
  0x804109018d44800eb6d790002edb47dc0026080bbb100852880283881b80048080ae59000d9882829d8a2c01e208105490003e0800401a538006608001cd06bf9480e409e245b00000c802c0ad384000c1c67840042080025f080042d022971003c0804c33015a188018080074b003988800a2684ac0056d70708001215d2740016080a52b00bec88072065304002c0928ac00a6080028700fcf0812008033eb00219082e4056f48001c0800cb9056130802c262288000408012410b9850812e08039b301b2ec801808029d70068e4800a080e753000f90809e092051700001c80a605ce9803f22b7434000606c748003c080040f09bde080060804c5500c65c801c5c193c000e047d80003c080b27b00ab58803008054a90002a88046029f7c00ae08002a5057240801407bde8004c02fd00002c0818ba700032880cc2d833001d2082e0c10000cc8288,
  0x502b0007e08cd24000e080980500fef8807801dba800460800ec3670f1480740801625018bbc8004206fdc03b608000c506670080e208283e7000ccc801808002f53655d4802608000490800125d8acc10012081b2f30000bc80180800511b382648006723d60002a0352b40016080071f012ba0806209dd48d00001480785b2124003a08040f9001878806008020c50308588012924f6c008417f49c00d82b041c003208000bf08001fd1d3d2900120841fbf00040c8156062f4801540684c000ea09da0400a411f504009008ad9270000a484480e2f74002014c314000c0bb6dc0010080007f08000f122b2ad007e024c0000ba8cc81400360804ad5045ae080cc01c608001408009a9002d20801e02697400225e24e000080801bd1013b508028080046900bb80802c944668009609f80c001cddef2c0242080079f0607c080ea13c19c0010,
  0x28be0002808066610004b0801e080007f08001611d2a7d001818285c0030080341b00f24c802408012530042848020080521f01a6bc80220800d8703ab788006241224000e09e0f00012080cd090025ac803c0214f4004e08015c12846c880460801795186294808008006a18f21848036080277700062080063ce33c004c01ffbc007e0801459005a00800203b2dc004c083e1cd0001bc80fc391f5c0192ce13180078647e0800920806dcf0061dc82820800dd300253080fa84b64c002c0471640030080035b5d731c801c08b3bc02100954c9d00002481dc08ea449000034801e080012524572880420292fc00040c8e4400260800047049c60802a077d7400280800443003f9c801e080077909648080120802d65001134801a0b6b88009010250800960831b8b00005c805208008f9021828803c08135e50002408018080015d0210f0803e0800a612ff95480dc031ca40336,
  0x657b9c004608030b9035f70800c272f2800300800eb127dc3880480805ed900046880923a9a9c0070081e91100029480140812c4900049c800408000432aad4c80180a7292100000c8002081929d0000a08018080139f007bd0803608029c3087b14800c27919c0054163de4005a01a650003c0800ed5033f8881a2400104061a080f2ed001fa080d608000f161a334811c08017f303b2c4802478d43c00220802185044970806e723ff4004e080103d0024688016046464000c081f13b000864801a080011500eec0800c08001c905c2288012080913300391c803a073d10000608018e501eaa48014080248511cc0c802208013f304e6a88018061908004408007eb043760800a991f7400840803c35001adc803c0abcae300000c80140f875c003408013d92f72ac815c23f6c4002008029bf01118c85a08b46bc00400801d3f003e4c80b60800407032f7880ea08052bb0101a481180ac4c4001a,
  0x18a1ec001008ef3b1000054801e08467ff000090807203e8ec001e04e2700038080007f0800481029f8100360865cdd000224800608803870000f8808e088be0500003c83f0a5411c01c808028bd004d4c82d8080091d00304c802a161738000a0879ea3000024801e0805f6500d5a88014080366100b200801e02819c00728b68a000063e8e8c0004080624b001efc801808015c100363c8014080039708003df0060ad00a601ca2800e00800af1026768801608008dd1892ac80240804919002184802c7f15b400120264c8003001f798000a081db7f001374803c11a51c002c037664002208022250c36f0801a080f7a5002e4c8064d83ffc00d80b7d2c008608006ad535cd8803699dabc0066080200000a080121f4570a48300029fac05b4ae5b2400424be800005e080036d182d3c8006846bb8002c01ade000342207b8003e084727300004c8030,
  0x80019908001a50cebb102f408026b3000b5881ca08004071fc04c806a080064d031a40800e082ad8500005c801208001330145008064904bd8006e10591400900825bcb0008a480c4b7f62401880453340012080629f000280801c11a5e8001a424d5400240801b7f01fcfc801c0b649c0072084f5250001b0804e0800ab500c774813408003c700bda48022d7e5180008094024b000028803c0800e1d721d2080760fcdd4001e04c998000c0801091046aa0802008006bb060620808a0800a7b12d2ac83a2039ff8041202622c005c0809faf0013fc8012080100301454880340800a99001560806808137f50004708016753a14004e0800af309a2a8809c1fe0300014080102538f4b8801c080855d0105f0803e4e9674004019b5c4001a16e74000e408240800340cb1f0003c080006d08002e703b2f900740801fb50a1b30803a08216af0007d4802a0af2a8002a08036b90005048014,
  0x80024b00b540801c02b758001808020e30024a8803c081dcc3000120804408001af02b4a88208080011b046758804a0800151080021d01773500061827e80028081b7af0003488048740c5800480801675001f088062084379500029c80de1c41b8024002249800a00802719000ca88002080cc610002548010080013d030aa48054080015101356c81560312000024080020b0116e8806208024f70817ac800a08000b30c76e0800e0800e7d026bf4805a080fceb001eb08232087984d00009c81e808000c513f78c8088080016f080025902b26d000204a2b8003a0475440018092287b000024800208a76810000e0807676197c00d212207000380814395000ca08070080863f0003c0805c3f17d800127104bc00640801de101665c805a0800853342948800c0884d0006267f53400540801e2b00244c805801ef2400f0080044913955480080800ce300f71c802a0804109001af0810208104b300530c80c608058730020e08028,
  0x57598003c0800b11002090804e0800b9b01d9d48022080c181001dd0800608bfec003e0d19f8002808096650001f88002080025f3657ec8072a848100054080023b00cc2881fe0bbdb8300000480e84c93ec022e080545f001080818c080007f01d118822a65d994003a080429d002ee0815e0802273056d74805844b0d40038080a0db00043480b4a80db40024081e0c00301225ac001e08050d50003888022080217300d11c801a0800115014300801008006170161a0804a08007e101af8c803c080380b009604805a2259a0005208010870eac548008035f2400169764400120536400015808005930300b0806008000b5080021d11551100100597f00014ab82e8002e080652100fc6c80fc08012fd04f64481221d5450020e022794009002d66c01dc6b596c00ca080565d00a1b88152080334700392c802a233e30001207c2ec002a570a58003c,
  0x800283763928800c1bbf800016cc933c003808031c7002134803c46d87c001808272990000ac804016413c006611ab70000208000a308006650358dd0364621d4400260413f8005e0800d79376cec81d6080485b002bd0826208055e70002f4801e1336b00048080013708003ad03a861001e053bd400920806d25001b808040080077323e500804e080156b012ce480420800907250860803c0803f3d000c78803c296c7000385a3c8000060ebb7c00660800eb11330e8804208010af007edc805a0804f25008630800c11fff800700eb8d800120800e5751c9e4804e2b357800320621440052080071f0078f084ce03350403de0813267004128806608000490aa724801e0802069005130807e2d40bc004208007e177ab10801a6938a4001e08009f7218360804808177df0003b0802a0a8b8c001c080041970101c803259e120001208020ef03a35480040805d5b00c5f48026,
  0x80327b007050800608000c7080014b01fa95007208002a5005e8080120800fd128869c80021295c8007e029b7c006a0801a87001998809c91587000c227ef2c000a08098410008b880bc175c4004e0597680015c392438000c6838f00036130d3c004c08000490543e4804e0800b890117f0806608003a987b1e4802667f6b80208080033508c268800c1ede300012abd92c00182a86c4000208001390b6d58805808008f50029e8800c08001070165f080320803c110010b4804e080043f00a8d0801e60a06c00c4080013d00be74801801a12400d4078d24011e161d18042c026b8000de07a094002c08012bf33af34800a144708004e08001250279548026080146b007850808a081ae030000f480100804d950382bc80aa08006490325d8822e26b2dc00520806113000828803808594bf0000288084143cb00024080013d0293a8801e0801e7100a0ac802a,
  0x66438006808064c1014728823ecac83c01c201c30803aa0800fa10229348040040d64000e0be79800180800b1501bf3880240800de50110608016080683f006c84800208007eb002810801c0f499800200800161080047f01ce99012a0800287007e54800e0812761000ea880040810237002e8080240b60b800120816ceb0020ac8002083dea10000d08036106d740136036c4800ce0802f41000a9c8082073c3800060800a49365de4807a08f051d000058800608351c001008002810348fc8012080281f0393a8800c08a0fab000030810a7e960400e408010a31199bc800a08013f90027c080ba08010b10034ec814008045f50025b48312081e9550001b88052080662901e45c80aa0959149000010804608001a502fb748008069a64003c04531c003408001390fd9ec801e2384b800320803aa90015bc80480802669004f94817208000b5080049d0163e100bc3c39e8004c0802ce30a3350803602562c005a,
  0x8004eb124e0c806e08d2abb000040803c0802a2f001df8800608072f501621c800c08005e70071d48016080153d005298806e0800a81b08c248064080089f01634480082744e4012a0800ad9006b1080746fad180042083a11b0001f48012701420000a0b8554000e08073f3000350804202bea4000c08eccc3000014805e449dd8001808047dd022188805c0800cfb00d07080b408007570838d88096080944008e578c4002ba080014b080c8c84e608009e300b300804e25784c0012029cc000160801a0500203480660373080044b2abc000280612f00024020c2800185406d800200b72180022d334f400020800061080021d11495100820804e370007bc802608006df0025a0801804d6b0002a08078d9004cb4801008002414533b4801e080003d0800265315241003008002e37a40608032083b98d000214808e08011590fa6e0809808017b3027ad0804c08059890014b8802408039e5000930803c,
  0xdf290000c080006b25bf48806216ffc400820802aeb000ab0801e2fca54000e67c2e800a80331a801ea08001b702781c80260df71800420815ddf00220c8076052e7800d4b68a900040082147f000150802a8ee84c021e08071050016608168080589701a890822808383f300010080100800eed6cd860803608075b5001ca4803208376030003d0801c0800dcd0078a8802a083596f00032480420800a67008700806e0801b550ca954803604fac8004ec6266c002e08000c509c3c080540a8ca8003ea79ddc0216a454900084080024b112d08804608000ad01b774809616521000080800943003560801808010bb002750803c08026d5067748802e023c7c00240806b2d0002ac800606d7b8001e08004c702d21c836008051d301419c820408002d708003590056f501620806f8f003d8080ae5e8b1c000208000c5176ba080904c3900000a178ecc009e0a9b10000a,
  0x5251400f65f90780040080283100b028805a0803f0d0025ec844c091b440150031bd400123ff15800100800cfb65adc88036093556b00000c8218080023901a5dc81aa32fba8001801c3a800040802615004aa0800c080010f273108805a0583bc001403a25c00280802395000a2c801201b258001e0800557005b4480120800f0b314a48800804bbc8000a0d0fec003803fe540004038b8c002a03cd98005008018d70ba248808e089da6900002480da08060650166e8822808046010044c884c2080038f0149ec816894c7e4001c03d3bc0006d621b00008080023902f180801c0800cf100a2a8809008078d30003d880180801c270b2e78801e949bcc006e080005908000e316cd6100160802e0d000f3c800c080183500309c808a0801c7300bdd8805c01c090004e0800f4d00123480ca053460001e080035b011e5c804e08001a508005bf00bbf9005c084bf710000708010,
  0x6b78cc000a0831589000060803e08cd057000014801e08001af080088300b249002808055a9008a48801e1f8984003e08006b90034a0804e080018d016cc4c03a08034ff033510816e0806f650003b480149d7b340012080f293001228800c0a296990000108036bef9fc002e092cb80006080006110101c802008011a1032efc810608000c108001c119f591000608005d104a0c4802c08052a501b67c80d808cbdc500001480a008001191b7074803608003d7005b50802c0804fcf0051e8800c08004fd0053c084924e1d44000a0800fa304f5d8805a080f6df001194801408049d304360c804e0bad90003c696b980010080e4cd0006a8802499705000e408030710007c8804a568c6c040c2f352c00b601fdb0000402f628000e084ad190000448046375060000603e034001e0800de70b35988024080976f0002d0804e08008db0722ac801a08c781100004080240cd8980046080040702ce5c803e0800161042d708006,
  0x38d66c00ba08001f305d768804e080f5b10006b480020801aa71a8978801c0fc1b00014c2a508000c18000131bf8308022083c3b50000cc800c065694000208001e700db50806c02ff08007811b3b8002a08107ab00031c8016080139304a9b88018036318000e0800727013954801e0800329080032b02b4c1002a6bc1ac001e08003a13cfd10801e5bd85400367e8068003c0800c0700463080a60805117000684812841012c00dc0a4fc40230080048b00b734821007b97c012c080254b052dcc804604a6e8000cc7a4c0002cc44648001e41906c007c0cabcc00aa31e82000183517d000d2082cd3b0007fc8076099a20002001cc6000160e0c34005a136380007208013690015e4801e6bb2600002080281b030d04801e080111500e420807c080aced0010f881200800b8903b7d8838a08004b1683e8c819e0800137019b788272,
  0x80035f08003b901a825001c0805cc9009564800208005d100269880540f3d7000a077ed1000a4c136e800d60800517080078b004d4d0026080395b00109080820f36240002446248005805fd480062080183b05eaa480d20804f750010f0800408000531d16a8808409a6e000240801bc50789d8800808007e1002db8801e614a44000a08a1c77000048802c03392000660398e400b42f348c013002f0c403087d8f24031c080323502e7ac808c6bda64003608007db213200803c145dd8000a08006a19569dc802601d638000a048d44005a080139136b3a08092080521b024134805ab6e208003c0800de7002a7080100800071025b9080360dad6c00060821fa10013c8804eaee4fc004814a60c0044478b2c01020800e2f012ac08052d82e5c0008024ff4000c0802ba301d414806a08016f90025e080f608084f700c1a4816201e03005fa,
  0x49f12400121392b0000a09fb8cf00000c800208000a3080015d0171890028081d7bf001248802c4f2e9000040fd3c800180800107492c18805c0811a3d0010608024080cfb30042b880181734580082118e54001a0419b000161f4ae4003e08194210003688040b7664800320816c0f0000c4802e08642f1000138806c08004eb020130805a0800281080041901aeed0164244ebc002e080094d36e028805008003fb00baf884660801433003a5c8080a087ac0162524bb8005a056fb400160803fd3006d68803c01a2b0001432f94801262456b40088080080500678c80360800683024420800c080119b00c0a88014080413b0078a0803408072fd0001f8802a085ac9100024c801e3800003b96698801e02d2040096051b40001808030d70023d0800e0839293000044802a8095a0004c0803be10534a8809e7456cc0138067a84025608006d93d19708054c9cdc801ca,
  0x334c8002a0801ee3006dd4807e0800aed21f64880020da8f400160f02e8000203c034002809f7bc00140803f5f00c194801c08185270020f480420814bb700237080480800097594c00814c1554580436080074b00353480202f3e04001c0800373080052700bc35002c5d06d4000a043b7800380802051000c088054080969d000700803a137a0c0060083032b0002f4801a061b0800821efa5c00c803efb4001208001cf036ee08066bdb7dc001c7c3c2c0060051b7c01fa0b0c38015c622bb0002a0802d6108224c800418a3a4002c0801d5d000e4480340800a9707a2a480380390bc000c03f43c00120a25f8007c08000e90eb590801208007790474fc800c071d3c0012080a3a90025b08024021978005606d6cc006a080cb35001ba880200809275008998800a083cc370001d480560214e800f40800581006c6084d6,
  0x802d710015e48006080058f0dc4e8803c08011d73aaa00802408bc68004808001f30a234880c602c31c00305755d40014080a98b0049548004080055d00438c8066080048b0045c0803208a8b4004629d75000260800d79378b2c807604ae98004808010790037988006308a2400240979b7900000c8032081abc30000d080462767ec00240903e4001208fe983000018801e08a11310000248024093327300002480360800083080017f024319000c080092300fc3080200800683005bf080ca080159b00615c8068047efc001003bcc400180813caf000f8480f2a7c76800844417d0002818d6e000120804681001554803c05b02c02d20840bd1000260801c08029a7001158868640e41c001c0802b990450e4801a080336b049a30803a09293fd00000c80020800fd1026b18806a306a740014081ccd5001c3480761b88500014080cb71000e188016080042da467e4803c08000c13663fc801e,
  0x80b31100114880520804adb012474807208009771807b080a48c8d4802e0093ab97000018800c083a6810000f0802c021f08001c08008db149dc0800c01d4d80012080010f2ce0ec801a08018710049d0805a1aaf64006608025cf01dab080580802309046ce0801e214a340066081fb0b0000788014035cf000a2235574028008001bb00ab6c82280808ba9000e0480140f3e54003a08000830474c0803208009230470bc800c0396f4003a080017f00fab0800202fe840042397678005a080010f70727c801e54a8f80078080083f03a2c880ac0801ad50086d080320b206c002a0812b6b00027881fc08005575539e0807a082dcef0006948006059560002a79dbfc0034080c51d00771c803c0800cc708160c801e2dfdb00042068c7c006e08343f30002308030081c4dd0003b0813808003f14a9fc0849e02c67400880612e40020080565f000424803a080090504c5c0801e,
  0x3f870c00d45b501400240806f9d000e54800608016d3002050802e3da8ec003008007c90055ec807a128540001c080016700adb880846484800080086c800078274fd00100667d10004208000290887ac806c0834eaf00011480c80801b6500086c80340802fd100e6dc80a47b6854014a08016c3071260803a087bae1000144851e02c8f000585a3c0000261766e400880803f7900264c800808003b33e7a3c802e234258000209d0f5f000014800c0800eef00212c801e0816ef500086080161060740014dce49c002e378b10002a08092830002ac80422cdee8000e0a688c019c02affc00081d66ec00b2080738100eb50801e08001f30718a480320800617016b70806606256c00340802dc70221f480300831d650007ec800804d42c008e08002090264f080c80803d3f005de0801e08021f500de1485d0396a84001ccedf6c004a,
  0x76d10c001a0800455012b38805ab4f85c001208005517e62e080840eeef80040069888001a0ff424007008066890032c480a208001d300fe408038341890000436691800183fab78000e120ae4023a0824ddf00015883522dec3401d60802a650033c88184080017b03f1b0801221cb1c00064b1b00005a08002e7009b7c8056033d60004008002e3647520801209615c0056080503f00ac908046a0de14003ebfdcb800040802dd302c040813208001c94e3144802a04e0d80002038b6400180813537000a04802a080001f128e00802a080127128acb4804c0dc05c0014330e74007e7e839000d805a14000402e83c0028a3910c404c20b7038004211e37c003608000b508002590cb289008801d988000616f824003c0800bfb515eec8012080037700a680801a080044908004690040b5001603c5a0005a,
  0x800a1f1f97d480840848ebf0000ec8184aae3a40006d9af28000640b15c00da08003cb057638801c02b980008ad41864001a08009f518afe8806006cd18003a08004191b9f6c80500513d4001678e53803b00899f80094536a30006ca526e8001408003d10140f08040081aa4d000150808c080111507e2d8801c08007eb00372080200803f37004660803608284630000f480240801867001dcc802401f2ac008a736c90038e08005773059f480660801073067638801808006fb005538804a025564002e0990d5900001880544ea0e000d4b75728003c0800f070035c08066be5c7c00160800137056d488018165f4800ba08007d3006d4482d60806193008778804a0a187c000a08010bb0540f080920801e170010cc802ab926a801c01a2548000e90497c001e0801945021380812008067310119c0801002cb2000020801ae3045de480b8,
  0x30143400aa085de0013608778cd0001a48356055928003005f04800e808001bb36bce88018361b4800020802947000ab480160800f170102a880de0801f910172bc802674a2f00034080e84f00103880083b6218004e054cf400ca137aa80026084a9e10002bc8036080360500eef0806a5bc32c00981bc36400280800199013fbc819205ae280186080020b0336fc83ce0812811000430801639213c0068080085f00e764805a0802965000580804215555400520802ed3009d98805c03bda000781f375001000800191097770801261ff7400020807ca30005c8803409df2000388a80b00006080d6d9006b9c802408012b301345c803a20d5e8012647bcd4001e01e36000800800647061b2081ae080043f026dcc8300088224002c08022730009f480123ef28800180800f5b53eb38809008009ad012998811202823c0140,
  0x800a3d42cb10808a12390c034e08004a901230080261221dc001c08043e103a9448044080a291002d4c800408344cb0000fc8038080050309e7a480700800577ae31d48014080514700148c8012080047f020cf0800608000890205dc80360800137011528803c08029a70d63a08040080694300072080a202def40078100001f0be164810a08001cd8f0318826a550e64006002729c0042951c80001e08021b3036a9c8022080503500120082f603aae4025808005a700692c8042080006d283820809a0892dc50000548006aff6200024080004308000ef07b2b9001a4a806c0012080048b007900802804b630000676851c004e08016d320d73880420802ddf014e8c807a02c150003c0801d5d005f78800a08000a30251ac80fc1d328c014a080013d08002dd00fa0900064ce4a400540800427080052f004aad007e08070910081a8802021e1e800e4b591c00006619fb40040060d14004aa6d4e00076,
  0x82a96b0001f880f0b1f3a80096587cac03f621b16000300800925143e808012081fa2d00039c801a080061f05a818809a06675c000e0e5598008e081108700024c806208029690013e8800608004190079dc80341e4c2c00d40800a210738dc811a0573b802ec03af500006201a740038080b76d0015dc800a0fef400044238918004e0dd144003c7396b4000a41a4b0005c0670b800104d128804760fb57c00a208043cf01f9488042080279d000b0c800608002090207e88022080075531782c805a971400001810ad900002088573b000094806a080052fc1801880c004246800fc0800f4300f48080240827db1000348804a0b0114008a097cbbb000010824a18aa1c007e08000d308880081aa08001910116ac806208001b101e2688034080b47700528080200801df9002fc0800a0870ef100006c80020c560800cc0a2df0b0000108070,
  0x474ee000340801d6901b46880fc0800a1f005400801208009f74c827c80020805d6d009008801c21e7600036080013d12fb04800614a528003e08771d3000034800c08007eb004ff480220623700018080045d07e960808022cea0005e0800f7f0112a4801208002e39165c0801e080038b30c5c482a80800e9b607e74813e1f1378003c100023300c94080ac08023c50012d8809608000d340881c80302399340066174150009c055d2800065eeedc00420800c9d15c048800208012470010b480283edc3c003001f20c003c2e55f40048080d2890015e4825408010f11ac434802e0802f6f00b2f880728615f4005a02d5700002a2aef4001c080878f00086480060800ed510b9a8803661053c003e92cfc000122892d4013c10d544001e080017b00e958806e0a2d6c000a08007c9002cb88032080c29f0003148030d0e214001ccde0240012,
  0x7fecf4002e080247d006c9080c6080051733f744803008028c10013ec800804213400420835e0f0000b0826808000830686a0816a080241700269c80461800007c61f80806260bc2400ee08003590431a0803608004a302918480c608018d90016f880bc9a98d0002808002bd0beda080a403d588008ea0662c0162080026b006a98803225b97c0006028af80042080032b007634801e225a88004618702c00085f179c00040803cdf00ff8480600804c4b0165fc802c136174018408002570731f480b60800d2d00d148826a02f9cc01fc0806697001dac80420800251006708807208007271d3d5480244f538400060805ffb00393080202f6db0007e0802345001fe48034080002b5803a4803c90360c00500800c0b0079cc80a8080013d08936c82461dcd38004609200400300800a850cd9148066080033707ecc080a208033070554ac80380800cc716dfd48306a117000150,
  0xbb614005014768c049e08007c3007e08807e082b04001c08020fb0faaf4800c0dc8fc002a08003770159d88030080aea70001688036c1683c0030080118d001aac8020060844000a080098f633b5880180800853006c1880a408046450070f0804e09d5bc004e02ecb80078080546d00035880540802fab018e808016215b8c0032080355105d8b0824c0508a80052094850b00000c805402d3e400f0080667d01452c81b0a81fec00200849ec700011c803a823908047c02a52000b85e1430001a0cd77d3000004801008a00ab000024804e080015d025140802608002a10800493007bd5001c08010f300a77c800208016d92298b88078062638000c180000b5851f0807008000c503b370801813a82000200272e00018027bb002080800a3136c2a08080087054f000020812c029438011a2ec6340006021ae801065fab940014385c9c0024,
  0xc2d83c0016080660100a99880140c6c10000604d97400c008007790148ac80821ab9e003c8080058f038b1080ba0800f53002284809a15ac380092085d793000034801c799be4001e3a2030011a2a639c0230390f64000a080258d00eb3880184c05a80056080846100b26480108107a40036081eb7d00054080180d4f100056269ca4001008000590b598c80120893331000060801a080546b0106cc807e08026d505dd9080b40bdd58001c03afb0002c02462800128634f400b4087aa9d00006480700be1c400140806d4f00769c83f004126c0016025f68014c01a24000882a7dd002f6174fc4001006f954006e0802ab900b438804c080025902c1f080c208007c902ae0c802e06a7700054089ced10000488024080005342e8208020080af6d000ca0809c0820903000098804008020ab000dc8802a0226ec00a8,
  0x8003df96778885e86fc7f8006004c57800686e14b8006c0460f0002214d24c003608001fd9c0120805c0800745030188800401f020000e02c6d4003408cf14b00003c801208068ff0059e8803eb4c81400ae0801069051e6080360810505003404802a0815f430029e080a20637dc009c1db51c0016080b0fb001d8880120802011000f0c802c08002f901199c806602a2f005a6080003d07970c8028cd7a6c0044080026915adfc8016080004f05ad20800c0801625000df8804e084e3af00029480c608004ff4445a0811c0883ed500014880420896c010000d48016080817d00160880e4195630002008028d9084350809a080059f0433448044082308100029c80e808b8f31000024820c0217fc006a081f3fd000318806e0800139080076101040d003008148990022548016080302300fc908024080715100d458811a080040701689c80e406e0dc00480ae054003e0ac400000408009250332b8807a,
  0x8005cb1092a880660800edb00c9fc82760800c9d03030080060809e47001d1c80200800d1f03c53c8102132f7002d40800bb70213a883c6c76d7c00860993f030000108012080010793dbf48004080028301752c802c0800679019844802808010c10991148056080018507d1508024080002f080064908a2790018382ce8001008001fd080021d029749000c080110b0110408012080003d03e724802c1108840036080089f099cb8800c0831d1b000140801208f404002e083dc0004203aa34007a0a55a801aaacad94036a8473e000aa0803f67005114802408037f3005a4c80660384c802100800f0b054de8801608000c705abf480480802c930009fc80b00e551c001897b6dc003408036e307908c803293ef80002208001d305f40c802c085209f00010c808a080644f00efb08004352e78003615f45c005c0b485c004608001f33bba28802a03227400d81769c4006e08016d30f447881d8,
  0x80085905300c83d215db6800100800293080051b006049001e02f4b40026081a7d30001c0802808002874ef3f080200800a6109fcb0805e0801b9d01c11c800602f0280042080079f0032dc8002080ab4d000fe0801006ad40000c080be930025f8806203627400340f1b6c000c08000e308001f7057e1d000844c30c00160800d03002538801e08000a70330b48030080043fd0b894801808895db0000848080a2fcd400f0ad498c043e080489b00700082f808004cf0d7b50800c9a495800545ee210001208001376a60d4800c0aceb40032069f10000603f82c00220873105000060801e0eb02c008a08028bd002cd0801e080283f000dbc804e0834d51000528811c0835cc900040080580834ab900015080140b377b7000008801c18a470000c0b6598000808007cd01907880120803a7900560c802498c2dc00580812ec500303c80200817e4f0014fc809409c1a40038570394008e,
  0x8009eb001c70800408028130324a8803208009f507f154800608038210049e8801c080006b8e47608174c4fc98006608254cf000144825a0800a8b1fadc881fc081ca5100030080142c64f8010208003b30184fc8064080dd5f0003fc80b603f6a0004206784c000c08005930082b48028cdfcbc00802e7f2c0282885d10002a27a87c00c4080881f00c8348048080060700ede48036081a7f100013880541c7970000c01b648001e1de7640062080c383000218802208010730f5844806c2f6afc002a0ac24802d00b89f80206080084101cd54800a02de880054080013300f0c0802408007eb097158803c08002dd716880800e1b60a40030264b6c000c080035f03d9ac800a082fa3b0001f880540800821038af0804212a284000e08004d507d81080100803cc703f99080061b7b3c0054080289f0e984480b011aa940144081aa53000bec82108ad60401d4,
  0x989780004183c900024197e9800020d8bbc005a080092b076750802a080625300830c8282080006d08000a7053cf9027639f86c000a0800bfb00f0d880060a332c00120802ec1071508803e0803bd1003ebc802884a0bc001401bd64003008002f5005e3c804808002570fcd3c803c08006bb6ede6c801e01ecd00022081392d00060c803621e4000020080003b08001993370c1003a0803c89041ff480cc0800c0b09654c801e08003e5031b188048080aa470001f88056d898d4000a973f38004e08024f70707648024081680d000a2c801804f20c00900e1da400507effbc02aa42d80000c808007090037d080060f1cfc00ac094344002a0365b8000e02971c002a080397900f758801618369c008405dec4001a01b760001608006ad01ef6c808a06bb20003c4767d800140808021001900805836a050001e02a4bc0002,
  0x3cc58003008006b90f882880360803b2d018adc80420867721000038800c6fc5c000362705d4008211b41000c61ae1340174080045d040824808c024e5c02ee08656f5000068835808001190304f8800c0d9aa0001a08218230010fc804008001c10800455009cfd005a02485800ce0499c4000c03988c003a04c47000022d84440066020540004e255f1c003a64da30001401f50800060ceb0c0004080042d039804801a6208c000760800851007584802a082c5670004808030088f74f00006080de0484ec0210c874d402640e30dc047a1108c800500803bd701ea78805808001f3a72818c01a03c5fc00121ac860000c7b92f8003c097dab700001080240485a8002a1f12ac001e0d3a08003c087ed4b000100803a080006565c3f4801805f844003c022f44005404ddfc0032,
  0x83d66401ce080048b03257081602759d0001224daac003802413c00168825700014086e7290000288106031fbc012091152c000216457800106f80e8004a21725c01ec0805d6700093481f0080349102781c803e0294b000a80801a8900eb00807c091f0a5000018800e0800d2d0d77f480280800ed500414c802a08001b100ceb881cec2c82c01e88b117c001e0800119080014b074c2100040800a8100af98800e08017230bdd348040083f84b000534800c05f0ac000808075890063d4800a0800595005940802a080008b08001071b53f50006080040908d36080301ba200002008001bb0134c08054080f7d300027881ea01ddcc01e80808f990001dc81c0082b29d0001a4812c080890900738c800c0800d3d0c054c8014410d04002a0b13f800b2841e0c002408049e10021248038038ec4005a19517800a00808207000408800608ad13100003c81101421540012,
  0x805a0100f8d4808206db00001e0800ffb2e2bc4800c0800b9b02be3c813208009ad79594880507a53580324348b20026a080010d0288ac800c044b7c000a0532e00006080472f0011f480c08b43f4001e6dc6f8001898b968001e0800a1302576480380805ea5000d34801c073734002a2da410005c05ce48001c08021b300c6c0809e0f90dc00720800eef00ea2082580eebd0002801f2600048102a500014a0b7b800b2023724000c0800f0d6b558480440813b6d000ecc802a0802f810023b080040800101058d28802a0800641081f9c801e08143d70025f8804e083df2500015c802a0801ca3004f38804e080011906608480e6946ca0031c455d4800060824139000744800208000a310b388801c0803edb0005a0801e1744a4003608009fd006c1880501186580196257c04002608153b9000220807e060b5c005e0800233007938812e,
  0x396b10004e08002831de59c802a0800557253e6080120af554003e080030196f50080340905b80044552cb0001e080085f0dcfb480165b216800a80eb57802b208062d500549c804e0800463027b58801abaf73c0054c5bec4005408035e700d45c8066038f0800040c7e0002400801efd001980809c0801c270afc08801408171530000a080660801a2306411480100804b401f80445140020afe124002409860c005a080c5d7000fc8801c0f03f000f008008ef0089108014081f9800240e0480001802ced004660a9539300000c8014136cdc001208053ef010f88803a0800dc90aa76c801e0b2728003ec9397400300812d2d00187481daa5f998029e797ea4000e0800a8101aa20800a086f75b0000e4802a08047c30047b8804a08a202f00001c802208008a50d17608066081545100012c8084080413f00045c800c1de4340038,
  0x9e7e6800120804135040d7480c60800c9570839880180800959004508805e0ee59c000e08082d500040080603a3ac0004003834000b4a7821800565f70d4000608017b90272208010080009751e28081b60801e25006abc8098acb3040052614940040208016a9000f0c822a070a78004264b904000406222c00080251d4008402faf40010083476300027c8002080037109c220801c0803e81002d4880060828a1d000954806808003a1044194804008a60e10000848066080217d001140801e0800b5d023acc801201e4e0001a081337900254c801e0f1fd000340811cb90028c8803c0801b3b0a90b080080eb30000420d30dc02260800097080051106591100060801a350008ac804e27dcf80006080a1e3001344806209d5acf00000882040800ffb0056308582020e24000a0249d8001408029ab0007f080040801c810025c8800c080009518def0805a080391d00b7cc8006,
  0x2f5a24000a74a5a0006608005d12d0f3c802c09c76c004e0890d1b0000208042af762c00cc05d2e40672063aa001561c06b401803bca6400160882427000078805c080941301175080642fa858004808075eb00028880180801c4b028038803214f2ac000a0223b0002a023d0c0026080043f006b50800c0f17480022a56d8c00423b32b0004808000432972408006080848b00075c806008004b10035dc801e3b6e68004a51f60400040802c570af47c80301cc71c003c0802033070044801408004bd0c2e348048080187f0a21b480160801b311a65208300bb06e0004208052150046a4849e080047f0466e080300800f310033c080320802fb300ce3c802207bb5800320deff400246472ac00160800bcf01f2c0807a0800a850028f4800a080016f05518880bc080109d06a7c08064061d2800a804c548002c0801b25047d70800c,
  0x64920005a080a18d0020ac803c244674005650e6a800100801d5303070880380af118005a0800e0918086c800401b96c003c08da24500005480681a4f740070af1964006808041b7000a9480ae8663c80034d4aa80000c081d8a5000108803c087d2430000308008080a0bd000820803a083e60f0004bc802408013690022d480360eaa0800021cb0c4017a0520c0036a08040a9000d14835c0899463000034802a080015b10a5a0802201b924003e080013d08002bd080661002808000d30168f0800208021e90b978c8028471234000c080127101242c80060322f8007a08001331ddb3c814208080c90002a0810a080065b01cf3480280c4b6c001e080552b001a40800c08045af003888801e080a52900078c801206a7e8001803f9d8004408640990000d080820804bcb00b4fc8062081ee770002a8800a081eadb00021c802032e4440012110cb0000a08012cd0e48048044,
  0x1d06c400f00202bc0008187fac001e0801f0f003cb8814a59c6fc000a0240c0002a080141b0065c48012b036e8001247df9c003e08012713ba7d8804c30f15000202cd8f000120937b5b00002c80160800abd048300808c08002f9007dc8801e08196bb000104803a0e2f38000c7238a000aa061bd4030c080448f005fb482a60797c802225a6d84001c01a01c0006080031d00d620800e06e2ac000c18e6cc000408014bd121f5c8084caf92c000c467b74002a080016703e91080422b95e400120b6178002c0a4bd0002e08000fb080013700e99500060800bc349183880a85429880002080e4310077cc8042058bb00004080d117003e88802408003551a9460800808001df080022d042d91005e08000710fbcf4811408001c12ac23480060800e2101d52080b424ea48027e0533ec052608006d902dff0803247ffa40016,
  0x8003470091e88082080279b00ecac801a08003050171d0800a08013bb0d0fa4800c0231540012080c7cf0039c080667f57ec0062094010000608083cb000fac804c081e5b3000f3c80c608001a513d100802c0860b0b000238807008010690027a8801208004fd7d448c80ce080064900e108804020665800c808006471b93c880308786380072392bf4003a03eac0003c0800f6b18dae88222081d5d50004148122080137b088640814e441ef400f0081e50b0000fc8006080027701e6a880ae0801b2313c4f4812e026500006c5ebe68000a0848a09000324806e12fe78008453519000540801ebb0d1c0880a230280c000a3b3490006e0820b5d0011bc80181c87f400100805a2f00074480120d69e0005c0806ebf0007a8807008029a1087a3880bc589210000408000e3080016101fff9007e09182c700003c8012100001f45e74880ea2861ac059c143af40010080384700114c80b4,
  0xa8168c008040f604001008002e308003c7006f3d000625698000126ac98c000208078bf0010188040038958004a080041b24794c80343e259c00080b399c00180800b4713f8ec80945214e4007a080010100ff8080e40782a8001c1d8c8000060800e9b00a674816ec64ff80078079518006e08331c900017c839c70b9dc043821e17c000a08000b308000d3b1b1910008080028d2b150080060ff95c000406e6c4006c2904b4002ab84040001e04cb9c000801b38c007c43c2e4001211a3a80012080266f0014dc80180803275000ad4802c080227505df64803c06382400248fc114009a0818343000c78802a080010101467c80440801fbb00092c80485e3c4c002201fcf8005005b198008280697c008a080775f00021080a208018490028d4839e080dccf000230839c0803263000ff8808208000a30201cc8026,
  0x5ad1a4001808032f306c5b4802a0800f470e7310800a82a24400120466c8005a081a2c0162080049304d100824e0a100c0006080061700720880061eaef4000608094090044c0800a10d6640084080565f00312c8026947b18002a082ede90005cc802a080040701b5f0804c0ab2e8002603367c00460800067056ac081f408028df00599881aa0bc13cd00000480a80802669003524819208cf25300007080220828cc90004bc800c086e5c005009ceb40022190dd00078080018dbb69208012080191503bebc801443fdec02b204f61000420d411c004c137b5c004e0809c01002a78805a080016f02b0ec800c08bc76100005480180806c6700069c80180b336400965fca600096398ff4025a08081530002c0801008035bf00f9608090188400006c0edee8007e08049030152f480420800359d79e6880380802479000938801e03497c0028,
  0x800b6f8d130881d008016f7002d38800c0834a0000a084eec900021c80080811e4b002f5c800c08000830652fc80220800049080004f224a61003008002c52f268080120800059079eb4805008019b1010c0c803a09caf800b00211b802d006188801d467df20028608065ff0013d480182614a4006c080020b08006cd00f30d0036086eb55000060802c8028f8006a08929d10000cc806e0815ae7001e3880640800e2f249f908044080015d8edba8803a0800fd100576c80361ca0b80042a6abbc005a08006f1006810809608018350182f4804a4eb7d0000a0c52a400740805189009ed480120257900018023920000a039a2c001a0809dc30041d8802808059f3000288811c246290007808009430144e08148082695f000a5080e001add0007e080074b303e8c805828ae440132080e17f003a80814a0aa1b5300000c82ae0804681007f3080580802fcf004e60802c17fdc8001c080005308001e708dbd1000e,
  0x800851017f2080660800337781eac803c0800517007f0c803a082758f0000788012076dc4007e081051900292880260902a9700005c804e01a8600018080112d042af0801e18af640006080016f2d1388802a048f1400600800aed04be54811a080b50d00abe08030080017f08003fd02630100ac0805903018d0884fa0802773000b4480222c9e500006080109100255c803608011470034c8801408015251e2930801608032c902eb6c801408001d3b448bc80402815ec01820d3478019803b46800a2089cfe300008c8028080413303618c800e0806ccb0211188072081d8730001348052080513503bb50800c08127150002b88012081f9e50008348054080032930b514806c0803cf700bc4c80240831a3900006c80b4088f17f000024805c13252c00b80813faf00036c800e08016af174460816241ac0403580843e1900009c800608001f308002a1030ae10032827c5c005410000254399e4800a08001a30804c0803614f2a400b4d62114002a,
  0x8004a904f6088084080a7d1000b40806e184e1c03f4083d80d0000e4804e0801ef713a2e0801e080058f1ca6c4803208000830800101912441001208024d90e197c801e031d600034080aceb000258800e08001a30376dc80540800119020fec802e125a78004208102170010a4801208004d50063f0801a080243d0009f4803608368630002f080be25082401920803413001770809808035b706e5c0800c1be0780094d27200008c08001df01bad8801239ccf4001806600400548e63c4005e1b34500050d654d0001c6a24f80044154070000a038c64000608002ef152e5081f2080890b0002048092020e78021408003cb04218082f60804fd901046c8070030804006c1ab41c003201e68800280808cb10017b881440801ac9001920819208089fb00f1d480140c02140004372384003208026d50049588016080002508001391e07450008169f34000c0800685003d54805a,
  0x800af10d75c080f00800e751e48a0802e080a55b000294815e0b448801e419ec0000a4058eb80042023bfc00780834b8300032c829e2b9d8800d804c5180086c88ab400d008013ff00d5248006080a1c30008a08020080a04f0055a0800a0803c4f00b784806276a69800420800871bf5f9c805a080793f0001f080061268e400ca04e6300002080121d1dd73c8022080e0e300436880420800e95001b9c80300801b4f0017c4809c0ed024046e0e15700038080105100380080040815233000318801a01bd4c000a157170004a4885c4001e10be2000940800a9913c7e880860476d4006a0800d7900241880020356d4000c04066c0006080042721b8d0800a077ed4000e080002f0800095056f810024024ba8001208003c70067cc804802b624005807e744002a4bd980000808002bd3fdc10803c0804c79001e0881da0802573076f6482fe,
  0x181d54005493364c00160803a130415f8808c03b66001360800101080028109084d06fe0800599017dc880280800a8b3383b8804e094cc890000248078096eac900000c811a50b368002c0809f61000b30801e080ac5700596c800c26b3e4000a08004a322030880440c11e000181790500028080109d0995a080320800e5d06ea448006083755900025080182d50c00006080006706f944c070080430703834c800c0815c2300051c805a08014b700f2e8804201a0dc00200810c4f000104816c0801bd100363c806c08000f10182c480f808088f300add4867e0807bf100e1988078080461300b9d8800c3d7ea0003a08002c56450cc80420800c9d004c0880484cd448001804a3280060080f871000ac8801432f780000c6c8ee8002e3ab924002450cd5400180800a75169a4c80865030a8002412bbc0008e080035b08003730177b5001808012cd01cca4804e08002b3080058f00aea9002a09acbbd00000c8122,
  0x382efc00060929e33000018804201d3940002088c00000c08005d566df18808202534400180805ebb001fd4801408074a700049480a20807aed000578800a080032943e75c80fe05cb88006408006fdd64a90800e0318a4001e144508005e1cecfc001298bdb8000c08004090152a080300792c000546048d8004408005c9003470803491cd88009c08024190188d080f80dd00000e823ae1008a2098f70f000014800a08003c7003e58800c080013700c0c0800c0803a67008238802c09e8f99000010804c08017b3012bb88008080640300f1a88016080078d0049bc801808015c500390c8086070340000a0498840020032b1c001008077c5000fb4803e08001bb015dd0801c0821b8006808002a50269c8803c08082f9000310802e1fe12c005002092c003a0803d9d00e0a0801ad01a44002e08000e5080010f04dfd100080dba40003608002b300e5fc8024,
  0xb45c0002e080ba4100ac5c80500800d3d15aabc803608006fd0eaaa88006080094305f6ec80a608008db514500800e0b470c018a0800ae700399081d01d8e10005808001c9220380829c08006850168088022026424000c08011a100b8d4801e2961f0002c17a7a80054021fd0003c08016c300c62880060800aa91293448054c8beac003008008bd65732c803409dcbc004e5078a0002a0800d8100114c804ec927f000e63a6204016c0803497019df480e40800a7b1080cc804e054ee800ae0ea21c00140817357000394807e08005ad00c3288012110efc00dc080a6c900243c84be1670f0024a2686d4000608018430009f080620808f15006524800c08004eb0621dc8018080050902f1a48018a36d7400160822b11001308804408124750002c08006070a8c004208032a70041308012080112d14e76c80309d252400300208ac0060080040f08006a100628d007c,
  0x2b2690003e080169f0010fc8600a01b340018080d42f0011ec8028046fa4001e08002c500586880381000d79001318800c0801ae3000af0801e027254007208120770000d08030082b23b000430801e1e2eac004e0a0988003c08189b3000280800417f9e800600801a050254b8801e0d113c002c08b6047000034808a080006505e5d0802e0555e4007ea89bb8001e0f2eec009e122840003a14373c00322862e8004e0801625123b5c8046080146b0843c0803e08002c50800359012ebd0016080062b525ca88050080faed000fe8806402c73000740264680028080089b3898088042080008b02becc805a0819d2900114080860808095005dc48022080010f0379508038b28d00000a3d563c0002080023901d0d8801e6da36c0090414994002408003ad098bfc80120844d250001a0800a080008915819c806e08009eb076130817202c43c028e080062f2763f08038,
  0x80008b970fe080361b6204004e1d18b8001203a8540002091060900001080600821d55000170803633bda4004808006fd123a948078a3c7140010030cb40012080004f04c50080b01c5d6000041e02b800840800209260250800e083b12b0000a480d2080083358aef0801808025bd0035e08034d52d48007208023d501ca6480b4081bd310012e4805408016c308009480de0803eef02abe883ea6820d400d2080006d141ff0826408039eb06838880540800f43009ae0800204180c001e027560003008001c1dbe8008040020b8000140ab3e80088939b28000e0802b7b000a54804e0860e530002308054238df8001e08032f9077b54801e08027b3011450801c1203a800083d3da8002a07576c00600368140004080092502de04803e01bc7000fa88b054006c080531d00c1448080aa8624008a0803565057cd080fa05541c0156,
  0x862998013e3919bc0458039584013e080229101252080525f2ac4005a0802047019c68805a08000d309a5b480ba0800239080036d0080a1000e08001fd00927480120806593000320801c0801231002dd8802a1359fc006827a564005a080413500047080044a28780014080c86b000fe080060802267002ce480ee0803c1f0004c880600685f80074080052f172fd0819e080147100541c80c00800d2d35bd6c8004081ba4b000e1c808a0800c11010968803c08000a70bc100804408001b144ed7886b2959ed4001208001b121f3f08030080013d03c0f080481b8400001e11b4c400120800d2b0184208008080ac39000830801608123bf00012c8020049294002e08003770a9f68800e1b9e44003c0802597000ecc805834e4140012285660008608002ab00658c80820837f8500045080500323f001cc08000c70c18a880080c7ee8002808896d1000078800809042806a808023f3006c88801c,
  0x3fd5404fe08001d308006a10108d1002808012b5002220809c03d788002407ab20002009f1600010082e5b90006008002081b8cb00053c80185ace74000a6c6f48001e3fde84001e043ec0002c08034970023f88010036b580006232ddc002c17e19c00280212340024092efa700003c8032085268500020880467905cc00360801d5d004d108012054594013e08024dd0438f08158439a2005a408009fd07ced88132089df91000024801adc56400034080856d00448880746713f0002e02b97400240800b150029048014081bddf000adc8046080040f005a78804402f23000481c5980005208000e3019bfc803e08b2a230000208006080092f013d6c805208002ab03f3f08012081041b001464805cd6af0c000c094094004e3c3ce000300801f670db740802a08051110003f4801c05ed1c00660805441002fe8800c08002f5005df080e4,
  0x80181300537c8020084e8230001c483d20800035146c90801e0802e1f01cc7c804e0e4a48005e0cb04c0038080b8b7004934808269bbf8001208001011f6aac805408001f35f8cbc80960fdb3000420e6afc0020037c9400160800935148a40804e080062b02072480660800ce5050aa8806ec608bc001c0ea81c003c0800727001fa480260802e6f001c0080520800d0100936c800c0801df5007194801208000470fa32080a808013df00b3d0821207d7ac0250080480b011b5c806c08020e70028a484800800c7300c864804808007f7310464804e080035f0080e88032080015d03d34c809a08dd61b000030801a4d04f4005208d2e1b000018800c026b80000e094728900001c80180b0624004608009f5559ed8803c080094f03f1508006c94b9c001a03ab70004e0800dd34cc5dc80480293a400120801181004ca0800c080006d0acc188060080017f0546c8802a09788cd00001c817a02f080032a,
  0x99603700000c802c0970ddd00001c8042082e68d000170807e0f37cc0090086c70d000134800608000b5083938802408019db0622a0803610c18c0006080371b04602880b40806221011f8080340a93980198080010f08001a50599e9021e08005c9015f748016080032919ae80807e4854cc0002024580002a08000a304109c806c08001a5093ac4813647cfb800420800a5700d8e480749a8f8c003a0800bf50091688122823c8400ba97511002a00800295254630802808000490648c08032080a3550012ac8016048870000808001010245e0800a0800373004e0c802c08064c700569c8022080fe9f000b70804208039a1000ccc809c06de0c003c080013304cf2c805063bb04003c24755c00400800d2b00efdc803c174a8c000e0800529002b10801087b43000148e4b2800640800757607800807e0800b2d0036248050080121d006194803c14bc84003c08050ef00670c8172080005905799082be,
  0x95093500001c810008045ef041d2480cc186ef404ca020ff000060d48dc001e08003731a2b38802a19942c0028aaae04006e19233800c008023c9043808814a08010e70029e480220c93300078095f40007a34d474004608001a308001df008ac10054082a991000558803823bec800180800511541588802e080021d93c36c805c3310f4000a08000470800199216991000ccd3e18001a0801b250159dc80be08001251d0cb880f0089aecd000078805a2d7fbc000e083d4c90000e8803a08005f3075294800208000a308000ad01ec2100124b4ebc005a0a3eb8001e08008a5009f948088080518900feac8156080045508007c9004bf102481eb6000094d1b6c8044408032cb00255080328ba9440006413f2000120816d390007cc800410ddcc001a2eb3800084094b7cb000028800a08032b30004ec80180805da3003834808602e04800640cc5a000200811545001360803a,
  0xdc8ce0006436694801400329a801ec0dbb00024603cae4000a034e6000440233480004080025922b750800e080050353025480340801229083f7c802608058f9007f008016080009701926c8036060ca8002408003c7028aa0804e0825e1f0002dc801e036a9800ae0235bc00061faa60000609b838d00000c801409eb34004e09d97cb000010800a09c339d00000c800608436b70000908006080080f0103a48006198e5800486ab438009e08171850009ec81120837f4f00064880a80804ec100b3b8801e5ce4c400060831cd5000090803210b49c00640a52640006064c38001233e40c00067d9c2800380800c6102c9d8800a203724003c0807bf10158f480425a0348000809c27800700f50280138080004f04e43880126a7124002607d978008e080038f004e84804ece4660002a0800d850d04948008,
  0x8026ad03bf60806608171df0000f480a8082f815000a3c80cc0f20fc000a08016f70048d880c8080035f07ef08817a08006a10686248346197aa8003c080ee8100195080442a2ea800067e08fc0046b1993000140a13bf500000880b42230a0003c26274800100238980030080575f00b688801ebea79c00360802beb03c180805a08006470056ac803008004a900371480840800b5d04ad848032084aa350001008012080491900701c814e08058f1002ac080125fe62c00201c37cc0108080a6b50001b480721c7e58014208017d502c634806c094139100000c807808040db05cd9c80747ff624005208010e700e01081a6082d2f5000134800a044af000920802ea50036dc80280802309001d3480fc082c9150001a4801805667c003c0807925000a2c806c081e83f0004d4807a080015b019090805a080157d0c9cf4829a100002b8921788066080052734780c803a0803d1f006f18801e08030b9001f2c8026,
  0x80b687000528800e08002c50072ac81f21109a8003a08069f70005dc805408c1b4004e0802cb700d710800226440c0028080014b0800329017455001808011ab31c1ac8066086c7810001e080684f4e7000a8086a0ff000100804e080003b0800557099bed0022080022d011820806c080082301f458800c0300900024080042d00787880540804e9b004bc080800801a35009ac0805a2612e401ce33d690001008004c70beb9080360ad7cc00080800239006b0c800a07b540000c082802b0000a88018892158000202d53c001e0800083020e1880dc0809053010e0083f60800119018a5c81ca080030100ef80800608000f10251e4806455dc94007426e6e4004001ea740150082647d00009c8072080c8e7006fc080240822c37001458802c5937e00034080022304f8a8805a080002b08001df076855007a046e70002a044c6c001c080132d00b8bc80ce40ee6800462ef1ac001443accc020a,
  0x8005cbd3e6288010080953900ac68800e08017ff00118c804e080098f00b090803008010b100179080520e379c00480802db500195c8056050e90002e0801ad502694c80380424b40054069d64004e082736b0002c0802a084411d0002a4809c5a1dec01260716f8020808003a908003b900dba902e839043802a00245b800cc0e9af00062080018d08003970490cd00b402972c003c0800409003fc4801208e33db0000288034080002b159d808038040ff000062ccf74000442b61c002413ab740086080c8810010888016080ab1900972c80120823693000288805c080085900a96080760817b6700009c801431ea24001801f79c00520288a80062085c75900022c8024a05b5c015a083ea4d0000a880624cc004000a11e920005c08001df0c7d9882e2080202d02959c80e4035ee401fe080c24d0082a0800a069c6c006c080109d0024248048046f8c001e,
  0x899a400482bee6c02b80800d3f01df4481d20805597015138800801cf88001008024d70033a8804808002e70115f88048080d2a30013c8806608009f73a89fc817608014e3006cb08052080019902b58480980383cc0048024bec001008c68c300003c806c0801faf080d84800cc867fc00128cbe48000263ac0400400800d694639a480384d95f401080800bb934524480d2092149f0000108240082ee8500023080640e143800aa08025cf01318c8112025b3000cc0a20480174080092b080610800e081022900509c80302dd154002814df6c006208004e1320d2080ca08008e90046748188082001d00019c80243a4d1400180840b4d00028480220800b5d32f7c08090080229d000ea08156080a6ff0050948042080032b01d3d080b62ae4ac000612a79800ea155e9c0046269d180296080037700def4804601e7e000721afa840042033af80008,
  0x807c07009f80802438d8f8001e08039a700060480525aa5d8004e0800b11003714804e3c4320002a656e2c000c08017a50066848044d89cbc0094082c8ab00080480de08000b3028c0881cecbf874004e0800e710298b0800803a60000223329dc002402280c000c080025997863c801e78c8a0000e08004bd010834800601a6a8016c02016000f61c6b3c002c08082090106fc802208034e1018b5880200800359004538802a08f24c002e080002508005b3082969005c08002dd0acf30805408005090135f88150080011b08002230139e9038e08000e505d3548014080061f0089e4801c080780700129c825808043a5018dd48048489b1c003006ebd4000eb7be10008e08002b300804c8006220b78000e0830cfd0000f480cc08004c701532c8036162fb8010c377fd0002c08018ad0440688040087468006823bb28001e1a3fd4001e08017cb2875f0808a,
  0x1f27c009a03beb0002008380ed00007080a60802ea301d1b480021cc940001e080074f0a588c80ac0805029000e648008080694300ae0480660772d00018200420002202402400424f9a28000e0b60a40042080535d0008d8803c0807d5900034080a208015410a2c4c81f808020c30047e4825e06365003b40800dd5005a688024080178d0012a080940802d9d0b791880081b0788000a08001914673dc80cc068b2c0012080010f15b718c066081341d0024fc80060bb4400018080023b016c50801a01e9c4000c9eb76c001608001df00fa98807825fea8000e09d0c400e2020e3800241b1200004a1797a4001001b4a40030080fe63002484801a1421c80004039ff0001a08042b500058480060800329352550801c367cc800244578f0005608002a108002f50161d5000aa68ab000e40462d80006169df4006e,
  0x807b71000ef4806601f5a8013e48c864004e2e45500576080033d25a4e4803e080496d01af68800a077a9c00140807dbf0016e4802a08018b9000f688024029dd0002808000ef1212c0804a877b640024020804002a0803707076930801e080619100097480300ba40c000c0841c41000064805808000e3c6db3c801a01f048001e08017bf00acdc805808008f9182454803e08006650192b081fc04432801407d3128001008035c3060948800c08000df0d4b20806829d9d0001e082a011000c0480240222f4001c081205f001a4c80fc08004eb0d63bc804a08008410022a8804e01c4a4002820b3ec007492abd400780e2ba4004c08001c903e60480060800b65131be0806e08380d700058c807608007090b1b2880cc08086ef00030088223948cc001a117268001e0cd9c400040800277105cb4802c90535c0046143e20005a117dd40014,
  0x800ec34cccac818c0810f190004b481547f3164022a08005d1009800802e082abe90000cc80500810979003c1c804e080214f002bb8805a080130d00220c80d0080052f021e1c8242080c205009d108130080d4a5001050807e080082300239480020348500046d154ac002a08de700078080013d0800209010aa1002428ebb8009208035bd006cdc80d21aef90001208227c900061c803c081cd99000d3c802808012cd0052ec8032d4ce00002408006b9007c788022b21f7c002608509350001b880460a341c07160801ad70185f0800409b29800140593c0000c0a6108000c080f70f000350800c0880c3300003880ae08043e10008cc80900803469000afc8046080074b4112d0811ac0fcb400126347880042080f06b00069c80b006afe400180d39f4000c01a02c00dc0800a1f003354801208001f3031f50800e0800293005f44802e080a1fb0018a8800e0e7a84004226b0580022,
  0x800a390154b080240800aed003c188020042748004e080015d080070900b4d5003c08015cd0175f4803c080e84b000314801802742402da080044f24c378808a083b3c50001a481ce28c308010e0e49fc003808033eb000a1c806a0801459000d688014080585d008b4080060800359080044301133d0022234e1000620db5e4004803687400360800a8b0911f0801608a09f700003c801e039648003c08005e700717080f00811eed0000f082d20bfec400063899c00018085778100007080300e8a30000a26459402346b147400ce072358008e570e4c00060800071080014b08e0b100380802f09014480805412c278027a080024b014a6c81880800c771f82148010080068506165c803208f954500005080ea8d40e4003c0805bf3001304803a0587700006853c74002a0800f4358971080440f7cb8007008a46cf0000788002080819b000464806a1055700066086e6b70000b48008,
  0x183bd4001e08000df1df3f8801208307670000a480660800955017098803635e1540024063c2c001208493af0001108070080363b00195080140801d75000b6880183848180054360a7000667ac2cc0016080015d038ef8802608237830000dc801641df0000500856beb0002e08012043814003603eab0009019b7d00096080026546649c814a05c890025244477c001004218c001a0801471003c088028080021d00916880140800abd0ebb80800a172134002408000e3080040901476d002a146fd0005c08002a10080688042080003b06ea6480460803a1f016878812e0806401025a148166080ca73000960801208002a5c661a480860800b7b0017b080c654aa9c001c0807faf001b8481643a246c00d80800f6700f1cc8352552990001808014211dcfa0802c55cdd80018080a49b0002d8800c085300007c069fa80006069bac001808683230000cc80ae,
  0x21988002402212000600806f790006a080461afb2c001a0801ec7030b60801c04d35800060817f35000b64800e024bc00046195a2c0002080a10b0005f08048294c2000947d50c8005a0816efd001e3c8044554194001808004d5036e9c82680855f39000054842e08135f500016082c83e89b0007808184e70005a0804aa0c6dc000a2156e800240800443c80af0805c0d6c58000a6032340008080675b000794801e32f7f8001808034370007d880040804e8b0003608006027bac0038818cec00cc635e040012086370300015880422c47fc002e080505300190880540462600066080055716452c839008046b1000da48192744750010e08021c7016f5c80324805f0000a080119b082a4c819e09e28000ae0835ce70004bc801a080071f00391080600801bd900601080100804963012cf08032080115f0079cc801208003e5005008811a,
  0x8040f9004870800408009d9009ac88078080002b070428800c08004bd00546080080804a230030d0802e01a8d4000e080621d0011d8800a314d24002a08161690000f082420d2704025e50a8b0018c9323f8005e080046915708c8012083dbef0001088006041ed4000202a328004808001fd00aec8832a08002d703283c80d808148550020cc806a080277f03a38080240803577015018801878f408001a98ab84005408d92f500001c801eda66b00010080745d000870803e081a05f0000bc802a0800b93011900802e080d97900819c802a080012508003f500c631003c080091d004188801408167110001308010153270006004f9500024bb4bf800d4080094f023da0803c080063d33eb5883be08000e90380f481b6269e8000f2dc805c02b207352800700802a5f0005e8804208003b3066ec48096046b78001a080015d4e82f4800a08050a102fbe0804a0565ac005e08002950257d08014,
  0x4234e0003c080002908000673450d90002080016f01282c801e01e488001c1f4f70000c03fb88002a080076100269480300800119027f248014288ebc00f40800683002e5c8008025d4400060bfca800340800293191310802c080021d080038b007889002e13a31c006e033b800142080012524aa3482220808f59000fd88212b069b4015a0800a63014ee080f0220e0000fe08017a52a385480060820851000218800441bdd0003c0ce44800fc12408000d40fcb180046059bbc0008822364001e084d0000760802627006d8c800e779678000a084096900024c80200c42e31000004801802c5840064286b9c0036594540006216d35c01260804253010b50822c02dd98002008072c70029c8800a0802fa503312c80122c73600026084fad10001fc80180800c2f007dfc802a01e8f0001810fa60033409dcfad0000188164,
  0x804955004134802008002a500dbc4804083d74400420800a99026070801808007130096c080380f05f0000a0800515028104802cce0fec03f608155b1000298800608339610006c48028024f9c001a080044301fa1880b808028bb000b28816408017d50bfdb0817e0803ae10004d481e22bb2f000180bac4000160e4e9400080801ad716138480520243600066080037700a13480240a9e41100000c802a080462503d158803c080035580ca00809875c430002e278c34001808023290057fc80140800d8100aedc801c08002a1611b7480500bd524002a0389300114022978038408067df0032c0800a0af6bc002c3522ac00be0800dab5f182880322bf4d4002a16cee000280ae870006002d690013465931802a408000bf08000df2651a1005608006cd10acfc801e08014d513a4e8803433e3d0001a086c31700007c8010080038f188b4480061f12b000a8,
  0x80033d1abed8809e0804c010009148154085ed93000144803008006530bb65c8012080251900ed9080060805bf100033c806c084870900018c80128c11f80078080085f7f5738812c080187d0009608176081be8f0004ac802e0800017080006b85e19900200808c6f007e5880460883be50000cc80020f3058011e080144d17d32480080c703a50000048016080268303a890805c081e9d7000ce880e40803a2b0718908514491e98000c09b1f0001a0827c0d00010c8022386688002644db6c006c08247a9000f94804606b08800a40800b2d04e56080121242c4001e08003ad098800802208c85fd000084805a12d6380024080295d0369c0804e33260400560807e9d00cb3880a011aa68008c089ea2b0000208172d4fb4400bc087cf0d000074813601aef8018208001b700a81c837e12d6e8001c080add10001e0802a54e5ec000219e848003a3f7e6c008c9395fc001003089400b4,
  0x809f4300134c804008003b900531c808c2be17c003c08aa46d00001c8004081663f000f84801a380020002808000a30403b080c202b5a4003603fbe0000605d3bc01600802e39001824805a0800685003660802c37dc0803ba08015410e9fcc819203f11003600808d710001f08018083c08b0002008028080006d022b30801808012c1001c8080120800119106cec803002c8d4003611c190000c3a0b18006e080137b0051ec80d227a5c800c408000671853d0801801b0c0000625cbb4001e08030e50a0488804e080341b0348cc804a5070880012081b089000d84801c02106c00063db420007833675000060b9ab4001e01e8e8000c8f3550000c08867b9000048800e080ee0f000994806a2d0fd8002c19a1b000fc080446f004808812c08002690123e0822e08e2dc000465418c008445b994001408009a9014f4480fa,
  0x8218ab00038480f20807be9000a6082920817f0900038480800fe714001608000e35480d080500813aed001270825804574000d6080380b00096c801a080359b01a360803609bcb2f00001c801e0290480046080002f080035b0e1f0d00a4193274002271a5a00042080059301d8d480960800355307dd0800608016e50a84a4802608013d52f49b8801eb2f16c0084a5731c00400716340048026a0c001247dae0003c0807dbf00751880ce080032b00e2348028869544012647b050051005e4d000cc09c8395000018804a08007bb002654801c08033cb001af4803e088c8cd000110806601d5e400040a55ec300000c801413b97c009a082a3530000c080f608004a900330c80140815ea7000e5c8096080018502d4008060056b400006080017f599264802a04792000340800175022098800e025cb40054669e2c00120800c6d003bb080040c6a6800b4080543702af60801a,
  0x8d3a8900001c802e080026506afe0800e08013bb021364803608000d31b8d588072397834004675b5c800960800aab00e01c80020800d03043ce880180a81599000008807829927800340802e57038a90800808005653681e0800a08eee4003208007d303deb8801eb4f64400400d6cd403bc08071cb0007c481fe11d80800460800443064e3c801a08018f508d32880965d8b540028080954b0002648072080bef9002028803607226400060928e000180800133587490806603a61400548d6dd4004208000b50b3478c01e0ef46c00607542840048040c44008c173f8c006a081b4a3001140803c080045508005d5004cc9007408003a90049a080220a8d36500000c8050069a1c00160800371006270806c08005f30113588020172078008a0803bd700473c804803684400040ea474002c01e9bc000aaad060006e03266c0196082376b0000a881aa,
  0x80152500123c80120800b9b0255d88044080004f03f7a08066037b440070080009719fd1c82e808012b31b2d0c8002080302904eca08028080d7b3001770802a07f8e4012008004c718fdbc803608010a3004f50818208015c1005adc83360ef260004619f38c006e080004308002f50570e90060080150b03c7b8802e082fbc000e2593c0002a08052c3011e04803002e51c009a3a30c80006196e0c0014080e279004a8c80160801b9d073c0880200803d75000ae88042080071f02ed44802e043608002c0aa980000a13604400180802f81013d3480bc4a494400040802659000b1c802408532c009e0801b25187258814e32a114006c0800e7d1dba648656080095f00f2c8800608109c90019fc8054080ec7b0002b48016080616f000768800608235f900102c8012104e08001408002cf2c43a0802a080027702056c804e7c93f00018043c40002e082825b0001bc804a080038b033050820a,
  0x804025003d108010092db4f000030825808000df08000e91d1ea1002c12578800061325d40048293704009017a58c00100800da3102084801e08005bf2e10d080660800679014b4480b40802395015bf480020800713001fe88006080ac9d001aa48046080100f00492080140f5fc800180801fd3002c7880220826dc100009c8002080067f1c570080ae362c9c0006180000b08000258cf5290096080595d00445c802808001f304a4fc800e061c000004060a98002cce062000106be380009208210b900007c80588deacc026a0821b4b00007881d608fa777000014805a089680b000028801e059b64001c295f7400687578ac04602d54840002080015d080022d09b571008808007ed03b2e0801808011a50037b080060800223007044804a87601000640800a990024d8801a01d72c00182165540046100003d95bba880680800199019b2880542d57a0005a0804339000f5c804e0803901000eb08022,
  0xbb8b400360e2848000e29314c00409434f4021c080353b000594806e3ca58800244d48c0012408001070becf8845e08d5afd00003480100848aa90004148062080023b00bb28802a0ea7840030082416300022c8006af3bf8001608037f705cc4c80801ffc04004c2398d40006080107900430880323aaf8400160a4c880002049d24009a08001df01c38080500800257635960800a080028300f1148006024840001e084f85b000054803c0800281033654820621530001b00ab1a0000a0e9064004e086c3d3000210806608000ef04a97c803041b9d400020800047080026b393c41004c080010d507558802608211a50000a480d608011052bf2908030080002f153ab0800e08011c3048ebc80240800a810189d4821a03841804b20e063c0082192f3000140800757040808802a0801d7d002c6c804269239000041c1b980020696bd8006c,
  0xd003e000020800959001c7c801e080298f0014e080060801271003754803c082eeef00005c80960240b0004c029268000e06b5340042080b1bf000268805808028d50581b882fa08002ab06986480e0674624001e80eb68007c125ee0001208004d504d9f4803c080035b4fc64480481237440020080b38700079c806408011d700a25481040ba13a70000048028acd97c0176717c6801d20a6d040036080078d0e73a8801808287fb00031880440801eef0915a0801e05887c004e02d18800660801dc501048c800a08001df0800305024a69003e102af4008a081cb19000fc880dc08051b900c120802a08256c05be0680d00020081a80d0002b0804c9a12f8000e0b5e4c005e2c3be0001a0801feb0d66ac80120e57480006080465d0003f4802408001d30800257008b3d0064020bec003802b174000c08003f10160f480ac08010bb0098dc800808177b3000784810c,
  0x5a91800860801229000f1c801208025f90007a88052082161d00009c804808009a90021cc804a08004c10051208046085f2370000cc803e70b818001c0813157001f2080240800ab5001f98824c0801025103c80835ca991a800300800e950ab74880040801d99001e60800edafd64002a0340d000300828747000470804008036350006f08024077a4800f2081c055000104801e08031a900c2d8802a6af3e40114088b5350000a48028080024100858c806013d0ac000e080bab5000b008036080019901975c8024084522f0004f480d818131c0118034a3400500800abd3ea704806c080152500429480522e67700018c7a0a0002a0801a7d0f038482c63b61400124053ce800c6080029305f604800c0800503196584804808141550001d481580a403c000a08407c50003008002c2c2fc002a080a42100dbb8801c131cd000b4ddbff8019a080060d00eefc81c208003b30b30b08118,
  0x1bbdc006e4f0bf800d80800cc703cc2880b21e8f4c02a0080383500eae485580a2ffc008a0803c1f012de080121560540050100003b08000c50a1f6d00100802467027924801e081f4dd0000c0802c08068030014a8802e0800c07087a2c8038082cfc300026c804e0803401060500800608a892300003480180239a400540211dc006c027e84008a0802af100a090811ac681940028080051127e82c800c095c2bd00000c801204c95000a408035c302b67880ae7d1cec01180ad634000e080036d044680806020f8c0001833e09000169f0d14004208005ad64a82080a20807f6100690c802a080abc1003c1880aa0c4215700000485fa080210d0aa8008004088fd97000048801808000ef02aca880122d792c002a27cab000620373fc00b408093c700079481ae02311800c0080e257000c48805608004690085dc801e08001a3009e60800405cb68001e1c2b640042,
  0x5216d0000e0808fb30033ac80520b31f0007801a7c000080526100006023dec00100817f830001a48002056c00002a0846dab00013c8012080006108005d503de5900280805fd50020e8808408002650614108012080ec5100024c803008001d30438b4802a02b518007808004cf003d088030080100303c708802a0914c55000024805a0800bcf045300801249e15c013808007d304361480060808509004320801e080477d009b34802a0801357142cb0813408009c701080880180807ed300e758800a0800209129fb480f201ba40033c080642b00ce3882da080fc9500024c802a0802531002f40806208004ff0041bc80121e9c6800400d1568004a08004934e7e1c8046186d0800180c7398001a080333500f454804c080039701a37c801808000c10227dc808c0fe0e400be0810d63000a9880320832647000134801013ed8c005008007c90059fc802208009eb736230801824e22000020806e3b000e0c8004,
  0x800b514fdc80804008003d1023d0080ec080014b0135b8801001ee5800da04067c003a08000073ece208026091ab5900002c805a49b9a0002e0800133026c34800e3405c8000c083bd0030008013ff0010f0809a08e667100002480260800c5f0176b0805801fb6000365959ec00b608114a7001ca88058080a11b0006788186080076d518d3c81ac052f94000408002dd0800617005ed5011402f97c003e1c2bc8006c08017e126e490800c0acaa190000088016080094906e7b4804e94f770000c04717800783cfb58002605137c0198227b6c01082b5a640306090a2c90000108010080224b0081308086032fd4005e86db2800240802273047700801e1b2514002a0800e8f230eb08036661c5c00364eb478002a08031430006cc806e0800337022cb88390080abc5001318800a24b574000c08020290078fc80300800dbd00153c801e0802abb005b808048,
  0x9f85b100001880260811aef0014fc804e080004908000bf057941006408003c70949088068080460900240880400814b010003788020080035502cb28804e14584400220800af30fb3b8803c080008b08001610b89b1004208011390106a480ba026568004e8fafcc008a080485500bdd8804e08002c500defc8014770da4009a086eac50000908038080452b00110080100d03200014092e4803c007a608002808030290088c8806208010fd13aa8c802e0800977002778800e08022630066ac801603b2800056092c5c002208002a500d95080260771a40076191388032c080079f063d008096689f8c00c40818ccd000bc48018080c70d0019a480aa08657a3000188800602a7f400160801b7304f290805a08021c701dfc48032080078d066788801c08008db7d52c081500809809003c608054217b48002a080001d1ae8fc804802a894000864715c019008033c100137482a23e5de0004008004b1004c208050,
  0x800871049eb4802a0800209075af8806c021e4000020bee7400de080004908000c504dd81001604e84c00d2081f5e900033080420837c1f000384806c0800fef005124810401c45400960800b1b091d60800603a3dc0012a1959000284dd66000200800c9d08e8208010080013308003b3028141000c0800cb3036cd8800ca538d000540810aff00094880360800b5d53526c801e0805111001ec082100800c5b11076081a64659940070080a3af002ba4841a080003b33bdc0809c025d2801383802f800300842841000258804e0df0ec00360800185261390802608001f7075ae480302cf084002e07b1c8002c7455b000360f148400061578e80024022b70001808002a5007d6080160b1e7c002c606fac0018080bc2300028c827c082501500011c809c62d554002214f4a8020c02492002b60898cad00002481820801d7d032c5080ac08194570004388018,
  0x80335f000514802208084f1007c98800808613270000f8801c56e9b000620885b9d00004480820c7ba80020080fe8f000118800433b640000e080351705029c807208004fd012c40800a0800c3100144c804e08114350004b0805c03d0d8004c1913400156080040905562c808008000a30ca6c4804201e290005a0800053080025903a565001802dac400b887bb5c01ec08009a3005bbc81160800e1705bad8801e5456a4004208039790009588064080a03f0065d08038080026508003ad00854101bc3fdd9801bc0801669011830812001ba300046089170500003c8018080156709677480360804a5d0009a88054080836f0147c080780b529000080815af30008c08018080044936365080880800e3501ba8080360824c3d0000e480247811940012416b38007208612401fa1aa7100414021358004c08000490379508092080007102026c801e08400e10000708012038fec000a0800167078a088006,
  0x180238000a1c9b3c00186479ac00087546e40046605298002a0800d1f1fb18c8030025a94000c42db2400080ae86c00d61fc9200012080358d000e7c800c08001a50208a4804e08032f30009488048100002b08000610baa99003c080025f0b3f408030083bff900012080324cc02400f00803f790067b48172081a5f700022881d4030750002c8bed7804d8094c3800c2080004703deac80780808c170050cc807004c194000c0804555001ee4807e0a8060006808005fb0032b08010084594f000090803c04c1b8000e2864bc0046aba5f000566fba34001e08276f10001e88066080577d00058c801e081251d000320807208081af00970c80361707b00186115a2c000408002c52e89e480c608014b100c210804e0aa08f300000c84b608000bf080033701b7f901aa0820bcd0007bc80360870c85000048806208021dd0714dc804e080068301443880901407b80006,
  0x801b7f0014dc802c0800751143a94800638a42800a20800af3093b4480b48b687400a808c63eb0000148082080006150b3388104080169f0033408226080289f0384b48332080302300a1308018101aa000102d95400006030f6c00780380dc001e08002f504e5b880aeccab9c000c08018a701d40c802c02c10400222f107800e60429bc004004d694003e9d24d000062000e400d6086d54f000048801a023a1400227f4e8000240249780014916a9000580b83e00036080c919001254802409c582900000c81b208008ef006b9880fc0a1a7000ae0800a9720c2e4800c0800f5935adcc809a08002a1035028809601aa2400ce3f39a003ba083174700046c82400277cc00340800935038c048002d23c8000220a11cc000608031c30005708062082068f001154800a0800e5d0def48806e0801ef700892480960804bb302f2d08024,
  0x801bd900e9b88008484d080078080060d10fc88803a08058d5000e4c802a17f1f00048089d3790000c0804208001850a94ac8140286edc023e08016c329b8c080b02dc620008a08361d900034480783c842c0028080277703bb5c80500248fc0028312dbc0048159a14003208007791f8268801808003fb018398801e046acc006408001cf0cf99c8042070ad0000e083178f0000948004080037719d9f480560800a5779f0a080462d8c1c017002e1fc002e9674280218080c9af00081880d631202400ea0801ca3010488817c080da23006670800a08000a7080040f055aad0030d242cc00aa0f0c580082080033d00c0e481ce608898006c74d6f0004e0444fc005003f61c0042072050000a01c6a4009608055b7000d50800e083063100007c80600801d7b00901c80420800df30021708112032d6c000e78b890001e080336703f20c8034,
  0x51072800460807f430044dc8044be0e2c003c0898a8300001c8034099f2400080a91840010042d8c001a3e2fd0004c0800061080017505c419004a080260b0063a4801c02b20c00060641a000240cafc800380421a8002a080010d6938fc802a7f0d80008a080c8950047b480064305a0000c0801aff02b598800c081cf85000770802a08002931bf6ec80b20804289003978805c08004d5010fc0824c08099530017a8865ab270ec00169f4ea8000e0807a4b00190c802e08024670011d0803240cb94001211ed480052080baaf0001a4801208009c701cc80801a09f1ac0018080046300398c802e0817ae90006c0805603361c00460803b1b00f528805a0800c110da55c8012080a0bd005d308006080083f04b1148044080286100074c800a0800053080082703085900300804b490007088084a025a00048149d90009c9754c802f60ddd0400280806f0d0011c48042,
  0x800199023e8c801edc2138002c01bfe0005a1038040016409c8000260803fdd0005cc801e08001b1d1892880280814c65002fe88066095dbef00000c8026137870004c0801639004ae8802408001750800679010291000e0800061080051707b1f5004c08000bf01d2148036596130001808041330085e08042086bb190001bc803e0e1fa000a80802fdb017c908048044980000a0801c9902360480540520d4001e08001070114a8807812fe8800c608011ef00278481b60801e3d0100e08414081eaf300040880061e1e3c021608002e710df408060afa28000200805b3d0004c0803008002bd0402e08076080134504a694805c9284d4000c01bdfc00420eb2e000d2051604000c0801f67005b7c80780484cc005208004e15e72b0800808003fd030d408018081c6db000d9080129af444000a052cf8001438b57000123b608c00640800611a8b75480088720d40006,
  0x597c74004e8e15880046080176301f9a480300802c3503b22c800e02263000d26359a4002e08004bd08008db003931002608021af0026548016100000b08000895759b90018080b999003888806803e4e804f06a2078034408015c102c5f0805208000bf080026b017afd002601c280001e0802195003b5c8060060334004c080006705c5bc8002133298002808004ff004ff8801208030ef01f02c800e080033700707880240910f0001e0805083026d2c802801af7c003c0251ac001401ab94002a321550001608011a1124d1c801e0800c890022088044080082338f4e0802a080024b0f5c54809a08002ef07e22880840a45b0000e180ee40006153bc8000a08028f7008304800c0800503080059f00312d00140806c73007bc480d20800de70031f0804e080bacb001bbc80cc08005952195548006080303700e83081e0431a7006ea084acb70003ac8022083221b0000488036081e3ad00045c802a0805f6501aec88012,
  0x8177df000d1c80120896e000ac0db4380008d78c880024053a10003c08027530009e880240809929006fd08018924680005201ffa4009e833ae0015408036cd01a6b881b008006f105287882060201a400c007e9140102515558025e1ae97c001e29515000240b9fc800ee08003ad088a1c803608012bf023880800c080481d041dd88036080021d0f1f8c8002080febd000f28800415123000080800b6500ac60801e04369c002a11d6b0008808003df041dc0807208010c1001164802c081854d0013e48046acc51800601bb8080054080b3930033308098080207d03c3208004492fd8009c080000d1a2f208044080bed90001e880ac080285d0099c08282080017f013a64853c0b981c003c08007bb036784802a14fe18001c080a1350006c0805a039e9400b008000c5037ef480520804f2500601880022aac6c0024245c2c0024,
  0x8013670019b0801e6fb7cc0032080112701963080d60813fff000804800e0801b2300b708801008000c5316e18809208003b9213514800a11df900116080136d024ee4808e08031430005888042080048b08006a10070bd0294080042d01917c800808036d10008e480060807dbf018d608094080b951006348829a08000ad06948c82d208125a10038e0801802abf0006410b2b8000e5ab254001ecb7cb00064080085105ef0880560803b81002a2c8006080004908006b9038db100302869d0012408003f16e16a88050080011b00d138801e08016ed1a93fc806408000a3080013704ea5d001208001cd0124e08060a1a960000e08024430315148042076400003a080273502b4ac802008519fb0000948064097c773000024830808001e70754f4835e080038f025bd8803c2cdcc002000800b2d6aba408010080076103eb20810e6e8764002c8580940010080089b0371048012080baa1001a288006080061122b4148008080227f0006d4804c080d1bd0002ac8038,
  0x8000971839008006080050900e66483b40800d5500c93c80f008010c93b01e48036080016f9edb408048080602f0057f0806e02ae5c003602fb880160080009508001fd07744900b633c5e400fcbbffb40022066f00012812c110004c08038c90008e88002dc57340070080010d0800445042a15000e03467800220b0b1400124ad030005c03c2c8001608391b7000264800e06af7000540802cb7085468800c0809ac7001e7080900801c81163d30801e02b01c00ba08f330700002085103a84000126080107b00300480dc080800b00054c80300800e5900248480b4b680bc001208005fb0757b08096080014b00fe4c80027b6e60002a090fead000044806a047a180002713a8c0016080017500d998803c0917cbb000030800e0802fe708b78480900cd46c00ac08007510253d480320b0d680004081450000e08008dd0564d4807841ad64000a080085900489080c0,
  0x8039a1011670804808005279561008062080061700fc1c805a084d780058080f65b000a38804204f014001a08096350006e08120b051e001aa04cf6c001cd74a44003802edbc000a080975d007f5080847b33d8016a0803d1b00839c807008084a900435c80920a3d900168080016f0800175041aa1007008053f3001140803e04d02401020712c0002a08011f5026b84813e081171d00031080ee2275a4002a0dc2c00006083d9a300033c804221a29000960800ffb00c8f48072085ce1f0002a0802a0800bdd069ec481c4080a6f70007ac800a28cb9000965772e40020305f8c00ae13056804c656ed34003e082088d00112080649ce8f8001e0817ec30025ec8012184cc8004a0ba37c00187747e400180820b69000554806c080018d3b0d1c8094086d4d700009c80ce393e68000a0814831000624800808321490004cc80123a05200130,
  0x8005f30153d8805c03190000ac080008b1c81988054080001d0800071470701003c3593b800200800a39016eb88292080008b032f94800e0801877006c38800608067130003f4801e0801a69000bc0803608024c500d9dc800c0800a93038e1c801004b654000e022000007c08020a1049de880f0116b9800c00624a8022a08002f9062cec828808008db461b0c80303bfa4c00160884c310000d880508ed548002a02f0ec001c081861f001e0c803036db8400360865a4d000240801801a3d00024080007f0394c8800e02a40c0046020fa0000c0801c45000d9880900819780080080472f01b48880600816055000dd88048374df80028274ea8013e1ca844010a0807321001118818a416e7403ec080089f03fd848064bc50140032170da000160800455006b4c801a081e83f0015408030080594d014c60800c080178d00a348800411d9c000d208025cd0417fc8006,
  0x8078a1001e8c804e097e40002443970800a61e6edc00080800ae51c9f7c8066054a1000a803950000f00800c61002aa0800a351edc00780809463004e24800608000c5128430803204e22c031e0886f0004c08013d9000eb880020800199080052f02308d0072b3b130006a0800e3b0d2564801e7270e0000808000e50936d0803c0800b657067188016025314000c02eadc00b422c1c402d608016970207008144076938000c0800175162720803c095a9e5000018800809fe8f3000008801205d12402160828df5000148806c0800aa9004730809c08b27150000388052080008901aa548108523f2c009c3d22dc00206ea9bc0012da54080028028578000802fd3800220800dfd00267c802408001c101f9ec804a038fa8002a08051cb03614c805e2f70a80164a262b0012c3261c801d208026810056f4809e080ca9d0002488070,
  0x8000fb01cc8c800e080008b08002771577c100106752a0002614deec00f0091ae3900004480c4081345d001bfc84a6984da001a2081c7e300048c806e08009d9019d00806608183070001b48010c0acec000813e11c00f0027d9c002e082ea8002408002a104b780802a080028702f25c8026098260001c084b0b50001088002080026501156c80120530800096083995f0000948052109d70002a06224400420801faf00196880fc0850f1b0001e08158080011503b6b0800408013ff006ca8805408103bb00018080c008001331d4900810207ebdc046802673c00300801feb000b94808c08004431d4f4c80060801d9f09ce6880060c8dac000a0800259028668805041444800160731dc00b60335f000182274e00090087a8f1000100801e209564002808018c70049ec80d80800abd00588c803c080029511a354803e080013312f110812c080107b001978810c08004a300e4608002,
  0x8000a7050780801e24719c00e40802d610022fc800a0801bd7011b38803e09f9855000014801602bec0000275ad0c0006080017f00f7d0804026b170000606fc0c014a1518f0002a08003f100c87c806608012b9006d508008029aa001ec08f9e71000038801e080af99005a44804e8bbf1000d802570000f0081c14b0015a080d8b69ad00022080281b02468480180252cc00300801727107c64806c20a7a4010e08002cf0bf2f880b60856e330000648426349550001c080025f01df88803c08001fd00f3c08008080020b131f3080340806901005a78802a02d72c007e0800e21017ad880380800e2f001258801c080017b187fb0804808001f337c74080061287fc000c435c0c0128080265304e79480420800ce5014318805808019cf000918801e01af3400bc080047f75dbf48028081a7f50000b480a875f0cc00e00803c17000814807602a828000807f8080016,
  0x815ea70003a880a8035d4801a6b376c4006a05e8a8009e082abff00094480f6080013900cd108330080f60d00055080526ecebc004208030c7014508802a0800043051b1c80ae0801e950204d88080080a52b002fd8811e059f6400b63204b000c008002c50c30d0800a4fb4440026107ed0002835d720004e70145400b0087d1610000f48064080b62f0059948012040488001e08a305d00008480142d0a2400580803533004614807a01ad50000c1e47380042080460901deac802a0290c000120800a990172b480d6081ab010003f081f8080f731001f80813210fb240252108be80168080017f08002c50340c900c0788e08002a0800ffd0011dc806203b51000ca0805da3006864807408534d3000124802401e664003008231a300126480a808041f900049c804e054e000028080008908002650ebc510066080cc9b003e1c800e080111503b69880125510240012,
  0xee8380010044dd8000ca7b6b00020623a50002808019a30bdd208386080688700362c804609ea29100001880320800a8504da6480420801c9901cde08034022728000c0800d2b007e608044080410b03adf880609c8908002aa7df1400c60443f80216110e4c024c3d895c008a01da20001008006fb4f11c0801e081c8c100008480960801541059568800821d7c800100599880036034c2c004808018d71ae0ec8036224940004808291370002d0801408c4d7100002880540ee3a0000608000c10151e48022080161b0207308008cede00008e08014b71a37fc80ba0801d95022830826408010f30bc02880d4022900000a080011b080028100e0dd001408017f300bbdc80541a107400e208013ed0014e8817a2a09fc005035d21400340829e8500017480a40802dd30495c4800a08fd0000240806997000978802c080016f024da0800670ae340046,
  0x8007c3d9b4d0800c0809fdf000268801e05d68c0060080033500923c80040254c4000208025d9050650806a08032090008348036082c50000e0803be1000ac4806a08000ef072480806c033ca80024aafb200078040050005c080002b08001d30c7179000c08155fb0030e0801e088204002a08005cf00403080f608072ef0063ec816c4cc7f4023a0bad08004ad49f1400d208005093605e08022081ba190001448006032c1000507e9b50005a26512c00ae08d837700002080300802d430062c081c26c848c0036856f30002297de2c001e08008050b64f08024027f78000608010fd001a04801208508a30000d8802c2b7b0000300800ddb010d6080647b0c7800aa08005d1025c4c803c08053f303145c80363c062000b408e26cf00003882020b8ee401ce2af198013e0338640024080024100a11c80c80800dc700e83c8028082662f0001748026,
  0x813d8d0001e080e0080094f00946080a608012c10a82dc800e0800f6b011c68802e080005308000a30c73bd001826292c001e080009d09dfb0800801e2e0006a080521300039c803e085283500005080043b44c80012086c1c006e0800e2104664882b0080a2d7000348814008285350003e88234080319100ecc080dc0892e750000488072036c6c000614d3d80032080b9890063dc800a03cae0000e080ada5000cc4805e0806a69000ee8803208075a700e054807e701768002208096cb00fa44806c0810f03000c6c801808018d113427480c2082a47f000088815608017a500206c803a0800527003d98806e081eb1500050c801012a464000808019fd155b8480068b37e00010080f69b000840805415aa580020035b880040080109124b3e88006041b2c01220808153000b1881fe0800c73063254801c022f8c002a080010f061f80826a029d0c021608017f5002b808288080a6bb002850800802b5e00048,
  0x32ee68003a080067f00e0c4802a08003d7027210806c0b173800320237bc00180800abd008f2c800a08161b3000450805608043f900355c8028041fdc00aa08004fd02a80080540792b8022e03ddb4023a64cda801aa080298300155c802811bddc001808034bb00519c807808e77c007a0801723009430800a94d37c0006080118d0fd4d0803c080ab8900115880f0080025718445880fc08001910521a0804e080049319f26c812c8e94dc0014119cd4005a085ebd3000050801e100006d15f25c802808007ed07b0fc800ca1e6740020041f44002246af5800680804723045ce8800c08042d303f38080580626d002780800097083660847a9ca5f4003a081e3350010f8802408000710800089085f5100c20499fc0052ba7098001e0853e5700012c801401b65c008a074ff0000408007c90773e8805a0802d89001cbc8056051718005e08035710065c480c6,
  0x802033001ea883980800fd91249e880220800b03008844803e08000e3474d888028080007f0664c88006bffe8c00260803b21057c70805201a70c008c09ab56d000014804808711bb000034802a04429000ee080156b011acc80560850287000188803c03fdd000480800bcb6fc700805a0825f1500006480d23e451800940813cc9000480802a050eec00ae080305500c9f08128080243d0b248080c0080430f004c00809408208b7001608802a56a174000208d284b000080802e0801e6d0e9dcc80540580ec00a8080876b004ecc8032080006b08000d30270990096a7630c0060083a4400242ac604005e090e0d100004881c42f7a1003465f21f40252b23da000320e66e40016063210000850828000ac081c14d000a98800e22e884000a08000f101810880420ad94c00501c0f9c0112080142f01845080243e4a3801b2082f55500016c801e08a7fef0000888018,
  0x821b4500135c809602cfb8001408084f1013ae0801008009e3114300807e082f7cb00006c804e080d84d001de881c856cce8005a083cd63000234802c5af13c002a084f35500003880888b7a1800080e45a800f608031c300064480a6d68c6000cc306ac80056080f0cb0009c480cccadd1c00820c93c0044c1cede8002812145800300840c790000d8804408001df009b50806608004cf08c07480060628d8007065f838003211c63c003608006bb8c8c88805402c2c00082023814007e566f40009008025b10146a0801808038cf03447080260801cc90009748168080044300427c80b8080032b0c5a2480301b53ac00980801aa700098c8022bd6bd00002080575f0021d48072130a68000a080bbc9000aa480c60a35780092080038b1b4e1c807c60339c024c08001b700b07c801e08009f766e0b8802c08005b3004cc08076080056500999c8006,
  0x80585d01b8d88030080539f0003e8806c10dd40000c0930e1f00002880281c7988004a082068d000134801e1ffee8006417b5c00018080002908000473c6691000208026f5002e04801c092a240036343f0800601b526800740819eeb00124080881914f00002097df4700001c80761002c000140804c0f0020a881204d1898012c01a3800354749488030c7a74c00016080038b0a40ac801208000e503f390805ad9b714003208dba8002a0818679001894807e08069bb0072b8801608001df1221cc80020232d8008208008410105fc800c0c37740012096574f000018800c08002090d3980800616155c003c2d648c0020042ebc00100800e6b005f0480fc03681c004e08008f507aec88014080222100d1e080e8026250001e0a710c004a080037300d940812008015d71eb500801048f7e0000c0800305010338801e77f22c000c,
  0x5fde8001c0839be70000908084080540d001428800c0805fc50279f0802617c384003a090d11f000030803c080521f038c588024081cc8100021080060800a7b35889c80b4080009702187c80140801fff001d7483960800095080025904dea904b6152af4002808009f70064bc802c0802737001a8480720802159005570800c2e17c8006a0fbb440084080cd49005a248066080b413000b708042091600f00003c800246b2c8000ad51b0c000608c95c900001880360804333000fcc8006080aea7001410802a23f49c00023ec48800581b75d80020678b38006c3d6c1000363f9194002e14c32800c0080169729d018801480f300004c09b876100001880380801849047b188028b66aa8009c0800373026430802a0800af1003654826c0809b6f002d34857a085d6b90001b080ea35e5fc000c40ae5c001e08005e70072d88014080003d0800047158601005a0852e230001cc8012668fa80018,
  0x81c45f0010ec81d6042b500424047d48001a08016b522b4e480462a8f58003608231c5000d14806608072430195f080962b3644000c59e26c001457d45c002413646c001802c92c0016080280d0103208050080011b08b90080280800059bbfdd081400860ff70001f0801c6a1bc8003c047880002a081b9fb0000fc80186fc60c00200f085c005a52d7f800301570b8007208019cf02a524803a08000830384f0801e08000e9080010f039b3500e0031d8401ae0803fcd013668817c26420003420940b401ce0800af102d820802aa70e3400c60c3a00005208009350d995c8024032b5c00320800427192c708040080015d08002dd035371007e0803833000fcc803e0829f5d000208800c08009f50102a08034080b33f00037880240a4790003662dce4000608037f1012b88802c0819a470003e080760800b51032f7c80d2522db0003e0e43640006,
  0x11867c0252a34a38004c080013d08001a301b3f1001e080003d08001371536b5004801fa4c0012080026902d78080180800b2d117cf080120800425009384800c39ae3c001808002a1017f7c800208047290173e0800c4fbf98001008029f3021c18802a080abd700362481080804f2500131480740800139223f948012114ea80016113ba4005408041f900df7480185a7b6c01620800083409590803e7a8724005e0802aeb01a6e881fa182584003097045400ac08099c70002f480620802e93000ce8801e24ca3c009c04a6e400640226bc001a172508009c08012733599e083cc0800679b355988016094a19d00000c800608019c71936b0800236ccc4003a31b70800180828bfd0002b8805608077ad009e0c806c08047cb0014cc801008044db005db4808a08001010800119021a5100741087480004081a98f0018008030080048b2518e080260808ef70001948096617c4800041057e00042,
  0x80024b0064f88044084d78900037081361e62ac017608001c10cc608809a31c0140038080074f02bbdc807c06dc7400e6080037140783080ae081399f0001948016342cd80024080009d080023909ff6100a80801e0100ae9080a4080031308003c700b439002a08335110001ac800a0802a4f019260802407ef18000e0c6974000aa5cb880012031d04002a0803a150003f0803c080206900772880620800edb00c8fc833608013ff1836b8815008000470e0d58807c03675000060803c5301b9cc805a080107b01a6d080120802a9d003eac800e07ce10003c0985e8000a080768b0043ec80301b5e2c004e0800949dddc788036080044300548483680808095004fcc80f6080158f052e4081c20d62a4000c052f4c001c080019101e56480023d09d80016c23d540018080008908004b102c37d000c0260ac00800805cc30006ec802802b404003c0800fd1014a8480420802327125b68817a0351840044,
  0x3614b8000c0800c6d0013b08002080a3f100083c800c0802ba900595c800a08030cb00eb8080083df2500034033648004242c1ec001485fe4400120800aa900ddd88016080008b080060d02259d002614d94000720c4f159000004809c67b47c05d6036028016825b7a800a808001eb02af588046080220f0895448030206ed4007e08026690055b080301fed50000648480c002408004c711e0d48038cbc974003a080051b179748804202e08c003808001f3039bd480340800883002cac81103b2dd4001c08005e70034148042080003b28f1a080200805a7f00d1608022124854001427f76c005e14e638002a08004810062ac834808000ef08001bb050605000208001a508002ab03751100420803cc7005d6480160800083c54ae0800e08002d7316ea4806c74e714013208012df0cc63880a008bf77300001881b8081a0e7000308806403f330005a09f050d00000c802a080022d5996888048,
  0x1601580024080047fc99540803e98af1c004608008058f2a2880140801fa5000910808e0bf63400604b92c4005628afa8010c081497b0017d08050c3de10001c080831b0057a8800e06d88c00360800779031bd080520273e40054158ab4003c0801b47158a5480e408100970006fc80fc0803a2700048c814608000835de3008166080793f00156c814c08009eb58640c800c084272b000044807002e1dc00d81ada7404320801bd700c3908042080dae7003da4800e09c3039000010801208077cf008864800608365d70005c08022082ba030000e480024a73e8003c080139d330b00802408092bf000758801c080085130828080a21339a4003005a2f4003206d988000410004810776d0800808000c10e2720808e08000e501374cc12c08000d3080013301eedd03629c6118001008005290037f880b008008f50ec10880582c93e801bc080058f006a8082d20800239aebeb480d60800f5311529080b4,
  0x829f930001dc804208875e30000288082032c1c001e080100f26fb38801208b6d4000608000b50469c880322f1f8c000a119a000024083bd2f0002588086034a9c01b40801aa722923c80e608016d30188f8805830c828000e08009a3001774802a08012b9120b78803a08005b3008964800c0800c770bccf480aa08071db00a3188018081c267000ff880d6bcab64014a39259801c40803749005d808028080061f003330807409775a10000288072080473500066481840814fad00066c80742aea8c002817ae340006083dbf1000138807808000c508001c101d0e9003808001af07dbb880640800d2b026610808617a71c017208006a102700081ee9b482c005aa33970000c57f2d8001c080088300eee0801408000d303f2f8800408001cf2f7750801401bd1800280fa278006208000b508004eb03a355028e08094690013a8848c080018d0257808024186ce8001808004c1682198800a04b3240036,
  0x308f400320ec540009a080007f21dd34803002d3cc003e29791000940800b2d004c98800608000fb12c62480320535180066086556100008c803003e91401da081c8610002788052080018500d4c48008854f9c0016080217d0060a8800e14b33403700800da31fd07c800e08003012e49c0807008154510008a08086080489b000b748016080a03300016882b408002830a55c080b208015bb00fbf4803c0802905025cec81580803f9100082c801802fca4000c0800065080015d067035005218bdd8002408036d103150080508418200048c76a50002808001150f6180807202483400120801d710db70880f809680e3000028803408005092a59a080627b6484000408000c5041ea4805603185801ba041fac027e082078002a08000c108002ab0ce00d002a4930f000280618c000061005cc000e0fe0a8000408057e500093083e0044cf000120c007fb0000048060,
  0x84d40d0000b4800208867800060810729002fa48028d74f54002c084761d00012482fa082e6e5000ad08060234b5000840800a9f004838817a0800c0700b64480943b8d7c009c158cdc001e08007bb5498e880b4030ab000301aa93000303642f001741d0ef8006c537e10002c0865fb900012880960fa34c009a0800acf0674e88006082956900009c805a09a9f800420388ec01ac1230dc02a00b1d6400c0c50114000a08076df001f08801a1366e4015ac09960005008010911d3200801e5a29d400463ea25800240800f0d0397b080a20d7c340080049cdc001c0dfe3c011c08012df002f148120083dffd0002bc8076080011ba752f0800c7981c800020805f47002ce4802408003fb00556c80345207c4002a080074505af3080ba1caf1c042808004a308e5f48156080119b2beb80801ca45ab80012,
  0x73ed8004e02604c00660800aab001680801e08001cf00927c800808026590022cc80c008017270910b4800ad31b200012080cde5000c9c8096082290008404bd9802e20694440014377804002a8823b80028080002f0800529056479000c3901e0003208001b708005ad00ade500060800ec30025f080360e4c040028025644012808c7b4300001c800a04ccb000200c431000280801f0100618080120800b23009e64801e13b420005a0802b3100156c816208000a30cc6188344760a60007e0796cc0046081edeb000c48803808015d722a218803003d8c800360f0c140070423354017c0800d7900352c81da08141410034f080840b7cc800280820c8000c080d483000120808a080069d0a602c80266ff800009a14664c00240a2f84001a6efab000400800db7064e90803c1812d8001a08156c70023ec80b427cbcc0010,
  0x803d9702287c801202431000160800f59003e3480441b574c0016527c7000622441cc002208a1ff500001880ce9fbb54004606bee00066a12d1c0192080150b003e708008081d3db0008e080580bf310003008246a100009080aa23d20c01ec388cf4003cade6fc00484ff274010e29044000e8080083f0053d0828408024170fd8e8805e080006b08003f104359d00240286bc0042080003d080004724b2210012080009d01bd44801208002b327a8a8808a11fd6c00560800c2f00d3a880780d014802ec045f3000d808024d907f6e080786c6ed0001a080067f0790ac804008179fb000dec803e021ac0000c08006a31f0858802a08123710006748012090febb000010803008000b50914b0804608001f308002f9010d4d007215f2a0004e08009d90446948038090237f000034821c0dbf5c0072aa03f802b208029e90d6454806a080122b015000800608002a5015bf48006,
  0x8045530067d48014695f8c000a37084800440801ead035e60807e288f04004e1853c80006b411cc009a945648003c100d7000d408002bd850e2880240800095031a608022080260b042a8c8056085e57d000050803a5f816400060801633024210869e23cccc00ca080f40d0005a080360817cb300069c806c047de400d4090cec500001c800608001151a6698801c081d1c5000210801a949f54004c5607840026c290d80054080df870003b080060803637043d9c80e810c9bc008608001510132e8805a74a8a4001c0ff1bc000c0800d210278ac80300800061027cb4801403af1c001608000d314ecb08014024758005e0807d8d00420c801408011c52985bc818a0801b0504bf3081ce9256a403b40641c4014c0800b1b0082f4803608001af070f4880067c14bc002ed230c000440a8f58000c0800067265160802a470984003c,
  0x8007bb01c754800c0a5e7400480800ae7004ea4803015d4d4002a080052f973df080340ce86800260298dc002ecddbe000540791b80002050a340040080003b8ad68c8024080702700629480363030c000060800e75001794801e37f3c801981f4c2800e60e1b0c04029567b800060e58ac00be080025f1c55108018080014b00b4c0801808092cb008d30800c080058171e4888186080149f016cd4804a0e1ef800cc0800a7f01534080120801ce10154b4806408007c9bfcfac80622dc7900088aa1480004e8c0814001a08005fb0086f0800c08067ab0005c8803c34ac6002f8080137b1754d0802c08043a500f83880043dadf0002a08000df0a053c800808016b50a438c80183bec340046080042d01a1f08042172314002c0803cdf02129c80dc43430402f4080952d00194482fa080254b053340803e053a0400a252ee80002e,
  0x3802e8002a08008e115b1a4801008013870039cc80920542200054d38ef800461ff14c007e0803f65028110804e0801bf702b4dc803021e5bc0026080013d08005db016df9000c081db21000190801c4e4c6800021cf19c00640b3484009e080061110195080060716cc0580081363f00045c806609d93800060808ac10007bc8012039a380032076fe4009c0401fc00460800acf17bb608050083d0850002c080360ccf1c00a201b710003a089af4f000024803808001eb0a5d3c814a04c8c80184a3491000840801ec700127880740800dd5001720800c08046f900ec98800603b73400040853eeb0002f48006c7a14800200758c800581433e800960a356c0048080732b002b5c804e08008e1004320801408001c10108f8802e080599f00042c801207b8880218127aa8020a08002a53ee48c8226a8847802e40807039000e60808a,
  0x80db910003ac8096084046500011880180800119046a98800402f7f0001808005ab01f7a0803877ced000160800a6f0a745480500800061080009d04e4e500b8b46f6c0090080078d028464800c028794004e0800f070028e084b209748c02b6080214f0043b0801808005cf00d4a0800ec42194003c08012b500a33c8006080531d001fc0805404397800104c2ac80048c78738000e042704029e080059302259080240800083adf958804e080246b000c24803e2fa2b000221457dc001209d01e3000018800c0800059052470801a0804e0b005f3c806608002f999b0f080420e05f4002a021fe8008a05f3e400420827db10005c08024080380b00822880463b496c0048061d34014608059e300725082e60803c4301d664819e08001f300d2a880f8080bdeb0073e8800a080290300204c800808297310002bc80520800fad003c90815215465401802e4894006a08000bf013e488050,
  0x812c010001988024080fb750007208036082803d000e948198100004384e7fc842e08007cf019078802a3bb05400ac41aad4001a08002f9005348800409c480001a7581f40250084cceb0000e480de584430001e0800c8303e7e4801e0800d85032b98800e021e0c00340801b4f0244148008080e75300025c8054992c2c00300802077000d0c800c080075757f3d480e21d1c00001a0c85e400100861bb900003c800e0807dfb001e108040049650003808003c7023fe0801c0522a8005063d078004608006f1028c748042080015d011718816a080b91b00580c803c3c80d407140834c2b0000bc80f608c93a300005880460803c5b001c448036334560000c080004f07d77880901efdf8000e080dabd00013c803a080060702320880080801727001ca880366c32a40060080c2770002a4801067ded400140801885002dc4803a08004d51b50a0803c68ae580038080195102261880a2,
  0x1f5a9c011a080035900741883540803c71002110803c080279d00e438802408261d700031080883ae66000180800d01003ff0803c03bd48005c08006b9d325c081240805e57000af880ec0800a9722262080c40800199018bb881da4dd51c00060800139034998801a080314503596c805e080011902f118809e07f67c003a08002932e1b98800208007d304ab0c801c0800b511e42548012080048b01e6d8804808020b10074b880080fd9d8002408ad5c1000070806042103000be3c0744017011804c00f008139b5002444834e080015d1d207882040801f97000d7081de0e66ac003e1909880004080121f009990801802b4a000060800ae702b47c8080471a3400780860da900019480820835285000060803c0369d8001408073c1000ac08070080e3830040e08008038830002a7b4d6c0012080187f001448801e08810c005808012d1000dd4800203993800307c20680070,
  0x8003df0132b480962eb348001e208a34002c09e1dc004229b54000520714e400180800d8115324c812008152950017c483cc09ae3c002632fea804ba0801e2b05be9c80560800e173be468800c02f170005a080289706881c800a2d27d8001448dd20006c08003ad08003f1004ca900180808951000298803acb6484004a03bcf000180800a2101dea080425cbc840018094eec000a080029508004d5005da9003208007db0023ec80820800139011f708036080023901542c80060800c0b007758800c080110b0637e08050082c159000a00807008002770579608020085b0430001a080240800f07026228801608000ef806fdc803e084fe8b0001f0801e21667400ae9721b80006080013908001c9044595000608164050006408036355094000417723400561ec6e000060800649055d0c80220813c99001ad0800885bf40002408009070121188034080b0e1001d1080080800fe9343400805a,
  0x8032f300d040801c0804ea100b4788066080013700f09c83fc077d9c03180800e8f00320481c2068550000e0802b970098a4802407f03c004c01f2fc0002080019921cf10803401d86800aa46c22c0024088b1c005408046a90003ec803620bf58007e080002908000c1ce41e50006088723900005080182c42c00022082c07b00048c8032250ac8003612259400880800071022adc80020800cb914cbe8803408004ff40e870804e0800b3f00e4848012081929d0001b0803208170db00037c80780801ee3000734802e080107b010740808a01f65c01220b1ae550000088070080051b1a932881040800425005680862206378c000e08de6b90000208018080308500143080dc0816b17002718805698f84c000c0800d01001e64801c7591d4006608019a3045ab080080412a000100d8fc000740922e800180530a800ba085367100017c80280f4c2c002a080109d1589d08006,
  0x800685c6b53c800409ffa1500000c801a0801aff000e00802e2dcd1400300843ebf00006c810a78b4d002c2080029300e1b482640bd414001a109790003408000c1017ef88008080009505e988802e0a6e2400541ca18400320802a9d00c590808e0b0784003664a68800140801c1310b2e080100800175087f00806801cf100058032b80002a0802e250b952c804a0806f7d0087e8802a08606d90001f480340760bc001a081e887000508802a0e82ec000c63dd24008a5b4f7804fe08000bf05fb94834c0802d43044a6c803ed382d800120800089030cd4801e0800d550221988016080a0bd00eae480c60801c8b08eb00802a080024b5634cc80380801aab079bbc8012086ad930000b88034500af00020096a90001c08001510898c88002083455b000164804836e95c005808017410014f480aa08033a102d9a0806a0b91e4003c08023b105d924803e0d0228000c,
  0xc1201000240202b8001e035794001c084386b000174807804e6cc00e434eaa4009e1ac12000480800dd300a550802847388000c02db100001a0804d2f000dcc8036080be15000220808e2d56640126b312e8043a080d631000e7480160aa688001e089d627000024806e0805e73019340801c021318017c088bfe1000050805298133c0002080031300b1888024084c1b90000a0808204626c000202cd3800061c6e64009c4e41bc015c02e36c004608002ab080044900ce71001e08043f1003144803e0772e800bec6efac005a20ac78001e080075105fc0484fe08ad7ad0000308014d66468003a4f87740048086ec0b000054801408042cb001eec803c0803edb022774800608006b90033c8808e080004916c344805c044fa40006036e7800460b0c4c007a0801021035a9881601ee3e801fa60a6ac0024,
  0x4d00e40028080114700fec480a208086b300022880140801d691bf7f0802a0800a7b00b26c804c08000f136cfcc8032ae33a0001c35ce98000ed3fab4000a08005d101564880622454dc0004080846500441c80240800463433e24801e3405a802003b3728002e0432e401f808eaf4012208007ed004be880280818c0700019880c6036dbc023c081d66b0013e48100092a8400388dfc74002408030ef001e64809a080015108002f5012859004e0214a4000850738c00407dad8c001a08005ad002968802240020c003c0808365000a2c8014cc4144000608003d73d0888808a282874002a08002dd853d60816241363c00a608142e10000f081da1596b40026080004f08000ef0537d1001249ae1c000a033888008408006d900cf90826058d95000b20324e400c002351402b4080358d006544808a08000d3011170801c0801615037bd88014,
  0x824ca9000178802808012cd0013c8801a0a8b440064089e7c500008480540bfd6c00083820ac02a608001251b2438845c0807a2300047082a40688f8005c0801505009bb0801c0b0748001808009c70017b8804405d32000600802e1f00266080600803aa901f1e0805808078d90080d080140801feb007978803408011f5002be0804e0801f3900843c80120801f7b002ee0806c08250150000a88006dde254006058212c00300800d69014c3480020802429000988802a08002bd00815c80240812f8300118c802a0868e5b000028806645391c00ee054240007246902c00060800233326a90806e0c9644000a08237970001e08162080827b00050487701e1604003408022f7002f1c80121416f0007a082acdf0006f4801c080afd5000d2c801e080176300fdf88068080b8cd005108801213377400120844641000070800408006790070c88156080273500609c80180558cc008c0801ddb000cf48084,
  0x1db9f0005403c8a8000649ac440006091930000a08307d50001d4806209f8611000008824c08001070800139062d41010208009eb006b2c80461e66f00200080109101e7308156082508700020c801c08005930113dc803208025970466b8800a080098f01845c800e05693800a8080049d00e0788046080045d01c17c806e080300000608007ed2aa0548082080392f0008d0809608003fb02bfa4803c01fbcc007225c84800aa08035810277dc80a808005db0026d48028385284003024060c00921f5850000408000170b6e3880ae05d03c001208000df0eaee88018081b0a1000be8804204374c00ea68742000a809057000120808eab00030c80201490a4001605d3000006658c2c003e8f67580006403a14005202a198007805809800c8080290502b6888028084816700043880120800617007eb4801e17656800d21035e4000e,
  0x76cb00032b10d5400100803f7d028b9c800e08022f7003490802e080335b0082a481fe0849ab900040881b80801bd90d703883c03092c80004080014b08002330c3de100ba44b7ac003c1efa440008745d8c002896795c0050dcda14005808000d301ea148138b1417c007a29d4a000360801c2d0013cc80480da494001e0801af300bd8880360801a4d06244c802e01d6a00036050814000802508401900adf1c00ce027338000c08080ad00d430801c19117800660f08ac0032635c6800220d16f40006080046904b61880180810a03002f28806008009a90514c8819e08000830ce37c810a081f2e500020881cc0800241b75e80803c6d23d8003c084fb950002d08026112a5c00c0996d94002a12b5900046054fb40062080201b0361a0809a08004631ecb4c804e221670008008058550037f0801c08000e524dba88014,
  0x447540234052bcc03ea0800049037fc8820a09f7ec004e0802419000d98800e08016250046cc802e080060d1ab350805408004fd003ca8802c8dfdd0006a08002bd080047f008ed500087c68bc0024080151f1fb7e4802a080022d09fd30800c0800335044168801c0810271000960803264526c002a080034701a0a8800c3f7a90003613f24c00340800a9936dc7480729e014800aa045f1c007c0802135000ccc816a08aa4801daa46b4c003a080012500f9f084ec08012b30470e880300848f5900007880180814ad9000738805a06a70400066d62a8003e0eff54005202308800720800fad257b74800e0804c7f001358808a080009708000ad3fc3d500120c1fd0006609439d1000014803c0800119045c2c8012088f2bd00005880186311a800c4049170000e14c85400460802f2704c54880c8080052f0ec188800a08000bf0840cc809208091450005808100080094f00a0808018,
  0x2612c00be080d0690055e0825eb77a4c01c80800977042ad4801a0cb6600082080023908c514804a0804b65022dc8804608020e300158480383912640072080378d02967880a802f7580046120054006e08019b5008450801208018850096648018080033d004f1c80040866991000054809608012c1004ae880061e078c002c080029300a39c801808127b700127c8010061c1400b601eb6801060822b6d00036c808c080398b00089c83ac0800eef44c82c80bc08006cd1edfac819e328678015c0803659028e20809408009d9001f68800e08001bb07cb4c80ba080637701736880040804c550031e0801e0800c5b004cd480186a9bfc011a025bc0003002946000381313b000040998733000018802c635c5000700444f000360809ea10028a480140243f4000a08009f71df7d880020f922c000a08001f3019f50801405dbd8000a080025908002ab0061bd003e0c51f80052,
  0x5fb60016608004eb0240848386035c180094080089b0932a080d4081fc3300027880dc0800377025d40800e24d354001e0794f8001802ee98001c08000590800067d98f01009608028130008ac80360801b25003708801a0914269000014804e0800d01391298806403e9d0000c7ebc8800b65c87fc01de5edc1000de253eb4002003cf4c00903cdfcc003408002513856bc800e08028970008508082081fed1000e948008,
]

theorem S0 : RSFrame.seg 52999803000000 52999803997460 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510001441404010551404550000450410501155440051140510414014110450014540410514501510410004015540401001010044440514510000051141404415000140500504050454555040411411450511410401540010114411004014040115111411454004044500015050404414410410451454550511504155054514141401414410455450114555050411551115450414155451515555014454550000511414515511514554450554511504555410155550515515054551551555555455554555515555555555551555555555554555515551555555555555554554551555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555515555555455555555555555555555555555555555555555555555555555555555554555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999802991808 0x0 D0 7571 = true := by decide +kernel

theorem F : RSFrame.finOK 52999803000000 52999804000000 52999803997460 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510001441404010551404550000450410501155440051140510414014110450014540410514501510410004015540401001010044440514510000051141404415000140500504050454555040411411450511410401540010114411004014040115111411454004044500015050404414410410451454550511504155054514141401414410455450114555050411551115450414155451515555014454550000511414515511514554450554511504555410155550515515054551551555555455554555515555555555551555555555554555515551555555555555554554551555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555515555555455555555555555555555555555555555555555555555555555555555554555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999803 * 1000000 ≤ n → n < 52999804 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999803000000 52999802991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999803 <= b) (hhi : b < 52999804) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999803 52999804 RSData.cov b hb hlo hhi
