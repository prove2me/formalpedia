-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065330
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:56:24.294319+00:00
-- url     : https://prove2.me/submissions/ca7f8fd0-9483-4f23-b44a-ad10c449f0df

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065330. Every even n in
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
  0xc3e08003c5e6f9000360c0d4c003a080085d01c6b080020864e4f00004480520963a77000018804e03c81c0008081173b0000dc8004080058f00444c800614e03800200800a6300cef8811808091bb0020e88074148870003cb226f8016208021e900f8e483b4abf5cc0336586640002a8a36d4006c080067f002444806666f86800300800acf009928802a057fac0004080440b00230480840800133047a54800c1b972c001208000110800359257da90054080033d01092080180821d3f000510803c0c9d68004208005f30617648006768018002c08005517232f0801c080434f032598801e08008c30031a480060450900054080017b00aea8800203d6f4008a2e50d0000c073b980024080b1110067708022039a740030082d74f00057c8024080746b0002ac80900800b030094a480020800b291b15e080040ddd780006128994008a08069d300a6989620,
  0x800b93013e84801885172400b408026b3009744805416019401880808a0b00b504868408323c30001b4801008174ef00042c801e104a6000080802f6f066e50804c08045bb004bd8800e230be40042080092f02fd58804014d73800060803e2303525c80180812c49001bcc805608018e501c6908010024cf0004201b42c001e080035b006f90801848a6e0006c4a560800140323e00076080026500981c800208034a50040d0802808e67830000608008081c393000910800c059968004697736400260800397051d6080520813dbf00020480140802d43002efc801c100016f04a9348062048718004201a24c01e407553401ce080095532523080306d88d005fa01b90c0048085267900003c801e08000c508001c91dc31100120807019001344808c080076d004c0c80420802419003a3080123fe11c0006019ba0001604644c00020801b83061d30801606eb8c000e,
  0x811fdd0005b483ac06444c003608548150001988006661a34009808012df01fe04800c08100b10029b4803670025800dc080062b2aeac0802a0807ebb000564800e117d900088080006b1046408018440d300006083eb7900030c8032080aa17000e6080de0802659047efc802a17a9100022080154102c5d4802c61988c004c080539901536c8032029918005208004430041dc80360800ef91c1928801e08277ed00051c82f6080011b0800151014fc102c202139c0002569398001c08002c5009f00802a301ac400fc08157a9000f848032080095f08227080a8300700000a06d524001e09489000bc0800607002d08800a08012b9020eec802a020490004e08000c10334a480140802da1076a9c804c080010f0333b4812634936801460bdf32d00000480ea79a488001e15ead4000a0803581001b78801e0806c550046d480240d0d9400da08361db0001c0806c1ef5c8000a,
  0xa2456004e008003cb4ad8a080c20726ac004269f1b8001c0804d29009ae080382b99f0000a0800c6d0014348014080619d000b848012080268301933080300804a8f0025d08078063ec0001c08093b30004f8800c492e1000440802fdd004d18804208a9a400400e7abc00980218a400460807e79014028804408004d5008f608010080892700288080360801537260a2480e00817581001e9480e808033250151d4803c08016f900270c804a4f6c18026202988c01861186080458847a38010c0800f0d002be08002080366101f5f4805e080396b004620803206460c000a08000c72223a88008080a9130003b8800c111c80006a08010c10266c4800806875c001e08ef15b00002080160520bc0054402f6c006208dcc8004cc65550009808000e906d60080f4023fe8021202257c0028281f64003603700800980801867000fc88186,
  0x89a9e500009080780885f450000608042154bfc000808033eb00533c804c02445c000c080017b03528c80720800dd328f9c880080803f79000508805a06334c00a60802eeb001218802aae1bcc005a080007f080033706ca21004808000531c401080b4cfce28001404e040003cb88da80024080049d0062008028080ef95006690834ecc7f14004eab3c7801a609c677500001c806c0801e2f00cf748096037fd800a20809cf1000e54805e0bc508007808012cd00be388048b184d8000c737f7000b408029ed00bd788120202a88005a1552d40090080017f01757480360802531000e28800e080074b02fe6c804e0800cb36c70f080a808087dd002ea0800608013df00a3e48022ada810005c1e9038001e2f716400522416f8002608000712187348280080025f3596ac804a08040f9026608802201fa64003608000e308000ef0b05c90030045948002601dd14014e,
  0x963f4000a08012c10bd840801e0801b23004764804802a1a400381729c400227044c00030080039700d26080e4808428003c574c20009808e190007e49814c03de21b818053408010e70ed170800abe71fc000e080028117dee080280800a6701b1b080320800517010154802211db88002c410bf0001008008831eced080381b3a4000460809ce3005b8c80b4080163d008e74804e08046b1035cd0801208014bd009d44800e41b430000408005ab401058800c3d9f5000bc0800757003d48801608001af04de2c802c0801de1001d6c80040818c010000e4801e0a8a500066057594003e0800301bfa6e8845c0801e2b000b30819c0d8a68010418eb10019e05db44000a080019904f500808a0812f130015fc8002082993b0000988040080475d003c48801e080260f0091d4802a080f0d9004308802a0804ded0003548008259e8c00222b85700090,
  0x80086903573c800c0803d8504a85c80aa41c978002e0800a930067a480980802911000fdc800c48541c0082080314505d420816a0b1664002204579800ea080d7450008c480320800859032330801609a7c0700000c80264a0a08001c033ae000c008001e70d8d2081220496f402fa01f19802b2082395d0004f48004081815100020480c0080136707af9480080802851000c64801e08f530004035bd1000440f2ff8003a083be4900069c80420468900024080143b0083b8801208003a10075cc80380804c07005144800a0804819018cc080065c10fc00501dd1fc00a0080a691006e64806e119a68004e13cccc003c0800427008474808408000b504cb1c82fa0822ddb00047882624d18c4003c0605c400ce34709000405a5f7000389c7a60000c9e7488000c0443f0000a086d1e70000cc80b00800823005614802808001df080055d01209d002c,
  0x8001cd0b52fc807a082d4cf000590801c0803d1900061880140800edb00a190801e110f6c005411ef34007e0800bfb00145080ca21f15c003027d2240336080009508003df01ef31001a0b760690000048016080089b1d3c1080081f8040000c0802cdb06add880162dcc84004409f28510000148016053e98002a01e2640068080018d009e2c80400803be30009fc8012080013d509880805008006d92a1de080122546a4001e0800557009f80807e088397b0000bc806c08017e900af048006080892d000b20800a084f3c002c0cadd15000004801c61803c00c206ba3800a808015c50025d8806c082200300113084c256d64c01ea08001390800151018739021e1c89dc003607a15000720f4ec400160815841001a40800c1cc4b8001e080035b0086dc801e080485903ccf0809c08dada1000018800c0ac9e0000e0801069001154801c40be6400200801537001984804008006fb003eac800c,
  0x2dc4a4003e0800493004bf8801c08000e91451408012b8a514003e080015dae8c6080523cd59c00aa0805dfd0087588006d60ae4006a0800a5700178880320290fc0042c059e0004802e1b0002a190d44000a3603d8007e03393c001808017b3002304804295a2b800b69d0e4c01d208079910046688366019914002c08071510007c483906b987c002e08027e30008e88084d2b58000660801a5100c204807808023dd001cbc802c08013ff00149c80162c8440001808b00f30000308008080004f1c6300802a1dbafc002e0802a550296d0801808133910013208024521e08000ea7871400540396f40042080002f05c110804608038cf02ed1c801e080017501d1188086080041b00592c802a08000fb3844d8803008080bd00062880702f9a18002a03b7b400120801591003390801408014cb002a08805a0804417004c7c813018cf840498,
  0x803ba70203bc80061a5870004252829c00420800f3103b2b880cc08005db02489081e4569418005a073fec02ca0be0e0049a03e65c000a080011b08d10880188dfcd8000ed02cc4001e199db0001e08101c900335c809a080f1ed000120806608002c5228bdc801445811c004c0837c9d000384805a08000c1dae9e0804a080416b05011c80dc080c047000354800e08002b33ab7a88066794e4c000a080010f01f6f8807a07d16400dc08086ef000aa4803c18bff4016a080042708006170039e1000a08000f1080011903095500062fb5c0010208040f900d86c807e080820700024080144d0338001e1f6f34006c080034700674c814a08001150549b081de0e0c0400660571c80344080130704dfe08016080188500c864804a0823fb10001a0803a08020ef02d204801208147b300025880320801aab004394801e08082b500d958801c08008e1008eb0804a0832f77000074800a080069d067de8808a,
  0x281d3001ac08018d700ec6884ba0800d010657fc804e271e780006080071f00390c82de08002bd018e00800a470094002a0800529004d58801408b790004604ba14001e4600c8001408016752a0f80801608098b100600c80d81c6a1c001408038710011a4800c081ed9700107c800408011fb009d148024080075107c95c803edabfa8003c080010f08001cd01bc21005a234cc4003a12031800260a1efc00060801cb7001be08024080078d0067e8800a0801727000bf482a6080353300f9a8836204567c0208c87a2c02ac0802ba9029334802c1c5e54000a08039af01b2a0801a080a6c900106480180c1f3f500000480240801459001cc480600802335003374802405db240004b8fb9c0030080079dc540848012124620000803c590004c24b6b80008080004308003d1040299000a22d5ec0014080bbf9008d5c81200287bc001608001df12f240803002dd200002,
  0xb4a28006408691150000f082d80930e7d000040801004cce000f806cfb0003c081b2a50000f8801208001bb084c748012020750005e080040901260c828a08037a901da208012048fbc009a0800305004fc880140891abf0000208010052080003c080002b08000718096e90080aef148004608018ad00b8a480b003f91400100803a31005334804a08074b7002348801265bd6c004205aec0000a080008b45e2bc80200800a7f01f2d480220802b4b000be88032080097100202c800a0800287006c9080a8088960300006082f0081427f0005808190080026b00a860846802d0900026080f1fd0001cc802a0340f000840f3c68001e586324001c08300e50003cc800c0800133017d6c801a080003b080024b2026790034ce64c0005a0800f3101b5348132080014b0800161106759000c08037490022b0800208fb2c900001c80100800ffd16da54802428faac003208041cb006bc0808a03c95c00600471d4005e,
  0xba760000c19994800160821bcf00027c8066521eb0001e08009ad02496c801a8d7de000400451e00078080109d02dd508054080233511d678807a08036e303cbcc80a86f167c01ccbd7e2400d8080028315e13c802cc686ec00a2080153d025760805a02491400ee0804c0d000450800c1bc588002c080fe9f00116080be0805cdd02cc4c8050039e440012080486d000b60808e080009721d86c800826056c001c080c205001c5c80660886d3100015080f808001a50800653015f41010c3fe5c800f0afc278001a0b6eb4004e0d1bb800de080033516eed4806a1f6878003220fe040082080020900e88080800823a7100008080520800955025a94803e08019ed00322083705df780006c1dcdd8005008002ab0192588016080005902fcdc801e0830785000060801a01d2b4001e85ee30007816de4000222f973c001a43c5b80048,
  0x30d4a800160eaa740012043ab8000e0801e95000bbc818608005fbd580008076329a24011688ef3801b00800265071188800c0803f5f03ab50805201f4ac0032077a08006a080e440026d90928000608543eb000304808208959800240800a570020d0808a064be4013a08375df0000f883dc080139313bc30801e08010f3001554802a080854f0002a08020081392d00202080069d367c003409805ad00000c803e3de1f000280801c45011fa0800686e2b400326790d00018080092b021800800a0801df500912c80b406a4ac002605a928002e3a4e14001a0803c0d000ae8805a02ae1400be080e6ad000558803c029d00000e08004251265b4804601b798009c080149906b2e08014080006708001070b8d9901c206712c00120cad3002920801169214a1c805001a9b4003a0805ae5000dc8808ccfa60002500830e270001e08080,
  0x8000a7080011b029b8d003c08016e1000bc4800c06ba84004e080443b000e40804e0801b4f000e4c803208000f10204408048080014b02381080c408003fb01ad1880d403b600037008070ff0010e0804e080042d01772480068e822800320800f0b0060c4800664f988002a9fe6bc006608002a500a2b880300800b5d00753882400804bbf000d58831c01e810002c02e71800ac2000005c373e0803202fc74004008004c78c9ebc803c08247d300015c8042080012561b0c0800c424cc8000608010a3010404803c019dc401500817b910000fc80ec1ed264000408022f700195c80800e233c001e0803f0d008c9880a00309180066036864003804d31400287c383c002c4bcbb400400805c6f00069c808408003c700998480e0339b3c000a10b318004a0590cc004221851000780875c2b000020830608000df114df482024410300078032b200074,
  0x803a79005da8808626df5c00a8cd3084000a01add8001808ad38f0000188086080195b00c43c8534182734001601e3a8001204ab14000c0801cc900500480125b09c8000c1005f0006c0801d9f0037c880200800cf1006f8880a808023c502997881da08015d716e13c8028082ed39000594804a39fb5000488bfd8000c003620001ea1bd52400260802c23001ae080288e1f70002a0800a9f0040d4808465e56c002408062510041dc801e18015000020cbc5c005808036bb021174802a041bc8001a08c850100003480be0350b80074080738100bad08126080028708003ad005b1d02fa080015d08001c100f37101c63daf1c005408025b10007a480a24f5858004499a6d000640800977004ea8806e080fcfb001e44804c173f64000e98f6c8004c080127302e5608072471ec4001a08028d90e4208804e0495040006080001d656de0809a,
  0x100010f10a130800e08c164002e0801c99000d9880080805ffb0051f8800c08581750000508028080001fd12e00803c091398002c08010730bec1081e4080443f0059e882160802b3302be0c800c080006508001390bc335002601ce88001c2e1b200018080017f0d68f0802408002c500589880500a476800126d942c002e192a98006c08006f151f6f080e40811b6f002f58823a08010f10260ac81940a483c004c01f55400e04b2adc006006ca34000c116bfc0006083b1d10001108018aee260000a0801867174174800208025e10025d8802808004c102f4d8801a1ac674004873c514008a02f620039c034ce800100c74e8003e03bc2400100801693002214802a06ac980036080c04001e17a27000140215a8005808017e101636880380800c2f01b398802808029d701cab880a48fb03000940801feb00c73880180800eb90089288018,
  0x802b69021964802e14cd60002002eea000280801e49008d9080f008000e303a89080500808285000d7080cc030a78035a105f5c002e01f96800180bf80800140a2c1bf0000108012081d5db000974801c08a1bcd000024803e080358f0185d8801c0838737000240801853fa90002004a5d0004008013d9366510809c0e5e18001208009fd4a4d8c80a80808ab500ad34809808025f70007c481020809f230011308370080644f013fb0801e080103900378c802a518580001409b038001c08000e9080020b00fd21000c0804633005bc880200979b80010080030501024880fc08011f502a0f081dc0800ac10016b880b80802033003018814c0807fc9000310805e08000e900f3e48006081c7e30000d880120613bc00240800dbd1f2e4c802008007550b8c54802a080903100111880160414cc00381145cc01d4080fadf00175484b608260c90005388022066c6c004a820ee00010080c1cd0001808048,
  0x99e3801b408020ff0ab9908008081997b000340800c0815ad5001ee8805e1b5d54003e08058a90005f08016080609d0030cc803208001e7080024b0079a100060802f29001b4c80040805a17025944807a8fc818002eac07c40014080115900df34802a115d80007008003fd0094e0803605723400d43c7d3c006c2706bc02ee08001df0099288270080151f037468804897ffa802ee08026c90053b4804608002ef04da008024080090793d398800c08004fd065ca0800c0800f07010f08801e0801b6b01fe5480260800bdd00d100801e0344d400d803b7640054080057762e81c800a080094d00ebf8801e3a0794000c080023305048480a8085d8ab0000848042100230003c0804c2d02f118800e08b6d01000044806a44d9d8002a08010211c884c8030080157d000aa4802a972840003c2b5048007808000bf04378880140850bfd0000508040082204500015080500800b9900713080d20d189c0198,
  0x72fb28005008025cd01326880580800cf1001638800c0782d0046ad528ac02e601af10018c08038b7010b188020080141b0030e880340800f290416108042609f8400020801efd001388800c08116ad0003d0800a3e990400063a9bf0007203518400120801073002b98808ab4f66c002c098384000a08052270055f8804408001df394f4080541c8088002806fcd80024080067f8bf3808014080006d9497d8803c0800265080059900e7e1000c04b508004608073df0002348002080009d12d118805e0528840006080153d00f3908050966050008a027f6400240801541006c4480dc08be097000054804a080023b080033d022ce90118048ca80648080538300f25880cc092c9fd00003080181634a0000605d84c002c08000a70ebb5c803c1384c40054889b8c00840800b111170ac80580818a870006e4801405fe04002a08483c50004788012081227500140c8006,
  0x8055f300c21080b60277fc0012cc19600028cda9100008080045d0123808070080098f0d99e080320289c4000a19f9380090080e25b001218806008003010235c880182aac98006e7698c40012080220300e668800a080280700420c80142a1ff400460ae990003846c460045c645aa8044a6309f40066081f83b0003c8800a080008b04737c801208002ab13c29080260339dc001c074cf400ae055a1000440800d6900cd788004964aa0001a080b3870026fc801630ce40000c0906cc1000018803872d7d8004808001f701d698808a081289b00010480160e9448002462fe20007e09cf28900000c80180800089044e5c800c08005777bf9e480180801253024ec480060a0e60006e081d20100008c800a080044f017bb0801408001cd0287f88018042d28001c08048ef0115e0804e08011473b3634803c021a5c004a02b7680010,
  0x8000e518d39080460ee86c003694e078000608008ad027dec80de080175d002850808c041618005e142b24002c0eb2640084080033d0051048022491838007203c06c002c0800a7f0ace1c80100803dcf003edc804808006bb028a64800e080010d08002e30870b1030011bab0054c0818e83000098800a080146f18cb348066080001f080003523d7c9001208003ad2477f480662ba3b80002036e6c00660269d8001e833324006c08025b1000a9c808e189f18002408000890ee5c080127d47ec000c0294b4004e0808495003018803c0872bdb000030805c291c38002824f798002a08003d74291ec801a0276e0011801fbf0001882a58000020828bbf0000bc80240806ee9002cec80303516bc01ea079200039e08030550024dc800408062d700069c802c08382eb00019c801c080013d011b5c80080803623003464802202b7b801dc080178d00d36081d8,
  0x8126ad0006108084032bb80004080025f181620803008a300007e080003b9600fc804a77d4d0004e42c5840054d531c400ea08000b5498c08809c09a2031000020801008bb0000440842cd10000588112080107900d17c8092080050342ee7080be080975d002d6c800e4d5a78004c08011ef191100811a75d80c033c25455c035402dec4002608091db0010a08006adfe9c0018ad3614000402e7c40078080134900270c801401f40c002832901c0062022ab000a2082a09500046c80fa3ccf18001e7d4d8c00207d356c003c28790c00960828bcd0000588028055d88001a76eb5c001e326b58000c0804645000bc080100805c1d006120801a100008916760c802408005bf4333fc801612e928001e0a2dbc002008001f3028cfc80be0805903007e00821803e8f001da6a1dbc00040800a99006bc48032,
  0x438c40003c0428a800041000035d5b1c0801e08015cd000e348062080004f08000a72e054100223652140024080026b4299248066080335f05eba88074042100001008d20a3000060800808001a50362f0800a080161310f8cc803208063410056d880600802d0700e72880521f13dc001e0800aa92a6d68800c097b600042080355100e4cc805008126890001fc808241a768003c0800025166e008024080169f0364c88042080006d080025908b255004803a07400ec089b55700001c8034080046309faec80ea03765001f40805435000328802e17d5040012080259d0007988002030854001209a4000036080007fadcbe48070083d8f700024c80500844e4000a08073e70006008054078e2801680812faf00031880de080181d16fcec800c0819b9700096c84a6045728000c08029d7001fd0801e20450c004c0888d3f00012c806c080017f27119480024b26200018787af0006a83a2ac0116,
  0x800301006ca480045ac2dc002a0801945035bb080020800e3b22b3648010034adc000e080fff10002f0805a0c1744004e08000970ab0e0814e16afc4000e080a2a900252880540867ee5000040806cd61ca80070069fa8001a08018850beccc808208003fb044550801829efe0009e08002c51c3234802208009ad03c1208054082bc450004f88264085e74b0000f08170a20e5003b808003770050a0800e08002090092b4802206768000d40800cbb067b3880340803db5008670801208008230a530c800c0809f43004ecc800208104290012d08012152dc400107b540c003208015290ca628800c080260b0118f080840817689000838800c022cd0001c082439d0004f8804e080024103f53480aa2d2af8009004a008008808ea58002a0197c4003c0662f400d4024c4c0546082be1f0000988348088fe8002e08009ef1bc18c8002027118001c06b8500008,
  0x8001af69fe58800608005f34b0ce4803608008e1005df080180b0ee00054080483100190880080800ae7506ba8800c01e5b00012080a43b0006a480ac0392ac04b20800b5102d11080460800b9b001c74814a0800e712b9a1080241e65b800200aba28000a174edc000808002a5059dbc800a07a85000da08013f9098b3c8006093aa7100001080180593e000064203f401aa0800035080004329810100b20838f6f000054801e080247d0038a0802a0397ec00d408004690351d480d0080e4a9002f1c8284081c3030010dc801805678c002e080d7a10083d0802408cd577000078801208020650034d4804a08014b1000ad0809cd13438022208007cdd9730c8172045210001a080fe2f0056cc809a09be9800063b4264003c080582700551480b60802b3f05cb78815a6af32c004808003b3005dfc80080800c5f0148b4803c5f2a9c001065c454001a08002ab005ca8816008c9b80386,
  0x82e92b0000e0802a037a6c00640800c8910f05c8072080bd1d0061e0802a080063d1901048062186478009608003a108004bd00625500c40808d0100207c803023102401e801b74c02a005f3cc001008051230067148018080a1870006fc804e0801ec50008e8800208011830925b480166b5308004a0800827003284801e08006fd023068804603fa14006008000c704eeac808c084c69d00023c8252088190d0000b081f808005bf00c50080c0054280006046334000040800067089ef88042080010d050eec803c0800059350b7480120809e87000af8800c0803ab7000780800e75f86c001cdbf4ec00480800ed50066cc800633e730004e0d46f4000e080d67b0002488052089605300002480b404db4400540800137024474807a0804dd7016a3080ae0802f0504a66c806a0801f1b0a8c0080300800ce30133e0801e0243e400540800d3d033714800c08295d30000cc801808001b7609cb48036080160901660880c0,
  0x800443117678809e08055fd000cf480820846e41000048829644c79400dc0803745033cfc8162080013d027e10801e1e158400d208000470ba93080244b91c800440804fa50072408342538b5c007608007459d9d10800208e3e3900004480600800ceb00b40480706c0bc40008867fdc002e0854400018080118d031590800e093e5c0028080048b0e526c80620800e75002120805808038470003f0803e080456101ca0c804003300c00560800823005488800c08000bf080017b04fdf1033a027b94027808001010bcf0c80160325200048093ab7b000030800608009f5027c54801808000a30800481023a9d0012080b477000d508156080926b00924c829c0be93c00060802add018f80800c08083ed00246880180809a7f008b18803605113400520806e7b00f438808c08002cf08002d700aff100520800a99574b9c806208000fb041f78800acd968c000808031a902e4d480520b63a0006e0e5a74012408000fb080085d013195024e,
  0x800bb9019e30816ecd87d4022e15a72800aa01eb6c006c0f3c64015608023bf010c40831201f2f4004826b5c4002208023c9004c38803604e6cc0054080120d00aa7c809209b390000c0802e5701772880b809b311b000018804e080246700455480200800cb9007214800ab15fb8000e0804e3d03305c800a0800a570218888032031c24007e034e58002e02b1c4001e2bc5f0005c01b938000a08000b5080015d29fdfd00c61c09080014032690039c0801b3b0017c883c40809953001ad080b60800f31327bd4800c08173ff002ac480b2080c27d0052f8800203406400120843bad0000a080be08014990f6054803e083d53700030880169b1c3c000e0808bfd0005208004080021d0662b880140a2e500046080066555cfec80a8080903b0003fc803019d3dc002429ec74000818b4d4005208171bb00277880e6080052700b4bc80642120c40006,
  0x59f6400200800fef013dbc800a08011630031b0801e05823c001e20000052d90d8802601a594001608006bb0695a0808a17a2ac0002080553900552880780803c5b00f8988004084d33f0001b0809e0b01ec004608001f30158e880c02831b800c82953a8002e037dac001e9bdde0003008015c108208080360a4d3c00082c27fc003aae2970000c1687f80014080032b08004fd00ac3100460800ce50c132c808052d8c403b808000ad0704048054224f6402ee08003ad0ce1f080060df85400362d247800a408000a708005f3029c51002a08017d51ff78480041accac00240800529087ec48018080013d2cbd94800801b4840012a8518800b40801aad0091a0801c08008f528a268803207a8e400720800d1f0045e080300800125ae1b40807808053f3010e5080900802cdb00b390807cad8398003808004d50892b8800608011a5000d0c80180800871006ee4805e,
  0x1d541c000808003350062d4805e084a0b3000060800808023ad002a70804603cf84001204fce00002081a5f700031480820c63d8000808093730016588016080017f08001a500c47500142152c400280aa700f00000c80260801c2b033518800c0e51c0000a08005cb202c7480b001d74c002a08010bb01aba8808a205ed4002e080013d0485e8806208083dd000b8c81a4ca2cec011a07f708005e08007790957b4860e025b10006408013870161588002080266f00215c8034080089b00264c80060819e8b000330800213d24c002208003fb0d2a9880560802aeb01c714802811bc8c001e08473f90000f0804808029e9001260800c61612800060808995001a7c8036080098540f2308036080178d005454801a08023f90013f080062455f401060810ab700535880841791f00068080321d00890082d60e644405ee01fc580016080abb9004f4480385a38cc001608001850102308006,
  0x801511067be48060080008b080016121597d007403014c0052082463d000090800808003550b7e80801c024678004208047ed00ba3c804a416f30009c916e0800400802d8903c97880180cd7e8004802d4f8002c08011d7049a60802a0eb514007008001e79743f480060b0760000c455bc8001e080421f00038480a801998c005c080e101000e9c808a2081500202080357100d254829c080136d0094ac83cc01aa5c00162db37000420800a6100936c803609b7c0002408037c9002238807208000e505afe48014371b3c0012080bd8b000ad8807008169b100013880da08003f50043648046d549c800441020200036082f42500052480540800b47022094800603d880004005940000141c188800246229900030a09e10004618c744004208245c500012082f408032b300715880ba01bb34021c080253104464c838ca82a7c0004,
  0x800d3f00260c80120e2d08001e0e26f4005e080550d000930800284a64c00107db9140030082a8b3000144807e1f593000e4080010d05b818828a28649c00dc02ffac0290020f14015a0aa4a801f41ba160002269f45c0048080125f005a3c801408401dd000104801608055070198d8800c0638a000080801bbf002b9080244ff828006608632fb000064801e08004eb00b6808022080025116002c803c08bd640018080783d0011c48020176434002a06b6000012080263501408c801805df7c007210c348007c0803001007b908044080625f000c08801e08000296137e480b20800e570013c881f8041c8802f60800481080074b005b550064956dfc00aa08001c10218908064060a68002008054370123f8810e0800e9500243480121842c800180808413001538804c080008b1dbe60811614dca40186250b38003c0647b0000a,
  0x80314b0025dc80d2081e8ff0004a080540802b3300c1a880160800aed026cc480ec080092300a424802a08011ef00b120806c04125806ca0800dab0012e4810a5c1860006a061a1c0078c942e40030019cec003c5469fc004213e6c00012308a6c002a08042f10025688006082dfc70003fc800808bceab00001c800c08004ff017944803c080035f1d3cec8004080062b11250c804a073180004c080669b00c3a8804e080099b001c2c8002082737f0000b88036048034002e080002b566b8080620801951046de480e4215aac000a01ffe001b0080028700a680802a665a0c004428045c0058019884029c0806601002fb480fc080bd710016e482700e933c00f67d37c8001c080008b450e4080ae081365b0003e480320800dd507c000801c08279cb000168805c08031610153d08058080c8f90010e080082e1930001627153c001208000b302160080381157900042,
  0x276a40006080011b06a0908208080095f051360802c23622802f2080c31100044482e40819469000b8c803c0fcb6c003c31a2fc0016080268f037c80800e0800283014d44802e0800985007878803076963800380800859003518800a0b5224001a02d910002208003592a8454813e0826b49000090807e080fe570001d48068083dc33000374800c380adc004c022fec0018080021d0800455006dd5004a0535d0001808ad3e7000040801e080143314d3ec8084080417b00250c812005c01402281724b402ac080ac45007894826e07de380008030658001608002090800293008f350072744828004408066070008f080245311a8000a06a13400180ba78c00200805db900237481360f3cd8001a401c6c0034080247d003ccc8066ccf3900036080089f49b624800e0803a1f026a6880c0080032b006268800408003fd0046e0801e08051070017948036080009508003e5021829001a,
  0x80beb5001978807802348803c48aa500029008009a3005e6080d643ab2c00b0080b9cb0002bc800c01fb7400240831465000574802a2f4860000a7106c400200800dab0131d48012088e7710000c8801608012cd00507c805c0c3bec00224baf8000d80800287080038f028591004a080035905d1cc801ec7ae000060084b0490001c0801c08007570a9ed88042081853b00015c800e0800623044af8811808002f50b02f8807e0800ce505988c83a210ba3805b419f210003c0801d5d020678805e0641ac001408b037700002c8012c381100018021b20001008006f7008340808091e14000240801a17164f78801c08004192588408012051b94003e0800295007220805a080164500eb24801e87fc5000580800f0b000f0080540806c7d001c6880260813b89000134802a1a74b8008275bcc4001a0805ca70089808034080161500148880aa4e356c001c08005990484a48068,
  0x10cc44001a309380004880539000ee100003b411624838a0800a313f3c00800808478eb000110803cb1f7a8003a086010f0002948036080b5670019f8813408175eb0007f0813c080c437008838802a0def6c00bc08005d102caac80d20807277008938819234fbd4002208018710d0c20804a7b590c001e0802a2f02f330804c08156f5000288802c0409a0000408030fb0501d880121d390400307b0f24000e0d5238001c3a49400062080102b003ff48010080006543fac4802c0c841dd0000048294052fc400ca026e0800500803259069f2880ca080078d01aa8480320803fad001cd0807608d4140002020b4000ca07bf9c005a08097330077e880060809517001464804e0800251388170801e0890bcb0000fc81b00809bb1000bf4803e68f37800060801021014a2c80060804bad0404e08028083214d000930803008262390000908012080a021000a8c805401db5c0056,
  0x46818006e082890700005c8064068d0c014c080015b04a5c48004080099b3ac77c800608002cf1f46b88012080410b00125480d298130000bad03a340026080c70d001b40802e083699100024c80060eab580042080026900666c804809dc8c0026082065d000578809608016d30cf97c80120803d75006a88806605f47402f2084a70b000138851e107824003abe3d5800080826d290000c880280805d31000438803e04e40c000609a04fb00002080280db4500036080038b11f52c809208001510800509020c01001e08009e300f58481001d9e5c00aa0294700024080269b009da880280c0cd800500801a21024fb8800c1a2fa0000c080599f0236d880f40bb1a0002a08000ad03366c803608032f9002ca080388a13d0008e22a5d4051008023c901943480d47b3acc00525bb618001ea1cd6c001a0801343016798801608003ad9bab0480028faed8000a,
  0x8471b90003c4800a08008dd06dc5080020342ec004e0800dab22fcd080483b18c0001e08061090024f48036036668006c08a508b000040801c21946800b6080582700973c80a202eaa8021c7227a00240080035b147da081ea080a6d500882c809650e9200014080003b080004718008900ea080ec210005e480106d6dac006e083108b00066880e81ee7a8002a01acc40090080040f29ac3c8018164dfc003e0a432050000088076081fadd0013bc803e069a70003a0bd69c000804b424003c867284003a082c99f000120801e2fe314000c0a6b6c006e1f4a5000309d63d0008802f7c000321a46d4001c4a36dc005049718c00660800371026a58822603ba3c00c8080002917e37c803c06f29c007e0807e7d00cc38824c4236d00022107d9c00020b5bbe9000008805a0f575c001010da24004e,
  0x801c2d000af48024020ad4002e080013d08001cf0142f900180811e570004c8806e2426bc009608337550000708006080103d05a8d4821a0895ea30000308072302d3c006c0868d610000b4802c082b709000224803001b844006a05959802aeac0ab4030a0800d8b3509888012080007128376480080803d970028ac805a0d2e9000160803b7100a6a48002aa59c0002a080366b0689ec802e033db000020802e57007d24807067b0e400320800eb9002fd880400812323000498800c080032b0476d0803c01bfa8003c0801ce1000b40800c1981f800f810000890597b8803c0788c0003008014990151a080480809c67000190800c0866bab0001e88058080006b08000c51243c9006e2f263c004856fca4046608000470aebd081f40800a7f001e88802e44430c00300229bc009c083b29900005480de08001a303ee688032080127100eb64800403105c001208026cb002808808482c020000e,
  0x8021b5003ff88040072e5800548b8b400002080017f02c4a4808206fbb8001e0801ee3007014808c02c30c02eec22f2802ac0bb5b00070080047f020fd0803e08150e900028c816e08180e500023880c042600800040800d030043b080380b5b80000a080045500486c802c027acc005a771760004c08004c700499880c608003d1058f2c805a08f68750000188006080c46f0002ac803cbb9e240018056fac000ec26408008e08001076fcd748006096c30003c080651100e2688206080022d1dbc9c825c0803f3d000cb4824e02da48000c029ce0000a0a8347700000c80143ac42c002208184eb0011a08014080413f00045880240803a5b03a0f0801c0802417005bf88048080033b77500882a60802e3309cef4812808001e705686c801608011e71ca8e08062d13fd4000c85b2cc0004172ca4001808029e900caa4811a0800e950072d880e4030c900032,
  0x25e6000560802479002524801c08108f5002604800c080045d005b8c800e08005e7b10f6880280800ec3019c98802c080061f03d6a0800a13a37c00242913cc003e08007130060b880400800241080028d017c8900240800c8301e3c0803cc218e8005408012c10034e0803c080017f00aa58803619b0fc002a08005999961c8800c081eff7000330801a0800025107dc4800a08046010093d8802c8213500012196874001809e98c00764a6e50002604b06400220801231007fe08102080024b09938481500841c5100008480d4080e1610076ac83f401beac01143afb54009605bf98002008017950edd28806404dfd000180964200008800d500046ab23c400ec40c9e40022080d69d003af8802008341f30002d8800a8904fc007407dadc0018082be6d0006bc8012080025f3a311880480b7e9800540800a750016a080400803577005ee08050080735b018c80800c,
  0xb71f58001c01fd70001e08000ef080016101d3f5015e0802467000da8800a08005510947f4800610ac580074080030502fbf0801008001515da890802a08008e900af74801a0800355007df8802e08007550193ec804203e7d8000e0802ce9031564801e08004c1478310802806ccc0007808005810af3b0806e3e75d400240973adf00001480223c442800b0d1684800fc156d10000613d88400ba08075d90003d0806a080039708003a100f475010e08107db0001e081b208032ed0496ac83ac0812c40150334b5400500800fe904129480ee08000c522f81880500805e3900035880360800c2f0049dc80240e61d400480d2ba400220831f0d000060808602078c0018049cc4001c080062b0082148018019a1c0006080100300267080e008000fb0e0870803aa9281c004e080083f05cb20800208016bd001744813e08003356171a0831e06c4fc05c408a275500004c8022030dc8003c,
  0x8350f400700800649045b4c804275a398007e08095750026c480421c969800441034f000240294f801b4968700004403e0d800489bc96800460814801002c4c801e0803a79001860803608298f300063c806805071400e804151402d87c35640048026e6c00042283e4002408000f1080016707047d006c080ac4f00018c804a0811d77000508824c08000a308000c503368101cc0800d1f358428802a0a11f9300000c801409d484004c0801297013a9481d0048d040066080045d003e38800a70110c0006080980500025880261fcedc0028c1290c00f20800c317261188028058638000202066c00ac08013670171b4808c08006cd004a8480280802ff9001f5c800e479d88005e5dbe14000cce4c5400e6080dd3500060881480801e0102f80880d40286c0008a080576d000b6c81b608000fb02d640834c0a9cc801342aa3c0000c,
  0x80201b00303c81380808c4700111c8036080098900bad880320753ec00720801d1b00d6c080e8080160f000ff0808c9cbbe8005e50928c006c02b7c4003e09e3497000008801e9ed03400280957c4300000c8018080038f08ecbc801a08227b9000128801008006c5005f28807208033730877148140302ccc004c529dc402840800fef0019e480420801ef7149fb0807c125b68006208003e501bcd48106080a3e500ba788062081450700173c807608006650190c8802c87946001f207012400120800e59004f88801c26aea000180800191088830805a3282e40014080475d0023ec801c47762400020836f8f00051880160812c1d0005c48062508fa801540800061188dc080da0216ec00400800977004f2c80c80803bc30027d481500805e21006a0482be080031d12bde08124a5d1e8001e0c49d400444a7c2c002808002ef132684801e086bc690001c880660802b3d00315c80b0,
  0xaaec2c0014080ee4f00058c8040081a6d7002004801408004d50052ac802e4de3b000180800923444780801a080094920dcbc801e08448b7000050801608000d3027ffc805a0877500098522a00011408005cf0247e88172091cbc00c65744b8000e09535400c0722bfc004c08020c506b184802a6abea003c0333de00074080e22d0023a8800c08263cb0000a0804e0ae55400180805da900046c80c002651c0010060e64001401f7fc00520819d80026084ca2100008c8022080fb3f001218808c039b800006081e0d30001048094082647f00060c8146080017b05c140812a080021d011d24813e3c0690000e0804c7300185c83520800151021c3080bc060bd8002e0a89c1b00000c80480800bc301a61c80025b5c38004c92b65000140c566801080804c1b001fa8800c199720000a100007f08685c804201fab800bc08007790175108136,
  0x801e070141708042397d2c006408075eb00810c80720812017000a20801e08006d98c8c44814a0800751021b70809e08026d50029a48174053bac006a08018df062838803c0806253001f2080840800137080032b0422e9000c08019990ce640801e080030121a4648114080031d189024809c080c6eb00044481fe0800f67006918801206dd7c00d80850bc001e0805381000468802c0a084000580804327002670803008001fd0a82d080480801d23032be0801408009f5059b288012080044500484c8054080067f78ed6480ca0960813000018801a0885fdf0000dc80365f3c4800c607702c00061359a000160380f400ae08561b3000048804a0451ac000a16e5700056082c3e30000ac8090080016f0353bc8186774a2806120815cb50003648010080062f1bd4648036024a08006659a5dc000808290d70000a48028b226240078415f74000c01c80c006c08000c7051d14802444fbd400fc,
  0x8000fb02e9a887ea1ab5fc0042080009d03d2c0800c0f2928001e144b9400140e75b400420801a5100b4408004cb6a7800320803079033dcc800c08187af00011c8006080abc1002cb0804640824c002012d7bc009482cb8400360362d000060800c6102e824805008003df599df4801c08001a503e7cc80984c4f1400300f703c000c08018852259d4807808184490006f4804e09dccab000008800a080055700f9b4806002ccc400ae421368002a0802777000654803e01ed5800be080486b01cbfc8006080189d04431080e608002a104087c80727c018005e20805a1700b21c802208004e101444880420800989050bd4801e081b4fd000108801e0c4e24001e080421f0048c0805a08063ef011754800208083b101191880280803941000ca8801e08000b3213aa4808c08519d900008c80360361580078080080500311880ba08009a3017da4803a40ec60001a08017330010b4804e,
  0x80010f08002bd01bdfd01a4089d07300002c8060080089f07383480161de08000600800b5d03b7c0800e0801981013e4c801608000a308f08880080481b8003405fd00008008077d5000200801071d7e0001a2af8bc006a025a5800260800a8b0af57c81180802b3f008094802a080028703004880140802db50b96e08028080017b0add9080500800f9500145082ee0800083d20604822008001b701a55c80d8053f340084080122300de3c8096080afab00b5b080321e688c00109f015c034a08002bd05e178801608059b100c75c801e080b867000150801a0802b97074d3480360807e4100fad080700800f29008d30801401d1f8001c0ea5700012025134002008010f300ad4480240801d89021e5c800a08001e7ce75108068080028108005ad00a4010006080cf4d006fec80d6bc97180038051938002e094374000e6eed600052082160700021c806c080006507f2b4802a08005e7018330803e08004a305ceac807e,
  0xcbec80000823b4f0005408276fb0005a8801c0637b0006008005ad003e708018080478304752080d8080044301d850806819dfe000760806fcd00774c802c0c5c49d000004806a0807e29003c78800c081757300045080241337b8005c1786d0007608cb7400de03fd68007802d7f8000e085f06b00022480780830a5d000494804e01b370002844b02000ce1cc504000a305a90002a04a1b40804c07b54004803d08c001a0f81b0001217de74001042456c001a0800281af3138801e0450c40004080064d01142480420197d0000e0805aef003db4805e04510800380800c914d4e68804c04cef0003008004eb0a9e90803208024fb0027dc8006080163d142de0803008018d900274080ee08000a30e883c809ec288580022080dfb5000aa4817cd85774010c04df9402ee025698019a084215700008c8108,
  0x31e6c0000ea63bd40040095fe1d000024806c157584010408000b3195adc80eebd4788030e050b54001cc1bd5c003208f218500001080fa0cb3c4000c03b1b4000e08008c30fb8788042080014b02d44c801c01fbcc0006083182f000840810208010c108984480840808e730003cc801e080d4f900037881bc08001f30a9f80802008000f149fac080360800e6b6b1c94801c08029830024e481c408006a10085e48004031af4000e080003b0ba1f080d818ddc0000c08005571a19b8822804f1480318086f1f700018880886559c800120801a2f001b3c805008026350483bc8070080d981000294801808018b30089dc8018080041b026bbc80200819dd7000cbc80945183c4005008000c70aa3b48040080363701d9c4802608026530457408004081b6a90004f8800608433c004808001f3080026500f06d0092080a2d7001c88808408033ad02c0b082be304c54001c08014e300182480aa818ff80034,
  0x5385d4007c5e4ab4001e08155d70002a08006050e2c001a080101f000e608096080107303e2c480482fda0c0048027cdc0010080035903cbf4801808000890591848126080341301c5d8801e0801bef0aa8448002080146f01db788004db7530005009292d1000010802207446c007e0de9f000a840e18001aa08041b700a05c86120801f51001098803008000fb08002a5081c1900081c17880016080099b0067d4800c02d45c004e064668000e0801db300218c80105c187c003e19f700004e0810e5300044c8046080017f3a8e2880fc0200a00008080037701991080b209e04c002a08021490019c880140825feb000d70802a08009e3483ff480120806fe30094e88012069f04007208009f51bd6d080120827adb000ab48090080122b0f09d4825801e0f401c0083bbcf0000e4803e085b95100008080109b4f60000e080144d000e1480060800f4301eed8806c08140530009a08010,
  0x3c6f80060080a355001e688006080118103fff48046bc4e10001a172dfc001c08235cf0001ec803808003550db49c801e0f66e800547170b0002a01ed3400960818a7b001310805808000df02a600806808403250001f08030787210007008016e500963080489b3820001a0800dff0d9c9c80b4769094000a0672f0002c877d38003612b9b400ae0815c190003b0801c0800af1001f68823c514ae00288080173303e030803c01ef2800840800427007a908034585a6800320aad4c013c080078ba8ed3c8096080077302f3a0820a0891de100005480380b1824002e080013396ab0080140803ba7000e68804003574800382f9c0800960805a0100388c80040802db500051c805c02b96c001608010b103bbb0802a022bfc00ec08009eb27c6bc8280080009504bfb4800c0803f7d000aec81c4044ecc01c808011ab000d0c80481780ac0048,
  0x80010d01b4f481922247e0004608027af0016d48066022008006c2ec5900038080017f08003f1021b8100040800125644148808a3db1d4004408001f703eb24802e2cbf80001819fdd0004201c404012221b91802fe73e54c003e08005c95be0d082be080015d08003ad00d31d002e08643db0000788008080075500a318804868c2e8005e0a782c007e08000f101bc6080a20801a2d1f3e9c808409dacdf00000c80ba0800c9d43d82080860d5694000a080082900390080300a31a00008080a9a3001e50800a08002950dc71c80180800af3028e6c8044097654008a08005a74c9190805a080785900053c800a08007090072d8800ec6259c01b60817d0d000a608034029628000e08a62b900001c80d60802231001ad0801a0808a85000bfc808208001eb0800463014569000c080002f089b208008080025f080032b00a5b100700e655000c608085d50021cc84c89f20c402b2080011b011c70801208000711b13a48002,
  0x803871003b04801a08058a30002f080400800eef022a7080d4c98588015608e1ec00a6080010f080045d010411004208001c1cb5dac8014080011b0306bc802e08000530ddbf880080baaa8002a0809ce300184c803c085614300008c8046080017f064e6080260f8a74001e17924800a20fcbd401560816b170000f8820802e4e801e208023b100106480060800eb70dfef8802208003470153cc806008001eb0a968c800e02f758000408680b1000120803e2d61e400483caf84003c080045d7889ec805208052bb029328804201aacc020a080063db40360806601c8fc001a2ecca000188aedb0002808002d70053a08032350fec00120801e71001318812006f0b800760800aed051bf48020080aee90003d48154080421900111c813401d6cc02aa0800815002aa880200809f91005468814a01d5e4003a8ebc00004a0800cf7005174801806d2d4002809b9f400d4,
  0x4cfb1c00120ebc4001c80804d65001030848c60152801a41461b0001808002dd218f60809408002ef0e5218808a1239fc000c08021a1005b2c801808004c19bab34804e08007f700ab008030080189b02bb608078080038f5d5070809808001af00aa8080281c5f90005c08002e300aef88006088955500010480460800a3902c6a080360803e290054fc800611f8c8001208f0dc0002080041910cac080222968a4004e080293f0154e0802401ec780020080077901ab58800a738534003008034d3061b9c8006080f9a90045a880c60800751002bec803003f26400780803e05003804813408103390015ec8106080016116ce48801e08013910d6d94800c02a7d4001a0a6e80002a0802b27008c8c817e0831e41000390818203b3d403223e42e80138038328003e0803067000494800408005cb048b94800e7dba78007808193ff001628800a6cdac400a81a007c0030,
  0x4184c013c5e37ac00b6080021d00944881440a549000d8929320036008003050093e082860801e6d0048e4806e080069d04ddc8800a080227f078f3c801402623c001e058840001608026b302021480660803ffd011e08801e08161710005ac80180802ce90032348018d3a2a40050b00ddc008211164801640807721001840803c034ef80078080378d0025d88004085e900024264ee8004a4205740330572d0402fa08004270195a080820d1c04002008012af005c5c80121226680106c46d94016808004cf2bde5c800c023de4001e0800223080023904ddd90074080269f01aae080040800f0b0101288050890b280046080ae8f0003e48036303a800122082490b00016c800408087a10005348008084b03d000064803a0801ba70028b0800c02ccb8004a0800f17007c1c803cc3f10c00240801b3710ff7c800a9b541000200800a93664fd080c6,
  0x8b2c0001a1ec1c400362a6ce0001083b6800188080001d08007130ed671024c08009077646c8823ed6623c004810e204010a0800ac1059678828002a288002608007d31736ec807e08003779603d0800489eb480032080013301de7c800408005cb3d4de48006080616f020d308032085d21500016c80101b435c00380805d19001dec80180805045000cd4804008006a115267c803293dee800ea0df754007608000e301cf98800c080001f08a0f08044080074b323ae8802865ecf8002c01fa20016c3bc35802c0188b780064080083f005ac0809802a65000dc080004f38617881be14902402b0080305903d9a480600c30fc0038083b7830001cc80160800f6b01dfa080062ea2ec00205e801c003c08001250638bc800a082139d001068803c421ad00002019a8400240803109004b948010080092f00c39c80080765a4012a0800fd33310808002,
  0x81e7610019bc82240800f5b0df91c801208021f101f768809a0800c5b25ea5c80980802363007b9482160806c5f00303880360800ae727811c80342a206400060801d4b00aed8801e15eba4000808048a100104c800c2fb87c0058053394005c080e17f0011e480960ef380012c3fad1802263be2b4000c531dec008408018c10036e4803008580670000848056c052f0001008036610027f0801e0803d91000ef4802c0802fdb00136c8004bc55e400800801f39000b2c80580806d3900417c81280801021002f84836408009c7012ec481101b776c012611ce40027a06f9fc0026080130d003e80804008027550c36008024382f980008185138001608001a5080025102187d000e0806317003e20801c0802581003288801a35718400f408102230029dc805c9ec18c00100801f0d0463d480120800989052e30809805ea60005e0802db300455480900812d91000144811409fc7f300000c804e,
  0x811333001260803808003c7003f7080b8046ec000240809e17007c38811c080091d0e7c40808a178e440016c63c000012475b2400200804d95009124815a04bf7800da03496401e40808957007c14835008050fb001d748016080d4f5002ca08014080f06b0000f8806c08008bf0019a08040255d20002c0419a800cc08003a117f990801c080161300ccd8802aa3137c000c08009f50f4be48026081278b002840801008419d50004e080b008008a51ee140804008002d7d74e4080424b8ea400540806c0500044481aa115740000e2be58c000c19c01c000c3020a4008e08000ef080011b04e079006808062d70217a8802e080010f0908f4809c8226fc017a080092b0909008060036cc00338818d70002e0a327ed00000c805602e798008408adeff000040805a080024b02b48c801e08f6607000010802451c8780022080087103da4c803013d6ac001e080275f002238802a,
  0x800a750426b4804208000c108001af0189f1006c08000ef080031302083900020810b250033bc8046083792b0000a8808008010e700c448829acada1c025caf392c000249e62802c24c0f2c00b4027f9c003e09b75000300800617016990802a3822a4002a0a73fe5000008800440f2000014080d21700795880460800665014994805c08822af00006480b202577000245b4ce8004a08176d7001d6c800a08003550978c0804208ddcff00002480cc081772b001b3c802c3509cc000a080314b00817880784c117801dc342d1001b008000ad1e2e908642080094301896480a80a918c000a0d612800681276e8000408ea46d000030802a0810d89001dc480120800f5b1c3968802059cba80012080024b02879c800a0800fa30240008024134b0800420800fb333677480260762f8000a0808ad7012d4480360f3618005c36ac7000222be36c01a6080015d080028d00bae10040,
  0x87e340050053734002408017770a1284808e3df0b0002608002b30331e48052080ff8b000480811ab74af4036251c81800161d30f4003010000c7071cdc801418c82400700517bc002408f09cb000024807891f1dc00de02fd00000ec6c1b4003c080040901a8e4802208018c7011f2880140800a3924d000800c040088001c0815335000210801a26c29c003c16d8b400063d6148005e080f607003b04806e64dae000a00521a000e608031b1000ddc80ba080202d16972080220800d3f001d948242af452801140800a2101c670810808000950662e0826a080427300ab7c806608002c5302bc0800c080232701d8488046088ebd300005480140801d690013fc804c0801ddb00cd8c800e08000e901d8c0807c19e528001808035dd000648800608011fb009bac80608aff6c000e02405000242dea68004608003f57917cc81320800da30042188012,
  0x81f49f001168800408000e507bb70808a08008710fc594804402f90c009a10ec60003804d6f000f0183d10018a099876f00000c80320800425013c28804c38a2400426023c94013e13e7f800680800ffb000e98809603b3cc000c0cfcd4006a050910002c080094f00f3b8801c096a8000e6080074f349ea481480804db30008ac8048bc0874004ed7fc58004a0334c400280a88f9700000c808608001b10e8d488022531744002008007eb254ec4807808006410025f480ae080b01500021880280801ee30008b8802a0e77d400320839379000050801e080568f02a36480660837493000728848408bbff9000060803c0808351000678801e9da7fc000c074a540002082b9a5000290806a02211c00207e1684000c044e6400b208000f107cec0803e0801f7514f29c8042195440003c0800bcb0017a88040080cdfd001938800808006f70032c88022,
  0x808e79000f6480720245b0025c7ae2a8007a100004950c7ec81020803d73006160828e0c0be270000048066040eb8007c02f400001e0802329011c0480860ac826b00000880163ec8a4001e080a6df000510806c0800b1b403f38809c1fb0c000144612b800100803a1300de188072080119b021294809209a741500001080a60800c9500bb44804408026270154cc802829d2640014080040f003db480ac4573ec000e11dc1000046342a800480800b47019ed88012074fdc009004857c006279b850021408008cb00823880080801675000d4881ec08007cd005a808348081daeb001750804e0c6afc00545a629c0028080094300d1dc801e08001fd02f6a0801e06d80c001809682a100000c800c061134001e341160001e07ed74008422aa540006066f90000c08001e73510d88018080009708001076d04b900061d36ac0054243624000e,
  0x1a9f5400464f8db0007208000ad01bbf4801a08002cf044f688004080025f02f430807e08016cf00aa1c80fe080af99005af880d02d53e8000808003fb010988805e10dc3400b6080006d080020b16e701004c259248015808190f30000e8804008000ef08002a1017029003608400c003e080337300ca108088080001f1188c084584926d00070084a4590000908006a4c34c001208da80002a19071c0026021d60006649136c0036080055d040ca8802e14b20c001403b2f40070580974026a3acb90003292917c001c07050c00320611900090080111500293080640814db5000108825465a920000cc2ce28001e1664e4003a08029ab004e788002745054009440a034001e0800167bc8dd0802c148288000c086c8830001c0808229217c000e3029e00048080011502107080040800313021d38804208002936f61d480c8,
  0x284934004a01eb780036020524007808022e10a13b4807807a5dc005e080007f08001014855b1015203111400721dde98000664e9340070207cb4009804378401eabe38a802f6462b8c002a0801877062f68802408018130effb0805e08007510174fc80602af1d4001808000bf04fa34801808043a900711c80660800fd9274548808c08016d902099080a2028ea400305fa6a4000a08040a303eaa8801288aebc00ce080029300d2b8807e080025108003ad00f605005e7e792001d00801e4f00ae408006080235900154c800608002230187b880b2a17e7c002496887400240800bcf38e3d480121ff110007ab3743c00660800b47097610805a080110505425c80e80c6984009c03a0d40212495d9003a60258cc004208001010880e0803e46bdb40024080c8ef0082348084a51414000a01d4c00048080a5df000930801a,
  0x4348003ba08006d301c24c800c0804a6b00f80c807c08014b7007c4480924144e8035a024d940006091a98004c07a580000c07e6d8009c0801105243f30801808009f5018f00807a080298703e624801c080c827002a0c801e192498006e01abdc000abc3f28005c341230000a0800bf50353c4800e0826b190002c0805e080050b013f5c80240800d13002a54801e2a678000200800f17150f408004351468002c07c2a000040802e0700076880600802f7d01813880ba089116900006c801808013f30e652c80022b4b7000160800853024ce481a40804459000e7c8012080002f0df548861808055a901948880360804553008eec80260805ba3000310807003cc9000560a6ff400343b93dc003202fb2800940824b9f00069080a80800d215d1da08002080074f02d94c800a06f6a8003209e446300001480360800259013288800608f51bb000014803c3ff9440064,
  0x803c85001584800c6b5224001e08034d301759880181cc3c800540805323020e50800c080146b0596288078034698003083b7b8001e8e179c0108119dcc00080594ac00040800d790011f48030517eb4000803af0c00820aa37000800801c27004690807e08a4ee100003481004f7a54000808003b331708c858c080014b1cbb04800608008e114df00815208011831263d480b4224b1c007e4aedc8000c4cc520001608001151d86ec8048343c8c00ba08002dd01617080320800265080033d0227a5000c05a6ac002808015c50b448c805008027c1008c5c80a206d700005e03282c000e680438004208051d300452c803c0801f1b04a504801e59ce1000180824e710004c0800c0ad5d0b0000088076080448300600c8044044f0c005a080062313df808084080317f0088788006080eb31000c7c80181713ac00060b3d5000220800bc312d35c80b6,
  0x801ba71e9df88030043e78005a08012fd11fa84802008001c90800755008d2d0094080003d03b1fc807a08001c1132c98803c08004815c585080280804a81000960806e08001bb0080d480cc08017cb223ab4800a080028300c048801e0932b2700002480380f800c026ab3f468021605480c0336080253100328080d208015c117de9c801c0804061000f54801208002a1052f8080660804dd70005048006080118d005658806008023b10007388096080114504be1c804a08011fb0f17c8800c368b70001c081418300031880b44dc25000ae03210c001211a3f0004a08c69f700005c8058a261d400120800cc70e72e88080083a080028054408009808761e3000028800a08001b1247fd4803c0800f5300c60c801e01cd40000c08089270001c8806c08001c903633080e6080364d033cac8030081e5b700130480960802a890005f8831808001f717b53881862ab69c03f008008530989ec805a080623b00905880060802d4900136c8040,
  0x23668002208c7cc0072be3b0000540800083327a3880660838d610000e4808a080141b00cfd8802008066470160e881da0899ec30000f480221ca4c00020080009d065800817808001014d0a3081d60336bc004e080782b0004288064080010f702000806037cd40003608d3b400360809041011b3881560800065080009d25dae5016260e808000c08001bb00c8a0803208009a300c81480360805293000fb0806c0d1b5800fad90ac4003e0800f53101798801002a82800623edb1400160800335005028800855bcb800b808999b9000018804408000a70598d080b40338d80234080110b266b608120080035900bba080640803b1106efb8800808013d5029c9880340805fe7005e20801e15e124001e4cec48005a080856d00033c801208019ed005cd08020089515b0000d0848008006c5651eb0800a08003d121cbdc8042164ec8003605fea40060080050b1b4464805408062dd00084c8006,
  0x8ad34b00003480160708a8002608885410000d48058080021d08005d1007d65010e036600011a0801e6d00089482420800a934351e8835e0811557000e3480920803a2700650880182cabd80078ae7738008a08178190007948016080062f0043c8805c8462900030080d03d0008f08016082449f00018c803c080268100681c805a08125b90002e8800e2295a4005246b01800120800e953019a4803608006bb009918805008007d32512d880160c6504000808005e701d7bc8046170fa0000c080276d0005b88014596c20009c0802d1d05e8f8803011858801620b65ac02a42a245403d408575cf00009481623711b0001601e71400a4082fbb70009bc80220cac0800240800095961cb080064f86e4003c0d671c00aa0805ae50014a880042b3bf0011a076764001434abfc0004636a5c000e047ab0004ccc9c18003608242e10012548002,
  0x184b3400e20800e8f0081c0801408006a306b1b88022080025902b8b4800809e80400461731a80014080d5c7004970805a080c9b500247c801205fc18000a271ddc003608002e75edf28802a0809e4700de24801a080005307139080a0033db0003019413000200800dd51a5810803608140400580801085029604810a2fa0e001120801c1900a98c810427184c00100230940146336a28004c080006b080040702de1100d40800a1f1129a8826a081023b001b4482b60805cc3000738800608000df037f1480120803a630032e8803e080028750f0b4804608896170000f08054080037700c258801e1f7cf4000e0ce5f0005a0f53bc00420387b800940807e9100ce10802008008c3002650803a0825165000234800605841000740811f75000248803617cd2c000a08313d300040880540886bb50000608066080803f0161648006081544f000528803201a48c014208006fd09a0e0806e,
  0x8231d70000b480ae080024b06202880380801c09003908800ab4ce7c004a56141000be9eeee4014608005fb00471881300827f1100031880500801327001088806a0800b03021f0c808ad575c0002c0800641072db8801019d5f8001a08036590037e4824a0f3c000044dac338001079c6980014057b30001c207e28003e080033502279c80cc968a94011a0866f0015416db6800487e697801ac2328a000940801145002958802c27cbe0005208027af000ccc80180801a9313838483740800dff001e2c800608045af001bb8805208014a1005d0c800c08010f100323480380ad56c001804309c00ca74ff88003cbed13000060803fd30005dc804803ec64009e08000470656f8804601b06c001408000bf080029303cdad0078304814004e52ecf8010015e53801f406811000280800cb300bca08150080004723988083fe,
  0x9d4d90009ca0c1e800a2081878d0002f4800c04376400b008020ab00a604800a16f78801ca074384005261d55003740800ec3309fe8819619d30402c00805d05010cdc802408000ef945dcc801801d7dc00240800cf10047a48030080d8730036dc800a2e4a480036080147501fa4c8006664bf0000c0800bfb0083b8800c080020906cd808044668488000c03fbe0004c0803c710088c88018058b7800200825b77000068807c08043e7000de0819e10adb40012080006b0800151323e810050080017f0231e080040804045018a68801e08328c00c838d5e4004c081d06b000744801409de3cd00001480b4080746b006734804808006550078c480d04e7d3400fe0801181038048800a1e79d40074028bf40064081515500012c803e08019ed001be8801e0956d4009604ff30002a0813987000fc4804e1a97e000e208016a900947482c00800191014bb4801c,
  0x800c07003bb080480203600010088f8000380800ddb41f1b0801008333c50008708018180001d0bf4c08044086e7f5000068802a19529c002e9d78f8000282e7b4002808000bf0a8d5c80260800b8d41750880d60801ae301431c803c313a7c014a080042d013ef0803601ffbc00688b1e54001e05d08800300800713004178801e080252700094c80466fd830001e892bb401a6082e9c90004788736621dd4001a0803cd100ad78801c0800a2106ab908014077bd80028504438000248e9240040080804b000984800e065b48006604e5cc004e0804253002cf08006080102b003614800a1631d0000c0ab9780012080008b04c26c80360800b4731153880920369440004080051705385c800806af7c007208009498b76c880a6080b28b0050dc804e0895e000064ebd24005a13caa0000e7cc7cc002a080327b0007308040,
  0xccf6e8004c4c2630002a080014b080051b010915035403e73c001a0807cf7016ca0800c0800a614507b8803002ca5800fa080017503f06c80560801b410029d88288080f521000ad8808840f1e802360c54d400400800d3d0095dc800c0aae74001e0800dfd451a28801808673f3000048807208024050018b4807a08100610038e0803008006fd011cc08070270ba000180801517002310800808001a30800277070ba10012080157d019dfc8054a7abe4001e082e57f0001e8802e0802acd04bbf481683cb1e4019e2f94300012025e0c0014080139d006ebc804c0806ffd00180c8002085a97100011880541b2b60009c01a248059e18f7bc003e0801b310025d080701087b0000808001bb08001cd0134c1005208540a70001448012080019929074880c23e4cec00048f71440032c37ad80018bc81d8000a317904000c01debc015e303f1000542fc8b8000c,
  0x6ef54005e080044508004eb00a171001a080271700353c83420229b8011e03b25c000c083ac2500012c8026080370700e798803c0800425011ae0800608004932e63348082080033d033b108042080007f08000f1a6ec6d00b4080be8b002c4c80200801da5087074804c08028750039cc8092b72968001e0b3f8c002208c358005411fe80008408011f52888e881be08029830d657480b20864d8002cb777c00006080074b516aac802803372c034801d2bc01fa0800b6f0be9a080ea08696b90000c480220801feb0b9c8880c00826f410001088024270d80000202cf8400104bca5c001401f514001608005811a0838806208041930032a4801e08020b1000958807e0816cc100043c800a08049370006d8803215c104004c0ac8b4009e7aa5c0001808057e5024a3080580800455016620809608000c1080021d088195003e080194505c51880600801567003dd8801e038c9c0018086971f0001dc80d2,
  0x80143b03249c802c15d94c002223ed2800065ccff4002c0814afb0026cc800c01a554004e4052b000ba296e34011e0bc700007a083f27100005c804e2511b00018178c40007808001b149f6908088020940001208050470062c480ce42ff8001260800419016c34802a08138b3000fa083a00800175015d20823c08024df041ac880043d30e0001211d15c000c082dcf5000414804408109570005fc801643a010003c080045d02a9d8809208012b500114480fa080015d0aabe080fc08013af33c91880aa085c7f500027480060450c8005208011ef0016bc805a220dd000aa444cc4003a08025cf003f18800e96299c00580800eb10015cc8002058b6800060cb99c00720800bb70015f880581b0648003c080002508000c517afc1002a3fbb5c00aa0808e15000838808e08001b10316a4813a08014332b77b880cc080321d000df08184080fb17001d88809e,
  0x78ebdc001e0806e750047908058080606b0062408068083efa100029080be08092bf00638480240807381003774807438846c00222fd900001e08005ab22b624825a08000c70a627080700802c41003b70807e0800fa355904480d4080addb00373c809a0800d3d0e1f48800e0758ec002e083a0d50001208008080019102b2b0801c080009545e9588152080014b6f19c480c0019dd4017408000efc4532c8178080010f01d8ec801e21a6e0002a08013d90319d480260b92c0005e0800cb5011a24816e0800a81431fb8803208389400221c5d8000148bd21800424ea5dc0048111df400120800eb16e81e0800a01e51c00180804e050094ec805a135c78002a0b9ff401c208020fb0460b080f80255e0015c04fa3803b8080005908000c106b959003c08089810027c080bc0d7de8001c0804bd9001c5080c80800f6701538080425c6314001c1f551c000608006070dc638802a,
  0x923ac003c6739ec005014cdd400120800dfd043cb8813c080015d017b80805c08007db03216881121631640236080005911979883340804f87007350808a080107b4bd26c8020080247d09aa9c801c06bba4005008000e501433c8016080024b0740b8801408002cf0181f080305f9890000ccef4280106031f14002a01fc380032080017f0177348030ac316c001008114d30004bc800208001c9da2910806608653590000a4808e0816403000288802402ec20001808005cf180990804a08004c10c892c825008006fb002b5c83b0d291ac005808004d500530483847520ac0008d5217c004e08269f9000838800c083be150000a0801c5a8208005c01ccf0006408e8780044080033b01b5e080160800d4f006d748008445a24001e1431580028080035b08fec8803603d0bc001e080085f431df0800202914c00040801813000d8c8024080010708001330c057d0038,
  0x62fd0004258d31c0054080017b297b9481086a79dc02720486d0000c080213510bb48801e042f2c00220801f5100253880142f82b000a00810f1b003bd0800645d7c4005c81ff7c000a08107e700091880c8084fd6f00005880be080048b115a04801a080146b02549880287f6c3800600800eb10d14788230080006b02720881f0080074b0182b88048080316701cc6880420800d793c3a74802a0492000062081082f000274802408045f503aa6c803008005cb7478848034080003b080003d25c4f5004a080a5770050a8800c080002b088b80802a08011d1051b2480c004a96c032eb0cc70018208013bb00700c80460d19400054259a58000604401c0014146204003a02ea100026028474001e08018c1013448804e080010f1b1574805408276b5000a6c808a68ebb000dc12dc98012c080096bbea28080b4080305b001ab8800208046d504174c80660801f9d000aa8800a,
  0x15c0c0001e1af1e4003234ce20016626c79c034208001b7008c70800c080ca37004c98803cac1c40007408030790078288012080aabf0002cc8162ab67f002320841bb500045c80127209780032080010d080010f077e1d000caf74ac0022080d78000e07160c001e0801181007b108034043cf800380825fe50006b8805e08012b90307d481b20a2b35f00000880060800f95001dd4801017a354004e08714310001508056287b04007e0803fe902799880e88328d80080022a38047e436674021e88ba60000608000c70c211c80162b9c380002081cf850012148046743a48005a0803c6b002ff4804408010390061948064084189700003c80f80805ad300b45c805208010a301e000800c01ce78015005e57800920801933000e0c801c09aa21700000c8050080092301342c800608008bd002cc0800a08000c517f5a4800219d4f80012080dae9000e3c800a,
  0x80a32b004c54801208085a5000290801608001016bd6cc802c080563f003b5c805e9dc8f00014084155d000278805e082e6ff0002f480560801d8901190081da5ede64010e77e4f0007801f2400426089add700004481c8080395b004b8c801e08001a3770768809408008e92a150080020330f4000a080007108002d70354a9001e0802159000834802a08000470800065374bf9001e1f85f4003c083273b00011480440829e6d0001f48016080699700081080020800089080015d3d6d2d00220800a610094688036031d6400962430f000123e3d84002a0378180048484488001a098f089000014801e8a27f8001c08053ff003ba080b008000ef080013300ee0100b808007550655b0805c0824269001018804608002571ca21480120215880168084fc510002888018080035b0248e8807408435a90000408010085bb07000060802c08198170018b881625b0d84007628c4b800180800463024918808c05cbd0005434a1380034,
  0x1c4a800462595cc01206f152402363e128002c20617c4027608a020b0000f08002995564000a081de670005e8809e03ed1400220802b6d000a988062083f62f0003048016080067f05c028813e080006dbe80e480c8089824000c0801b9d00232c80120802a9d0092c080241bcc9800060ffb840006080b47700032080040802ec100ffd880362896bc0056d6f0c0030c080faab0000f8804c080006b0294f08018080009d0224a0800e08066970006ac801008002f500c084806e080010d8529c8804208000c7080033505358500485b0aec011a080e275000380813004f02002fac4d0c4006c01ccbc00a20800481009e70801286cf4c002008001eb08009c70076ad001c080a295000ccc811001e94c00160cdf08034808007d3002d48803808963af0000388006080341900100c802e0c2c4000302867a00002aa2774004608007ed5a5550800808000590e7dc08066,
  0x29e9a000126db4c400220803dc9052c08804a059ec4000a08003f1005c10800601bdbc000e0800649017248801e0806727000284802203b14800140950c00006189d84004208007132635308090d310b0001603db6c00145e996c014e080003d07386080544c4e08003801988801da1a8a0c00d8023f24043e106fa80264080047f0904a0801606494400420801c99004830802a01bb4c000608022a302c310803602ebfc00320802e1f06e30080520811939002c3480080800277164ee4803402f64c00362ddb78003e04b6040022080103f09dcc8802408043570159f08018083448300054080740823efd0000c880280800c7308662880180801ec501b49880082fbc88000607cf9400525eada8004e08087a90004a4801808082fd001164808c080033d2489a48066a9d90800760a7310900000c80240f7854003e,
  0x80468d0048108166080044f00560480840221340164080163901550c80105a129c001a0cd64000040207a80042080a3c700021c80da08055b1028100804608c48d900002480560823b9300029880240803eff030e80801258f8c400061fabf000400800b23019890804a0800eb7012d1c801c5fd0fc00200802e5b0043c483b2080026501296082789605f00138b9c500000a080d9f7001b3c801a01d1680082033bac003c080178d2a2ff4801a0802f0b0350a88168374338000a0826a2300090c801208002b31ed8008048c9bf70003c0801183073db8804a0f668c001008002a14058ac80300803fbf00c0b4800208236ed00026080ae90ddcc002a933eb0005259709c003090bf64010402821c034c0807a2d019d1c84f2080061700ee98802005144800120800b2305a9c4805287be2000240800955001a28806827f4d8002e6e2dc40086,
  0x5493400e412647c01bc08003f50180f480120800f431ca02080042be76800240801b590d98f08012b0970c002a08000e3024798803c1487a000080337d0000a088a640042086ce1100004880a88197380222080079f2b17b48122080d513002ea0816e0801ab910da94830a0800b935c1f90815209991c000403f7ec0060080276b00111c808c08001e7018c04804e08247310002f0800610829c006a2b1970000e094922500003480220801fd304ebd0807a2f2ccc00669b74d0000cd213e80018082bc090000b8801031642800a80800abd007248800c03d500000e224d74006a080064dae70b0805a082384f00129c81ac1be90c0118cb06dc038a08005290044408098080f409000370801e08007ed01237c803c081907b0001548072c29f38004008014210880c8800608077f30156b4806e08f026b000010800a06ae84001201fff80014,
  0x80259d011d20803c08082d500a9788024080035f028160809c1ba2c803660800eed002a14802208002835da5d880540802173045690801e080ded1001d64829408000710a4e74800208435e3000238803a02124c00060800097200da8802421384001940802c81071498812408006fb023af0803c07f4b8000208006df3be384801208a2ee700005080460888ae100003c80a20801391004f208014c2a57800a0080021d04fde8801e080008311b2cc800808099af001b44809a0800115045f188038082f43d000a78805a0906dc002a0801f97003e00825808009490049d081b4080094321f888801408000a701c3c0800a080692f004764802a0800067035b38803c08005bf0376e0800e06383c00c64083e800a2114e6c033003fafc0096080084100e8a880ac2aaef00006080275f0009cc803608f2f80006b6a99c00ea080010dce7a6880020d2cf400280805053006d2c80249954e400180c05c40074,
  0x8054910002f4806e348440007008b1a0000e01f924001e3d5688006402bec0001a080b66f0024a481d46f529c00280850ec028a0725800118080332f000450809008004fd67f0508020080422f002ab08010080170f00f0f0823a07c0ec003208022670033b8809a081693f0001148114080017b2bbc54804e0800025080008307e001004a0858fab00009480240c03ac0024493334003008011a100157480a80804fa900170c80c60800d8103dbe0802209303c015c0803413009a74815c08006d3017724805c0814bf300010480180800fbb008b5480281d74ec000e138bc8000c0800595520a80807c099d980096080069d03978c80f006e9f400e601fd9001ae6b58cc001a087ce8f0000a0805a0802da100490c800a08f59800c2080116306d74480d80800da303320c80a0080ac450010a4803c08081530004ec8012082e3cf000828812e7852e400304fc6dc0036,
  0x8002a103339c8050085d2450001548016946c0800420800b2d009a1483928afa1003ca6f8a6c01981c27bc002601b6e000101569000012080040f13c92c8042083a20d0000a8804a05f674003a0808ac1006db0800802b6c0002a08004b10d5ee480520800b3f00b628809e2b64d4000c237de4001c8947d400c009fabc00920ce5d801240802fe70582f08018080009708003370d2ae10050081342d00010081ae01e624000e5fe138006008768470000388012034d44000a08000a705e17080bc1af428041208278b100006c803204175000d206cac402d603b8400034080010f080022d01d53900480800a390bc178800c695a90007202a81c002045cd4c00160801d7100afe08012032b2c0096080005308000895a357100020802b97001aec80120803e2f02690880b2080f7a5000534802a0800355926df08002019b64006c0800c072afa94801c,
  0x8008230e0268808a08000c1069eac800603a128001808002e701cd58800e0800bb7a6088c802e0802417002eb080066dd9dc005608004a9084aa88082080033b04a754800806cd34006a0800b995eb3f0802613e7e4003a0804a0301b990800e08007d300416c80be4b4f0800241dbf500144080085f01daa880c85cae9800f0080e8e100099881c001af58009808062ff0061b8806a1f4c1c005a2f328000e608003f5b37194800408001c900ae84803608c3400024080061728477880360801e8f0105248014080157f004c0c813c5f53bc00bc087865300003480580803f5900c594804a04aef002160bcb86100000480846d1bcc001c0817c95000234804208007ed00a2c0800607cd1c0008080db8500016c807008059b100f474805a08000a308000e923f91100121b54e4000e8000f0003c10c79800c653ba74007202615800280821d150000d8809c0800b470c35a0801e,
  0xc60909000004801e0802b7b0005b0805a08afcbb000074804c0816df300021c8002081bb1d000ee0802a1539dc01085de9fc0006080227f0017f08028081a8f90004e080440802a7300be18810c07b480005408047e1000318835a080195b079d9480204f33fc00300847b75000094803a5cb2f000083c8500009c2412f8003008ea98001c080091d06ecd08044080df3d003f68807e07991c006a083794f000078803e080c1e700025c803a080001308002692723890098039a1800060fceec006a08005f3217b78805a0800c830016d4803209cdc002b60f1b0c000687af68000e08008db021a4c8006034a6005d008009ad059080803c0800f4f009988801c01d010002a081c055000174800c9d62540042080183b0b982080360d145400326569f0001808001cf00a720802e0801a6b00a044801808002e300e01c801a09afa0014e08002b302c8a4802a08000950800161038c71003c,
  0x28bb400066bc160012208023d50b3a6480185de0540046088e49900012080c008002ab161a60809c08000c101b468802a08051d30138b482d0080245f003d4480b0080427301268c803608295c100036880cac6c36c00780331a400f6335dd802ba23ef1c0048080594d00418c805e30be3801040667d0000408004c113a4d880380231f800720809275003844806636495800120481c40024080d265005edc800a2ff088001408dd221000020804608003df02c004800808007eb001f9c812a080032900591080f00804fdb01a4f0804e0200dc005013507c001e0cbdf8003c244f600118739890036008096a7004d1083000806f1700dc50800208009ef0069d48006080763d0002e0805a08bb9b500007480100800119080042500fbdd00688dd99c01180a0d1c00060800a85466ec0803c080003506de188026080039706838c8012080074b001fb880300901180006,
  0x3fbe48003001a738003c0801c8d027410806a3f783c00140e95cc002455625c0040543c3c00720be90800cc0817c170018f080840f13c80012080014b080016723d92500561a8b5800160440ac000808034bb056a1c80060800649005950802208030d702937c800e079cd000483e0780001008006d946dca0800c061fc80042034b3c003808007572edf2c80220853b00002620c1400360803a1506256080180804fbb000710800c080015b08002e3011c39003c0c6ca0013008032c90010808104082d6f10000988360080102b003838845c0c6100002448e5b8000c02d4a000580d17900026080591b0100ac8004080175d10a244800688d9d00032080065b002834808212e718002408000c5599b2080180803ae104a670800608026b300818480609cc264002c26a7fc004e0384d0000a3d503c00323736a80046,
  0x6d9980032081a47f00026c801608088210002888008080003d08000839a0499000c0800c3100386080f601c634000c08012530494bc800c086b78f0000bc803490c8f400540672fc00320802b3300895080e808024f7001a40836608000bf01fd4c81382e3e3c003e01e538001c080e6750038d0803008362210000f0826a0c8934014a6a8288002008007eb004ad88078086b28005801c0c800c0080028dce3088802c081309f0004d0801214b59400060806f5300f760805e1ae1ac00320806a4b003100800601e874000c0f5014000c08004090234f480460802eb1000f48808008028db0ce5b8805212bd3c001a100009d069620801808047c30046d080660800ceb00e08c804232aaa0004808000e5080070901bfb1043e081921300124c8022080819b014e5083780805a9d005fa0804808058df000750801a0802c7700c05c8006080026525b590804c02dca8000c0807f870002a08056081ba4b0011fc8066,
  0x8001f308001fd0213e1029e0331bc0122080094d0038e081725d44f4004e080047f11df6080382a3f70001808089f501364081146bb918002825e768003808003d70048f880400807cf7000378801408002cf00a450803008016cf14a6b0806c08167350002a881da0808d910022f480100801e130008ac80620812b23001120800a1a457c002a080c66500043880484dc3280024080002f3676208048080013916887080f21f8c6400787fa39c002e67c62000028585a4005e303420028a0aa284032408001bb00ed2c80220810cd500270080d2080021d05f3dc80302c9a0c0018080c3ef0046ec8008081047b00047c80460826ac700015080ba080038f00e82c80240862f7d00006c80c608021e501e648800c08009f5004950801e0a2b04002c8e0d0c014a08001fd08e1c880100800fad1beda8801e08006830023c4800608012b929b440803c25e798002a08001f7622734801e02d7380030,
  0x7d208c000c13c374008008059e9001bac80a00804e7901398c809237e81801fe0801b4f00237482e8acc33c01f8021ba40088027594002a06e3e8000c080083f005a90800c0800bfb0427388044035f5000be1d9c1c00780821db70001bc804408000c727b9ec80460800869084990801208003553ab51c80200819acf000104801c03713400180803a5101598480480803541007be48024495354001e2a297000ae08000e908002ab03a89d0086172918002e0a8af3f00000c802408013c300a08c811a080acd90005108012080044f0220ec807208006bb0aacb880060800061080016f034045003c0801c8d0a97f4804408008cb02d9f480285e0df4003e0814137000190801c08002510062288020080062f004358804008052eb000f1880380800301022ee880280800f4f001608811a08007570dcb9c808ac29430012008001b121ad7080200800a937ab7f080122d4bd40004080121f02f2bc80624e7b4000f0,
  0x85499c001006bc34001e0800a970015d880420801e8900fc548030a3ae74021202c0e000d2080ba6500137c81684c6ce400700809e1700024c80f0080315d01671c810e08042e303111080ba0800fb30893dc804a06a7d8003a0815bb900027c8020082f2130002d4804008005cf2d5a0c80020800fb515b8f0800c9373b8008405afb0015001ced0002808000bf240cc0800e0b8e64002208002770067e080021f232c006408000ef14beb48030080a493000c9c8020080008b080015d01dc2d07200809f730011d480600800d8700f94c8022116310000617f03400c0080183b05991c8032022e400006080247d006b748040083121f000054809808017e104ee5c802208001cf13d64080420247140026024a10006408008e1006d08809c080146b111690801e085bfc00a2080078b9bcfd080185700c000080802573088870810201e26c008208000a7780ac88002080128f28273c8010,
  0x80486b00043880120802cad023574802c03537400700802753001e9c803808006a30ec9b48004717f84003802bcdc03360800e59004bf88010080018d011ec880982536b8001e0893b400b20902d51000018801e0820095000504803c0801aff00095480020805b7900a690802203cc0c00740805d5b00373c80820800047080008b447b4100441465a8006408006110024f08050019e50002247efd40012100001f080006b31af89009e08002770a485482f40800577007de4801008011a506543c8044081e29f0001348028080071f0795b4814a08004814dbab880a20802ba30535d48098081544f0004ac80608768bc021c083243b0002ec80720283b800c008019ed003388807208021c7000af4809c080076104d99c80281ad5ac0018cce1cc003c1c83e4001808005d5003a148012080016f012480809860ad30002808002410a0200800c08303f500010880923427cc00220801d411057808090080015bd50ba0800e,
  0x8ba8800120964e3d0000248036080de590004c88008080cfcd000398802290a44c003239140000f40802b270161588018080139f188ad8809215911c0018080035b00b344808202685000560800859010d0c8088080136901403480323d88f00046b9061c02a80813e65001c2481960800a998a6c1880080602a8002a080b1730065cc8054098b24001c02388c00780784a4000c08011c32410d48014746e9c005a1dabc000c404c6f8040a385fb4001c08017cb000e1c8006022260003e085121d00026c800c08008f901e5e48012083887f000578803a0800d2b00114c8020080796700c65c800c0812ec900020c804208aefcb00003881800800b1b04191882c8080062b0111188036024c3c000e08e1be3000040801ccda208000e20e984000a0804d9b0096d880ae082a2f30000cc80020431480070080bfdd003ca8801a082a0e300070c80182176940076,
  0x800dd30022d8805857f078008c080e6cb0052f08024027c58005835b608001408059ed000dd08024950ba800720d151c00a808087dd006c5c805e7989d801c2023844022e080031d863da8835acbc76c000e080994900036880060800b650ce644805a080226304c568803a08009c7012dec8038c4774400042932d4000208000490395f8805a082b7c004e085d4db0001e88052081553f0005dc807a081dab3000170801208003f508004cf00611d004001a9c4001a080093500ad48801e080b0690001cc80c00800dab150bb480580800c5b0221dc804e0246f000320c6604008208001c1049938803807f0880004080005908002d71ca79100b633c12400180800acf442cb4801e0800cf7006b78808225ef0c01e80956e0b00001c80b40803ebf052834813c02979c00f205e88003884d82f00050080063d288670802e0800a85007bfc802c08123d9000d24801c080052905e5cc804e,
  0x8020270034388188355b9801020f4744011e919e78011408001a543c8008404080145900e7588058080003dc8abb8806e2e8cf4001e01fbd00036080101f1db91c801cb1b58c000211aae8002e01d22c003c37d28c000208010e71e6bb0801208247f90011e4800a18c1f80032080033b034a6c8058673cbc005414d234011411ee9c00b6081c1ef0000c880d608921af0000848092080122301a7988072d0c36c003608055e70008c8801810331800581e52f8001e03591c007201a4180036adeb3c000208002f91e8188800a080332f0034bc8044080143300556c82d4080881b00339c80f0080a3fd000a5c809c05d93c00fcc46ecc0014099a98f0000148022183318008a820e0c00aa35b670025008838c100009080608a1830000e080b46500476c801c18c5ac0084320694006e08003736a14988060,
  0x800115080020b012ea9005209f902700000c802a111cc000c8080114500169080ae080280d020e1c82be08250730007a880de01b40c007608000f108001b1041af100022199ec00160800dd50d0b0080140800dcd01c43880420807ef7004d6c805e08000c563de788012080035908006f70047950008080457d03b4ac800408005bf18b0048018210a2c007a08043c702a7d880a0080004f0800053abfb59003c18b28000a4063b48002408003f100f7d08034395f28004e037cbc02b40812f0100038c80be0800dfd00f91881c408006fd00d58080640804847004968808608006bb86f5848294080e7cd0011cc8124019adc003c9e2f8c001408007c300689c800a02b368005c080c365000df0800a080109101608c800c05aa2c0024080020b080038f00765d008608001eb01b5b0804c0802ff50029b8803264328c00405506d4000608004cd8edf2880080806d39012f688022499e9c0008080269f0b8f2480d62c3dd8002685897c00fa,
  0x800125012048801e080011940d634801208008e907ed08801a0801c2b0586348064180000b736b0c804258aef8002c0800277080033b00f62100180429b0006a0803d790011dc828a08019a9000ae8807208906c700001c8028082f7490002dc806608012c10034f8809e6fcbe400a208000290b4668803c021e30000a08014bd01dd6c801ea3e30000720809bf9002a9c815808100c300034481620832a8900008880e80886da1000138802406987000b408006a100ff7880080800611018bd880060dd3540024080041b003afc801601d478004206dfbc008408005ab01b15c802606d3c0003c0833a2500008882e625560c00b40800e8f014064808a08005cb17100080240800463d385e88050080153d004fa880061d662c002808001c10087b4804a08762e3000038810008000ef0d96988018085eba90000a880e03733e80046c2fea40068080743900073c808411dc5c011208000c1080022d148e9102120ca664002a,
  0x80efe1003e3c808208c4303000018800c08221bd0005a0800e0800a7b2b22cc8036080029300a6e8809a02dc0c0030080752500e31c80a4080138b01013c8010089de730000b4809802270c007081c1ec001a080654b000c08802a0faf0c01ea06ae3003ae0800d4f10c7ac82a208158b1002b9080288265c00024080e3d10074e880380800617005fc8801e08007570102ac80041a1bf4000e08def8008e080004f0a1cac80440800bcb00163c80160676380002721ae40030298f4c0016084f8890000a880200800b3f3aa198802408001b7862540802208001a301241480aa47e408018407c3e000b0080033704ec408010080229d11d2a080a83f0f3001e2082d97700031484140791d401aa09485f10000108006091eec00160f81480006da8f5c002c080149f10691c802a2edc2000061c7e9c000a0800047080018d3ffc01006c0a01e8002c0800463003770801c,
  0x80275f00083480482b43ac013415f34c003a89b380011402605805e408049e502cff0801c445368000801c1480018023c78001c0801669000d20801e0800233032424803608004fd0094f8803008008410067c880062326a400200808f3f003214809601aea000300a8500008407334801308c2308029c0810189000ca0800aabae840008080016f08004d50172b5003008005cb3119a480280800e952a2e148032080006b08001671e206900b83248e8000602328c001a080a80500090880d60801a11001e8480744fa654019e1d34e8032208aa5c011c02b064004e110a50004c313fc8000c0a6fe0003608000f1022eb4801208095050001b080924d8e04027a6e305800600800cc710f278803e0805b49000ba4803601d050000a08004c7a8a8fc802c080787700967c80240c28c40010080b6d7003e94804e0a7a600032,
  0x80114500c1cc8042197678004e08c9efb00001c8070c6792c00140805b0100641c809a08007bb0155d0805408001f7015408800608202c1000084802011d3d400160800c91001bf0802a0805d3d01ffec80182a92dc000c0fb34c003204b05000ac0820cc5000828800c08000973a7d00803808000a30964108046080cf9d0001a480d408002d705f66c816e047a80005408003fb14d21881560801a8902ebd4800a1425d8072008df8a7000018802a08024190f0d5c8012081d3f50002a0801408016750010288040061a88000629ad2c003c08002cf9f2de4803e04cbf8000a08001e708002d703ff0d003c087da7900003c8008026cd4002a09288af000028800a0800c61001a7c80a208000b30c76b0807408097490005a880700866b3f00007881023c6f3c0002b3ede00054080074b02643880ee3f16bc00020b7848001208018a700122c80e208017d5004c50801408085d500dd48806a08003a10a293c8024,
  0x1cb228005408053fb0026d08024026838001e2bc3a400240e3cc4001408030d10037dc80ea0806dc3000c9881620500bc04e60989c8001687678c001860a59c001e084f6bd000060806608380170000b4804e0800851009e288006082602d0000e480ce0823eeb000370804808001eb00b080801e5972ec002802f0c400320832b990003d080300833f8500019080280709e00002080c51d00061c808e08001b1336fc0803607aa0c002a17e80000a2245b8c0012080264b07b228803608000fb08001af0631d5004a0800d79503eb88028d1461800480801a35001e78804e0800cf700b63480d851c51c001a049b3800120847d25000034800c080013308001b11a27b5005e5b7c40000608003d1c34254800c0344940006080108751cc9080500822cdf0004f083244395c805b6091a7c003805c15c000c0d6bbc000a080079f18f4e08012034b0c0008,
  0x8018d70011d0830e087ce2300010c81de085ba7500007881b2080127100131c80d60c22c8007426f600001c08093950001c8804408021c10baf4080640804dc9007d28800c4843e000a2080625100264c80084fc484003c2c6eb4000601d36800480803091042ba8800a08146f50001a480300659c400203f3be4006604577800dc020040017a080033d00639c80d406955400160822dc5000eb880540bded0006808001f7061b8080460800a490fb1848032111d300052c59ba403da080061f03ad1882dc080011903ad808034583cf80012080191b009fcc80060800c77050e0880200803c0100458880180800683b3bd18801848c838004208029f30008e480542a71d4003c080033708d0ec806008035bd034fc4801e1a22380010080145900a1b8800c084be53000030804e0db98400908bbb3400741a368c001808063c50009148136080101f001050803c,
  0x9c1c900042110a3400ca5d50e800e6080613901a914817434401400841275d400100800c9100b61c8012080673100136880360800a6f00180c800831beec01e40800f0b5f1714804e84391800ba08017b3000d1481289222a4001c083f69500006c80620813b890026988064082fd2f0002d0803eb73184008e080060d01cd58803c1a4c60006c2dcd38017c08003b9b7091080c02cec1003820d971c0026081a8a300050080780804067030d90800c511208001601a6040072080033502a04880140800223349ac0804c7bbc28006225fe74001208000b5080013904f4c1019264d1f400420807bd300299880be175d6400060800aa918b0d0800608038a700288c803c080377f0008ac8044080006508000e31b1a6d005e080c18d006378810208025e102dec4810e0830af300016880140802dc70208008030bc0d20000608824c000a08405e900018080ae08011d705d3b4802a,
  0xab03c001208048cd000ac881bc080166d00150083da080c09b00035c815c47f4340006c86678000a080f2bf002c34803c080163d009f6c801208766030000a8806611076c0008080052701495c800c229cf4002408001eb0c218c80ae01b8c000a8096530024464ab08001a4550e4001e6c3f28003c080060d03cb80802a2e63b4001c990024001a0800de51d0cc0803a0d9b3c003c08006c520d6fc8078b8b2dc0096080b2d3001998800208013f91b430c800a080af33000720804e0810817000774817a0d917004aa100002b0db48c80bc0301640012024860000408001a30120d88080065fc800c4080005908000c1049051015e480dac001e157e38000a03b52c003c083af810000fc80020f3458000a65f0040012089a891000030807ad3a57c0012197e78000c080015b0136a0801e0800359015f7c803c01bf4400de,
  0x80039700cc8880c0637a78000a019b3c003c08097c3000bac8030038f7c000cb1810c001e080051102a58880a80b7d68019a08001a5020b3480520800d1f00c1e081280cb6f00100080059500363083d8075a20002c080048b111c988012080122b39632c8046020e6800447e90100022b7a5540008081249700017c800a080006d08005a7037fc900149ffc40000c080ecf5000a88800a08f0da50000548012044f7000026699ec006008022bd005434801679e7800020192c4000701c6020019401ad68025e01cae400cc24e3ec007e022b58004e082969b00064c801608019811bc72080a4080269f001268802208052c3000f54800c08064f100039c801a0800c61095df88070081af5f0010f8806e0a340c00c40800a750065c4808688755800100805a110186d8802483247000440238a800101bb6b8011a080060d0057e4800c,
  0x1d80f8000808007bb002cf8800a080007f33b4e4809803ea4402160228c800761165140012080e2d9000258802008059450109588084080033d8ff80080ae0886c1b00002c812c1150cc005402b3c402b008006650192e480140800337089c2480a0080074f6bbaac8086080ec6f0013f0802808051cb001c80804e0307d4004804cd34001a0805c0b005d2080162fcc64002409909c002a2226a8010412c190007c0910e7b0000188086080824f01675c820a03d2980252463c94001cc2b20c000c08004cd018abc808a1fcb30004e081d18f000d5c80361bb4d80056085a3ef0001048058032b5c0084080d65500102c804409c470700001c8082081d9ff0000d881be080813b009dc481540806b930005f480380801d090019dc800a0876ba30000f08002020ca400060800e17070d80807e0804db300085480101a285400f2080789500388080de081e589001244807e,
  0x65de80048080a5d900048880be0c34ec002004437400101b63fc006010d9dc006007a184007208063b30148c8801443d1b00042080015d0b0644802808000530770c4803ec379a0000a0803c1f01083c802609b140003608033a3081b5480045c4f3c000c024dec00361cefd8005a08011c500fe648290080079f01203481982025dc009c08223cd00029c812c08052ab0007ac80120800dfd012050801077bef000420801885000dec8012090798004e08074e1008afc80840800b9b001f44800c0801df900564c80180c2dfc00eaa83be8001a1cc6dc001618c5b8006608016151a838c805008046010003ec803a080c8ed0016f881e20805c050013dc814208023c905ef808012080195100d014803c080193307548c800202a220010c08013ed00cb888038080052f17a158808e0b44740174080025f08002a104cecd011008007f70067c4802208012b90033f0800c,
  0x8034bb000768802008003d10594e88046087a14001e08000a308000b50278d10188051500001653d72c003263479000360804625005324818a08b6c41000030814c0801d39081ff8807c0800c954ef72080540800a93009cd881fa080fa5100310c830605e258000609df3400b80f9c3c002a080048b074da880500837cf9000238802e0831edd0001a4800e6287300012080055d5f25348048080085f01f00c806a0365880002040c64000a080bbc90080d080c608002cf3bcff4801e53e78800480800b9300712880300800377331008800e30bce4002454db34002208074410011708024046ed80018080009d04e4c880380800655002cd8800447a120005a324ec40018080285d025b24809208068ef000c28804c0800083080020b03714100da085dc85000224844216798802f008023b10058e88004080109102772080060800acf00182480120337b00090080033d40575080203351b00054,
  0x1c13c002a508c300024027f8800040800e95051a80808a080009508000bf03147d000c0b0724001e0816169000738806e14afa400301a5b3403dc08001c11550f4804a1016f00088080d5ef0007808072080038f0c60b4801201a238005a8b2c9c00560e51f8004802771800040806fb5016c8080d867755000c808001cf13ed40832a08001d320a38c80fa4ad2880012080071f137fc480020800d69288f70802a0801a170b75bc801608003c700a2f080260802c77002cb4800c0802e010004cc8022080011b2f03e8805c08087cb0011308120080076d002bf080ca094f5c004408008a52289748124080fe690008348110080568d003db480340800745002604801867d1fc0036080263f0037f8810a0314bc03723e26f0001c08002a1007b18801408000e50553108016088b06700003c800808005510041fc801615943800543d5b40001e030bf400304e94140006,
  0xacb91c00dc08000e5155f7c80b6080030508585085080800049080011b060cc100c608004cd05874c818208039950004908022080028100e5bc809c0800377279a2c80087edda4002404de24005a08222d30009f880ae178934001c080035b0800445013075004e0c6eb8000c020b2000141c0778007808008293db148801c7bcb10004208026350ea4ec801401b49c00d8081fe8b000cbc8034224d9c01dc0802fe700354480365c6698027c06cd70001077b890010209023a7000024802094469c0010956064001e08009d906f810802a054cb400140800abd23350481fc0812eed002f1c80320e729801ae022bb40192080b5a3000318808c08003fb120380800a24194400143c241400160d7178008c08085f9010d00801e08c389b00001c800a080c3b500297080305f643000a80800925469b00847c1118a8000a08043a500366c80561a6b180012,
  0x8038b7003b208240122020004808003350088908048021b800052080098f134184804a081f2a90007b8800c0800f3109d210803408000b308000b5016849003c08021350008d0800c354e8800620800a3900aa6c806402e1dc00303d818c000e08002a1059a708030080031d06e4d0802808019a3000a8080140426c800b20800f470417e4802c08016390074bc80b8085a7b10001d4801820c0ac00420c7008007e0373440126080944f00435086860800a1f69598c80e80e6ab4000e0824cf1000128803c0801ba701244080586abed00096080009d0173c4806c047f7c001803587400083dc7bc001e0993865000010800a20f1e400206429ec00360801c3d02e91080040802f4b0006d8805a46af4c0008080049dd84424803008008cb81051480220800f0d0053a08008080105102b39080a2080667d0070ac806c46c33c00a8080195103e8048010968904002408006bb7283648104,
  0x58e724001c0827b830005ac803e081408300032080486e305001427decd4007e08001afacf8f0808008046c700f470804003afb0002a53fa6c00560808fc9000370848027f350000a0800f4d001614802a0800e27007128807e08045770008ac801e080017f0c7830800e0800cb9083804800a08003f10621c0801a081ef6b000514800c2b634c051c0802c2f04e05c8012042008004c080165500be80801204542c001205f118000801b77800600801d5d0053f880760806859005e8c80420800035080022d40ecd900560d4f14002e08728ed0000f080120c020400480fbb4400ae0379200030080073700678080300835a530001e08036085daf10000548038080062f085bec801208001f3024920802808014bd065d908090082801300009080ce7cbcd40004112464005a0814f4700046880fc080428501d8e081d602a9ac0082080039700e4f0800808a5e0004e0d352c0372,
  0x34a2800c008003d70052088134196e700084784498008226a444002a0800e6b0ac230809e91d354003423c8bc002a07f27800aa4d8d440028089e5ab00006c81d6cf4dc8001008019a9002e6880540823e550000c081dc0a2b980040080061700f37880060800e7d01566c803e10f60000100a97a00002080380500f71c802a409448000c222a100064045228004417b0a001aa0806b5f000cc483cc08001a54e064c80fad4f1c000020800eb900322480280f9c0c00660805deb0002a080120805da9000bc480320800bb90059188058810768018608006cd01a8ec8230083de3d00008c80c00a32bc0016095490000e0b9c7ab0000048022080041b009690800613350c003c08007c3d49de4809801cebc003619739003280800347089700803e08000ef080019902e8450028081e61100069c8072183f9000020801ce1104c44803c,
  0x1aa18000202943404cc087b7c000c080003b2bfc4480260800b03055988806c17f0900174080538f00c5f882880800d810015e8802a0803b110538cc800a042db00018098b8000ae0d682400381e6094000a021060000604662c00080859dd300013c8082080f7b100018080a2080011bbc2c44801e08007ed002d00800e08031a900168480040800d87003edc802409459bb000024804e08018d70128588098081612300141880820ab60c006c0806cc700813c827629fa0000501a06e0001233836c000408001c90091a481040832bc300016c81720800a3d0ec598807408033fd015fe08198331c30009a0b420400620da138007c08012df002c408006080122905fc1c8086081a7d70008a88046b35c44000608024a1005eb0803c081fc630001688026080d03d00092c804208e9d8001008395cf000348801e02088c000e0800313006610804e080e8010003ec820e,
  0x8025f90028b0804208050710022bc80200800101c0d924806c0823e43000bd480100816d1700204c82121a9dd0000a0800d817c302c8006946470000c09adc050000188014537350000a244584006e2905a0002e080048b01790480020c3280000a78909c003c0806e9f0007bc800201cd30001614bbcc00e0386b7c00a60800de70043c881280800295785a2880be08012410aad0c800c641b740014080112724f91c80120802e6f0007a880c0080130d0c3aa88412080116f11ecec81b26fc88000b8080166f05e590800208028ed00057480580408840012356268003c08000710b1e408014091ccc5000028803c0801159095920800c08001b74cd048802a08019150077b480640ec6f400360800067022980803c044a1801be081002d001a248012080189d002ac8804e0cb96c00660800fe903710080946fb8c80012074c0400060808fb3000198804e0800fb52184cc8012,
  0x3d854001a2e36f000040801d7503bce8800808003f100bfd8800a15ea540032312d000078080127d0010d081560808fad0079fc8216025c1802ca127e5c029a40fdb000d20c4c9400060775c0002e04b654006208028210008e08016080092b005fdc80180803ea10021cc802683228800120800b6f005924800a59a9c000c62475e4001e8c440800020c1b4c00520826e81000150802a080092f00207c80367ef390002468f92800120811527001074806c06e154012008014590143dc802017636c002208c4d0f000018804208013450348b4805c06dab4002e08003f1021ff08068080015d03e2a0803408f4d23000018882a08010b1555854801006f57c003e26e258002a0800641022e1c800a13986000180dccb0005a080f79f00042c80020802077003db8801e091eb970000148004080085304407c8008080244d01162c800a,
  0x800d87010d1082600bb9f000407f569000140ce788000c0800557005290800608034570099d48040146de40018080000d17fb8c802a0801b25000d20802a277014000608000d31b7bc080ae084a3a100008480740800a9346be7480604bc94400120801b2300d3a881840800a6702b11080a84cadc000ae507654011633add800640800049080026b2f94f100ae080025700615c81fa0849e001ae080087138d11482a20ecf80001c2995f8002a058254001e031c08004a0801cb500140c800a08000672e161080360a2916300000c801a023110004208091d90024648042080121d013f888012080a913001ea480a208001c17738008034090a285000048802608049e50132f48084b94224004c43cb24000601aca001263deedc00780802f7d019efc80363953e800487267680008b1a028003a0803e63051edc8014a72c54000c08046df002a148070,
  0x807db700a368803c02f43000320bb1240046080281b02af608044081bb83000098800a47ae1c00780813b9500303c806e0805e2700b84883ac080001db16c60808006f5e0000c08026c3039068801c0802441006f908018028020000e15b6b400421561400006081718500053c815472d56c000c08000c5080014b055be5001a08000fb08002c50641c100241289080006080020b02d71c803c0554240034052f2c002a0803ff102b248827c080193101194082a60801337000d44804a080044503f620808808003f542dcb0803e08001cd0a2c4c80360801ad5000b9880760b9214000c0866361000024815008001e701c7648008080810500022c8066082ef7f000208801237fde4002408003590046c4807208015d704c2c8807c08001cd2b4820800c081ba87001db8800e0801867001dd4804858d6e4000a03acc803320808dd9000af48246b779d800ca49307400380800095b2d78c801e0824f650005188034,
  0x689358005601ce1c002a0801ce1003ec8800c0801c330663408012080025903b834803a04ed68001e0812f2b0010a4801402acec001c20f3940086080384b06cc80800c07d8a80040652a58001a08023c50f34cc8010081400b000dd480023ad170001c080399500a75880140816933000370821048ea5003de08076b501799c80540800407003dc480b4080006504fcdc80ba0801655061a50811a0aab7c004008001b1270f0c8096ac4eb000061217f4000c0803f910019bc807a0210080012081474f00208c803c094b0400060815e210000d080525f2224003608085a5006d2080540803dab001698800c08000d301e5a080480dac100044082834b0007a880580800f4f0410e882c60801ef7028f7c808e08005ad004a10806e17ba2400702b1b2c000608004a900c52880545a6d8000781130d001c40321f8026219b03c0014080b05100037c800a,
  0x8000fb04ea2880b4081685b000700800a0801a23000f2481100852499000154804e87fbf00004080135d04e0d880120800125106e54801e080629b001518808608dcb8900001c8588ae147400900394340006053980001c08001fd00f738800c2d8250002a398ed4001220000052d16c880120865a9d00002480ae082daa90001c880060256a400480268a4004e08002b30e8b00800c0800a13181398806201d42c00a208001cd0a6ae0803a037b9c00841ec0e40048080250103f8dc8012080006108002870b0a91000c0805b0f0015d8802a0800301024fe48036066fd800ba080010d5f4c8480aa0f45d000181052e000480813dcf000730802808000a70bb800808008005db015500806a0e7c54021c080348b00e0ac860e081538b000bd88004080044f080046300e911000e13501c005208002090820b0800e05ec1c009a0801ebb0cec40808a08020ab09f90c805c0801e01009794805809dcec0036,
  0x80844100481c800a089a1b7000078802c083235f00007081b6080144d00443c81d808077e9000594803808032ad000604807c08011a104a004803815b60c0298080035b0593f480260800b57333700800608036bb004d5c813214347000945c2c0800d422094001a208017330009b4803066cf2400480601d40006080077916de80800c080009d049728800208001190d90648010b329a4000e04e9980058080013904bca88008079f58026e080039700981c80b467f23c00027cd320005a0c87e47000004801e0800fb50418d0808e02fed4002c080296f00098c805e08004a9daa900802a398a9c037e0800e1d11271080020804bb3004934805a080a17d0003e8802815ef2800200800a7b7b6748803c052250003a4e1164002a19af8800d40800277044080810e08006fd22769c80720820513000680816c080025f080a7880bc021070004808001f70093e08070023c40002c,
  0x1d9ec00220806c730005b88014080042d029a808066080010f027f8c80c608033470007e8800a021b1c015e091c9d100003882d616477c0126cd2b60003a08046c00260b896000ca08001e700fbf4804a08028bb01ac38832415cb50003633710c00302567140034080004f080040f03e1b500061e1890001e080065b002b44803608284870002e8800808022090547b8809a33a7940012081c80b0004e08024019998002a0800f95222b94806615d008009c08192890000c080b605936c00a2080061f080078d002ef100ac5f0bc801d039d5e801440803509076e5081840800097080019909d4b9019204641c00b008001bb72b644800a080005305acf0800c100015b2360b8801293c39c001e0807ce50015d880140f095000e208125a100089480080800cc700ce74801208000ef06551880300820ec3000418813c171300003c08003370800373023ce9001e02f2a4001808001cdc552e48020,
  0x8002c508002ef00597d00ba0801145011640806c7767d8000208004551c9d84801e080195b001d188208178bd8001a318ddc001e08000bf06d448801e0a34e400480800dfd0036f482683ca6bc0050aab804014a1db768008e08838a50000b4802a024258003e0318ec016c0800c6100e3f4802c4ccd14024608000950b47f0802e1677cc00142461ac00767cb9c0002a01f5cc0032080401b002eb8802a47081c000a8582a0000cd679b8005a09dfb3d00000c803208016d301acb080100801091038e50803c080018501024880f267a2fc003a08000e996ac80802c080214f005c3881c201ca8c0162080146b0301a0819c080017b3cdae8808a08000e95d7b24803c053a3c001ab7006800780800043080049d03d6b900221ad8f4001e029898009c506ac0006c0800281018be8800c38b050006233f41c00ee080001108000ad14feb10062,
  0x800241175968801410eac0000a08000a702202c800c022344003002850c002c08072430040cc80160800a5709ff90807408015c5000de8809a126b34007e030a98003008019490028f8802c08008f90037608010088298b0000c0800601dbbc003c080060d00375c80f60b04f00378080078d004aa0830c08b2e7f000018804a0a768c00520801b2f000e7083200a387bd000010801008005b300663080080982a0001002d480002c080b1d3002f68800c0800043168410803a22b33c0050080010108002bd0163f5001e0a8c40003408001a50440e8803208164750018ec802a080262903e5a08006022da400660802851000e38808221dc5c0008109c5400e208013d9014430805a0f83c4004a1dbdd80034cd26c0020c083776900005882440800f53003060828e02ceec00187dd9fc0006080e6e90004c8805c3669100012080017f19051c8072304d68006a,
  0x96815400060800d69006b708068033c400070080010f00f1e0858a0816ecd00016c82c2080033b7066f880186438a800240b8b30008c080899b000a1880181e3ba80040b64948000619abbc0024080017f3989dc8026023f98005aa06d44000a08002e346f9e08098117590003a080029505ebe48012083f2b1000078804803db48004e0800233245f7c805c0a438c00840410cc001e0802635020c90808808004fd050fa080860b93adf000004803608018d9001f58806679b47c03d808001371afccc827008104ed002b1c800a08003c73a18988018099558005a0d6f8c006008002f5029b1480060ef868008a03bb74005a0c84c0007a07faa400f608028750099208012080ebed000374801825792c00b208039910004388030024498002a0800515032eec800c978a8c001e08001510800755013b610048080010f013d1080080800aed50a880804c,
  0x1739d8002a3c265c000c0999f4000c08085630039ec803c028f0c005e081ae51000210802c0801727000cb88010803a48001407acf00006656fd4009408008a520fc3480380807c1900172c802e065eb0003c080003b0edc48800e08009a900190c80340800355013d1c800e0a96d7f000008810e08d8cfb00001c801c0803c5301250481e00801f7b0448bc836e0801093312338802808004cf010f6884505374f800140e5f90006ab9cf94001e0800905003de0801e05a5640026080c457000178806608001df0a3e44800c0800bc30012c4804e089e05f00002880341a0af000120b787c004a080ae2b0059488022081103b00159c8042bef530001e080002507ddb4800e0a7d9800349f4110002a1d64cc00380800bcb11d1848084080017f0ed364800408040f900573c806008943b100003c8018a27eb4008cda5f6c003a08002cf04bba080081928f0003a,
  0x3a7e4400ba08010c1061068823a080105106aaac806026c73c0032c0a52000060b773c005a08010a30b8a60801208c78c007208005cf0101c88016080097708d114802657e920001c08017f5027d088014080035b03ac00800cd5eba800160e226c001808008530127a4845823a44c0012082fba50004b8802471e15000066407bc002a11c17000b2911004006e251cf00040087880b00003082ea08000b508000d3261075002a054848002a08010fd0a2c7c801e06eab80064700fb00014080010d01ce9880101e151800c20803cc7011f5c802e0ffd98004a01af84005806cfe40026080a175000398808a0803a5102a794800a4270b0000c08000670c0be8801e180000bae8094c01e0800a7500bd608012127bfc005a0ce4d800020800083048a1c828040d27405dc0756fc00cc08023d50bbadc806c0824c3d000354801a,
  0x2e5840030056a3c003e6882d0013c25a148011a1270d400260809f7300c968803a2f97b4001e0801ce1000f48802408056b1001ce080e68df1f4011413efd40018082dac100007c801c0805df10020f480320800e3535dca08096080fcfb000194806408010e700806480247de494009c08001a50c9f0c805003670c01980379f400ac191b1400440802ecd01f88c803008142750000dc8468c4739c008e080029300d110801e08925750000b4800c08021e900c2f4800c7e71dc005441b01400922e1e88007608083dd001f74806e356170002a12593c0012080340f009d48804608001cf075924803c080413b0451a480d4080071f0155ec802208ec5550000488020080e5a3000208801278719c021c08001eb1d2aec8006080061f00d1e08088029310001e068664001e107c28006621074403a2080069d2caaf880c008020ed097308804e,
  0x800a8b004a48810008148a9000a38801295dd5c000c260de40024080652100030c80180818eab00020480180800e350089ac80022bedf00046080aabf0004ec802a08002c507491080060800355036174801a080139d036a30800a080541900063c801e08005b305fac0807e08008ef0871a4863e0821cdd0001a880407c4cb8000205f8f4000668bbb8002219023c000e0854b7b000088800c0869c00046130b3c002a080083f01206080200800329080047f006f21001e08046c700361c80040800f073058bc80b408013f917831480960802a890169988188082538d000e38810c08002f92f44e08048032af0007a080457d009eec80767bdd10009801d9000048073310005a0b8849500000480c604d23003165b1ba4021808004d5005cd4800a0995400014032a380054080ca250078b08028080035f0179a0803c026988003e41d7340046080ce21000360803616bd740024,
  0x85257f00017c802216cd88003657c3b400380802f05000d04808823b02c00260803ba7000470812608025f90652c4815c080a15300bdec80b808a9fc00121180680002080d3a500083c80041a7ef400b41c01dc00660845a2500007882fc0801e8f000b00813608041110010bc804208002e7080f70803c0804261017fe8807a48db4400c008051b90321dc80060801ae30e3968805872514800f208006ad00481c80120801b2301b1a080700800d1f04f380808c0202d800b20853fbd000264801802a2640032054bb0003c223a780070080156b085ab8801e13a784001e08000531a38e0807218ba24006e156c2000840815c730020f8814a080694f00aa8c821609e008012008002e700ad78800c0803a6d0117408006d20514005e08002f502f9e8805a02d69c004e08155b90000a88012088cff900003c801406d04c005808ca57d000054800e0801945008030827c,
  0x3d386001a608002a5080032b00c0950028080335b003174808608004430050a8803a080011b3f2454808c3b4b5c003a0805a29002418803e2160ac0204081c1450000ec80f6069f6801d40ad7e0007e08068d100cac480540801f91000b3c806a08158c50001c8802a25121402ba2367e0002a11ec84000a080abdd002508800c0aeae0004e0803b81001a7c8002070fc0005208024d9000ffc803208007d31690e880041e621000780802ee7002ac08042714dec007e08001df08002cf015541005407eb280006088d4c002608000e903a94080520ed9540012d74f48000e30a5bc0028aab9bc006c08001bb080026500fce50048082d175000054808c209a1402a608001b12f0bc082dc037678006a099196500000c805408001d303bf34800c09e20dd00000c80800840a7b0000448010048c54000c080e35f0008ac801e08000e509678080440800fbb0027c881247aa3f00032,
  0x740a4002a0801ac90aa68080660811fdd001fe480a805803c042008079a30003048444083c2830000dc801e283a2000160750fc00980802b990646fc8040083ec89000534802a08120f5000c30800c08f85d50000488012080002b0735b480120831751000090802a08014210052bc804470091c002a08d0e0000408d79db000018806c080003d080041b14fc4100085d8090001827f280004602d50400262504f80024080847700416080160800ac10014dc802a0595e00048080004f032bb08060af61d00008086780003608001f7007cac817e1286b8013e0d356c01b89aae4c003a080387d041c58815606b3ac045646c860001a05935c00245151a4000a01b6300008c6efc0003a08013af029e8c80ae08089d1000270801e090af21000024803203a8b0000608bf87500006480360800e87010118800626249c006c08004630113cc800a,
  0x1d5818009c0805411013dd083b408020650012a8803204d6240226080214f000ee8814a01ecfc01400800029b8aa1480e80800be90065f48048080023b1592c48012080855d001680806e12da2c0036080076d16427880062e61fc00400934f17000024802c99f1e400540b35e4000c08006cd00307c804ea3e4d80082d299b4001e021078004e0883aa700003c807a080022d08003cb017309001c0e3c1000c27c1a44000402c2d4009891dc8c0262081b0370002d083cc080b39b006df8821ece107400120803979067b58800c0893eab0000e0802203bc34000ed97800008a01e49c00728d0278004c1d0010000c1da4c80014421510002e031d7c001a4425e00088080312704ffb0801287273c00180800a6101428c800605c550002407fed8005a0800ce56c62c480900800ed1001134800e08024c50018988012,
  0x910fed000020800a02c46c001e08046010004508012080023b00792c803e0803a2b00053080649bac18001208002cf1b1aac804e08010f133679883fe7e39ac01fe08018b9002b70800c3053980028627c78000c080321d00f9f080084ac320000a02370c009c089999100002480420800137080023301221100542faee80018080028d009d98804e0c1944005a08000f10660a880142e388000540898ed50000f8801ea0c834001c08003df00c6b4800c0816a1b0008648024338c7c0018063a8c00d208025f70012f080540809fc1001218800e06d12400660800ceb001a2080060807d0300148c800c08002510148e480a002670c001208e1b2f000078809008008696905e88072075c3c005402a894001a08016d3000f88804606cd5c000e08018d7000a10801c0237a8005a3cb43c00325e81c0000c087d91d0001488066163a6c00d608006a30175508024,
  0x801727002934800612e86800900800bfb02dfa880021ebad4004e08b634500006880241f64300028023040002c429ce8006401f2600078080036d00c630803e1894640108080e16d0001fc837e06c23804a20800bcb0258848020080bfe100139c800404692c00320847c7d000038810808001c9052e38805408bd16f00008080120802c9f004204801e0800c770c4ea0801c0800f29000eb880024f4f0c000452095c0006100016700b4f0804e1694040066080871d001068801e08074a700021c807a080efe90009f8801608041bf0089ac8150080a111007ecc80ea020988001808000d33a80d88006080198101a6ac80081b1e1400fc8a7984006a0817275000780805c08006a3008b58801c0f195000fe080132707fd7482880adbf4012401a3dc000808011fb1a08cc80c40802051005484812e080035f08ba38815c91e2f0000c080ca750001b8803602c19401b6,
  0x800bb705adec806e02ba3000a00800097080011903d8f1000e07a054002a0821401000320805420ad58001e080015b0633a485aa13b5e800a405662000040800301080032b0069a90044080022d01dfb080460800bdd013344802c1a06cc0136080118100d680807e0800971081204805052ad14008a130490000408055f3013518801408456fd0002608210081a869000280800c04a408000a0813a8100066c802a0800abd12ea008018080041b07a1f0805a0efc4c000c08141110023dc80204cc694000c0467cc001e0ea6b000ea08299090006d4803c089cdfd00001c86ba7391f0005408007bb0821d8809a043344000c01b774002a0802b990006488012080006d0289ec806c0edcfc005408006df01cecc800601f878001e15614400740a660c00e2080092f006db080365597c40018246fb400380801f67055e2c8030348b8c008aa165300016,
  0x3d71c4003c0d1dbc001e08003a101029880340807115003ae081ca0804aef009a9c8028080089f172f8c80a2c86b38006008005ad00c70880500337a803a80800fe900f238800418a680000c083928002a82b9e40368061de4001e61ae4800220803e4100456c800e08002d789658880300800acf00b518800c08002a508003a9007bd1000c095e880028080b449000648800e73d194001808ca7c006008001a529b72c801608002395c571080c60814b7b00381c80060821e2900046880360c6684004207114806001a2bd8026a08019db0019d4813220b650003008166e10019b0801a330d54000c586c7c0036080062f0026a880180811975001f28805a6e3f2400540cb2a95000004804e28000055907b0c03610571c002405d99400220801d230ce538801413915000060804483030e6c803408cad6b000024800c0803209001aac801228bfc0002a,
  0x80247900571c81020808735009e8080e20b910c002408084f1000a14800c045fb4010418962c022e24a478030c080240b10f360805a080159707a5e4800c0802f090007348076457ab8000c08007cf0f84f08030080001d119a90802008015bb01dd1080a80823a470000a08018d0c610001cd4ae8800d24845240024083e42f000054800c080654b0080ac806e08022a302cd08803a080085f0052148006080046302a31880187bbf28002a45e64c002a080694f007380800208013eb28294c805e070a40001421962802bc0800469037c2080e00878047000020801ea80554006a0800ceb016e3081da08726e500008481a608003f5003950801c0cf2b800e40819f7b0002d0801e10505402ca08006bb002280803208000c51d9f1480060af2d000181776a0004e745a84006a080022d071970803e08003ad00d5ac8012325d90000c08680b3000028800408009e300ab30801a,
  0x1af16c003e0242b00010508650001a51503c007c05226c0168d9fe0c015607a41803c208563c00a08773d400140754dc00300c0224000c5a8e54002a08041f3026f50802808006d9a5ac208018080ea4d001d70806608000d301f464804a01cf90036c0806efb0003e880220802a8900543c804208001070582f0801427fda800a20220cc006c080657100049c803a020ad80072038f34002a01ddc0001a0802dd30025948058080138700528c80fe0771e001320803b8900307c838e0583200018080093526b3508002022c64002808009fdce6004802408005ad3d2804801408000f101b184800c08002ab093cdc800a08005092da2c0800c08033f108b09880500ca708000608006d9002ecc803407c01400981b8f74001c0800ce5007524805a07daa800240965d0002c08006bb0b442880d00800d0302bae8819a,
  0x85a4f90002cc80be2a3120004e31608c0230080477103da5481840873925000024801a0805f4700065880c4040ce002280801b650108f080ce08005030383bc80e80812ec90013ec8030027ffc011a08003df080050b00e79100c21bc124007e11e9f0001e08041590088cc802208005810161d080060802d4d0a8264801e23836800440802c7700274080f0080ad810001a0801e080422901ac74800c5f0884011808001c908073c803e080368f000520801007ca400066650b44021201dab0021a0b2e9c0024086ddc300005480382571140048080485b0007f4809408f13a300003c800e0819ee9000470807e09b58f700001481f8080fd0d0000ec803001e74c000a08007e1008010804e080d81100065480120800ec300171080327f582401f60800821009ba0805c0800bc3004798801c0e79f0001208005ab35d594807408008ad016b44804e0800d8b00fb98801e01dc8c0048081db250008bc8088,
  0x8015b501d6d880300804d9b000cb88058021d68002c08007370aab7081180809199002400801a080061105d23c800a0800c6d00dcc8801460df10001e08c79400700800a7b0bc844800212b95000240805123020be8808408008834bc6a08030080075700244084c85ee5500204080015d409688806c08002590089908006047b0c001c1a50740006080163d071a0080ba082c1fb000054803008a17bf0000248026080a0b7000320802809f8d0000c9b4f780084a721d0006c02f748003c9790e0006008006fb3880208024083dabf000048801408008e909b47080102d0e10000ca19ec80012050c94001873016400080803775000af4803a0871e0002cd2a4480058d1bd280030086435500007880120800871d76e44802a08007b54899008030536b2000243c4ba80018080159b0030a8805a08982bb000024800c0800ffd0eb88480183fe8bc0008,
  0xa33234007cbbb98400189a1f4c005a0801795106320803c6ac8d8002002dfc8006c080121d170b9080060802ce90bb0f4804c0800b99001af4803608017b3024780802c04ca98008808005a76b33b8802c08027b3006340812408001c902fc88864e0305dc01e8080b8c1004c1c801e02add0003a08001cd0989f480140800ed10c998c8016081514f001b18805a1668e4005a089e95f000060801405fea800300801f1b01ffb880400800c91003828800e16582c0004080279d07269c803806e6bc00820d770000020800b47004d6c80361547f0001c0801b3b002d18804e35ceec004408194c3000b5c8088841a1c000e085660f000128807e7a345c0042216bc8003ab3e0a4024008014210028ec855a57f02000060800b93098cec800408005ad1f994480120825015000108807e08010390059f4806e08033ad06cd30807c02cd48001e08027af00267c8002,
  0x82d72d000a808084081eea700007880f20800e210050a4809403e10c000806ace40064028df400020800de5270970803a02e0d406ea0820267000558814a08001af03cf248038080755f002e3c80460823f830001c8802c080285101ea60801899dff0000a0801e01001e9c80202e21e40072037d7800340812ca30020d0800e081684d0014e48028042264002c090311500001c800c0e8ea400d60be278000e0fcf2c000c080b9ad00445c801806434c000a0f44d0006e081abff000484804e0314f8007e09e18c000c0800dbd0032b4805816f7ac003e27981800820801aa7002e2c806208317000721c697c0094080085d1d3a6c82066059f8004c08005930620a083aa0fa5940118256bfc001e0800c9d0d51e080140805227013028800a0800b15283b54800c0801231000c24803855643c00588a8ebc00562b2e800042,
  0x3172cc007e08036050024e881da1a681c039c08038c9004f6c803a04a9e8001e08005b3390e7c807a46c6b8028808009f7076318806c0800119297ad080ea08000d308000e3084765001208f63800164def44002a080306704132880180801ca3001308800e1183640066080abf10003a080600802bcd000e60801203310c000ada65080060080c92f00607880064aa18c0018046b24006c68985c000c0804e170059ac80180301d4000e08122470002b0802e08002090f948c801e08000ad01a2f8800c08001f703da40833c02e698001e080013916fb9c800604a580004a080040f00ad748600080337f02a9ec804e083cdc7000070802805760000080801993002f30801808001b1365d40801007c1a0000c0800fd1000fa8802a27d764004e0807e350009a88032b5bc44000a080034709daa0803c08011e715faf88056080092b79162c804208001510203f8802487bd100058,
  0x8c85f30000488024080356f000870807808005ad009f6080142bcca80072080038f4b174480400800e5d003f54804a0800d797975008088080075501221082480800b7b0069208268526ad001a69ffd9400e43cff0400180800e35009b448012080015b03ebe8801208067910020748022080085941f4c0804e050514000c08001f307140c80c03b18dc009208006bb00d59880900254980024080e455002800806c080281f0016188034bec440004e0821d55000234800c04c82400665301c0008a0233ac0408080201b07e59481881d107400fa554ce8002c035ec000100802861062be0801808000ef00f5d0c006081ac950002dc80862210f8003608001fd0800223008595001e080103d03731080d008017d518baf080e4080a6c1000888800c228030000c08001b71faa78800608005cb011514807a080055d7bc898801e0801d4100b1bc803c0802b1300229c8030080125f3c1564809a2c2fb00056,
  0x800d1f00754081000cce40005406d188003208002a50154fc805208206ff000750803c0adf28000e0f40cc000c0804d81003f5c8070080044501113c801a080a7bf00251080900800a49004bb080a0a60ad0000c0800ae71f65488068035eb8002408d332100004081fe08023290434748040080068558284c807e03ed1800240800089080020b2488810090080010104356080380801b3700c5308094080006709352881461069340102080034709bcd881ba04a814005608071db0005c880640800b93008250803251c2b4001c08077cf005cc48074037bdc007c080008306573c81f408000f10ff5d481800800d212c3824804608000e5080011b017fa100780aac7000780800bcf0aa58080ec080010704b038817e0800f2902ab34800e08031210004f0802e05b02c000e08360d100038880542084300054c63b78012c01d690005208002870171cc803c58a72401bc3817bc00383e0f0c000a,
  0x1d2f40096080352d000e3880040800935b05560805a0805047015b0480140cbfec002803aac4001403053c001c08007cf0c534c800608031090014b8802c512bf00028270ae0004408009fd055348803008020290da3d88096022634002e080ccd100045080540800287080049d01912900b0083097f000688808201a10c001a0804f4903cb90802a035f54001e0e5a200052565adc00084768c4022c01d55c02d601de6801a408009c70793e0805608000c7062c3c803457659400140800de7076d74806a08002831bf930802a02cfc400200537ec01fc12b6dc002631cca8001e22ea24000a720018002028b0b8005a5f102c00223620d0001e08000c111ff04808c0303ac0030081a7a900025480660800617bb74108012080033d05c264807608105e300186080680800aab6a1c508504201d88002e080067f007b248116,
  0x8e491c047a080013900c228801e67eb1c0018031d04001402d28c0036814828001009b1efb00001880600c2ec8009208011a5366064801208000c12b70608066,
]

theorem S0 : RSFrame.seg 52065330000000 52065330997666 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014414004514414414514514514501115515554515555554555154555544515555154515515555555514555544015554545555545555515155555555155555555554555555545555555555555555554555555555555155555555455555555555555155515555555545555555555555555555555555555555555555555555555555555545555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065329991808 0x0 D0 7557 = true := by decide +kernel

theorem F : RSFrame.finOK 52065330000000 52065331000000 52065330997666 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014414004514414414514514514501115515554515555554555154555544515555154515515555555514555544015554545555545555515155555555155555555554555555545555555555555555554555555555555155555555455555555555555155515555555545555555555555555555555555555555555555555555555555555545555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065330 * 1000000 ≤ n → n < 52065331 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065330000000 52065329991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065330 <= b) (hhi : b < 52065331) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065330 52065331 RSData.cov b hb hlo hhi
