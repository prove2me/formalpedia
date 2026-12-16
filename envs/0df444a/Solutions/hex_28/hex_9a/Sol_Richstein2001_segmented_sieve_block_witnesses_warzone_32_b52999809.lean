-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999809
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:02:22.210564+00:00
-- url     : https://prove2.me/submissions/a9d2e1c0-3f88-4f14-8a4c-751756ac84b2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999809. Every even n in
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
  0x80022d037bac8052091c080030080076d01a8f8801a0cc0bc00760800511005418802a081f381000f848036675f7800360a4a9c900000c801a10bfb800040805e45000630801402aa28004e02fe540048080bd8f002f2c802401b44c0042277d3000120dccb4002a055d18005e08001a501adb480027eb00800480ca5b8000c09477af00001080822521ec0086080085d005840829802ac900080080f94100073081bc080071f0f63e882402120c8003ad3796400f01d8fec005032ff0c000c08388fd0002bc80660800d8b00b8408006bb016c001008b78cf000084800e08126ad00017880163e93c4008a05440800729474cc003e0803145007208803655a8dc001601fa40003608009c7002dfc8012080016100a2908026080030500f9c4803443bc54002a01dbf8004a080d96f000344803c048cdc1552,
  0x801db300332480780856e630002f4805008010c9010d5480ba1a1050038408007e1032878834e0800463157924812c0800d690013548004050a24000e0807415013910802e080233500516c80140802fd1055f6c8024246974001c33b2d400140800599003a94801c08593a100003c80f06edb4c005a1018c8005a080373f004bb4800e0b733e70000088010080010f0298388002024d9400280dbbac004813d55c000808003a100b8f4800a081bb8300018080080b1a30002208001150db30c801e0b5fb0001e06e1b40074080020b11786c8034083d4c900005480e405f1cc018845d7b400163d8ea0006e25a35400c6179fd8008238cff4000c080f95f000c24841a0807aa1002fe88056209aa40040081b2d500060c80501e6b5c000a084475b0000488060021048005007bb380048234748004808009a900eff8801c0801f39001650801a,
  0x12b5d0002e08067cd002d6c801a08223910004a0805a064f6c002203d848007a0800d4f10fd9c800410a6f4009cd5a7640050790b940084080dcdf00037c80c00800cf11f939c80040801c2700168c8078082b1a700024c80720800617444270817c08010910105f88016080082302fb2c803c08106d9000a7480540800c410097bc8038067f04025e0841f3f00028083ae0800d79001574804e0800f5300db38800a08007c385a3f480120fea300054080024103a6c8803008028ed003b8880080808a0b00d1088034080050b1295d08054080085d40f0c880060800b7b031d94803e129460001c0882a8100007880b606349c009c0521b4004808001371bdbf4801c2c06ac009c08270a7000aa4801816857c00060800977004d28807e4e2f64004e0f489000180802e79001440802408000a70800463074d79000e0801d3f13bfac800619d350003408004d5025b48801208008152ebad480060801cf90009788012,
  0x80d14100061880320811525001784801208001010125b080343df248007a08003ad00a9e4802e080463d00280880140817263002db0852ebbc094025e08000431f4fc8801c1000013725280803607041c0024080092b0038dc80246b742c00600800eed0129e4801810569c00540bbaac0002080048b010a18800c080b39b000310804c08132f1000198801a080018d977e64800ac5a6300072080038f011de480360800097080013347a4e1001e08670c005008139970000bc803a4e435000200f04f000246f3a58002a0800407003f5c8036080228702ff68800a23f2a4006008297d7000ce480180800f2923dfe4803c080027700b6ac8018080185507274480de080005903c96080cc3e59c801e0149e08040e080201d001a34806e0808f2d0127d08154081cfbd0000a880387e3d78002208008a500591c803eb3de48001e08003d73ef1748012174cf80048cdf6a800180801b3b01e6588054,
  0x8018e5054a9c836007c4cc006c0803c89003dac801c081f8910000b4801408011830faab4807c0d7ebc001e1cd4a8004a080746b009c1c80160844a41000168803e0805a1f0024c481140805579008b6c804608068690003d88032cf7414002e0800371d2901880301bd818005655d26c00a20f7738005a080014b080028d015ff5001c08053db00033c801e08004a30d91d0803201abfc005e08011810243908002025f7c005806bd6c001e052f2001020c6714003c08033a301dd6c808c1c67cc023e08001072361908440080006b080008b0fea5100060818cdf000374805208002f90c26a0804a1f3994004e080205f06b3308010081ce65000150800c0800101298308800e0804f190234bc801e080004708001b131372100106d3bc0004e15c5c4002a026d90006caf2888009008389bf00079880d4281530001008bdd00044c967a80024101d400088080737f00cd50803c,
  0x801877080d90804e059e8c0060239c1c00260827e5100014880285212380048056d180042c0905400723903c000d2021a4400080720040010080019902d96c800c0857b9f00003c80440801d9500d2d4802a069398003a08022e100393c805a0800049080022317de71002a040efc006e1a73e0000403af38003c08008f925fb60809008001193f3f0080600390c0036c080199303b80883fc08000251322708018080006d08000bf043ec1009223c04400305c1b0c00a0080040f00c21c801a080142f05be6880600807e9d001b588004a8a3800018080694f01dc7080145e49680022080472f0051248048080441700a65c801808030b9015654803202efc0000c08073030005c8804808005a704d99880300813d47000b68801e0975f400fc47ac0400300800a1f00b75c80761ca0b800660806f7d009894807a6767f8005a0842efb00043480a20808ce3003380825e,
  0x80adf3000b708002296d8c005e0800cb55ae190817a0800eef2b710c80aa0839e5700054880128d3754001c0802b69029f34801a080099b006f58803a08034d300204c819a0f6f7003d2081be1b00053c800a130f38000c080085d00522080300800409032280801408008e900b068802a273be4004e081b655000f28807602c724000608002771c1fd0807e080023b0748ec801808002a1014124808004feec00060801c13002ae880403e07480062080137b1b3f64800a08002cf2cf2e0803c04f5d802060800035080025f04701500ea080026b09f7a8800a0808ddf0001ec805c0800119046ad4800408184130000cc801820a45c0012118320000c080417b00091880c601e4ec00309d5b640020080063d206444801c089d46900005480020281e00054080685700521881a40289f0058217ddf40024080004308000df1d7915003c080535d000c1c8046080229f001860801408000ef08003d701c9a900180ab656d000008804c,
  0x928380000808005fb0fa3308046080094900867c806e202438001e0802011062074801608000a7d08ea0808408002770800373011bf9001408001cf080079d00eb3101ae89f57403264cc448003c080149f085550802a080539502330c801c0c50dc003e03fb3800180b8c7800400801025098f28801e080008b861bac8002080010110c1d8801e085cc9b0001cc8004d9536c005415573c0038193b2c0018993884006a08001cf69bda8802c6ab56000246eaba8009ac1539c02ea080303700c47080060800905005cbc80280801e0b06c444802a08020c50020a0806ed712bc0046080006d08001b10cb9b90008080262901f478803c0806ae70002308058080058f804600809808049ab00f410820808077ad00bf408134099e98007c080f82d001560800c3dbc7800b40802a4f015660806e0206e4009608002b30530a880060a10833000014808a06a898002e028a0400260800815002d708010,
  0x80011900d3b8800c080402b01edf0803a08001e700cc24804e08002dd00702080b003634000880cff30000c0801fff00b628804e01efb400b408018d101cf5c80185eded4001208013f9006b40808a080024100a80c802a0baa38001208011630e54ac802a086a3f700006080600800425010f2080b401dc28011a79172401160800dd50ca658801008016e50cd6f8801897eb58003c082cff5000390805c081a0cf000f28805408019b50a57f0808208015c5008b8c801e08034ff00135080f0021990003298d77c00220801e130cae48844c080027700a250800c080001d0dcf7880765f5524002c03445c000a051f60006c08000f1077ad880020800f7f64a594800c3f8f5c007608006df07740080440800c7300d86880900800067089fc8809602734c002ed818f00084080008308fbc8815e830134010c080159100468c81522271100046d67544009c3f1c140006,
  0x8034f1001a608012080363700931c80c00d903c001e0800061080017506d4010010080000d31bde0808408000470ed8288014139ed00036083073d00007c80180801cf3000a5480c415ee5c024808001d3405a7c81120a1a78004808033d3003a0880061195a400541433ac0038080175d044d7c80b2080e62900054081aa080017b08003d700caed01b608000c708002ef06480100260800eef02f5e4804e8e5fe800ca080118d01fc5c805008026ef07975c801e08001510dbcb8805a0800d3d0542548018192dac003c0801f8500b0848010160fbc00c60809dc30002a0805a2235cc00240806c6700660c802ca0f84c00600814b85001f64800408016ed0b903480564c7f0801020870b0100004c817a08064f700ef608174080f02b001d98814a090671b00001c806408058df00cccc80443be28c01260805c2900114880420997e9d000014801c08008bf3d26e480ba080c119005c88801208009f500435c80c6c5a918002645c724002a,
  0x80009d08003f101b901008c080010f49d668807e565c4c009608003b30ac24081a81073d00060080a76f005bb08014080080f0800a57001c29004088f9380006129894004808249e9000384803c08007734a67e483b00f580400043250d4004a08392ff000088802e0802047083e2c806042ef94000613b0f000f02c30d000e40b0ef8002c04c0d0002e080398b04265480480a1e1400080801e8f02995c802a34be80003c0801ecb00a708803c08a7d1d00005081c60800b470032c4803c080179b1b5d54803208020ff0043888004080bb4b0031e0801a0291d4002201b01800020915487000014802a19603000ee080782b008a0c813a08001f701e10080040d4778009008002dd0a7268844c2703400012080158300c97c8022080052f142e48801237dff4001aa2568001128044bc0006080143b012090803c062328025a08004cd003ebc804602ee78005c,
  0x2d4dc000c137c0c000a0801bd7002238804e082b89700015c800e08342d9000760808808022b7037dd0803e91c60c015c6beeac021c080085102897c808e49e468003008024bb082158803208dbe4100001c81920802029022f6080cc090d7802020800d7902b35c81e62f9598001e27785400060803c0d00ed30803608001752848d4800820b394000603d5c800160800abd00ae24802674269000043e1cd800062b7304007e08028bd006f60801208023dd04571480145efc1c001e08028d50053c8801cc397e0000e0822585000134803a0828ca5000ed0804e150fcc00c808004c7cfe89c83824dbce000324d1d4c003c0804633049d248010081d6db000b948012080085f005880802608002f50321a48066023ba8006008011d100ba38805408002e368680081ce5fdfc400460808e8d0035b8801e0801a6b05a09c800e08022250008808022087ed090000cc801e,
  0x80230302f608804c08019cf005f1080cc080035512d2788086080368b001d0c801608003a9018c00806c048708003c036ed00026031b8c000a08000494b3390800e161ac400100311dc0036080a0750004f8808c049850015c08006b9004b3881744b7a90002408025810017488064080181d02ec2080180859783000210801e023f940024080458f02cf4c8030086cc2500009c80020800aab038ab8800a04106400b60801367006ae880300800049051158801c0800c910183f0807a08005fb1a8ccc809a080051708f47880300802a25000858807842c678001208003b903206480260446180010080064908006c5002e99004408011450032e082260d10dc008a456b400014376a68003c02f9e00076815bd400f08077ec010a08005e726a8c082623a6ecc001e08003130d98c08054080215f001ae8800c08196f70025808014080157d30315880280fafc8004a0803feb0008cc8018,
  0x835ef700021c80a20806ff500fb7080260806e9f007d8c8004080e35100299480080bdbec00d80803085011b04819c080241700b70c8158080097100589c801228c33000340800a932ffce88036a4454c0038484804003008010210054bc803a0818235000d98819a08036cd041bf480042d5e44013a0800ae7094c48801002ee18001a4db78c0016080038f2aa068803c036bd0002008005d50239308204c71a280012082298d00049485a601c3a8000408014e30d76708066080006502a594800208161e70007c080880803d73012c30800c0801319087438801208000c506fe9480660801b6b1a7d688002094aec002a69a310001212cc340016080082308fd00806c080416b0059e880380801039000f88801018c1c8001e08006070b3214803605c010004803a0200036080085d16e6cc804a06c6a0004c04edc8019408168cb0007608160263d600068315f500054,
  0xe51b800380800581002888807c0800aed004bc08048082fb490000f080020e314c00460803a1f008be0805c0800233010f788042081112b000794803a080002b080028d081a5100060bfc7c0036036a98012e8ed44c0030080c623003d9c80340802065007f44801e07db68005008006c50a21e880220802e57000a4480120800259007c50804e08000bf0e14748036064cc8004414810002761abc04010c080943f001734803e08001b1082b80800a08005fb01265480b46d4ff40224080026b04f894818615a1300022080097700860480300801b310008f48002080016102469880fab0be0c006207b950000a08029ed001a348012080474d009fd880500e4bd800700f3888004e5a998401cace625801362c97e4002014f5dc001806199c001e0801d21001f1080880800059045240801829f0700044080c27b0085d8811808ff52700001881860853353000144806c,
  0x80e52500120480780807ded00d474800a0801fe11483b080246f9348000e23fef4000609f880000a0800e57007bfc8012080d3b10001388096080022d1f54a48090129294006c08011ab0c37bc8018081a663000dec805a080be5b005c4080540801849000978828e0c746403e00802c09000af48006080142f367310800a080005308000df053fad006c08003a9005c64800e0800b29005018803a238854003e081a9d5000518804608029ab00363c81ec080011b72525c800e21efd800060801543004e1c801208066f50009288066080b495000b9c807e08484df000140806c0440a80070080027710321880d4bffde0000a080071300381c803c080201b001cbc80de3577c8007e27e12400080800577003334802e080166900849080260b2d14001c083633b00012c800e0800b47001930806402f028000e0426040066392560001e0328ac0018066b24029422350404320800419006a4880a0,
  0x80024b0b652480ba3113c0001e080056555cef4801608005ad99b028801a080096b024efc801607c0380018080490d01c4b88074085a9f70000a0802808006a30d7af0801e04895400ea08002bd00e280800e0800c950048d4800c08001c10226b4803c080139100535c80160801e490f856880629a0a7400840807bc700083c81740800139029fd480902474d4010e112a6800e8080004308000953f8fb9005a080095900be8c8012080005907a73080062a1974001a0800c25693f70805e0d89240042080eef10000f0807a0b152c001e0a39a0003401f9f800420ac47c000e080161b02fa98800a080ac9d0075b4801a1c61f0005a080030100b8c480f408001b1033d8c802408058b50076d481f4080058102aecc849208002871ed8e08052080128f002f4c8008080359900670c802a085f3b30000b8800c0800c9d14150080300803d97000e20803c08972b300003880760801e170164f4800821305c0072089a427000058802a,
  0x8002bd0e032882000811731000cb880e208000676415a48020d46c5400520800b3f02acf0803c29bfc800300808c27001a8880565fa964000c2ea39c00120800b5700aab0803c080545300537880be08000437881548036063f3000620800e870017d4804608003550e5ce080f203816401ae2b7b20000801f270001c8429b8002a08053ab01af0481040440d4053208007c90037c8801e08006d950409c80080c41a07000004802409691400220e3a000038695f300094080031d0074e8800608006552d0da4814c082487b0000dc800408012bf0fd044806c080176300a8b480380802e2d0006bc806013f2ec0024080159b0187f480726523e8001c08000f1080010f184171000c0802051020208801e085100100039c806820a64c00d604e78000b608002f51b02bc809408005d108006490042b5001a080032b0151b880520800fbb030b4c857c80001c015e08043bd010be0807c080556f01b6a8801a,
  0x80629b00190880ae0268bc02ee080864100060080062cfbd4001a0803455004cc0804006b3400002080240b0006a4805e080232f00288080360cf45c00c0080071328736480680c23a09000004801e0d71e8001e0800dab041aec80120800fef00d258800a080a4c3002d5480b0bacb84002a080004f080023b22c721403008032630241008028080c09b00021082ae07eecc00d2080dc9f00011080223881ac00a20800209080050901aa19005c1ab1f0009c0823b730002d881fe0801b9d026fa4811408007eb33407c804603f918001802bab800020464ec005250b4d0001e01d58c007e080086944602880181fe9480032d445b4012c080110b2f06ec80d8031c1c00160800e3b0ec13080086f71e00040080072726e0e0804808015bb00a170803c0a4418003008006170709f88024a676700006080c39d000bdc803c095e44009cb0034c017c08004c108005cb005e250142,
  0x30fe0001e1d651c003c055e040046080d069001e60801e17beb4001a08001fdc99d7082bc0371b8005074673800fc080064941fda08046087d5490000548002082aa190001708058d4142000147b21c80016080004f08000b3152f650078080015b080048102d2350056089e23f000050805e5d7ddc004a0802f7d009160802e1562f400080a997c007608001c905d9a8809608001c100c60c80a202842800840800dbd09bdf0809609636c011645bfa8004e0bd164007010062c0098080413b0540bc80bab545780036080ceb7000d7c80ea0ba86800b8028608007e0800f4d01a8d4812814a3640166086c0e900003081342b4288001e74c3a4001e08340e7000550804805a8e00028080f9370001b0805c0e5118004c0801afb004b00802a08006071113fc80120215e8000c1f1d300026083fb7700008c803c08004a308006bb005b7d003a,
  0x87fec10000fc80483f3504002a0bef2000120529a400180800359015d1480187c42a4003801ecdc0006080476f003f20802a0fd99c002879ff8c001e080174111a0c080481955d0002409517800180818833002838801e081c3030001ec804e64aca0000c08aaa0b00001881aa060edc017603a838048408012c13ef580814c080619d003c38802408568570001a080220800dfd04f11c803c08084250006e480480ec034004e080653f01c9c880260805e390036ec8016223a40000c05a7c8001a0800065028ec480a205443000246706b8000c492910000a024dec00620c819800600814ea500033880a6080095541b64481a408029e905c454802c080398b00137c807c02d0cc006e08815b70000388018080025f017438804e08036b90029cc80402b9f74003805021c03702a4194009608015cd1500908032dd0be40036,
  0x6c98ec01020f6e600016080107b1109ac80e02a9f1c004806278c007c066f240060080024b1f84d480c008001fd080028103e1cd00849dd37c0012080093500210080c608003350088a4828402f5540054a9b43400100d9a7c004a04567000220a69e6900000c806c08001a37ddbc4804e0a1088009008034010042a880420236c400200802543000e7480120801709108fd080460864183000054803eb68438003403bbe0009608442ab0002ac802008001f34bf34c80100815b4100012c80020815035000830801608002510bf274808c0675dc00a80802683054d048240084dbdf000034863608017e90b389080220a7b71f00000c805c2347240004020c04000208019b1002468800408000fb7dd9c0805a08000a308001c9022eb5000608008f577f10080320828ca9000104803c07e734000c50227c003a0807e43000618803208005a708005f30037b500040509340006080010d4ac220804e,
  0x8012fd003c588010ce845800740a3c00003a7eebd40104838d0c000a06e2500074056ac8000408002a543fc80804a08004c10368ec8064080444501e324806219d02000ac054f7800f219615c006a726a5001ec0800b7b0d9c6884b2080242900564480180c4b7c00463bd6d8003c083032b000060801e08003a11522d4801a080166d00bc50804c2f37a8001208002690175bc80680800f67001d5480520839b050006c0805008008dd089c2080300807e2f000340801208007eb1041f4802a0804ec1009988804203f31c00161c77a80054080082711b4108258112d4000c801f390034c02ac18004a080022d04e2a4802e036828002c080fc43000c50802e17e8fc00360ab70800260d208c004608010a34f22708062080122300e0548034034e540002080204d00368080b40bd728001e0802bf3007744808a0800cb50086d88072,
  0x80022d0066c08018670cb000da08000fb01e884805e13686000920869a99000064801c080056508a594803ed9e7e8005a08020a100d9e48016080118305c6588030080028303abd880020809e27005ddc801c08021c10f75e4802c52bc5c00ae080a745001f58858e08001df00ba7c800a0816c4f00250880e008014990066388004080042701b6608014890408000a08018b905dd74810e0762d8006e0801fd30063bc80d2bf1298005ea1517c001e05a450004808001f708002cf0216c1004402ac6800282cee180006080115f055cec80b0ac480c000408017230d254c801e413f580020164a68001605a08400386437e4003408002874ba44c80a8080051b16a6f480ec0806fd7009d84809ca53d540306080215f01b218817208009ef7274ac81ac0332bc00b2b212680026cceefc00040395c400300800095077d6c805a080002b0d9f8080620803f3d000a1c805a,
  0x80394100a62880220801feb01617c80600802e5b02fb8c8018311db4000e080083f0104988030084f5910002a88118080078d094f988338028eb8001c0801b5510974080ce08036e30029ec8024064da4000608004bd0ecd1080340820281000b88800c69273000147d0b28002408000e301aea0801c4c63380042080189d00db84800e64c02800660e6e4c030c080107902b08480365a7fd8003625cb7c004c51bdfc000e940e68000a1ef8f4001e27e7d8004807366800182745a8008a9f804c0002b0561000ae08002dd08004b100b565000a080388f02fe80801a0a14a4001cb3901c00662d50b8004a0801ab101134480e808042f1009894806c0800bcf0577a481c2080004f0800059badfc90048080002b08001370de19900209be468021a080632f00047481d0080055d2ee6c4801213084000b20803299000744800823f434003408001151c25dc8012,
  0x8003b901bf2080580800aed006810800237619c0012044368001e0802263001504801602f5200014080165523b0a8800c08326990003a0804608014e7007f5c803208018a7005ab080180d21c0002e08029870063e480080800a6701bfec800c09008c001011a06c005abefcf8000e085e12f000034801c080fcfb001a1c808c1c7c0c001e08122b3000a40812a47a57c00f203a10800586ae168015e6fbbfc00c020db0c01e6080314507d9308004b87ef8007a0801145004274806c0800679005d2c802495902400280801f9716e18c80247f271400540800d1301005c800c08008e9237864804e10000e302b2c0800e08071ad011aa4802a0806db1001af0807c0800f4f07b34880ba0800e5941a2f481d48e38240110069e2c017a35be38003a08004a90101948054068bbc006e08001c100a510801c308d48005a185e8c0008080402b006e8c8036,
  0x80006103cd98804808029bf02c4a8800c3d0440002c0800fd90038788046080034700d194800670ab50005a0802f51017cac807203a03800020803ad5012e6c80225d20d001080442200068062b300042080a3ff0002ec8018080518900249480640806a75000354801a08002f50cef6080160800d8b0273e480901824e400381708f4004608006fb00a758859033f78800760a3751500000c80b413deec00200c6faf9000004804e084ebd70001d8806a08000e304646481e00801d710406bc8014080982900149c802e09e2b0000806d8a00082085cacd00015c8050081001b001244801e10d44000340803d97002e08800e08008bd01748c802e2cf8200026080015b145cc4801c0802b3f026bec8066053a900044080353b002f08802a0807af9006b14804208003a91e9070801e8c3254002a08033a301c52080940801505007068825201df04033c080031d114f5483d80802e1900072c8026,
  0x80088300d698801208002c508002ef03f33d0048080f805004e54806ea5f088001c080dea10032d08014564aa800120800b8d1f7a34800a086010004a08a06c100001c801208000e3080036d032679003095292800b208004d5007c2c80ce083f71b0000888118080006712028883d4085533d000160807cc09ca8000c0800b15192b70802c08f7b7100003880304895c8004c7d8ec0002a02d83400720800053039b58801a0322940022080949f009390804408006f1003118803c0801cb5000950800a0800b4725e5dc804e08001f701cf20815208ac4f30000348078081d9f5000464809004028c0076080011b080013706144100120805c4b0005ac802017e33c00043d1d5400260801693002ed8802e08028c1000ccc803e2acdd00030044830019e02276c04f2080157f0060108040080d757002eb080080800a2124d4208028292c5000360800f4d0020dc800ea98da8003c677bf0000608037a90079dc802e,
  0x87cf63000108805c0802665018a10803a02148c001a08306b30007e88030abab28000a1429bc001e01b018005608000713bcd64800a0800a854dc4a8802a0800025080026b06dd1d000e080250100e888807e08320ad00008c801e08016330c8e1080040802acd000a988014026ec0004e08000ad08000fb0623b5001c080a309000c6c80140804b0b001edc80163d366800604389780002109d5c000a0805035000b408002087049300011c800a081b29f001458800c41cbb000e423b2a8004896d6c80014080163d016870804c01cdb80054080a7ab00c450801a0e851c002ab4d808004c69ccf000740803b9f01ad98834808045c7004568821608081c70059b480640802cff020574801e0803ec500bb9880720e33ac00d808004433fb64c802a036060003c08000b502bae880664c3a0400063fea90004808000590800239152341008408066e3000be8803208003050f5dec802e080554f000b588060,
  0x75bcd000320804c0d01704480b80800e9b044de480ce0cb06001620839a2d00004c80ee0387c0000eadd1c4000a08002e300b25080540d6ea80056189014001c080166f0112a4803e2853f800c40800223131a00803008000891697a0802c08009350ec3c880fa0586bc00c608000fb12d428803e0ea17c002408051790046c4801e8cb6e800820900e4045c0800f4f0cb8d48054079adc0096080060d00397880020bec1c000a080004f1a1c60800e0b9ee0d000004800608020b9004e9880e808000f102e8a8807401bac0002809a0500032050c9c001608017e900276080540803ed7016ed880387ca1c8000c08066290036508010129330000e080637f00667c808a44a3e0001608b74c006e0810051001208805a77ff84001c34d2440012080003b0592088056080026b00a28c8798ddde8c00420280a80024080d537008020801c,
  0x80297500516080060810bbf001e0c80a4080a12f001274804206d82800046b9100000c0801369006d9880140804789001fc0806028b400005e0804c21007efc8090080038fc54b04803e407888001c0d54b0004203f12c0086bb81a000468a56dc00680802c5900726480a61db6f800cc2072a00032051794001289c3080016092ba4004202caa8000206ff2c003a0815c19002bb08072081a0cb00009c83804785dc00180ba17c002a0828ac90006e880d2ba3544021613412800ae08034e1008fb480ba08019a9178048802e080146f02cb5c801a08008a50385b8805208004bd0bb37480c6080004f080031d041209004408016cf041060800a080da09004fd4801e08013451c209080480362400012080090707ed14800203aa9800340800a1fc51c30800c08071210098e88038026e58003408147070000c08066c4be3401f88b1b14005a,
  0x80060d005194802408fbfc300001c80e410ff94012c080128f0018048024080701f00217c805a101728005e094974005c0f4d0c001c08004a300bea4800276da38006a08029c3064bcc80120800e21008c70801a04cfc400360859053000130802285f7ac0062b1fd2801840800d030cf78082280801933000c30834208168970000cc803c0a2ccc00080f2ee400ba10f8d0003c080023b080031300fd590010080e22b000d3880080806943005a58806c2c67d0000a08001073212ac8012051c180050ad2f8800361372f40060081b9a700012480040ad7cc001416ff24006023d0a401c605e3500104080ba2b001a98802e080004f04fb6c8014080d14004214ac200060080079f1ae1e0805e08189bf0009b480082a2404000a080024108002d700fc0100500955ce7000020849e08007b500f2cc80041676ac006608008290078f080a208004251a022c8096,
  0x892d6b000030801a08083690084dc801008006830c9d74802605813001aa0800e87039e8c804602541000747858e8001201fe74003444604c002a297528000603fd8c00189400bc0024cab864000c74b6d40008084fa030001ac80220c8b980030080621d01cae880320801b9d000d34800a05b0e000de080cca30027e4810a09cf67b00001081620800e7108d08c8106087a7bb0000c080d804fdd0000e080c1e700188c80760592f80014085bcbd0001a0805808058030026708032046604001c0800f43001e8481b208005fb5c2130801208018c1014b5480640818cc50006cc839c7504ec014a08186970000a8801a261f7400160d93680092368f540066159fc8001808004930633b880281027f8002c731c3000460806a8701332c80020800fd135e6c0800c0800a5701a948802a093f8c009a0c64e000140803037003d28801e,
  0x7d0c74001007be3400560800185044a988034087e295000090800209beabb00001c80280800fef01e3b480440825dc9000b6c8016080e257002748805608004fd08005cf00696500ca1a0c58000201c9f400120800a7500b1e0804e087d5c900015480760500b8002cb44b4002e20805afb01c0ac803a0e275800242ac6c0000e04bb14007c0a9804300000c808c080b5df00ba4c806408167270002ac80c808033fd0004e4806009371c00ac0395940032080071f001f408082080074514283c80de08003c7131d008164080534b000328804c1c512000240823e21000d98811c0800a130059e0809a083fdc00fc08043c70003fc803e080b06900198880a6080c685002cf480b608000b30373c080d017e9200002080013d080079d00de95005a080181d194c68801c1f1f10005a095b8c100000c80360246f000020800b2306d634807208033c10008f8827c11677001aa337c6400281722e4004e,
  0xb204dc0006a738e00038080a98b003ad080103b5a1001b03cff30001a0800b0301be9c810e2e75a006360812077001b0480181a3974002e080327b0126a88048123978002aa8822c00021a3a40005a76f6dc002e10ca70000e02a55c002e080032b0f589880ea0800cf70152f4808c082421d0001dc801c080b6a5002a54802a08001017ad24080180802fa5015ed08024080422f00559880060a995c0018080085d04f92c8024187644004a0812f0500013080220801357249c9c8002080059f07a5a8800408005fb015a20806e08070ab000b448010081a62f000dd4800c08009f50036cc8080080040766eeb48018024b24002248f798001a17bbd4001202318000940802f050165a8803608087c500476480560d28c0003a03b78402ee080080503729080e691276c032e0808333007308812e08000a708001910aa505001c08427c000c083bb0d000534802c,
  0x80786d006fd4800a15a4b800020a5a54006a0e4390001808006530117c080240800d7915b328801808003fd005778802642639400160d4370009c0a5ac800360801021004dc4801208002f5013878802a7c4544005408010af016c14805a08040910011288024528ed00072752ab4001a025708007c080aa3b0001808090082a451000420803c080058101be5880560461e4002413bacc005453826403cc09ef72700001480ee0825f070001c881aa0801a0314142c817c3a1a1c00460800b991ab20080060804633043a94805c022b34006a1a30e80020207718001c08000bf01f650803609a6a4000208010f3001d8080421061fc00120d5298007e08002230227e480540800b8900b09c801e082830f00009880180d34a8005208003fb3083dc807430d784007601c05000240800b1b5fcb0880088aefc8002e0256ec0018,
  0x41990003a05eefc006c080219700bebc81044cb0a402d0c1e85c002e080025f007c8080aa11019401c26f2008002e6caee400020805fc5000448804609c8b0900000c801aa354d80006258e5c0028080d9c00260b49a0000a4e6c8400124b8a4800ea88ccec00e4036fe400480803fcd0467ac831408001eb1f0a7480960804e9b002d98826203c48c01a00800acf02572c80b806bb2c0026080015100f8488012889ed40042080002f08001d32014c1001008002ab0394e080121f4b8c005c08006cd058d5480e401fde40028080159700c114806622e660003c0f9858001402bfc00052080027701062c8014080085f02faf4807818584c00760800125080015b02f32900301e10380066080358f0033cc8008080078d1ca61481ec03b63c01446582bc0210086805d00003481022101d801920802e0d00b72c812c,
  0x8124cf003b28802408083dd000ff08050123590004805042000100800269080044f00fe41005a8252dc003c1d5914003c0800067080007f5988cd004208018f507003881461194dc004608000b301c980803211597c00a208004b1053528802a0826d2900072480881e9dbc000e6d1a0800124c9ef4005a08005f3196e8081480802ce30586b08168029d6001e222c79c007e0801afb05dfa080661d91c400ae08007f78c5f58800a0399e4002c08f464002e0877f71000030801e02ec1400ae0804339007158805a8e0e0c006e08442930004e8808208001af4e3b7c81c410000430b8d6c809a82708800920804a810038a4804e080070930b8888022437904001a0800a5703f2308070080004f05c490804808008ef00a0e08048dad990010a1ce4cc01980801c8b05ab3c8078053794003430c2940078080058f009aec80320800a932ba2a08028bb71f00020,
  0xc9b7c004856fafc00384f3f9400520b67780012080c1db003cb4808a75c7500038020a20001008013bb01f2c0802008749470000808076080d3a500030c80720800167080069d00ba310092082924002a036c2800dc233b80000607758c01560cb778002a3cfd44016a45f86000060800611054164805e0801d63015918808c63b2c003b2081bf7900029480620801b2300c608800c08001a52c9480804808018550010d0806a080011b3b235c8006094ef00008080014b062e008052085e65b0000cc8060080c0ef0038f4806c05121c006e0d2808001e5034ec010008008591becf4801818f7ec00cc08018fd063cfc806e075728000c080009503f010802e08001a35bb06c802602b028001008001331fdb68806e2ae65c002215c738005c0802fd1022b5080900802c0f06a9d080d2080e621000134809c03affc03002b8fc402fe,
  0x6e6b80018082a041000888808c080628d000380803030ffa0000c3daa38008aab33ac003c576964006c08000c50250948118919164020a0a8720010208fcf2500003c83d8080017b041e5c802c080052702c5dc801e28595800280800b65004ea8801808187070001f8803e15e0440030087e5c900004c800c084e01700005c804e089f3800100602b8008c0827c250008b08016142b0c0054080decd00174c8012160398000808043af017e58802a0800727012d4c80060ce25800720b28ec0078a58dd402a601fbf8000a08417ef0000b480980806997004d54801c080073700fb04806e080058fbe0a50805804af400020080013923a500800402d0d8003007a56800620801723004204800a61bfc00098063bb0002e080102b0583ec803c11073c00500543d403a201d9a8000c08028bd00244080941b6bb80036,
  0xa87dc0037002562003560802e8500aa24801c02c34c00140ac03c00c48720f400aa1d6dc8009c2f0cc000300803f3b05b6a080163fe19c0018080006b581d0c80540e067c004808032b30004d4804208008512291888066778974000c080666100105c801a08000952ea590800c1e7498001c0801297175b608014025af80036081e7930000f480467170c0008008007eb0c7040803a080042d86685c80440b86a5900000480bed8ebc800745332a0012a2e9cd4004e08236710013b0819237c0d401c206bec803200853480028024048001213df1c005008e62db000014801c0803263004284803e1b6d40003008023c50dc160802e10b7bc000621595800143fbab0011a01e0ec002e0802c9f00abc080020907f83000014800a04c33800083d1c08006607ba0c001e9797300064,
  0x8156830001b4801e08026c90d88808016080f0430007a4806c8fc6dc009c0800a850054b4856a032430001415531800180801ecb000f08800608001337fcacc802808307270000cc8032b6108800e2087413100012c805cd6250c00464f2510001e01f2e4000808056170284248072080867d0040a080120214f400664742b0010008095ad00843080020283b400060801ef70207a08010080002508009710675010024080008b02a0a8801e08000c70d6c2c803c01c49400b61aec18000a080ac1b000b1c8038b46fdc053424730400c00c96f401060800bb9181da0802c080049d05952880a21898cc00d00800d1f37b99c805a7fd430002ad11ce40014080142f0041b4800c083fb1d00040c801c08000bf05d354801e25c7b8002a0801d7b002a0c803c14b794007e02b4a0001a3ee0e4000608020fb04b0a08040080016100fba0808a8d09fc0026,
  0xd2af8009e08010510022dc801e08072ef00b9b081d208076550072fc82d608038350103e0806c032fe8000812b6c8002a087cfd900005c800a08062ad005fd0809e8de7bc00eadda44000ee89ae34007a2abf5000586db240001237001400b69de550000c0800f31003cf880368832ac000a01f81800965d8cc40090080017b08002a10635f5017a11a288004e0390cc003216bd5800366143d400300800709022de4803c193ad400de08008db093bd8819c0801981016b6082e2080033712498c80a20800359007c08801a0811c170000dc801239d4c0002408021e90032d8806c033aa000240802bfd01064880280282d8000e03976c00e805ad8c000847ebdc00523c89880008166b680030080bb4b000398801e08001af0badc480300e1a4c0042080058f01c528800a08001b14bcdd48024030ffc0020,
  0x802c9f05435c800a087182d00019880c808092bf003208800a0800b990015b4812008037f3015cfc80bc228c1c012401ac340002022780000c51afd8001e0f52c4000a1348c8003098d1f800c645b94c004a30e8d8054008075b500ce78802208032d106696c8050374ad4000c08002bd00b3d4802296dd58005c0801c27045e2080124555b400181fcc0c0046dd1540004237dd9c0018477c54005008024dd0fabbc801c53235c001208003df025e30802a080244d0026ac805413a424001e11fdd80032080076d0169c48022080095f0037b08024a40418003c0800905003810801e08024cd00a2fc804e022f980014080062370ba90806408018770429a88030080413f000ac8802a0802fdd017cac80140805b250073fc803ab1b4a8006625530c002608008ef6ba9408016080aa8d0019ec800608002a573bee8802a07f38c0126,
  0x287ac001430b7c4005408083330001b480340c02c400980806c910004dc80347a4f0c015e087aaeb00008880400803c6b0033d8800208287fb00076c805205fbb0034a01b57403c4080026501bf3c800c08068ff00c864800e04f46000220811e4b0003248014080d01500542c80480bfcfc000c0567bc0010178074000c0803f5900102c8002080038b0cc670801215e1f4004025934400b0323624005235326800620802bf3009c7c8070082d3d7000bdc801e08007cf0023e880e6080063d08b2bc84b004634c00be08061f100ca20801224947400620802ecd0015e8804204616c00100800dbd0170ac801e0698e80008089bec70000b8801003bd780042080033d8a4ddc83200806cb30174448022080a699000720804e0515640008080a3e5003df4804008007b50071dc8026086afed0000b880480802f7d005a38801c596b200020c057200012,
  0x4a4c0001e2b49f400cc0803e63002514801e1ed35000f80a1bc005da08000fb08002cf035215000c0d566c00ba0800cb5003f008074634e68004c080025904f3808020819a40000a2d3f6c00020800ddb009058802e0db18c004a0a7ccaf000008802e08a715500003c801808001152dfdbc809e08013bb000c50808401bb08001808002877c11e880460800d2d00447c802c080009d0800101019f8500c408004c101620c801a2ca298005a71fb3c0022082920900006080e082e9e0005a5014f403820a066801580802e93000fb8801212ea7400280389f400420800011a7a48080540800935007728803e92d20c00d0180000d59607c838601e3b0001852a38000040bd7c8001203bf4c0030080f30500575480481cec9c00080b393c001608191cb00052880140800593c03500801ec00a6c003a0826fe90007b080f02631f00006,
  0x23e8cc001e0800049c0903080260a2df400660800d4f001228803a01a48400485ffe2c00540806703001494802a0803605000618801e08016eb0010a48018080016f00bbec806e083a9bb000070805a03665c01620800b5727fe7880780a5c680022046eb4000203ffe0004c0803bb900ecb880a40800089046a8080060800d8d07e2fc80040800cf1063bf48032080335f005468808a04769c000a080221b0029a080de057b1c00180800409008bbc80240800f6b001d348212080741b016ad884540b7ea000f2236bc400181df65c004608000b30e9f408060080661d002b808032080132701f244808808005f301917c800c08008db0aa31c800c031ecc001e072ae0003008002390800469009e41002a080060d405504803208000a70f9cc8802e080ae49001d4c802a0823c050001088056080b14d000184809608000e5040d0080660801f39032e2480364f20f80018062d58002808551ff0000488084,
  0x80590300f1bc804a4c4ea0005205ed1c002c08024cb074954802e0da4a800146c2e60006608027d1000bbc82922762d0000e0214340082056850004a420e24007002745c024808009f5038f0c826a15c2f800640800c8305af90803c08003d72bf248803235edec006a0801c991758c08060080007f01f380801a1071ec0004d28de4001a03e990001c23fb0800600346f80038081c805000848807808296510003e8801866002800120805563000d9c8034dbc0e40018080275f01ef9c8036080008b0643e08002081cce7000484801c08017e900bb2c80c6080082102b81880260800e8752aaa48088083bec01700ff73c0084d4a98c01f0080019906615c810e080011b0cfaf8802a1f050c00020802e3f0095008036080049d15c364805208001af1574d0808408bf2ab00001880320800b7b0109ac83fc0800a75121334801030d3440060,
  0x8007c90062b8803c080a6f70002a080500802fb3015f80817203dadc002a080010f08005770138d9008608015b51cedfc801808064f1000344802e08023bf0189308018080195b131e8080b6082daa9000374803008044d7009bbc81f60813af50000d882421aca9400c00801c810d453c81260805d19001d08805e0730d4003e847840009c0801d630b3b78802808002a1080051700ee9900080800167052298802205f43c00300800a2104c194803687358800780800fd9002f2880900801d210e25d882a20800377019db48046720e28001a0803e0f00835c800a0803cc7000b108018080311901614080bcddde9804720800a8108c5bc805c0800ce505e394802ac8e2e8000aaa052c005028879c0024080006d10369c80240c1b8ef0000048024833fec003a0802dd3002bf8801e080006b08000f1071905006008001fd06351c808a08052930099d8801206426c006234252000160800139012a5c8090101a3c0062a41d90008e,
  0x800dbd0d8388801c3e7a200048080047f00357080120805d4f0041ac808608002955544a0808808000b31453b0800e082989d000184800637ed78000ca5b1d0002297260c00060a488000720830fa100024c806008002b31a519480200808d41000994800a0808923000d38800808e9180034162cf0007e04715400200804fd9000a3c801608030550849a88012020db400080818e8f000f2c800c080d261004cf480f4be940400cc07b9cc007242fd080084080052f08faf0816401ab58017408000a3019f4080341cd238006012eb980030080071304d988800c080c1ff0010e0808c083d1570002f8803408001bb08001f301122100e6080cdd9005efc81aa0adf0001387b35900004080b66300385880503be708000a08005f3092cc4801e0e8c680006a9932c008a080645d0151988024d3bc90009c08003b3016698814a080116f0f5ab48014080c2cf009efc8052,
  0xc72358003008006df00584885c808009250018d880aa080c37100652c80226bbdd0000e0812319002b64804c0811525001bcc805a09b5c39000018801408028ed00e6e0801e082354500121c807e38a2480160080163902d28880200801855006f38805e084f3ab0002f4805a0dc3c8002408000b501ad30801808004253aef00800208018490d60c4808e08001b72a02a0801a080313905b3b4802a0b574800a808047050041a8806a024c9c02ee9537a80224080011500f010800c0604a8003c16a680001008006bb0c71a0800e187574001c08020b100b79c805c0efddc0004038c4c002a080003d080004f0797e90026544dfc001e3c2050005480ec18001e0800a7f001c3c81842a510c006808007610202cc803c080c85300029c802e1753e000121efa5c001e01a580005c080d2fb002f0880b80d6bd800740800ac1014410800a08016f9021e94820008004bd221aec86a2,
  0x8034c90022748018080c707000204801403d774009a080062f57ec28801a08000a708000ad0b04ad000a085da7b0001b0800e0875b4500002c803c02a754000642037000580800b7b056e208006081210f00444c80380800e270017ec80d008355370000548062080094d07c240802239b49c001408011d1002674805414ea14020a0800ffd01092881909c7278026442b55003de0a5f6eb00000c8060022e2400187880dc002008001a5cb48bc80060800469004268803c3c2bc0000a080032901584c80440804c0f031b5c8006026ca80042080a3e1004fc4802208017bf02ecb080080800dd30e9cc0805a08029690d77ac807e0817df10001d0802e92befc00420852f000141518c8000a74357400500578140054027b8400100783fc0002080028306cc9880063b8294001610002c51725f080440803d91002ed8800c080010d00ebf0803008000b505417080542f41b80078,
  0x4ffb7800200897080046080011b08003fb01fa1d006e0803c4f03655081500800e5d0773f082320800bc30038f480200803229001a44800608042e30048408112080ded1001044803c3219e400b613ecb800900c5308009003a508001613686c00b4091f9d500002480ae08041ef000858810e080314b006aec801407bc2c0040080468b00036c806208003cb0c4900800c08033a300a4688046080f51700042c8014c80bb4005a08014b1004e8080460804d050003b48024085fba30000e4807e14f4f000d837aa0004f808025ab007a1080980801b23015ce0806417c958000e182f9c00220800125024858803e08002dd01d42c80060c57100096080384700f9ec801208002e300e3608084354d78003470a7f00168080244301452080ba08003f176f17c804a08062510028b880120800053080059305f1f5003030e074002e06a6c8000870c1a8007e0ae5a4002a0800be9025288800a,
  0x805f95004b7c80240a31445000014801808109c90004648036133cb8000c0813523002ad08016381f84007805bb0c002a04ad00000608003370083f480120803899002af0802a0224340032080064716cad88022273d2c00060800aed005a78806ca00290003608001a5080028100bf95007e038c8800060800971017a6c805408005e731964480b002c6bc0064081a6ef0005348006a28460006c82c3f8000c08032b3001950811009319000106c4770003e1063dc002a0800c2500bda08024504db8000408039eb0160b0801e03bb5c007e081ec4300064880b6ca9c0c002814a3fc0054047e5c0078109c8c001e0851e8000601d40c00f00802ea500120c8264080e92d00015c80f608370f3000108820c08002cf080052f005351000a0800dc90e2df480440270ec002a080224f016ca0806c1420a8000a08017f3003714800e16cf280010,
  0x2b128000e27d1ec002aa99e5800541d6ae001001c3fe00044060778004c050ac00006080170900209480200804b3b003704802a148d60003012e54000700514e0003208bb2d700001c82160800377010eb0800a08006fd008904800208002d7043558800a0d9404000e0801b91070538804e3c04f400301475e4003a08001f708002b3035389002403fc300108080123103b7c08036080037159a15c80600800bcfa832dc805a080d60003e08004a33a15c480b40809b9300080c82920298f800960801c2b053e7480ba3253c8012c02a06000125a2cac001a0801d3f0182088024080014b08003a103a7c100068b8a94002a0800af3224ce0807842b9b002500801997076ad08018318de000200812efb001720803401f668001e277c8c0080080153718bdd480540800727009cc48094080144d00ee14810a0c7a0804920806c0500043c8024,
  0x1fb0c008008e3e7900002c803c274414008e08eb2e3000030803c0800e9b002cb8803c0801ac900246080380812adf001bd08016087bdc100005480200803ed700097c80543478fc0022080017b080020b00bcb900625bff54002a0820dbb000080802a01c99c008869981c007a82ee08002808ab55f0000a8818e08000a70800107090a9d04aa3a29f800d808029bf002af880580819cd30003188050083049300083880880804aef000678808608002d702fa148006083c751000040804c034a5800440801b650f03a080420800fd90c5524804c01acac002a0819c1f0005108006080871f000d8c80320800fa100e2c080160805a5b0264e4802c1fd02c001e0827617000580807220b484004608a2697000030800608008db0036b4805408985330000e48048080970f000564804e0803bc302d99080e008118a3002e3080a008847000300801e2501fd10822e0369b40140c3b00c02500800029080012529502d00a256a6f0000c,
  0x80c307000bc882f80802ba3000f18804808005f30147d8804a0809e87001afc80360b08f65000008801c080002508000356d4251005a08863870000b4800e150940003a08000f117e4c4802a656bc8001a04739c0066090d1dd00003880126515bc007203e8d000761462ec005c0211dc025e080013d077470825206f30400280800a8b00680480060813d05000a50800e0801c130617548022090b10000c08000c708002ab108d0900320d99540016080b053006618807408008e99b77a080640860401000288803208829f9000074807c04bfcc00aa081434b000148809408001250c1200803008032d103f1208048214cb00026064cfc005a080038f0a3130807c080024b59f478845c059ca000ea0801b3b0158ac808a18553800b6baffd400240801327000f1c8036081181f003b08806c10a680001c08005d5007a888024080016f71dc0080564fcedc001208023b100919080601f81100046,
  0x96231c00800801afb004814801e0fe3f00012c5cf2400040a7acc001e08023c90010c8801408074a7000260802205f9f4001446f994062ebb1688000c6e400000027309f400600286f4000a0801e2f003c788080057668000c08418ab000550801c0f9d98000601d094000808009e3021f9480966c2210019c080035b03148880f0088074d0000a8800e08037ab002744808408022ed00c92c800a080002f080004f1638c1002c08004cd0605388076194b2c001e08008f50153c080aa0449cc012a080377f00043881443de3f00044724948008446f700009008037450062e08004080bb3d00037880240802f27003e10800e15b1640132080062f019630801608000f198aa44826a79c17002762f6f04003208002f5716a408034080090507834880080800d8d002678800c02233000181b6a0000ee08007f7010f8c80063a52e80068,
  0x2bf2801002500f800fc046b6001020802f41006234803c0800463006b94800803260c000c080045d04a894802a1307a800880823b8d0003a8806e4fceac03580801a1702946c806008017230c71dc818e7384100010080e8070026d0803808564bf0000a080460295a4003e08017b3247c188010080161905faa880fe08068b1000f34800c1a1ac400240834c5d0001cc80280806521005c9480181f17fc006e3137c0008a080cac90002d48168080026b0a7a4c80780808a190031fc804c07be7c000c4586340096082c4fd0006908066020b44006e15dce80016080016701374c803203a448006408002bd055170806808000832e844082320f9114024c0800f4d0ea6cc81087b642c002a037ce0002c0a86c8004208010790d73a4800606cbd80018048d88005808006b9151e78807807d268012e081c06d0000a48166080033d00b100802a,
  0x8005b30589bc802a0806bef004b60802a08127330037a4803c08021d70006b4803c0806dc10035dc805008b69400c40800a990048e4800802cec40004080197900303c806eaaae80001609c918f00000c80f608003fd13e138803c11cb500062756c440024023aa4003a0cb85000268ddc040064a2275400302da6bc000c0801f01002814800c08000bf015e1c80260800407be9880801c08002dd08005cf005bc900420edbc40054034d3400500da53c006608004e1b029d0835a10000292cb57c80e80800119080051501e295018ec2cf50004c354f480026073a5c0078080025f00b9a4800a0bfef8004807eb8800240829b0005a0800061080019936494501d0080207d0022fc804e08015830afee080460802bf308b98c804208014d503ad70802c01ea580066088ad510000448004080018d0d76dc80201f7ffc001e05d548000c01f9900058a330e000a4,
  0x29bc38001408002e308005d10072110046047004003c62c3ac000e080cb530010308096040c840072026f6000040804223014e988048080277300235880140aac2000040667f80098477ea80070080059f32d58880ba08006d31a32d4812808164401f8080026508004d5013f85023e1549f802109b7cd80084408810002a080026900879c801204ad18000608001330523a48002b8c6a800220800d3f00ba3c800e0800551b75e488066080058f077efc8018080c3170044bc801e249e90001c021498006223ee5c001c08b2b4003c0345fc00200a78b400340884b95000084800816f274009408069f7007dc480020800115024680800c100001db09678808408029ed004c608504080152b0022e880ea0800115015814816e08009050149c8807c080083f3b49f0806e0800fd10014748006081d7cb00077880520801ef70007bc8026080149f001df8802e0807c9300d17c8024,
  0x8005290176f080580800f4701b840800203ace4054a080147103d9f88182084de9d0001b4801c05967c0020081bfa90000c4809c0800d85003d7c805208008150597f0801a0800eed331474801608001cf080042701d97100300ca77000021adcf4002808000b3080013305e34500360803d91000b708024080031d05c4188050080024b08002dd00c5f9002201b084003208002cf02cbc0805adbe48c001c080010f08001b70ecb2d0026258a2800347cbf600030094d4000960800049103efc8044085cbff00029c807008007c31241ac819408004691b7c8481de08000fb0243a880082d2788001cce7d80004a1ed24c00300f32b40586080013d5ab5808062142da4003a0802681002e68802a19af04008a0803ed70005a080260f02b40006348f58000a7281b4003c0801a4d00104480500800a7f005f0c800608000ad02e4508028080b0e1000f00800c0f3af800502dfcb8008408007510022c080c4,
  0x88f2db0000948010080040901505480180800a1302115c80a80809ce900096c80d8081437d0002ac803c0632c4005c0800c8903efe4801208073810025108088080008b065e20801a6255ac007608000e9039f0080144c2d28000a056cdc002449f1dc00740802267004a7480b20385b0010e034e2402fa0801b31000960800e080156b00308c800428000079e8adcc06e08001c12c39208006081d13b00089c805a04316002980dc8f0018c083b3f500010880e008026d5058d08800a5e25ac000e01f088003a0800a39001914802a0802fc30034e0801a09ab2c005e08003b30055b0801403d9d800060926fc006a08001010aec7880620729f4000c16534c00120422c800a208002f519572480060ab47800463db60c0096080085f0655e08002022d240030080e83700157c80469e40300002080b3e3001b5c8262174bb8004208005150618cc801a,
  0x84f7570000c4804838cd9400420204b80028080363b0054d8800278c69400f603d4080054080154307abd080060800da302212c804808001371d5a9c802a2fd68000880823c590001b082485365a0009608802010000a4833008003ad080040f00943d015608058d5002828800c16b3700058080121f0090608072646bcc00ba08000a333b9b8810808002697b96a88030080a41d0084d8801e9a9dc40012ae9b880020116a08001208007cf00e9d4808e2461080038080ba800600802da900fdd8801002f418008008018a7034e5880e20800a85001854803202f74001aa080033b06bc2483ba080236b0f24f8821c080d23b0002c080123402ac00280ebc740092085631d000178802ec1d7cc001809b7fc004a080018d0d3e58802e11a894000c080c1030031ec801e0808d0100dbd8800c081876f0000c080149e27780030080184d0d6a3880345b6410003e,
  0x26fd0006638a66c006c080450501f584800608001750e4f00803008accf30000608092080748d01566480060802905005150804208082070014b480940803d210221c4818808233b30001548202080092540d4f0804408032d10245a880341800c0009e080a423005614801c080041b00b964809808000a30603448030080006b0800347035df5004808003f5004234804e0a8070000c0801a2d0f80d8819804fe98001201a564008878c39c00c652e8e8003c0802b31036cf080e60830e2300004c80660803aeb00a14880100800f7f020e68804e0980340002080018508003c700f3e90130080091d00946880060ea5c4000e080df8700187080360808ab500bd8c80520800137015ea086802136a0007608125d70005ac801a0800edb047c00804659145c004a0e36e0006408a893d0000188024792510002a101ae4001204d9e80002064a14005e08000e5037e18805408b13650000308020080139f0014f080a2,
  0x21d4e402644c8394030008029bf0c91b480660801cf901a3608016132b34005a080721100f600801e864c0c0012080033702a120800223c3ec003c08177b300011c800c0800d8b0043b4801c080082747d51c803c08016bd016a4c805a483a680020cd3498003c0804555001430802220c7e4001408521350000ec8010328e84002403681c003c29fd9c004e083139d000948801e0f1044008c0805d79026dec813208152470000d0809a08016071e11ac801e081863d000420803c08005cb00b448809008007730113e8804e083952f0001a4802c081e7e10002fc82380802135000c9c817c08056d5002b54802a35844800280800a7f21cdc8800624a4dc00aab227a8006430eb2001f20800269030c9c804a081546f000ba881020804eaf0006a48016090eb800260825bcd00008c80120c510800c40d248001dc0802e3900f938803a08009d905db64803e1c93280094,
  0x80006d080015d0499dd006c0804aed000db4801008009770039b4803608005aba24788802a12b49c00420805f770014a08050082c75b000140808e08000e50800665011c05001a0800059080008b049671002808003f10157e08006c2b944008c0545b4001c35bc5c003008d234003c08015c11d1f3c81525287b800280e5cc80048083d0bb00016880481496e80066081c08b000204850406824402700ff96c001208089f5000780805c2a4648003c093b9000340814a170003a88006080036d00fd5c80020809e810004e8800c080062b0514c080060807393003bec802a04a0e0002408000e50176f8800a0806809015c2480aa084a1070000b080cc39698800941f9f50000e080560f004f6c8024946894008e080009708000c503fbd10030080029502da50803e0c707c011e2c5c0800147bce300022033f84001a3ac808005208001af00f294810419e1dc00de353570016e,
  0x800e6b36a8ec80160801591002a1880240800089080009504cb31009808004bd005840801208018e500312480e4080122324fa0c8054082e8710001c4800a0802e2d035988809808453ef00003880280801e950f2b6880380658d8002832ce6800320803c710004c4801c080028387ccfc812c080be2100014482a0a03584028a08b33bf00005080fa08010690f4f748026080247d000bf08088080006708000ef4caac1002408013ed0109c8806211bf54000424e4e400141e586c000a08003a10090f080080806ef3003020804634a274000c82a5a400080274fc009008085eb00536c8018080071f006494800a4e2ec80054080683f007fe080080836b47000050803a254cdc001e03dda0006657bf34001e08002231b0dc88086080e00300055c80d203c4e800420800e2f01106c8084085b51f00002c83de08002cf019b208384b519d8004808003050d7918801008005b300a48880082fa938000acfda1c0074,
  0x8014751007a08018030b700002080193101e17c800c5bdb0c00100800e59002c7c8032871730001608006c52e3e0c811008011a10039c4802a35023000d00b8ef00276080032b0fc0cc807e0800e3b029d48800e0800c253506b480120802543014078808a03fc1c004801cf340018080101f2f9a4c80220802225000ab0800e0806d7f0004ac8066046e98001c08090b90015f0806e053e4c0016080382103ec2880060800b5787873c802c08002ef004dcc80e40801169004304804c1b1734002008037d50020bc808a1b7030007c0801e89015678800c08000e3010bc08080748ac000423fa3dc00287a133c00b608001377be080805a081023d001504803a9e32f8002c08012410db700802e0802309004c4482ae02489804060803ec901c5548038081dbbd000c44802a0836f350001a8802a08031d5066aac800a08100b70003f0806e0800a6f0034cc8010546bf4000c1ff77c008c,
  0x32e8402520819f43000aa8801608007cf003624805002ed24009a0800e8f141a08804208a312d00003c803c01cc8c000e08004c10070c0800a0805117000f8480266b492000240803ab700d298802401b7f0001c2ca408002a0804ad502adec8006ba3768002a080015b07d2a480240805107034374801e085431f00006080c246c47400346f828c0128202dbc02aa080026b005f70806002aa5000ceb3c38c008256361002d808006830a27408016080ffd9000f24800e0cc208002a08005b305db24818a42909000600b2890002a0801e0100dc5c802608000a308002331ef9b1001808a54b1000080801e0800e8700160c804008003f50192b4808408001b706cc3c80c2a864b800400800b7b1981688056bf98f40004a88f9400508bfad400cc15c8b400d008010af4609ec80fc074124007409e26c02da045a680050a44838004c,
  0x5843dc00180800be11b0d5c8006080283d011760801208058d50011c4801a080bfb9000d588064cda400000e08154b500082c800a0801a7b0059d0803808d7fab000020803a08008ef006f3c801a08574cf00014880703e91a8008608002a108005ad00eb1d001c94e3cc007a10bc2000124a4a54006a0802f4108cce8800c080bd19002a308068080108714b640800a080317300a50c80600800049080011b408b35003c081893d00021c807208006bb00a89086e608786a300006482380800d0101fcec80148d5c6c000a0830d190003d8800c080008b847b00802a15f90c000626676000140803d9d0005d880040804f4900153080560440bc002a080017508005cf010f91002a0319c4000c0802e1f000e2c802862bf140012080016116b5d08014031a68002476a8a0001e1457a40034085b0eb00003c80800801471008a64819208012b3001928824c08003130c17c0805e03ee14000608005a7041f8880240e00d0019a,
  0x611b4002e058a700026607c5400420c87e000121fc67c0114085b2ef00019c809a454260007e1f01f4000c204234000204f048008408072cd015dc08042080005908000bf0d30f500365279b001c8080025f6d63c0814e08016e100455480440802f570999d4806a0804f09001de8804874c868003e6c59740028080375d053844806c2643b400120cbc70002c08002d73fa8888010080153d0d9ed8803c081ad5900048080c008141a3000f0080f204e8bc02560800017080001f09f331015e0807d9f0003348018080cc910015d4807237cca00022080a3e5000954803008000891160ac8002021cb8002a039f7c002847d42c001e02ede8002c081723d002a40802206fb04001e100002b0858c0801203000c005003aafc000c08069e5000c3484fe242f48035a08006473299a480700800ef90169a4802a08009ef001c808008080083f005e10800a,
  0x80008301c8c48028095e359000024800c2169fc0008045f140010080014b08001fd01c735001a0b7520014845e1f000a41e9f28007e2b1e54005401bf7c008e089ed7f0000a88042080001708001cf0f2cc501760805d0b005038854625e59c00e408036f700443c80100448d4001a07c490000a0803d7b000dbc8038080add500602c801208003a9043ce88004100044f005040803208000a7080052f0517dd0006121e50004608004c703072c800c72a6140036429240001e19de2c003608044db001008807208037490019d4804e08003770ceb0880360807603011c648090081d66f0017f4809608000431e04e0800e086b1e9000034802e0827d63000b2880060800167039654806c080657d000d44809ec9786801480840031000108800208008bf01d5c4803a0800191027840809c084c23b00019880f80289e800460b751c018e4de09001840ddc8802822b302c000e08000d305c068801e,
  0x59d9400520800b1bb55b40805a238cec00660805e0d00054080120808b5d00483c801e24f660000808000e9018bf08028080281f046c8080081e1f30003c081548b000778803c0812725000380801e080dc390049dc805406f8d400160800be903d170807e0802861004ac480180800fef002b8c8068026adc006408007bb01616481140a313400680848b690000ec8160081fedf00137480a20800b8d9286b080140805c3902a458819209e3ec005e101bc800ba08006230150fc809e082b931000278806aaa397c00560802405008998825220fd4400280801591002dcc80028a728000d206377c00ae08028d501078080100d476000c6064e54001eb5a9e80108307e18001a0827aa900040c81cc5dd5fc000c09d4f4007864d82c00a8648f9c0072080319f000480802008004eb01f94080460801931002484804a08000e50de6a0800ac0c7740050,
  0x80d2bf00363c80140800dc700d84c80b4080130d00e8dc806601b800005e06d5e4001a73a9b00036080900d01286c801208035d5002d80802e28b51c005c0376040094091e84007a12dc70003a08c673900002482cc080295d0242cc80a6468408006844ed48001c01e090000855f460001c08003d70119e8800202b174004e080c3c70038a88034020ee0004a08386c3000134804c01bbac00320800137017a70803c080089f01353880340800dd3029190808c0808ad1006bd8805ab7a9fc003007669c00169118c8005c08005fbbcf4a0803a08001b70ac074802ac5aca8000e910c9c010e0800337004a2080283d8ff0007221f924067e0864ee3000090801ab6024c001e025a80000c2f53e8000c0802af101ea9080600846427000050803c081d18b0001188028082aa9d000078800e08132c001c0aa6340008,
  0x8004e148d2308026081fccd00013480c0397eac0016080102b0893e8802608012c1020c74802208014bd11d13880440800ffd214cc0804e2e780401ea0800445a92db08044074618004208007e1077f548330078334001608000c108001071b6619002a405dd4000e0bd6b800100800aed0986b8801408004ff01fa80802808018ad0d6b90800e080e46d0005a480100800115080025f01e2350054080038f006084803808036b905a95c803a08ddf8006608c2b4300009c80381e8fd40228c956d4012c155804001c10fbe400545756dc006c0800529abcbf480480881b51000054815201f4d8003403c03001d45b49e8000670188c00680801849021a5480100229ec001e08a93af000030803665a72c0044171704000a5bf8d8003203b3e400300800295025ff4800c08000e9102214806c03be1c0070224dcc00200bce540184082e2df0008ac8288,
  0x80b5990029c480181af94c000808006fb212d5c803a231600000608085cd0041c4842208002b34c4590800c08311cf000058800a01fddc00a802bb6c0008086196700008c800c072544007024fb040012306dc8001a0800c9d1ceb44801e08014d503b3c880a2080134302edec8030080722f000c8c802a08001c1080021d075761003432fd18005caabd80004e0249ec002e4ebce801225861a400340800fd95fdbc4804e90c9c000780800de7224d30803e080b1730001cc81480803f3d00105c801801b57c012c1d474400840802a970018e480ea080063d0846608144085ba3f00004882460807d3f001674804a080599f0052788070080e3d1001068802c3f050000540804429004318800c08001b105b540800408da380056210d0401727b6768005a0201fc0002166010000601c684001e0803109003988801e08001a300df64802a0b2f480064,
  0x805bc901c41c802a080c013000cd8800808025f9034cd880e4080020904081081ce080d92500166c8028080425b0397ec81880967640006070e28002a051f7c000a080d94f0041a0804808006f70240f08024065c5800860805c1d0022cc80be08004198a0000804808000ad07635080140800515008948801cb3bbf0008408004631a077880da08018f50c45ec81320800b29004af080b80800d690cdf808116b94ca400a808000ef08005c900ee4d001e082a1e5000cb880240808e150050808088080007108001a307071100120800c89005cdc80fc081e0290001a4812608182330001f880c2192584028c0800dc705508c806237bc380028080163d000be880541a41b0002a068cdc004408016f9006854801e6ecd08004ec354c4004e080161900f3a08022bb0fa4008a04a628011c08004491780f0805808001670257a082040800f0b0015488002046b2c0070080052f16d12480800800493007544805408052bb005024816c,
  0xdcc98002c089fe000640b1d38004229dc3c000e04c078000c0800581072a60804608013c336798c8086158198003648aa24000608210eb000590807808009eb971020800608003d700e114802a08011472bba0080dc08001d302d3a8808cd4c2d005140a75c8000808283090000c8801c08000b5044c408056146f84001e2ebf88007e080103d1a69a4805408001e71a1874800417934c00382002ac006c14a464002a0802a4f063ad0806a091855900003c80084cbd1c0016205f80000c08004e10151388078080184300cf1880e608035bf00562480e42bcc94000c08175510000bc803a08000b305bab880c21a111c01120800ae5631dd08200080015b022970805e080031328acc4805a08008e148d740802c08e3880010031de80042080539500c60c807299012000440841711000068805801d8080044229360000a083c03d0002f48048,
  0xb0efc8000c08010690205e0807e08176d50000e48002056fe000641008d80054080fa51000150801408001190467d8804201a0cc001608008f5c8e788800608cd849000024802a0a0de800320800a612c3fe482520806b2d00c9d0857c08035810012b880ac0c6de000120808353000444804a080017f0b2ee8806c08093b500c710805808031990007208036080101f0060b48012080854b001770804e082e769000ad48074085423500004c803058928c00420804bf10007b8804c081f04b000ab0800608009f5003444800c2a40bc000808008bd1c62f48012080090702efd880042d3b7000c06012f0001802460000b60a1762d000014810c5189c400660e4cf003c008002c5027ab080c60b532c002008007ed0800851002abd0048080037300c14c80a00bb1dc02b85f604c00203799fc003c01d164001208e0285000068800c09ffb000180806c55000800805408006470355288010,
  0x80da8d0047c4807801e86400385526140030080463d0032cc802a081a6c9001f28809c2219b0008e074dfc026408039bb00e19c808c34027c003c77b03400060dedf000a80ec5000016080017501818c800e0800c11303ed88010087b9e3000078800205875c0048030bb4000a0c74d0002602c21c0058080010f04860c80260801307001bb8802409fc2001540800c8928d268806208209a7000c7c80ee080026b0542b880320800b1b1cd6e480cc08012bf002e348012080017b2f345880700807d8d000288806c0801ec70b19c08146079ebc00a20616700058080024b7fc8c0803c0803bf5027c488002080123122467480400801e2f01245c8018080078d04c77c802a080013908dcc080180801459000cf083b62ccda4025201c10000182872f0002408001cf07e7a88004134b800080080109d001b8080160261fc010e0c01f80078100c6800a8,
  0x800c5b015cb4801a03216800b8d9d2c801bc01b1b0005002d590000c080032900cf088012337c0400220800355199e30800608178430025a4800208083ed00046080a808007d3005ef080460801a69055be4800208001e71bee0080820800ac121ab9c803c0a350c001e080002508002bd214b49002007cef8001c03723000a23caecc008007871c02da080003d08001a3117ee900264531cc0078080254b000d5480ca080534501b28880840800095080047f020401004e081f0f1000294800e13097800100819d59000258801e3000003c1e404c04a9c00e800425eed7c00d601c84800060b78f402dc083c869000054802a080016700f810806e084e84b0001ac80360ccb38001608009773b54ac80080643e40082080007168bd8880020915d630000148094d6b66c003e08010c100f6e0800c53dd7800ba08057e50002b482a40804c0d0006fc8054020124011a080159b115cb0808a,
  0x80110b00576880280801b2f0047288012193e6c00b603dac8008408044230289a08268082457d0000f08068080020b5e9cc080040801df513489880422b6b540162080795d001830828e08025930005f480200800d3f0022dc80120801aa7000c10805aa08bfc002402edbc005408054710032ec8042080bd17000bf880540800f4d003c20803a5f02bc013a08003fd031fb88058d64c8800200a2e98003008dbc5b0000588024304d20004c69a09800384e9d78000a7d571c0026039ce800540a10b000340800ed111998880080808a49000568801c343320005008034450049c0802a08028c1001e5c809408342d90003fc818e3f7c280568080017f099c48801e080602f00054c80600801723017c4c80065fb4d0000603438c003e0633c8000a09e61c00060edb88000e0319dc00280801bf70a409480020800ed50049188042078f8c0004,
  0xd9a7780036080006b08001e7233b5d00680800b2d004a8c803c039efc00341e9b04002c12741400ca0456f0007a08044bf0031ac80240802f830008a4800c081454900161c807204b5f8000608005b3003e4480ee0583b000900800d3f0a03b0802408008dd0051a8807283178c02d8081abff0006a4815c3ebc6c02680802911000864805a0800653009a98800e43189c001608046f9002850806808016eb0017e08018088160700013080042587380078080143300568880789d9698003e08084ef0057f480060b5f400064032988004a08021dd0337e4803a08ded0001e0801e4d0101f4806601b01800cc08002cf0e4db0807e3c5cc400360801c8d0014b88302054bfc0072080263b006e80800a0802d1d00b37c803e080141b0047f0800408a44c70000d880020e28c4004e0800eb700d888800c08005bf02837080c0080040f68e0f0805a31c88c001c094b24003e,
  0x1ef15c00240b9064000cbc42f40008083322100006480160d4ad8000c0801db30694e080140802291045c0880d0034de8006c1b0e4000140807295002b48800c026f0001540519d800b4080cce900105080c008000594509908240080e4cd00069081ce08013f900897c802610bc8800040812671001500801a15de34008e0800623024ab080020800af304f19c80360869a150001c0807c3b03e8000c080107b00a0b08008080708700266080060815fa30019ac80661176280018083a64b0000688054c40df0009a0801ec503489c835a03ef5800362d453c000e08047ed00040080a0080002508003350992410018080040900873083080805455003680800608006df008b3480040800151012bf4805604fdc0004264ef4c006c08d094001808028d9000ac4802a08954e5000020808a0b431400b208001c123abb8801ea15b6c007a0800af104f888805a08006fb0023ec8016,
  0x81058300282480420800599c22b08802202193c00d208032ad082380801808091ed000210802a08dc84001408005e7072a4c80166e7d98001208003f523193c80260801a4d0014d8804008004a902b3388024080c95f000150800c080007f0253c8808a0801d2100080480025e54c0003a2c7aec0074080909d0016b480060800ab500a6b880180802141022b588088029bf8004e08013810092c48090080276b00d254806c0f5eec0084248bbc000cb0379c001250a6c00008080035b167dd0803a2b6c8c00020805ced001f18800c08080ad000ee08028080127100bd90801e02fd8400060802cff01fd58805a08003474db4ac814a0801a350105c0801a0802fdb000814807829ee34002808192bb0000e4802411d8ac00320808911000e60802208045310035f480062436f0002a08011f51f416c80307b5dcc008a0800755031ab88066080002b16632c80320800409009308801e08007510205e48004,
  0x29784000c08006df07703480260804ac3000de880b20c135c00320584500016080121f00864c80087d52d400220c17d00024080474d038bc8801e08000e5086acc800609bc4000680808d3701201080667b81bc01620811bfd0009e0808a365974003a189138000c079ec000241f3458009c08049190024c080120a7d24003048bc6400e61cfed0014a080df55000f8c84868fe91000400800871028710803808001f7367e20801002fdc0001a0390bc003c08d364300001480281af1e4001e0b281800087ae048001608f7c4f00003c803c0803b59032ab48020136cf4002801a9ac006005c3340002024b8000160800b5704b8dc806008000ad08000fb062d9d000c220254000e08014710135a0803a09e1cdf00000c804208001510be068807e08001af06294c80e605782002e2342cec02f408065710006bc8204,
  0x1c43ac003e08000130fc580801c2dbfe8003c5272b00060047df0005a08016090879cc8014dbc3bc004604c368000838c738001e080cf61001afc800608004450172d0805408065b900128880640834e4d000360803e081292f00012480040800c9d0323c4809c021a140018d41fb402ac080275f08b56c81e80870b550001048016043920002a08000f108001eb014455000e08224f50000d080368af7f4001e080166900a178800c8be5f003424f309c001e0800ce3010430804c0802f5103e298800608069a300459c8068773c5c0064dc95e4002605ee580034a773c0001208054130010148012984018000e0df9f4004208016bd03612880485b65c800160814953000da48030081133b0004bc802408015250037bc807a268b800354080007f0800511024e3903c0086d96700017880640801f850028b0804808000ef080015102a901001a08008cb90f4348004083faf10001148024,
  0x2313680010080010d35b5a8800661218c008008004276c031c80700800e570b8b3c80203960c4006408005ab00a8b480b608002930227388060080060d088fb8802a01c07c001608006f7002268801a080310902f13480180800115080014b0268dd001245a940008a08024d702e96480b41503ec01ec0803f790006ac81de57b7f000a4080218503bcf880240801d95000be0802808062fb00e970821c080036d0052f8809e43e484003c08070270003dc81961000080026b12f0c001046feb4001e0800f7f0079b0805403226800083a04080030080d67b00069880a208001fd00943480a008000c508001a3035a85002a0800ceb283620801a080034700862c8060048614001c0800dc901412480b627d138000a080074facca6481b81928a4000a25e4b0045208006830355ac82143490bc0014035294004c0811ccf000fcc800e085a30b000098806a089393d00009c80320b5190000a,
  0x82956f000198808ccdf4c0003c0387f8002408f200000a0867b7d00003c8054070434003c0800c5f02652c805608001190272e0801c116b68001e0811f8700039c813279a3e800d8080534b001f6880a2081616900048c83e657c26800c64631cc0046080329f02c91080060800b3f00153c80c608078d9006a088020080101f03ec98801e0b9540b00000480180972f5700001c8018080017f17da6c802e080001f10212080d4251228002808005cb0aa02880d20591b4001e08004eb00fbb88008081230d001088800a08158050009fc803805f91400403055ec009c081733300117c801e1887c000060801a2d001af4802008004810a20f480ac08015c11fc95c8470545d1c000c0f8a7c003a0802443079b3080a80800bb90029a080d808002650800527012991001e0801e4f06159c802c080059300536c80340813c9700021c8030994c8c00840805f6300119480480806bbf0002ac8012080152b00acf88008,
  0x8c020500005885c4080c00500040082100808a79002d20801202a0bc00122c4d88002e0800a57005a248018080055d00a704800c9afe0c001e08054370003488012259704007a0800943001ea080300802737017540802a1c6394000a123888002a0800bcf46c35c801a08010bb00f1108088080008b080011928a34100060803d33002cc4806e0800407886198802808013810036d8805a080d0a3000bf4802a082bda7000300804408195170006b880784b3b380078080da7b000cf8801c08002510115e0800c03a278008c08002e3023ff080b408011c50bd8f8801c0804459011790800e0800e210031fc8048094ba4002e05f6b800de0f5124005a08058c7000588803003130801520800a976d7dac81d802b944055a0800ed5014c308036089d9390000ac800608011c300e308800a27002400681b43040018080652f00d1e48006080156b009c38806c0806c7300cc408016087288700014480120802345088170800c,
  0x8026ef0765c080c0084b815000240807a080107b2510bc8088085dc8500012c804a080011b249bc880b40805c87000c4080063414bc0030080afa3003914810e2338d80142080006729dccc800e07e778001e43110400280800d0f067a1c8018080045d015804800e04d0c00012080055100341c806c080374900cbec806a0550b000bc05825802dc60f34001d208031db008d54822a08039bf026918801c03fe7000120801ab9000a14800c050f4c001a8b84a0005e0802051005214805a063c30001a08010a33c4a3c800a082773f00040880682c0138001e08001070104bc806c080279b01b1ac8046079338008a08055c90098f48074c4592c0012026308003c0809e4700a06080640803ba5004f0880b60800fa1522eb48024080079d00c88c803c0441c4000a080025700b568808a141d5c0018083e8790002f48096acd7d8003010de98004e0b49540032,
  0x80191505559c806e08024bb07cbe0800606dd0c00d80809469004c84806a0811c3b0000f0802a08002091764b4803c083de4300006c80c60801ec5089058806608dab91000084800808000ef11a4f4805e0801d750037e0808c06fde80024080009dd9b980801e86257c001e0801edd0051b8802a080ab0d0008cc807eada148019e0fd79c01cc35e02c0008020e04001820918c0006ad4d78004e14c96c001008d03c008a08000532811d8802608017ff00ba2c80181117f4001c08000e9015654801a295ca0033a080080f00c4d4805a08b5a5300001880560b773c000408009fd017d0c801a01a1d0002230b994001a080028102a7d8804e080066501108480ca08000c708000e90dc849008a0800ae733351c813206d5900042086a08700003c800808001eb86c4bc800c081ed0f00035c801c080975d000dec80a208c028001e0305ac00440811a1f00064481005d8b8c0042,
  0x8039b306f5488052080089b002334807855e30c03f6571b18043403c8f000066e90ec001802e8640058080055d128214800808049df0047cc800a0805ba300ae60800801d3b00004080047f0041e8803e0f7c7c0006080bd6b0019008034080023b244ff8809e085deb90000dc800a0839feb000078800e081eedb0002cc80120805527002e5880821022340062080136914dd40803c080008903f458807808003e508005810069290030128b78003c0800043080033d0bf301002207d3c4006e08006cd00ec60804c026628000208041ab02fc9c806483555400302f53ec001806fbc400600800ac14853c48036039fc0002408063050062888042293c94002608000f1349028800c0800d1301637080420800db700dcdc80ae080ad53000670805831410000320801ddb00235c804608003012a4bf08150080300108661081220bf0d401ea08003c717d1988258a8f018000c08012b5001d10802a,
  0x5b974004e0802bfd007cb0806608021d704d2d480300800935019e9c8002080164f049a008016038424007e08000fb00eda8800c0809acf00084081a608001c137c54c8042a84d500036a7fe94000a08283c90009f08024080079d08f77880480460f8005c123fa0001282d9ec001c08008cb39fd14801e0efe98000805c308002e08007ed0037bc813208000df0800125011149001808001911f477880800800655035248801c08001fd00e5b08050732530001e084bbcf0001cc803c1b09f40118115cec001808005d1002d24802c0a289c008201fb0000c008014332e8d8083d40bc9a800187e9bd8000a03e2d4002608002694ff91880780806947000598801e080849501481c800608013810025f0800c0800ce3004808800c01aa200006d1f78c002e08002810352f8806806ec4800340800a67047f40801e080102501188c80660802eeb0032b8804e70173c0002,
  0x3b9940014087ab15000164802423c47c0066caa038008a38eb7c0118b16ffc006c2af1ec003e019e10006408008690104288014080109106f680800a0800aed02718c806620e56000c0028fe00044043258000c0239800018080052f04f7f080060800dbd04e524801c0b24ac0026080007f23b7c080488b409000701e435001401411900096cde85c036008005d11dac5c8132080280d007b8082400800a8b00fa00800c04d01800340800eb10a6080802c2e82780004081d20005a08029f300d4648008080250700a12c80283ce7cc002a743ce80084080c7390007b0803c08000e90174188054c17c7000180800067047ee08032affa7400be08047dd007c808030a7ac60001e0802f4d00be14804a08060230012b0800a0385740018081bfa100081c81a011cc9c00be03ab3000bc0852c0f0000b88406,
  0x8008830d5244804c08065a10005dc806e087e119000028805e0832a6d000144801a080030105a89880660a26a4002a0f50a8003c08005d104b6b0800a08005173980ac81260800dab048ed08048080015d331440809808bcdcb000070803408038d500079880b00e0a3800fa08080ad004254824e60821800940273f002a8c58ac0013c84de18002610c61c000a080069d021d98803c0808d8500051080b61a170c001c022e3c006c08027b9004e848020080008b0244fc800a02af60003c080427300040880325be13c000615ee78003c08005db045040808408000f1112448800a0800f2901386c804e0800dd302bb788006080109d0ebac480080800fb500355480a00ee464016a08020b9051638823a12f3dc01d2080023306dec0808a0800fb3089e8c820a080193308dc48806208000836e2744800c08002b300529480128efb88000a02ff7c001a0be510003a05ba64000c,
  0x42eba4000808002dd0d36348010084287b00015c802608034e1009238808408010e70089b080300339b000103c1dd00014080303b0021b8801e08001fd062f24802a01e3980018201d78004217b40c0054068d8c001e0851a1b0001c080880812fb30000f08162080660700bdfc8056c0d3c0002a0ef4c4001008006cd00dd3480144cb7040046ade51801d00b0ac803768c172c0042c69a3800623b458c001041ae1c000c5265fc00363176a0003c21d48800260a39c4003c080340f00437c80340802cff005ebc80860829d070006b0802a0744dc006c32230c002a1a99b00012100008b40d8048028671c1c0066080008308002770e2b3102ac0800a8b003df88024080219700c3f0802c51fdb80004c8e17000181cff80006208005f33e5f1c80308d6d840040080076110998c801a080668b0005d8807e,
  0x801c090007fc8004080060d004d4c805c0808ac10001f4803a0800a5711a258809008084cd005da8807e08008ef00d2cc80b60f4e7001900801a6b036e7080080801565072440805a0805539008c2480100800755002eec80265faf200006082e16b0003f4800a93ee8000380b7170002808002a5121d40805008034ff0050e0800a053f6400360503a000aa054554059208021dd0026b8801a08069c10002e480ca085a641000060801a08005d5005a4480e8080006108000f103fa5d015e08002650109a08022080016f080020b00d4c5004e08010250183c080020b9d74b000004801208002a500da6880280b275800060803a3101af94803c061c44002a14efb0004a0801db300c1b480060801e3d0027b08036080860f002ca48024243a9c00645a6504001432215c000a0801f97001ba880200805d95001078800a0a3797300000c809e08053470002f88022080069d0068948078080013308001670e7cb50648080438d000b4c808a080002b0800287088ef1010e,
  0x1b27c0104083c7bb0002a4802a0800dff0068d8800a0802bbd00de6c802a084c5a1000120805a08017270318b4807804d15400b40805c05001b9c808c08257c01480800d2d003da480020807f330006f8800c08000fb078b3080041d5188000c080139d0015908044935b18000619c9ac0010080011b080015108c85d000e080006d03f9208046083f15500006c8044385444002e08013bb0073b080cc08007c3002028805a081d6510011c4800c03d31400aa16e9e800060803c4f019ec4800c0800d1f00569c80ee08012733f0e58826a0808d0100188483302880cc035a0801c5505f25080081651c00012663dcc000c0dc2940036d72f2800827fd5bc000e0812c470003c88016080947b0002948002351958004808007730454888012082d8450000748012080002b0800283426671000a0bb0bc005c034c0c003048b804004e0800bb700ef18802a43f904003a080038f005b20801a,
  0x8e8207000028801e0807d3b0030348004047ea400a808000e312e514801e10ee2800800803497000578808208012b9001cd480481c61f400f81112b400124d01d00244085a5800e6025eac026427211c002ad5074000302cbbe0014e082972900017480e6a79a28001c4ea440001408003130066c880ac0489c000361519740068080051567b6bc810c080001312e36480809de094000a080006d217f68801e080041900a74c803e0800599036ce0801c0800823007218809608d2a39000054810a08003f1007348808808001150522d8800e53ff4401620b618800ae22ac5c012a080071f005a78817c08016cf03b510806413990800265092c400102359d4003608000f1023a90803208eaec00be08c649f00003080600800cc70015f080120cfc3c000608000c708001f7055861014604bfbc014a13238000cc080406d030b988082,
  0x389f100018080017f01e48080020800f1701157c80420812d73002288803c08009fd00c080800a0850be100038480202233cc006c0800a31003b248096080085300291881260804fdb0149d480122724680024166f30000c10c048005419ddb00024316a7800b808004a3069d68807212cb4c010a180000d4607008030b100a0007e08054d1008e248036080dbcb0015c8801c044700001e0800dd50288fc801808003a9b61aec804e08005cf029088806c0820d670001e081c4080030508004cf007fb9000636a6f4034208016af205a7881680800617252f288070082bc0d000378804e080001f1e55bc803e080006125c0408012200edc01920e6638001808018710696e88010080049d027138802408000a728302080780800029143bb0801808046810153c0807e08000c1037974801e082481d000078802c0e5db0006a0770c4002a08003015eeaf8801e072954000c080038b00449480ec08008516d5bb4805a,
  0x27a940006249b80005413b148006a0a8d5c0060080265900210c80260804ec101389881b0080eb610024b88040081185100097880ba08000e9080026b0b8ca500f0029694009e08070790068f88010089bb370000488030080050b005e68808455920001f4080028100752880f6080013d25f18480404d95bc00260b8b20003408085630003188032035bcc009c1ceddc000a08012b30277688020081a3f500008880240801c73000ac08016d40cc400540b8e6c007817676c006208013ff0813b881c807e458016c68253000300cbbb00008080055d0580a0808208011e700bfdc80867402f0001008037d504f35080660800607002cc480146fc8a40036126d9002bc0394c8029408014d500273080421ec954008a0804625024e88800e080855d007f648046244c500030d838d0000e08002770579bc809008001cd10e824814a1f42c00208,
  0x9ee10c0192080028109e77083220802e2d00069c80120800b8d0b7b588014076be0009419642801982a3c1800fc64b090001e16c95c00e05e29d4002408000e908002a101b185002a0ab278006a08008c30556ec804a08333c50002908034046c68009e080031d1bfe8c802a080bd19000628800608c50c9000014802a08adee100005880a21de10c005e019e7801563d7d5401801d3cf40222080006508000c52334a900480806511000a68801a1ceb540084024374000a0800fe90059888036085d4270001bc8014afd29c003c080acf1002354801c2378340038858c8c001e0800e8706eb288066080028700cd3c80180809b59000cd4801e746200006008000430805c0801e0800e753c89bc8036063758007808000df034108800a080b4b500014480b40fba84000e080098f0a02b08018080021d0b9fe080fc052898008208085fd0002dc801e0805e850013f8800e,
  0x8003b312054c812e1344e803be11931c015208001c9080051b010b59001208083ff0003ec8024083317300046c80940834b230000cc80480867835000054810a08005ad1ab3f08066324a54002a8067b00024500438001c1f485000b4a4bff80018080d12f006ca8803805bd48001608006470032dc803e08d70000b2080018d08003f100a6a5014c08020b904f424831601d8680128c4b3080016080011500e754801e460e6000181edfb000680232600016080001f080079d089c4d002a02eda000060b8104003e0800cb30616e8820208021e502058c813a2f566000ba119aec002e0753f000200923c53000010803c080228501bfc880060b692400462809800006080cdd300015c80540808c99009c0c80060831c0003214bebc00281a3a3c00300802543001d0480620d2cf800c008097eb007628800c08021b310e6b0801c0801d390bdf488062,
  0x80258d10b930801408039bb02ae78805409a3e8700002080b802f6d00276080094309ca5c80080801625035494802a080c8e3001b20800c0818e03001a98802809246090000188006080241700918c80661a9ca00042089f50f0000cc800c08005112ff8148054078cfc0068080232f04da5c802a08002dd08002ef01f929000a07acc4005c080c325005cfc80845b9de4017889ff94004a0734e00064b746c800420800d1303f53480440801307002194802805e8b403a408095ad0001cc800a019e60004408001af01ee9882ac0800fb30d0b4080e82603d00042080349d01d9ac80540802ccf0045fc800e080dabd0001d8802e08031450446ac801439f3740012080148d001700801002a5a0007808036350010b0803e08028d500544c807c08104bd000114802c111a4c0042080999100d8208130d0af4000667417ec003008037ab0004a4801a0257e000a04af460004a0218440004,
  0x8000b503a700807c080059f25bb58802602b574002427c9d4001edc85f800280812ea7001f088036161cac019808000a3c5d3fc821c0811da100021c84bc03f66c0050082db650003c4804e0801e25002260800a080336702cfc480306ddf7c001a1ba56801260803bf501e29c80180802f7500074c802e3519600014080a0c90003f880168cefec002c087b87b0000ac80040926f4001a08007e1cd094880060802a73001dec802a022828006c37e4c0006c0800a8100932880100802ce304c69880449a8740004c08025d900e028801a080018d08002bd043ba500280800e1d00a50c8014080115f0081048078081a5c300040c806c083a7c50000ec80669bb7780030040dc800240808cc500284080a6bda92c003008004cdd8b48484c40801c190823548006099f80005a080e81b00146c80a077d78c003e16d5f0004608091db000bf4806c5ed43c003e08037490005508040,
  0x8019930249448012080151100b338801802e2b8000a08005db0028ec803202db30004662d1d400180809f37000ad4809608037a90131e88020080497303c398800c082fbd50001f0802a0bb75c003008025f9001a8c804c08003df004554807a080a837003bb08004080079f0f03d880aa081412f0013f4804c01b42c004408041f9000854808e023028033c0800e71001800805c020be804c808025430014d8801208008f923f7d4804e08058a9016be8800c3ed9a00058080f305003930810e1cb09c001e520d280008082e00100008880160800b110642e4800208c858001e0801b3714bbd4800a055068003e080013900b9448012080b8cd0003388016190254000608087b3001ef080083eefa0000a08024b5056afc803809817f900001c80180c978730000048004080658f001b3c803808005fba68dc480180cb599900000480340c81e400260954b0002e1df25c004208006850f03308038,
  0x98530f00002480bc0814e8b001484804608000c101daf0800801df60000c0802417000928808808001910f24788036039ffc00d208034130017b8806e684e54003008000c5080038b09356d00940e46e4003c19464c01a4080008b080026904f58501a40801549006c9c817c54696400f0080023301aa1480160802c9f000528801408053f5006770800a08004a946c56c8014038554002a34834000060c571c00722a9a7000701957b000606935700012075324000c0800a63019bcc806802140c030610343800100804897005d18807408000f152f0d08034080049301c3c8800208178c30022ac801e08012530443f8805808002cf004f98806c0b9fa0000e08004273bc78c80603da75c016c0801e17014c64805008008db0060348148db5d0c009e59c2c0014802bfb0002a080de590035ac80ae0807a4b000d808116080071f002be481ea080090576c980820a080621d00093c8008,
  0x8007130103588108833458030a723fe40036756a080018083f2db00019880060801625029e448030081f86700009c802408011a5008814800207d0500016080d481005c34800208009350390408054080890b0004188024db9e90004694557c009e08001a300ad088034080067f004260802407fb48000208006d90d114c805202f310008008006a100a51080ba08045e3004e948180080595d0009348198080227f02222c800c3cb4d4003408007cd440b44803c080052f1fcd3480240802203112434801808003b900a3ec804e08001f3011100803e080676f001e3480060862c1b000028808e512e74004208082d500b958800608002e700e58c802460363c006c0803bff00042c81ee36d07001380820ba50000e08022374d24005a01e498003812c7b8000401de50000c08010fd2a0738804802c23800480801d7b042768807855ae0800626733ac0052080001f0772208096,
  0x52440c009c139c74002002f83c003020896400ae0a1cd8043e0801dc50074848090043dec014a09e828001008080e7005718800c0825c43000780804a5dfb5400289f7974006e2806c0001004d3a000088f22b000c408002a1062a188078a5355800306ff348000c0808423005b20802c0f77f8000c0809017000190807c084d98300031880a40803a6d002510801008012310869d0801214cacc007e08b24ab000090806e323fcc0112068af0048e0800f4f0015c48004080ca2500023480241b21fc00206435ac001c080023b08003fb007b250042332f880092272284000a080009508001853bc131002008021c712b03080b406c65800340b7300000e929d9400360805e8b0007d880c0080bf7b0001488078cb24f8016c08001f7052ef0804a08297170001e4805208211570002e8803223e7b401c6060c780050,
  0x80006505c85c8024080098f055b3c804a08012b9024a70827c10f558027c080002b066ee08318c9e750004e0802e2d0036ec80360a506a9000008801c08003f10b7e108060085a100056084cb01000034801007bffc0048080305500456c801204335000143cdf48000408006f101074080140806d31017e88801c08001df1024e0803c05236800b4080029501f800804208335ab0003b480020801433002a58823408003e5192b90808808012530cc60080140800481003cc880160843fc000601d460009809dd50000a087b04004e0801511001ec0800c174fa80026a855dc000a08016eb0d9518832439090000aa26969c00a609702001140800e210298f8803808013af05a20880043c00c000246dcd880032080dfb50028dc80de027ec8000c08006df003640804208003594dff6c806c08026c3052dfc80700e1834000e01dc0800fa080f0f70001bc806c,
  0x6c336c00a29808e001dc08072d9000578804808049e500068882580800191c36e18806c0800101080032b0106d1003a043e240020082fecf00017c8040d55c4c0080080a1ed00023c808a08139690000c8803408e043b0000608008080fe5700181080720808963002254801c080011b6b6d9c80120803fd3007350807803a3e000300800313018cc080848397a8003c08000e3038f40809e080a46900022c804008df9c02f0080ef6300018480100821781000d5c801e038658006ea13254000489742c00740801163002a44807c02d20400060800c5f26fd188032042bbc0016addbe800606677e8003c0800239843810800c080096b80c9888012080597b001adc8042080062f007ef0804a08000c719e97480881ef3540032426488005404fb400022059cac002a04c0f80024080026b031920805008004b100cbc0804008009ef11ebc0800608561f500003c807214a1b00072,
  0xdbdd1c001e0800377004f50802408c92800140b3bc0007803b770002e080217d00693c8090031464005a08083530094e0802c2d0a18005a08a5c8b0000448024080065305914480280432cc007e08004bd0e97008140080083f00a280824c108c38012c7409b000520b7da400020800d137d7c68800c08001fd0434b08004080044558c128807a5bea640022080002f34485081400817849000c5082580243e000940803b21003f18801e0b1b1c006608012230d0830801a08be5c001c08000f10188c480b64d00a800460800f4d007b0c806c01ab1400a4084a3e300007482e008021c70045e480060800851001f20801a0800bcf01c7b4804808003052e018c804e080690100118080040800cb30016988006140ba4006c0802029000edc802a03bc4000082ba8d0009608005770ed07c800a1c7d30005a14a42c000c080017f0800277011e2d0068183a9c0058,
  0x800647016cd0804e8243a4001608012af3d23a88008d546b8001e6be42400702cfe2c009e0dd120006c05a2a80004080016f0c1c80809c0cf91800300826725000eb8812c0803d1f000ab080a205238c000808045bb002d3480520417a80078081a82b0013388032191c0c002202730000f62a56ac00c20819ab70013f080180800dd50198a0811e080024b018c24810a08def000be0802e030025bc80020803daf0123508058080035b09696080200800f473f6b60807008f7c0006c080377f002ec8812c4eddd003200801f1b001d50800c03a988004c05fbe000327660c4003001e28400180804e5f026384808e0804a4503b0708056091d19d00001480a20cee6000580ea6f000c808002e700e0608040201ae000741726b800221a58fc02b808024af049c1480180419dc000e0a2f28002a1640a4001c,
  0x8000d308001fd07df59009e284e84001608099f1005ac0804410000671cfa98809acb6f7c00560834d1b0001b8803a0800241080028d05a415001e08005d5008718800207ea04006c01cccc00881ab80c0012080021d188f8882102a65e800140800455004e7080940802db3052638804208018c701e41480084e7fcc007005d7ec00140801a230277fc80180806fbb0014bc80240802e3701494480820c3270002610d264002a429f70000a1e893402c608008bf001c3082340abc77d000008814a080024b3289dc802822a034000602f928002696dc6c002ad75bc800820804a0f003024803809366ff00001480f0070a44000a053610001808139db000cc08008080aa8100ab7080a014ea70005a08583c002a03f76800060800d1f478434802a086486700004880320802f8105636c81180399240024081a8090000cc8032080022d080026b06864901f608014cb1864748266,
  0x11af6c010e019ed800cc080199901578081f804e21001e609a9140056080b993001e28800c0800c312aa100805a080018d06f7e4800a0f59b800561b12bc0036080251305f26080640815ec5000138818ecc518c00be9df440004e08060cd003c24801a095c221000010800634015c000cb9320400ca080496d000eb8801a08006d9006d248018035f14005a08077030024a080ba0801f5101840c80640800493011724815c6d1ae4016208001df01255880f0080074b00baa880660800f7f0230ac801a0800acf108c68801e03ada4000c080074501afd4800ad72320002008006a1003d608006080bfa1008ee480540fe60c00220811fff001098801a0933d403ee907248000279a63c001002daa400cc11d6b4001425e7f4011802a264007461bacc000a0819f030002e880d43430a0019e02d59c01c60802b8d0009188018,
  0x8014d5005c9481ce5b32d8001a0802cb707f214800c0fdbc4000c01d32400580a8d2c00cc080a765007d9482221ab00800f2080146b002e3c816608016d30035e880260f9ae400662f693000040800493b6ba2880440c22c0000c17a718009008000a31d9e188034dc73a000620800a970b39cc800408000c70dcd94800617cef8003c08001d308002a500d051002c08001190305188030037a780018080add50006c88036c80314003c080028304565c801e0686a800ae080040900a864800a08077f9001878806e080ad5f00031480b2131c5803e00800ffd00230880e4080025708003df00ac310034144078001a1c1e1c00460802bfd0008b8801407f0c000822952540036538cb0003229ddf400a00800c07021054801a080220900095880100800cf700d6f8803808004630136288018055fb8010c080017f0c5be0806698028c0104080266500311c804c,
  0x800287080038b01095d000e08028db00ebd8808e08002818bcd4c818801c3fc00d00818bdd00021c814c08773c00d81079fc000418273c006284cf8800cc0ec93000f6085af7f0001cc80300836fef000374820a08000c102599080460800593049ee4805423021400561ab2b00046029b440054155634007810cf2c001e97ef3000301f1bb0006c080611300d548805a7609bc0068080051713bbd4804c1fe5dc000864102400360802af1003280813c08002dd07240881b8091b080042bb05a40022080538f002070801a0800f4d004b1c805e06cf60014c08057ef0328e881a2080303b011e74801e08012733bb158800c080c02f0020d080500802033000730805a0818b530000dc800a08000b30800977017689003c097950000c080010d4417f88014251410000c08007ed0046b88022023c34005a58d2800086081b51500029c811808005ab026d6c8210,
  0x80240b0055e8800622f07c002408007ed04d1d4800a08001cd00ac80800c080074fc411d88098c93a58001c1c3b0000628f69d4002a0831c8006c061a30020a08001fd02488c835a02924800cc0809037000a10800a030eac001808010a30012e480500800107941f6c828e0953a4f0000108046a6e984001e080d3150001f8806603756c001e08b7b63000060802602ebec001eb30a68001c0a9920006eb6aecc00280806e1500f12c802a4519e0002a787ac400386955dc00d061266c009c0800167dd4bc480ba0836d690000f0813408000bf036838800a0800095c16b0c82360807bef0050a8807c02a5100002082642f000104803008003f15d3f14804808018550819348124326814012e034b68004e08002950d45f480b208024c500976881bc080009708002510269a1009015d980001e08009a35baed4800208000bf08001bb026d410028080016f0332708036,
  0x835b4b000090800e191fb400421fca90006c080d98b0006e880e40805b2b000eb0800a08007550318e4808a189f78000608019a3005964802408f780700003c800e6cc65801120802a65006aec80360800985201eb8806255981c007c080a0f1003a1480e008a1ca500001c81f808002ab02a55c81aa080229100f7b880707933f8003c0804325055d7080d208040a90024cc80a2111e88002a031b9c00a408001370dd30c825e080067f005e30805e03021c003e1f6918001616faf4002603106000b8088ad000060800dcd0044348096521ef8000226addc001e0a3208000a080116f0019ec804208574c100006080ba080016108002cf0304150074096514011a0801b6b00439082ec055488006608003cb056f348008128af4000a08000e9013c68802a080403f0026dc8008080077901ad4c80ea01afb0002e08009ad0060cc8012106d700006081054000e,
  0x8017bf001ab480be08017a506dbd8803c7b11d0002ca764c8002a0813435002f44803012bb84002201a580004229baac00741880ec00c607d30800e40643c0009008005ad007d6082b608082310014ac830208015bb081e908160100003d0a3c5080320800d0102ec0c8004ac33ec0006b2dbf8001208009f70112d4801e0e40d8001408f99000361a954c0034080285d002b4480060393f000180801d09088560808001bfa000ac08721d900019880860a6ed4014e4b2520000c0800a9307b438803817f40800840802803001510803a08018d7001e3c80c20801085006b4881ea08008c30063b483960842d2d000558803001dad8000e581594004208b7d6900002880ae080057701e784801e0f38c0006c09cecb900000880280805e57000f18800c08000fb3ae000800808039cd002c50800a03cc8400080956140054b6d0d4000a,
  0x8014d5007020800203832c001e08016cf00c0e0802804b630005404a1d80014086c6610000408006075d9c006a08002ef02c6a0800e1d10ec00400802e070112a4807208047c3000420807808006fb0038d0803208013c30012148016080017f080024b00c2a1000631dc4c00c005adec002a08001d308b200801a0801a2f002bfc8082082db2d000438821c080e287000870833e08001674050c480700802ddf041cf48014092232d00002c800a0800269683838804808447d90003a88032d10554001e080e7f1002c688012111ab4008e2cccb800240800199080067f00b7c1003008020ef002e20804a08050030022cc80580800af11d8cec8044080755f011ce4801eb35f58017e082f43d00047481162d86f00178080009501e8408044087ff1f000098822602ea6400e40806ebd00021c8066020bc80078080065b1234f881400759c8000c080005308001250fec3100100801e0b0339f0804a05773400a6080004f08002771191310086,
  0x3a9d3800400808bdb00451880d40805219002f80805a7786ac012608000b5027680806aa957a400360847d430000c082cc08038470006b880220a6b3c00782299a40008080127900b2e4802808055e700ae54800808000b5080023b13a2cd0028080127d00c594801208003d70c98d08074081e15100078880a810f1c800c03c9d7802200bba2801ee0356a4001008046df0014f4800c0750e40026080927d0033f88004791370008c0312c8007e264acc008e08002510159008044723c98000c0800295013f60809a080023b080026b045aa5009608000d32298008030080020b0425a080fc08000fb374a1881b6080071302f34c800808156050006048046a22a60010e0800aed8703fc80b606b908002a0800dab033cc4800a0800dc7530fd0800e4f7344000c092f887000014805405e5a403f006808400ba0800067080010d06a58100100a34a00030080006108000a32cd90100d407ed48001c,
  0x22440001e08316570001448002080011b11dc80800a08030a302736c804a0b76a5700000880280801a2f0008b880260801e4f0007fc80d0d6e62401e805843c02bc01eb940068080065b00e974801c08000c701944c8008080011bc7b044800408038c907794c8014473f6c00ee39d23000122477f40018082c23f0005f4803e081df810008608024080018d05dbd8802a1413640012080028d074720801e080098f06476c8054080028100bddc814e08000b3037c20807a02ec3403b408015050104bc808e08042dd01402880260802e790866a48052080004308000fb135d09002a083d3f70003548066086c37f00004881dc08023f30026208052080b5ed0014ac80067a70f0001403e068002a080fef5000244809a024a80001a01a89c004e0a0793700001080b80ba2400006822024003e462c880048080bdeb0001e8804c081551b001230802a080148d1af874800208039af003b4880281a32f80020,
  0x800b2d3be4c4817a032a480458080060da65968800401f6e0003c0d7b0800140b0440003c0802b5504cbb8800417a240002008011ef000e00801e28cf54000449961400060d81b000320801ce1061ec480289d479c004401f4bc00a208018c7106c30816e080280d0bc5fc801cbcf934008608284c30000d0800a08060bb0005048060080a1fb003a14809c430e6c00320cad20001008003c7070f80801206b1540024751134000688e9d8000c0909f00062083334f00008c80a8038dac00d208000ad059a5881f8090119b0000388354080025f033f20801016c380000e055ef40022080b747000720802408003ad01e4f880060819c5500021c8026080008b08001df098d81006408017d5042d688002038be4002221f090005a06a53c00cc1ab6bc0020beb464017e08000f111c028801408123190005c0807811e6900088,
  0x16449804ec54f3a0001604d3dc0020088bbef000034800c08049b5001a2480d022ab5c00320805dd30019588016080cb1700101480260802e07059c208034083350b00010880121ba9d40008243c04001c080095f00c45c802a070f080084080061700cbd080200800c615dcdf0800a08013f300306c800812176c001c14966400080203240052080002f08001070ee7a100cc0d9638006c0800a6300723083f20805b1f002b4c801c0800b9912f96c804e080244d00109880b608027550051f480d208000e3080050b0165f9008208078fb0049d480d2080000d4aa6008002042dfc000a08002090800347010a29006e0829e9900005c806c069b2c004e48c0280006080630d0228f4805e0895a3b00003080200800a3d4dca10812008000e9012d7080ca08006110221dc80260800a1f002a50802e08008a50f80dc80140803199005704803a02086801fa12e81c0018245ddc00160816480032080024104993480dc,
  0x8000652d3c1480041d5f8c002408021b50cc72c8072080032b95a5e880a8080060d0cf40880ec0806c910047608006085a7ab000094803a07a2200092a262fc00160800bc30037508018080e1350004208018080597501bbd0805a0801271337314809270e3080096080050b00773c801c08000e308001c10109ed003203fa10004807a000029296903c02d60800125047730806e04a804001e2cae380084080042d050e108018080cd570003a0808808130c1000a50802c08c0380042080787900044c800a080007f08000a70a28a10020080576d001a60801250b9dc000c0c0c2c005a01cdf00006081f5e300041c80be0f8f2800383ad188005e08000df3be1ac809803a99400ac0800c8300374480080bd77c0016080046300826880980800f530057c88018019f1800100803215024378803c29de40002c0252e800900810e47000da8811a0800773002704804c0800d4f04509c8062,
  0x8142db00040c82a61cf660000c279b78001c13317000020752fc00ba0800359033ff88022080009505dcfc801a3845200070ad7f00003c0800e5d08ae58802608a0c0100001c8088375504003008001610d3a348074593d34003c85420400100807051016a04804e668850001208048550445d480a80fcc3c005a0801d6302e6c88122aba48400f0080052f0063dc80460590b800f26c0b24001630e62800120802f570055148018705234007e086789d000078807208000833c4d4c8044083ad40010081d3c3000e1c801e07e870002417ef98001e087497500011480120872685000108800201d1040006080035b008728807604b954000e080015b094bd081d80898a2f0000c083263f7e740034080650b00086480200800fb529a2cc807c0268ec003693751800260a05603000014808208000e356dee8800e02a0d40060,
  0x800577008f1080207f2d1000180808819001b20803408000df0507a8801208004e100fbac807adca320001e0917e400d202b700000c1c5bf8003408000e909438080360861cc000c08002e701737c81440814b7b002acc835c0808eaf0002b4807e0800779007e408324061ef800360800a570fc08c802809fee2f00000c803608dbd8b000030801208003b30dd61c801408029d700283c801c08550c100006c801a37e09800604d74e8001c0803db502dae0800c0805f5702a738806e08000bf080033b017765001c190524008401cdf40032080036d01227880040800061080018d118201001808fad9f0000308072080094310c9748038080021d205dec831c0800301161d6c8090080074b002b748002080020b02b8e08064062958003c328f2000721240ec000e678e60007046e6000048b66c10005a16aeec00424bda58000208018f50531ec80360221d80088832db801a6,
  0x46d118000808121b10020a88016081e143000084802a817e18000608050350066e4803008004eb04119c80420800665005b38806c08001fd024e70803c080079f2a8d1880480252480054080103f001ec0820002314001ae0885c6f0000b48140039e54029e0830c7f00043880180822c55000108800e082f1b500052c80220800419011868804208004c10066b480180883d4002a08000e5080040f03909100140813ef10000b8809c08f8e4f000050809a0875dc700009c803608003b34c6bf0810808a780000c944fe8000e0808ac009007ee0c003499bd5400320807b5f0053e080180214f0001e082f975000184801ebad6b8002208016b502d534807e08004b10b9808801a01c3e400b808003f50c1e3c81d64a4058035e0800a7bcb74ec802c08004bd418054806a0e04c00018b70db00018080247d0626a080b601c3f4000c0800d1300c41c802e080015168bb00800e15e584000a,
  0x80241901283080100826a3500075080205aa87000b40827db1000758826e05ebfc01e608003474a27a080500c55c0000a173454000c1f7a8400088273fc002208012233749408002237d0c002402272c002a08008a500cce0802e365ba4003809e404005852383c0096080af99006dc880aa3d8afc00100801d7b002a54800201b80000120800e2702e5d480400800407450bc4804408049e500ef2480fc21d7bc01201bb78c04bc02c74400a60800a67038448809c08000fb3d5960801808025970a85d0800208002e30156bc8012080026501f258800405d9c00038090410004c0800aa9004368809e08018d10dda34801006222c00240802eb7000b34809008dbc4000c080acf9002c4c803002a5340032080160903ebd88036080085d2f4d34806a8dabd8000c08000b5114540802608382af0000c48010080094905bd64808a080006107bb40803c,
  0xbaa8c008a08304090009d880260810be50003bc801e080009dacf78080044546c800480800293b0dd9880183ea8b800661398cc01740fa2fc0002083aff3000700805803cd50006c0801085004b7880fc945a800048087390036e088164300007c81b61cffe8007c08006530050108006080023308003fb006b95003c0817671000f3c802a081f8ef000198802a0824f2b000b1c803808002e708004cd00a9c500720db2f0001c0264d8000c20b620004a39fb9c0082081b6d1000828801a4290040178059b8c00260b27f800247732d0007e060a7c0016026da800f20809f7300361c80582e25c4001a34f5e00018080629f000850801008002ef03c3f080c00820b3d0000f08066082702b00069c842c111174000c30b16c00140315f40046080830b000c608014b5994800480826a55000598800a0800287669384800e08000470b69d88054,
  0x3930400060800d550098c08012082f77f0000ac801208007eb33c54880a8146308002e08010e750441480a4080085902e5bc80045d237c00020cf8080036082eac00040813b6d001e8480020afd80000a080127d06e82c80382790d40004236de400440801de100269c800a02a40800e402b110003cddfb08006208058ff0004ac80342692ec008c06ff04036408ba227000054803c049b6c003e3afe080048080700f0041088016080c9b500036c80d8080121f00b7fc802c08013c3002cbc801e0804c4b0295e880180801da50c120880040800b8d0610e08044027da80030087b9a9000088806604450c0288080068595ce7c803c2031940084080042d168fdc80ea0ddf08008a080115f00b1ac800a0805d410002a0806c08001f700a668802609015f900002c8004086650f00017480140800e2f001f6c8042bd19e800641000007080008bb718010060080010f08002e3025a410012,
  0x8001a30421e8819212062c018c0802fb300152c806602b730000678725c00040820a95000fcc808008b69a500006480700800059095dcc80060828363000570802a7d12ac01767c1210007c39ea48003c11bbc000860803143000f5c801208007bb0059b0800408012b913dbc8803608947830000cc807208004c108d708801ea9e324003001d7cc000209447390000388012080022327cdc4804608027a70071e88270a5b448046e07fa6400140800e212db7f48006624a48002e0800125ca36a480200801e8900a4e4804c0802921001c2c801408012c1007394805e080543700036080f0061200003c080221b007cc8805c01da70003c0800e5d010ef8802ec6816c00260ca330002a080021d019b2c8034083f58300018c80140802849007004804e08000df08001a3017cf1004e080064909efec80700808be1008d54800e1bd76800060823fc001213c138000a08157c10001748104,
  0x8890c00160822e7900010880680830a5d0000e8804611579401f82f2b8400560800a3100169080780d0dc0002e0c6114004e080022300adb883fc0844fd10003308074080052f00ddd880060800d8b00a3c480460803c4f003690806e08018df01d17c802e080023307c128803c78a6e00044080008b08001b7022199010802eef800a05c6628004e0805aef02ccf480020808a6d00b008801c080003b4efed0800e09193c006037f334001805403401c808003cb0187cc802215a0b0006c08006470042a8809808024d9004a48801008008292332c881bc08003ad007d7081d0939470000c080039709d82880040c77d0001a45fefc000ca7e5d40052080035b08a2408042080044301ece4802a0819c93000198804e1115ac0018052a040150080004709324c826008004c10b947c80820804bb3013f08800e59f56c00160237f00044081b3830000e88046080903b009c248032,
  0x8008330036fc803c09f278100000c808c7811d4002e05b14003b0080065b05f7e080460a2894001a7191a0008a3bf1bc00100801a7d040c8c807e08001df0800371033ed1001801cec0000e18dccc001201c700002a0298ac001c15174c00260809f3b00087880dc12f63001623684e401b6080096b04344080361b405c001208004550888f080500dbb90005a034a0c00060eeb70000607246400362676980028088cc800068e78a4001e080021d0ed540805008020c30269208042080af5d00123480480353ec007e0241f000c4080707500f4c881e810f958029a0807f6d000e6c806a0702300012036f84003e689e9000100516300030080030500eeb0804808024df0007808104080a5970005788018080100300267880120800089080011904678d00e408001992aa9cc803008007eb02cd7c804008060ad0004d48014,
  0x839ca300070880080804cf1000538801608000c10800347050c1d000808021e901774480280800fa704f944800e080014b051610801e082943100016c80300a6ff4002a0a9b400070112b6000320dd53c00e208000bfacea6880501ea2580048926408001c08006cd002df08012080312d00c264803e080266900073080822df83403d846389c00aa080e3290008d8805a01fae4006009c02c003c08483c01ec599074009408013d5012a5c81040548e400ca0800b510101a08020080001d080001f92d521002e080a18d000294803e05c7f80024055fc000100800241034b6080680803e0900ab70800c0821ae50000c8804e03017c00282cad5c000c08002f914420480124e2610007e02570400d21000035080009d10281100787b7b00006e080a6df0004cc801e0800e172d123880c408000890b8ce0806e034b5c019e55f10800c408005c90056408068080119b1127508022,
  0x8006071180e880400869d690001c880321c050405b0080076113577480421f7ca00012195d14000e1d3660000a080bc8300252c80565ba660000a3ea90c001e0803eff006210801a095773500001c801030f084002cae794c001c08032350026c480022e463800469ad1240014b17d74009c08001e702371c81ec080390105e64c80f645c698002a6a4a8c00220800971006a208060080015104c4a080120801ab100096c801890b45400145bdfcc005a49e2f00046080786d0002048102080c64f0050a0800209e614000a08175d50014e880600800067028278802c080c7bb0030d080160c1644001e0805419003d98812c3dd1900026080056516f18c802a6f1f900006080574d02cccc80ae08001b105b5388058080043f22bfa880d20805f6300054c8132ce52f004ceb4ae3c00540814a97000ffc803211bdd800ba02b54c0016,
  0x6c474003627b2500030377df0006229f2b401380800a3d012b248054082e6c300055c80e2080783501329080f8107180031c0800c7306bf2880a808054610002b88122080281f0c3364800c0806857000b84801c080017525a73c800c080010700e2ec806e080307d000770805a0800bdd0021a4803c7ae6dc0054081f2df0001ac802208062fb001ff88032587054001004efcc0056bd566800b808022e1097938806624497400080800067080013d032c8d001e514c60004608014d5093144809011c0ac00740825e2300007c812c081a1e300214480dc07f46400981d680c0090081434b000de4802e0815d690002d0825211ec74004a08089b3006238819c56fd60006e08027e3015e3c801808011633a81b4804c7ec0fc000e39c020005a8a69f400040257dc007804137c009008000672179a4806069f41401c801a1840068080085f03335c8006,
  0x80016f2cc664803c638c94002620d5780052022284001a080a65d0002f0801008000890c6a50800639626400c20229a0000408018d7094de880ae0803daf0063cc80064a0df000680806ebf0085a08012812be4003a0807e2b00a00881680800529a42668803208374cf0000ac80e8142e5400360800d21001db880ba080a585001b6c84281063e4006c08001f702a874818697fcf001740804859000748806a0b34fc003c080904f00236480260806965006f7080fc0815893001568800cae39a00010852600001e08001cf049c448002783ac000580800061c590108042782d6c00540801e250030b4803c08005571048a4803209b99800220247440042080071303aec080240850b7f000048800602a6fc006c0804dc900d65c801a080edfb0024a08006c269ec014e08240190000a880300802d0700253880060fd4dc000c8602a40048080107b08f67c8024,
  0x534d88001c0800445004920803206eb04001608018d10022508006080172311192480061112880062082f7d90005e480e80642b4011c08109570001dc81ce20c0b0025c08467dd0002888032080041900b4f4806c08002090562dc80dc08cc1e700006c82960874b8009a0bf0dc003608002f50946c8800c3ff9c0001808002cf018e108014080486b013fb8801808026c9060b38801e03bfcc006403d254001a17ac80004007590000e6080119b13616c80521148700026080006d02ba4480100805c75011afc800608011a5006d0880260d37bc00100298440086080481d0009e080420805bc90022dc80d6a918b000960800517098d9c824208003596782c0803a1b6fe4037208012b501e9d8803e0871cfb0000bc80d20800bf59bd2d880760658ec00140532640028080587b000834800c2ab6dc006e92e850001008068bd005970806808000a3024200800a,
  0x8195a10004ec80189d3134005001c9ac005a0801645027a7880640807217000e7081fa022dbc033c0812f1700064c82520800ad90253c080064be5e400ba3de040001c043e48003035356800c80482d800e4842450001608c6040018035eec00121bfcf0003c08000c70457c880082d98f800b808005170055f8800622502400180b23ec001872915c0006080d5df000120801408067850051e8802408002dd0800713005871000a08065a5017e44802008044ad002a4c800aa0f008007e0294840018d88f1c012e980d80001c23785800de08035dd01e98483f20811ccb0001e880460953ac00684cc24c02d0149b8400240803d03037ebc80b2080101f01a100808a08011630033cc80302e6af40002047a68001c0842619000270802c080085d00a3d8802e0e1d44001817bc8c0080080b03f00017c802a,
  0xb0bce400161aebd8002c2552e000e20800d8701e4a481dc13a36c006445cd74003203a2280022081070f00057c801a08011ab34e04080360817deb0004dc8076087e083000048814c439cd00076083e3bf00006c80c80802afb0138c4808e080c98f0068e88044abf730003a0830d5d0007bc800e142ba0001e05d77c00100800ec300198c80a2b55c0000800800be90a55008250080051101b72080742693a803346accb0007a71ecc40022021bb8003608018370a1fdc801808001af00c0548020080c173007b44803c080069d13a91480420dac00005408000bf124358800a024eac00380504c4001e47fba8008205051400185efaf40012080254f00324080f2080a7950008e4803608032d100095080340801093021d6880c608004490089ac802a080028729efc880cc1c9f50003232de9c00305c6e3c00105e9c440048,
  0x3038dc002a080012503b77880b408055850020a0819abee46c018c080e3c500391c814207d7f000440817f4b000668800a01f82400120802e79086550801e0801c45009e0480140d58d400240ae53c005a0a6aab5000010803a08003a90bb1c480020801e3d040e68802808006a1007cc88030081539b002dd880800802287000898803c48daf000d62b06d40038080007f0ff49c803a080134319f2c0801e082cb3300008480562717d80022230a0c006612121800c008001e70411a8823c08001070d4ef080f4137e9800b4add300003e09245370000148046074ce8001808057af00f01882ee3678840038080078d001d748012ab4678000628ae0c003c08002d708002ef00cbed0094081205b000414800c08049df0033fc802c1133e4009c1d8f7c00ae9546c8000c080008b08005cb02d5f1000a08006ad2fc0c480261bd1b000ac08012cd019fc880087850a80072,
  0x2b2000036083db290000cc804e57f1c8004401eeb004240224e8000c0801a17001d70800c4627c8000e6b1424000408011a503702c802a0810763000180801211fd8400920806a3d0111b8801e080100f003d6c801808034af0028cc801e0804261004b1080884eeb800032082e44d0000ec806a08005c901d7d8807408013d50040608046bdc9b401b8046c1c03640801003001e24805008021410ca3e4804208041150003c8822e4d32dc00e209245d7000048800c08000f101f2c080360801aab0bd9e4808c080ed5b000e4480a0080e3ff0007ec802c0809199000e0c802a08002cf00a2d080400f29100012027dec0014201a9400127563e0001c08013c310c338803e08018c7008494804605bfe000446326d8000a081032b0012b4804a08130450006b0808a080ce2f000d84808208006dfd6b078803e06d91c03cc0800c7305e8ac800a0536d0007e08003d70184d4800c,
  0x8004c100307c801808007090daaa4802e08e8f610000188032080c91f000164802801a12400c0080016703e10c80a20887305000030803c03d0f8001e2a177c00140807163005c74802808102bf00020480600ae4bc002003dbbc00781d969c0046677028006e89c4ac018a080079f002478800801b578005808003e5ab5ce880a40803623000a3081a40801d09000a8880a6080475d000e4c8026080ba29002a708022080df5b0009cc800608001c10092a080662a19bc001e08003cb013f38811608007c300de1481b445e18401860808f99004278802c088a10d00002080600e9d20006a01c6ec003e0802113093590800c6dc1c8006c080095900aba0805a080894d0001e480520809d97000b28806c1eae90003c08008e900685880027c37d4000a080006708000c503c4e10078080801500b1f0810a08000e347cc1482a6080038b4a6fb08072080042d0d6ab4801c0391d4002a03a9200030,
  0x8005d1074acc80122cb458004a0800c5b082a9c8010080007108001d308ff050018034f140060083178d000054808c274454002a10000610a83b880b4080009508001a50464b10052700aac00065f6940000c0800959b3b66880c6080013d0392f4801a01c1f8001868244800400800469080062b00517900b40822091000390805c080fa250043e8816e08005270067fc80160800af38abe508042091e3c00fc0803c85000d5c820a080595d00048081b8597af000f602af4c00220801d7d182ca0801e086da6900005480982677c4001046b1bc00aa080081500b9008130080064167cc208014074198004c082cb4f0001e0802c08117df000128802e0e9fac001e08006c5113eb080306d2750000e0800bc3032264804e4451d80054083dfaf00047080a60812f310026ac802a6ba2d0003c1df7d800420800db7003dec800e0a1129700000880a2aee3d401d40760e4011a0572c80252,
  0x9d4dec0090080061f0109ac800492939400063ad9580030383a48005cbcd0d0004e0807f3100707c81860801a870014a880e436560002705cffe001080805273004a50802245a8fc00d408004254e595480120821e2d00010080100817d97000120800c2ba2c800183ab2580014032f300010039d50000e0803c1f003934804c08205390000b4804e0800d0f21e100800c6ef4d800120800cb30195fc86569d8c0800ac0800c0b263c4080023ce93c002e0800d810e73608090080132d0231c0803c0869f0b00013880440802b55025540801e08041ef0054048006c9f3c800406c17e80026080089b01930c803608118cf00034080120361ac005808391ff00021c80300806157004d4c800c080eed5000ce4802608024790017188006761324003a0801945080178805a1178dc0032080538302801081060802b6d04bcb48218080113901becc83d28965f00052,
  0xfc320001c0800b3f0d2ac8801403ebc0001276699402aa08004bd13c7e880d274d5c4009608003f1003f48803e074bc4001e0e89c0004e034544005a08007cd00415081d8080038f044dc0806c0800481004998804a06044c002e080017b15b23880b408001610c9bd080a208028bb0401c4807e084552100045080cc08004b129971880740800b23002650809006ec50006c08028f700377880164ec0cc003e0800065080006d05d971001808047cb00e18080c008010e701900080360215a4000a080045501a88080240803aa5007c38802a0801c8d014d3c804e0805539009948805c080b7ef0003508076031d1c05a2c500e0015c080059f05ca58802205d59400120800e3b303e40801205724c0032bf4cf80046b583e400181861ec000e08002bd01c46080346459d8003c2c4c0000181854f0002c157f28003c096b00004836b410005a,
  0x80409100c8dc80324b0e38000a08004cf08ed64800c0800dff65a5c48006080c367003ff08002080107904ce14802a080d9ff0007e88016080007f279abc80420802d4d0503e880200809397001ca880760870f2500003c80208cbbf4017e08020ff01c620801801bc900018080002b7f83008008151030010208016e5001984802a025be804066c5034000c0800d0101044c801ac134c0001616a18400020b1830000a020f04003208039bf0004b880460980ac0038135ee40034cf69e4021e0804bd90013b8815c062fc0004808007610e3590801e04f334005a95dac000ac08059b100cd68811c080b4e50004f080a00805d13000390803c063f4800de576624001215fdc80048a9e048004803a2a80042292e9c0018080019901f5e48014876d7c00460839edd00009080328d3a64007e3f4b1000360853cd500004480d2,
  0x3ddc8401720801a2f1216f8812e080035908d94480280331ec01e8313b4c005a031868006406d020000808029e303935080225d2d24002409ad94000e01ce98002474ad6000340806e9301c4e88002080146f0023cc803008033c1003c1c80e80800595002c04800808084ef000a04828c03abb400421d8a58001e8183dc000c08e284007a08007550045d081900800281a05210803808003c7044d4081684adc10017a0801e01175d0c8046027a500066080006113b03c808c0803139000ba4809401ab8c001408004ff686f5480040974ac003e24ba98000a080738d00027c808a0801d09024b10805c1fbb0800a60801813001eb4801e08017e9000c30808c05534802b0b3f8c8007e42bcdc00bc0db964000602ee680052219a44003252acb00234080198111a17882d09e4bc8002808003770041888006,
  0x6a97c008208003a10114c080360867e7700006c81220f3190047478cec80016082a0f700030c802c080cd4900274480760800a81001ff88254872b300136171d5c00e0678c7c001c08903010000b4800ece1730000a2fa54c004e36a62000140800eb149802880524a20bc0012081068b0009308030ada39000445df118009a024204002a08002a508004930064810018172dd0001a080033b0049b48024080024b00b284802208030c70290108104080405d00bdf88274bf4ba00050080011b024500801208126530001cc800a543288001e083783b000294808a08001a3dcfff8811011b5e8003008048a1041c98802a0803c5b013574805a080ddcf000190800a0260ac0044080b28b00619c815008002770800397007a150262d77cf0001408007090027e880040800989002340800c08003730df548801e13329c000c62277c00300821227000384800e0800b65001ee8804e,
  0x2fc658009c37c1100054080092300766880480803a79008b3880dabf0aec022c04dab402360800071b96e00801e08054910009c4806c0800de728fd8c8064174834000e04c438001c08000610278d0801e080055d00b70c8030080051b00336c80c8240cf40034080141b0056048020815bcc00060800c4138fa7080340627780036158cc400540818101000ad480540848d15000054801e080249b0781b0803c040c08028a07024400b41da6c4003c062984001ec25d3800820b288401880dc274004e08193790010d8837808000d309e4f8800a080decd000384802c08016af025a2c8088080008b08000c5192abd006647eb0000300806b75005820804e18000250eff94803208087b300e1e0801e0b3f14001e023b58000a0285fc00060f6588001808010f31b5ad8803608018850a5a5c801e080832d000e708014080514901a038801c0800e1d000ff08086,
  0x815e51000234801e1b2130004408015bb038518800c0801337006190805ac70cfc00be08000491de6808066228f84001e08020ed004548801808029bf073d8880027d4e5c002a08002810800397029e11000a08307c1000054806c0d43dc002a449e5000b008381050000b080b4080adf3006d588108080003d7fe72880c00800b8d001eb88022378ef401940801a7b041ac4808859f45400480802209000924802a29a1c80014a1c6900028080042d0076808060a4b2c0002a08182710001a4805a08001af027ee880660800b7b0449dc804808006fd02ea4c82cc01a6bc00e41589540106043ad0005408050d5000888801a0815907000b2c80720800265c18a708022080033530210c80921003180060080243d01dd58801c0bee9000503b6590001808061c9007f008066085c54023468cfec0054080585d000dc480a2028120001008a0c0002a080155f003edc8042,
  0x8057d100ebf48436678810020c0a28a1b000008800a08023a7004eb4803808df59b000014800408006f1ab71dc802c0840f450000bc80220809ebf000cf08008080004906a400800a0af08c00200803b89061694805248bbf8001a099a34003c435cc4003a080508300bfe8803c08002d7080059f00ad11000201a6e4009a21a4e800a8178728007e0be6bc00020800f07002878800a080202701532480848d629400261cd680000c2e01d80012086e37100008c801e05b798000407d400009e08054fd00275c801610000896506b88024b1a53003720801609014fc480560d52c00022080069d05c4fc8012023c58008608067e501e674801e0c23500024080075502f19880dc0264300008028700026808010a505823081a03d4230008a094cac00b489723c00220326d0000c08015050036788012253f2c005a087a51b0000c0805a,
  0x9d44040016a37eb000300801ae30c3150812608403c004208001253b71e0801408056ad000d78800c08016c3000be080460810271003f84810423bacc000a03ff4800fc0823c5f0000c0848e0802ea5001b5c8066080018d1cb088805e8fff7c00f80405040006080016f117da080400801f4b14aae0801a0811a91000db480220279d80008080411100647880285a25f80054080006103b760809c080512300052880081319a8000608000c1033334800636a240001c41ad68007404b6a0001e4f58d4018a2a60f0007a08009a915caac80120814f39000148801808084f1000ab880580c8d480080b1c2a8003604939c002822cd34000c08095ad0008dc805a077fd0003808005c9044de080943f1ed800fe080018d013f94802e0247e000ba080011500ebbc80ba080276b02a0a88014789290002808005030043808068a5f3b0017a,
  0x800d0339e1a8800e08013ed3c0aac80be5766c000184d99700006358104005a168bd0001a08043070364ac801208012970037b8802401c15000220805c0f00cb4c80960861c00020080006d3d9a00805a17852c00363bb120000603fe6c001c05898c002c63dafc001002eb8400060811015000828806807f02800108d6c48003008049730004f8808460ce40003605de6400de08000651dcce88242080032901fec480c403669c00c608003730a68008132080398b021ef482a803df64002e8e5e70001a2491f4003c0806409022ed48028ab7c1400080812413000b148054080028300a8dc8070080076188950c80920803b1100e3a8800c0809df100976080120809feb000974805a0800151022538805808017f30398b880985753c8003c080047f45803080167d90ac003808339f1000314809608016bd00a378800c08c794b000050808a,
  0x889bec001e080973300b560804c0d92a8027c033690002408057050035e88002324a6c0042122c00003c8214f8005408000ef036be082b002c88001ee0806155001ccc8018039d0c000a080309101cc208060a35360007e05c36400120800035080005313ba8100920813faf00041c80060d2370001c9a7f28005a0814c75000684800e0ae69ab000008800602aa04001e080058fa99f0080b455461800420807a570013f48028080f2b90003cc802c0800a850015bc804c080043f080048b0056ad018c15a734026c080649300689c801c08096e500dfec80180803c2901905c801a080563f0002d8800c0813d93000190801218985c001608015431b84608030080906d00678080380c889000a8080069d024640803a038964002a083f28f0000488002080037700b3d480360a6df8004008035bd002ad880ec08001e700847083220810489001be480f2182ee803fa1f101c001e,
  0x69fcc00740f274c00ea0803095001970842a08018b309d65c800c7c6dc4003208032090004c08058080021d0ce8b0805cc4e2c8001c08108950001e0802a08222a700026480061de2c0002a08011a7009a7480860800a8b73fae0812004216000ba08108d90018ac80520af57800e60800d1f0019dc817a149ca80006086bfcf00005c80100e48f400120800515003378803208004d5004e94803689dcc800b20800c5f448af48012082fa9d0000608018219ff0003c025578007a0be12cf000004829e08000df50fbf8805408029e9012120834a173a7c000c98d1b4006008016090434bc806a906ba0001208000c712678c801a083093700041880280821ca7000468804257e2bc006cc6bc940038084d8990001b48018080098f009bfc801008112a500039c804a0801e01001bb880e80800a6100274880442cab30008e080102127af2c806008090af002a6c805a24bee00002,
  0x8045ef0123e880280801bf7001ea8805608004b1054d9c802206a7b8006004f1580024ce09a00066a167cc0020080052917faa4802205c970003808183bb00092080543ef7f80150080189d009ab8811e0800a81024edc8036080c895006cf080ea081bee7000084804808c847700003c80800800b65070e1c809c08014cb086fbc82940806c8f001934804c0272f400a803a1dc005a0d9110007e08340c006e02b92800120800fd90130fc800c020c6c005e978e400048080007f080038f031a1100140801e2f055708803042f5f8000608002f53a3ba4801c080095f0350c4814a0840f0300057083da98668400100819bb900027c802618c430006c08028610e5e9880a208015c509e014824a080181d2a3d80811008024b5002120800a080ceb7001644800c7d07fc0056080d080006045a94001208b1a800280800347020ef880480a41480060081627d0009d88036,
  0x80260b0afbb48018100006b280df4801e20ba1000b603220400cc58d33c001602d1e00030081021300048080240967c80054080016700ed90801a080028d2e0ffc815408ac99100002481760654e800d6080012505288480500e042c001001f50c006808cd1d500007c805201dc5802660801021001d3c810e1a5700004c0805903026928803605a2dc001e0802303007ec0803cd07628001a5ba26c00ba0806421006220800a08008c35de18480660c90c00002080289f0006c480b27a4f780062085904d00017c806c2497cc002408001fd02fc5c8004080634f00237c80385ba3b400220800b5d9b2de8800c1874a000300324c0006868219002440f6a9800d4087bcef000040820408001f301c048814e1badc4018c08171530005dc80440cf0d4008e080074f0871e080980808ce9001670800608006cd0f3734800a0803b71014d308014,
  0x255df80078094b780002050a1c001208e10001b008001510d04e0c00409e322100001882300800e5d033e3881e408002090768f0800808014331562608046215e44003c084155d00003c80540800805073fd4804201d3d000cc080655300352880c6080285d00e4cc82cc01a984002a10000e91f432080220804b0700069c8008626fa4003045e584001608018df16c2c0800c081c4bf0000d88008039fe800307b9698003a3043ec009219b52000040800199048108803802df38003614edb401360800f0d05565080360807f5b000fe4811608039950012e883ac08000d308004d50385e1003c2f4d380012080038b004e9c80240800b1b0288b480440806b7500023c803c0920b4010e04e76002c8c442500018080130702cca080140800071073268802806364800140da080003438e8480030080547103106880020805c0501dc54800c74e3040010,
  0x26674003008760f900007481901ac2a402e408002d7053434848c04e72400161f80c00008080005316a1d0805208817c00083091cc001608013431870b08038c3406000960317cc003c0800313007f6c801c083f3af00024c8006520128008a43c38c0008080403f000adc8016080166904d5c88096080f8ff0002dc802a0801e8f191e688032985fcc000a0801b7f015c308038080f48b000140809a9bd7a400360800065b99760801808164ed000bd080420805a95002694802008001f300a6cc806408001cd016a1c85b805109c001e0a3fc8002c158ea000220809d01002574800808286f10006048046080006d08000c163768100200eb04000968e71f400060823251000068802222ce240060a4001c0020080015b01142c82aa465f300006887274003803a03c00400ab53400022ac3d000123c6c44003c080069d030ca4805e,
  0x672f000014080029301a608801608049e700332480c0081a173001d1c805412f9cc00d22b2c60008608034e1000674806c080801d0120d48030080a0390011fc80b8afa96400060800209111060800210848400f009d88c007c0e340c00240832a8300012c804e080013d118b60800e080154100f82c80a60818a430001088258080074fa6eb28800208016af00107c80703412a4000c02b37400141d044c005408082d500239c801808042830009a4806408623570000548012a6ffe0004833a71000600828b0d00009081aa0800649003d8c830c325dc401aa080065b1c8f90800e0966ec001e69909800181e981800185f9c48005a081d3510008e48012080139f00334080160808f690019bc8038083825b00016480041fe60c0012080c6a1002d78808c0e34e00096031ccc001803c50c001207d9e000580800c89005910801814cb80001a,
  0xb8a08001008005b31f6518800c07ab200002081723d001244800a080b2c70001c8807e0802629010e8480320817acd000d18804208001b7b9059c802208004b1dd1a208164b3c998022e1d8a3c003a0801091010158804e080085309828c800e534f1000be08003290252e480ec43e2bc0324c8a874001e062d08000608013571ba7a4806a5d8868007408086630068b0807808002f50800301010b8100ca0800cb50087e4804e039210001808000d3506be0801e4f116c0024080059f013d1c800e11cc80002e0ed60c000e02c1e8008a65899c002808a2ad900006c801e0806409015bb8806608020b9007cd4831203acc8005408362d5000210802c081a42b000aa8802e0800b930571148068711fac00609c5a1c003a080252700079880b0080dcb5006f8881f80816f9300012882320ee70400560872e470001188036082c0270004dc805404844c0048114694000a,
  0x30a9c00c4219e1c002a080062396c300802c557a8800240b392000360eea3c0064a98d44002c0800ae7af3d2482860879fc1000198808a02ebcc00140802263016334800c0801feb0053248028cfebec0026,
]

theorem S0 : RSFrame.seg 52999809000000 52999809997682 0x410400000110500114000114100000414410014410104104041040110015051015504451514454055455515545455554551154515510515514554551554514511555555514155555555155555515545555555554414555145515411515455455555554554555154555555555511514515554515155555554554555511115515551551555514555555515555515555555555555555515555554454555551514415555555555454515454555551555515555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999808991808 0x0 D0 8148 = true := by decide +kernel

theorem F : RSFrame.finOK 52999809000000 52999810000000 52999809997682 0x410400000110500114000114100000414410014410104104041040110015051015504451514454055455515545455554551154515510515514554551554514511555555514155555555155555515545555555554414555145515411515455455555554554555154555555555511514515554515155555554554555511115515551551555514555555515555515555555555555555515555554454555551514415555555555454515454555551555515555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999809 * 1000000 ≤ n → n < 52999810 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999809000000 52999808991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999809 <= b) (hhi : b < 52999810) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999809 52999810 RSData.cov b hb hlo hhi
