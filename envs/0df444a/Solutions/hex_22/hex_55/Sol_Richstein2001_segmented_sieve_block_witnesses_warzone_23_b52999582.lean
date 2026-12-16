-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999582
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:23:39.828274+00:00
-- url     : https://prove2.me/submissions/5245a510-062b-4b59-871c-591cf60b0a7a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999582. Every even n in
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
  0x3e3c0003c3efc980010095ee4900001880440406600078048c70004c13159800060801e6d00654c804e08012bf00c4b0803808000fb08001c9187001001608035dd000d5c80360804327004188801208002bd014fac805a5a4f50002a02ed3402ba082cef900024883fc08008830d67308034080071f01a6e880300803bcb00121880242a4bc0002008010c1002f808064080079d04cd8880780801091120a98801e080033d04f0ec802a0816fc9000738801408009eb040130802e0800083da83a48020715bec00466858a8000c08004d500fbd08044080085f00426880646f798000440803f59048868805ad9d714002a8fd13000040842529000048802410000614bd3e0804a02ad4c00640800c891291bc803808018130035fc80400805fbd010584803808c055f00008c805808011a5004bfc80020805dd7001310807808000493839c0800408013693ce02880060807e7d0008ac803e023e300028335ca01634,
  0x8000ef0b5ab88122080ab0700170c80b402f1ac011a18e84802a6080008b36e53480cab005c8008c72401000420caf040022a71dc8000601d3ac007808eb51700006c800c04a484003e0800b5700beb8800a08005c904e6e480240800fd900660c80180800ffd02b9a4805c0800151088ea480f477058c00ea080358d01138881be443944017804a5bc015811ac1c005eaa3be00020082c9590001a080d203700400041bcabc000202c6500012083dd8900064c800405c2a400800fffdc00220801b231ee400801808004630a911080c008146b70000f080c65af1d4000e0800a9f003748808e0800347018d5c81dc0801e2b02bb7481ae081a5610007f8804e080cf7d0002ac802c08533ad000274829e03f468002608003b395419c8036340cd00010080004f080011b2ee2d1001284eb5c004208026cb00088880380800c77001fb880ae08025d90ff6bc819e,
  0xe553000800817879001a90803a08011f50350dc801a833a08001008001910a7238808a05b3140020080028d032d5c803a3f20400024080607301a448801e0ad4fc001a080f751000848805a08007db0bed5c80943d1ebc002a0800335250d28800208000c50271f480e2080009d069510807808027190352e080240800e952ae2c880260c1424001c08000b3080013d03bfc5005a08005cb00816080263dc94c0004080235900144c80a208009a30b22188042085875d0000b480660807de9000c78807a14ad1c01fe08005ab013b0880d002b1b8003808001bb25dfa880820802fe7005f4c802a081bdc10005a080080218f0005208537e900021c801e0800cbb2bda90804e6a9c5c0068081510f00073480520802cdb00d560801287e8140102085923300007880440826617000250806408002331596d880a20a8444019a080010f01b8f080844d4878007e08016f9001c0480b8033bf4003801d1940052,
  0x6d8bac008a0800455049ab880560800c772bb8d4801217916804c2086168100017c8040031fbc003608000532297b88138634ea8008408d5a000020806d2501126c800a4b4728004216092c000e1f53e800040800e6b2e74608084080014b3eb368800e0806317011524807201cc88000c08008ef068b00801818d430003a0800805002afc81b002e25402580618cc001208042d30050b880380800af10016188006080259f002324802e081cc030002d0800244f18c004805b8a4001c080160f0036cc8372080166d047b20818c0a8f4800cc080bb690001b080140800cf70028488006cb4a9400460802b3301b21080140800ad90e4ea88018063878003a197f6400300800551002ea48008081afcf0000c48004493a640014080a1fb00389c8024082da090005548018b1e7a400602b1cfc00540800fa100124c870806347c007e0800655367dc88004,
  0x80136901917c80180223ec000ea2a478000c9ba1400048087097f0000d080060e6aac01440804c1b002ac480609b7efc008208108af0049388020098648005408005a72fee1080400800139080018d049411002a97f194006e2fc740009408007c38e61e8802a080036d059e5c804e08049d3022d288042037434009603a698003837a9d8018008fff801c608051df0011c4800608003590447308042081fdf3000ce480140800b3f002bfc80a20806cb3018080805a08028030b3cec806a080232f0065e880180202f8001a05dcf4011a0805117007760850405dc0800240800503840c1080160800067035dfc802a1ba3b000720a1514000c08002f5aebeec80020801700024211af80022081f9db000e3480320800e2f0063208016080134f05e28480300802753002f048008082c053000b2c801608340b5000108807808088ed00d0f8803c0803161016d70822408021f500606880be,
  0xb1018003003127800140b8250001e0800bcb00d58c8046080095f0124c8808cc3dbd0002801fec00006080486d0007a4805a08000e52fa480804208014cb060abc801e1800007a5c3c0c01208139130038348044080179520e2ac803a7660e0001a02212c000a08002810d6458803219966c006a080057700aaa080120734ac005406fe0400020804a87004850802208004c100ab24807808057b501cbe480f601b27001aa082cc510000b48044d774fc00465430180002080062b004fc4805208013c3050d60804e54ff240086dbb5d8027444f4f000420800a61006fe482dc093485500003c8008080057700ea5c802806a83c007408e116700001c80060801e7108980080ac01e5880008080d577000758800c080016700a58080340800f7f005e08800e025edc002a04d648000c0807577001210800602a00400b4081ca2100016c810e08143c9000200826e,
  0x14b8300002083bbbb0001f4807608331150001208050916c000004365238008009349470000288030081c7330019a883a853eec803300b50b80384081d9330006e0801e23be14001c4f689c004888ad9c0012080041b160f38803208003b309d8348004080577d00e0dc804e10000259c0270802a080e095000174804e0c6fc0001408330a70000c880180722d8000a12d044008a08024d70510c0803002e860004e286044000e327fe800281e1f38003e084feaf00020c81bc08008dd0076e4887c080337300053c800a14980800080808861002f98800c0812f490005f080280804bbf0067208044081352b000a4880067c430c00120813391000728802e080933d0002f480540801849008c1c801e43fde8001e0801625001344800620ef20001408005ad0056f8802e16a0c4001a0801b910198e880460832be70005dc803608001193567f0801205f454002a,
  0x77c124007e0800655003420802a080106900b8ec85042d7f5c00240801115233a84808a08108ad00067880540db6c0003c032f580026080ae13000cbc8064080d55f001be480020849df50003d0807e3e091400600805f6300119c805a0801b25058940801c01de0800201ecd5801a8080028707192880842b9710013e604734000208000fb00e650802a080161b1f8cdc806c084b7730003d480124ee1a000c0023d20000a08017b90281048048080041b442d0480440bfe3c007214fd50014427252804fc08005cf005130809608005990bf58c80620401e00048080041b010ed0801c080062f0b73788012080472f001b6c806c0cd6d40020079144001c0614340042452ee000442ee3c8003008012df0097b8800c08b9af7000020804e080026903aa84800470962c001e1ae680010a1278ac00900ce0ec000407206c005a,
  0x13e05c0040083559900006c801a39aa80006c084db8100005880167c9b2400080a828400b8097defb00000c80ba0800cc721415881b80302080142080048105c6ac8474084864003203a138004802ac08002a066bcc005408006fd0020b4800a02cc28004a0229c4006c080cd630014b480a80b44840022075f78004208005d19d446c80141273b4000c0e6fb40046198048000c0b8140001e08022f7034ca4802a083cc4d000090825402e0b801420801253002394812e080dcdf00767880cc0800c61010cd080d87df860000a03687c003c09a65c001e080026500be9880360800313005ebc805c2a6f5c007808007f759ed2c81d80801459008ea4801a0a80e0000408be18001a0f3974005202f94000260ac204008e035c28002c08044fb00ff80800a080512502b53c80924fc1f80016,
  0x93dd40006690138000e8cd97c0048081b4750002bc80a8080a247001714800c5a913c001e04dff800820805b79015f5480020dd5d0008208036b901401c80661b36c00134090cb890000388330053c08024408021d70aa9d080500e6630000a187b3c000208004cf02ef1880484c8cc8002e05081400c02cc52c009001b66c0074080016701421c800a05bb3000485fdae0002010cd20006c2029280052080edf500147c8024b343540026080b6a5007e70800415fe5800d42cb6600036081011100130480100c587401dc072c2c05083dac940084080a46900038480f208007eb101aa080240b2e2800340800b3f068d30800c09124bd00004880b66efdf4006c08014cb01292c801c080341b00b964804a2ada48003abc6cc400080800a9f18680c80d63ea2b800680812ca30015e8802a,
  0x8af550008e080079f1e1d4c80683e5b4c00360800347dca5a882ca0828fd300007c84bcc64234003001b17c00100980a5d00000c804a1ace28001003ae480036096046900000c80300801b2f0f5a3c801208003fb0733f8800c08567d10002d0804405d3c8001608000a70219e4802c0800d87052ebc80580873dd500009c80969ac698014608e08400100cfeac00080802dc700c5d4801e0d6bb0004208e0ca700004c80160803f5903e1c08050a90060003a0f621c005c08e912f0000148034082afaf0000e4844a0801c7300bbf88318093b88d00001880260a0b04900001480280804bd900fe4c804a0266f8003a08028db001ecc808c0222bc003008003ad03a82c803c0990f21000014803c7fe004014e68dd2000420807705004d1c80200801ff30888a4800a080210d000c78800227010c001c08010af001794807403344c0054022ff4006c08005653534648058,
  0x1119d400340800779015054805403b1fc004408005d51cac2c800c80128c00580d407c002039a40c00106814ec00500b31640034572bbc003c7e34a400f0080c2bd000414803e08000c7036700804c535458000c04e2d0005051c1f0004808bb0eb000020801c520638003c4fa430001204a2a400120817065000d6880780800acf077a1880480800de5302f2880360dceb4001a0804e1d00188880280800107177e8880441924d000220808eb1004d0482f60800139032f0082ec0802849001698803c08005d5002f7081b008007f713d0d0810808231c50000c0805419f3f8005608020e31023dc8018dbc32c00100800833041784803269f508000a0803ba50018cc800830b78c003408019b500267c806e0301d000b23024b40084088930b0001448008080659300047c8042099670003c067898007c25caa00038,
  0x1f4a84001a082ba770000a08004080007108001850384490018c038b8001408000e9072a408024081395d000838804e02aca4015c0810fa30028648034089a40b0000fc8014021adc001608000b503bc28803c081e71f000210804201c32c001406985c00dc0800035080028317d055000208007737368f88016085579b00018c80120800337062f28809601cca40588080002f06cf54808c116144003c0806553000394800c08013930110bc810c02e164016a0885765000028800c08025cf0019d0802e0800c891c60d4803808006cd0c260c806c081e5210003648010080277302cd0c80662d744000628857e4005e081f4dd00174080780800071080041b0ba151001e1c2a5c00140476b4000c028e5c009408001bb92fa248008132554001e0800c83002c6080520800aed27b6ac80d885536c01c813ce540080080044500682c842c074324021c08004692a10ac803a080051b9a83a8806008010693527e8800e,
  0x801aa70351f480a6030918001a04cda40046080dbaf006828800e080244107a8f4800603ff80001c5e129800440801475020440800ca7bb28034813ea28066008108050007d88028080015b01513880360801bd91bf8c48074b6f584001808068ff000484801608003e500fe8880322063a40016080e045000af8800601eef400020478d800220805179019bfc801a1f1e400030080025f0161e0800a249fe40006080060d15cb408054080024103a0f8800208007e10bfb1c801802fec40004080134f01deec80180c7adc00d20803b450098888210080024b344fb8803602b2e4001408023f3080e3c801e0805a9d00032880420800fa7008944801c080142108d51c801a080215b000c38803a08006bb00c924801a086ec0900008080160a53fc0012085cc8f0000308038081c6a3001c408718341f700134080041b2796b8800c08001b7998ef0801e0801b830652fc80160800cb3018fa8802a,
  0x8008159394e08044b3d818007e022724002a080328d000578811808000350800059072a3900985c8f4800100808ce30011b8800e080033d0289cc805221709800746e6ea003420b31d4012008006fb02f7a4803a0804df90273a8815e08005ab36a4fc804001d82c0036080066552cc80801e080253d0165548014078724004c080183500ef6480067474f800320807bc700175c820a0800293d69900805201e15c011c045c7400600801f4b000c4c806a080c25d000870801408000fbbdf4e8800c18ea50002e08285f7000084803208045af0011b0804c0806fbf01ea08801e1cdb2c0030180edc00560820c0900031080280805dc7004e608024080004704258880a8080ae8b000678847c0820c63000b90839a080f9a900033c800629bbf0003e0594d4003a42102000061dada4005001a4ec00604f45ac000a080335b03a3e080960201fc001e082af410005288002,
  0x24590000421f948001844c47800200801843008f48801e0800c77020c9c80400801a7b009abc801e080202900cd808038080098515fa90800c08007270036f88102080102109f164803c080eadf00080c820a0a0fd800b20800aab09da94810408004fd00eefc824cd2eb0c003408010f100a884803e080028d08002f902068100100884443000120805a08044290029c48020080eedf0010f4803002c64400040802d7100312c80ce0803e110009c88028020ce800328448dc00220849a5100009080a808255950001e080360814ea5002484804a08002bd027b60800c0a31d8005a08002ab2c225c82b056529c00f20800c070016d080eea1826c001a233f00007e080009d08000a3042695000c080033507657c8006080975d000d60804c04ea38002408003b92c0100804e02e584005a0231f000f62476bc0222223080000c6459780024047e2000380800cfb23c15080221bc5640006,
  0x1712c0001808002dd3aacb0804608000ef080038b032395011408650bf00008480c8086cfc00e208036ad003c48813e080273500d8fc80620d8bf8003c080001f08000f13b8671001e0800419007814803aab7e6000e62b001c013208591c50000d081840806c670204a880b408000d301638082c408015c500142880200a2bbad000008809c08001a31004808016081c35b001a04806808026b3016cb4804c10001332ec2b4803c0328d4000206be10000a0800a8b9939cc8032535fd801900920e800620803d7b00c10c801206677000068294bc00180ff56c02981d8674016e0800b2353131880026c84dc00345e1e2c005c08308710002a4803608086e900294881f025030800300801f9d00394880081084e800223e606401bc0800dc70b940c80324be648011e0800bb900410480080b2ccc004c0802b9703572480141269a400cc082049100077c807608014b709ed188014,
  0x274a400080f2c9c00120801b3700b060800a08002c500753c8156023fa005360d81c401ae0801c3d022068801a081423d003674800a1fec30000e52a3fc003c1709a4002226ad38002c8f15e000160801d7b008f04801a1354c00018cdc1f000040c7ea800424aeb54004a0800f250953b0802a0802e370009c4800a080025f0ad59880860802a130037ac80820820b690002b8819431ed3000fc0802965007828800a08120d70033cc802022e964001008080030020348042bf886000360800aed0041c4800c0800a9f001a7c800e141bc0000a01b7140044080738100d54c804c083323300050480a40815eef0000bc8406080c97d0054a880660800241507114813208041cb000618807a0acf64003a08000c7052da08054020718003804d2d8002a0804f85005b1c804c39714c0014a7b6f40022065fd0001a0801241103b74801e,
  0x7ba87801f40c06a0001008000df080058101cd410086082084300115480e2080009508002770a61d10048080179502d1208008080035b005d7081480672c0001e1ac52c001e0801c45000828800e08003e50c62ec808a148408000a08002ef08009a30053ad001e1fdbc80018292d880014082c3dd0000d0806a08012fd02b1c480620318c8001016eb88008c72fbe000640801a2f11a3d880c2046e1c0054080928d00f55480d20800a7b4d00388184d7fa00022a451cfc0360184b2c0108081518d001a8c80e830173400300e708400305e0e84003208000df08001191b159900120879a4000c0807781000a64800408b71c0018084c4330002f4815e0802089007118800a4b18fc0020080219503997c801e0806b570033b88004082c531000060802607912c00d203a15000340804dcf0004688044078ec000100800841607da080f0511140000c0800b03076098802a,
  0x8115e70002bc83b40270ac007e823af000a00643500072080082104794c8056087578500002080126474ec00640da1e4010a1546a000e819d61000a4080067f007798805408125ad002360805208007e103fad480f02e3e0c001e01a5e0004e093eb2f00000c800608062d70005b88042080143b006aa4804802d90c001a08041ef019e508004080139f000c1880301361b800d228e72c00f2080063d9817c083be08021c70009248066b5d38800620807591002fe48048080075102594c801008003cb022e2480060a75680026b97b8c00b408003d10800581009a5500a6296dd800200801f01175f48801608205af000b34801208000c106c138805404a7c000120721a400260800f310c84b0801e083412700015480400800bdd03fabc800808024b5003dc4800c065444002808004c1006d4480ce0837ce1000500814a09091b9000014803a0806f1701d7a8841008001bb0839988088,
  0x1b8afc00500805c2901150c819208005a703cbe0828c430e48000808003290800337008b890016d1835c000c04c0740042080e275005550806c080011505eab88428080c313000bd8803a080c17b000474801208096cb005a308078080026500edc0801408050770039e88054081087d001f30803a8de8d4002a080017f5074988032080455303313c808410237400a6080046975c8d0802a0289bc0026110990003c080086900cf58804ec04dd40048080771b002594809a0803ca7000588826c080cbd7003320800a0edb64008008001df0dbc1480304d9fa400de743450042a01c19400780800059032d6c80200ef0240046041820002a08023c5011a9c805c044654004008287e10000e480363820f80002080a111000164800605fd98001c08000a701a0a0801eaf4cac007a080b069003610800408038b70005e8806e03388c006a08002a56d8198802a080266f04a0048008,
  0x135c400004179868000604ade4002006a934001208a845500002880760813919000bdc804a08001b7b73c6880a8c546080028192288003e05b13c01e60b58e001e40802239044b08804808069b501a5c8800e0811ce300049480480801163003ee480282f0c4c00200800337032af4801002a4740018489174001208054b300598880300802f0500a818802a08039250016bc80143c8bc4004008026590db8c4801e084bc5b00024080140da7980078023ae800be0800445d4477483623cc328004608008ef763eb4808a0805b1f0004c880e002b7f80238080156700205880c8951f2802346745a000180b011000042b79e8001e01aa0c0044080832100544c80160806c8f002ce88014080040701d450807602dce4000e0800529012a8880180804e19000bf8805e0807d6300048c8038080e3270011ec800a0804bdf001b18800e080ddab00377c804c,
  0xc98c4000a20804c610168cc8014b5b8d400240802bcd006344801e33a930000608004c1005da4807808020fb000a9c80ee0800ec322cb488030a7b188001211d15c003208006790e4350800a080027700a1c4803804feec00823b23f80008038848001623a68400366c2ee00114080049d068b6881220cf52c00c4245e1400d41020f4035a08021c10055f0826a031fcc001e082239f00008080c41d1828000826ac68003003ef08000a472aac004a080120d0066e080401f9ce0005a2d74ac00360800f25002040809208002c502053481a808005cf00d2fc802608006d9040d80801c08059e9022c08800608003f101167c8036080010131fe30805419f098014c02ab9000c4080014b08002ef00dea902a65808fc00a4081456f0008bc801608065a1000a0880261ff634008a1a19b8011801ef78014c0998f050000208030,
  0x8005e7080e8080cc04e76800ec01d6f000fa17703c004a08000e3039bc881840803cdf022f8080f00817e33001b6080bc080152b1e462880b808136ab0002b880ea9bceec000c0802dd30b2b9c807a3a2c88004e0223e4003601c270009608005bf002a34802e0803a1f063678802008007ed499958817808005add2dd8880d408071f5007f3080043e1348006201a114001c080611b0083f4802008026690195ac802a0a01c8015408022bd024e7082de080e53f005b34801653761800680b4e7cd000008812c8d0160001c8305c8004e0806ca10030848086323540000a02597400180801d5d000dbc804a022f58001e0836c670001ac809c1e9ba401780804f07002f7c80180800bf50146ac803e08016db002be880ca09a038900000c8104084f9e700004c808a086eea90001b8801c32ecb0000c08581800b6080010d01a2948118080048b01134c8440080172300463c80be,
  0x8044bf0006988004110c4001aa03e5a4063008046c9005ed4800e08009075372b0803a39e874001e5a6540005ab52534011c0800853025124805a080040f4f9720807609d8cc001408002c515317c80060800233007100801008005ab021720803c5dee98001a1ccfb4003a1bc6c0000208025e10576348034080161b05ee3c802608047c3016558808426140000242c324800420208fc000a056ee0000e080061f494ad480a604b04802a60886a3b00014480c8097ef400b2080eaad00043885a82115e8002e087c525000024801e0801003008a90802c0b007800040800209080037700def1008c080166f00752880100801d35005da880540800aa9019710801408016d300b1e88006164e0c00060800fa70047f0803608216230015c4800c080023b025454809074cc54001e06fb50012c637348003a080082904a82c80600800119080014b258ef5012808018b3001ce4806a,
  0x800ed5002acc80320816ebf000328804c07edb0003c08007ed3d06088012081a1d100041480a2061e90011060b6f00462087865b00002c800ad2e23800260801f0d0187dc80640802be70038c4801e05c6b8004808aacbd00001880861239ac0072080cc43001e6880580c36180044080445101ea10805e0815d73000dec801a14f680002e0803263000ccc80382fe8c4001e080059500ce68802802f5f800b408000e306324080e60908ccd0000148034080015d1884b4801e2f7ff000380800b291161e0816008090af00ae60817c0807dfb000c58853e080127d016a4c801a0a87633000008802818a878001a08036f7056ce4801e10fb38007e120fd4000408006ad03b274804e08c808003e0800683002234801e6f8720004007e2a0002c08aa20100008880526265d4007208000350a680080900800161080025f05e6e1006c0802e0702dca8800208218ed00014c805a08002ef0591108084,
  0x7fec9800460800655009d44803c1cae44004a0801f75012fa080065627140066080058f00963880c00801dd700419881849c498002300800257006160800c0b5f5800b2080006709a5b4802008005290039a4802e0801b7f002e6880180800be100130880500809b3500284880d21c25240082081ea0100015081ee085918f00005c811208302b1000330805c09a8c800409af068005a08b8fc000c05c724003e01e79000e20803e65001fbc803c08022ed00234c80020513b000460800cb93700148002080013d025fc080945132b800b40801a2d04803080900804a5700e49080080801f91000f80840e049bec014808004ff00bebc802c0340c400280803b59000fcc802a08005f306cdf8800608a624001201af28002044162800480807091000418810208594f10001cc803c0800481291ae4800c08926400a8022b14023e0812f7900088880140957f6f0000108082,
  0x219f0001808012970011a080840800aab01669880140800329074bd0800a66e0040062080099b001d988082027bf4002a0800065c6ffc0c03008007270059a0800208006f1003d54801608019a90010b0803c08000f101b4388012559fec007837080c00a46d85ec02cea30ec002a60801da703d2fc801402e9b4003c2c1a64007006a8cc001a082c76b000c40801e0be7455000004800a051b10006808007510a75a080fc021ff8003a0800fa101041c80420800e8f0b98b081400633b000280ee560000c0806295000438801e080013389b2b480143795ec010c0803235006c3c8096043fe000187821f0012e4cfb34002e01e618008009dbde900000880480c3938008a05c0d402220801871008090821a0940b6100000c80320800b510f8c08801626a9b40024080007f08001cd04af4d0018c98db4001e1d7558002c08019490c9e808084,
  0x6006d800181911d800f2372d7c004608c6bbd000018801e08005db5170a4800e1ad250000a5fcd0c000e05b7000042126ab400420b9e7800405d27780014082cc8d0002b080540809b1700b2d8802802146800480805189000ee8812208180170005fc80cc65f7bc0172082bb9100031880a408001d301d8c080c608000d318cff480fc09d016700001c800a13c0f804c26c1e0c002a57fed0000808003e502d8c08034173f88000ca9734000360acb1cf00000c807808022b70142a4803808001190130dc8018296a7c0160b8d274003202c560002212891c00360833bb30003f0803608001a500ff8480200805c77010ab48060080024b06e294801e080006708001150b54c900342057a0003808006bb040d908186421474014408026d50061548366081cd0006cac6d6800820349a40030dddb1c003c0800107019d048006,
  0xde099400780815edd0003dc804e02d250001077f6d0005008017cb003b908022080651100e5bc802a08009f5002868805691a99c003447418c001e080006d0351a880420213e401105de0e4013885ab34008422065400b2081316f0014b88020073da8009618fe3c0148080026900e1848030022d1c004e084262f00039080180ae3c0005015d5a00094041f280200dbc9980102a3387400460800f0700bec880b41509000032080642700049c821a82360801d008020b90116188006080298f05009c80100807d8f000dec802c7f97a4002e08014990afcc8827c07ef90000268a47c0010080043f0054fc801aa88ff8001c08010a5002fa080140808843014048804207facc000608000e901ac38801c0805fb3011d30804e080064d5ee4bc81020b8b9004aa9a36ec018e0800fb3000e608012080014b00b9ec800a,
  0x7691b80014025ab000902c98d0005208076f1010d7c800e1fd7b00034080002508007cd06baa9000e0800241c769cc80ea0804ec10004a8855e2a3f7c01980800a4987fe9c800a0828dad000078802c0800dbd01ac80809008058ff000d60800a080169300d4ac805a0d7f8800421f8ad400060800a6f0035e8802605fe940046080307102fbb0805608050e300230c8028266d0c006c043b5400200836b470000f4801c54fe9400020801e01000fe08046b7f27c00144c9a24000a796e7800e4080078b84eeb0800601a75400420800737a97ac0801205991c00080826b1900033480460803aa9012c00801e080003508002870be3d5000c0b6f7c005a08072cd008178806e0807b550005cc8070079434008ab99bf80006080035999ba0c807268407800c00815aa50024d883b608039250419e480a6080010d2eef0080bc08012b9000e48800a08000b308001010b4f0d00ea914be00002,
  0x3ad84002208005510aa268802a080c4570044dc8092089bb790000a08016048b64001207e630004809ea00003e86a04400f4080220902028c800e08006df292780806a05ef44004a86bf58003c1a36e0003a029e8c0090240f3c00140414ac0010080013d08007d3011a6d001e08001af17fd18803608012bf00197480248fc244006605d2b800560800c9d0016fc800c7343e4001208001a396c860800a3cb274001ad517a8007c0815e39000360801e080022d89361c80420800745003120800808007bb08135083588dc1e00200025760009a0265ec009608003710daa0083260803acd03d93c80300f65b4000a0805b79000cc080242719c8007208130c00320702d00064080d16b000228800608003b3603cfc8044080017501e98c8046080d397000a08807ac72c440094080007f14b0d4802008021dd01d56c8094047ea40006,
  0x6610c001e0800e4b06dbc88018140c98008801f7e8000203227c002808001c99f374480383017e40084081b14005242c648009808000d3c4c208800408aee210000608036979734010a08466b1000260803c1380680130080026901e9788140039688019812ca780070080947b000af8801208013d9001a04803623f35800320800e573d8b448060029e3c020808009f500837c80c80800fad0216ec80129fc28000600800ce30425c080761049f401a608115630008c88036080c8f9000afc802e08011f527ce40800e080038b5c5a9c805a08003fb02c7108046064134007e080096b006408800626a2dc002abd61f8006608011630016ec8018b126f4003ea89e90000c080153d21b978804e1298b40040056e74002408002ef00585c800cc1e054004e1b486000b60b49140034045c9c035608010c10134e083a2,
  0x807663000abc80b6025d78010208092b90005d480640af3740024034e3c001e10f4880056080335b0233fc80343cd1340302081ca03000770800a069bdc002608058a900f5f080900803577003650800408000df05f478803ec7a59c002a0806bff001be880b2327c24030008fccbb000054803608007d3005868808a080018d080051701bf6d009e13a318000a080469d00086480020b9b4000162f24dc00666a4148003c046a10004219968c00200859aa90000c48006080098907a500814e9f174c001a52c4f0004008017e10048f0801e081ecc700053480bca0f4ec000c7406740028303474005a08002410607e08026080661d003a3482f2080d28b0057f0823408093d7009138800e01dc74000c25106c0058080236b001074806c074f0401220427e8009a0804f9100372c82e831cca4000e024c38000c043d900006,
  0x8002411f4f00800c080013300ca78c0b40d1680001208005cf002a1c80300262e4003c045c5c0010080c77f0001448012104040000802f350001c08004e100e2f880020806811005ce4808210000355cb4d0808008289f90002f0803681f82c00100800d13071fdc807ea915680014192a400090080b8c70035608088080597501b8708026083d77100005c800608009d90016b880460a5d25500000c802c0c81bc00063ae598000c08010210023f08094080cbdd000288801a080058104d9d480540801619000ee4804c0801867003b1c802408093b50003fc8066080003525a7008026091b4d7000014812adc43a0016401fb28036c080013920d8c08048dce850007e025d24037e653cd8003408006a350ab7080380804b0700e060803c08002cf1000188004081516d000ae080240801337002238803c080025f0203a0803c080064701d178804a0c46cc001c765a74004e130740004e,
  0x8012b50014d8806c0802e03014500803cde1b38002203b70c004a08000e3012c708186d12ef4000601e508001008157e500016880da35594c0172182be0000c0aa7a8022a0802ce3003284800a080111500ba60800632f67c0018a4c19c0036080b50d002fe8820c0812cf7002fe0806c01ac4800520800aab8bfa34801a7eb9300214080066512de78802c0822483000070803a080afcf00c02481223aa1e802ee09bd8c0006028250004c0800b4700364880189cfac800067da18c00b40a13c8f00000c801440ddc4003a6c70380066080a32b0003e4809c0d7dfc00729236d000ae07f44c00140800fa704b50c80060800a1fa6f480803008082310006a081320bb3e400880921ccf000024801208003011b6e8880747f00a00028080060708006f1002af1013805406000080800233007bd085c8876240001408012fd12b458800c,
  0xc963000140801ca300534880040e2aa0004208094b5000744814a080518f000348806808002cf00cc6880247aa0d0000c1bb76800608fa2f80034080058f25bed08012084624002c0c31dc002835f8440138050dcc0080080215b0bab84801010000ad043dac809607360800540ca200008c1ab9d800ee04257c01b80800e6b02e1e484bc6800d400280800eed0123e48024bc3d5400062df480002c08002230f5498803c5702900006080121d002c2c800a07c5f00054055608001401d140005ab51e3c001e0800fa10012508024080c1970003b88060080326b000b188126080052f0a79148004080bf7100401480182858c4000c0feea4000e08005cf0698b0809a243edc00321d2ac800a008014d5133608811a2e2a2c002c08c0fc000401ce84002a080035908003cb009d5100860940c6b00002c8036,
  0x25b90026a0801f6708d4bc800802a134000c0802e19003b5c806608116dd000cb8801008009d907636880480a6de800147e66100030265070002a2e8c44017405ffec00120800133040bb080600800305019130809007f3d0003a08002e71f33bc80680805107000c34800608012293ef26080705f01c002102b872001e017796001741b1038002a0801cb502052c80300800dff003e7c801401a36c002e080006b0ba0c08014072f980040080069d08f05882aeae38d400060800463003b90809aadc124007a08003736d6a7880180803191017468801e02291c000458cfa4007a080f2bf0004608028080014b33c390805c0801d1b000d18803c1f9360004208024c5001e1c8004080a5df007be4805c1c6eec0060c2089401c2b519680324516fb0003c02a6c8002208000b308000df08160d00061cccc8007808d424b0000188024,
  0x22f10400720871fe100003080120813747000dd4801201aad8004a08002cf0057648064101afc002608001f708354080a86c9410005a08017f500294480340800067155f7c80480800bb754a02c801e0800c9d001908802a13efe400420800871bf919080d4080f65b0001a8805203075c004208004632279a0800e06ef6c001053bf7401980832a3100039c800e0d1fc8001c0800b9b04dee0803008030d101a6408084080007104a538806808002ab028628845a0f05c401b8491a940034257c04003e08009f7003320802e1ade940050080121f085ef48006323be80030572968001608029f3001b0c801a13959800120801faf00755c82be01e2080016080ac8b00072c801e0800f313157508012032a3c00440862ae500013480705805fc006e0a89f80022080f0bb00027c804208027ef000d2080124f24a4002c023c74003408008ef0203348366,
  0x800b8d025f8c800808002e700977c800c080035b00a5c4800c08000fb08005510245e50030080161508683481181af10c0038d731bc007e1d85e800242f67a00004080064d0026b880300228780024080160f02f550808c0685480046080ea71005f7c8084411aa402e246dd00046208e6b4300003c800e07c960001e08011f5020284801c86931c00503ed82c004208045610016788108035b28012a080173300189c801409e981d00001480181ff204004e0bdc50005a032d6400280803fcd000ccc8006420c60001808111670007b080080801ead000e60803c08219bb00057880040c82200056320d5c01121ca4f0007e57966c000c08006850050f480140801c730151f4800608015910078388090080017f00f9988438080157d0ebad881320bb064034c08031a9004fa480800805623024ff4800c049c84001c08020ef033cfc805003eb84001c,
  0x58ea3001b60803bd100205c80f001f754019c240054002c01c5bc000408003c700da1c801e0800119038cd0800608030e505895c8060043d640020cb0d340006026668004c080201d09aaa080aa080010d0eb7b48058537c0c015e0801f9d00772080a80800259049bb0805e0803daf02445c800808000ad0639ec83d6b161c800da08596110000948034c6018c002641837000a883266000280800593693b1080548317f800420800d3d00c15c80262a252800b40bc53000221c7634001208026810009d880b4080152b06b3a0803608002a50384fc805608002ef009a88803a05f4cc000e080444b00081880de0866fd700009480100b3f4c001e0800649b1a26080de16134c008a0814287000c3080620800fb300aafc810e085c9e900013081ba08014b70071ac817c0800fa312014c80a8080166f00133c809a080403f010c80808008052b1007a8080b21162d401bc,
  0x800dfd02547c80200bfc4c7000004806008bcf09000034800a080058f00bd0080b639619c00301483b402ee08001af54bf68809cc933200004080063d02aca88078080b5df002178800c080027794f2f08030080316702d57080180807aed014580809e080570b016d8c80480809c650046f4812c0a4fb400a80802fc3004e5c805808030b900b64c800c080010f04dd3c802a1d47b000060800c9d8872ec802ab251b0032c08004094183e880420800f5b001d0c804608032cf00c1f8800c080003d96e970800c080139311cfe8802a1e539400120813157001080803c080052f0f9f78801405362001c0524220016209e310700000c80aa082cc150004488006055eec003a174a6800060800071080009702cb2d00189e02ec0018042e1c00387c5e9c002a08018eb000b68821c080017500afa081a40dac7801c0080023905aa68804802d4380054080045d0425a0801812a170001a90b56c0006,
  0x800d1f1c02888016081188d0003fc806e0dcb4002580814e73002d5080a20800cf7003ddc80420800dc7134fa880040800a3d0015c0803c08007610183d8801a08974bf00005c80160899559000078803c1800005ac6e30802a4ca724000607fd7000fc08219eb000258802a085fe6900006c80b40206c40228080fc6500093c80a40800f4700220c81240800b9900675c8026072170002483b618001c0809809001f5080440ffcf800821cca640324080010d04401c80380802f290015a4801c0800269080026b007ac500aa7b4be000065c0fd4002408906c00525e56d80020080013d28aa38814a0801bd70755ec8076089a43300004880241a24a0007a080004903b59c80301fce7400220ca9c8001408007ed1c14e0801c0804f63001248854808002cf080045500b9a9001e087dcfb00005c80060815fd90013f0802808193790011408006089856f0000cc80180807c1b000534800206a18000e4080a291001d688052,
  0x31818003e1cc03c004608009550ad250808404be5800bc080077900aeb0800c0821071001438804217137c0004080020b01853480320a940890000088114082b849000200800a60fa14000e0801307273790803c082999500027884d8081b5c30001f880060b50ec000608003a90047d080320807243001fe4800608003fb00c260800408003010a6c38800e56d9ec0040058e3c00142428fc001c779994001e382b6000a408690df00003882100800257027068801c1c7dc00066a82cf4001a080006d0d8bc0804c08003290337c880240829c9b0005a0804e102924016a088130006c08000c708000df018839005a01cd9c00520801f990092408212031bdc011a0817321000da8827612fa3c00521480c8000e02788c003caaad640052080194900366080360809f3b000fcc80180800e1d038a84800e02ae980100100001d080004310ea39001808034bb004de88038,
  0x8004cd0047e48028080011b00ea3c800e77eac801180800b5100c7c8800613728c0002080019908001af044f49002808013eb01d80880a2352bfc00080959a1b000014803a080319102c160805c08009a31a9668805e408dec00720814ec7000198800e04e47c005a9d8088001601a094000e090d900040080009508001f301c1710008080c4c900046080b82bd7f0017c130b3803963f496c00300800f43094d2c838e0800035157a70c0860801a3f05b3848012096a18f0000208012080155f0c6a348028987f24001805280c00a80802fab0a5264800c60087c0036080ea35000558801e0803aa90139ec808cc0166400d808009fd0029148018080079f005f44801e1b0248006a080031d017694806c039ec4003e0800a930d26b08108080a421000580823e08000fb8eef24806c082157d00029480e629ac2000a00801cb5006ae0805a08014990290048062082f40d000148827a08000670977dcc07e,
  0x8002c502915880a80800e5d0075e8811e08064f900627c80680807ba900164c800c0800e570064dc803a08035bd026220803c080da0f001b78805029d0c800b8cdd6e800f81602880508080036d004158803c08090e90007e080060685440062c8aa70012a7eee74003c1f2da400260b7938000a040e6c0042080a5a300cde0803208001a508005cf009b85001008046810012848032082664b00093880180a444ef000008803608011e70734d4801017cbd40078080a0f1001ca482a20800977010bc8803608033a100406480166e16f0004208273430001a4800c0807a930176dc8006081348003808025d90051f880f609ce3c004008002570364ec80189924840032d405d8007260bc8c00fa027000005a2dd4ac00200234ac011e080095f506310816a0390640172080032b0567d8810a0b83863000004825e080148d001af8807c1c167001c8080c22f002340800e,
  0x80db7300042081a00801a2f0046a080de6235b4001002955c001a0801981076eb080580829e0001e08295190003cc80780800ed50ed804815e0800821188c0880d80807af9000a18804c084c00700039080b01108f000160830c6100005480380802a5f005d4c830c6ecd94000a0801307013c3880181fc7e80048116a780018056fe800540801ce106ae308020044b90001c0647e8038616094c00100801a7d001194803c0339b4002a080d489000c008008c8f2d00022083960500006c80240806ceb00cb348014084dda3000064808a5003f80220080eb0700622880e60c905c001e08011a7000f2080064e0794007078c3b40188080338308f61481ce0812deb000548802e080169f009ccc800e080084101f2d0800a0801bbf01e96c80ec0cce0c003c02b08400300800b99004b74803c0389fc001608002d701f8d8801e04bbf4002a0406380008,
  0x800a85037cc88018080121f09bb08803008267e3000d98802a6519e40104034fac008408002e700d48c801c054384003008007610120fc801e080184d1835d080c00801cc9114750804e080d5670022ec80860802b69003488800a09e76c02600805e85000dc4808202d270021001b3f000120800ae704041c805654a0c0006486a8280038081fc3300011880120800bfb004a148052031ec000fc080082706d008823a8ac15c001407f69c002405494400104034c400380800fb3051a7c802a7d9e0000880800a31003ff081b2080023905820481600312e400740ae664001808000d304e84480300802735006544804e0879b97000028801c027780015008001f700756080320802b2702ad7c80300800d0f00e3a4806a0a9f0800200889fff0000288048084537f000068804c9f20a0012201a17c0046080016108001e704455100720b99040032cbe7180034,
  0x86e1850001e48432080044f10dbd0800408004551596788030074388000c0824e7b0003f0800c08006ad02deb880242915d0005a282c240030082c4a100036c801830aa94009608123cb002be08026080678500080c80a00820f4d0000b4803c08058f1024d74800c100001f08000b51acc1d003c080d43300255c801e08006110aa430800602468400680c02bc002a0804307001d2080063f12a4009a0f6a20004e01e7740024080271900ba6c802c0800a570095bc801205b400002284345c0018069a44000e08007610063d08034080107300460880121e7f5c003217a380005a01cb1c004c081a4590008948002080096bd998b0808201fa7c004e080018d0c5130837a08038c500583c825e1b6da000f608000c708003fb063c7d01b0867cc400c0053ccc00040814be7000354807a08019ed005848802208173f300014480080801dd70238e480160806c190018a880609835c80030,
  0x11e8a4004808001fd046d74803c08071cb002aa483420804fdb007b3880720bfd2c012c085aa8b0000ec800a34fcc8000c0d83c0001a08005c90034e48064080c37f002f94802a08000b306e2b080600b1a50000c0801edd0018d8806c08000bf3360c0803c081c0910000d8802a0915ed900003c803c08006f10df3a4803e0851655000080819c121d88003002ede8005a067e2400f60a65d80072080018d517e548044031484006c04cc9c012c0a72ac05040801c4b002ec4810e067b580042039afc000403234c000608fbcf3000030800e080130d372c2c801608001c9059a788122086f3df0000bc803a11cdf000300b13f00072080440b000d14803808450e300049c80160813d81000330803c09c04800140800b230074f0801008016d328bff0809c029b98001802bde8001e0801b550dafdc800c08003f500c6fc805408142db000ef4819a080061f38ec2882b2,
  0xa46e8001e0884bd7000114804e77dff0000608013910db42c8002b064e000347b490800d20b154c01f421a6e400120804e95000578803a08001c103012c801e08005110677e8801a08004b103e66c80541926a4002808014d50217d4800c7fa81400140800d3d1169e48018080268f00dbf48064053064006c19f3ec007802055c00b40800b9300cffc85ca01dcd0001a080425501cbec80040800cfb00330c8018082c3d10004448014080175d002b24800608001bb00e450800408000490800161145bd9001a13589c00120af990004208003f108405c803c08afde900005c802808117ef004ddc800e026618002802cd480114080de3b00129080740810751001688803002288800520807e410002c4806e5bd908008807cf3800c2080016700ade483fa080011913e0008008080064907571080040806f4d0146e8800ea8e504000a03bc28005608005fb01a59c806c,
  0x80001d08b890802628cbd4004e167d68016c0804d950055b0848831b5e0003c03272800660b78e4000a0ae6a8000608002c500efc48032091cd83000028800408009d900171080080800151162140800a608ab4002608005111265608012081e2f50018d4802e087ba0001a3ed5b4004011205c003c1728e4012601b5b80176085f5fd00007c80a2075e98007e026ad4001608020330f81f08066080043f0040448054818cac0024080127d1990bc800e08009fd0158488070080501b0005288008527e88000a08008a50019ec8066083f7b10000788068080787700f1888072023d4c000c081092b000154826a0804159004eb880106ff078003008034a50032e880421b753c0090372294023c04c85c022208083b9004a38800a1758cc004402e3dc0022030768002a0800a21108fcc8030080baaf001bb4802a042780003c,
  0x8006fd0045b0801e08026cb00ccec8030080822500789480782accac002a32acd00022080986f0002dc80060f384000300886237000060802a07eb94001208011e730a878808429d06000200876d29000020800c08012fd1cdd988028772f3800060219e400440800b1b0022cc8040082335f000714802a080149f0499b0827c0d4c88057c06f96001bc09460e700001880180800ceb0a9938800608001070d689c801407a77c004205f680002209795c000e08319db00022080060bd2b2d000004801606e988000e5b12940046080109d07e6c08074080011b0538b880340804283015cf0801a080249b00774480160810b8b000e10806e0384dc00b40800853035e6c80360800469025e20804008090c5004f2081801ca5e000802315e0001255941400346374dc0026057ce8003c0800443053a5080720a81fc006a31ebe801dc0805c0f000a608058,
  0x8009d90128c4801ec6e4c000201c160000180801b4f0052708100080334105d39080620800083080022d14da4d036004828401ba1665a803ec08067cd002b008004041808001275e4b4002a080015b9e898080483d7130000843582000100240c0000c08001e7080042d01a749000201c3fc000c05ff84007625566000060802d6100438c80020f0370002213c86c00440803a8700377c80604820e400d2a1d76001b4cd5468017a0500340026021b38001c0800151042480803e02e6e4000c08003df0548d4800608008230043a0804c09859800380806d80082080042704e0fc801223a270001e1cf2cc007808002570415ec801a251450009a0802ea505886c80780836bef000684827815b3b401b008984250000bc819002262c006c4230240026080b983000a1880366d84b400a2be69d8027c,
  0x800c0700c188801207381400ba08002d70762b0804c2307d800ce03f19c001608b71000b408001fd01c9c880081660e8002808015c112dba8800e5db6e4002e08011050020d080720f9c8400362155e0002001d7e000160801df9003bf4801e74761801380837a9500037880140d41a00004080141b0ce988805a08001f3023184804208003f101a8e08008d31ab000242a4c78008408006a197d74080400813ba3000240830c0800a57ceebd8818c08001cf078a5082a0088032d00003080c6c8bf2c0032080283f00a1e0809608003291bf92c8058149214001411b01c001808000c108006170348a5002a0cffe80012084fcf700019c8006ac8608004608007cf00596480560805dd300d190803009783690000108046088687f000144804208001d314ee0080380475f000040653b8008611247400600801e8f186f94806acda9580032080467900eb7c8004,
  0x9ce74800060801115045da480b0080235300349480521e5ad800064f050c0108080125f01317c80f008000fb01608c8026ccc40000700880d89000060836808010c9421e1083e20807ea7008fdc800208000c5081c6880180800f43365228800a0803b9b00354c80ea01e7b0000c3f1e4800021000840030080467b0016e4801c1e7194002408001eb0130bc80860806b95013c888004cae2a0005a06c15c0066080187f001ce0800e0455d4004c080946900fd14803811d6a4001263d5c80040bbe43800620803b81063b1480fa080009d0c08a0805c04299800060858b310000a48010080042703f7a4805402b38c003e080169f02da7880e47d26900010da067000380805c4d028a00803608a75eb00001c82440811e4b0001bc80062c1f00002a08542d7000234806008011c5003a44811a0324d802fa273144005630044800cc080148d00968081ec,
  0x1e89c00100f141c0024080008b15bf4c80900803335081fcc8006227cb8002608378a10000bc800c080fc7900389c800637f8e80012080115918549480ea106000004c0800fb50025c8801e0800c5b0013d4802aac7088000cbb3bc0001e1bef1c00420802a7308b200808c049ad80066080002b1050f4822e08003a9193f40852e0db54400400814435000fe480d20800b156cf2408018d3c530001e16d10c004e112218002c080017b0216a0801c080056500295880380215f8000a080181d076d4c80243ba78c001808024cd0092ac800222bed800043ce8e0003208011c300158c803c0800f5b00d58c809608003b31c2aa880060f17fc00162cbce0003008160000540801c990010f880380801b650060b8805a04e46c003a080018d0207c0801e080503500b13c800240b280000a080b2c30001a4802a06a458003e4f6a240022,
  0x800af10032a4804c304df4001403664400f410263c000208028ed03a348802208017f504adb480020800aed00460080580605d000360929d1300002480380bd78405fa02fc8000d608012af032cf480a808001eb01575c8012b941e000200814057003b60807608017c906f6848048080011902a06c8012022680002a0800e170026ac800208008235c8f5880103c1818001a088396b00002c803a368be000240802dc7000b28806608014bd0a619480846ac82400120801933000d20802c08022e501ce888064080541300f900804208010af1469648044065e0c009cc9073c001c0800e9b0069fc801e047c58001e4ee964007a080098f0b2838801e080bd9b00046480b208773e3000048820623d944021608001c100b0c0838a076624000a08000c50f8688806e08f41c00280804d270145148066080b91d000ba08008b98070000a8c25e4005408002230bdc8481ac,
  0x80044f00d5b4806838dbe400100800c73003b3480088730c4002a0851913000188803c0617300132039364000490bafc01460de23800700800c0705d73880da080036d025bd4821a03243000d408082df00020883900e6468004808010850026f88018080788300029880ac08003550e9f70802a0800101068784801e0803bb7040d40805a0806db700045c80120805a2901588880c24e6fa400581416540032080351d00043080a20c2edc0030080245f01141c80b2080085101ed98803605b6a4008c080028d0224ec8042080103d031c40801c090d38006608086b300030c83020807a05012db8834008002ab04636880780807b770009a88062080da15001d7480160802ccb086ce8800608000ef080018d01212d001e91179000420531cc004a033598002408008f5003e908030d9c9f0002a080aca9000a048040080008908001190e2435004a0800cfb23325880100809ba1000408821e08001a308002f5032b55000c,
  0x80062b0029c480445319740028080050b00e6c48078099573100000c8084080036d00e7e480800801c3d000a848078267c7c001e080c839001f48808e041964005408086ef002d2480200915475000014800408002e707c13480cc080043f06fabc80360b0f28006e0802c930647ec80ca02cdd800cc08008830d0ef0810809b16004207eace000980df39000788ce880001208009f5012f14802807956c00f208f877100002880280800a4903dba8804897e3d8000208016550047b4801808547610000c4801814552c0024671fe4005401b19c0232081c03d0000908024080021d0131288048080bd8f007c98801e088a8bf0000e480324459e8012002ea18000cd502c0001002262000180800239006870807a08003e5004d2c804c081159d004c2c81524e71c000a04cb60001740208c800143e7970007808025f7033e00801682c6ec000c,
  0x869403000068826a896044000a080064d010e60801a0804dcf039b6c8022080103d00c618802a087144d00002480960800071024df880382b99b8042c0b5f6000ae0f156400100800595002b14803601a7a80042335a0c0032077f5000282112c0005a046494000208008f90f76e880040800107080014b05f4010012080060d00270c80f00ce27402900800aa9002b6c8142180858000c08005810162c0802a16398c001e032c70002c0407f800160858b4100012c80300ec97c000e4c7f9000825dc2dc00200485fc002208050830017b8801a080052708965480120805b79019bd080280802c77002e80805c12c96800060f7ea400a8328ae400045382b401ca01c1b005142ef33800aa0803d9d003c64804e080410b008af88010109ff8008c080026908002f5009b81002807d4f0000e093a0c000608955490000b88082,
  0x4aa42c011424bd24003c02769c00ceb83358003a080e6bd00018c80020800d1f72590080282d543000080801bbf00152080640803109001ae88038024148002a0804f6d00094c82020800e751f4c708006085b26500003c803c2af9cc000c03f3e4001a01e2c0006a02ce2c002604e2e00084080227f0d2b78801e134b7c022e08004fd00388082040800f59004f5881680811861001a988016080001337e3e4802037e01c011a0807e05008cd8802e080016708002090488dd001225897800188b2a0800480801ad501d11880680c67480088080002f08000fb070429009c6c52500002080caed0006c481ec0bacfd9000004800a82bfc0006008009d90cb700802a0804f190002f4807e08002a51de290805a195c3c0036080003516f590805687b09c018c20a0d400b89311f400b6080004908002b3038ef101ea3a12a40002081374b00161880109100680038,
  0x80009761d67c8036320d18008008197c90001d880340838825000150800e0f6014002a01fb800004080d50b0013c880320800b991469cc80540476ec0066080247f0989e0805e078c9c00780a562d300000c809208007611588d080c64f97cc018c35ca94005e543db001fa2cb15c0004c8a6b400906d7dfc00300814f150000b48044064c4c00340843f7900012c819a2b2d7002b001f1100042083bfb300008480086db38c00c408093c700081c801808074b7002c94806e032228000c24ed50005802e380009eca0544005405713c01140a06105000014803408115010004d4805610ea60000408009890028f880065af7d40014080952d0075f481b027430404e40965940050369274001603447000080802f8105846080280803c1701aeb080a20802bf30013a48006080181d0016808018099690004e,
  0x3ef7dc002e0804ce10184e0800e11a52c002a0801fe10007d08004086044f000138801e08001cd07c974803003b12400500888a7b00001c802e08002cf02fc7080021f138c0036080fe69002560803003a2800196080048b1e611482be3d8678026c08001c1080029504ba01000408000b308000c703c7c90030080955d0001c8805608004090059cc801e09fe18d000010809c0801fe70071d8808836274800683e14180078085f1800a008971a1000018803667820400240816a3300017480aa2b11e0000608b54c008a66b8c000100804ad5028260800e0800b570027f4808809cd4e500000c80420856c630002d083780eef80012e080abfb001f7c801e132ba800303a3678000603c4ac00462bae50000e0800419003cac801e10000b34e0568816008b76c500007880de58c2540014086af4b0001c482ec0824a250005dc803669ce70004208000df080049302996500087db5bc00ac,
  0x886d000a8096408f0000208096083b14900020c801008016090043ec8072c10530000e08002870905d480128574b0004e521edc00540800fa700a81c811e08441410005108024080151f00b328810a028924008e09802801ce087b94004a08028970a51e8814ec39b04001ad52728002808004bd02c958809008068450202c88050080058100ad08802a10b9ec008a08849f7000100822891561000a803f5600120080c92f0008208082080003d144aec802c085edbd00002c800a082688d000930800608196d30016bc808c0800c5b0d0c3c806c4865cc04da60e0000004080146f00efb88032047614001c08021a1011ba48006c8e9b0001e0bf73c001e081ba070003d8806604aa2400143f0d5400040458f4003608066eb0033f0805403862800a8201a9800021459f4000a13c6e001fa08005d517efb482440800dff280b3c8014,
  0x883e3900012c8030080067f01e66c802a0570a8001818ffa8006808005930031288024080033d08003cb00808100fa0c1f8c000617ef80000ec7159c0144932b94009c366454000a0805eaf001bf0804401c8f8013e5a724c034c080041931f20c8026080064d04f46881423f4a6400065486e80002167314000a06e400009c082a4990002b880a457b08001720827bab00009c812008080a5009984800e08022a30ec74080a008550000e067c9c0000669fe540004c184a4003e2d59b0003406a12800260826f35000884803008001cf366cac80161187d000e4762ee8051804d318000a08026cb04e12c805608b049d0000b88036080081508b9c4801245b9d8000c2342b000820800209030774805001e2b4002a0829087000248802e080049d03e01c807a3db12801840807781013ec080ae080015d02d8dc801a,
  0x811e99000158801c08008270027908008400000285869ec02a080a223004ef4800c041d74000a057480004408000fb0800107012879002e200000d1644e4800c080279b0542f4802a0800293137a3080d40800c5f62c3a8802e08002f5464de4806c025464000208002510214d0840808006ad00d040807608105190011948018080110501e72c800e089c42b0000588004080d783001800806637fe54024e3db1a802d0082d5dd0000f8806408049ab0041708006080478903bed48014508c64001c081f25f0001ec801403184c00041fbd5c0006376188000e080062b0059fc804c4ad7bc00b608017a506f338801289668400460800a611af98880180800e1d0090a88006032a5400cc0804e9b030b34829a29bdd000320800283045fac808408020270017fc80a20491000210030160036454f4f800ea195204000c9b3d6c00440809ea10009a4800a4adf9000740802c8701aae88016,
  0xf279400424515680070080098572d878803c08003053714f08044080191b0099c880360677e4034e1c108003ea08001f336568c816043de8c004401e8d4012c0d8ff400c008114df0007fc801008016eb0af404800c03672c001208004ff28e9308036074454001e0d3bd8001e6655a4001208005fba64a78802608019b5007354804c08916c006003dbe4000e09e313f000008806a13db5c008008053e90043248024080038b6e7af480d6080123110a3a080aa0800935003424878c025544006608112eb001ac8802e05217c002c08112a50026bc8082081248b0029d0800c0800cb527a728801a080010d0443a480280800c0701f464803c080143b002f1c8018081b99b00039c8042cbef08002c080092f002e10800401b618000c08216b90006908036100fd40012c65ee0002adde0ec007e080013908001510388b1008a0805989003384801808441a30000848002,
  0x575a0003008003f500b1c0800c0813c7f00073880600800283110328801e080002b0794dc801e0817deb0000f0804801cfe0000c0a9d28001a0292fc002a08002690ac0c0808e48d56c0080087efc00d0035c64002c13ac8c0042080139f319b88801c28000037a22d0c03e0817d2f00035c802808058a9000dd4801e07645800500ab068002808010852107c880300805ad30004f8800c080033712ed0080260805e21028a7481d808170630003fc808c0962e40094080296f04b174809207172002ce0d06bc00ba08024a1007110830e08278770001f48052080049d0432f08030080234504911080660802e37009b7c8012080008b08000c719a281004403f008002a60a07c00901f4a7c0018082aea700022c802a082b67f000a00808408007c3273928801c0e5ec00102021f9c000e0981a000124ac2fc0004d7ac3c001801d43c0006080b0cf0031c88026,
  0xb8c15f000004805ada1818001c08014e7229890802604b4e40084046bf400480800b89002804810e12e0b00030041d70001224c5e4003608039bb000d0080dc06d39800660836f2b0004a480a80804df900714c809677ee00022206d14c00ae01caa0024c1ec55801924dc49c001a9176b0000608007db90517c8006080f563000488803c0801ac90636a0800415c708000e0801f0f117364800629e21000603a07f000302df1f0001e0afb1c0036081d93f000fb8801c137e50000c0800455004a2880140d8f10004e8111a4003a3c606000020800a8b002a9480f4082aa5100015c818008a12a3000024802c157f1c004e01ce800036bca68c0012080043f007af080fc0800f3105f0f8801c080e1f70024c0808008007511d984080040367f80074080b11100019080c6841e8c05880800745026234800a,
  0x832e810003f0800e08000bf23b4248006080538701f4f8803006d148000c21a450002408007c90cdc5880e808031ed018438800612addc005008197bf00028480220800241080044500eb6900066cf6b400200801ca30f878c80cc080501d011cfc8006080136712081880487f2d48004c0803001001050800208000a317611480cc04f9c4000408001cd0a665c802c07ec1c01c8080121d0165a480180809fa30023ec82100809113001fcc807603e3b8003e2847040018080091d00743c80404eda94001a0a98c800060800347030d04809a173b68003880ec8804420b886c004aafa7a0001c080103922c848800c0801ddb066a50807823052000120823add00006c8096080166907fbf0801408013eb16b7a8801c080080f0110d08048080862f00cde0807a080149903f8fc82fe0800ac10031b080c2172754003a02e0c80024080045d005250802a088c8b500003c800e08101110001008012,
  0x22350003c861588002c0839feb00026080160800c5f121f5c80140801e2f02cd5c8042c59338006c0802e5b00c370800c080167506d498801608015d7249d44800608000fb08002dd011ca1003c08002ef00a8a880200800053034c88804032a4f800686c02f80034d74e70000c0bf8c8008a080015100b70c809e08072d90002d880180814c650000b880e89e2ae801ac10a57000ac08035bd00a51883d80809d1500385883a40800c95019fa0802830dd100032080d951004fc48012080006b144278800608004430077a4802e475c200012377ff4003e080f18d000140801c08041ef037e4880322e102400240816f930000f4800a08263050000a8803808005930305488034080048b009f90805c1856d800761dfcac026a080204d0035e8806e080a4c500062c801808003a9c6ef9c805a0308380090716fa802aa080003b09d1ac803608029ab08c4a8836c08000950b040080020809cbf00bdac8016,
  0x2f71d00078080007f049f00801c080157d05f328801e08015c502a174802408000b519f0bc80740835f9b00047c802e08000a708001390195010036080085d0253448116080411100225885ac080763f0002f0803c089d2050000388022080392302b1948018080009d1940dc80320cac40001608007610bfc1c802c0801ddb10a2b480400800ac10e652c809608342e900009081282f5640017234b48c000c0800fb30013ec800ebbad080072080dc4900013c80360f32d8001c06ac20003c0810453000ac8804e08004b103108c80369d566000440800c61003f9881020c069730000048016080ab4d008a4880020802d3b0250dc808237b660000204d36c000a0a7a180012076c5c001e080002f08002a50527e900bc08014d500a19085640951c801ae08923b30000b4800e0a1c90005808026dd006a80800603bc1c0038864eb4004e080d459003008807e02e394008408004cf656fbc801208007c32ce5408028,
  0x80045d00ab4c814a251de8003c0b2c600010080023903ad40800c0801ac906c5288030081028f000168803ecc305c00e21186c800f0080bfb9000eb8802a01b3b400122250f0000e08015c10033dc801c11c1b4004a080206900b04880b80809ef900019880cc08000c1080016f37d4c100420a6e24004a12168800240800599043360800405b7b8000c095640001a081be6500008c803a08b5961000048801a08039a1001634806009caa9b000014803a080078bae77108006080116320a564807e083d2d7000258800c9ea0900030023cd000d2bc190c005c53163402c41260740400084b053000054801e49e75000a4301a9800060806f850073248018397e4400ba08004cf298b38806c0cfec0001008001a3044820803204413400c407f80c00540a5a1d700000c8072070848001a0802a010015ac80220805507000450801e0f42240002,
  0x8035a1010694801c08187d90001748072230f40005c080968f003d488006085a7b500015480220805fb3019998805404419000b0080254b0013d0815c080026903e16880ca08057ef009f3c80120800aa90081c0802a08011a1031224800e0344300060bd55d0001008006f10022b0801434eab8003008149c50009f880b80811ccf000978802a0801807018ef480181b1a7c00600800251011dcc84c40801ee3005944833a055758004e080623b00042c800208009895ee36880f0080031d02f198803a029e7400322384600016100002b2ff9f4802a19a5e00008080022d0306b0801c08001eb06bef8802009350c7000028800c70c940008808001390522308006080486d0183b4806c0801b05002a9c801e08004e14310d0801a12b73400100ffe0400681cff6c000608000c10202a080820800aed0018b480180eaef4000c0fc3b4000202d970003c01f088003462727004e2,
  0x8004bd004bc08158134150010217e60c008a42566800060ce3a5b000004802e0811abf000690800c0fcca80030080be8b000e88803002f6b800200a83b8002a0800bb70395fc80ca01a490007483c818003a059364003c080006d08001151e0b650002080dfc70015b880180801a3f12ad3880602087a8002a0800f671654248010081716d00039c80540f069c00d40890bd100003484ea01fbf0007a1f424c006a08003050afa28805a08001df4013ac802a0817153000c6081ced164e4013a08009fd001c10800a04b44400142b2e5400280804e3d001bb4801a09b6500018080013306e2a08010080119b0cb0408062b8de9400100817d89001c8c803808098fb004184807e080276b066ad081cc4cf338059614dd54005aa3d8d8002a0802467001ba4807608031c3001248802a2fcc9400020802417000ee0800a318c3c00183046bc0020,
  0x7e288003e0804d2f0014b4811208000b3045b88803208004ff00653c8010080010f0111fc80180aa8fe700000c805008063f500061480580800751080082700234d00a2080006d3a78b0809c051e28066c0801cf906f2a0808c8dbde80024acc8800004080be21001638801401c450002e0579cc0018082640b0009b4804e024198003c08001159256b0806c01ebb800140807b35000370801e8cbb4400520801f91022e90807408f878002a0d4abc00664e6a18007e080067f243cec8024447554006443788c0006181050005a080343701f64480260cce30000a08008e10b4264800e0800b3f007e80801c0d0728007820eba8006e09cd3c500001480fc080015d00cfd4806a080044f00f150810a08e680f00004480900259e401fe32bd8002f216c1ac008a0800e8f0aec1880260e0174001008001f3cbd80480300801a4d07bc8480080800ceb1444348076,
  0x80080f77220080660c17dc005008009eb00420485440c447c00146674b400a00f6b6400aa080199700fe3080225f22cc002001d6cc004008009430590ac80320808fc900c92880284f4e9800181c7a1800141786c0001208008ef00c3dc801e0800313236ae0806408019c700dae881100806ffd000308807e02f7ac00cc0800c11001d5c80a80804d8d0123f480120c3f10002407d738001008001fd0589f880b4581a600062200b1c000c08006f140af9c803a05b9b0001408053b90095088010080193101a4d880140800c2f046ca0801c6a1b3800b44e6b4000660585b401e8069e1404a40bd664003408004a9019d048032097e1f3000010800a36eb14000c080696b00b22c80381e125c000a080f8b7001fe080145d6308000c08009a307c4e081b60800e5d010dec801e080c2110001b88040c41538007e08000e5020ea48012,
  0x226ec400640c59f40030085f99b0000848032230e1802080800445013f9886d2075444001e0800425258a088074391ac0001e08160b10001cc8016252978001e1201d4001e7a1720008a080062f009bdc806e0370f0001227430c000c080a56d003b9c801e08114d30001b88016080cdfd00018c8050081830b00074c803c083fde10004ac801c08044fb005fdc8012080a229000f18807a0800257048c7480123dc6c00060080179b028d8081b40bfbf8001409191000120829737000b5c80180801df90088b480ac081b9f700062480620809f0500608084d80800af3018b70804208e110f000054807a080009d0224488004cb66d000bc080a9fd003f88803403b850001808000534a3340803e320e240078240d240094080411100405c80140749740006082a48500023880a6080026b0ad124809e080393d003fd0828c0272b800140ef510004e0a13d4000a,
  0x3b6f000524401fc001a0805689008c1880ac080109330f0c081f4c39a88046207e2bc000a03d380001208074410077c4800e07604000600801ddb00d480808408099cd006bc8801c08198910003c08030080008b25fb60801e0cf564000602ff8800140807c8b013eb08076081039f0009cc80c60800755761718806c0800269080059f010921003607895400061000025080003552de69000eab938c0024038ce4004802768c002addd0e000580800347155e50806808003f10049a081362a36e4029a080004908001197371c1002a03efc4000c8648c400180802485000a2c805008056750008cc801e46a648005a08000c7056f74839419b81c01700800265080065500b29d0066c80bc0006008002c50af28080160800a973ffe64814608004550062a880100814e13001a28805008008f50348f8802405dac0005a0802a5501866480580d4e74000c080338305a21c800e0aed280042,
  0x5313b8001e05ef1c004208072b3001e28801c08001a30417f0800e718d3c001e0ab868003c0810003001060803c0801a030f34d8804c1f8b1000200803f3d0009b0800a1543d4002008006a301d914800a08000d30c964880060804613009a5c80600ca97400180800455d6b2dc806e4f1b10007295aaf4001001bd44001a0e7aa8000406f57000b60802c930321f480fa080008330d59080360800a8500d08c819a0801aff06f67082942a2368022c0804d41007cb081b8080005302c7e081060800a930335dc801a0804783000620800c07ef6800040800287291f0080267bff8c004c0802f1100060c8078083ab7d00054c800c0895d1300003c803e01aa98000a08001e701641c8032095ca4900002080ca0325d4005408001b70324cc80ec0804a8f00118481d2165738000c0803a51006ab080120800f0d01476c80c808006f700706c804e2a8c00002201af4c0026,
  0x2a0dc00c63b23d80028080232901f0688014087a3630000a0805877f1300018080060d2bef00800208007eb1d01a48010020f94004a08007550062788010a358b8002a0802b3d000eac80061d4558003208308f500020c80a6080073709d188815823c818000a047c1c0020080358d003674804608016af0035e881d608071c90041b48400080356f04296c806e08011a10e9600800408000d3254c5880783cb14801c4080161308458080ac5915b800020c0d7c008a6b6d50002a0846c9f000094801e1d018000a60801d8700173480aa08011271045a0804e080015d01b91c8046080042dd394e8801e08001390800509026b5d00a2502a58003e037d3c00100835b3700027c800e08023ef055a80800c2795f8004e1baa9c00580802c69057e0480264216f00088c2dcc0003808afa110000508130080118d0acb9081860800b99384b9486d2080026b00c6c0801e080085d03a494800e,
  0x80935500067c80300e9f14007208017230034b8802a0800b2d001e4c80120bb790004808bfc000240801357065a68801e0801343005014800c0804c6101d9ec800c0891f4900004c80280418ec00061bf3f0000808cf11500002080c40796c802c6080def100070c81a80814d3700113480f209c33800d6a0722c000815fd64003a0800047033e28802608003c70800409009545002e0800347094500800e1e726400520801159003fc08020500000283d5aac10c080121f40693882be1001dc0008080612d0133e48030bf5564001802395c002e07c5300188688b20027a0800b6523a32482f44874ac000e08009597ebd08803c16fcd000060823da9000e7480120ff7c0001008558df00006080240720d800140829717000d70803a080013705d54c811c021bb400240ae2bc00f408003fd1a2404801e4df0b80008279598009608000613c015480fc,
  0x4f3c2c002a026bb000f80800d853cb3208228b96db000fc05d12800341c7130001ad9bd54003607b01000822b4cac001e0b93d00030275cd00002080222b0015ec802e08005ab1421708036080f35900063c81140967bc002008012731474c4802a374cd800a053cb08001a04676c016c0800a810060b480da805f2800640800089206460825e0813d57000f24805c080dc610001f480840800e2100d1cc801c02b3a4015c0801f4b14be6c81e0082c5a3000864813867c794000239820000300800cc71bf76080180874189000070802201dd2400a20aba6800144c3c40005a0cfddc005a08003d1b61a4880227fb06c0014080368b00d09c80542a7b2c0024222014006a080014b3156788108053bc800380822cc100020880120349640078262b74002e21682800320589340024,
  0x80307904b1e08018b0529000c20800107080075101021501e026e02400223c94f80062089abc003005a344002808047cb0068dc80062fdeb800080800bfb22b27880840709d000580833de5000060802408005fb0df698800c080332f000b408030185d600024080359b000468805620000076bd5b480340524dc006c08003d10159b4801208004491dc95880960b1d7400c80336c4020a08005e78cca58824c080033d07afe080dc0abb280014ccd9c00064080055d93619880066b5aac009211e658016cc154b0005008000df0533b0801008000e50800239011a31001e061404002c0802e9d0007ac803a253788004209a0af700000c801a7c255000120800125a4677c800a080033b02b5a880300233e80426082ea9300057c80b6080062300b7a080880800c911518f0801495562800340800edb004e00806e194f44009c10ce74005e7c19d00006,
  0x17651c0006085bae7000050802208037f30004bc812202af8801080a0558006403e430004208047830025a4800e0801525017f9080900800223007150818655edfc002a0cef3000400803e8704f6b08090080496d010110822402d898043808011c3017b88803a08113810000e4800c080650b001be4801e0bc9d0000e041284004608011830031f880120800ab5011c04803e1723b8004e0800f076229fc802e08000ef08003d70123f1009608000c702a0b4808608088a5012da882dc020cc0001c0800239b86d288092080050925223c8034744dd40020034f7c004808032f300554c803c0c24740028080163900453c800e11ce88005208005cf09036c808a080399500081082360771940088088151d00003c830207c3d000ac08104bd000b58802a2126940018085f441000084810a147d60003008033350046408016037a94002c080099b00326c8082031638000c,
  0x6d1c000580800dff04323080845f5f6800a801dd4800dad94554025c2d31d4001a08609b50000288022080045523003480260a573e70000088048080005904fb88803c0800f4d002000826a15e19400604e0f44004004ef24008008000e5085214809a21067800060927c1300003c8012094341d000018803c164190003e080854b006464811208004ff0035d080960d7b140102c7d34000ce87f75400400803d7500df44802004453c00120808b5700c5c0803a08005c9006c84802a080af750058f8800c08000a7442860804a0280fc0262080183b009528809001c2a801c20646bc013e080875b0009d88020080b8cd0002788070080028701861880080ce81800060808e510006ec8034c9fb94009e08005ad00611880600805c29000ec8810c8efbf002e20800305029f0480021961c8000c05e4f000060802501006c348022080067f0193808032,
  0x1ef540054057a2c00260839db50002a880280820e15000618810408000c71227808318022d90001608017f303c3b480260622a8001c391f20004a1ca26c002201bf48001808170d5000318801e080b4b50003e4802a08010933d3278804e08015370a1ea480605e2c3c00900800f6707ad24801a080042518b6f880540e9dd000760a2d8c0048048c0c003ec12fe801c805444801180efe98008a559404002c087900d00019c80a207646800e408053e9001e8081ea02c4b400026ef4680028086493f000048805a9b28cc0012080006708000ad0ea481006e0800b93002f5480d008037f100fce4816260d140015c080004f1832e8800814a118008a4ce23c00a608003b90b44c8802c080b70d009a408034080002906c138800e442a74005808016d300e7e480920816033001268808e0800655026a0c801202c868005cb394d00018,
  0x1180e404c20815d450000c884c228053400460801d9f0045788054047460001e0800427024594803c080e35f00035480561ceb80000ccdc7380004121fe0001408001cd080038f018e09002e059574001802292c001201cd28000c08001190b3e50806808016bd012220800608013f9008204803a0431a000066b04840032067fd0008808214e1000120800808015cd01ee50800a0800d0f23595c803e0802f4d002600806a13383c00180800685053604809217a2c804380803d790647f8825604c3a400140811b2d0002ec8138080a1ab000794800a080686b0002d08012725dfc003816d3ec001c081247500020480560ee6e80048080030101cc78800408062dd02160080cc0804d59005bf8800608016070101dc80720800fd30040088032080ebdf0009f4800408000ad048d7480782bcecc003c082b23b000084801a080151f0e723080220a836c02962aa400009a,
  0x8096e500084080660801f0d001014807e096528001e249ec4003614df300050080050303739080060e52a4003a0808957001cb080060680f400182b38e400326bf390000a1378bc0018080b07b001b0c801208013c3167268801e08000c1053b748008027f5c00900804bad03acac80340803b5f02a0248024020b5c003008004fd00ad1c800e081eea70016f08012119e3c001203c0f800340800e4b033ea080502c59c000340804ccd000678801a0b13c40028b45de4001a100010dd0e5e080762e9944000c080094f72fb1c801a2b5db800121ae6ac00820803b030180c080185b8210000c0800c31023508803008cc04f0000188006132a4400362da56000060802a8900294c808c0247dc0024088185f00003480580805df1017eec800c080028708002b301209d0024080023b0968ac804478e564005e08007d30080a08062080006104d47c80c0,
  0x40f7404be08088ed00261880c613558c01c2c01b58016e08647110000f4811208099ad000228809e0800a810aa4ec802a1465e800342c5f80004a6cd3fc00047664dc0078080114501f074800613fc98005a09d1a7500000c800c01c1c40008a3bb44001e0822643000d10800a080051b00447c805c08035650030d4800408000c508000df9e039500120817207000378800c0801ec1003cc0802c08009c70039388156080229f00085c808e328320001a08132cb0007cc814a080a09d0005a8800a080112d002afc8006083faf100004880121a2284008408001a501248c836e01ebf000660804963015224831e1321d8001c10000170800065177c31005c080108501c418806c08000b5015860801c361e7800060a6048300000c803c0800cbb005cac8018082464000c2fc40c003c0800907001f2c801808003fd024744801e029aa8003c0817a8b001c80803c080023328882880d80800d8d077cb8800c,
  0x8000fb0609ac814a08001a33baea88012080624b00319c800441b74c009e08009ef00a7e08024080862f0020388016083e39f00003c808a080078b232758801e7f643400b008c731300001c8076080364f066db0802008007eb002f90811408082b50033b8814ec4947c015e034c90008808001b7d6b780802c47f3c8002e080006708002c5104605004401f81400160808047001ab8806608136330001ec81ca0801b730011f8803a080045503fb7c805a0808dd90073b0803208001a5080055701743500460802bbd0017a0817caf3fb8031002b248013e6584ac00020813feb002108801e3f6c8c000a0801f4b00a9c8804e087bf400500371a4000a892b78002c06ec50007c080587301084880200899d1b000028800c080d8fb0040c080280801f9d0030f08056080044500450480420802b7b03bbc0802212dadc00320387b8001e0801999009914802e080387d00060080360800b5110ce0c803c080c2e300522c800c,
  0x8011151135688006db3e4c000e083cead000100801c9ecd480012083b7850005c4804248fde0006c358f980078081e3ef000468803e66cf2c00420923d8005a03c51400c6080bc230009f8802a09eb08d00001480180800fe9003e0c807214a7f0007c08956d1000018804e0adc640020080161500ad248006080751f0146308016080044342282c807208011274a28c080081a9570012a0942b4000e0806f9b003640813e0a6c5400d8080151706844482683233dc00120d0560002610f93c008a08006495137c08042048f4c005e0800a2144cb808038486c1000a60807ef701799480aa3868f00036085485f0001ac813c08010a3059c7c828205a0a8000208f1be5000044800608036b9019b68803a146cf400680f8684001c28db7400140807969006a7c801c08bfd4001808c23230000548096080065504944081381dc07002ba,
  0x31b008001c080060d652b60802c062af800220800c0b0568bc8024080078d159d74801a0800095097928801e09f7f2900001480522e5b28003086ef98001e561774005a0810d93000438801408009ad1132d0802208007bb01bf9c8042bf37180014178b80011a251b6400588374bc006208167390000b8800a13b09c002a08006fb07ac1080440806cfd0049588046085d1c1000084808c0823aad00011c805e0800fa32754d8834414380003520800709002c04803c08025f90106748002787c60001c080059f011748800208003370103c48022080336b000c6080120808eeb00575480120800071025878801837beb80006099e1c000e08001072462c0802408002b300f7a8803a0800bcf0145ec8032084920019e13520c001208002810669408022144fb40078020514019415653c00f6080310900696885c23969b400fe679fd8000c08000c70690e0801c,
  0x231d0c001c068de400c80ab52c000c082edc001ec21a300010084caa500003080020242d400460f9d800030080050b00a4a0800208041ab0030ac8018081a1e300118c800a09120e100001880c80800b116e3cd8801c080005308002f5061591003c080356507cf988014883c70004e0803833000c94810e52d528003008007cf00869880701331e80054080013d00ee508090080456100abf0802a080158302952c81ee01da8002741f1d4801dc08cb041000020801808b05bb0000b0808e080092b0cf99c8096080f82d0004c88008d6322800340800c611a56508030080006103e310802a097518700000c80900803a510007148020081c7ef0002bc816c0800d2b03daac8038080004fb514f4804602d52800020805fd50003ec80521ce2a00042bb7e5c00e00800935419c4482d00803be300082c807c080028d00c5dc8050080bc7700034c832e080155f0145088182030cf4002e02d2e80008,
  0x31470400a8080035f03b36c801214f9f0005408ef0db00005880b2080c8ef0010a4802a080046900fdb080620804ccd0123048004080134f035a9c805022387c006c0801591009cc480102071bc00680776fc04b60810bf5000250843e0802ed301aa5c800a0275a0002609f46400160804115010d2880060493a400361cf9500072666fb4005a08001070800125021f79004803ee680026080023301bf64801621f57000120276fc00140808209000c7c800c9c8bb4007808006d912dff4807888ee7400be022dd0008408000f101ce1880060821dbb00054c800608003ad00fcf0801e05774400e408a832b000024803c166b3c019a0801cf903cb0080300800599005d20801667c674001e082538d0001088032089c78b0000c4809c083834002a0868edf00002883dc04ee7001b80807a2d003a60804807d2d0000c08017090022b88058021318003e,
  0x80b587005a54800c08150e3000e4c800208008ef00529080280800f4d01e660805a060c3c00260d8fe000280808fb70002d0819808007c3001da0801e0a469400487a9cac000e081937b0000f880fab3ce5c01ca76ef70001201f23400640805f7b001a04804808a3c6700006c803e065c68045a546edc002c080041900a8a480a2029ee80060082bca90006b8803a5a294c005448570c001208000ad0174a88008080151101c8c880660805bf10006f480120800fb3013168800a03d6a400fe36e49800160e5284003091e7ec001a0694e800d2080f60b000cdc809a096cc0013e083cb1100021c821c0265d402a608050a1008640800c0800223208758812c065130000808005a700a7c08084080061f071f98803c03fac0003c08135800221a95bc001a08368ab000230801808010c1003260803a01e2f4000c08000ad08000e31a6b1500f8,
  0x8000ad04e480805a0801a050580d480445b31a40018080949f008e548070087a52d00009c82a808001b708009a3008a2d00760801951001638801440bbb00094c7585800c8081961b000488804e08014e3017054801e0800161019cc0808e080b4670001a481265f776804348862100030081ac29000f70806435bf68000e068da400760800133044340800c17ba5800020802419000a6c80ae6d53b80006080035f00ab44802e6eb0e000a8080055d01ba50800c08006d31e00788014816eb0003608009c7007514800a053fd0007208019490497ac80380800ce5001a5c83e408000e901a644800481bc640012948558004e08000a3297a5c80261800017266320c05e0a030b300000c82ae0422780072496b7c01780800d1300e904811c05a484001c0800e1d268914802a08091f100ce10801a080f8b70030a480240800bcf01e0c480760803b5901b228800819b158004008042230582488036,
  0x82bdd700011c810c02d264008c50cefc006a4dc2b000a4031028004e080933d00646483d601a34003cc085ed33000108809c3f3db0003c0803701001608800c08069470091e080260279ac001234a570001623346c004a08003377797d0803c080388f0005d880424dfddc000a0727e000480800ab50396f0803c5008080008080041b0b826880be046d340032177ed80022317db400420801e2f00c4e0803c080134500430880260800dcd0198bc80060cf1100036b27fbc0022080296f064ce080240818ae10015d881d04b743801ae081432300035483c00800883226ee481ca08000fb0520588036080082300d694804c084c68b00003c804a08085b70004d0801e37009400a613e7c80012080c5db001c14801808001cf120ef4801a0e7160000634b02c0030a50844001208064f7008110800408002dd07da48800e0800119080032901933d0016,
  0x80035b3003388028080064700910880060805a130004a4808408011e72569bc8002083b00001c0fcdc8008c080112d008570813608910c000e080e419000718802841bed8004a080b37d0001c4806014461c011204caa00096081485b0035dc808608048550029c8803a0803ad500bc348008080a0f3001f6c8070336ef400120800443020a60803c3b36580018080269b009f7880027c29a40028080015100a9a480500801079000fac806a0df4d000620edd9c001808032d1003fc480102770d4001a2c897802ac08000a701a410843037c5300032080014b01db3c801c080f017000c2480e00d0064008e92c358007208020110076bc80a2080043f02c9708012096a5c001e08002e71e6f3080540800aab00409880380899cb300005880483c2698004e080747b000364809a200000778e0588038044128000c22aa1000120805d1900844c80340430bc0068,
  0x63d8c003c778704006008039cd004cbc800e0801f9d0a87c0809c080121d04e358811e359904000808000f1039a6480a206399800360801ff302269c80be08f8a4f00003080da080028101a09c80460804b65006cf0802a08047890008dc800e0955a0003604f544006a080092b00b46081be0aa02c006accf510000e0c0014003c21c68c00ba0800469003e0880ee080078b006444827ca6f9440092559ab0030a0d30ec0056083d47b000310801008003d7007ad0800cbf7018003e08b78400ba08007578822c88004080100301e060806c0802419003fd8805a0876f5d00006c8008081b3ef0002e4801622ee28001a0800fb500325c8028020574006e031148000c080025100956080340800d3f08cda8801a0b198c0034388e84017008c183d00002c80400528cc00780801c550170dc802002115401f808023b1117044819611d3300404,
  0x800fd9084ac480160c14d0000e11287c00121ab19000160801169098cf4804205dc00002a0800dd5004224808a08017bf069258806c2c70c0003e08018e5001bbc8030080263b016604800420678400500805f770028c48016087761500003080380824c2b0000a0805e0817b930000cc8306144ac8018c08466ab0000c08014080032b08005030079a90046872ba401141b752400c2030b20003008005d583cf0080340802ba9002ec8800e0541540082080796900a8d8807804b408010408006530060808006081da6d00028c800608002e34652a8805208005ab023364801401e61c0030080127d2c74b480f408015c10153e4800808044650006948058080009d154e9c8098080210d001f64816e080004903a07880fc01c4300154d32c78005408019a90777c081020dd90400080308cc016601a6a001320800b150025a480a808001af01070480243f4014011c067d24004c,
  0x2aef4003608003f50d6590806e0217c4001edd3248002e01a004000227861800162c4bac00c808005d507d14c80245cc7a40022084b38b00003080540608b8001e0c2f340050080327b00645480ea08004c18c71a8801c100000d46dca0803e1e91fc001c2c6a3c0008033bd400ac0800107335784817c0804ed1000514829208009ef006fd8806808020c30e0318806c08003e500550082bc15f108008a0800185009804801408073400960357e0001601b2c40044491f54002e650cd0002604f18400461738c80134124f30001210bf14001e028990001608000df0115bc80200800295012194800c20089c005e080673f0003308006c1f56c02ac03d95c03448ae5ac0120a87124003a080031315e3708018080234501ce60804408154930013e880700800ae51f8dc881b863bb580036,
  0x80006b13a040813408003df013b38812c08110e1001780801608005f38e87d4800e080154300582880d653a984006030011400660ed3000066726054004e080210d002f58802a164f340092080008b0c1e20801008000bf015600804a938bdc000a1dfb3800661c122c0012080a765005b9880140b51c0038e2061b400b0081a62f001d0c803c0805d4100898c819608020e7001fe0818005592001220823df50000a4801e1326a0003c08011f5000c688028037b7800c6021fe4001e665e50002408004ff004cc8800208017e1008584804808037d50004948052080177b021ab080740801855008b8880340837f070006c0806e080110b011624803c01c8d4000c0803edb006aac803a080c773000660801e08000e36142a480a8041d840066026dd8008c08015b5025d30827c08012371b4e3881cc081a6630002a084161e3db4000608013870012e8800a023f64003c,
  0x1e494000a08002930c2fb880d207d1840126021d080018081cb9b00076880022c70bc00220800c4102e500800203c794004870bcac0010081fd3b00087c804803d1940086080154900407080288fcca00014080076d11d818801008002a100b658802608066eb022bbc80220801d3f09091881f208007c90a044c81e8080582d0140bc801e08a193f000038805408001670800511017c3100583555c00008080206300d8d08036080022d64ed9c810c0dc44c0098080214100103c811e0811fd100024082aeb46ebc00040802fdd08598c80184c37640074080345504e9dc800a10eed0001e0800fa304f1f48032334df0000c090d3dd0000288070087948005a080134303846c803262d500007002d7e0005402c5f801621f2cfc001402779c005829bcec012204e0e8012cd5ebc001e009e480006c0800e570071d8809c080846100f8f08118,
  0xdf5b400021227a0009408b518000c0802db300402080060800e2702eeb480de0a2df8003e29cb94016608005bf2f1c9081641ff9580268081387d0000d88140c0cc3800c404281000140954a1700002880c00621080006080281f0008548004086bcb7000024805606606800720c54ad100000481563485a80010080007f080009507ba99000e08036bb0052cc805a028e68000405c640001e080b88500048c800e0258f8007e080155f000b5c804c080a561003a8c803008012b300356480300f369c003250c3f00048080d6a50002208010033d80001e729a1400ea06bf10008c02fe2801a447fb9000d8059d20021c05640800f408019331bad4080600aae80002a080277f003c3c80323fb67800220800ad9001884803610000259ded98c02012135800341f3530003008021590bfe5080185f3be00032,
  0x8002331ef924800e28e4f000360807f8700e0b48016021a980014083f80f000050800c0353f8003c0d4d80009c1048a80070080ce93000168803208e4d1b00001484e60801c3d00dda88370080050954f8e880080d73f800100b03b8000c695730009e0802e9d0157c4800a1209c0005c43320800300808e010003c8803c08007eb006c1080729df5a4001c0800d2b00f654800c14d1140042042fd8001808066290016688032080557900040c802e08159b30034c88032080078b012d3c800c01bfbc0016080061f0523e080300801e89004380805c306cf8000a20f46c00b6080012502d598804201cf0c034c08bf77300005480e005ce8401d21bf6d802240800493016d80800c44c978001008000e908002f9055669003001b2580002076c64001205bb4000420800623003f1c801e08001370b200080940802fc30004c8803e18e33c001c,
  0x685178005a08043e70351c4800a16afd0002c01d708009c0800dd3003e80853e1fd544016a78a01000367965dc002208000a710a280802a14e464005038c14400060eb780004608022f700b52c805a0803bb90003c080140802033002968804623c5bc003e080035b0286d080b20276b400b4705ef400322454a0001e080ace700071c80700803c85000e1c80aa01a7d000100802d6100acb080de65bfbc005008000c7080036d0872bd00520800d1f00699081d4256908002c08018c1001c90806c0802291000ab8801008068390082f8808c0803a670013c080180523700006080026915112480480816c67000b2c807808528250002bc8058a7f4e4011a0ad8e003f00800e7d296ac0805a18516c01c207bfd8000c080006708002d7032cd1008608aab4b000034802408023ef002e7c800c0800935002cd480240b7b0c002874202c007e080179f01dc108042,
  0x8c7fbb00006c8044085ad5d000074801208053ab020dc884c869012800cc08006fb0fa6c08004080e94b002358806c21a020000c08001eb00943880064072a4002a08166bd000258807245786c004a090d8eb00001080d608b01d3000024800c15783c0024082a24b00012c802c08000ef8360ec81c625de8000140801cf9001ac8801e088313b00001c808220c2c8001a0a45e400c40800cc742e244809e154ca0001675948c0036477d08002c0800b650362b080421e4184014a080062f87b52883100248e8003e080015101749480dca1205c015608072ef01c6f88060094ec7b00001880060809c010005c4827608004692db760800808022b7008710801619c02c0092080005303ac00804803b030001e0805b010012ec80665030a8004c0f7cb000500801a05066a30801c080ef2f000408800c08000bf132ea08008080161500a210804c0827523000fd8807e01ca340032,
  0x9c70b100000c80320804285002870802e307ca40036080616f0002e8805608192e5000e5480c408c85390000548116c7919800ee0800fb3001a04804e0881755000030802a02c484009e080020902e000804c01b6a8004a02797c0006428438003c09c137d0000108012080520900f544805214d67800560802e9300af3c8096020cb000fa0805bd50004ec802c080615500093481680812707000f5c812a082763b00024081a008015cd03a10081da08011a74c4c5c801c0376a40050105dc4002a2658200042080146b00212c807c054834000c080028101535480ae88a5b001040815ddb000248807830eea80040028e48006684b7fc002633fbe0000a179b2c00240375fc00180800db7001e8480601acbbc00360867a8008497a2e000180c86d0002c0800047080094d034bb9004c2403c0002a0f6d7401e8080096b00196c80c4,
  0x8001af0771c0800632a8c40038492fc400281d20d40008095136d00002c80460801b9d00433880560800de77acb24807008003370835a4808458cdf400260dcd9800180803f91007c18804c080006d11be3080085864e000360267ec00240e38cc005e07f1100014205fd8003c2d8ad00070080355103a710804241931c002a0813ea10014e883000800fd900421884e6080460102424c822e5790f000082d5e6000280487b000261f154c00285d78b400868ffee8000c1c2490001e367ec400640802987000c848026080015d08001c109b5c10024080f3d10005a8800a04c764002008015050029548016097008002436ed30000e6f9df400100932f400020806e7b002ad0803639d084005a185e3000780549a004980807a11000f50801c0b63b800140800455054890802e08010250070748030,
  0x840b1f0000fc80606374c4015808000b50800617034ad5005808bbe8900003c835c039d6400c60807aa10001d880420800eed0015c4805803d5e4002a080035b0058508014080f17b001a98803a0a97a2b00000c8008084e54001c0816b1f00027c801a080067f0074f8801e0bd094f000004800acdaad8006e035ce400b4080013906b504803c084cecb0000a480b803fe4c003e5eb140030a02c03400180843019000054812226eb58003c0c80c0005204beac00da0800a85008668800a032c4c029a15822002ae0800b7b0f03bc8012bd89600006080206501c2d48042697570002808000ef09dd4080360e7a1400200824a4300006480340809a9d0002dc80245599440024080493d018ffc804a36fe08004808155d70001b8804608574cf00003c803c0800a8b02001c802c01ba4c009c06ee9c008208012df0259e083c20800d6906f4f483760371100018,
  0x83149900021c802a08062d700370880569e3254005412680c01cc08049b500dddc8030081d3c30007bc80f00885540086080c313000fd0803c033ad8001cade92000440800cbb2cc798802a01f81c002e040968003e0800c2506a1e480340802665033c54828a2a3a1003be0801b05000d5c802c5d07e4001208016f70099388012080e611004e34801c7a65a400381a86c4001e082d6fb0006708028080003b071b20826c8e5e4800be6b10cc001a542888001e081c901000dfc801e07cf60001c08000650545e880484c8df80012b2f17c00546edd14002a0a78f800380802beb011198805217f70c0024094cec000c0800071025cec80300bb194003c035d6c02d60800175271380818e86c6fc0016080b807000a388026080024b023914801e04b590000c08005bf05a0088018080bd8b0077f8804608059b1016c148090,
  0x8006c5007b848036036b58005a0a9995700000c801268f640007e18ba6c005008003b9006a3c8010080052f004d7c802408008839ea3cc8030080d355005b5c801808000531763f4806e08022750008f0804610d25c023025b5e401c808125f5000a34825ec2c878001808001af0172e882225f5dcc01aa0802f450091f080160800b57b19b7c801a0804739002e30801016e930000605f9c400480808357005e2c80260800cc70078c8801e6cda2c00463aa520003608070c700033c8078247adc0006a0408800122014a4001e15d9f8006e080285d0077fc804608006bb073bf0804808084f1007da082c0083820f00026080d02ada40006c03379800f008008690038b880088329b800780802eb70007b883c005f6d800e20a449c00720801d69002be0800208001e71f14f4801608067450016b0800808063ef00ad20800c0817407000238806c080003b0b9870800a,
  0xc8a4c008e080546d000ff0800c08011390016388002137f0c002805693402420800f6b0fa2a08124085ba801984b8808008a08005e7401fdc805a0286e00084080bdbb000378809808f0a1f00003880120728d400420e4ec0000a65f73c00b69e87c00094080115f0018188096080166d047a2481ee08170350013d0800c21aa78004e0804e8b009f64801052ad54003201d1680082081bb5d000c84805c083c8e900017c80480577fc006a080011b95f4a8801804e91800260801c090e07a4816808018d9064604839606efc000b803d5300002325b44002208024f7000be88036081036300027c800c11ea6400600804d1b001f2c802a447db0003c01dfe8001a080018501c384800a0800a67291e7080320802881060bd4804002ee6c00029a37f80300899d08003c1c06d001507e5f500010100007105e590c006,
  0x800eb943ce10806a08002bd02d6b480380eb06400940800755008cf480a231cc20000c055b78014a080e1bf00054c81041742fc00a20802f6f00123880dc08025130d2810822e0ec3ac007472934400f6080013d08003c703478100820803f3d0010d4801a08103a30026488054080011b27d9a0803a08007c9005e1480a808006f110c9bc803c037b54000c080146b104904802408001a53d6be4803e0800dc908a0e880840e2e8000340ac6c8000e080507701f214819008000a3080020b1307ad00fe08013d5044ba08184736158001408006b90c2dd0808e0389940146821818020e01a9ac018208004250076e88048073598000a08003371abf2c80060800d038bf908800e77fd4c0096a684d00070053730009008031190300908018080c1730006c08074c8c218004208156c7000394807c03684c003ea93c60003c097798006c920330001008017a5071d3080c2,
  0x31136c00a80800c890e57cc82520861c2d0000688064086c5690000308018080004306204080360801e8f001c8c809e09816fd00002880a841ea4801ce080a4f30009c480225c0c58000e043b44001e143c300070080024101e87080c60814287000d74801808007dbc86b8c8006080142f000c188024080170f005220801e080015d08eca48006100000d08000975677c9003008a8d85000018805408029e301335080ce080152900322c8024038524001808010e70010fc80f63b8450059a02987c000a5580d8004a09e4a4003020fcec00340814c9b000e04802a08377d1000048801a0ffadc000a08003d1026d90801408259910000c88004138060008a08057ef0155948044181f3c003a08001c92828d0800608007094a3d24801a0801f9100b090800a158a24005008004eb03253c803a193c9800b601bddc014a081626b000398800a08293390000b4803208023630034d0801e988e4c0012,
  0x80e32300017c803c080006d080012510a75d0036080e575000130800a7e56f40134098c6d700001c802e0851e59000108802a1c7f6400260801c4f004328800c39616000480800305017d10801c08054350009d880d411d6b00016038dfc003208000fb011920802434f5f80064080005307b750811c08140e900032882440856011000030810204da0c02940800ed5002a84823a08006654d3250802a0838f7d00005480802ebd34000a1629a800440804ed7012e80806c06be780006233bb40006274f70004e537cd4001e10000c10413a8807e05b55c000608016330090b0801c080009d2e1c28801a50d47c00424e5fc0002208006c577361c801408095b700d7bc8004275424005008022250365fc8072087e49d000188802e08001e703b90480480807f630015cc814c080279b001b5c80240865d9500014c80660800065088db0801e083b7af0002e4803a080025705fe80803e26b3e401ec,
  0x80028d184c4480f202cc98028e23aaf4001e08009070930a0800a0801c450ad424801e4d27d0006007b6f0003809e2a0042c0800fe90035c8800408006df002700807e66f5640006080014b08005ab0213d900aa080043f011a4c800408254c9000114807806f444000e080074f009bb0803a080003d0407f4803008009fd0f8484800c10ad240126084e8d70000d8806e08f9db100003480105c349c00de080065b01a0a080a8088bd690000f081ee028b5c0042080454900163080340717a800600326e8001e05691c00069bc28000300804d05013fe08008128b3000367f7fe4005408008e90ad6a4807c08005cf00b6c48038179024005e0800dfd0943c8806c08003d7021c0080621eadec000c2254fc00de0800d0100b46884300800a85006b28821c080134300129080a40807b5f015b98804c0802b31000b108006080268f000a14805a281310006c085c0750000a88002,
  0x800185017eb08462083cc3b0004bc80080801c13001f64803c08003f117720c800677fcf80046c0aefc00241aa5ac0024ab07d4005c080035502938c8016080986b0001f8809c0c7ce0004a0800565012014801208036590007188046080070900f4a4803e0828b970007a0801208002bd01481c80843d483c007ea0e8f80022080004002c8e8e3c001808835c3000034801e08046130007f080340df008002cb39fb000100800773014b50838a080002f08000351362e5008a08004450049f883a8080093506c9488014028490004216ddd40070080010d080011901b7bd00140800679002d4c80060293a8002a06b224000a080a18d0004b0805452d6880038080eb31000398800a0800065080032915203500021080400030080015108003fb02f121001e08111a300067c81080801ad721e2848042086627700005080220800f0b0019d4800626bec00044080a693004cd880240b8a9000cc022fa8005e,
  0x800665013c6c81541af67c002c0800e3b01c93c805e03dd40006207eacc00dc2aa56c00f2199ee00070039d80000e080070905824c8078096dc400ba565a000004080089f002c5882580805d3d0062b8802008055630003e8803008222a30013288048080277f02bf48805a0800029080055105f35d00ac26291400a842d8e403840ce9dc00442cf084005227d5a8005c080317f000ef0801683e47c001e081da07000738802c0800bb900cd90809a080118118d62c804808088510001ec8068099004002a0800e210013d8802201a9c400c2029ba00028081390d000db0802408006531ad13880380811ef3004cb880040431d0001430f8d8002808055c901cff8806214d92c00580800a49005fdc803208086c3000500805204dab4004808018a700203480120f9108007408222250002c08262d2285c02760837f00074082e5050001a8801c,
  0x52968003c08016a90762f080321e2b84001c25ade400d812f12c0006b78ce8003609f04ef00000c80120956b800ba0804c0100294c816a08084a90134208036cf77bc007c08001eb06f09c81940803605005c24812aac5e40006204dccc00fc080029508acdc802812537c005a080063d1b6480806c41365803060800905001b0c805c77e2ac000408023c5000a74800e080021d056e4080a80805f350126b0805e0800757005b4481b608dc56b000018801e07c1c40080080055700e09c8030051664002e0800c070e68b08012081d15b0002c4812e081618f000a108010082ef570002d080720ab7f8900000c802cc95b7c009006c86c013608095cf0032588074275500025e5cf28401801323dc011808004ff00663c802a0801d35041dc0802c0822ce70002d8800a08016250014c480120c4f50009e3f4abc0028060dec00961261c800fe,
  0x801edd005cd0803001d0d000720800ce3005d3c80209ebf84012a08004bd006b88803c1fab20004802ef50002c08032b7001e6880ac0800d55037aa0808a080154100171c805c0207740016080430700a158818e084d02d000064821a086577700022881fa080236b0015ec829e1cf338001a08008db01070c80040802a1d0009cc80180288b400020802cdb066f08802a0800cc7070ba4806009a594001e080289f023f38802a08f6c4700001480160865ee5000048802408000df0b47e08054061b18005c6212c000e228b05400660800e2100cb108038bfa9400078080064d06017081e40802ba3018888807a245bf403a00b22e401d6042de80096084e85300030480167ba0b00036273744005c04485400540616cc0022112bc000200800959069c8080040801db3000858804a0e84e4000a0e11b000020802b6d004b8c801c08016eb02a81c8066,
  0x1ead40042080283f0138d883480806f0d009a6880d4080001708003df289e7100ee080028700b8a48048080555b02fc4c810e080011b3d76888014080ac15000320800a080f5b10003fc80840803ba50020348192049fe0001408350510000e88030065d98002408000a708000ef02a371004c6aa68800f00801871055d88801a15e53c003020e364001e1780280024080040901df8081306031e001a002b6a000180800281036cb0806603dcac0138791d0401f0023ea40078087a13d000024800e0800151013468802a816194007201bb90003609dc84004608001f3026f2880620810e1f003304800a13b78000440800cb54ea2888034080068333e910801e12e814003c0762b4030e4eb0c0036608247150012648006556528004c286e30001e1000827011064803208005ab18faf0802206c75c007821543c002a08000830551b8802c0e90300010,
  0x8002e740ecd880a808044170005e880029ba784006c082cdd100010c80480800337020e34817208e933900001882c4081490f001f8080021ed25c001e01d44000f405c088011c07372000a64c90a400141a533c0072953018006c5d15b000780803f65010400801e080069d00aab4807008015c524d5cc802008001cf01718c8024158d1c0058080594500d1ac801408316e70001c480782fea140004139ddc005a29d3780020080091d010258801e0801849000bbc802808012733fff9c803c0ce2ec004421b2c40012080b2a9000a28801269451c003c08012d101a924800c083637300042480580802f2900105c81761886a80156082cfd70001c4808a1a4518000c0800035701a40801e085d01d00004c808a1183f0001008003b903fe10802a0800449c3003c802008002810882c4800a01d658003c080d4810009908024409f68000208021d70bc08480ac,
  0x8001b10156cc803e0242c000120802c390020a48040080095504b3cc80aa18f0f8000618a5340034d87df400c008017f500a4ac803c080239504353c800608001610dfcb0801a02723c004637b75000180800fd300cf6080ba324d1401fa08005152446188220080062b0b8ba88038080016153a7288052092c4c700000c80202f1c1c000402478c0066080236b0447f0800c0841135000048804e08001eb5d1ac4810463f5ec039c0f3e9c002202fcb8003608013eb002b2c80420801b6502cfe880142360c0002408553c1000038800ab6849400181c3e6c003604f758000605c73c0092037588001808001bb08003fd020049004c080092f002070804208000c103d02c80720806a6900ac38800ed5e23c004809f7f4014e080004706af2083600821a4b00036080200800043080014b04772100040800de7082e7880361b9c3c002cb2750400060805639000ae88010,
  0x8016af00701c803a0800b7b009090806e0bc794032408005a77a780c80fa1ac718001e27201c0006c32c70005a08026d5000d8c80720843d8003c01fb00002408019c7002a48805417619000488bba800008080013d08001a30130f1001c0801aab04099880360824db700114c826608004191328008004022fc8007e080059f06ddc480062530b00014066bc800040830f7d000240801e1e9774001e036be8005a080139f00681c802c08ba2bd00001c801c0803995000834806c0802861003fe4802c8333540010080120d00357c800608024b5004de880240800089080034701b1210048080001d084150802a080033d4628ac8026080458f000530801010e9f0000208099290005b480520800283016848800605d9fc003c6adafc005c081698700010480ea05c99803fc5cc02000600807e6b0006e08070d66440000601be1c000c080007136504c801208042290004c8801e,
  0x8005150080ac80543fe49c0104080dbcd006ab4800a15bdd8006e0809b270022b480d214b3e800360803740016029f40001e0871e5500003c8048080195101896c868402d0b4000208006bb08bf28808802d3d8000e027ea4000c08000c5046d44802808022b7001044800e08009a3001dc880181b02680096080025f1dcfd48016081ef8300009080620800773003164804e0423b0005a0800ce30378d4803a080078b195c18811a076a34013a08558000460800355005a2480060807fb500061880320800d1f006004803c0805aa300161c8012080125f001a08802208002690076bc824c080bf710007bc81101aed4400d20812af90008a88048080014b3ae638801801a8a8003408038050005a0806208188c5001e348040b98efc001e08001d302df6080b615b5cc00ba080201102c24081bc59b1d80060082fa110007a8801c08004cd03bf70807e0800cc70015fc8036080a29b0002288002,
  0x61d6c00462b8930005c0800347022da8811208002330088d48302080131904b01081ea0803ae5006174808008ff0d900004c83b424223c007601f6680050184ec8002226ce5c002008252a7000074801c333804003008035dd03422480441609ac002208014590a2ae080600800859032160802408016bd0d37888060080010f2fa198802a35aa7400300832d4000c08002810100448012055758001408008050d0fc0803a10c3bc0020080580d008df480c60800a3102548082b837207001da091953d00002c83ee080060d0085808006080012500e04c804808006d3285a74801402ebec003a4e09a8000e02039c003a027e8800840801981079b908006064f1400360800925004f0880089811780010093b2f9000018806ecf96dc011203fe8800020802ec300052480100804b6d01898480a80800989577314801e1bb26800a46bcc30003a,
  0x80281b0026088042080011b01bf1c83e214a9f00062054f1400160800101015f0080140811179000b0880a6080a4270017ac80200801ca50038fc802ecaf3b0001a071564001008003b301458c80080869c9d00002c80160801acf0014a08062084761d00010c80340800b23075bac80809c422c002876524c004808038dd0052bc80360800b110f3858803808023f9000a788036080510b01937c80360803761003e60819008000f106498080ea0826fb90002dc803808000bf4f118c84a2022368023608004cf100c84800c0800ad90022f4800a2570a000c608000ad0af71c802001daa4006a08003290800409017c41001a3a900c004e55693000300acc100030080f241000d10800408c4c79000018804408001af00e56080220408540056167bf0002a0800c315d422c8028080b0fb00591c800676260000180802813000ab08048569040001e1b64a400364194d80068080013900c5788006,
  0x8265cd00047480b652142000940801169009ee8802619787c0006c594e00060d31120001e080016f067a84800c080103f04f8a4805808002c505fab4804a02682800fa0809793002f648266c0e2a80144080ca090013008034725dd8003208072cd00359c80360806c0501fd98802243e654004e7e4de8001e25dfdc00de08029ab08cbb0803208004eb00d3ac82a608014b70d3cc08244d95fa8004e01ca94000609789000384d5760001811b690004c3b1ca800300800529003f78801a0846f3d0001fc80820801cc90c99c0803c080128f004db8801e0448d4003208001d3080020b0935d9006c080138119141080d0080139100a41080180801a6b079380801808008f9001bf0803c0c20e800320556240286a486f800e0082d13900069880281ba638000208001bb04390480520c2670008a0801de118aa4c80262da7500064028ba80128,
  0xd472f4003c08001fd021bc48044cd2b7400401095e4004e0801655005208800c08000e3080014b014e2100020801acf00182c801e0803ec5017320807e08004e109d5bc807c07e24c003008005990159fc806c0800509003264802a060c60005c4ae6b801000800043080008b3f2d4900d202880c020c081d6f900023c827005a05c023a0825baf00008880ae0809d3d005e7c82100346fc000412360c00420800161080018d022fb1000c652698001208008e100747c80de08381770000d8800c53a600004e08005a700671480020802da904e4a08040080032b00fea0800c080107b0a24688030c7da78002c08003fd00ca70801c0ce478001808052db01b22880564b977c002208003f500b8c8800e097c240082080004f08001f3052909004a061c340028025a34016ea3c7b802220e4b340024080049d1e13ec80e601a18000b2080017b04aea4800c728724001208000836436e0802a,
  0x3000003cdcba8800e0807361000af4810082a4fc03c29dbcc8001c0802abb092910806004d250000608a9cb500003c80120800347275a00800c08008ad0019c880080801915002068801608002770087b4803e080092b04063080c6080129701fd248370080341b0236f48002630140006c08024a107a008802a08a868b00005c80f682cfe8003408000b501f2c0801e82ab2c00320fe7e00094021108001a08ea58f00005c802449cfdc0076080016746d67080240804205031f088008093e7800100804021000468803646b72c005a080010701cb1881aa08002f90513cc810e084f8730000d88504ce5b00005c08029bf046aa88042080672700b93c801803c3f4004e0801529001358803a6ca6ec007242ed60002c51de68007208022e505b6cc805a0b2010001208011ab000c948030034fb40006080fc4f000260801e0255f400365a7e080016321144003c,
  0x3f278000c08026dd000890801c098058000208ff24006a080291105598080840800a630589f880a80804b7703430882040359a0003208cb34005424cddc0084046dfc005a2c2798000c1085c000120d8fa4003609251c70000108040080370303ae9080142b5068003615f2b4003a01a1a80044083e5b50000e0809033ea800378d8fa90000a0804c33003ad480780f69b40080080017b039f8c800a08002dd005658800c182220002a5defdc010a3ee31802b80806d25000fb881e60802a01001d24803a0c409800ae0b490c00260425e000460800c5b0047f480081b2284002278f5400012080654b025314803c02c9ac000e08001fd0149a8802e13cd4c0084759b4c000208001c904a4a0802808005d50037b080ae08023d5000b4c803c2654ac00180e162400260800053064f00801c,
  0x805b4900039880760b856c000e11557000160827df900009c80fe042788019e0802969014dec801c080151100120c8012080955d0007b0805c08020470016588030985888006a04362c019a08005090718d0850408002e322ff28801e0800bcb88c654800a1cc18800060802a5f0745448026080116f42e080803008049190006e080520800b3f00744c800cad478c00122ac8400006082952b00060c808609f658001e16d624001c08003b900623480d2081c4a7000ff08008080001f080022d12a60100460801ebb065a848048071304001208b15b90000c08054080160f0258488050426848008a08002bd0434cc80f4080103d2be65481c851a3ec02a0080413f00044481ce08002e328d0d080500cbf90002e520314003e0800aa906f638802e080176307745480d4082bdcb0001cc809a0256e0003808023dd1202f0804e4dc1a4002404f70c00a608005cf0111c08080080007108b3c0800c,
  0x2f37800160804705001b3c801e0800347986e50803808007370108e080820d920c000c0a09ec004891647c002033f0dc022c7016c403c20a6968300000881d2055e0c00a20eff10003c01a928002c08002a1017aa0805e1ee1cc000c08002cf080065b00c685001e083b7f70000f080660800283022b548014082d4bb00095c801e080015b0e12608084cb1248000402ee300078080096b1119608098ddbf30000a02619c00080475340028080020b29cacc803e44b100003cc88958010e1f5fa403400800ffb007b6c8008080147500c72480160489f0007408004fd02f708802a2a43c4003c09e376d00001480e40801b4100331c80161cb49800780800eb115817880bcd6186001680803605002d1081320819fd500168480d6080006103ef40800e56c4640016afc1b8002408003971db050802a08166e10001bc802a39e0880038,
  0x3be34004608000c705f2f8802629bfcc007e08006171ca560804c6bdf78038408009230c3f00802c073c78000457af2000420800b6500264c80448cd80c0136082de11000978816e080268f006174830c08029c301c044800e023978003413c050001410ddb8002206132c002c16430c0006077da0003c08015250074a8803608005930051ec80120c7c18002a0800035d07ef480062f3818003408002090087f0800e0872d40006080228700b4c880220804ecd000cb48068080f7bb00041c802a70d78000460800c9529b40481c2aefc9000cc1178b8018629aa7400ce2fbd90016c08012c1015b28811c047a2000be07a0f401be080003b06660880120800337005ca4801e0804177003658811a09929c002408938c003a0800493132828801408002e73a6750802a080279d00062c80220802ce1001668801e0802033004fbc8092,
  0x9942b4000e5c0678002a080078d00490c8036b1068800d8080166900f898800a080015b4b1c5c80360803661007b788014279f4003581dee3000aa08081050002e480f4b2dfac017c027cac01080805219001b2c817409b99c001c155ab4003c08357ad0004a48018511bcc006c08000a715fc0c80120812aff0006d880422ee114001a049b100046080d7a70025bc80120cc72000503a8e8000540e0f18001e20f63c002e0805567000cc081bc08041b70139c8801a083e2a30003648004080276d00069c800c03c7d4003201d95000427dc22402628f635802648f4c0001d608063ef000cac8052083576d0005708012080013341ff34806008002650160d480500800dd501436c802e080031d36fed0805402338801280963380006080254b0097f4808e0800f590018f08050080079f09be70802a1990540018282664000c,
  0x2a4af800520800b8d01028483f001e0e400c2040d50001c080007f080010f8dfa69000e11005c005808108eb0002dc800206f0f8002408000ad3242e0801e28a71c005211cd0000380802ae3015f508004080c211000828812e0800e5d02b4b4801c08574c003203ffd0003c0227f800060806c7d007e7480289c209400e03c988c004608011a5098010801a08163d9000cec8028bec2b4005003db34003408080f5005dfc800808007d315dd74800602bbb800100803761027a3880fc080010108003d1012ab1009808cf6a300008080be080412104da248080080aa5d000d9c810010461c0038d3283c010cdb5c9405a00801b7f00087c804408214ff0002bc802202f2500068080031da81ee080063a90c4008804e08400140800fd1011b34800a080490d002508805c080066501ceb080128d746c002a08103210006c8802e08289cd00081c80060800b9b008010801e,
  0x3fc348000c022110000c080c4610067088044080090503e950809408026ef01498880cca2489000c80800161380840805408087c7001ee8800c081479100028080dc080021d9cee3880081cfaf800240576b0022e42daa4009464727400544ddd2c004e0840f910000a88042080334100045c80c014409c010e087618005408004276847e0c02607378c0028346434001a080a6510045d0804808001a52e0b8080540805aa1010688800a64fd4c006c0800b5100410481ce140610031408008bf1bc2f88010080430f0009a8801a08000976334c4803c07160c0040080062b01f674805a08014e3027d9881d0082f563000068802a7b7f7c00061a11e800780d10d8002808011ab004f38800c0801f1b03b070800808000bf03afc0805ea0d154002606e63800ac08005171241a080124249d400b014b244003608009ef11d3d0801e3d9984007e,
  0x8008cb0849e4805a080010f01b5e880482e45f8002c0c9230002806c720000c4f6668006e1b8c44002a0800eef1ba0e880120c4b44001c1af6c4000208006d300e3f88064080048ba79e5080180800b15857c40807e08000473022bc804a0802aeb019010805a077c0c0286081f4630000f084641bb5780004080636701e72080147346d8000604dfec00240803dbb0004c4801c080064d01f08c8072080072701852880440808495000280801e0800ce502443c817e080052f00fa98806c2c10f000020803c1f00884c8024081bea700013c8054080387d0005a4801009483c000c087cd7700003c804e08009eb152a7880380803373005f48805e08001cf03d76480180800de50037bc8024027e7c01c2144a8000e0062e4001860fd81c017208012b50a2cf08020080e2bb0041308060089eb1b000050801e15db1401f808000ad1759ac80180295ac000a0800c5f040da0800c,
  0x80074530a7848046080045508a780806e028484002a4c8e900040080039701b390801408040a301eab8801e080031d017044804808061e100251c800403f93c00621475b000520a67d4f00000c809608000ad06f3c080a807023001a00ca69000ac080006508002770c4429021208008ef0d000c823808016af025e3c815e257f18000c080562300feb0805a080512300035c8030303e440004080844700069c803808029401c6280db8005a0804193001e548044080043f080052700b7d5004834573c001c0804a8700317480080235f400ac080138102ec5c8002033b68000a29ed4c0012080152b07f53080540cb2f80008739a4800480805eaf00ce48804cb77f50004e0808bd500342c80560800dcd02805884720800a850018e482600803ec902d1048166085ea1d00019880140802f8300e210805a0813b1100092c80221e75d80038058d48003408004cd3bb6e0801407bae80016,
  0x80105105db788010c58de8000c09cde0000208014bd09199480d80801b25018cf480041170540062063aa0003a0824fbb0000b480aa08008a5001b5883ba08aebcf00002c801c0800095080026b02eadd00020800a670106d8813008003f507600880425a8364001842216c0098c5c3e4000c081708d0005bc800a0801b3100aae880b6080074b1c817c8064080006b172a3480f808023590ddd048214a5b4e40006080074505bc20800c0800c0b99b6b88014056de0007e0800233184d84805408005db00a3c4801c08079b700173481200800d0101ae2c801a0800359312d90802e35e6d4000e08840bf0000588004720b70003e52579c01081d0b2400f46f9cb403c20800d850096c88012c85084001031fe6c002c0890b400cc088214b00001c803a080cd250002d080e405b5d80290081070f000f3880a60b3fc400360a6470000e0d048c001e6ac1a80036,
  0x80b2b7002a988006082705900013c8006080149906754080220802b3d0046ec803229951800ae01d29407500800aed05d79c800a042ee8004e120b1c0066080003b12c120805a0802ec100cda48006080697100492080720800d03002cf480745aa384000a080002905f280805408005a701cab88056c2e804000402a90c00180b4c5400180804603001b9c808c08068e101457c8016080406104a5808018049050001a080007f0800209033ba5002e51dec000261e9adc0034080137b09b154800202c6d800100800b0308be78800c2b93500008b72a400046a7f124007807aa84027804a8e400d6a380d8007408886c70001408082080020b06c2dc800e03e660001e0ee72c00d60687a8010e096f24021c080044f014fc481b00800d790641f480d2080189b015ea08008080005926e87080060670b40036080096b045f58805a080e0e30046248006,
  0x8b6a5c001e0800259019268802804fae80030080b387008c88801208008c3104244800e08001c10441988004142a7000600802351001050801811c3a0004808000710a203080300801b7f1786b080180e0d00003205f9e40010081244b00018c80a208000ad0d36088504080096b00b610813eac4544001a927b8000822707140014084517f00007c800c457324001627a6b0004808005bf07ab808134080f2ff00026880120800b0309743c80160665b800620575e40012080079f00742080281034d00036080540d007434822e0813faf000258804a0814243002354800608037070004d88018080083308bf4880402ea628001408001a50e8f9080402c469000d8083365b000420804a08018551e176c804c187e9c0002080cbd1008110801cc1e8b800f208001f700adfc806401c50c0122080dccf0076e8804011cb980014045ee00004081aa7300013880e0,
  0x3d0100010080029300f69080120801bd900152480500cd1e4003603170000340801cf900085880a43d23b0002a080065b017ee48012080d945000148800a09326400860808c990003b8815c08cf0002ac369058010274b4bc015c10375401440f8b1c001e0a81a8000a0871d5500005480b41336bc008a08fec570000488006392fac001a080119b000ea8805408001cf9321b080700806ccb004830804a080958f00154c801c0805683001434800c9870b4008a08324850000a88020080acbd006d1880760802923000f0c804e080609d001b30800c086c39b0000d8804208075eb00027c8024088373700008480ec0fe70402c40800bdd002dbc80ac41feec009e080629b0004e8804c08087c50004e0805405077800360365f400080800ad9001aa4808a091fb80034080076143bc0080309c94e0012612f984007a08000a708001b70563e1001808016130022d080f6,
  0x8039ef004cbc803c08007c33522fc800602e0e00012449d540018080004f31b51c8080080120d007d3c803694c76000282a3f9000120221ac00c00800a8b0287ac80240800dd3028e24801806a2b4003858a49400480802d9d0009a4802e08003a900e868808608000df029adc84605f02ec023c6d7c44000408002831c29b4802aacba98004a0c47b400400801b590f333c803608016ed01111880380825ec50000f8800c698c50007003e1f0006208020330039bc803c082b11d00008c801c0809ce3000a2c800e0219400066026254000a133f20005408011a1193398800c08000591eaaa0804e9a083c006610d17800f2080079f20242c8102081234d00145080a20824d630004b480ee080009d080012503f931022e0800c2503321c80141e44540084080258d00161c809a080163300669080d808009f70029408246183534004e080035500ddb88072067cbc0032,
  0x319ac00b20800e09778020817c0849c57000088802806793800240800a1f00cbd0803208001a50800305014cfd000a0800025180318827203463400761618c8016e4d3a240014038f9c006c08196f30012a4801c08300350000b4800c3c14f400d40d0e4c019e080afd50003b8811e03051c003208604f900018880100800841003c78804851cd08002603028c003c03e38c001e0833df30001b8809a0804b0700c264806008168dd00021c802a0da6a00056080501d011c14804008038e1010a1c80b608006c505496880101a092800269f4a24005a02e9a800f6080033d0de94c819e1fb68002c8070530002c082f1730000e880040662700048080000d80bb0080d408f4301000038807608000b503be5c805a080022300697880140800a2101f810801c08005810838c8804808065e3000e88802a080017521a3bc82540815b400ba07f528000608003f549550c80f4,
  0x80780700f920804205e2a40154081b27d00092484da08035bd000fc08042096864003214b8c8002a108efc00340808699000d748002056368000a0803581001674804a589c70003c08960df00009880160800611012264800208012cd008ab88016082448100042c8096024b700068080025f0566e0807e0418e4000607c1c8001c03f720005616fedc00960804627001fe8801e0a757c0060080108700710c80d608007513c4620819e08112910034d481e6745f38005003e218029e080106923af6c819e08015c1289d4080208f638000820573b4003e01b700002a08003b90052b4803608007ed003dc08022095ff8f00000c8074080148d05e6048040080083f100f148026080035f004cb880340825ebf00072080083e1890006c1539b8007021a45800680800dc72bf478803a06c11400080800469036664804806642401840842e0900003c81f4,
  0x8004810102e483f6080465d0456d882ae2bc72c00040800cfb013d7c8020b0b7240048465fc4002abc4bf0000a4d3d9c000666b9d000180802507072300804205786400082c407c000c08e62db00001480960804601001478802a084aac006a047a00001a08010bb001ae4804c082a2770000b4809e0619a8009a081b38500194480aa080060d1078f0802a3ac8ec00dc081598f000114841a05211000380801e95141f408036270e9c00d202149000060828729000c4480b40696040058080f9b9000fcc81920801271001d8880540803367054540818c0851a5b000078801430c28000480800293068e908006b68ea40006c37ef8001c080175d0071a0808015d060002a0b1a3c000c4bb8cc001c080134530ab0c80260800fb5001bd0802a440e54003c080055d2811ec802a07c8700046080061f0155348008080ed59002da4802a,
  0x39d550005e34f11c0008080024b0369948042753e800016080c3070066e480360801e0b00085881140b8ec0000210c54c000608000652cd0508024090b95f00003880127c02740006081279f001318800a99b76c00780800b3fb4018c804aa62fe0002a08000c110198c80640801381000f0c806253a7c0002850673000083b4b60003c08013490022d8808201c23c033e019f7801ce08000bf016a0c82e20835f2d0001b8800a080183b003bc4802c0802225005dec80281b171c0012055f680074081940001e02432c005a36aed000180395e0000a08004c10356f4805a020c2800980829da3000188801803eb18000a080035934e654803c02091c0020034abc00480800469008dc4802e58bfc00024081695b0000a8806c04f2600030080051b021fc080029489f4001e0860755000080809417293802ca,
  0xff448001e42d4bc006a084b1b100004880420816997001d4c800c080007f09510c80426d2678000eada13c002e1c9320007e080438d034c8c80420eeb60005a0800e950f14dc803e031b700006a88bdc0046080563f00b628800c08001d32a37808020c53fc000120801511004c5480ae0802b6900374086840453e800963d8b5c00340801b7f003ef480180806607009a448024080039702e53c8006080132d00c8a0800c8a89e800140645e00046023d54002408000e538bfd480d808700f100002480240d60ec00f0132c0c00860802ed3000a48800a081ca510008f480e40825097000ccc80020ad0305000008801c0351900038080296f01726080ba08013eb001d5c802408040b702420c803c05e75401ae01f95004620805d1701f4ac81ca2f2448002208077e9000a4480080801c45001564801e6acce800100800a750feb98800c66df500050,
  0x6956c00ee0809efb0002b881f4c26380001208001676b8f3c8058080368b001104803c32e8cc001a0800ad9022c008004080006718f25880965113ec003e0800551010630801c01edf800060381fc003808030ef03df048064080007108000c14c60bd003e08008410105e881f60a518c022a0800ffd0021f8806a080305b00c57c803608050ef0006a8821e080167516ea7c807642435000a208085cd000384803ebea0b0001c3cc28800081b2d68002a0803653003cdc8036141ea800180a6688002a01c6240012080008303664080c40485b8005008005db01140880fa0c0c6c000e08000e30800251016479001e0c4cb2d0000048018092da8900003480460801105003a508048080467f001c80801808011f50e44b0800e082eea10002148064486f3c0024038f64006608002572ce638839c1835a0046a0800c6d001954810e0805e2b0174508012080588d00196c80104d23140032,
  0x1ee24003a080116f0ef1a8801a16fab400180800a3907a0248042021260012608008150a44c480820802db5009f90807a080102505c954804e03710000660310c4003608018fd007838808a080b03f00ae9484800811c1d000134809a080007105dd8081a60803fbf00a0dc80720803ed7004cf0800a080004f080028d08d085003608005d10f10b0801e01ce54006e01dc9800104f79b8004244eb84001e08001e70124f880900802ea500ed788018b8c7b8006e0c92bc00960802ce3011180813008001b1080026902e261003c080165501bb58802a67ccec00861201b80034080002f080003b23e56100c8080065b00299081840800527046158818c458190014608005030051f4802208000f101182080243517680258080002b0d3ab8800c03a530003808030fb000ee0802a082803d00008c803498ea640056080108500518880240440500030080410b00107081240800745002dd8810469d180001e,
  0x8011470328788018080069d00360880a60800755002154803c08146c5002f7c81b20b7e5001da08008cb002894831e0fed8001b020cea0006a08002a1031ee480c039579c000c01dcc40014080452b017fe480162878e0000e082a0b500016c8034a89d14002c049114004c08072190003848014080d32100015480463ca66800120c7464000232d7f0008208114f50006cc800c08001254d53ec8038081853b00037c800a03cf300006085f97100018c80420801b830014a0802a02345400aa2481680034d028d0003608139130000e4803e5d48c8048a8a54b4016e0282480018089a7800560800cf7008fec805a551b880018928198009408002c500cb7081c20800c77003804814407e30c00180800623bbc55480182e72d4001216c380002c9199b80078691408004e081f1f9001454801c08012fd0288fc8014,
  0x80006b080007186fc4103900805675000720802654388c001c84faa4003c08331330002c4805608000c10161088006557cec002a080d1870012b88028046308001408028f70e8de0808a08062ff0017848004080025900d28480500800a8b27226c80182b1e9c00a01cd604001e9636a800021bc6640030086957700002c8006,
]

theorem S0 : RSFrame.seg 52999582000000 52999582999204 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414514000514510514554154545514455554414515514115514555555514115555545555515555555155555555555545555555555515555155554555555555555555555155554554555555555554555555555555555555555555155555555555555555555555555155555555555555555555555555545555555555545555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999581991808 0x0 D0 7614 = true := by decide +kernel

theorem F : RSFrame.finOK 52999582000000 52999583000000 52999582999204 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414514000514510514554154545514455554414515514115514555555514115555545555515555555155555555555545555555555515555155554555555555555555555155554554555555555554555555555555555555555555155555555555555555555555555155555555555555555555555555545555555555545555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999582 * 1000000 ≤ n → n < 52999583 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999582000000 52999581991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999582 <= b) (hhi : b < 52999583) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999582 52999583 RSData.cov b hb hlo hhi
