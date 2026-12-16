-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999696
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:39:01.083682+00:00
-- url     : https://prove2.me/submissions/e61e64f3-0856-4559-aba1-4b800baafccc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999696. Every even n in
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
  0xb7a1d0008008013910197f080967234e401360815c790007388002080c1450023a4804208001192f9d10807052683000143bfca8002408020ed003140804c08114a7002dd8801801c038004206fc54007e844518005a1000017261bdc800e3fe21800100804751000d9880140801367357aa080400802903048de080ae0f345c064a3dd890015408175850000a8813a0800161034ad48028089394100006c800208004930501808024080434f004088803001bd88001630000035826cc802c0800c2f27f91c80b8ac347c000c07ab5c003c083578b0005dc803e08d6c690000888030317c48001c843840000608008410a6524801e080f79f0031988038096912d000028805212f6cc0024080051701dfac801808012c10093548002576aa8001017e1e8002c0982c1d000010801208001e701e37c8030080f8e70001f4809a0802cb300055880420801b6b000a14803c0a9efc1622,
  0x39e87400189d08840026080bf4d001370803a08013ed020a6c802c13a9bc0004080f5cf00156c8066080004f08000c10420914080080079f012950803408258070007f8802c080010102e3d08036027b5400360800f950b14288006080110541b114804801a23400840800a7b00c46c800a0811eed0033c08030bd8760011a1d2fbc01c408003f5040b5c80722746c007ae08039e5003aec8008061c0c001275be30001201cfdc002e080326f010d708006089fb6f00003c8048070fd400020800cf10ee850805e080179b048984804a03b2c00012095b85d000014801608000954170f080380802f05028900803604ad7c001008001af0a2a8c802a3e43600012047d8400363a713000a808005030120c08002080036d027d04805802b23c0030c48cb4003c060b64001e10087800780801bd7002c2881880802acd08f9a881c20800853a2c52483ae57ff380034,
  0x813531000548805802f7d8005a4fee9400c608004d52115a883da04d3a4000608001f3066b98807c4fe2100014086fbe10001d88004080329f08dd2080500801297001fc080cc33f898011808234d1000888808c08002dd036da080580801ca504c7708008aa2be0000486a318008c4e6c800042080aa57000b6c80220832f8004202486400660801ca3000ac8814414292000c801cd300010ac17f000124ad90c000c34edec00a803801c03cc30d5cc000c08000e303b79c8092023fb0006608000a302650c802205724000081b5b10000c08019db0135c880301898d8000c4bce200024c2c3d8000a05a2940030099594000c2c5d94011a08006ad00b80884a41a7930005008010a3001270800c17102800280800a810103088026080215f017e6c801c080033b02ed7c80020b5040000a,
  0x9f236c00241ee71400e211cb0800685aed38004608002ab03a1f4813a2746b800d00802afb006978807a293884020a0805bf1001930813e01ac8c002a080526d000c2080d02527800048070050004259471400188a246c0006080446f0022b080080803eef0003e080640803d7b008538801a052e1c000636b078021c08030d10a41a08054585358007c08000e5080034700f9c1005a0c68dc001808007090b085c803e053da003a608018df000c24800cbf8efc003c0800175894c0c83181f3c740014b4b2b400340353ac000e080c133001fe880360828e4300019c8006080bdcd00179080160800047032eec800e08013eb00159880c608121eb00211c80a202c4c8001c0a9da0003c08008230f35288008cdd908006c08810000702acf60002003aee00042032f9c003c082fe4b0007b4812408008bd06defc80f2,
  0xbefe84000e0801de10084e88004080013324e010801208007f77cbe4c808008a323d000044801e14ff90000408000ad0347e8803031c9c8002a0800269080031300bf9500200e90440018022f540054398ecc00460816a770010b0800808002bd1d7d6080481de850007808006855397e0828201b7ac0094138f9c0038080006b080033d027d9d0024085a1ab00013480100800557007cec800c5042dc000c081d9b30007a4856a0362b800300800773115368802c083c0d9000160804622b1ec002a080019108001cd046741011c080405d000478808402af80003c0800bcb00fa28802a080046900f184801c080394102448c8018080032b883c5c8012080047f0062888024a21aa0003808000bf0800125062f51007601aab4004e080030539b0e881d41488c00018089569f000090801a3f7f34003c0c101c001008077b90187bc803808013d9022a7480280802bcd005eec802608001910243e8813806ca48002a,
  0x8000c501f93080160805c4b000624801808002331b94bc80b6c45d88000c08006fda37590810c080031d0a7328801207c284005c0801a4d030c64815c08005b308235480641b5d24000e0815e51000b6082bc080095f35221881280800be90dcda8803c08ac66f00002080c408a753700001880600800a1f01e52880142363b0019010ce3001049f7e280126080044f18f1ac807c080028104791c804208005ab5d21c080240e29c80026080a46900976c8042031fe800300802629001b68801c08acf0004e080022d037fa4807e2b9f980006d2a6a400140805035005f3c80b20800833001ce0804a28456c003a080bf710038b880180801459074b38800813f748004e22a59c00a8080bd8f00680c800a204048000ea88864001c08009a9010eb483060a25e804dc08008cb355f00807c08381cd0001f8800c080025908004fd005f710060868710005c08018350009b880308d33f80022,
  0x80009d080010707263d00020804aed004048802e08001c10449f48038080268f0032bc803a08090b9009ca8806c080015d04137080620801ac9056e0c801e077ed0002416ab28000a01cbcc0008080146f001ebc8028083243b00009c803ea1c1080010080d76b0073c8805402bd1001349bfe18022c0804e170017d0817c0813c1500221882320fb07c012245187000280800011136140800c238e48002008cb480004249ba0003208043b5014e9480704c172400c2084a071000178801c08000ad0f40e0801e23fd6c0002080011b06c4a0804e50ed8c00240833fa10002ec8016080047f00717080c68aeb2c0126a3d2f800920800c610227e480840849d4b0000dc814e01b810014402b6c801d61e46540004080044f00687c80380800e8f007564807e081b0b30000e8803084ac78013605f9dc0044089737f000104808218000057f413080840801aab001ff8808c,
  0x52f980018040758008c0bb910002a63c64400186510ec02920d1958006202fbac005208009c718e880803e080483d00cc2c840208003470f500080ee08003ad4dff64800c0802239000fb4802c06e7d400044183ec001e250a70000e3867f4005219d0d0016403a0e8010c0c4530002a1f953c000804271c003623cf00000c08045bb00621880460800b3f204ce480260803ff1046f3080ac069828005408003df07be708078976c200050080010f08ab8080c40813019000198808c093776500002080a60800a130241bc802c08213cb00061480d00a992c00e60802cb306eb10805a0802e2d000fec838a1d5d98000631754c004e86b360001c0802e01000528805a08180ef000474804e080030515f9d88032080114517c1448070156bac006e080003508000c5085f4901c004723800068ce2fc001e08001b1080050b016d110132,
  0x94b447000010804801c520000a080048b027114800e4c151000420804b1300968c804e6d697000602fc7b0029e2ef9740006080024b00a57880840800f5b00e580810e293c9401c808112a50019d480187e34ec003c08000e31c9d048012d7e8a8000c08003010083d080081d5e200090080025900df408006094444b0000148036359f38001c01ccb00002029b3c0004081a59300023480680800047353ad483c005c2ac002a08060cd01e860800661b5d4001c216714003c0802b5500e67c805c080101f012c6482a6080006731c8e0832a081b2c000601f6c0005e080404500c12c800214ed8000286cd590001e080321d00ca448084083418f0001bc805c08003290306948022483990002a084cbe30000b48018080009d08000bf43acf500120f68e80012080011b056d9c8012080b2a90003008042080011908001df18acbd00420800593009df880501a21d80040,
  0x80003508001c10502810054955ff800ce0e20cc0004192474001808001b100ce3480020801607002300800a08103210006cc801808000a701e63c801a948ab8005e08002bd861f54803808000351bcc7c80ee7b9480001a5b9184001c9292a4006609009bd00001880363b529c030e080055d02ecc08004022c98004a0802fcf009ff480360805c4d0090f8800c58d6e0006a9d71b4005001e26c00a2080e4f500519880520f347401aa08002f9011fd081b008003c714f8b08078021d20003269d1b4000c083d4b70004cc8064233364001a0817fb30001b8806608011812771a480169518d00012a182e400bca5913c0190347c04011605eef8005e4ffddc00140a2ed4003408017231dfa8480120828a8005c0800805005ce0818ab95d1c008c0800b23006254800c142c9c002a0eb058003a0807121000b7c8152,
  0x1dedb0006006955000462b0aac00540803f0b002c6481940606f40138054b8c01a4080037302c1dc823e06eee001fe08df73b00002480260753e8006c08036b9015680804008005cf00ba00802408af65b0000788032076bec0052188bb00006cf144c001e0805435007db8802c813310000c080f529000e18801e4c1294011ecd1b800008b63b30001608018710b4fb4804ac2d310001e02794c006a0db060006808025ab01e3508054080a09d00140880e808002a1319728802a6d8744006049cb6c00480800e9b1583948036c7e498003810e7580252084e7a300038c8196080015d0800185066199029c0742100010358e90004ac3990400060802737015d70803a5bf01400480805d3d001e6c823008005e729a56c80d608001151ad90080140498e80048672208000c0ba790001c0e1bb8003c,
  0x801a8700e89880300893295000078804a0801de100127c80820c39c0000808005a70265f08364080017f1fd088806808b65803a208094c3000c148010080006b08000b3630025000e0b74e0f00000880040824c1f000630801eba3fb4000234ec700012080254b0040ac802e08670990001508056080034703037c809ad864500012d563840024716cc40006080018501ba6880a40906d000280801273016ce0816e3e766c0026080892d00146880a6082266d00006c8032169508011809314d900001882b40800be90057d08004026058008c1b9cb0002208002392a07d4813a2d8af8020808000b30be5a8802022380800542729e00010d17c000062084b93700009480840803db500a034806a03b6a000141c4378007008002772e6f68815c0a8a20002a072ef400424036f800420b05bc004408021e90f769c800a0970437000018805608028c10030dc8006,
  0x80011903da40811602a39400700f3c3c002608070c7003e188024080061100d120806008008dd70bca080462349fc0036080092f066318803805d4a8005e03084c01bc08082070037ec8414080d459001704812c0800d8b63323480266aff18001e1302a400180800e9b002a34806c0800869002e3c80120802a9d03fbb08012592bc4000408016b508492480301a412c0078080038f00614482d20801d41014630804c0800115017898801e2b8e1c006008007f701353c800824b81c00ba08349010000988010084b03b000108801a08009850042f48012080033528f720807c08005db00c7f8845e0800c6116ff6c801608030d70006008048085ff710002708006080c07f006edc8084080017f080036d01ddfd0032d64998008e0804dfb00275480062ae6d0005c0f9db800d0083b0800aa0801d3900544c80e8080267b002a54803e08001c909b97880300814f95001508802a03adec004e0214d80028,
  0x549a08008c01fde001ae2c931c00e02930a40028080013db1a32c80c00ae2f402c6080028dc460a881720802c81036aec8216045af800c80acf78005e082fc93000a2c801a08023290035d8804e0800dcd03d33480060800d8b0022308046080cd3f0001bc80365564880008080023b043aa880cc06a430002e080274d000654806e080071300264880300801afb005248802809f10800148a64400154080299b0229388006523ddc003646bba0003ecc94e4017208000d308001a304614101ec08001fd08002690222d903b6087b3df00004c803c0805cdd0025dc802a01ee5000541b975800ca08004fd050ba4803e1582a8004c1855e0002c709538004e0800dd51b05e48016066b40001448d408002e01a3f4003812ce14000a0803d33009708800e08004b1004c848196035cd0004e16e15c003e066998000a081002d00105c8042,
  0x8167b3000b4c800208000fb0121d8803c21c8c0000acd0f1400260800f250031a08018246290002408007b5512c988042085ddd900007c8010080022308d234800e0800cc701889880f668cc5c005806cef4001e0808eeb0056d0809808086b70037a08030210c4000ac080002b072b28807845337800f210089400641829c4000608009eb0018c0800e16af3c00240b0ac4002e0800761471000804a0802d430732dc804208228070000b882441e6de0004a08074b900040480460800a1342e1c08578c1fe70004c080078d01e2b8800e1178d4001e21d760002e08042cb04f11c80080d11d40010080044f0baa44803c3cd80c00680253f4006402e7f400380808245000664801007a93400120800851218a30806c080002f08000652c3b99008a08296ed00006c800c0fdd040002025bc80012080b8f90006a480360800b2d008378809c08002831c28c08004,
  0x83f0fb000130804608002ef122e8c810a0758f000120801a89020edc805206aba8003e2f8a74019008016130014f480080800269007774845008607fd0000ac82a608014a1000bb0804c64f4b800602d0af80018080028711161880ae0ec19c003202a9c8001608001c9080045d014c4d001e0800e7d0160e080240800c73052a5880187a0868003c5c22f0003608008bd00356480026e17c00030234be00004080a40f0009a8809e35456c003a05a198005c263bd000a00458d000180800d7901038080120802b3d009a2c80020ac1e750000088010528d98003ec0814c0028080269f00093c80260800d3d1fca20805208183f500096c800c6140c4002404149c002c1392340046083d80d000048803c080074501b54081f408995e10000688190080079f0476e8804e08013af0221ac802a0800b2305e608806808040a30055b881e46b6cd004381506c00042,
  0xc441c00240804945002f948014199754005203dc0801fe95d714030c01eabc032c0533bc004c1be9dc0032080150b1facc0800a08026c3013434800c086e4530000fc80200804b1f0010e480240801bd702015c803035228c000c080052f0c220480462df0780018087d6800780844f8001808146b900010880560d321c004e0800f7f393110802a08095e30029bc809c08000df02e2d4811808005dbb6f97c81b292e8d000100801733229e3080500802011070fd081900805dd3009150808c27021800b408000b321953081ce0801807021b84811e051678002401b8700026823814017e05adf800265b80bc003008005090055b480b40816d170002e4801ed0fc2800580d6de80006080035905b854806cd5eb2c0048c2555400360800511070a88803e0801979002bfc800a08105cd0044e8800c0800f6b06e700807e0801d7103f5f4801a,
  0x145b24003c08000ad08423480d8080008b7754dc800608000290866a0800e0803b7b03152c812c33b374031040aab4011c4a81240060b3be1c0174080100f003124807608007cf005c40800c0868309000078805a08030fb0035ac824e0d121800345195d0002007b790001e080029304fae4801801db6c004002a45c009e04ab7800364a0abc00220800a7b003af8809601fc4400186369e400260804e3500073080040805a01007b1880300802069031cc88042a1b44c00b008a55bd0000bc801c87536400620800fb500269882ec0804fa9000f3083383a8e20010e098c43300001c8034095893b00000c80ce0800de5005000801203427c0042080204d0218a8804c03d2c000300800bf50112e08050323240000c59f3a800760cd11c00680804bdd0018a48156080013d25dec080360800167080038f0156754022080032b4d4c3080120800071897aec8018,
  0x5b13d4021c133f3c000608045130162e080460801bd901116c803c080801d006e7c800808085e10033ec802808156c7001a3480789718bc0002db5378002408001e70076c0800a08073e50103ec849a6856a800d208000b501b35c800a15ec400054080077310e948802008113650004e8800a148c2c005408002e706e4fc801a756358002809304800180805c0f00a638805c080e23d000af08004afc6f8006ea34a04001e080115901a1b0800a030bf40042080094d04f218804e840bf40056042670003c0c0848004c08045af0005a0804a08141c50005a4804601f3800024046c080054080004f02d33080260800503104dc4807e164a5801060803e2300099c80840806673008934803e08001af08003a100ae99001e08006a1006f4c802408021d7012b2480040805bd500057c8014063124007e08002950aef8881480817c650003d8803208193db0000ac809a08029a70007208006,
  0x362504001869c58c001c08053ef00d02c80380800bb919f864802e08018c1007ba8801a516d3c001892177c019e08037d501c83881e4080083f0504c085d802e7f00016080018d09458480320800f4d1cb380802208000ad0507fc802408003df76a37c807208033250077708014578408000a08227dd00138c80360800259009b88800c048210000c08ad3800020800cbb002aa4800602b2c800721fc7d4003008008ad0171ac807608001a516cb78c032081ea6f0006f480160c0f1800260806d310154dc8004859fa4003803104c00180808e7f012d6c802409c0f4001c08022f700132c802a08024d9035160802622bd3c00ca080001f0a7940802c28fda803d008000b3080021d015e29001e08341870005dc80200815065000ecc807e1abc70004208016450048ec80044fc92c00d408001150150f48016022d1000a2080010109bf04802608025d9000ce0803a0666840224,
  0x1db5c008c473104011871862c0024082cba3000174822a2032b8001e080a5dd00029c801208087dd00467880300800101011668808208002571cf1f4815066ad9400f808030a9078c2c801c2ae34c000c01d91c003202153000100804dcf00045080ce083ee030000f48042080215b0da750802a4544ec008a080025f39a6e8804608bac4007a080026b025c78804e08007cd02bebc8028cf19440014080025101778c81300800b11022adc826a0408c001c44fb59801c6080663b005f9480022b4698000c0207d000a808002ef363440805a2b6bdc0048060f940006029b9000468928b4000c08009850b1c9c801e08000ad225510c0140276c80048082f879000068800a0800f2903210c8002080876b00cc40801808002b3016c708010180007108d390801a1fda7400b801adfc00180b01240014080d5130001fc800a080113903b3a08002,
  0x2f1200070080312100978080060802fa500b33480020810639000550801c799a58003e080489b006acc802209e05ad000018804e081d791000144829cc8fb04001608670e10000a8802a08002b37e29ac802603b488007e080103d07cdfc8022080652f000a98811a0802033012eac8030080d70b000264802a08004ff043950803008002390096308002087642d0000ac801008d5f40030ca4214000e080281f003eb0802e1e59f4007e033a98002c08060e9000400814e4d87ac013823a5f4009208501ad000050804808006a3d3394080c6362f2c010c08286af0001ec800e095c80009c0248a800401c2cd80014070a6000340ead98007e0806d730097a480da0801b310daee881a808000ad06da28803e08022e100540480120808461003fc88066a370a4004c080c6b3000564837a080019904aec0800443be2800060852e0b00003c801e0629d00002b1d5ec0028,
  0x81bfa9001ecc81e86f0eb40046080d51f000168806c0801feb008b80810a080045d025154809c1485d401180b3574001e0800fbb060888814c029170027c08016e52b23b8811808015671818a8805001c9d8000c0809e6f005a50801604ce6c005c080009508000c70203ed001c0806989005f7c801e0802fab01f668809620594400ec06f1cc00660be618000a08002810cd6a4805a0819fd3000960800c0805c33002958806e030a3c012c0d9064006c080156b01723c805210e978001e174e4c005a080a855000ee8805cbca650007c1b0168000c080131903ba60808c7e330800be19116c00ea08009c728951881520802ac500fe0c833608037f30028d8801cc63570000cd9abf8001e3d5e9400080809203000ca4804c43af6400380cc004001c08006d30af494801e02c3700060080e50002408017e10055988012634d4c0062,
  0x6631d800180800c73001a48804c341d60002c43c9d8000a080028d56172c8038109414001c080028705ae94805a1a5218000619a55c00360801c330058e0800203d8dc00b808016af000d74801a080882100134880824fdd9c00180801f0f01bdbc803c082d48b0000e4800c024cfc006cce5f5c00020696b8001c08000df08002650c0961005a080ac9d005a2480aa09c069100000881080b5de65000008841208047bf029f34814a080274d0288f080bc0801073004d78807e02fa5c0240080e01d000b5c80600800e1d0191548046080d1d70002d0800e08003ad032e54802e0facf8001808007c3007cc88012080011b07d484800605b1b8001445c07000660803c8901034c801c09e2d9700000c8054a06ecc00782355cc0006362688000c0800a9900483080480800199da4180803c08011c5117048801acf12f400842faea4011a0527a8015001e6980022,
  0x8013af00aeb480b008018d70df9e48076080002b0575e88092080451104cbd480100d77e4004408ade2d00004c8042031118008a080382101450480120b17100012080491900cab480700ba48c005c08005930f803c82c202e47004f8080008908000b31c9081000808121c100017080480800e4b001ea0800a080146b03f264803e0802dd300eb30801668bdc4002418746400181f713c002c080f7e7001ed48052080006112b01080c20693dc0040080141b0019d4805422b2dc0008080041902371c80ae08002c508004e10054e900040fc2700038819da000b205f7fc0020081452b0001c4801857b9fc0016080069d0041a0806e0809f730073b48028080c367000384801404793c001e080032902a17080dc7f294802060800013c9e50c800608040bd047440807c0879c3d00004881b80800c0b002a2881d8080083f29fb0880360801c4b00243c800808527c0058080715d00a6a4802008003d71312fc83ea,
  0xb9ed1000060224ac015819540c01860bc76800060801d95035e1c80340804eb30006fc809c0801813003a1480ea08004e100a878800636dadc0024080856f00a28480500800827052e8c801c080069d00ea3c8006020f7000362da0a400d208006bb1a2ce081c4084388030003c6280102080395b003fd4804603757800020bbb7c5000004802408001bb016084801e6196c0001e08038cf03e9248064080375d002c7c800c06e58c004e0de1c800060808351006f0c803208008ef00546880a608182a500030c801214ef98002a080028308004cf00713500260800fe90018f8820e08000e50154a482040803445001e3c814c0801f97034e6480e203292800383dec98005e6ef0ac00cc055eb4000808034a500062c80a208034570099d080c40800649118d88829a0803235091224819a0804229000400803017a6e0000621aa24005220000056da910800c080b52d000948802a,
  0x832d0806660803e5700da5c802a2785e8000608837c00a60800dfd0e32208014084a24900006880600d11c8000a0a4b14001e14b4280014080861700b2c0803a7a34e400242689bc00a470294c00220917577000018800c1f09e0000608000e54fc3ec8054083c82700006c801208013d500514880e42d03c0006e84b494002208a12e5000060801a1e0974002a080083f03f7e8806404e6f0006c08005c900f61880264162040412080017f0d9e188116080021d02bcfc801005061c01940800259013064820a080010d080055101db0100de082ccb10000d480601302dc006408004090c98f4800c080077907b264800c0800607428f0480020a3d48001e4be83c000a197e0800308cf2c8001a080652101b1b48010da039400320621a0000605adfc00540ac924003a080055d003c48800c0807baf001da080360b45940042,
  0x15bc80000a081be110007748044489b84008e5ba4d8000e080e2cd0027a4801608000e5045d8080020999d40006034750002a080041b53681c80160ac0b0002a1a2b84000622b2d00014081e71b000f28801229470c00660801ec104aee88054082e1a10001308024031ee80084043780000646944400421831100018080163d004cc080f032f36000600278200036058dfc00ac08000b5112bb4840a080634300eac8815c04631001848c7fa8005009abc80018021e3800180804d27002218803617f644006c0b656c00ea080010d0939d0801288508c002e032130000241c4f40028080016108002ab097645004e08000170e040080240833407000468805a08006f10058a4801ec26c88009226f8540076080091d45cf4880020801dc503a2dc807808003e5080042700fd35003402ccac0084030774009e,
  0x80016700b7f48060080658f009c3480e208189d700037880540d4970007408028210e81c88010141d38004429b0c0000a08042730011ac802a08282f7000ca881200801c091ed78881b20de23c020ad17b60002e080022d0b598c804a080444b000970801e02aca4002408000c505d23c80d2080085f001fb880fa08101ed00021c801e0802e85003e588012081fd69000abc803810c54400be0808eaf00c1f8802c08013190e72308108048a60004c08170630002b8801808042c50011b8805a0808cdd01125c809804204c001c08010f106f3e480080810c4004e3e9410012402857800a808035710011e8800c0800f43194a60868021986000120804799000574800a0801105448788801e2eb00c001a080250103237880100800503837f18802402f4900062082957b0002fc802208054eb01642880120800355059754809e0b5edc900000880100800277008d788024026ac0003e080170f00472480a2,
  0x34bf0001ac3143c00120828def0001d88018080100f002048809408002ef008520806c057ca80036080536300251480060801697080490807a721bf4000408016c3016704801abc11a000160800bc31f4304803203a7300016114a1400260807dbd000aa8803c080035b0bcba08070036cc000d208045f700732c828e624d80011c0805f7b00be1881020b24e40018085d0850000a480409dc194000e0804bdf001d68800a0945ff700000c80b60800ffb038d08806a4152e4001802e1dc0014080d4e7000124806c03293c004e1006580036048acc0036085723f00008080700859ca10001e0803208000c702595480041067ac017c0801147001d3c80e208030c70008e880aa02185401e408006790b448c81a416fd94018007629c005a08f2e000c8080f0cb0024d08082097c25700000c800c08000e90f1194803e0809373002a68801236a7cc000c,
  0x38be001a0184c6000460800359008acc80982382dc03c093f65c028208040b7003d60801e080121d396f94802a08002f901acb0800a0802b1300222c8024080671300945c801e0800107021f48800c08119ad003420802005a4a000d03dbcc0001208006f1002cc480180808ce9001b2480d20808cc500d1b8808c8ed7500060084b55d000190801c618b8800500a631800fc3c74e001429564fc029c0ff974001c041454001a0800b3f00a28880100cb598003608006112f106c80b40804be304212c82ac08003775f0e8c80ce807170004662bd340008050a4c004803f2fc0064082164000e080017501000080280800d13057150803c82c308002008005d508007cd002be9004829a598002a0bb004002408070a5000244802a594ec8000c854ba000ea086a4db00013480b80800c31009c6c83f2a3ab18003018dd780004,
  0x8013812c64b080040804ad5003918801a0800013257bb480280801105009a7482d00822f9100047483480e23ec0012080c0190024f08078080003b080006503f7e1003808022730efff0800608002515b2b748012020cc0002e080ec6900246c804a77a07000f002ab50001608023f904d6ac80e008990f100001c8054080289700406c80f4080ffa70001bc806608048ef0003a8802408000112d32a080180f7fb0000e08006b90325c4800c0271dc00360220d0003008091db000c10823aad903c011e0800167080027701e60103743b2cb80250081213f001c68803012442800266d39f4000c82da7c002441405c002a21ea08002208338cf00009c8024084598f00003c80ae080224b02bf5080ce0802af100196480120830709000110802208001670523a4802004364c0040080e4530000fc801a025ec8002e0807bef00021c801e0800b99002ee0806208055f300d03c801608006b91275f080e60800ce59143e48142,
  0x818c900304080025fb01a68800e0719ec009acd4148001a06d8ac00060583a800060801c4f000d0c80300800665044cd4801008145ed000f9c806e0805ca700a010803c345128004e5c43dc01020803cc700f9888066088d30500007c802e0801f390eb59080060800d870018cc8008080335f000d3c8030087798d000154801c177da4003c0806b11000cb480180802fe700096c80140374d4004c0afd64006008024cd0006b481e60839ca300007882702a1d58019a2f197c01de080cbdd005088800208020ef1678cc801c080015d023754803013608c003c08044a1007314802c081fe3d0005a480300800a750095a480c6080008307b7008070080399103786080da08000434fc93c80a80800ce3001244801807fedc0006095f89f000020801e02b574002208015cd00f120803008021d7005a0081b60801549001254803c0872b3f000084802c03b6a4005281f4e0003228d0cc0006,
  0x805dc100078c805a081b7bd0000c0800e136d8c002e08839d1000048800e08003cb0b3864800a08016330013c8800c25440000a203a98c003eddda4000600800101234380800c08004c7004e88802e2bc1c400aaaa12680006080f4c300038c803007f1e400060e49400066080015d0440d4805a38e3c0006c5c9c1802a408004452a23a081341432e800301d3cd8004e08286c10002b481e04dc7dc00d888e68c005e080393d001050808603d9c4004e0800083d0568881ec38a110001c080d0ff008c28801208000b3080058f024b7d00247fd6dc000e0f1330005208011e70031ec802a267d38000c08003b3056c4080cc2ea9e8002a03fe940032022b500036080045d937ff48004080014b408f5480980803c65003fd480645179440288b5bfb400720818f6b000510800610c704005a080201b004b3080540804561006738844c,
  0x80253d0006348058080015d02dc6c80260804031006b5080280503a000560c5734001008164c30016bc800808012b917674c801608a9645000078800e01e0ac0028080b30300260480080800b8d01361c80640800f6b00b76c8002080081500733081000811d8300285083a20909a2700003c81ce1ae590010a1339dc0036044ab000be04779c003e01c08800cc080446500aca081e64d0ad4001008008690ab2ac809008006470290dc801804f7dc00020800a3d004f60806408000c537c5a880140c4db0000c04ca48001208000f1845abc802203f9f0000e39610c002a0800029525800804008012310fb580802608001f320e1ec803c0d828c002a0e2258009c51d51000e802f82004c2d41444012027edb4000203441800220800a210718ec80560b8178001202f0cc000cbb213c001c08009850086ac80380801391000e5c8028,
  0x23c4000aadcc19c007c0800409014724802008000d3071a34801854a0ac00120bcd20000c08055e700aaf880d6081ee4d0011ac8050bf023c004608007bb015ab08060080139f044a90803c08004a302971880ce080263b001324831e04dd200028081752b000c9080363437dc00560801813001e38802208000ef080015d073a3500a8080e915001c5c806808001190f484c801e1992e80094080033b00beb080240800049062508804808001a5046ed88062084f5d700004480180801a350049dc8010081cec700039c80a410cd44011e080427d025ec084c4093b3800340812475002df0801208002a10764c480180690fc00d40802581000d64807808052610046e4802e0800d793cb0b8805a02bb24006c08006c550106c809c415d4c00aa9a9870000a080038f401a24803c0804937014634802608079f30134c8801c080020b09e1608032099021f000014803ad7ce98006814a5d80160191bc80026,
  0x811c17001bb882ee080032b0164bc800a0802fed05c71880601805b8000618b94c005c0801a1100235480c614fde801a4087b21d0000a080640800cf10ce298804e23aa5c000c080195b013b3c800206e420001c0800ae7b4241880b4083ac130003c0802c0b6c7870000088006046eec002a01f318001c097b300030080585d002d3080420998e1100000c806c027fe400960800ceb0024788138d9afb8047059490800a8aa22580018101cf800060808ef7000e6c80160bbda0003601aa240006080265901051880540615c000140ae830500000880220801eef16c9a48042067bf002c408004fd0160c8805008044f9000358805205685c00540800be100207c80720801999001d288032080015b08003fb03a21d401001d5440056080032b17a50880180810f790000f8800a7966740158080194501ed9c802833cb6401b8087b571000074829208001851a77508018,
  0xd2b8a4012213b220008215a32c0018080ef7100330c80500800f530019ac811206a638026408034450024608014489db8004c080002f0f72608008080e131000290804c080028d273ca8805a05ef14010e02f0b8005608010c901912c801e080060d07058080164adb04001a6caa60003c0a6d68007c08003fb01b2d0816a08082430005e4825c5bcc2c00921606000042080269b025904800a0417a8002c10b010008203eafc003c1560b400ae0817e4f00193880de042d740138081e22300044482760801aa71724a0801408004bd016ac8800a23d3fc006e08001150ab598800c052930006a098d3c0014022fc4006408001cf059b8c80020801343005858802a02fedc0004080667d01a6dc805c0808eff00143c81620800065289df080fa0802cff005bbc80b0082166b000ab48016181950008a08027c10069b48032080e0710008488198,
  0x198394000c3c0cbc00b20803a15000828806e08061790070dc803491017c012c8bea5c04c820d2040014441fa4001e1f944800243c2b700084080139f0951f88066080d01f000124801c080003b080006181b365006e01db58005808006f140387880140802405005690800a0285b4006801e79c0058084b17f00008480080a1be400ac081d83900078c818c1b237c006805b034003023565400040801c19002a0c803005838c003c080123100de0c80f00806997019e3c80b01df374002e091043500003080aa212e8401f80801d9f00302c80b4044c2c019e10000d301b09880e4080005308002b3042b8100040800191025998820c08038210026e080acb7b628002a08000ad080016f10722d005a0800511239400803e0802b4b00068c800608c779b0000288064080059f2942d08012080229f00f9fc80380623740094d02e940060035604007a068ec0014e,
  0x8305fb0004c8804208005950092dc8024080047f1353cc805a0801efd00103880060e013c0062080018501346880f408024290509d080983d1200006008073bd00604081b6262ffc00a205195000a8080205f000740809c07f618001c4fc290004436cdd800360802225001754800408351d900039c801e08065e3001b788018081719d000a38802a08000a702ea4c8024080089f070a1c8018080298700c41480540800c9100687c804205d630009c080003d08001152dd27902ba08fa7400d2516320004c08215cb000288801e085257f00009c80a80305dc00240805a010012b48006081eb5d001278801808000710600d8801a08198e500016c814401c97c01c808003a9080064700a5f5013e03dff0001c081e83f000258804e080630500db84800277d78800b2021324001a08001bb080090700a7c1400a1770e400ea0b75b8000c0800a7f6e06408018080015100e2b08024080002b05e7b88014927020004e,
  0x80ad5f002044800a7db860001e080065568e8cc801208001cf08002d700e281005c2c6c080022032c4c001809c3b4004a79f0c0003419fa8800803f4718004208d22c009a0d75e002300a3dc001e608086630077848018080061169da3c800a0800377049ef0807808002770389408026080838f00f49c83d803dbec000a253830007e18711c01bc17ad8c000608007cf07cfb0803217357c003a08016d3012168801e01f71c001808007cd05a69c801a28f778000602b03c003c2703d40004083e389000504803c09a2840006080150b005da8801216c31403e4ddda440078167acc00140e89dc00100802fcf00285c8038080092f00215c8018080051b06dc6480d83f8734014e272ad801ee4027f40216816bf000424ef02c000c080009506b4a4800c147d3400f008242ab00032c800a,
  0x800241b81760801e08069a3001164801489440c002ea2e5e000140800269024608805208004fd00ae3c8020080446f001624801e083dec7000128802864ac28000609d47c000e0825bf500016080100a848000cc0800d8b00850880a4080079d02d62080fc0803e3300386882ac4b5d50000a0800b03004d4c8006080017b60897080c008046d502dd508170080078b20bbb0817a081756d001a0c80a6474f90009c0352c8009819bc88004608019db005cdc803e0920e2d000020801808095b1000fd0805e035a6c004e05269800120803d43000e94807208000b50a5d508002080c30100112c800608001df04ad80803c08008bd005578808eb1135c0060086558700002480240b295c0128080061710adec83160820a5b00007880720804c01000c24802c0801dc50030bc81149c0b9c043c080460101c98c8068081723d00022c801e080103f00ba808048dbe9f0006c080729b009b088010081b1b50008b88002,
  0x3bff8006609222c900004481c0080337900278480080806011001acc800a08012af009c18804a16157c0054b63e04000c0800277009fec807c51c6e4002c0806c6700178c802e0841635000198808a0894c5d0000fc808084abd40054085474001c07d19c023c0e771c0130082850d00096c8090367b9c00842c049c008abd87000056167d34000a501e4003620832459000214804ca85dcc003e0283a800301eed58006c08001010944908010080010f08002f50460b1003c08001e7017148801a02e66c00b808499b5000084803c0248dc00140810ec5001c94806408000ad01ac648068080653f00098c8040586d6400081a24bc003c08026ad0021ac80541ab3f40060080159b02dc44807209c55b3000008831231b67c0078080346301a4dc8040080183700c4bc800e0802fd10358488028080877f000a68800602e32c0014083ecc000a,
  0x80017508001c9109e0d003e0f0e68002e08007790026ac803c5b656c003c08003a91a09dc80540aae44001e2621e8002608006a1042d34801e03aa0000c6cc2eb400d00804a8903ee5c81c419ddf4000a0801393026c28801805c808006c08002f9276b7082e208002b31c59e4821c0800ef907ca4c80680800dc7140bac8012080904f009040802427c238001e080148d206ef48024080047f11e1d4803a0800e7d00120080380801279006e90805408009f7191b7880100800bb900184881323ee31400c604d3b8002a2ea76c018c080002b06507c802a02743800562d69ac001808f43d300004c801201fdd8003c023e60004e27d844002aadc7d000224dec740062080e80f0037a8801002d228006008002a1032da8809e080abb9001714834608002ab0177008134942818002208028df0125dc800608027b9001728800208014b7117524803c0800f470011e4802a,
  0x80330700145880bc08000c70800125024d610004080017f0ad14880e40811f6f002b5080062552dc00600554640018081a6ef0002f48036080007102713880300a92180050770b280046020ea4000e08bac0003a083105d00006c802a082d6d7000138803608001c94391c4801a08007cd018a48806a5bf2fc00f2075460011e0803d73000804807a0801bef03c19080d20800c5b00358480d60840bb50000608114106968002c08039a7032ce081d25e3fbc00b6498fd0000c3d9c78001c08002e7316a40804e08017331d5b3c802c0800f590055c4803008007ed0048d4806409b5bc002a08012970138f0807e0d16dc000e08015370241d880460805c3300cb4c80cc08004bd0548dc823005c4ac00960880065000148800a081423d0031d4805a08027c50e5440800c03568800a2087426f00009c802408001b701ac04803e080016f080017b09d8a101ec70c10800deb29f2401c8080079f004dbc8124,
  0x6fed7c013c080266900239481104a44e4000a085f033000078804ebdb61c004803a50c002c0f86bc00780800a493cdce48046080089f007f68826c13f0d002580806113008ce0801008001f700d9808020166c40005a080114703815c808e0801ae3022890801208051cb002244802a01dbf800a408002d700b75081380801d8700c44082ac0802d1f0b2ac8801c08103630019b0802a0807ced00fb4c808a08006f1023b98800c02c130001a0800833005adc803c5988140058022134005408034c900147c80500800053045b848034080039704d24480ba0800295090c90803008098150001b080200626b000a008003fb593a308050082b5ef0009b0803a080d2c70054548036088f3890000308060558e70015e0804e5f007a8c8276080aa710005a8801e080025708002a500d54d00521009c800020800fa10051dc801c08008bd0462e4804a0809ff50054c8803a0813c0d001134804252fec0003c05dc480018,
  0xaaf28000208001d3080052f014e9500120800f0d0021708048080269b03c4c0800c08d218004252a4f40046080134f0723a8800e3f349c0012023a58001c080035b02292080180802e0d03e430801408005d500a0e8800a8c70b4003c081c631000144800608069710011d0803e086f5e7000184801c06408c0030080467901581c8002080122b001b08807c2660a00006082b2950006cc803c08174fb000f3c811c083ce4006a0804c0d000c30805066daf005f814940000865c1884007e08018b9058cb8806608027b90047a48022080033b00ea7880a46ae2600018031e5000ca37fc8c004202e2480002053c740042080d17d004570801608002330577ec802007eee40046505b480078080bc4500022880302de268002c084816d00017080040c1128003608f71f900005480206cdb64007c085168b00008480783f768c00cc0284940014,
  0x569ec000c080121d0010648010084d5bb00003c8066080006d08000c70e2009004e01d84400cc080444500062480d208af85900003080aa21287c00a0791d54001a26b088002208017cb002784801401ea8400460800b9304017081ee0807f8700266c823e087b4c900010880065fe05c0038849d0c00300829489000764801054b4e400865f3d7000ca1ca5bc038c4d8a0c004e020ff8001208038d5002b04800a54d65000063150b4008008000950838048028029dcc004253a2d000b60457cc0028080004708001cd0808a501d41e83940024080045d201774800e080094f024cc88084080001d108100800a080393d024cfc800e080d58b003790800a84156c00263277300028029e200002080b2b700056c81e4081cd11000444864a08000b51051408070080001d07d820801409dcd8001204d3ec00042e1e4400300e1654005a,
  0x8002b301992c829429eb24001e6e896800480b8ba8007408000c70800493047f91004806ade0011a23b65400ea080753d0044f881ba08000970800185030e1d40b608000c508000ef012f29008a154e4c001e0bed98005a087b253000154801c0905dc005009ada400221a12e8001208026f5024dec8012c4a190008c758ff804e604e74c004c10d10c000608000ef010d28802408007e131ec00804e0233640006157a5800260a708c0046068b800048042ed00042244adc007a6c4928004e081363300116c80b8080dbb90005f48032050c9800280838749000378803008029bf005688801e026ae400b0097656300001c800c08c54a10000148246217658000a0932ac002a5bfdd000a80409e0006668f064003803073c0022123f600014080e837000908806405ce500060080027700a7d08002,
  0x808c9900496481924779100010082e20d000a508048080006b13ec6081e809e930017a08050ef01cc7c80d83031cc005e0802987073950803608000a3205524803c080083f3baad48012081110b001248803201b724000a2d2c10008c08016c307aa08800402a690008a0c4f8c00027d559800280800db77c78f88012146bec004408005db002b34803c0808f9f002d14808e090693f000018800c05043000780800aa9aee22081e001b420026608002f5006d7c802a080085916cc40803ccb53b800b408011d70118a0816802d7d002c4080021d006ef8804c0295500072080007f080011b077c9540060800af1c47a008024080188f0623b88096080066502ad14802c2b1bc4001054c48c003008026b3025a348036080014b080040f00e2c900141b00200034646278000808314e1000508803c085e1d50001f080640810051001bd88024061f20011008000f1bfdb0080763743640144,
  0x80033d08007f7006b650042080031d00f438804e0801c4f09b13c800c0366b400482ade0c001aa06850005a08087b3004e148072a320380010080024b6df7288038020408000408006852d24c0803e4994cc005a0257b0007808015490092e08004080e755002bf8809e0689bc004610000bf03b910803215cb0c001c080f59900030c803c080037102b764802a0804f8102383880f237b81400cc0800ae50246dc86b208017c9020d48805a096264014a08018b9079d4080200dda80001808000c702a7d0802401e80800121fc0cc00240802f410127e480b40800fb300a274801028013400563bcf680022644b5c00360881d9f000138800c08000834b58208086ab6fac000a0800125228180809e615d7c001c080ede300012c801e031650001ed87df4003c296634001e0504600068080c7c1001e708036218b8401e605d50801f2,
  0x8000bf01bb34806808015b500217480120809517000d588064022bc0001aaa4944002a0802ae3016e68805e87ab6c001e080024b0c89408014080babf00a798801c080103903546080140800e170010a8803a080137b0d7424802a2380500062021ee4004808014b10235cc810e1f9400015008001cd0417a0835e01c6ec000208005cf099820800a3f8ea4006610d640003807bbb0001c080006da88d1880c0115878006c080022333264083c203172c00460800e1d0d15b0801808000430d5a8080081114f000120805b8700123480460800751004740802a0800fef09ce9480020829cab0000688006b2e4540016080838f0003308002080325d05ea148022080046901090880a202880c007a5d78d00006082dae7000124800c0801f9d0593e4802a094d8e1000038803408000c108a510802c080082700ef98811a085ce7500008c805a046370058026c67001d008000ad0225508142,
  0x8003b9024e088010100002ba19a488074817c4000120803f37003cbc831c0803929007254802a0658b0004808001cd36b100800609699ed00000c80141aee4400165e75e0005a0501cc001834767c001e0982800032086f3950000748010080067f00b0f4801409cb44037c13cfd402244c1d64016268fe10001c0800dcd7aa318812c0471c0009e08642bb000064800a08003fd0078f080aa0800517004aec8048ab99940024080020b06d6e480420801625060140800a089e6a70000cc8024265674000e08016e109e1f880100224e8001e24f8c4009e080089b0049908010080319f0024f0804a2ab374002408001e701557480aed545c8034003496800d22e1814002a0800a310121e0806e0804d0f000a9c80a6080008b08002ab1086490320080229f04bba880ba0806155006ebc8028065e4400560fdd68001c08066e30009f0802408000650283088006,
  0x8007c3035a8081200807eb9003140811ead37540128080c635000284801098ce5c006c0857f0100014480ba08052a5018be8803208011ab00236c80420806ceb000be080344eb148002408229810009f0803c1e001801881800005b21428c1bc08098810001d08030080007108004eb08b2d1006a0a04dc00020802851000ed880520800e3b002ab480e408001252ce7dc8066080059352adc0803e28d884001208053ef000b60817e0815ac30010ec8032083e87900004080900800c7304af20802808020ed0028b080660801ebb10e744805a08002936e2cb0814a08005e700cbac805408c2bbb00009c80920c0fd00264084b9130000f8801608001eb1782ccc0a8080082908a3e4806036e78400c859adfc030c0af62400a208004bd007d008070080295d0b9d60800808003551198108052899244007e0800e211686308060add5d0003202eeac0064080156513dc64801208051df0170a08030080010d08ac00803c080001d9e69e88020,
  0x80015d00f37080300807f8d0031908070100001f2528d0805029fb3000ea05092c01e634fdf00034080011909c1c8801a935b1c004208002bd02117083ba0820315000124825008008211d577c8072bac8880006049d7c008408036af00327c80260801c451c9738800c080013701294080c0467b4000a00803fd3000c008014080102b0015888018080cd090039888070080e801005898801e080076d29db64809003603c004a080009508007c90226e900040800dbd04d070803c6ffe88000c0222c000560801a89028b04805a0805dad0021208016056a24007e08013c303226880060801949002e5c8054057b04003e0805bf3019438800c055f100012080075700904c809a02236800380800a390f5848805a0817b5d001b1c804608004cf08005c90057a9002a08013190122ac803012aa34000c0ecb8c000c080b1b9002934802c080065507d6ec81c60801a7d00b8e080080815695000af08028080017521ad4080e0,
  0x8082df0005a4810897059402220802089001ca08126080441700471480068f50d8003c196ed0000a2e812c001e08002e711e800801e080078b11aa2c803802e144004e60e918005208043070008ac804e37c39800140e88b000e808000a308001395e1281014a08000532d15cc80660800b2903d7a0801e02c0040006083f535000138800608004a9028b3c80361dca60046e0801ef7062b5c815019824c00540969f8700000c80ce080033d080048b00ce61002a08026b30580fc810e373d90001608010b1059c9480200d94ec001c082eec100024c801203ec880018080127d384558801a0800c3120ee64800c080118d24c464802a5ab128005e02eb9c00200800e8f05fd34801208040bd001df880364471dc008e0800b030e1570808c08000c70e69a8801808002a10fa67880040801357013da0804408001df08005d10084090084241c30004e38863c0036029f38001c0800d130014708080,
  0x95bf800aa0f2cbc005812893400668cdeb800380269080012062b7c00225b46d000c8038b400102080177b000bcc800a414948004e217be40066080074f31b3c080120800f0b016164805a0923b8003606654c006e0801855026360800a0807c490001ec8020082150500011c803a808488002608a283b00008c801ec43e700004080030500f048c024080002b08d18080c0080ba7d008d008032080227300c494803401bbf400e05004bc02a02000005080007f512ee543040800ddb006b34807408028df00194c80240800d01004ab480303128b400167f569000540800c31139cf88018a7e4e800120807b350004ec801208055070041d0801e08001eb00d014801a08001cf027ca0804c0db858012c080258107adf0801e068a9c0084a57b6c007e080035f07065080a430c47800f6080026b0148e4801802755c00e80843d9f0002648104,
  0x8006a10d533c804a0800a9f144df08006c0fe44001802bf7c001608785dd0001088006856bb4000237bef800a802e83800400ddf580038accb280052180001f080002913c3a5002402b7c4002a4fe8b800180818e290000a8800601a61c000c18a8b4006007caf400242d9c24009e0800e21008f8080c491801800fc055500043208000b503324c824e05480000a6084e5ab0000b4819e173ef8002cd42ee000181f0210001290435400ca0a75c80030080dc3f0007f8802a080823300c35480080801517000f8c80300800fd310693c801808008531cc1ec803a2393d0005c03bcc8002408017ff001250804808074ab0047e0805a03ebac008e08005bf7058d0803c07d1a8000602873400180adea4004406737c026406cd940012373a98045a08028c1009b7c801a0805f3b00b9008004,
  0x5f64b400145a26fc00221f34d000600801085005910805c01b30800100800ed520e2d8800605801400b0080931f007f1c804e080050b44c03080c00803ee101f8108190080017f01ca7080fe9e49ac029ad4c060006c080de9d000328806428d28000600800d4f00dec0812c08cb2d900001881ee064114002208559390000488024057c0000387c04b000d008001a50fb5b08008089e70b0000a080280960f0001e728094000297b1d00012080700f0049ac800a08000df1436888080080b9ad008668802e04533c009e080004f08000531845810058023af00014080619d0007588018108598002877d1c800aa0807aa5002f2c87a40801a69068524807c081b425000c9c805008006df00598c803008027e3006754802e408258000e05032c000a1c7088001e080585d00044480480800a61cafb24806e08002830b3de0801008002ef04524080483e0f700006,
  0x1a9ec000fa3be4f40212080c3c7001208800c0656500058137e200098c630b0007c080399102362882dc080003d041a008108048e70002c080015108f2188066080b61b00323c80400802983026394803608000d3145c2080200800c5b082fa0803a0811cc5001584803287d748000a08604990001748050081b1c90002d4802e3952f800c2081c9400529ea570006e0824f0700008c803c403e7c005e0829800042080004f6e79cc814c080492b01a9fc804c59678400d25ab598000e08000bf0f655c806008018e50a07ec802201dd7800080c1b88001813ad88004e08115930001348150091059f00001c80ba031f480094087429f00003081d49805080144ceea4003e601fef400161dfc8800180f60d800de0809d2d0007bc80320800a3d025c88800c0800101017c60801e08280150002d4802408199f9000f34804c082b17700093c8024,
  0x802e5b001fd0805e080b0050007d483840f2394004202f568000c080119b121fb0804a08004932a5d7c805e08226b1000fc08038080f5d1000a1080ee10000296e33dc838608002d703993880121101f400161b6258000e0800b6f0110b4804201bcb80046080694301341c803c080038f007b3c804429d07c00162f004000c60849c6d0000e480383da4ec001e080835d00026880107e56e8009e5e48e4000c02472400240804f2d0022c4815c01db9c019e02aad8015a080050306d14c8084489cfc004e290e8000ea57ad1c015288c4a800d00800eed1b5268808c3081b0008e0800edb00111c80800800fa101ac6c802a4e03e00012080135d076c04800a080074fac2bb8804a43e53c00760800e710745688192080fee90001ec80140800815004a548064566e740038920224002a44b15000220377dc000605cd000020,
  0x1dba00048080565d005510800608010c93027048046c39d3801140802405000810808a080aa4d0003b483f0085bdb100012c80de080092f1235a0806662f7e400500806d7f000c2c80120804c07004810800c33648800300807edf00a318804608939f5000024803066786c00202d3644000c27197c00180801e0700572c805a24b33000a6ba1464004448ad2c00424bd2980046b4126c001a03d7c8001807a3480084081ce190000a08064081394f00034880720801073002ff4808c08011a1001d5c806007763c002a141e08009c08001a308001cf09eff100b40c6bf800340801afb0f0780823010c2a0004001cda0000e106304000a08000df164970804a08003df005074801e08018df17e0a080f687f64c00360805e8b002038810c08005b301833080180806803000600805608003b900e434803a08002cf12a6e080ba080fe690018e480140552d400ea,
  0x674d00004e0801c2b01ff8c805408079cd000444801a04d6a80016364c140008cf46840004108ec400a808106910007bc8036080045d03d0c8809ed3d3b400ee0800ae754ef7081e8501be000a2080010d52527480580801e250489b48024080033705169c801e20f088004a0873d1500009480c40806ceb001aac8008357d04016e08001250328608028052590003e1df5c4029e0805a85015f18808a080116f19d52c800c62eecc00180a92e40018080018501599c8086a73380011e9a06ec000c02e3ec00020801c4b00083881980908a802c408017d50058f080a6136fec004208027b9009ba08068098df8b000010800408daaa100001880860804e85000c7c80060804fdb019930807e23be2c00b80fdaf401bc7f188c0110080071f03e6bc8088ad198400909718a4000608001bb03b3d0803605787c00726ece200020,
  0x8c8628004c3b79f0003c0800257080046900985900121731b4002a08000b54c33808032081589f0027ec806c266714003404dc4c00140539bc007809350c7000014801c080fadf0004a48054080064100345c80d80806d3901220480cc080fa6d00462c80a254fca8004a02221401e43be704059c080157f000bd4806a0801fa50018f0800e08005cb1d7974803444cd84000e08060d9005090801c5bfcf80024080028d33b4f0800c08008a558e738804a08067130047bc802208029110350a0802a08198bf00030c801e0a6ef0002c080017b04df7880b4292bd0004c08044510082c8803e04db64006008001fd08004bd0199ad00548c31f4001ea44298004c080010108003df0552c1007e0a0e87d00000c801a08041f3001090803a134b2c03a4041d34005a31baa000a24918fc03c0080c8ef00368c802408014b700b4948070080015b0328d480360802c590120a880060800a3d001d4c801e,
  0x8031ff06b970808a08002bd025044802008001b700cc648064080de5b007e0c808408255eb00006c80063962a0008c08080c9002eb8800c0804e7901f37080d008183bb000690820c0800ce5007fb885e625db44006c08006cd0066b4802018aff40054080088338b154800a08002931b48788074047410001008002330d011080c20805dc70011748036080163900502080286165900006080110501e7d4806008001190c9c848026100002b2f74b8802805d4680006597c3c0008080374f065f1480245ab14c004608010f30428b8803e0802a010295f4800c0345340016066ee8000e080100300b2c4801e30586000060823419000bfc806a7e324000bc0801d750062c881ec022970037808004cf01c78083d8079f1000480800269005e408094083a3c10006a88006062bbc004a0833bb10007d8801c08007c3002940802a0805fbd000d2c800c07fd34004a2a6f40002808001af08002e70111310074,
  0x80008b49da4081840801b65016f38819a01ca7402441121c4000c08008bd04b5648002029260002e22d52c03023a780000348c8098001408302b3000410804604e4bc0152080808f000740800408a121f00001880323278ec00d2080e1290003b080de080b3cb002fa4802e080031d00b568805a8d426c004a080b0870001d080402dcab0000208005290cd58c801208070c300053880460a8446500000c806007eec40176112ed001ae0800199034fa4800c4c23cc002614189000d6080011b0227dc8042080002b10bc0083fe08016f7005c6c812a452b5000f62ce9a400061d5218000c08001011d1f6080027a3c3c001c0804ccd0252cc8032080260f040f00802e274014001a39f410000609fbb4005a0886d0004808002410813a080844bbb78006c080c5fb006d40804e0808003000ba48070084d2630000e4804208003ad0a3ec08018,
  0x80024b0792f080b4080a5350008b88254080006d020fe080dc26e548001808031f70185b8805abe263c001808020ff04bb3480061b4d2800680803ec5038de8807e093d6c00189726340016080023b080025102496100120813feb00042c80061af1f0002a12ee2c00963a5cf0001202214c03120824c170001c8800e16fa74001edcf0700100080051b29187080087947400190127c2000b6b0856400060d9148001e02bb740028033cfc0090087ea91000024809e0c98c00100081e8dd0002408156080011b080036d013d1d008a0800347013080803e6d6a1400169ac66800141113d000122d986c00820800e95044b3881e2b7a574019c080118d0025ec81dc08001011cfafc803a080020b026e2080381a04100012080f67f000554800a080181309aff88038029a8800040805c0b0072c08050080016f01076080120809ce9007e04801e,
  0x34603800480517c800320bb91c009c0df174002a7aba68001c08004bd01e5a080e00800aab012fa0809001ec4000f40802a25000978822252eaec004a0800a491df4808010080016f0800241047ee100181ad9f0005c0bb988002408021e902fb708036512b94006a0800c7709885080982027c0009c01e74801c8087ccbb000038804c0808e250005a0806208017a500841482c208006533f43f8801408001c100b330802498c8580064080002b50a5a0804a084245b00010c80228d1d5800481c55e8001208010910090e481a608003df026d6880dc04b0f00072061ee4010a08009f5009f38808e04a07c008a080470f002148800e080014b012bfc800a93991800680806593006b9881e604c3dc0114080136d04b35c81f208001d31f6c30804c0503580008080062321b0c8806008238c30009588040080020b042a08801e0802bcd0005c4806e08010f3001cd08010,
  0x80ffc700023c802e020610029c081daf700027884a8080248504fb488030080050902d5e88002080b0ed001b64805444846c01000800f5900d62c80120800eb90320b88062026d7c009055653400040800bb74bbc9480060d338000060802ae301e4ec80480803fbf000f6c800601aad800680dd4980024080061f007340803608007ebbad3c4803a5f3ca0003e08003ad021e24807e0806c5b0002988022025fec0008080152b0189ac803c12e8b400040802fd104dfc4806c080024b08002e7014c4d005052a8c4002e13fa4000a2080009d0eb3d4802008030590778dc88640800cbb3ec434802a2bbe60000c3dd9d80028bd47e8002c080156b0021a08034080016100b47880020ffdb4010008014cb001dac80200803e81001c0c8016082b6630005588024080010708001c9013d41401e080125300135c8018080669701260c807a77de20000609423ed000014802a08007e1005d808118431a30003c,
  0x80040f019ec0827c0a7e6805520742bc00020805e45003b20804c01d8f800b408493690001e08054080018517ad988008081423d003c68806c080083f001bd0800c6a8dd80030138d7800122319ec002a080e0350038e08004098da11000018802c080019908002cf02efc10022080094d029bd48080080c6a900094c810c0806ee301c3448036080067f01b708834e0800ec308f9f48014080357b053bcc804c080025107df7c800e08171b9002b00801e080029308002e3034aa50054080028d0066f4804208012230472d880460239ac002a0800bfb025ff88026080129738d3048036080009708001070bc80100965145ec034603bcb801f8080dfc3000a388018a44528001808013490065888026080066510c64c80042be90c00320807705000940804208214ed00008c801c123f84001a01b4f00028080446f052200800603366c006e08010e7358798801822622800100827c0d0000788002080ffef00016c80120805c6f000320808a,
  0x80aae9001144836005077400a608006a3019cf8c08c0800b9b242a708046420c0c002c08005ab004cac80a81927e4000a084736900019880840800b1b0027c08044080032908004cf013b3900280801c4f005a18800801f018001663387c001208011f50038b8801e08006ad1db17c8054080062b003d148050082ea930000ac801e01e5f8003a0801d411c188c80bc142ef400fa13af88038608003a90e8a8c80340a149fd00000c80080806b0f00a72c8016080060705da388036081d429000894802c08011ab0af9f48042094c77f00001085400801727001c30800a10c3ec002608006cd06d7908036080636700052480a60f6a68003c080008908000e5502da1001208031b100d11c805a30a968007808043c700037880381e72c80006080253d007b34801c08446e90001748002100010f0173e080280953d000620811e99000394802e076cb0001a08001eb3913f4803a08bc5b500001880ea6c318c002008005576428fc80fa,
  0x80e5cf003a6883f201bb2c001e0babd80010080007f3aa298802a0f01a4000e0a8a869000008801c07aac0002a08005d19f105c8036080343701fc808018080c24d000150802a08040a3024e4c802c029924025eaa50a801300801025000df8807a0801357040d44801601d1180012080017b06570c8014080293f021b9c8036cf01f0000aaa667c000808011ef04a7448088a9e5f4000608001b15c2a7080060edb3400780672b400f808005ad0fbf6c8118249e7c017408001cf68c52c82fa080c917004e78802a08020ab0011ac802458e954004a047768002e029b4400860805fbd0003a0805a0800fef00241c801c08fb1400020373f00060080059500aff0800a730794000206c2d8004e0d6a2400585d102c00b4080a7e30023ac80ba0aef300194089adc300003880060800d5539887c803008002ab080058f00b69d00f660b95000de,
  0x36b840012500348002801add80026022ad40016081d4010001e08036080043f006354804408013f3001cc482581f9bdc004e080092f038c20806607fe8c00489f40f4002e78caf800201333b8001c0871bdf0000f08018080100f004a40816256b824014002c32c01e60800277418fd08058082c6ab00018081640801d2300c3f8802a1600940004080038b632184805408009f70293dc80180556d4018e0800373108cb880dc85c7d0001e08027c509638480f0082659900021c81b2080122b0030d08042d57514002a035cd80046080073706099c8008a78ce4003008007eb31b1b480280801597006774802a08000e50305e8802a0801d7102703c8164082c0710000d480901e531400160b55f000a8100001108000e936b70100e608002b3014bb4800c0e8934000602cab0001207b57400600bb221f0000048136a1d3c0009e08041ef0028c481ae,
  0x8045bb00b9c880fa02358c005008472db00008c800c080529d0020248016d07d60002441de580020080a31f0004a880c4080157d003ff0805c08174ef000a78810219c5ec011e0833233000288801425bcb0007c0800e570315788066081907b000564803e0803ad501ec5083400800089080010d09e1f100180808851000300800c080911300025880261a29040060082a2ad00046c80b808000c701a37c819a0e41b80006024b24003a08003b32e82e88044080008b3fbab0812a08001cd2a614480209d81f40090080095f00a4d4801c0800977465534801272f06000440807d090020d88192087ea51000064806408019810277a480b605aac000a60800f0700ce94811008053ef0015a48028080612d01b3b48012266ca0003e08009d9001b1c821a08001fd080025102241102700801345003c9080c608034ff000834801469aa3c005e3976e0000e0848440010080b015006bc4802c0801b73000c34805e3c55b00122,
  0x800251c643b8800a080135d2b1034801401dbf4001808071c9004a0c8096080e1cb0005c080300800fef00c260800c0829e27000268803a2f79fc007a020420000615118c004c03660c001e08008ef004e00839e08000df01249483a20808f2300398080700a40a00038080079f00755080044ac2080006086e4bb0000cc802c0da0540006066e3800180357580028088003b0000d8801e0801e71026e14806c233ebc00325a9ec0000aca2aec00360802e9306c2408042b4558c002a070188006008cef8003224eef40022080908b00f300802408013f3000d3880c23a475c00a608000f1024318800c08016d91d0b50808a221454004a555a180330080fe4b0053a8844e080002908001390d63bd00120800fad0035b880060d0c5c001e0801085008dc0803c0800335006828801408051a30021e0804208018d90106e480228c85d800722e2eac003e,
  0x80014b51ab24810a082f8a90003b880c45028f003fe6a865c00600c0dfff00000480a21117f0007808000e5023d20800a080064d005eec803c08001f70211ec802008039eb000544821c080026901780c80de0800e7100382080400262e000fe0cf394008a08002f9064cd0801e59414c000408007cf00228c8078034c8c000e08035b7008600802804fad00018080003d08002231c2a810006093031300002480500800e8f0081d4809a47b4a0000202698c000408085b7004fa4800690f0180054021060005407db38002a080065b0d7d24803626c5f8006611f01c00180805b1f0003b4803808005d120d80c82080801a3f00fa8c829408002f59b49fc820a050940001e0800bdd0751bc8042080028d080033b006601002c08364ab000808808409892bf0000208022080027707ef0c8056dbc6b0005e7edb840122081ef8300011080d60806b5700cfb480020801d9502f500803c08014bd0028488018,
  0x18468800661e2dec008a04fd08005408031db04d7a08024080025f035728804e080006708000b3039acd000a0826f65000e588020193a98001e08050c90207748036035440009cabb0f800e8080af9f0013f8835c0810dc50017008016840204002408002a51523f480020801567054aa8801210c804002a082a7fd0006b08070036450031a0bbd0190000048042080485900041880580999180024353280001e01e5040054080163900363c80200800dd307bcec800a083a7b7000048802c080065576f810800a080002f080007111f40d026601c210008a264f940054509a2c005a6f226000b80811147001a10806814e2a00160180001d2385608006042cfc006208014cb0ea550801893ae200034155c58001e080011507188c807e08004b1c43b00806808011fb0109d0801e0801fff004dcc80600803481009c04808e0801df501516880e40f96f0000e0815fa7000a1c8004,
  0x8b16d801ecb0725000280801b911c21e0803008005030234c08002080313907cde48034080e73d0012b4803092d6b400200831445000074811e080146b012b5880180477a8002a0406ec004e080467b000df8804e019f14002a0804291055c3880385c955800460807f19002a54804a080016106788880a203464c01da080164500ab20801001b9c000080800ec3037790801c1969c800120800755074dcc805a0805a5b02cd608024cca5a80018252018006e080624100097c80220801a2f006558805c023210001c080336701045880ce043654010001b84c03babf6718001a08002b310091c805e0802c35010098809c0804b25012f6080f80dc490000c04647800cc0800cbb008b408028094a043000030802a080021d0800259007a1d01380800f4f000f9c81320cbbf80006080020b080050901676500180f8d9c000e053db000060819c39000a7c8010085792300005480ce,
  0x15b4c40012080006108000672ec661402a080018d019574808e01e750010801d5e00036b6061c005a78b88000301793a0000e4610240024085e7e70001cc8084080081558c37c814203a770016808001cf24a560801408028db003e788006b0aff40048088824100009480a61f96b001c808002a50800347007741037e081b67d000c9c81685fd57c0014809654000c081e97300017c80220802947001a108038080a24300b900803c6da0380090080124709401880120f619c00060801c3d0c58d880221abf74004405ec54001e057ad0004e05edfc00040805dc10002ac800208372d700012880d20805cc9008d648010080060d009bdc800e08003a9d0e758805802b7e8007a715d7400e208001012dc6c080200838f6b000200802808110c50047d08080d5c370003403ed18003c0280b0008c0216e801ba0802a6b02f1b4811606b99803a8,
  0x88788700012c800c08cdfed00006c802608000b30b4aa080040803623011298806e0800a7fbe4ecc807e0800335b9bb80800a08000e50f963c802008002873b6f448028613254004808024d700207c80ea08544b7000048802008039e50033688018054bd8004e0809a2500847c806c33c8cc001808027d100083c80040864db70000fc801405ad2400f4a8459c022808002e700f6fc8216032070003e2224dc004808d58c000cd8f4c40022028d580032d137ac006008193790005d4801c0b121c00c608001e7080023b08a481003e02647400420800f072bbc80803c3da63800060804f6700b314801808139d500043480e804f77c00541d4f3c007e0800107010338803e0800d8d03d4448436080107b16b9308032080023301142c805808097870012e480683267ec00120c14080018084fa0500012880221c64dc0020080024b08003ad007a45009a44b08000540207a8004a,
  0xb27140030040aa400889f2934002608429df0000988636096925300002c816632b68000360879fd90000248042080112700ba9080140947a9d000028803a18000115a5e5c802a08328550001e0806c08aca80024024780001808002650614d08054080100f021be880440806449000be0805a06935c00f408022310050ac80a411599400a2081e9910002088070081106b000288804e08001c900b2d480022b39880046080353b006a44802408e86c001408004270476ec802e0803be3000ea0804a5cf69c002208010f3005808800c080222b0067b08006080136900ff3c80200f44ec004208006830078e0801608000a3080013d03d02d002c08004c700b0fc84060803b2104ce9084040800bdd0019188024087f9a3000080802e1bfd4400140c950c001c2d8484004e080003b08001a30444a900624a739400c008002b3009fc480340800059074b1480e60958c2d0000108046080227f0cc4148006a0a388002a,
  0x369a40006c080045d0071988082162dbc00cc080001d19c6ec80ec2e80740288080840500037480540801ae3016d84816e080007108000c59072a1005e96c30c000208008c3089020804e74d2b40016080048b0113b8800608001b7022074804a0d934800461d33ac0014153fbc001c03ee8c009608e020002a08054f70041ac803c422d24009008005cb51438c806608004e100e268802a0804135041cf480420dd850000e067d0c000a080052f00c42080240801ac90026b8801808009a36083b882f6024eb4003a0cc22800c2080366b0057dc801097b1ec001e61b708029a0817f09000dbc823008010e70037c4812001cb04003a054f6001161f6c1c001808044bf000b448046081c69d0000a8800208027c109f37c800a5014e000064220ac004808004cd03f4d4805c84be0c002e08000a7576570805a359c4c004a18c78800ba,
  0x6ad76c0014a5b704009a080116f002928800c081ac950004b08194080023300c5188028a8de18000608027af001644805017a2140066049900003a0800cf100d49481400961669000014802a0a34b2f000008804e080017f04c8c4807013a73c006e03c0e0004e0669a4003a080089f00b490803e59c1bc01020806c2b00049081264c1444009608133d90006c881981d1208013604ffec008401c29c0012cdd250005415bc5800420bc64c00300803bcb012fcc80420b508000c208052270019e48160080044f0058d48126084b70f000090801e0800a61002124808001c67c000c0801a6b00c1b4805e01cce0002c0802a4f0038c8805268baf4004239ed6000260c09fe500000480460800b5700b62880180800815007068808008001193dfb08806c0802a97000980826808027c507b6f080261c0a540024080071f0037ac8046080002b08000ad2231110068,
  0x1b43f80018080062b39d458800e08006117de3ac8030081a8cf00076c8036019f60001e080aa57000b5c80180979f4018a0801d1b1c21208030080001708001330c738100680800dc9008770805e080e537003c24803c023acc00780b8914004808003f10118148116080735b00071082f808002692641e081f808012fd002610812c080089b0092888030080015102d078802c087bd390000e0802e0badec002c998dd400060803b110006e0805a081239d0040c48022080058111a708803008002cf009438807a080024b011da4801211ff90000c8bbc6800a808000c102732880f008005c90031488094021840002a130df400080801ab9000adc813e5661e0004c080f38f00325880e0082ffbd00024880de3b45d400c01f7c2c020a46a55800fa09ba58b00000c81ca08000a3080063d0165b100600814219000df0805e08026050033fc802a5e9da0008a080d0ff0045cc8030080032b00524480660801c3d00126080de,
  0x80178d00ca808002412504001e088f573000040800a080823100746480260800fbb0a0be08076024384000c0804061043ecc80480803119001f74802408021e515716480fe02e55801362e365c01040801b3b0039d4811e0236e8000210000530f82b4805ab725a0000a13c2fc00500dcc1c014408001a305b86482220a4420036008017d5000b6080042c55480006081040b0030b4805a0229f80042836a6c000c08673c00300801003001914802c2d6b3c005408000fb0358dc8040be728c00b003fcf4005208004cd038bf88026b4c394011e067d7001aa08284110007bc801e080001d0aaa008002085a22d000164803a13a088004e4f16640024080009708000df2b8c3d0050081276100041c809c08000ad080020b08843d0186086740013e0801655000bfc8234084cd03000074813801b8840028080611300087c801e08003cb00792080900d26c00024,
  0xd9d334000c0809ebf000dec80243d839c006e0848ccb000068803608000a73be93c803a08035170032288008082a2b100023880a67143e40068086040900003483d617d900002a08032f901a5d480420803c65034758808c0818abb00031080460800293070c5c803c04569c007208013af024d98800808003dfb1587880701da828003e1d96cc0046080220f00b85080120940f8d00000c808c1c7ee4005808026b300120c806208001a5080056500ea81008e08004c702961c80080801f91033f1c80460800d692dba7880b60803a2700053c8118282bac0054c9e43c00860a6af80018080085d04e30880120800c8900ed1c802a2cb93000100801af301d2b080ce01f78c0294696c1c02d004ab0c007e080051501739080401c371000300800b15003c908062080290502af948004081610b0005948080141f6400100801ead000ffc801a34bd30022007953000420a53d8300000c8006,
  0x1404f8007e08becd300005c808e08049370023a081b8085e747000050800a949e5400120a6ed80006080048b5e5834800eab0f1000180222a001900775800336081288900018c84645aed2c00160807303014820801e08006ad003c3c803cbc7ce4005023a974001601ae2000480800427004b30800e0b796990000048022823650003e03cfc4002e02ce98002c08000fb01858080c611481400241d750c000408006fd00a05c80240ea714004a37a76800600bcd08001002b308006c0e6df00020080155f00157086820811d65000b7c80120278280018b5b258004213fecc000e08014cb000fe8804c506ac0006e0826db90006ac804806f694014a08005c9a6cfc0804e08073850186ac8028080058f0604ec801887a37400321109c000d20e4e0c0076072ab000120c5cf4000c,
  0x10000430fdfec804e066390002a1b6dec02a879cc84039c01bfac000408162490004a480420800e09040848800606a8840050104a04000a08025e10031c880381abcd8001c13fd4000b6085b73b000064806620f248000c27a750006008002570244f0803a08fe6a700005480c2a11638001c0800fa72d9d8080200804adb0286c0801c080226300ecb8800e5aa3c40012080771d0003588058084ccaf000168809608016551cf764807808005d50198848014087dccf00017c823808014d50038c481a00812c77000d4c80060ad1880582080e63f003c14804608000531d4228803655ec3c000608012af34aa30803c080037100d9f8c05c0800251007d2080a008040a300306080122f835c0080094abc00040e0e4400126eb1d00008795bc0001e08533c500010c807c0805cdd000594803c0b4c2400300844de900030c802c0b897cd000004801006813c0002,
  0x800151089f10800827a48001c0080000b08000fb2f7601003e02057c012a56cd9003f608001373a923c8102052a40003e092624005e182ad80020080412102ff08801602f7fc00080801aad02a9a480120812c49001828801803c2d8008e080085f00636c80380800ad910c124802a1431b8004c0f2c40000e1b1c7c01a269c8a00014080013d01fb58803c03b9c0001c0806a6900049880549edd20007408018e50139d880cc04cf60008e080013d08004b102f6f5009204a7e000120800bcf14d86c848cd27ffc009c08005db0097b480102e004400e4343ddc001208004d533ebe080660800a3100a1c48048081a5610006b4801a08001af048df0803c01be18000a9fa254001201aee0000c0800eed26fb38803208018710043e4801813382c00600800b5100247c817a263c00000a0801ea1082d1c800c0800985022bb4801e080028308002950144d90036,
  0x2ed44001033f75c003e0800c114c5c6880ba3971240048081ae270001f480820800025323ca080300800199035040801a0806c8f01613c802208005650b1d38801e02658c001e080027702db7080841e0d980020079378003a080561502e02c800875142c000c720f7400400aa899b00000c8036391500003208041b70022b481a8279234022829409c0158080033d004d5483ac0a218c002a08161fb0014a080361482fc003801f34c00304247a4000c0801f3900da84802202653800ce0e69ec006608043f9014f60803c080134f02a428803c033f7000460804dc900036c806c081e8350001a4808a080121d009438805c08007eb1d588081860828f4f0000dc80460800a210029b8808a4dcba4004a3c5cc00030055820003a08ef5c0018037ca40032080041b004888801e136f1c00580804f75002544803e09d22850000108070,
  0x800fb3001880805a023eac00303c9b84015408139c010a3480d0000408267c7000288806608086b300051c800e0800be902d44080240809ef50069888088080ba650031388368c20bd800340344100036112e6c009c080065b16077c80360b7720002a08a044b00003c80bc5b5e0c02aa08000b50e5b0080200fcec0000c129a88000a01c704001e0ab7c800c2671ad400520ba450000e100003b7d4644800a08000350be200801404a198001002a738009004b018001402f930000432e8780074085369b000080802403a5e8003a0808bbb0002f480600815995000d4480240a3944000810000670394ac801018cffc00560804bb500c9e080400803d9705592080d20800cbb004b0c82cc021cdc02bc0802063006dec81ee211bd000a60801f990aa33480620800287009d40800a5a31a4000c0800137036d448068,
  0x2a294019808037ab0006cc812608008dd002be08032047b64003608000d3052ed0808405b4c800a211464c00168f3f8800ae0800f7f19ac648312080016152ce78800801a908001008004eb37669880b608001c901e884802a08061130003588028081c4fb000f18803c080009d0218a0801a08002331dece480cc2ae6cc00c009b48c000666b7c800a80805e07000f588040100003b5066e881921a4ef4007808000671f4964802c6b91c4014e0b157002ea0802d9d00d02480060800713009e908018dd9ea0002a08001cd86ed5480d2245518003608014e3002584801e0800d3d004dc0802808002a51cd9708006080141b0d1a9c804a08000fb08002230be331005a3bd10400044b85bc00201d96ec00340806b5f01ba8c80662d31e002d804f390002e9ee20c00420a73100014c198b8003c2638f000060800fa301aa2c8046080028d0c95b8802c,
  0xaeab40003c08038990006c88006081dc1b0002cc8076080215910d3108012080011908001b102cb1500089b1b140048080cc23001e6480fa4629180078b4070800440ea0e0006a0e109c000e08003f10053f0817e080017b020b5c80aa0a23a005aa0801625013164802c336dc400900c8c24000a080011504680080681ebe1000108957d0002a0800265009d44806e0801a11002260808e80eb3c00241018ec0006027f90007e08010f300729c801207d0d000200800137080028700e15100480824193000080808a0800c7700143c805e091e4b1000030810408177c7001e98801e032aac004e0810e890027d0807e080148d02c3548004080007f06f53480240645e400061dcd18000808003a902e8f8806a08005fb07bbdc807e08000c1091e18807808003f10462d8808a080f69b005ebc8002084b9d100007081c008189a100165080fc0834b37000498800e22c18c00a61c2db0008a,
  0x814e8b0006c4805208017330060a88026080042d00a2d4803c6e939c00120a3fc0039c08018fd04bb48850463668000160803b39001cd4804a08002bd19d8c0807caeca0800022ca524001c2fd54c00542b65fc000c1bd70400120888bd10000d880ba11fb2c0084080177b000f3c808008002dd00f404800a3f4998001808040a9004ed8800c038550002408015f7005d48803222d42c00040540b4001814d09c000e03ebd0004607f6440014ca5cdc0010080092301134c801a080854b0008d880be08007450424ec81160815001000e2081ae08d0b6100005482dc080191500d194836c01cf5c000808000e90dbdac80240800509537ae480600394540094080076d022cbc80961d5ae8002008005e78265b880125caeb4001e0803c0d0006e88052080025f080039701476d002001d864000a1f7130000208005990036d48004080b37d007a7c8032,
  0x8001a5027320801c023928008c0801471002e70800a08003c701116c806ca30ee4002c48debc006c0802e33007f34813e08002590132b881ba0377dc007e08010c904a50881a00802f8306dd3880e406304000d2ca78cc002401a14c0010c41d6c001269531000301ea050006c07c1b8003246135c00362fb23800120802a890020e4802802da14009e0802b5501b20880ca08006a307b084806c08036070007a4802a089f1d5000078819207ccbc06ae01f5780026c9be54003c08000b506502c80b40244dc000472cef4001208042230009c0806613961400ae0833bb3000558809008003b9204a38800601dd9c00020800d6901ae78801821f398002e081948f000c6c800811b9fc001e080202d006890805a082fecf00029c8016204630008a6f6bdc001a080b7f500038880240803745001ae0800c26c4b8001e,
  0xe81c4007815786c003002b6ec00669a55700048080002b120000800eb701e4007c08193df001e5480142f926400240829981000a7c8010620f4c0014025a2c003a08177d30002408024080100f0083e8802a0800137080037300c33d0048080565d0002dc801208371f30000f0805a08090af004ac480ae0800b150da2e0800820ce3000940800761d6012880f8080035552376884d20817ea900114c82be08107b70000d880086aa668007e46001c005208006d9978768803208ceb81000064800c038b64004606a320004e080175d1d84f481040801093182d4c800a080079f00688880020c2a8c00480801a69004ef4800408004b100620480200801877000a64802a0d5d78000a08028c1005c7c80ba0203d0001a11719c0078438f2c00280801d6301592480300804b25009144805675007000905b4ab0002a97f064008208536b10001c881804d91d800ec,
  0x6732b8000a04325401220516b000420800fa10015ec8022174408032a525c0c02a0337d6400560638f8026e08003472bc8e4812c0803029000ffc801a08097330001c080423729ec006c0fe03c00060847ef100027880666638d400040800d3d00156c801a0800e6b01f9f0802a0819fc1000aac8030053534001ca4805c000208009e3027e20803a0801079081e04800608002650c9d208024080001f080015b651dc900480e0c88008a037adc006c08035bd00138c80240800425048b1c81220800ce30082d0809c3284f8007208732d900012480f00a0ff4027c083ab770005b48246d08f100264080031d02d868805e0855255000354802a081702d000258800208091c1005534802e0803581005e98800eaff52c00760846cff0000f0804e20badc0014064ef400345fd4bc0012080025722ff80805a1049ac00720801ec1015078800c534ab00012,
  0x5c4328000c08004bd0cfda08028cdc5300062080043f65af94802a15f6f8001c080cdd9000fc080980203f0016232f7c4004008005cf5d0dd480f20b420802a60a5efc0006080010108001071944d100ae080013908006790194a5016e08063ef0015c88028080085100235880440800281a74b0080dc0800e8f0599b880de39227400120800fb5002bf8801a0e1694002808009a3001884802408003cb0775bc800608011d101e2d0802c0800a630051e88028ca2d68000e662804013609ba6000d40800f470267c88034044850006c080160700b8388356080078b03ee0c825e080013303133080dc0800a6f1b92e8806c04c98000b008001250187a08018092390001805f5c000280ffb1000020805a1f00034480186d4504002a1efc08000408007b50029a080c2080033b00e0fc800402b71c004e083835300007880300456180036034764002ac85c980008,
  0xdae36800060bc8bc001e3a1490005402c7a8008a35109c0116030f8800cc6fc3b00012088013700008c84ec01f694001e3f95a801240801c1900723080bc10000594813b8803602db74001008022e104176c803c03960c005008274c7000514804002fd84003c0803d37000414804e08010e7099a80803e9a834400220800e7d019d40801808001912b38f080665bf32c000e080aaab0022e88016080a9370017ac800c08011ab010e8480380850ddf000124800a0821505000a2080200804b13018a608004031458007e064dac003e0800ed567ebe0822658afc400f0085e0ff0000e48080080160f00a8d481120801529003db082e808017f51785008074929198000a080069d00411c800e08023c900e2e8804208012730202e48036080035b0a824880700802947044c2882167453d4009c080006708000e90c17dd0002a982f0004212b1c40006080002f14b8e08054,
  0x80775d000ffc806c081f69100030c80680803df300fdb480120807bef00ce00801008aae000140800de7001eb8800408002690704d0809c5542c8000e0801f750010ac8016080044fc957f0808c08008bd014d8880120802a8b09c9ac80660ffdd800460801837001b54800816543c003a0804adb0024188050080025f0061a880460811ef3000564802a08018d10aaa18802a080b8a5000354800e10d3c8002e46d67c003608004a300f4e080360512c400a8bccd84002608000a756aad88052a7009400981402f400e8080132d13c7c4800608127d3000bb88018379fc800620836cd30000748070120054037a080a91b000a60820e08016af00189c803c08000c57830848014080134501ccdc803a080197906de90802c1a2208001e36c994019201bb18003007d0d8000c0802b4f004e808004080004908000bf0c1999000608071c3000894800608000c72bd2208050080062310fcc08082080010d0596dc80a2,
  0x8000ad04019480020cb9480030080f6dd000538804c02b86000561deae4009a0e1a8000660813e3700092481021033b000b4264bb8000e538fe40012051fb80028954a98005c01cf0000120803119002e7c80220803f3b019338802608639b900011c801c08017ff04fc2c80480800665019ac481220800ae7682c4084ea26747401a40817333000474804e169f08000e120ca4000c080028700631480064a4868002a09f70c001250965000340b78e8005c396cd0001e0339940078080154100127c801c03c06c001a02a4e80010805488000e0c4ec40036040eb0001009f630006e080425500ee9c8064080016f00b76c809c0800151080062b0122ad00a42b7c8c006a08005ab0090488062bdb5fc0028084522d00008485ba08003713eb990804808001eb00dfc08070080118101f320807e052af400cc,
  0x84b71b0000d880ce0c4434700000480d008148630000fc81c20a71d800da0dbca40022083fba70001208072c05304001e080010f039f00818c080696b001b4880260801b41011adc800c4b2edc00407aa6b4002a15d650001431274800220800dab17cd3c8090080149f070fa4833e0368c8001608000b5080016f0f7fbd000e080b28b00aa6080541058c800060804c01001b1482d60801a17000a008034088a81700004880121de41c004e0852a870001988050219ea800421170ac001008002b31e2e2c80b6c3ee88021c042df000a23a5efc002819a19c00060fad7000a80b430000380800a5700257080965c884c033408003fb02ceec800e4fd1e0009a08371b900039c801a0800ddb0031488040097edd5000018800c2f90a0001e08004090f63e48270311e1401a011163400120825ec5000b60802a080067903f16c8046080011500dc808012,
  0x800683007410806611787c006023f424001408013eb001a2c801c5a42fc003c5d68c4000e029350056e0a37e0300000c80800a227402200801d23000a4481022627100008088040000a080303b000b7c801213a7a8003ebb4edc0016327660004208002b3055e84806e0800bcf001a8080700a64a0001e080016101c6748002080095f004ca0801229098c00f4080232701ee34808c02e3e400b460c9d4007e503c78006608041590005cc8012080022300d04882be2f0cd4036c08110f5001ebc8348080003d06d8f4801e39f62800a208004ff008aac8004080014b080067f01302d001e080336702b8c0801208000950581ac800c0806bbd006ffc805a08038e3047eb08006d94c34001ec0ca3800140810a4b004060805a11b084004e0802c930008908040080389901c530801e080373f00a8e4801208000e3921b708030080118300c4b0801808002510e6b208024,
  0x80321d0392dc801808004c726619c803c080b98d006c3c80ba080033d481a88802008018d9001568801c08001af011dc0800e080427d029bb4802e0800d030a6908800c050550003c08243d70000788072080033b341a3c802408263d700030c800208000ad110a8880120239ec001c72ef7c005a02cf58005a0805cbf003bdc801a0dd4b000040800d3f24ed188006075b04000601c6b0002a0800337080076d0081cd00c808001f7046c6480520853a470003788056080229d0012d480760535b000ae08002396b4fb4824e2a96380510157b28000c080149f16b7a0801608eb240066080048b7b4d888026080838f00e74480c408090850020c480181ee1540008317144004068666400b0b8930400820803b5f000ff0802a0832353000234802a08005110068e880080259d80010080089f0074e8801a0803607008a04803cae82fc0102326d680060052da8001e2ad214005e,
  0x800dc7024edc803c510d740044080305b002d5c804232f80000300658a00024080099b54c5f8803c080138b0070a08018087f6a900007080461a8c74003e0cd04800300800eb7004bf880e4098a800040080227f00390082220885cc0050080e369001694805e080004908001251328a100180f6b10000c0800ffd02974880120801163001ddc800c0804f6d00981c800e22e640000613207c00842c25dc00760803c35005dc080785073f0001e02c7540068080013d019354843e624a58002a02db0c005208022630030308032080098f05122480180800c25002c14802a081c42d0007a880120bce09f0000048048080096b0034e4807803756400a8051ea4016c085297900005481a0080034700472480060800b11043c30801c6bb6c8001a03741400280800161025d1c801e0466c8001eb4f864010e080017501b600800c0800125080040900d189001408021af0aab408076,
  0x668cc02f2020bb00062aa099c000cb70c7c004c08008db516fb4801e041e20006808007db04a930801008000590321f08056090153d00004481a20803d9d00150081f4080003b03d6488076080028700cf6c8020080406100469480706e67cc00060800151033900806203d60c000c08685c10000dc805e036468004ad7728c0070080043f080085900378d00a248fed0058808002e719c3208050049300001e3397ac0016129828000801e3080004337f8000020cb81c006a080091d004128800808028d50b6ab8801e0447bc0072080011b03bd28804e0b6fbc003c183a94000408006530cdb0c8026081411f00079080880808a7900ae008090080d355004aa082c408001cd08003c7028579003247809c002a08194e30008e08016021e04001a08030bf008840802a08008291abedc857464dc1c00540800dc90f7e6c802003b33c003002198c001c,
  0x82029f0003608024080067f4f31e88012088a643000144803808007cfc2a3ac80420807c690017c0802808001f3a59e7080480805b4b004fe0804e08000710390e4800c081190b0003cc80420b179800360809ce300630c8078080107b0815ac8060084cfd5000354801808052c7030c9c8080083e36b00044c80460800d8704cd108054080a4f300451880362d224400660877aaf0000f0804e0801609217bfc805c097bcdf00001480460800d0f89913082fc08041330509f8801804c418017408005090aa780817a04c6ac007284be48001608007c3b89f74803c08040df000f0c802408002c538c37c804e08047cb00f3608018080036d080052f006691001e08a4140048080363b080634809e080075528baa8804c080030101359082720805585001db480ba08003fd005ca88040573af801140806073007ad0801808005270c5d608042080006108fa0c803e08cd84900002080460802e0101998c8024a2d6440036100004f044820803e13ea640126080281b00095880d2,
  0x80202701569080200800a61049d90808e08084470037bc80120800b9b0c9bd0805a71136c00320a6478007001af8800560ad57c00400812c400120808e010007088086080312700058480ea2fd5d800a608007eb3a4604804a0800cbb1b5f6880d24f9d8400521960e0002c1692c80004080c09b001140802a083952f0000b4800c0cc0fc033c09827401b60550b001e0080029300f570802a08007cd00675c801e0855f610001e0801e09e214002608001cdae5a68802a72f4fc00360801f7500fea8802415c4d000183fb320010eb856c4001c1749240006080611300090080980938f00018080008308002cf04e86101020412c4010e3db2800042092d09700003480401f830c005c0f66dc02760fc81801d420a11000960800b9b01e40c81a403c854004e032e60002208300050001148012081784b0006d8800c,
  0x1b85000280396c0000e73514c001c08000a70800359029b15006608118bb000ba080140800607034bf88010085323d000078810e0801145140ba4806608094e7006ff0808c06c4180046080092500507c80981088a400420800a8b080b88800a5bbc9c0096080a493004308807808045050065b88188080015b061a18803403285000320838e4005a0979d8003c030d60001008005d501b6c08048083978500009080d402bb680024080004f102ac0814208000f101de1483a20801949017118804e08005b30128f4809008023450006b4801e033480007408c21f10000288012d18024000a03bca00056b2270c00a608009ad0018d8803c08044db0020d0807a336aac002e08215470007e080740801c45000aa8804208022e506764c8012080102b03b3f080248c826801e005a92800ba080b6d70009ec80f401b1bc04a6178b20004602ee0c0006080fc370047b8806c,
  0x83a60f0000cc80060802f8300052880140800095033950801892272000540801f0f001cb8804c080006116c6e0802c08008cb001988803c045230011e08a3c8100008480ba0216600032836e7c000408049e70099b48018081559300039c802c1436fc00420807c310144288052080326f001cd4801e080025110b558810408005bf6c82c0815408003593f32e880e608076b701471c81428dfa0800f817f408003ca1a5e0002801ec3000a408023ad01016881c00800949012ee8829c8c8430004007e150004a082b41500041c801020d09c00300964dc500000c803808f51c0010080013d089f4c806208001152d4918800603d5c40078080191504defc800c14c92c003a080668b015d20800c56f568001e08006f706048c803e08032ad00b8f0802e01dc94003208010fd24e63081ba08015671374b4800c083ce5f0004a4803c45c4d400622b51880066080fc9b00031c8576,
  0x73f5c00da4a5f88005211058c00660804f67003dc880262a9064018407e7d402120801a0300569080940804b6d000b88801ab0065c0012080277f000dd0801c127c08006603117c00060693000050080a52b0004a080100f3cc0006c080102b02e1e8800831b66800a20801231067e8c8294080be09000fa4801002fafc00b04be3b4005a0803ffd004778803a080767300159c8168080007108000b30f8935001e9f0a9800800800709006fb8800a1f728c000e098e48002e08006a325e93c800c0d1afc005c9c78340096643fd0004e01d0bc00c61f6af800469de84c01080800ac1a84b248252080abc5001878800e08001b1153e24833408000a315a65c801e28000034db8e8802a0abef4002406fc84002066f1cc000cc2c0e400be080b6a5001728802608007570859cc814a0805c870013a8815408002f5017b508066,
  0x80045d080052900661500aca79904009008003cb9e71d480d460fa040016b46fd80030045d080080080727101887880fa080026508002d704236d00f60800049080013322a5c900620a7014007e32db7800460207fc003299f4b800060801e4f0ca6c480181a9e540016080a04f00d89080b60800cfb02cb6c82a6092e3cb000028845a080011b00d104800601df8800260677840042023c3800460801fe10242dc80c208078350013b8804017a4c800240800dcd05d210800e187814000c08070ab00fc34806a080aa95004c6880300841167000048804aac4bfc006608462410002388060050fc80028037938002c080457f006620807c080008b09eb08809c395250001e08018f5002e8c80721f0c5000065aa5e4002408051df003ad4808a080066504423880066cf6b401623da6280122059444003c14a74c039c0b7d6c00a035b284003c,
  0x4b503001a208003c7080046901461d001e08002516384f080200800427004d908036032aec00dc08002e307c9748024c36bdc006e175a780054023c2000061abb4c003a08010a52ef020803008005572742008036081070f00015c801a080050300a1e0801c50ff880042080187d00fffc804a2adf90011a6c0df4001608011a100b1f0801e080864101068c8044221ec40154080004f132e64801848c42c01e06c6b1c03561d8448007008021d711e7e881b60802b130061d4803e8e30a0003408035d5015eb88014081d08f0000b0805a05fa74004808e30400063827000066dab3ac00600a8b0c007e03f65800ee031d0400200801e0100294480460800d3d07ad30804e082c4310001ec8060131f9400c897fba4000401b09c03000802e9d000d5c805c0ada8c006c08174230000dc8016ae7da000800803a1f0029e08066,
  0x8004098cd1588010921f18003c1397700042080010d018204800e01a7b00088080222105b8608044080189b000dd8801e080047f0a2514800602ad100042082306500008c8052080172301ad48803008202af00016880087e37780016135894005c1b17cc002a0800191016180805a34c294006c49a114004808001f300a1ec80420800a8102c920800c09cdd49000008805a0804e3d002b24802a2e46c000361ba2a4013008038dd005ff482ccca722400c40806e290015fc801860a38c043e027528019408001f3dad100800c08005ad05679880340801343000d808008025b70003008004450105b0803408000130ff7f88044080094f004ea08024072f68003020a2a8000c0b2ea0001c08019cf0c33a8803c080826f0076b0800c080fb17000768806010c548003208018d1015f0480ae02e7a8006a3a785c00180ff72c01c82ab37c04fa,
  0x3416bc001624f2e8000e466a4402380800e8f004c44801408f34400100800e1d01dc1c803c0553a4000c08028d90142448032080160702d050802a0802a8900103480163d161000ae556fec0048086016900003c802007ae9c0046080b215004b48801a08007c325daf48004084ca8900006c802a855bb8005a0e046c02a8080189d002d4c810899baa40028081228d0000fc803e59328800542305c0004008006f10024c0805ac18eac003618ada000147e6398015a0800be953a1bc81400805029000f4480400806dcf000aec809e0803df300101880166caca400080800445009b14803a062d780014098885d000010802408016d9000aa8804208037610032b4800a0800e2f004470802006e330000c08006830258e880101366680032088fcc00640801d7100740480a208018ad28678884b00817acd00286880080802a010268188250080390100de788038,
  0x8003ad098cfc81740fa2940046081add7000348806c151e00005a209c04003c0800049038664801403ba64002e08072ef00057080500807a9b00049080040398e8004aa00a44004e08000a7018ad8801c0800a6300d740807e11553c0062081966100038080342e8ac8001e08024790007d4800808054130006d48024082f7af0000c4809a0800a850018f080445fba1800de2c5f1c00640801c810030cc803e106a7800cc01e7f0015615e44c014202b800004808bb24f00003080121e3a44000601bfc0002a022fec00261230200064ce7708004802b54800a408010f3007c00841866e010009208001af080059500d48d00ac0800d79003bc4802a0849cd90003008024d759980014080142f0011b0800a0801e3d003d74802a2cd558000ed0753400400809ac300090c8054080471700051c800808002e7080040901e065003617b2580072,
  0x80043f643f4880c004011802d608bfbc300009480180726d400d0080009501e6548084024894013e8891b804f808019ab00f1f8800c728d600018080009708001514967d1003801a14000186e25100046083738d00009c8018081ac4700069c8038080157d00505c8004084e8c50003e48002080720700bc0880360c9704000c08000970283ac8030139a5400180819b8f001d44801208016930047e080b40490e800b25efb0c0114235164023008029750065fc83340800f0700d6bc828a08001eb02c6b080120801fbb01be5c804608000f10581a08012080260f02cf4c8030080de3d00618c80747d53f4001008239390003848002c364d0007e371dbc00480a9a740046077448004a0627a40022080005308000b509ac21000e08003a1005eb4800a0852ec100003080382cc60000402c3e800032116fec00120800851043c88801e197ecc01ae080007f080076d023be1058a,
  0x8fb5c00302c6dfc00a45b5134005a08288d30001f0817808001330a8de08020089b76500002080120801279003f5c850a18c0b801740805419001700807801ff7000102f5d70007e04f92c00185b7bbc002a080010d510630803679ab2c000e085038300015880040800029217fe0801208014e3009f9c806e08002cf01ac20803408007559ae6488080272608005e0800313036fcc8024099d2c00620814c750006708010099150006c08025130082f8805004e1a8010e080dbb900034c840c080293f0046a48384a3b00c000608005c9012bd080442e36180016044ea400802194240016086aa1500015080ae080a37300018c80322a60b0000c092ba8005aa490fc001808000d3080050b03529d001c1bcabc006c08005cf022ca48026085129f000098800c0413c00016c3270c00620805ced009d30808e0801c8d0015fc801e083bea90001c88008,
  0x806cc70076a480240a6ac4700000c8024b937fc00320801cc902dad8801e093f7c0054080f19300118c80720800a75044380801614457c002408001fd039b34805a08000b50ed6488012080055d012414800e0a0ae690000088060080074b35eb58807c080396b01ce60805608001af2514c4807c083bf530000cc817a01cae8009e080988700046c807c100005318fc24852e09a87800240800fe92879d0801a0800fa7001d74804079c59c004e08005cb01b2a080246bac48005c087d2510000a080120800fb5000f4c800608779e90001308040080057711bb30805408004b10078a8801422b0e001ec16c328002802dc4800720990c73000024803e4daff80066109b4c0048078ecc0300ce932400fc08032b700047c83be461028000608c3a3900009c80060831e8f000390802608031f7019d8c800a02ceb000240801a7b183498805a9a6efc00140806ef3000c7c802e080078b012e108012,
  0x80002b0e96b08030022c3001e436925800240800101080019905b38100200d9e400028080fee9000c3080200802fed0025108066081311500076480120802a73009bc080a60804f6300504c80480ebf14000208000bf8b9a60800a099a1400da04b578000c0b4700000a08111e50000fc802608044830284608516141de4001c1f4ab4005a07b4f800262e109c00160800cb5003750808a19722c021608000e90800107089f710344042bc8003649390400284269840008080d36900051480183752fc000ad0cd58000e08030e50a2a0c80040207cc00240800cf700975c803e035cf0001606d6740110027df4002408145f30032148040a1ccac000810db0c03dc08007550122dc800e0ff5480018286b3800f686c74401ea089f28024225109c0100776d3c00060e25a8002c03c8800022,
  0x73c44004808074e100b9f4800c080017f039c548036080016700e1488020086cf350000c8800c055340001c080254b0009d880480801d3f010788804e2b6ac4001408001cd08fa5c80640843a5f0000b4802a0fae78006c1467c000302f5e60007e01f0d400f80bd554037c090a5c001a080eee10016a880a8084483300030880160801a0300e8448030080052907c404804808005bf006e64809008002ef3f3ce480085bb80c002e046a10000e0800c5b1552cc800a10236000e408000e31257788090170d78016812a24800380e3918001e080dd5f00157c80460b44b000540b0cb800181550e8005c1230e0000c186cc8002408008ad0038c0800c0802ce90050c8802a0800b7b001f3485e2373210003408001f301a74880140801f0d0d3b80805208021d70080dc806e0809b93000400823891d070003c08018c7174a0880120282540002,
  0x80008b3cabc0802408029e9054d08800c0254a0005008000a30dd44080282242b0015e87d94c038e080125f01bc78833c08009353cf5a080500872800118080083f0357f080780800a6f5989e080620804a45000e6c805418ef8c001606dd28000608002950b6904802c08ce7c000a292b300026a52e84004c0807967000bac801a059ab8002408ab4bb00005080300c38f00004080e363005b0880209028780022080044500423c802008079f30037b48066048668004208000ef2cfcb4825228295005e2087a8cf00004c800607b500001cd42a58006e080acf900727c805a0876963000058806c13402000400800a9f0016e080543499f80024080026bbec4d080360800ad900c624801e08033a100049880022ad0dc0046083806f00007880200805ddd000ad8807008af8fd000018803008123230001c8801a528ddc006408050830296dc800608003131a33708042,
  0x24537400360800aed0016888028219d980060020148002c0800b51005110804c04a35800480800b1101912880e43a03e0036008005570172e0800e0468bc00340800e870057e4802005d88c004e027ec0000c0800139552098802a0800e4b0299ec802404543400360b49e0000a089de7d00005480180800829002ed48002080fc4f001798802a9999740094080238f02655c80780800065080006d02466d00b4080035517ab4c804a1da49000420d18940016080032b00864080060809a8b002e74800e08000c7019418800c087fa690000808006891fac006c08002ef0733cc806008038dd017b0c84ae0fb88001aad78d6401880801e490008fc807008008db3c438c803e08004431ef2c08036080195115461c8088068244002c08a9c40006268820001e032e640024c128fc001c080b3cb002e4480200b0b6c0034d7df240074c6362c006a,
  0x35da2c000208004a90952a88042047ca4008408003970bd39480dcdbe03400aa70fd000208ae939000b6088834005a05c770002a0807973002384812c6f928c02560806179001758801e0c84cc001a080413b00635880240801ebb003c4080a8080276b0f51b0802e0c83dc01880802d65005ce48040083686b0001748030502704001208019a903b1008072089d8400a408e825300004c802e03e9880096080abc10039b4801a0ed7d8001e08139270011e4803a08001af08002570a276900200804d3300b51880404fb85800d80809221000f7881160d98bc01ecc2e9e4026a022220005e09dcbc002091108c00240801a1111da3c8028580d04001e1bc330000e0dd1140004080001f080021d28002d001ab6856800fa0810edd00039c803608d537f000018837a71fc5400160444a8002a0344640060197ab40020,
  0x80570b0004ec802002da04006a0804fdb0014e8801a07dda40022da89b0002a0800e6b01962c80663e5c50001204c554000e06c2300004080003508002b307b2b900b6a46e9c0058080575f01716c80560802ee70005c08006080521300fe248118077f4c019e8f0ec800362b5c0c000e08003cb00c7c08010080069d00486080780471f0000c080acf70018d8823408024d90503108132027aec01b0080006b021ef481c2a28d780014080083f002b40802a1509a4004e080082102fe10800c0bc6180060037258007808006df2be5a880280b425800080803ba5007d18801e0803fe900af0c8066c7ace0004808028d5007f108016080541900f93c8008080025919c2ac80d05a5a3c0008a276cc000c08019ed000c1c806608000655ed240803c147548000a4e3fb40084b949b4009e0816cc1001850800a08041ef00563480fc0800eb72620ec8024,
  0x8003b908007090073990042082f03b0001a4800e080ab070002d8807ca4967000380723200028088208d000030805608041150020e4800404988400c2115948007e08003010498c480060806b110127f080be080059900396c81e208401000600802753005bd0806408cdb0100004880cc080096b0be110807a0807fc90056fc80e468ceac00467edd2800023d19e400280800abd0282cc8006080422300d09880868cdb84000a080f071000378801e08008ad0023048006080b40d0001e080a2083b3090001ec800c187314003c0803cb501e00c80060800a8507b840804405a14800280800293224838802409c660008c60a2c8003c080da8d002fb080100824d2b0000f080c2080122303534481ea0907f801160801b730925248438d66b44003a0843c2d000078809625290c0012080c59f0003d880020592f400160800773027258801a3a2c74002e080bce10011b880540815cf1000150802a,
  0x80e1770033e48074080686900049c802801a4b4002a0b51280038138488002a447514002208504e3000270807408682f700011880b408005ad00a000814e08011e700be7484460804d950065088022052bb400bc582104007008000a3324b1c80081222e400f0098aea100001480181a158c0162020ab800160801cb70dc26c801257b8c8000e0800db70014fc8010080025701224c80200800ef9128e3c80642337b400ae0800dfd00832880860802add00821c8078080170f0f6d54802203d0980060061d580048879b28002c733d8001b47ff78802d20801bf71183e4801e232c7803ac86aa200038d56710003414a7f8002c5dce5000120802b1304868c801008034f101b12c80a40801db7099bbc802e23ede800a4080aa7100ab8080120846345000104801e08009c7bc3ae0801608000490550bc803e080103f0012088012080247d00f77c8016,
  0x80067f1ea43c804c080078d2f097c8002081474f00081880105be288006e120e84007c0677f4001a08051890003b0807801d30000360c3ef3d000004800a0805c6f014880800261756c0018080259d0ee48480be080075102dcf080180f7e6000060800709016b548098080016f266b3c801803fc5c00300844ea900011c80c00c940c008a080f1e70032c0802e0909240006081753d000108804208009fd536a9c803c0805b0f01827c8714d3a85c0096080026500b14880480800511477e28803c080050b031f80802605917c005a080317f070e80805a01daac000c1f217c003c1d36140018165f0400062df4000064080b3450053888032083592900020c806408008f50113f4803626fb200020080031d01e6e0800a6b3a3c00681184e4003608096c1003d708024080010f08008830135090030080405d003658800c08009431ee5908072080458f0007b4806031cfb40064,
  0x8079ab0067a081da080b8a50094b481082b129c000c18b234000a08601c70000908012d7483400844140e4004208020ef15b580800c2bbd980020133b280028029e68001a0825e4900008c80040800e8f1781f4815208013430010488066239e0400c490ea84003008693c70000e4800e06fc8800283a86d800920807be9008efc80e8080041b007e5480a802d4d402c60804c7f0241e880ac08024170847b0800e97d8dc0154080721700527482160800647039cc0802a4b666c002004b89c0024080060d031e448024081da050005ec801e080009d02672080c4a682b8002c05f3800010080011908006bb01c7a1000c02cc88006e0800a5700430c802e0805215000570802c0809bb7000cc881b0081bc73000e1884363608ac00801bb5ac0034086bc6900011480a80800aa91ab5e4800808124b500011c800a0277b000508ba930000c0b25980252,
  0x36d5c0044080a98700015480760ece38016a3bb15400640800f6b3405e4815e0800373913fc080dc6a8c18027008000b308001510542290014bfc50000461473cc002c082b0ff0006ac8010081560700015c8056124c10000a0afa64006e08005571a43208036ca502c009a045840028a0b8b0400240800971071f74804008017950a8b1c8092082f7cb00094081d405a5a8037008bcecd0000a880c8084eb2f0002c88006050e6c0004080044f038c948026084e1990001b8803a080068300ba84800e080164f015ed8802809bdd7d00001880028b3c84002808001f3080034702d055003c08073e5001e84801e086e02900006080242bdb08013e0806f530022d4801802b344001a2da4180064661a1002aedb2ac40024080004304991c80400808fc9003c24800808009fd007ba480460800727004230804eabe24400140800d2b03532c80e808018a7030fb4835c664f3c00a2,
  0x8001bb0975e4801a6e0da0003c4b48380058025fc8032a096f6c10000248308080422300997c802e086db8b0000a8801207458c005a0823d9500042080205d0a6000a617a2dc008a578040003c43a5c800c8041788000c1798a0003c08000d3036a8880e838b8d8006c180000d38d600802a0935dc002608410290000a0809408006d3002bf8800e080069d76390c800c0830fc007e746698000c0810b9b0002b0807808023b10b1e00804e0800dff002f6c80721cf18000c40802c804b2286a2401ec0800c310046c480040347640002109550001c0804679000408805451eb50002608003b300b4dc801208004252985e0801808006474a4350801c08004490da2c88020a3826800464b540c008c08013df092d0480120801b3b0192d080e408079cd00050880847fd320000408001b75d68b88018c915d80050061718005e,
  0x800d3f17c61c806cd49e7400b69412e8055801b368003419d04000560ce11c00dc08037f101458c8012080011b0800577029b690002081b917001e8c80280800ceb568ca480126aca400006080a4ad00e2ec802608415d90000888052080246701830c80420801fe703ffc0803e0a586c00120218e00012037c9c004608092470035d08006080f97100243c80420817aef00096080da080220f00af7c83360801885001540805a08027ef001c0c805208069bb00022880485b10e80012026b5c0096080023b01d5f8804408031450005008004080045500a3688018080025913bdf8803208076210047bc80220805fb3000ea0801e0682ec003c02391c0024214074000608002e708003d7015f7900240388b000c801e14001360353040050a3843c0022080e4170001b0806c87aea800560802063000b8c807e0800a670174b08012082254300012480ac081331f00015c800e08006233e2ac88082,
  0x74868c013e0800cb3039e58801e080134500cfb484ce08002230123c0803e080307d0038cc802a184010001e08043af0072ac801c80c67c00b408024bb0532148078080021d8d8cf4801e08000b3092a18802c080076d044cb08012080af6d0003a480b40800119195efc80280800d2103a074801a0800871034f00803c0802d1d000b38805e41523c0044720524003028262c005408025bd00d42c801e01b400006c0800a610018388018071fc80010080d945004b78802c080015b0c3680800406892800a2029874010e660eb80026b401fc004607efc0000209fe5c001e08000ef091a00801e0802b3d00062c800c080092b0a3234806c0802b6d05de4480700800251093ad480440805e2d01958c803c118654001e754978008e0800b5d006e1c800824d5c4006c0d20d4002e200000708000495997a900ba21e79c0062a8f6a001bc080004f1867b8801008eeded00001880f6,
  0x36a798002a0800d0300db748082027f60003e0800b4703d0fc8016080025901f4e8800808016cf002a38804c105150013a0800c4100d3e4801207e928000a2488bc006e0faf78003a080def50025d4802003e15c0090081b27d000544801208001615c42b082a661399c000a0c07b0005c0802dd3000788801608013df14b38c800e09bab0004c9b8038005a1df3ac022a080037300e53083541e9998000c0808e150022d08058072420003004fc800006874a640036668298000c08003a10acad0800e083ad3f0001dc800404cfd400ae077e50000209212d900002c814a08000350c93e8809408003df08005930052b1002a08001df03561c801235c68800260807a0f0003d480040801543000eac80a80800335664b0c800608009eb028ae8803c08003e50a3530805408f2f800423293c4004ab52230003c08008bd00e668804e03b36c0154,
  0x11e580004608010e7002124801a1dd440021a0856e810001bc804806714c02de08006650095c080580c93f0000803cc80002a0e4a9400ca0801cf90007c8801e111fb400260800bb91d31d0803008044f902dd708252b26b4c0154080260f09639c808008077ef00037480a616da4800360801da7006b4c803808746c000a099a3800780807d8d0043688060202818002c0801d7500a42080346379c8004808090430023b88026080038f07c6648012b18b8800965cd01c001e08000470800071037431004208b708500007c8184080160716a874803005cdb402c40dd064004a09e308001c080546d000e10800e64bf5c00b80800371008e2c802c5dc904001201a4c8005e01e69c014408001f700da7c838a0800c5b0431d0801ad15dbc000a0817ffb0001688026039754003c24dbec002aaa3a7000460c04a40026,
  0x1c440009e081333d00023c819c08008270092c4802608014cb07a9008118195210001408002f5016f88800619d45c000642551000d247418400649ddc7c006e080011b020d8881d20800c6d001dc4803c40aa9c005008007098c639c81d80efae400243d09bc0086208768020453668000520d8dec0068037b8c0082215f88004210208400120af7a00038080050b30db70801e081407500023c81c00c81b400140803fad0047b480340801583001ddc803c53e50c0050045db400280802e79001b9c800e150320033a080a18700330c802c40ae9c00ba0802fcf000860803a0800133020d84802412d67400720800fb501e54080a24a1bc400d804356c00f008000e90e8d64802a0802d61000558805c298ee0002408053ff012c28802295d0cc0014080051500329c800608321b50000a0802a0361ac0066,
  0x806713024610802208004bd03d1dc8006080043f6e5380800e5072e4007e03b258000a08005cb4dda5c806e0802e190927f8808e25a5bc00e60307f0008a08001b71f94bc8028080085d21e3f480200a2224000a6bef68001208042dd003f2480140c36ac010604308000180802af1056f1080423e187c003c08671d10000b4832c496b5c003c215f24004e08008270c5c38836494eae000500802267033c80805a02c794002e0800ce500d410801202a09c002a080078b006828801e08007db00e6c4802c080b443000bb480100800fa70b8014800e05de18008e080004703564c80d22052d8013a7c9acc00dc3467040008080153d2a060480603567440010225774001a075f080016c7eb1c01880800935001844811208934490000a881a60800b5d01294480040801e4f00810c804229e6e0000c080e6f3001848803e040dcc0046,
  0x4ed7b40024d2442c00400800167018d2c82f663b3c004c208017e100dc9c801e081a123000580800a0808e91008e5c805408004eb006bdc8012101b20009008001e7011280800e08022e10024ec802208002817306208084080245f000a6880420baedc005a0801147004ce0805a0800cb9004ac480200c037a5000004805808032ad05904c80ae09db6000240802acd0560b8803e0cda9a100000480120886e4b000028801801c5880004177540001808006a3890910808408413c300010880080818f59000778808219623c00382053c4013c08636fb0000248024ba5e8c001413f984005a08522800280800c31061698801801e31800c6082134d000c9c82dc2fa72c026c081f59b0007f480a0089bec00d808000ad0fe5ec802a47dc48000c0845a2b00033080080806b2d0016a0803a828444004431319c0034080008b036ccc805cdbf0d400820b01c00038,
  0x80018513d10080120804be30013148012af67e8000e080017507b34480581630ec0030080041b757c2c804a0805e7300e96880600810993000de880ee080364d000d44801408008230146fc805e08b2a8000c48ebe00060062160001808002cf08003ad0070510018080003d0b6340802a042aa4000c08018b90010148062dbf010001c080d4e100718880180d6548000208086a500352c801208089b300698080700800bb90082e0801e5e424401bc080159b02f5a482485186a40030234a9c007008f67e50000248012080010103b538c0b604534c00a60805e9f002340800608000bf080036d027fe5008640f68800c4080008b08000ad01fb6100060802d490070bc8168080c7cf001af4804a13d690000a211be4009608198d3001530801e5d9ce4001a080004f0800191587c81006c684248001eaecc44007e42b3300012082b6f300014c801e0800449a938108016080277700207c803c3135fc00bc,
  0x7748bc000c080c55f003fd4801c08001bb011f04802408f08a500002480902532fc00380812d25001294807e8c1a90001c080160724fee8802adbe7b403f00521dc00ea0c24f0000608002ef02c1e4802a1efc300080056a70004c092d480006080141b0772a4800c0813ab700018c80020808eff01039080a801c1200010080007108006ad026b81003e0ad6240094100000d81cf8483800807033003b2c806c081a55b0009a48006486298000408004d51e92d0801a6f96140016a7a3f0003e38a884005a0800aedbcea60803c080191b1c1d88800608a15a300004c80880819021000204804e041a30004e058aac002c079c04027008cb00f00001c811a08046b1004b28807c080b119000bd0802608007ed87dedc801c0802405102bc4805a070d28003c06108000145def080048023888030c0807f87003290816808007f70554e0802e0240240042,
  0x5a62c004e26f79801e0810fb8021603f2cc00ca0802e1f01861880186b40a800200386a8003a08005e703a80c802a0800e8700564080440b01e80034080019102c3d081b80804d2f01efa082b0979800011c08008db060d788034c04020002c0800d810022e8806009efd800108fc208008c2e8bf00004bf17f8005a080006b0802a4800e0ac4659000008807e0a1f840010080011908002510bb56d00680ec15c00240427ac00223723c00036160bcc004804149c0030080616f003fe4800608001010b0f28800608949b50000b4808408781c00ec0800d036f09948442080a93900055881940800071021f40802e081d2cf0002f48020332354002808007610cde2483500802f5100884c804815ca0c005256c100001208003df4a7cfc803e869060006a0bc334001a0809b95008b28801c020220000c750c48004a,
  0x8008c30c8ad880480854580068233b58005a08000971041448172080046905ceb081b871cd4000040392b800062de634009c08006c50077c4805485dc64003c0802c81011a248006080011b16762880bc082d7bd0002f0801608f117500003c80660800b9339e17880380bd42800363e9a7400120ba6f8002a0803b210039ac8010080254f000b34802c8d86740024d8ccec008208071690195c0806e0803e0901eae48114080092b2444d482922c398800a201a6c400420dd4f0005c08013910036b8801e080202704218480f008048a100119c80ac085feaf0000cc834408007c3014794808202d078000216e30400b40214dc00100802351009edc80500804b6d00034480368e8080004c08372250000d8800608070ed00168c8012082c189000108801e0800065080017f497bd5002a080d8bf0003d8807e08018b300981c802a09a6cb7000018801e0804289006894802008003c701a2e48024,
  0x826ccb00021c80021799a80070080b569001458806e01cba400300807dbf000cc4801c6094ec001405925400940800dbd001104802a0800a75939db08054d425a802de0821240006085167f00004080240802263001658806631c684015008002c5068414827a07f5d800b00802db300500881620805a9500cd6c8048082cc35000a5480401b2514007208000c70c6d8080062afdd4003e0803bc3010748814209f13e700000c80120808f710037508036080061f024864805a0857619000030801a0802d1f000f64803a1a86080054044fa0014008000670c83e0800c08007130024c880880e46d80066d4e5fc015c080064744cf64808c191eb40048b0f7ec036605c84001420800e3b016a6480060800277091410801e01c2b4002c0800be15a784480608f1484004808002f934067c80421ef81800e208000c7742dc4802406da4c00440368d40046,
  0x8002e7037958804e01e3ac003401f9a4000201e7400004177cd8004a0f6db40046080028110d86880d80de10800420324b4002408003d71730f48066081c79f000270800208276df000fd4804609e4c000245b0338004434c93000fc080024101d2b880160816dc500027c800c01f79400240803d8501296c806c08012cd03b9dc800e01f918001002095800740ae2b002ca0810ca900014c8154542064001808306b3000264803c077c6400060df6800020080d03d0001408034080015b02a048806c514500045e081574f0000d48066d7912800120801f0d0017a480067647f8001c431fd0007a094410d00002c823808336d3000054805a5d0588003e01f444000601adb0001801b740002854d9b0002c4afe2800700801349053778802c08001c1171ca080400264600078080227500711080a2,
  0x80a1e3002fdc8036030ae0001e063b34000c08036230016ec8086080da5f00098081540f50b800660817aeb00065480500801147029d4c800c080058100ef6c804c080f67f0001148006580ef0001a28c7ec003409e09400780807e6b003f54801e204b28001208001c90210fc801408007f7005014801e080008308003590438a10012089ca40006080002b0798d080760232a4002004b824013208000e542176080160800ceb06252c80801938f400340801b6b00089480aa0427b8019807d2a8006401c5c00096184f5c008c080055d0050b4803a08553970001f880069e556c003803ffd4001c08093a7000b6481be22241801bc02e8a000f4080834100a998800616d21400060bb6e000a8080047f019470805c24b48800240737300052080279b0006fc800c080d4f5000324802c08000b302d64c8070823c14015229688803d8,
  0x3172c000a08013ff005190801208016d90028ec8006080013700de00804208001615be8ac8030081106b000eac80560807d330097f08082080020b00759c8030b30994006c080094f002184802c088d7c9000134801015480c001e0800061080008b026e81002c0801ab1002038804208004b10c9f2c800407359c00180802e0d0021e480380814225002efc813c0801c4b05733c846e0800cb300cca880120800cbb65832c803c08c1aef0000248024084ba6100018c8020033e3c004801ea6c00de31e898000405a9f000500822021000a308090084f9c3000170800c08002b3011ab88042061c9c01ae08000a301669880e60800335075f94800408015c103ceac804a0800185030490806408000c1036e28802008ea6790000288070080cd6700505880500fe39800300805cc900bc9880fc50c150065208007cd0102fc803602c8e000060db27c00440800ed1005ca4807e0802c9f000a10801c0800095080098f01b8590002061c840004,
  0x7ace20001e0808ac70001a4800c080de4f001e9c8030080082914e07480aa0882e8041e08001b104bc54809c08003a14412048020d17f64044804db2c001a300aa00028080112700b37080aa23a16c00186e654c001e08100b5003fd0804008d4b0002408098050013f880320802cb300af24801e05d418001e8a635c00520800ffb128bf8802003ecf80006020e9c0004080013908001c902ae1d002052a99c003008001cf08003b90126150012080008909e2f08004105df8006e2cefc400720357b8005405b9c0000a0ca2540030080332f01f284806e080154100f9b08156080235900cfa4824008000a36165f4832a084ccdf0003d080ae021e0c000c0806343001a24802805f7fc00060800af30b50e081200839335000360811c022ef8001c0800a6334f8f08036042eac0006080010d02c71880a805fec800143e1400008e0801625000ec48050,
  0x80025108004c1009525002208a798051011c9e8031e0805d3100395480420821aff0005b882041efe100044214678001e6afdcc00420c5f380010ce46180048930c78003e08c2a590000448006080f08f000190801208000a7044ec480400251f400300e6d84000e0800d2d024910803681c574000602844800060801feb001054803601be000022080038b01266c80561000089415570801cd1d85800384a750805b808004270553b8805a028ef400240add1c007e08003df81c500801c084846f00010880a8080a5a9000168804a0800c83268ce4803a0e1e7000aa158b6c0042906928011408000f106133080288994600062070c04003008000bf7a04a4808a34c0180064088e8110000608036797cac001e0a9f68003c08000bf43b00080060806f830008c4800675538800180805675001c388002080055105b324800a,
  0x800fd30018c083361e5d3c072e08009ad03bed8801208005a701618480180810e2b00078480040424a4000e0803d85003880802808010bb00351080140803c1f0055b8803a26cd8400120bda50000c0800b89020328805008006d3032cf8801e080017b028424804e857ea000700800029173400803208028f7001cfc801807eac4000a3d6ed8004a02eb4c00667c38c800040803ae101af108068080025701bbe08100080026901faa080900800923016200802a080010f036b648206052fa005f409d444b000008809657058c003c2ed1f4000c08033d30220cc801c1a52b4002a081188100015080ec0800c5b3db4b880460827767000fb48012080112d074d48800eca14dc000a062a18004408008e900aa50803a080018d027e4c8068080137b0025b48028087a44000208108af001508801e0b3c44001c0a92fc002408cc9fd000054802a0ae8580030038f2800b6,
  0x4c74380066080065b270844804608005db008070805c080103d00a2b8800608716c003408000f1020ea4805005bf54004e08645ef0001d8804c0800283017730803808307250002808004230658003078eb3800660803f790188048006080007f080011b1523410008094116f000010801803c400002808012d12ce23080260802e9d0362cc800a0800fe9004a10805c0b6a0db00000880a20800fa1055ffc80b8034f8c0014088447900002c80cc40ed640172ce60400656361b6400a8106dd4009404ce3c002a080010f08001190346f90012080b66300021c80080803103014da4801e0e1e9800104d5ba800380807507000578802a40309c000a08007510d5ae0803c08000650b06888042080004f080010d056ea500420819a6f000420802408003971d35f8803008010250a38a88020c35ca8000408062950028b0806e08014710038d4806a08020e3073140800e04439c007ec0983800040800c070290a08030,
  0x99d44d00001c801e0840b4d0000b08018080141b04a800801c0802597003b8880080825c2b0009988060080390104d018809c42cac0004008012b300e1c0807e0af3d4006c08139670014948042080234500a3c8805a3409ec00140800e573e53e481200805d0b02080c822808416b900004480062f93b000c603d24c007e139e98039602455c01f2058a98001e0800b4700dafc804627867000664054140014056a6400105aa5fc000208b36dd000028800a08000670273e4800e080143b0045688010080c301002418802a0803ec90026648030086e21500003c801806782400724d5e6000540391c800a80800e355a97688018b1b1480102080035f004a1c8050085cc090002548070080015d023b8c805008008cb041ecc801c0804e37001a1c80ba05413802c60800071d317648310024f0c005c195d9400123645a00042b047fc00ac0800f950014dc809e,
  0x7c89b00052080033b00b5a4809081d6bc006c08012fd0010ec80261e59380036081122100028c802406da7400661eb4e80024080177b003440804608003356ae96c80aa122ce001a808003fb0053d0800c080006512e688802c0803c17006aa0803406dc68000c3c88200404a1f798024c01eb000016083d62500003c800208eaf7f0000108024a5c218000c04fab000be02b05c012e0801e2b01e8a880b205b3ec0012082148d000330803e081479d000104804e080412100047880460800d010020dc8024080909d01100480629dc360006c27daf800041000043840780809c1720c801380800649086508805a17493c05100711fc00420800dab001380803203892c003c0803d2100820c805a0801aff0089b08006111df400de08242b70008a8801208025f700e86c806c08078e50008ec80400932521000024808439221400a801c5b40074,
  0x412d4005a7060680020031d08004e0805d17004ff4804808068e10056cc800a080010104369880842154c0001e021f3c0020080015126900c806c049b04001c08002cf00774c80260c16b80042123b8400220801591000ea080023a779400300800137080080f010f0d01120800dbd02f4488132042bc402cc0802a5f00097c805a080033dd0dea880126d90f400340800f6719cc1480560800ac175cf1080901370f0015a0800b8d0032dc813e01e8a0015e08002e31be0bc803408007d300a9ec804a0801645003f6880300812095002078804e0800257dd20fc804e08158b1000170804c01e94800327475b40028080312d021894801a0801549020f308064080028d94aa488012080166921ec1c800e06a4a800284c1658006caf9920029608047b10093ec8168080d43b00269c82a00802b27000754803a39ce10001204b7bc00de08000addc473080840ca398002c,
  0x800347004ec082f608182530002d4801608001610b46188014080008908003ad04f101003c08002c50b3d58801c0800ffb013350806808002510ba580803acb369400a40655240082a2e4c00074080f9cd0008988168080013908003a101d3090028080023300e3588066081bc4018c039edc022a08000e904a980802a07063c00300c847c002a0801c090035f8802e3a26cc00180800ab53ff3b48042080092f1a12888108092628003c0803e2f041a60804e1bf48c003808050d5000c348160187644004a08001a317fd808166080153d004b0c803008021a101089c808c080013301f14480700ae3840002080249b00645880240800665732490803005afb0005a080040f003f0480280802f4b004224802c081539100088c80ca0800c9d0134408128037ff00090080692f0132d080100801a93013fb0809e0804d51008f3c808e0d414804685a24780144636180001e08284890009cc8008080133704bd34801c,
  0xb07e4005008a00400288d455400aa080319f002c7880049406e0003211938c000a08011a5000eb8801408145d9001a00803013eca0003a080089f0592d481b803db64012408000e5054e34821e0b9798002822b67800300800bcb2498e8800edb06d400300800d2b02b1cc806c020b0c00a20801f0f016bd080523887ac0140180a0c01f874c734015a02341800ec84805000400801145001710801e0ff33c0030637d7c000608026830068b8800c0800283017d90803608d2a9f000054801408005510ae1fc800a01f57801f2080289700968482a0080981500018c8018035ae40086080038f004be8800c080006111a0508010080026b01aa908068555d00008a080042d00fa9c80426f306800060841ed500022c801c08001d303cf0c80662ec5a8000686b71c008cd02884003c0807b350037dc80120fa49800ac,
  0x16178403cc080066527beec80260801b55001fe8802e0803991003b1c80384b2ecc00127fe178002a08009e338174c8018bbfb44007e59ada800ae08001150d1e54804e05fe4002622ac75c005642b3b00040080006503fe70803808010a5000ee0802a080118d00a03c803608000df13a8a0801e2d57dc002e080fd7b0008e8802c083f53b000250806a08001b7080025f020b5d00a80dc7040042080e4f50004f881c80811be7000168808c2e59a0004808073c9000bb0802415527800280a1088001e020964001401bd9c000cdde65402202aac8c00360274b0002a0800d8705abf480023549c804060828540164081d04d0013548042099bf1f0000208006a28adc007c0825aa50009b48036022b30001e0401ac005c080061fdded0c80be203a00001408001510800239014399005823e188001e,
]

theorem S0 : RSFrame.seg 52999696000000 52999696998346 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410500010514500114154554545014555554114515115105145555555155555155155105545555145555555155515555155555145555055551555555155555555145155514555155555155545555155555155555155555555545545155555545555551545555155545515555551145555555555555145555555555555555555551555155555545555555505155554555145555145145155555555555155555555555555555155555555555555545545515555555545555155555555545555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999695991808 0x0 D0 7642 = true := by decide +kernel

theorem F : RSFrame.finOK 52999696000000 52999697000000 52999696998346 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410500010514500114154554545014555554114515115105145555555155555155155105545555145555555155515555155555145555055551555555155555555145155514555155555155545555155555155555155555555545545155555545555551545555155545515555551145555555555555145555555555555555555551555155555545555555505155554555145555145145155555555555155555555555555555155555555555555545545515555555545555155555555545555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999696 * 1000000 ≤ n → n < 52999697 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999696000000 52999695991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999696 <= b) (hhi : b < 52999697) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999696 52999697 RSData.cov b hb hlo hhi
