-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999944
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:18:45.017976+00:00
-- url     : https://prove2.me/submissions/f9cef514-3023-41ee-b511-9d4de9f04f71

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999944. Every even n in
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
  0x80269f000df8803c2a13b00036063c0c0002080103f00e7e0801c08010a3000f1880207e65a800f408007c300bdc080ce08002e371659c80580800b2900278481d0990cec0052218d3000120800fef06f36c8050080796901402c804e080003d3aceb0801808093ef010760807e98635400a808000179b86cc8028122ae4006ecd5ea80046080d463006e1c800603e7f000368307e40018080107b0094bc8066080521902c41880060860c9500003c805011f31400a804508c00de391f70013608001330569dc83d2a3f320026c080215b0f6db88006a3c2dc00040852f7f0000548038362d14003a06e1f0002684c22c000cb6d7640006080bc99003ee0801e08003010f5b4c803610479800a808009e30093088028080004308002f524f3d9000c08015cd00aa40800c245f28002408099f100ee2080180800b8d03d9b08018080026b08007db007501004a0800dc700326c953a,
  0x827f88007408783df0000208082080086900b39480146c1cdc003a0800b51120600805c1d4e1800580813b950019688300080264b04ce7881860806811000b04833c080358d000444800201d8300016b420c400b606d838000403d710003c6245b800aace068c0022dba02000060a992c001470bcf4002a0804c0f0004888048034d48001e097d21d00001c806cd45864001201d8f0000611525c0018081d3cf00013c80540abdb4004e0802b27042c708004080207d000738801aa3c99c009a0800335012ba080d8215070022a657364000608009c70021708022679a34002c4ba3f4003c056c7400100803c11005a6c80967ddf30004a2ef684001838f084007620760000500800c912ad0a0802a08000a708000d30a105d00640800191032214814c08030e508a3ac819609a38001944442f80028,
  0x8cf06400080804ee900b30c805208004d50188d080540803c6b0003d88038d5b7b8015605536c02b80801b31000d3c802e9ac1a00024080095f31fd5880208ab7f800586216780018080bfa1000918801ebd257400061e3b1000140800e4b0020f8801601bf9c0008d84ab4004008063ef00045c8056080011980c5a08054080c2d50008f880ba0800f2900779c80d0080028301c6bc809c21d53c03f8029a0400663b1c70021c08098290004188024080f341006a30800a0804e35010d64800c08336bb00012c807808038330231cc800e942ce8004c080075118a1a0805a08008c36b529c811608692ff000200800401ad18000c080198103efa0800e246fc4002208013ed003180801e08007db00225c801e068238009cbca7b0005c080265900c5a8800ace26ec00081086f400220845b39000510803c03af68005616f8040010080e07b0008dc8072,
  0x802ce100603c80240b085c00cc0bcfdc003e08002230068b0808a0802335045b5c801808055070011a4800a0800e710697c88044081399f0025308018080175d0268c08022c1a7cc00a208002b30188588120080169302f298802408000a7132990808c137fd8011826d07805b88a6e8800ecc5b8a00010080082700c3008020080160900dcc080060808b5d006fc4803c01e93400220800bb709dba88002041fcc008208003f105f5b0804e09a170d00000c8030080607900030c80141f868c00644db58400aa13b23000280809cbb001fe08014130628005e08922c001208077cf006228801a0af2dc00340803a31018aec803e0808e73000440800c7736d80040056148010a08167f90000bc805a90a16000c408038470029b8800c080019150bd4082b4832058023808040f9008148801a08b157700004c807208000250800125061271001c2dbec800121877640048,
  0x80130d0557308004b16e2800240800943002d0080080803379010c10802808002572d7b608024080181300cf1880b0080156b001838801c08002f50339c0808408082c7001428803e0848eed0001e4807008abcbf000024804208000b5a92018800c080f3af001ec0805c5880f8005a080060704c00c804608046f9000d0880060800071080007f045895001808006ad099bf480304d331c000c9b61b4001401e4fc00220800fa338b188802408008ef0094e080240822a2f000ac8802608042830007c48070080028d0092048014080934300051480840caafaf00000487240234240032058bb00004081a357000c4880260800745236804804222e1e800700802bfd035d18802a080a87d0016ec802659120800220a1b5c000608017d50b3268800c081267d000630807808000890281a080807ecf20008402fc480042080312d031ad4801808012d101f4a480060824ea10008088028bee8e80020080c03100075880700847ae3000108807e,
  0x80004f2786808028086af0000217267c001c3bad2c00180b98bc001e0806c59010a888006080d3b10005c48032086f467000068801608001cfa3302c8008080088319e8d48018080005302f8cc806c080024b1415a481a4080263b0006f480ca08001b700820885b46675d0003c3889d8000c080098966bf00805e080048110221c800608016d9001098806c080025f0282608012c044dc005a0460c800140801e4901df60801c0803e05029598807808000c708001cf04669900022c0344008a38fa2000b89485d000bac2715c003207ba5800666693ec007c080d4f90002f4806e0f2f98007c08004b1080060d0045c1002488bca8002604a26400060ce7a0000acb9bec006608007eb00294081ee01a27c007862c9b405d608234c1000a4880341f2a200032080471701d524801607fb300030080071f308310800208792a100004c802e0811fed0001b08020,
  0x55d648003c4c6c0000285afb70006e0881840012080c9d90009b080960808fc900049c810c0af0bc000cba85ec0080080050901795480462adc68001e0424a4004213f1b80596041ecc01bc08005f309dc0c8022081918d000ae0808a0810e4d0026ac802a043428000c01c3200026084402300011c802447966c000a0801867000a38803608004b1c3a9448044080050b26320c802a2a7670000667c52c0016080003b0800095199999002c0d1f20000a084b39500015c803c08c0e23000054806e08009c70a4f1880060816ceb0012ac8028080009707bda4805c080044f0ad0cc806ab8701000d2025c8c0038133cac004c08078d3006b1c802a4ecb70001e08c2ec300009c85fc45646400d019c9ec00800800be10013c4805411404c001e01c5f8002e080013902d21c802a1ff758001408006b997a840801c08018850455888044,
  0xf4f2400580624840036080016708001a3010e61009c08006a3a04b68800c080010f0d2690803e0e11840028081f55300093c802409fc89d00000c8098080006d02191c8016080011508004d5012d210044080774b009d588028080c4550003488014080a11b0047e08034080017b671d7880020800f590820cc83ba14e3c00334080009502b3088038080051500a1a880100800a7f2efe7880fc080058f612810808c080047fdcfbf8804808155150000e8802408001fd100720801620a414002601d4980016821d3c00200b870c0046080003d736710803608048590379bc80e60805c0f0061e88046080022d05a09c80380b7d1c000a032688000680181c00cc059a3c00180800ffb02e0d480b608951a1000028860c2022d0001008c25f7000030801821918000b03132a00010080052704b0008012080041900627c80788cbadc0066030660008408000c5017898801408004c101b1d0802a0839e5f0000f48012,
  0x832a0b000048801a08000c502f17c800a47da50003e07ab34001803fe14004c01a52c0002513c080082032f9400305c01fc004408029bf014d44802e083a45100006080082d89500006084b419000074803402f10c000c11d4140048080004716f7048230145b64007632bc380030a7596800aa08002510082b480b260849000420800b1b05253c8114080215904f34481bc1aa98401dc056f2c001c0800af104dd8480202f7614000a04873800302bf6c8000c494670004a08245c500012480060800355085390804808084f70001c08012086f869000154805e037f2000544c5fa800508424b800460880d530000e4802c0809c1100052c80760589f8000e0c6c99100000482e80813d9b00016480ae15880000e28b3c8c0302080169702f048802277f994005008002c50b990c801c3a686c0050,
  0x80028d026c00803c080139d11cee880cc01f9700022080729b00753c80180a5e41300000c80444def5400120802b130168108022092ad5d00000c8098086049900013c80fa094d2800c2523f04004605e4b8002a01a8ec006808275c500038c8078375694001e0801af3002a6880101248780018224aa8003042eda8006e090c66900004c80480800acf00bc6c81b608038ff044380814a039f7c0034080438d00dc2c812608186d10013088180032388000c0800bb702cd60802408011a10019c8806802c518001e0803a15000b148012709d78001cb9f91000260801bf700416c8028082145500006c8018080047f01317c80b608004e100909882866abf6c002618b36000665e4c3c001c89c6ac0072382f68001408008ad0023b0800a080097746deec80320800841003b48800c07bc400078b3e55000cc0806c19000b9883d808026810049188028,
  0x8001c101ac508004198378002c065570005a189b54003a08014590303188018174fd8001e080352d07a6f4801e092580000608025ab02ca24802a0802b6f053be081ac080071f3236d881ceb1205c003a026fe8002c08001610800287014b61000a7e8b74003c0801eef010f8c80360800f3100a878802030a048005a08008db00562c81c6080006708001336ac939006ca01970006c0800a63013f38801206ecdc000c08266770002948008085a8b700005c807c080076d00d7048096054dc8008a080074f49e15c81a4085fe6700003c80800801f0f000fa48006449b60000a030924008a08016e10015a8805008000a70c4b38807008005db01d7788120080dbf70002e880fc01e480001808001610965d080684557800060031f400054031be8007e8832640018081cfdb0000c480600800e870026448376080120d01d04080ba08001910123cc806c68184c00720803b03026c108008,
  0x801319008e5080020801b3b001a24801808061930019ac80c408121930002348032090d2eb000010806a080030100be8c80780806a9300182480fc6d197c01b00802d1d003a7481820803ec9009bf08064043e18000ed11a34003a082e9490001c880321b4a14001e30bff80006080395b0577948028083353900036c80de08005e702c4c082a00800025080002f69a8010014081d839000218804e0801d210e6e24801c080368b008a2480024b9100002a9a76fc00c00f969400541293ec002208000b508004ff0192c1000804871000040802b3f000cd880ce02c68c00a0080024105d084822a080010f080011b09e589004e0c36ac3000004802808020e7002acc80060803e77000c00803c08014d500c2e8802008000950800529018359003a1705bc005a080002b06fde080140823c11000238802408025b10058f0802208550e500006c8024039dbc006008016d9002b5c80143b527c02a002a31c001066e1b402ae0213800168,
  0x6c92cc0066059e78038a08026350086248016080b1b3000468800213e4240010080103d00a8fc807a08239ef000100808401fd9800104993c8041c1feb600024d83ed8003480b830002a08392b1000144801e9e7a20001e0800e7d0073d48050080065b00334480640211d4001a080138101f7a880880800067033c1880060f891c001e27dcb000480804e0500102080980805dd7022eb080220804a41009abc8014387cac00b80d431c023c080664d0005848004161a54002c0808215000314800a08029030daa788012080007102f6ac808008b473100004c8022080028702b2c0802a0b049c0054053dfc0090080c07d0002ac80b602ae78016e3c376400544a245c01302b395c00aa080024b03808081ce0b7bec00be0800b65017e0880320800a670038a481125c5aa0000e0804513000814801005199c0072080071f002dc08018,
  0x144dd0000a080160f000e4c809601bf30000c080008b08000df0a91b9006c06ea000062251a4401b4032c0400ba48ada0016273db44006808018d712df848048086f9c0030080003b0a0e34802e08002cf3e20808050080bde3003e608028a7ff1000a8045fc0001402a4a8002a89521400242535dc004e0802a130274a0807c3000003a1b36880801856c8001c0800653004ef08002af33f40082150e28001e0355d4000e0800923003dd0821c02453801a208085d30028d4805a0800f0b014ee080260800bcf2970d4801e081958300066880fa0228e400f208001c900854081d408008150583b8802208006bb01c01480120811339000270803008000bf097770803c05bf68000208048970085948042023a100046080050b01413c80ce08043cf009278802408006fd2ffda0801c02986800248932e000322395fc004603cdb00026,
  0x18a56c00240801915108dbc802608013d9021460802208000df0f66b4804804d43c0006149880010e0800049080023b0be9ed001e092b0800360894cdf0000fc80120889e190000488030080011500e71880320b822c026e0300a801b6080fde50001a480b4080357b0016448066055218007e0800371042f6c833608003d10a4f10802a08006cd01995c800808377b3000064809a600a980024080010d00fff080540800e5d2e7e688014080bc830003408018075d100048130880005208009a3005a84802608013f314c7b080360ce131300000480120bb400003c19f3280078083464b0007b880a20800c8303634c806a080035934b480820c0445d80132080136d1dbb7c801699148800800821fbf000e38807c080013908001e711b6e10012080179b00f75c801a080141b00f5a880220803901003a448084080017b330f9c801a08000290e3468804801df7800780800f29050b5880b4080059f0027a082fe7fb36c007a,
  0x15ca6400180965a5500001c8018080026b080082900956d005808008e9153eac815e0800059080016f031e7102520c1d9c005a1320c80072080c3d3004964804208400ff0000b080040da7d8005a080ce93000bc4804a0861043000040803a083e14002a03f258004808260c90000a8801e03de24000e08005d50047308016ac191c007a0804fbb00743083de0eda0c004608011a70c41288344080050b0800607003da1002e0801a51005de4802401c50c001e0801693094d40804408022a30007d8803408005fb0753f080662420f40006214368001e21f4ec001422b2a400ba92c1e0009a08320b70004448018080597b00e87480062a489000360832d7d00024c800c0800959489774800608013910014a080360803a2700168c801a9b8480000a080fc9500056480320800fa3248948807804c478003a146c040020080a2910002e480403eee54004a080668900d4b0800c087e6650001188022,
  0x3f47c006412d80c001a0802f4d0008c0800c0867393000058804618b97c003008003c7076df480aa05ac0800042ce260004a78ec84007e080d5370044b080280804273001200818208003cb15d8948022080013300c2b88012907074003c080090500224480060802881001050805408063eb000eb8803c0801f1b002eb08060080025707b9f08006080b813000234818c1816a4012249004800120801105000e84804c08001eb03b55c800e01c4f00036080154308405c804805e9f4005e27001800140800b6f005b10802208003f1005754800801dd4400400a0efc00860813db3002830814e0800f4f01b3cc815e08001010464a8808808005db22e8288176063ecc01d866c5ac00060ebaa000620800493007ba480220803335002778803e0800c6103c40c803a081321f0019f8808008006553a5fe8803a080043f0d9254811a08013c301608081740800239bbca588030080187f0019c8800e,
  0x802e0303ed6c805008010790699bc80ee080016709ebb080620807051000214802a020e1800f0068f38002808026ef08e878803e080b1730006bc806a08bb1450000a880500454880082080055700530480680812dcd00019480a8080ee4005a054880003ad850ac041c08000c50800223040935012608077f900a018806a1dfcf4002c08032f3000d9c802208003f109e56880ce080090702753c800445cc6c000c0800295005eec80260800e59002930804c8115180014081aa530000d0805e0800419005a0c800c0801d09003804800807d494005408006530124548012029360003402fe38003204334c021a4e76e0006206ebac0022080078d011718803219702c002e08007eb22924880a24f79dc004e080150b0a1d7885ac08006d95bed2080a80801fa50023708020092770001608080e700f87c803202c7800060091fc7700004080180806401000a10801e04f82c000c,
  0x2e58ac00300829ed5000aec800c43ddb400180800407003abc801484832c0028088d1c001a080440b00107880041fee700006be1de400300807e9101431c8008c3871400a00800c5f07a09480960808e790003488194080017b07c58081185d83d000060337d4003e0801d7b000fe880300800a970747e880120901d1300005c8022047a00003208016f7003fdc806003ea74002a080060d25e658815c0800a8b31bc70845001e61000a80800fe9034c60804808044d700319080122f173c00340800e5d166eb4801e0cdb480056aabe1c003408001b103e10c800c080521b035184807e4e2a60001e095045b00000c803c080a1fb0002ac80500924de300003481cc0801c8b0ce0ac8072031950002a08002a143f6148060080664700ac44800c0a6fb6d00000c800810093c0046080146f130038802a111d5c008a64e060000c0803bff0034c8801a08c212b00001c8004,
  0x801357011bd8805208000c123139c804808130cf000774801ac959800024080d58006408004c108006cd0039f100320803173004b5c803c0801d63004bec800ad2f180002c2d1c18007c08000a751693080fc08003c70054a883c60802ccf0015548228b23a9400a8082c7f5000744803e203030002e08010fd055374801a0816a8900070080ba08058c100051480ae0f5330004054d950003608045af00588c8012080cab5003660800e08016451722ac806c0ccf34001008007d3003fcc8002080121d00b608800404e600006257343c0006028130000a077bbc0056080012501c850801808008bd438440809c082238b000098802408175f3000140805a0b33bc00840803d790095b4813e4d72680226c1dff40008085326700018480060576e0001e4f9a3c000a17631000180800119490260806e081941b000a2480ba0802c390411b08508080a3e50039c0801446bc080016,
  0x19cc30006a080020902df5480920800b1109bbb883340800449086f1082c6084248100017c80be080009708cd4880480800a6159c598801454ac10001672666c000e080091d01c01880880808fe100a818801e080632f0240b4802604c970005818000056d9980804e08008e9dc25348002080006b080010f0abfe100761ddbf4003808008cb092cbc801208016ed0024a080a27d33440072119e58006a0cb60400500805cd70006dc80460235f8001208000a349e80480262019080144074bc001da0cea4403ae2d28f0000a02781c0030080ab9d007a04800c0c9144001e4f4b38002a08140650033248002080478304b970801e02178400221ff470001e408a14005608002094de3e88010084159f00007880620814bff00050c8022080076d13d280814c0804417000cc8813008006ad0067c8801a01c364000408238e50006b4801808005fb014db480060905d00014,
  0x80358f000fb4807208006bb59c538803808017e10b0b5880ca025d7c002005f164003a0802cb30007b0800c03c3d80024080311903b3d0804e0800d870282fc8032080016f08002a5021651003c081c0c9000aa880066880f400940800c890d2aa480a20ef8e0008a715254001a086542b0000388028027318019408001eb067ba0801cb9eb78015e63e96c006422f68c000c082ce4500006c8038254bf4008208031b1003678802a0802b690511bc80360800287035298807e04167c004a08454e1000148804008002093cee38800605c69402d61639b0009808033b9001c608060080c6410006a080d2024ca4000608055b70048b081f20e125c009c464d4c01c608007ed00aba88014074420001679b4d40018050a84000658bd9801082845c8005408086cf003d80801e08001d319ce3c801a779ff0007270fcf400120f2eb8006c,
  0x85096c001e1849a80030080597b0012388010083508001827118800200355e80004ac179000420805171001914824c0e1e64003c12cc84004808007f7749a3c80360857c1900018080ba08000a3022254806c08012c111877c800e086c8210000b8803a089bf630000b48002080103d4ded20802e080004908000a7032c4d002a07bed0001e080640900560483d2b0e2f0003608008dd01cf148012080028300ca808032080065b00517c80f40815e9f00081c800604a6280008409d48007e193864003cd05ac4001e0a383800241d2720003c080015d09f53880a0080036d0062e8811c08067c10007f08036127d54022208026dd00238080d884a3f0004847c2c0000c0605d8001cca8930001e080039704542c8012112470003c08006230070f8800c082f447000300801a2282bc009c4b9db402d608107690003e881980217d80016,
  0x8136ec002e5754a800c0633558000e08004b10eed14801053936400549316a401320eb23000d4077c78002a080994900028480e4080867d00662c81ec080021d014e34834208001eb291430810e080775f00aef4805e95bae8001408027d1007c90803408bb1a5000018801a080017f01b4f4800a0801f4b0263408012088553500005480480718a4002008079d90003bc8058093e04004e080955f0006008018024ff0001208033d30251ac800c7e53dc003824938c000c7e5e64003a8cd9d800cc05a300003c080122b1ac9288038b175c8002208007d30849e480b604c028013c0804291000690801408033eb0009888070b36d78007425ac00007202e4fc00ee080075501b6c083925a62a401c26234680030232388004e080045519cd14800a0237a800f00ba798000c083e5ed000150800c223818001a,
  0x5eb600092080102100202c80284b3984000e08055a900257080240801b7f13914880060816da100026c800a77f9e8003208051350361dc80360803c170347a8800608029ed04e64c801603aaa000a80800035080003b3e8d710078080963d0001e080080800abd0067f0800a165edc002a0803fe90005288012080015d06e04c80361b5e980030080326b0007f88030081e3cd000828800c0a4100001808011a70054f0801208002390075248006080245f04c7a080c0080460303fa2080a20806e33010efc80c041fb440068080207700211c85685dc114003e08003f5081040801033dce0002c0a90e8007c08000a347b650803608de1c000c08000c1bbd07c800e600e90000a4f7f1c000e08401210002008094080b1bf000168801431d8f0005e0802f45001d7c802404c2fc00440dbc7400060800ec3002c4880a60e568c002a08000f1017148804e0a26fc003008000c5033b4c80a4,
  0x8064a3000b1c80741b9134000c08002b3131b7c801659eec0003008004090880e0801e0800d03004d1c8012081685b002100802a08005f3106ecc800c082b8ad0000e4808a4c158000020801a7b00343c83220803059001ea88014364370001208000df08001cf017a4d0066184120002e0800abd3459cc803c080003b080050304af4d0084080fe2f00033c82b20275a001c208005150074648002135928001e0801105001094800a080085f009978805608057770154b4801c0800f95526e0c802054bc6c00160801391012dc88006080115f01fdac805a080f8cb00085880240c8d30004e0805d050012cc80200ccc397000004808a084dde50001c0804208003d78e1a2c801008096cb002004800e0839b5900020080108db2e0001a8be3f4008e081272100165080e424ec58004e080107302cdfc82180764d401141b4c0c001e0800287095a388516088cc6900001c803cadad6c001c32bd4c00183e88e40036,
  0x800fef09380080dc080b2d3001c98806e08004cf50fdac802a08065110018b8800c0800f1767f9008072069fa400480802eb7009164800a080073700a578803008001b11730e8803e025a44003408010af3ebadc8114448df4000204b0280028080061f04c068803608002ef00c1ec802619d50000ac080a9070004988050080326f010da883300824d6300011881b601c18c02220a10f8006002e748011a0c7ee5300000480160800d3f6e3b988024123090005408015412106a8800601a43c003602ec50001408025cd016588801c1479f000260824abb000334801c080107b394bcc80360802b3d000f608092150b3c0010080144d0ee7f48060080536300038480120808eeb00028880a20800013080019914efed00360800a973dc15880241d5b00000c080121f00e1a8801a0800a1f003344806a2fbaa00078b79390004e0fcc84000208005e71f5910800a0834d4d0006248006080691700519080a2,
  0x2774000764f50fc0018080136d00cbf4805a08005fb0c1290802a0800241029184806004da6c00620ee10800103d35a80056080412100123480340803611005ea480240957bfd0000248006080661d001ad0805416d9b80018080006702f2c880e6086ab5b000034807008017270035c4803608000f1080018504896100200824d2b00032080be32d3cc001e08008e9029b08841408002d7005880800e0854ccd00007c80040b92a40026080397d000b9081200800be15d6d10811202c994025a123ed800105af078001847197800180801ae3020a188042187bfc007808047a503db9c808008076df002114801c08005cf03f1ec8008565eac000608025f7008ad080220855a0b000234803e08028d508a61080786013000072080811d00037480ea0802a2f003a18835eab050400b6080444b0009e08034080005908002771403b900a8080bb1f00079880240804cf100666080480f4290008611b6fc0042,
  0x43ca94007e0802d430206b88042080033b00a3748044ce7334002e2d813000680833151000800801e034f3c000c02fb940064080782b0093b480cc0800a851b5f0480500b1a0402149f7a04010e080094300a2a880f206c16400820803199000a8083200ce140003a0ca74c00263b528000180952873000010805808000ef070620800e0800dc914c50c8006080036d0c5648804e0451e40006080c1cd000830804002e2f000560800de5004124807e0e6bb8007008114a70004f88044080007102d640801c02de5800181f0848003c130fe00060080303b054de0810e091080300002480180832ff900009c82785fad1c002208003290fc6608020080d7cb001220800a0805deb0058d480180303e40008085642900029c800a080771d001368805c7acb40015021ec6001f8080818900571081da0825a450000a480ae080128f0e686080061d3444002a,
  0xb7ec4002a08001990114c080306ac560005a02eefc001447df0400342245a4002607b190003c08101c9001bb8804e09554c00288271fc00301b76a400ce08006a3003e90800a04ed5c005408409c007e031b18000620da8c003c08009a305a12c80b40801acf04842c800208002bd013c78804688fdf40006080138137a67080aa731ad400100806a3700216c81a40803d0300480c81160d361801020826bb70007e484ae0ac638002c68f8f00010474090000602ca0c003c05d54c00300802a9d086eec8044080194500413c801c0801273008e2c802408000d34ac064800e080eaf50040b88010056aa80018089f193000048805c12c6e0008a72b2c4001e08002870ef7b080341c5d68002608013ff040b2c80e833b904000233225800784938e800e402f5d0005e47cd3c0030,
  0x802d650017e48186216db801500800ad96585e884f021e95800060831fcf00009c8018029544000c0b98ec00780800827005d3c80240801df5133224802a0805d6501cde8803201b874000c0801b31005f54803c51bcb4004641776800da08b1cfd00002c801e0800295008f18807602637c00188723340080080325d001b648024080d7110054d4804c2aaa3400567ebb7001da080a5350003a4809608003f100ba50809a080127d0c26c4808c0804159001e0481c8036b74019e0615b8008808009fd050b08804e08003df146cdc80b408003b302c1848008080a459000334801208007c301efb0803c0800f6b043348807e081826f00098c80060806e7500131080040805077033a3880120804d050006848006bbb948004236fd14007e080086900304880d208003ad0057e4804a08002a50427a0816870e73004d4037bb8016209e3b400ea0823f1d000bf0800a08015671b83c48054,
  0x178ba400a01b4bfc0014080081501c2d4805e0800cb30401b88330cc1cc801400800e8f006fe880880800115080028106dd5900ae0806899001e6c80441949bc0082080e6ef0046208044c85438007008017bf061f98801a08003fb0800409014b65009c084e14004e08015910166308016306804000801d7bc007008001393176ac801208019ed00d29080380804e2b00094080be1c36d4005c59a0ec009a1b229805005af9b8010008db06d000078802c06e9800040080033b0312008014082c48000c890e4000180803e870011b0809008128890010d08004081518d0028f8804e02187c002a080144d1cb7f88030083295d0001688078080fd0d0016f8805008006fb013fd8808277cf7c001e0a5d9800323b56b400180801fff0045f4809a03cd80002a02592c008c08002651a11348066081e7eb0001a8801c0483f0002a08032e90433d4800606c810000e,
  0x818653000f20808e08018ad044e2c8036080b1730006a8802a1bc5c40030080006108000b5cff4bd003211d88000900800061080025102bd21001c08148a9000e8880860805293000314815a080e4a9000258827e0845d40178080189b23241c81080ba3cc019e0801a2315c090802a8750ac00420b78b800f84b9a28000408003130604e0800217cd14000408580a3000114809208038210598708024083a71d0002f8802a14ec9c00300be654004e45ea38004008036bb000f18847c0800aed114fe081980800a1343ddd080460800be1020fc4800e819208006a049044002c081bd9300043c8048080303b00430c8004081a22d0009548024c1b60c00680839b5d0000d480a20872a800360466c40010080028308007b50092f500680805383002384805e13cb90005a21c60c000608022f70071d080142ea81800d801a6f8004601a07c003c08008bd2f0544802a1be6a001e2,
  0x80d9a900072c805c080059903f37c803a080098f00eee08084080028d063858821203fe440070080f5d1003b048008080cf79001f04805408008590ebc7c800407fd9400c80815bdb00335c802208644a50000c0800802b750008acaeb5c00b408000d3039e0c800a080045504dbe0802c0805e6901f988806c020030008e080733d006a8c80140800359080065300925d031e3937d00096080158301f23481ce0807b2b0056d880340705c00018081522d000450801a080e93b000a1c80100801529000c6c8066044eb0017c45f5780084462550005a924a9c004c0800c2f01efb4804e693e28002408001fd00b4c0801408016bd0022488010080648d001e78800c2d56a000202e2fe0002e08069a300ffb4802c0806f7d00805480c40922d4008a080034718c8d0800c085305900016880182cca7800600813163000258802a061a7c0012080004f08002230c3a5100900803ad500b01080060b769c0002,
  0x3853c001008331b5000384807a08005a712e500800c35b408009408021c703e64080060afb8400d202a870002c080e3110005088006080085d5064ac80340800d3d20d12c819e08058f10074588414035d6000022cf8940030040c3c0048036fec000c27967c000c08004bd23b604802e0800025080006506ebe1007207c464001a08001cf149b2880a8080157f00f4588054082fa0500007080c4080220f091f9880200801f0f000938800c14f290000a025764001a0800f1702ed98802a0399f4003036f04400041bfbc4003e08021b300137080040802fab000d38800e08012fd010ec48024083063500073480480801e17001bbc82980839a2500066c80ce08061c90014c88048030718002a2980dc00187ea984001e3d886800d208008a50486648022080010d05dd5080140800df3001528801e7b63d4000c02212c0004082270500009c80a20851961000078804e,
  0x8038330008c88016024ef4005677b3700016059a0c006c01f0a4004a0509c800040801a03001110806020db1000c20800db700316c80b808000b308001250164c503181e780c0044b272cc004804abc4003004fb4401600abd5c02b86e346c000e080108502fdb88006081e8bf00175c805e0805f5701ecc0805a19a28c002c0800dfd05d83c80280801ee315f354802c082bc03000bfc8024084321d0002148006080026500e6a880240801e4d001c708034038238006608001f700cfb48042080332500d09880084c9eb8001e890c3c000a2320c80086286d0c004e0800a4900d9d080fa14ebb400020800dcd00521882d031d94801020842b890003348106080368f07f3f8810a0801d9f0552f4804c080acf10022bc8030080019900b91c805c0801091002bf4817208000c1080026b0235210006081d527000564808603c338001e0806917010d5c80100800827005064802c,
  0x80268f0021f080140c8e58001e08018350ebd74800c0fa6dc00f00804969005c74802423bc8402ce0800c950228f081f808060bb0020a08326abd37c000a0800dc95c92808038062a10001e08006fb578264802808056ff031d04800e0802405004e88800c0802d430019f080120803d33013834800c08332590002bc80d66efd7800140800ad90173c0800a080021d0569948032b4af58005e02d06c004208013f90016688018080b98002408013c3008e50802408000430800599086089008c305a700040080095f04ca70801408070390003f8807c6395d000320802e3902998480060802581009b60805e04e1a400f2080033d00aa0080640830e690000788096b60364023c080118300cf8c818c0801253001e3481863366b0003601e134001e080085917c9c88010080afb7000678804206d6d401c82ca3e40018080010107a84480720802bcd0c22808006082777b000b64800608002a50087788020,
  0xe2354002807959c019a08c7b801b4033270024686817c00fc08156f500015c804408abe40082081f1830002a08044089931900002880220803775014e8c803865552c00fc08066730002b480c409d08c00680fa4cc0012081ffab000230801e023e24002808008bf04608c80bc198e740022032778008a080081500828c804a0802905024500803c038c1800360801e6d0141bc81ce0e7b8001e012ebc0009608eac6b00006480340a4ad0300000c800c02dd8c00cc080076d52d694807e08000ad03948081b80802ff9002dd0813c08003df008a48805c0809535001460801e7ceb2c0034082e7690002dc800808003d7004f3c804c10c9ec003c0803085000d74803e0800727004ba0803c095ee80058143fb8000604db2c00120802ce3001d28804815b2980030040b4800560802597003f7c801601d8800096080b8f900029480a2,
  0x767c6000280804963019350800e080060d00505c8034080909b003da4800c080134910e27c80080302b400180347e400040892bbd0000cc801a022fe80004082aaed00063080320ae67c0064043c440018080009508000bf04263d00080801541004d6c80c0080006b0298fc810008790d500002480f608003552cf0b88536db1b34000c124594003a0800593006a2080780800a3100327080cc5eb6a800d8c3a2d800560324ac001208006fb0037b8801c4a11e000304ed800008c040ef8003c61d210000a0800e35302274805c0804a0300193c801c080629501a2a4803e0801ad5106990801608512c9000234801410054c001e504620000c51fe68007608039910005f480502a29ec026808022630009cc800608003a933516080080803a790079d0800cc6fe98003c08000bf08003d70334c100040374b8000c08006b9098ee08036080fb0f0008dc80500801237018634803c,
  0x800551065100801e080004708bee4806008005652a1a94800608015f727a8a8805008000a71dc4c880960f904c00220803d2d003ee8806008036ad001e78800c08002e74f5ed08062040f9c005e080078b00291080303e061004b040c2f000480826ee7000540806258ee84000c09cb0c003c087371b00007c8042080acab00624880400800bb700577880084c4878005a08020e70025cc810208163990000a0807c12922800da08018b3067334803008111a300017c801c07f41c00140804f2d024a4c805e080019107174880ba1796640018080b269002e8c80140803d0d037acc802a08002e74761688054080064916b3d0801e01f214000495a2ac000801a20c0046218c70024e2235bc0316080033d0071e8829411ca6000c8097c70004808001750178c0800a080e275000354800803d694003008006a10030a4801608004b102607080080802d1d07fe8080a0080d04f0006c080b0,
  0x1975540046080011b6f8ac08038080689900023080220813e9b000804800ea0d0f0001608000df0abf54800208014bd149d40801ca373e800660821cc10000cc80140817f83000274801c0800419045bdc8002080033b03e078801201a7ac000a080006b7fb6608050949a8000a808004ff00ec50816208003b9a9181c808e0801bf70010508060030cf0005a0800db7003ad48020088c9c002a081b5510003288024080158f048d00801e5f727400460802ddf005e38804a08006f1080fa4814a080060d088b50852e0826047000a64804816ad04000c42155c0046080006503a68080540d3ed8000246576c000a08000bf031ec0803608059bd006d8c8026080028d08004c7011c69005241d0cc00c6080d483000198800c08177b30000c08068090a01b00001080220abfe400120800f252bb2b880181bae7800380fd4f80028080036d00a0c88012049c2c00540800c950ceb7481280801bd9003b8c80be,
  0x115d3c000a08009a3003138802608006c500cfdc8022164fe8005c08011ab0a2fa08094850cf80096080026904d2bc80740803ab70065b480880802e030179ac81160800083120158806a080013908008cb00d82500d248525000b6080564d0238fc80de0eacc8028c0800161022410802408019810080e880a208008f900510c80921127c0007c08210c70002288200041e78003c080010f0104b0803608180670001dc80060800b3f001e088040063ca8000cc8fdc0000e080e377000aac801c08639a300002480200d3f6c0028080000d122544804a0216b800fa08003595f844c80420800517002e50806804d98000521d3b5c003608059e90003f0804208005a70486fc809e0800fa1081cd080ba080018d00fd4c80d0023ea400c80803d4304c5948024098ca40088080d783000c3c803c5f38bc0438a79ea4004208378a9000168803e0829f230000a480340d37f400620800b51015ee0802a,
  0x2132c020801d22c002a61acb800605064d8002c0800107977140805208641ad0000e4800e081d25d001000801e1678f400400804603020d6c801e08002dd57df988020946fe8008a086b009000034801c02bee4000e08373c100016080364f618c00048c448c000c03a86c006c0801003170694800608040db005d90802a258b7c00260823d00042035d440076080060d036c60801e08036e90106a480084609c40016080db1d00448880440406a0002808149f3000a50801843f4a000901143c000cc4eac08012011f2380080072c280228082e2d30000c8807808002cf00570884d835be48007a081e58300109c807e08000893db71880061c987c000a83a8280008065cd80016020dfc0030081e73100036c80da08004eb0039f8806c03be40000408004cd21a00880127e43d4008a0800a810fb1008002,
  0x8004c700820c805a1dfb90000c5eaa88002208bc7fb000084800e06cb78002e027504004a65e8b800b82daf98002a027444000608001c101bdc880681eb678001c093416d0000308030137a90001808017330037808042a092cc00c809b99c00580837c5b0004a480660800cb50020d08138c3f180061e0e09640050083454f00073c8036027c98003a0801e130016bc80200b54540058080097752ba5c800c213f0c00020832acb000808802e17111400080ce7c9d000004801008001611ddb1c800e08170ef0009708090100001f6a80d080100800b3f01cfb0807e080207d00ca2c80680a18f400640804dfb00278480380800ec30147ac80062dbcc0002a08224330000bc809cb4e42c003471d414000e1d1d1000242e06a8003606d90400240801609000e24810e02b68804da1ecebc00ee01f42800e6,
  0x3139a0003a32a294000c0800a97a69b3c803c1c67c400f60800e75001bf080384800002ab366ac04c6e6a1800f20815da900011c84a20802807089f408002081165f0037b48028080cb09003174802c355ff4004208133d300023082581d402000761a8674000256167000540809497004028800a36e604008c08001e70b61748088ae75cc003025170c0006080002b2bc86080b00815d57000140800c0fbd580016092a77b00000c80120801d4102d918802a01db7400e60fbf78006a0801669026a84807208004cf029e8080780809985000270801804c260000c10a1a801bc080017f0a9e30801e080013700f5f480080801f9d028e04807608003ad068808811c097fd9d000020802808019450022508050080036d1b1510802201f404003208ff42b00003884b63a97a401fc080f2270003e4804422225c001e0307a00004081d3950000d8803c0800305074520800e,
  0x80002f1d4e008004082a1850001f8805008011a7047fa880060800e9502283480184406b4002808004070cc594802a0bbb18007e147a44002608018d7003df0804c08011a54dfec880140a27cb70000108108080af8b0003a0803650798c0210081ca3b00026c852883bc2400280814bb1001c5c80080875d0900004480a00800557012bf4800e0801f750500988024b6c98000a00800061080036d050341002a0da5d4005450de4c00066d40e8005a18cf54003e08036af0008388016080082156a87c802480ad2c000c0b7654000208003fd2675f8801c082bae90006c0800678ed240096080e1710034c8804a11faac001e406b38004c34f1a000420eaa1400c608001bb08002ab025a11003c0805dd301aad8803008001390235c8804a01e9bc00580805b0100e694805a08003c7003e40801a02f99c00060800a6f1f7a8080a65686140044b0cb8400e2080071f00e7a88044,
  0x80563f003dc0801c0802cdb0800e8809e3c0bd400460802947001ec080744e5dc800a6028adc001e08014750013b0801808020650011a08018023c700014080032b024878804c1a2770001808001eb118e00806608046b1008a8480960800209032a78842e0800aed0ff62c80760fccc000320806b270036d4800a080009509253880203663e800120adf3c001e08a758002e08017c900534c80620800c910789c880a6081c933000444801808018f50009e4803e08008bd011dd0801808010e7012da080066a177c008808017770060cc807207662000320806b9f013cac802246cbd80018080e1290044288386da7cdc006008011453fb43480280456b40026080035506b660805a05b19c00640873cc040a01d930001e09ed7400060ac628001e03aa7400460804ac5019080800e02da7c00280800f31003504804e08000432ddea8806c08000653aa4608050,
  0x8085d30098288060081fff70006d8808a08c482500002480620290e00064080043f003c7880780802b8d001ba885640e24a001bc0800bfb0032e880380508e8001c080058f08008f5002e8100020800de7002314800a0800025075eb8806e0801afb12e224807008265270001bc812008066d10014dc8066087f0eb00006080140800e27009898800c0802051015620800a08077b900213c80920801ad7000898801c080049d003810804a31c0dc005a080275f002138801e08006fb003bd480120801c4b001018801607e8f4003e1420a000360802e3701388c80280800683218ab480146c2e3c003408001517ded94800202a9d0009c05ed380036080031d00596c800c04c09c008a05ba8001d21bd2cc02847e950c004808009f72836848022080013311a90080207f9cc0003c1da6c8001808082330008a8802eb5271400c8080644f00742c82aa08af265000018802a08185270018548026186f88003c,
  0x80010102577c803008052b1001fbc807808014d500135c808a9ae138015e080030505db9c835a663f8800161ed3a40014020ef4000c080069d19c0cc802802e1c400b4080111518f4a4801e0851a57000048809e08002950800a490056cd003a0800259013008805c4114a000280895d650000f08020083d229000070803c080994100294880a24a8474009a76bc6000720800335380fdc80200800a8b00d7ec806410000e908ca8480960268c80042085f15500003c83d4139f8400de0892b31000020800a080100f00b394813808007bb38aa8c80240801999045dbc800804615c009a4a86b0000608023ef00390c801e080015b017508800608022a30f7104804e080109d0515a08060bd9420001a0eb534000a08131800900807861002928801a0804ad50039a4801e080033d08003d700e2890042052e04001c0209ac004a0800c9d07a078801e080800b0019f4802817aa7400a208016a90059588018,
  0x91e90001a080bacb00080c810e08000e9023d2080ac0800ac11b3f18801a12ea140160c2f3940026ca3768010852f7a800760846ad1000294802a0802c810098b880320818b4003a04272000020811ae5001ffc806c0800ed5672ab4801c01bf84001e24d8f00090081f57900021080480804a45042f60800e023d1400420800bb7003380800a080025104eaec80740800a3d24aa2c80fa0802543004830806c1149d8030208314a100018480706a1db400729ccc90001a080260b001a2c802a5aaeb80238cf47e801d008002bd06ce488022026d6c00020f497000340808105017ad880742b66c000b86bf130001a084547b000134802a08003fb290ba88004081b4cd0000c080aa0cac3c00220804ec10071588068c6dac800300801d210c447880760884ead00002480e008143c300245c819808001d305f5b480280806371000fb4800e080511102d4d080fa,
  0x802bcd030cd080ba08417dd00026c8070dae494001a08001f304014880420802d7102e6048006036268000408076550099f080080800ae502bea0801c080095f8daba88018080010d08001a30b1d99014608001611c2eec802a080b01b000188801041f17800480800c7340ec78802a08005ab004cd4802602ed3801a408000ef1999c08436291564001a5bcee00012bb22ec0046176bb0001e08013910f135c80060893e71000048802019593800220800139080015b00f7d50006080121d353ec8801e080007f080009536d38d00f2085e58500009880a80811197000c588106098a3c008a08004eb0800509003229019e080f8ab00143480140809d1500130c804e080120d004348800c0814e5d0001d0814432fea80028080009d056f58804208000d30c057c81ca0800283266180815408004ff1d239881dc2cbb20000c12db580004080063d0039008050080116300d220804c08030cb039be880623f87ec00160800e9b3adce8801e019f140036,
  0x8069df0037cc81540874da30000548038080103d00a81c809a2800003c41b90808403061800386a5bf800fc2f0000007610e4ec00662bd418015e084fe8f00007c8232080cf790001c8812208013ed01dcfc80600801529001f5480280800283014b2c802a080005905bc8080120807b40002080843b005468800c080202d0edac0804608000a703243c80c608001d30986b8804408009c71af36080460804b2500bcac802c080013701765c8198087a58b0001648034080107b0015fc80900803d8501de2c8132080283100d1a0801a434a040034b03ff40008080265900e1148030080035b01a744810608209c300025881e80800337254b48825c08167cf00030080780801d69194550805ac70f8c002a082e49900019880740819ce5001360806612097c002a02a700000408002bd0086b8802a0800257106b84806e9cf298000c02e3d0001c0802e97005208800e0801c2714aacc807c588384003861a88400d2,
  0x80036d0ddcd8812a0ad2440030081f271000294813408105730004fc80fc0800e5d197d64803c080009708002e311a79d00940aa5bc001a08004bd2506a0804654896400382b79ec0030048f3400f4081dd40032080049300b2588034080032b05ee90801e17e50c001a080aa5700d66080ee080287503daac80380800a2143c75c8010080d4a5002cc48078039d14005408007e1515634807e080006d08000ad064321002c0b31380076081572d00057c815e08006790bf7e08372022144000608027e300113080160839f0100018c80d80800af3001bfc802a0802b33000f00803c0800c9d00e8f88014247de0007c08036230026288044055de001320fefcc000a08021c7000af8803806b9d80042085b87d0000dc80040e99f40024080832d00021c801e080047f0362b8800c08052eb032b50805623332400ca096c30001e08001c900f12c8084033bac0042063af8002a08007b50417e4805c,
  0x801297002aa0804008002f900bca0802a28224c00440c367400780bd64c001808018c10023fc805808006a30186b480aa082afd10000a08016080267b01df64807a2a2000000a8b6a94001203d098003008141d3001518805008014331fa2e880e8083ca3300022880623616040078089cc0100008c80f408005650793a480bc01c4a400f007541c03d60c03a8001e13f044008c08081c7007bf4805e720e88002a08000ef02952c803e080521b001268800c0802ccb0015a0804c6d53a8003c0375f0006c0356b800540a26f00066083a1b1000054813e11ee48000208022ed0014248090039ab40048019f640022080016f2e2990808608085b700079c80dc30eed4005608037df02be208166085129900009c80c008d7f0b00002480a42a413c000a08014b71fb1f8802a079554005a0800ab538c9d0801408000ef387bd880a80437c802b8,
  0x8425e1000084801208003df0090c0802408003a9183a3880ec943660057c080071f746b78802e080cfb500048c800624fcc00014c3af28003a0e1c84008408031db0008ac80020800e2f63f1a880340814f8f0023d0800e08023030016848004c383dc0006a8510000660804f7500111c802a080003d0b53e081100f1ac0001cac4538006008000d322fe788084080004308001cf0648c1002a042da4009802ec6c002209354d3000018805408001f3456bd08014117c38000c113a7000180502a000180800a1f01f730803008009590fa4b0806608007cd005e848204100004799bd6484780edc84009641b560000657bde400740802fb302b1a480cc080188501396c800a08004c1034ec080240800071080008329e12900b40800581009270800e20c86400520800355005370802c8404d8002815d5a8004e480f24002a0800c07001cf8804e0800c890092c48014080006d08000c51e17ed002a,
  0x80010f0800727010e2502ea08035b70372708028b509e0001ed7f4cc008a0ba930001a0810f790001fc80420802033018d1880780357880046080c4bb000444801a080024b080028d044ae90012ad8634000c0802c17014564801c08000ad08000e9017c4d003699952800d269c9fc00bc02c7a40022080017f08006d900ac3900620810f57002794801c08da12300003c83a4a1560c000c0800cb5021a4c80280800d8b0012b4801e080187100378080080fbad0004e027cf400300ccdb4002252827001b00810a6f0052b080ec01cef802ec083d4b1000060801e0869fbf000114801a35f27000360701240004080a829002ff4803e08100b10007c080240800b1b011878805210b7a400ec08011d700106c800a0803eff005568802a080044300918c8014175624008a6c3d78004808000c130c84881ce080076d00a8ec80c0080022d03ca0c801c08001cf10f56c802a0ce3a0000e09a1e3500001c8010,
  0x80068535e0bc800cc8b38c002a03175800ae02571c000e089c3c5000020801e66a5a40030080009503785c805226f76000420804429001254822a90f6b800d20801237001da4804c065d3c003624f060004808008ad002f7080120801e2b00291c80200818eab00040c803608013ed08b40080605d314000820800061080019106053503e4080da7b00038480c0080005908003b902bbb5008043b41c00120800e5d008e7080520804bb3000b0480360803cbf0024c080148ea678004c03a200001421eaf8001e227dec00360804ac3000490801c141618006201d9d4007806465400520807e2b018120804e01e4740008080025f006a948070080025926d05482583f2f6400ea0800eb9308fd0800e080664100052c80600b0d4400064ab118007818bca80022080017b43d9dc80563a4e18001207d2f4003c215204006608001614fa56080ee,
  0x59b0c0003008000bf32ea60801c08014b10c9e88800208003b3007f6c8084081193f000274800a08000d308000f113321901b0c413e8008c22189001620800851036c1c839a08005576200e88036080017f0800757010cbd0006845ee0006608019790161f4803c080035b00ad94801e080023350292080200a7560002eaa670c000e0802ba900092880ee08007090300e4812803a0cc00060296900022080018d0800259060955002401d6ac001a08038e3007b7080cc45fed8000608041e7000d0c8070080058f00ac7480ce4697300606080139101e514801c08001af0ffffc802a08000890ddb0880720801d9914ca9c800e698c08010e080158f000d1c803637b250000a0800dab3ac23c806e08003b3b47cc0801e02378c0048082eebf000274803a063480002ab2baa400180801f7b001d34802a08003df055848803e1c9924000c0be2cc10000048022224d30004262ba94000608044590378c0801e,
  0x801837000a748152080f77300465882b8080376100279880360474f40132103078001608029d500099c806808020fb004784800a3beed8005a0b4234001a656cb00058080018500d4a08090080018d080064d00c841003007f6200002032764001c0801147002d3c80480800abd006fe4809e080201d0013888016080227300eb5c800208003596299c8806408006c51de0e0807208016bd24e7cc802a080276b0642a880360800c610126cc808c08008270026bc80580804b07000f24812e12b04800069e1de4031613b960003603510c007e4f8738004a2fd5bc00221f1ca001ce08005bf01f82481740c82d4003e01e4a0003606c1dc004808023350064dc805803de240018082712100035480ce0801a03036d48805e0800101062d9c808001c4440036080032b08170080220822ddb000144800e08002cf02812080640801b6b00f288800808007c301c3b8807608271310002c4800e,
  0x8024df00fddc807e069c0800f008007e12f6408801e06c03400c01602ac014808031b102097c808a427f3800320c1d5c005a0800a81007510802808004a90051008060080569b00054080ba37602c00441965dc01e68f3b2800f608002390083a4805a08050ed0037288198088200900003881f008214b5000e28800808179e3000658804c0262e0004208003d700471c801a01bf5800281f08d8004e1c374c00246385ec000e09285800a00328680066080003d176a2480a808011271f329c801ebbc08000562b23ec002e08002b3066cd8801408615000180801ae30061a08012088eae100004480ac0801aad1253dc804204db20007a0812fd7003b44802808011a10acc448060099fc4f00000c80020800fe90077d8813004f3380144589110006e080c3bf006b148082080753b0007b080140bd2980048080694300dd188082549ffc0054,
  0x809e6f002a8080301df2a000180272b0001c73f0c8003c080060701b6c0800c08021fb0e59088030081412b0011588036080886100456c800e0800257aba64080360800be10030f4803c091f09f00004c80520804d9502ac4880626c5bac001c05bcd4000c08025cf006f6c804e02203800840800b47099f00802a04af94002408009eb00963c80c0080562f0084848044080357b00058c81260800fd10ffc508196080006708000b33eb50d032a4555b0009001a67000120805827004794806c5984f4005a0800595003840802c074638000608003a9082d5c80400211440012061248000208046010006bc80301852b400ba080dbeb000760809a0348cc00d23acae8000218970c0006586d08005a080058122252c804e0801d750008d8802208a1c1700009c821c091e0c00740850e1300032c807c03756c0084068cac0008080cc41002dec80100248640038,
  0x8000170ed120c02c08394ed00006880966bba3c00f601dc9000a008009ef00eb508008537260000408002ef007de88006035a6c002c13fe1c0028063b4c00480810a330005ac803016197c010a0820ab5000220835e783ad402580801e8f000bf4804e08104090007c88002b11d2c002a03eb40001208186950001f4800408057a90028ec8060084dd7100012c8008080289f044234801e0803e110018b8801008005ad003588811c08000433df3f080ae079b8c006a080015d00c00080de607d7c00306db17400840e1bf4000e02e4c000180800133080023900c3b10024029168001808005990027e8800c422c000052084370f00011480201072ac007803b374065210408800c00804d2f0059e8801223169c000808003354a8f1c8076080326f0274f880a290ce6400540639e4000e099de3300002080de0829a5300006480b814ba94001a,
  0x806b0f00dea880320808acd000c1c80e80332c4000208008a500634082b8080017b02c330800a21cfb4003c083553100038480a202a780015e2be55401600869de10000248038080134300eca4800c080866300e8b48058080060d002f94800e0800301032570803c0800d0f005a3880540de9700034080035512c078803c0800c95012390802608007bb06224c81ae21ea18010a080247f001f348006080023906e9d8801e080064d0036c4805a8d6418000408004d50a8bd08018dd634000245461f80024080015103ca50805408058d5000fa880560a89bc00700800b8d00aee4816e080385300efa080600800751114c608038354710005a08000df978e8480180800a1f1620bc802e08002090aeab0806808097cd000860808a29276c001c08013eb00ab54810408009a9004b8c8190b35ac400020801faf008378800a08072190070d48024131e140096052320025a08005db02a01c801e08033730176b08028,
  0x17b008003c0801f97110820801808003350e71b0801e053b5c006e0b0a3800c442bb50010208079af00032480800e171c00401e717c003806366400940c4aac002a0800083080025f058f2100c0096120001a0800fd9001ebc802a08008bf0469d8802a1bc1c400420801039002e0080400806d5d004c808026087132100008c8012080b3c50015d0800a0801fd300101480ce06aa60004201c1740034080d03d0002348120080010f091a6481040800b110eacf480b218bd78009608096e500302480245d8d54001a080019902dfa0808a27727c0082080062b0301f8826408002ef0120c0825a03bf54002e074f1000324b02fc0010080f35b0036cc803c08272e30007ec8014080a49b00cbe4805a146fa80024080059300d9d081b60801837004ab481aa080d8bf0016f0816608012bf0f37d4800c0365ac003005cb2c0024080187d002b74800e526c480058,
  0xbd16fc001e0801af3000ba881ba080b1790006e4836e08040610074f8801008064f70007c88086083c33100005c80340803bd1069684809036080400200408bc004e2c76c80036080014b04b69480120c3ed8009404c350001e13c85401a40c345c002008003fd16880c804608007c31377c0800c1f5048001e04a3c4004408150b9002ddc802208049e1000360804a0316ac00420536f8004001a8c8002c097b04300001083c00237700160125fd0002c8ad688001002d3180096080055d060864801e2e7850007e08003b30d71cc802c0792ec00760800fbb0014d08044080a4570055788030023be800160803f0d00c60c8026a9d9b0012c175fa8010e080224f00e5b481e0535fe4000404d334003c080003506294c801202b098004808acd8f000018801208006fd002cc480e60bc408000c08068390062008034,
  0x264b40002086d973000068804608073e700840c801a080ad3f0002a880180d14f8015472153000c204601c005e063c30003808016971cc700822895a0b00004080026b0193f881200800be1003678801a8f2ed400a601c1580006158de4001203a12800e00a53de9000008806c0b216000180a4cf3d000010802e3cec040140083cb3300008c802808054eb00092480e0088979b000044805a080206900c73081c0080009d08000e519f5910002080080f024fac80cc16054c020208000110800107172591019a86aa3c01240803e63001a348068084d51b00003480240801ec700479c804e0856b25000200806a08004bd810b4c80424a2ae800080800161077008803011a148002203a47c00727694100048b59c800030081bd01001e60808c08157c30008c8809c330670001c08003cb007c0880740800481007750802a021f5c006408128a1001d4c803e02c788005a,
  0x1bf480014081c98d000220811a29a9640282080b5af00671882d07383580084029240006a0805eb700102c8002231da8002eb51ff4000c080006b2bde14802a080067f13ec6080601f1be0002a082e3df000474802c03832c006408051c100dd6480320800a6100320881020804f4900187c81e608005a701b4288010031ab8000608021d7015b1c800c080e537002a3c800c0801e2f0011dc802c0817dfb000ff480a008a8dc001e055ba8001a08002bd6c694c804c08019db05dad4853603ee1000040485e8005c77939000400808f4b000210804a0800dab01f274804059d3cc001405d104000a2a09c000600800bc3520c808018085dd0005a08001330a60bc808a257358001e68b26c014002a5e400227b2fe800120801163364f4480740800f4f0021dc80ea2ef5e8012008000e90a25a880523144fc0020069be4001c,
  0x6095c0576080bdcd001720808a080d4ab008a7c81e61b8c00002208012b5001aac802a1f1c88003e16cf1c00245ac1b4000401a8a400661438b0000601b6fc00cc0ea51c001208008e10821588030031f38001808004c70046688014080895100b8f0803008121cd001790802e21e73c001a3b40e00028072b100024a7a198000205e1cc00420802cef06f340808e08001074fddb480da69f79000902d67d00304080a4cb00139883ba0278c4002a034f80006eace4dc004e0805c7d003a78802808df6a9000018802c785260001c0805d79013b788044080c70d008ae0804c27acf8017c0815e03001750807856c0e000100ec400002a0825b0100078c801a096ab8000408004fd004d10800c08345d30000a8800e08003b900548c801808014bd04ac8480120813a41000e388036082d28700025c804e080370300cc20804c,
  0x80265300491480b0086e21f0000ac800c0800a6f005f1480127c9a90005e0805147001d948030080023902f3dc810e08023dd001ab88030c3bf580020080059f13efe8801c0501600074a20a28002208009a3006bac800202e9f0002a08082df0005cc801234370800180c7bb800b4080316d0053e0802e0800bfb5d4a1c800e080010108001d31831d9004206d2a40052381cc000740802a65058c588018040658011e0800acf004b6c811c0800c7327958c80a00808321000dec82240805afd00373c823a035048012a0a974c00c0207dbc00cc02f9dc001e099d50000806ac00001e080050b00cfdc801008079cf0028748002080bac10091a08018342bb00028080013d031b608036080c7e1002784805a01e60000de424794002c0f250c00181f7cd4002803bc4c0048080017f00c684804a080046301c798801c01f0b000801fe05000a2,
  0x5cf8c004608001153ce160801a09fe5c000a068e9800720b9fc40242026f3001740801ac9001b8880040800c730d57808024080129701915880060259a400a208038990006a8807e08095b900a47c80060535e0012609663c00020427700034080038f009b88806c080085305325080302acff000cc08031ed05677880302054b8000c08028ed003c6080380819963000310800a080244d011de4802a4d9298001407c2e0002875d7d0000e08021b5007d7480365e87e800040809517000300804e08008c31060bc80aa3b24500022081f745000b9480385634ac0048083f68b0001fc809408183770001a480145a42f400180809947003f7c804627a5c00060168f00002c08005bf404648802410000475f1fe0801c08006f105fc28802a08071c30094d480e4080251301f07480360804159000de080c608024c500b2d480c0080425b001adc84fe080a2a90093a88066,
  0x1f08c0036080049d031260802cbc4d5800060832e0900004c80222f1b5800300801b9d000ac880121f1bec00360239b8001a080ce47000194802a08020ed000a00812641dd34006408190cf00096c806874acc4000608003f14c4590810c0802c2f000b888032080016f080020903a9dd002408033790007fc813008109f700023480bc08240bf0003ac82f2065250000e0207a402400508f4000a0f3960009003dd400002442244000a026c280002088ccc001e0590f8003a08009a9006e6480200be664003a0800445007bc080840a7838006c08000b302b7a0803c08000830424c8804e080439300069c80320eb05800ae973ae40052031ba8001208077a70006e4800c0fae3c019a050b8800f008b4c6d000058815022bed800520801997001a4c806c0802af103f96c801e09204000120824daf0001bc802c0803c6b000cc4800c,
  0x3ba4a400d8081f585000414801a0801fff00275880280801aab0024a8801e4195bc001e080029302ecb081f20800aa9017c4c808a08475ff00007880300800b3f002718800208013ed001d74801808007db0052fc807c08d11950000548002080a4e10001b880de08002c506b584801c08003cb432b648356024848011e08007b52674ec81e0085d30b000294800273a018008a08005c90225c48012080096b15c2b0804607476c001e080a0bd005238804a04ef4400600803533001cdc800c08256c7000974801c55ddb400fe08003d7043228803008001cf009218817e08002e300e214801408009890077bc805208002cf00dec080260e4c040030410b5400160804f090005e88012080059f29771480440808ee70097fc80280d0fec005a0ad8c800ec08146990003e0824a95c2d4019a0803e230260488058080eadf001f98800e080cc890022cc806c087d395000064805208005c9668970800215260c006c08044db0088fc83f4,
  0x800557693d10800412256800140803f3b012ee0800c08000970b6dc8801c27f45000060acd0400420803d330012c08050b39b60007c0800f3100856880680800e710032d882f247ac6c00060800493016038802a08161050000b4803608011e700c5b88024080191b032fa0808c080a91b0002a881900814f57002b98801808001150800355040b19006e080010108002e705455d009c0890ae100010480b8aa592c00420801ead0013b0805012a7f0007608065a5001224803204720001180677d0006602d384003e0839b77000088800a0800a671badf480241dc1cc0020080058f047f2c806c04a8c400423de610027008000c70137f08408080051b05fd20800a032d84004a080025104d138800619e77c00040980e4500000c80a80801c2d01385481320e9d300032868e34002407b97c001c448e54001ade18580010080018d0187f880065aa53c0012080159109ebf88036,
  0x60260400c007aa3c0104080652f000d04803002815c005a080a4d5000b2080464675ec000609b328001e081c391000234800608001fd204a80801ec44cac003608046e5016638800c0800283006cc0803e080076d005dc4803a0807de90024908008c3004000040805713005868808c080058f01bbe0800a080345704b6b480120801a170314e880320816a5900017c808e89b698004801a9e8009201ac84017a0fdf400310080017507c7a081b6bf2854002a344ca000026a08dc000632c350005e108e64001851db8400020803cdd0065e080641de728001e0800301080035f0175d500260815a910002b0802e199284009c080267b0645b482b434af54002412f2d400404d58540014154354000a3797700020d926b000d218715c0036080017b0800265010dc100a6100005327885c858a1011e0001e0808425010cc4802a,
  0x146004007207894800300800ef90321a8801e080013d098c348044080195b007fe4803010a0b40048145c94001c03fd1400240836f850000fc800ec1a948000c080d60f005f00805206bfdc002a20c898007e08014e70026348030080172700d9d480600800eb901356c801a08bdd4f00002886060fff1c01fe07889000a897dba00046080099b0c6f0c8014d1700400ee08e2ff10000308056d7ac64001066777c001e080c9790013388002080135720c6e4800a0805d0b0290108078bd534000141991d80016082235b000c0c80129ec778000208d314500002c807808003dfa8a8dc8004080141b01689c800c080049d0050dc801208002b30296108060327450003808016d3007ee0800406af980042080010f13b834800219dfb000ee0b304c00c00aa19c00149dc8ec02e208079af0012988030083559100029880c4080023900be208012,
  0x80015d090e00805e05793c002058e7c4006608000d3080015b334149016e0830c110001fc8070080b0cf000b048050081d6c0016a21ef000d812ea00003807741000220809311000f0c800ebb25f0004208018b90675a48036028340001254c7ac003a0888247000138800208014b7000b54873c0813fc0074080011b00ced4805208026d50493e0800208003d1018154801c08001bb00882c801204f8c000020f13c40058b4723c0048032154001e03624000260663a40024325a8400240309bc002a26b130007e08020fb0022cc8016086624d000078800e081263b00016480888fdfcc002608005d5053330800608010a500307c804608022bd05c4a8807e9cbdb4006811c3cc00420869fa10000c880160286bc009801e484016e1000011ccba50826a0802831007c34842608098f900a8708012048dc400427cd4f8002e,
  0x1eb2c003a061848007e08020110042e480148f541400060800df301eed8803c0fb90000040355f8008a27615c007a080295d0020f0801007c4700012080c99700408c800608001b7096ba080261c282c0058020c4c002a021870001e080092b01c7048024089e1400ae08001df18d290803e0804219001b5c80060db998001203dfb4002270f38000840807b35000ee8812c184da00132080107b094b9c803c73d2140612221ee0004a0800a570e838480040807a0f010584803c6e835c001a0804dfb0066e88018035d0800300810b25000f28803408009a3c06f60801e1c00a4000209b13df0000208030a05c400016080913d000f54804e030288001a080152b0052648066080094f00b8d8801e159a6400120800e27003da880221123ec000608004cf002e38800e080170f001a6c801c12573c00cc094ce79000024806e,
  0x1cf8000020912fa900001c80220800761a37f58808c0bc320006a6bae1c001a080329f000938802a032e64004e3cf398005e04764c009c1ecf6c0018080074f003c0c800e080018d08002e7073e59004210000e309583c8010080010d080013904e96d00680806011006dcc800a0804d330239a08018080dcb50001b0801408001af173e5880040800bcb02f700802008050710004408006080251900319c801608007f7058ab880b61e4b2c0330d2bb940172371ec8010e03906c03d409f79fb000014801e08084af002dc880224578cc00067e2c2800300801087006f788018080017506dab8800c0800869002fa08008280df0007e7df0a40018080001f13e11c8006147298000a1244ac001e080003d08001f30ebb490014209f6000348f39280036088f6ff00006c800862423c008a08015f70010b8803a0de65400920864d0010810a080072c0800047062b188006,
  0x6a6dc8003c08004fd0035208004080137b002fb8806008005f3c87dc88030066618005a659934001a170050004608002ef64b864801a0806b3900e65080464df9040014080118d02786c802a2f3cc8000a080317308e8cc8014080078b1b314c803c01b494001e083dc090000888016c573b40038a751d4005a0b7818010e08000fb0800161015d9d0504080327700142c8240857a64008a080026b01b7d080360800aab0512bc8058442e9c001e1b406800025dd45c00166eda08001e268674001e08001cf0202508036080254f047d6c8036274e78001a070f84005e0d363800b425e5a000600807441000660800c08000ef0902b8808c26e7b0003a08004d503105c800eba3be001d20a3dac019e080025f03e04084100823edb00076080a008001fd9e09a0802a020b8c000e08005cf00ba50802a0242d400302614dc005e,
  0x8020630328ac804608000bf5b1aa880860804ed700790c8018080029302b67c802a080018508001c900d2290058080222112b958803c11bfb000181dca0000429256d400180930a2100000c806608008bf002280803608008ef0f2ff4816206f8d002a85ab8000046080bf8d00054c82186c168401ae083550d0002b88032082641300038c8066585ef8006402e770008a0801f4b028b84801e0fff60001e0800257025cbc8002080063d0e6e6080700feb800008902d100012064274000c13180c00221db2f00054021be800380805815000d7880063674b4004008000fb00fb6480963164a0006e06310c00240800305054574802a106118008a9ea64c001e0801a9311b048800408003a108004090060f1000e08829fd000034806a0810643000720817a050f3405ee19c17000bc08000530bf6688078072ed800240e3860000a08001c100bea4801a,
  0x8093d7000340804e080173300433c803408000c708000df0550bd0030080130d036c3c801a08009e305fdf8800a080fa0d0000fc800c0802d1d0051cc802a08032ad000ee8801e0800f95008d6c80964ea7400026080013d080040f03113d0036039778011208002815529b4801a08f2d0001208001b701df2c80a026076c010a06d958013208069b500d2f4818408024f5000ad482720807ef7000298802a1e3b9c001208002330ec0f0807002cb50001e0800175009ccc826401ab5c000802f2c4000c33139c00060800e3536bf6880101d4918001e0676bc00500802735004ad48012080009d18731880520673ec006008000530eccac802a08001e701968080480c2e5000300c2370001e0e319c00140ce90c009c5bb494031c080986b0003cc811602051001a4247a68001233deac002208014e705e62080380800869007030815608016d3000c04809c0802851005aac800c,
  0x555e8001082c4f5000666ba754004c20b14c0156023a6001ac08f8e1f000028805e0800d3d06b6dc804a053f08002404765000ee04521c00bc0800115071b4c82ec0801c190009cc809c0288b4003899947c000a10000655f0028804e0808eaf00057c801e0864a0b0002108042075354004213c248001e08000a721deb480c05f03dc005c0801b3b01d8c48036080f0bb0022a880360ace3400b21d4a9800800f7d9800d64706c4001a585388002a080d973001acc8046080013d080017f01baf9007208006f712f86480440242ec003a0806209004308802c08001cf080044301d90103e8080db230004508042080090506b724800c081acef001b54808a060180023c0800f25001df8802808000ef0284b88032c441ac00060bea480064819180003e08210290000dc80ac34cb54006608123190002a080140805cd100053880360ce9840006,
  0x19a6ac006608000fb0838c881700822e170008188214653f400036055df40036874cf800200435c802220800dff0078dc807c03084c0072043a28003605997c00743c13f4002e1ea30800240800209050cd0800c13a6580056080677900200c81aa0800061692758806c08b52000820801a3f006dd4801a080017500fc688006027dcc0040155eec00189402e4000c4f667400da0802d4303a8a0813e0801b3701430c844408009eb1b101c80240802405001804800a080ab890001808024075d6800060e9cdc002a2486b800303b125800145f52d00028080002b080015109240100125023a4000682e7b000366566c40054080023b15ecc4812e0800f4d006be080dc080085300352881022f3c040006081bfb50005888014080285d0b18908024089308001e08006df005b1c801c0800061163aac800608012b30169c88014,
  0x800bf5002be88058082102b0000a880ba080009d08001b10d506d002612e1b80012087bdf700010480c60804f85028948805e18a7ac003805146c0034a93c74005a08001c1009510c008037cc000280801a9307767080140b5431d000008801e080136d00154c80280802e0d0009cc8002a65658003a081a8f700096c80660800bdd005988810e08026590ea4d480b4080006b075ef4804e080224b116628800c08017f50369c0800c0dd118003c79311000ba08005db004aac80a4086d02700004484c62c149801fa84961c00b4080015d19f4248004080002908005cf07997500062f42e8000c32b6e000244e7158001a056984003008a7cd500004480640671ac0038c24f74000c427e44000a0800337058b60806808037f30069108022084a1bf0001d4802c08428a50003ec8048080269f003f1c803a0b5ad0001208000b502ae7c80300439bc002a080004908000c70435a900480809b9300eb98805a,
  0x82a48400ba146b0802a20804ded012484814e239d4800180299e8016408071510055108034049bd8010e08b2fb70000b4800c08021a1000e1c811408000b3080017f0322d50056034220001e080046319d08c803608006c58e6cd8816e0803daf0006ac80180800c83004f348040080078d003c6c800808113810014b4800c08dd0f50000748012039b20003c08050770146688070080240b02f5c8800c0800d8501c83080380800ceb2a97c08016080634f00606c806c08000bf080025f03fcb5006e073be0018a5d0b64026001aa4c024c0d7f140028065ff4003c09011400ea081331f001e48805403021000b0053a100006572d940012080158f0131608018030710005805064000120800edb001ee4803608c297b0000308048d956600068253010005a2cf4140016088a0b50000f081b2124de404ae2800003cf3b70c00808002ab00dca080300339400084,
  0x802d890121d4801a2835b0004e08010c136e68480580556a4003e457a98004c08048b9013f508078023ca000980800a21005f50805a05d8a4000a41d5e8008a7126d4000208bbad700005080460801b2300099c801208010f31f37a080200806b93000460801c0804b77003d08800c109230004a205fc4000408000df08000fb12411d002436e7e400ba2ca678002a08009051e73bc8078047ea402fa0802ce900d440818202411c01f2083235d0002988024080005903c670803c08018ad1b24b88024081aeab00041080401be91000c8085c68d000040802e02880c000e6ec0d800c443fbc00020066e0000a208075890005fc807e01c340008a03712400a216a4680016080155f00e724801e0800a97057f00801e0800fd31a6de4801a452930002a06025c000a50abb80018051138003c081a945000480807e08015650034bc8054,
  0x80221b05df948060087d8370000f4802208488c9000108805c0be13000e2082395f0001a4801224f258009815bb4800640809241001770801408009250020f8800433b880000608005b300ee5c806c081b2db000dec81380801159001af4815e08001dfa65d1080041426f8009c16e63000440810b830000f8802408003550076a080060803cdf000ab4800a08000c5080016f017ac10050080ca730046a0800a0800bcb974c9480020eac28002e076344000e0800b8d1094f0800a08002870073d480de09b94000140801aff0ee19880b2080028d3a33d48030080071f11001c802a532b00006c080099b00a938816235679c0194081136b002c0c802aa9a4980018d0f6a80082022f1400aa17bd60001c08bae80006080552b0191c480560807ba9004f30800a05772c005607675003720800ffb01708c81ce0805fa1001870805a0809b17008254805e043ec0003608004fd005d3c80d8,
  0x2ae8f400f602cd2000480800c83132a90804610bbac0018a5d59c00ae2c9ce8004808093f700025880a40846fe70000e08030641b40000a08039cd00e76c803808003373516ac802a2e385800123a8d7c00420479c000e2080005308004930a57bd001e080169f0021c0800c0801ac91cf3f8800c082a100042080016707911c803c01d31c00de7e7ab803d20e586c003608018b300a998828808000c10800313097b79018c66e160001a0cd9803000004801208006dfc404688046437cdc0008080063d0278bc802a0801d630008f88010080064d00ac6880744591700024080042d919c1880040567000014085dfe9000068800a080050900c4448030080061fa975d48032081893d001000804e022b14008408346e7000094808420b7cc006a0804e9b00078080320800ed52e1b34805ab2f68800360808ad7001034808a08406e70000f8807e080044513148c81ea0802b7b0378d88266,
  0x8e3dc100001881b2080c7d500068c8150080f017003acc808808043c70004ec800e02d83801149356c0000408069470007388018080107b007098800201c8f400522620e00078080071303af5080480525600038080d5130041f0802208003f1015b3480323d70f8029a080045d0152848450ad5b64006a0800e8f006ae0800c08002f90d46288006ca161c006608018c7210b1080506ee8d0002a08016390aba6c803a080020b11c448800c080055127f570801e080236b03399c80e4080a7e3004bb480c80801fbb002abc8040080259f0154ec807e08043a90547e0800c78c2b8003c0808d29000270800c080412100b718800621d914000809a8a4000c08004a9007814811a080008b53b37080ba10202c00cc20184401180800b03176b7480201a8cb4000a0800101025e0080740802593001388803a0807e2b0050f481f80809299000684805c084dc2700009482bc019fec00800802ce10025f4803c,
  0x80079f2424c4801e0802a73053d20800c02bcd8003a08005150036fc807e0809bf900100880aa0800305044b3481ea080143b0010b0800c45a4e800c2246e440060a08d7c000460bcf4001803d56c004a209b8800100804be50007988014084f9a900010080a008002a13626408056080044fdc691c802e080221b065bf8804e232e3c007e193e6002060800257009b5c80a0074cdc012e04d9a8009c9f5ec003962b2d1c002e0807507008b0880068362ec00267f732000c4080259d0b4888804208003a1080042501476d005008053470011bc8048097503100001c807e0803b4503674880461067ac003608001cf06a4d0801208029c3005c94802a0800061080008302abb9000802f698004075766800d21f580400c6261af800380dc3b800340826cdd0001e0800e567d9c006a08011fb243c908002dce19c00100801d4b10d1fc809cc5b8fc001e,
  0x83b6bf00060c801408024d7012754801208002f900b8f0802e1d9de4007a080874700f82080360314ec026a2310200198040c9003a20800095080070901c4e5005a08059b1001b08800c3172a0002e08002ef20163c801e0802a6d00f4f880ae04f0d4001e080074f09f0f0802008016ed0627d0809a5d798c000608018f5048e108012080248500285c8006100bc00096080130d13127480a4082b05500011c8016543d20000808000d308001b1136ed1002e5d204c000601dce800962f400c003c0930021000024801e08006bb370c3880300802d3b01594880382d98d8000c08392b10000a0805e3aed2c00060800bb9002508805408011a500a4708032085dac300002c8006058e8000b8248610001808012530022e080ba0354fc00b40801da7002c64826a18cb70024c08002c514a7f8813a080a2230003ec80240809917002e04800c7c1024000c1e223400900803d7b0054f48018,
  0xa93310005e0801bd900098480020988b190000108042723b8400cc08ebf400460a16e8003c08001df043b30803c080002b08006d30667f9000e080eab3000134803c0c60169000004803408002e34d58b480269f48d000780725c0003608059030008ec801c08013c30321cc800808005511d0764804808010af0711c48036152d700058258a20007a04d6a402da0808b570012d8809c020d0001a4181c080012081451f0011dc803808107cb001ba4803a080099b003bd08026080698300295480360800dcd0036e8800a0843fc009608a2d67000018804e06549c007e080a0db0002a08180080157d0706e0802602149400ac1c3884001a243988000608000d308002ef09e18d001809537400c00826c7b00044c80a22661b80016080059f00d5b4800e080051701c3008010412e60000e9aab840042024640001e11fc8400061f17880018081eb290008388046,
  0x81eb5d00060c801a6569300076028e0c008408053ab0007d4803c0802dc700606c800608027950082c880f20b3ffc01780800eed01d4e48452080534b00e8c0802e03cb7c002a0801b830046b0801a0829e270003dc8016080004908003d1043351000e030e1400760801091004008801e0805efd00042c8080080006b08000e9b4b6bd0030320174005208001af038bf8803017f56800b4080001d080052f0b8e61002a080013d00b964806e17bb50000c44c9680094080150b0bf4f080ea080224b0069fc80aa08000e3080012503ec99001ebe8a7c0006021d4000580cdfb0000e9a86dc00420800e1d4f22b0802211bd640026080079d00afa0801671e68c00601d7bc4034a08002cf0082a080160802c0f0678b4802608103370024b8801608005cf022b2483a405d5a400d608068d7001cf880b01f0d6800040466200050102ec0000a0805b9700033c802407c3740038080846500a3848012,
  0x800e170bf69081cc03c5e8003cc390c0007404e8d8006620b304000c73f534000c08001c129cdd4804001f35c001808d3d5d0000548012080025f00d818800e0fe53c00100800eb700891c8014084a2430000dc809a083bf1100021080920801a8900643c809a081b97f0003d880c2dc41ec011210000fb023a90805a0c828c00f034242c00f05c4e7c003202445800120812ca1001414805a080035503994080400810b5f0036c0801e1de3d400240800dd32da9748012089376d000048800c287d0000204792c0000c38b978007c08000e301eb1083a80800071080013308d421006808008e181dff0801608013af0335f4800c08025bd052cbc80200efb7c00360db76000220805a9d00051c80122d18d80062044bcc00e202e350009c08018d10dcde8811602da340072080151f1e83c881aa08001f70ce3d480de0800ed13d4258801808014450011488022,
  0x801319011fc480960804bbf03a0b0801ea083b400683cdea4007e0bdb18001014dc78003c080035f0799508090116a90006e08149d50012f48004080d015006c24801e08000171f50f0802c162db800a202f14400ae0801e95001e08807c0803161002e8082d20c0a615000004801008001fd06ed8480720581e80018080010d01276880480800a2106e898806e08001b108001bb08465d00460801bef0ad43080663e3dcc00240442d4004a080c367001d188088081741d0001088014bbff90003c148328010e7a1e14004808021b3011ef4815c0819edf00178c824403c1d4006611ce20005a138c9c00141a5414002a080195b0022d0800c690d28006408001c9080046302019100ce21c01400482ab39c00ac0800e7d0091d480601821e4001e08003a103a89080c80800d2103ef808030080010f06fb20806a08016132af8348056033c200154084efef00007880d4,
  0x8002bdb3da0c806a0800bcb0114a880860800a614606dc8094029cac0044080017569d51c801e0deca00004030dc8007e08022e1007b3c802c0808a85000c348058080051100e04c80120800f6b002d90803e038b6c00940215940006080045506ef40808a01a514001e080194505d87080120800337087a1480da04f2080024080a079002dd08024082bf0d000208803c080065b054010800408a37800260c56bc002e0800043057ea080320801f01031d7480220800a63004d8880f20800209009b9c8054d3decc00341005cc01d427833400380f917c05c40800371005e4c804eb03108000c0800581010f90800a51cbc400261772500018080bb5b004ee08030059d80006c0f8918000c08ebd8d00005080ae550f5400280869fdd0000cc800e0a19133000008801096574800060e220c004e95d600001414ed98000402d330002a,
  0xf9b0c00062125400060080230b008c00823a0aed1c006452bbc4000208050a1001340801c0216d8002a02802c0038039244006008014e309551c802e080015d0c0dc880120860a6f000084804208002391314008222081724900047484be08387370002c0801c091cb85000018803c027d500002080279500e584801e023650000608001fd1fc78c8036088718000a4baac4000809f56c000a1581600012080033b0191f480200b5654010608012bf001b90809c081b21700025880ea089afc000805935400c406acbc000e080468b000890800c080080f002c18806448e6100006ac344c00084cf424004225a4b000360800337b35d0c80340800b5701c7dc803e0241a000580800f31003cf08032055f64010e0801421001270800c08034570223e8856a6e38dc00160802e330324d8801808035c3045f488024080006d0800151076f21007a,
  0x5c4e0010c08c91c3000018805608a061b00002c805e08004eb016c20801a0800a75001c548046024420003008034f10006008120080006106414080683266b0055609dcec002a24b430003808017d5003b808018835eb0002e057f54007a0800aab99b600805a081fe61001054800403b5d4003825123c002a08001f3018c808078080061700f8f080f02d9e900010080616f0233d0803208a0ec100002c80a2080069d006478802208001af08fcf48006082d985000078802a080015b018f3c800c204d440072085930f000048811a365574011014e5f4008e05cd180030080009708002770403990114088638700003080ec115d3802c208002b370d7e4804a08006490bde60801e0807207000c2c801c02c3f4006201c31800520801b9100596480b00800c116888a480220813feb0015608042080263b00129c801a0800b29065c08804008133d30003d880380279c8002e080031d01bb348008,
  0xa54880322a966bc017003daa400120800e8f00e000801803aeb0004e08009250150a48022080420700d8f0806802cfe000169cb2740018080c911006b0480188bb84c002008001eb08002c50341850076094e4800683b82e800d00d2d98001887c04800081b8818003c08002dd05b9c0803426d558003c021ba00024080b3e10002588018080019102dfa880963d047c000e01b460000a54038400ae0800dff170d3081e8027560009a080135d07a1e48018098a5cb00002480741beadc00ee0d3db800aa08185e100263c80a208173710001a0802e08006c5013efc81340808d710007dc80f0082b03f000be48040080dc9d0005ac800805e934002a027328004c865680000c08c0dcf000078802608000b301594c80c46463bc00060800d0109a30880a40981400046081f29b0001bc804408007e1001d6c805208018a7001e188074,
  0x29fbe40004080098f003e7c80620800779028ec880b208016a913cc5c81262455c8000e0801b05001454802a08000a70fd138801808011a7057e98804e08170bd00077c80100d1b44002c033ba4011a080009502f00080280800083080014b049951008c080078d3695f880069384c400580800cb903903c802a0804a570291a8804a02cf5c0042080006b49651080300802ce10009d0801808a0cc900002081ea08070ed01986c810a08030df0020388036025d5c00640804b1300bdcc80083dc2640300080067f0135d48214080327500576c800e081fa69000610801e0f126400400800779020964802a088fe0006e08dc099000064802a0800f0700911080704dfd90006e080035b0056b48030083327d0000a4808208074b10047d0803c1d9bc8003091237800fe0802ac5000854800a080134f11e938800e5c2a44000c056464001608034a5007a88800c0802a89054030802c08c01801cc080004704ecc0823c,
  0x83e69500009c80ba08015b50048d880e686a88c0154080364d020394800603ccd8003818bd980028080005902d528814c080085d002cf080300208f000343c49c8006e2cb21400240426c4001604cd88002a0829cf500018c801208000251863c080a41843a8025e04c3c4014e080220016208119cb002a9c800e0c3340000a080009d02dabc809608072ef001080805a080017b07cd3480560242e001420801a2f003ad48216044f10008608010af28c04c80f4098d145000024805c0805b8700c02c80120806817018da0801e5ab7dc000c0801a2d00091c800a0800b6f0677b8802608004a306a21c8016779dc00014084df39000088810c080002b51bb808024080013701a4d88074080079d05d9b0802e08047a5009bdc81bc8eb8c403428ea208009208028d5053f8c804008017630271a48078080186700224481ce08795f1000078800e080031376649c8006080004fd9b160801e,
  0x2c07c00380800a8b0080bc800acae1c8004208004e101d22c80680801bc0144d3cb4401865e5170002e60f354001e08045a30258488072b2e69c002008002a108002ef0093450084497bc405ce080061700ae30801a0801f491264f48004029214003608ea4730000188080082f40d0002f8800a17e044001208003a900f930803e180000b9d786c808408008bf93c214802808020ed001ecc8042080079d08b78880020801d7b0127dc80720806bbd004cf0802e435bac005008042c5039fbc8034aad99c000208af075000038802e0800cf102b6ec801e080004903cc308014260d68002808005cb07f788803e0808aa3000c64800c08002c50a741480040800a750c710480240293f400e408165b90009cc80200c1b7c00304fc094006608001d3b2b8c08060208a00016c080083f06a9988338264c6800640210f000c23226e400104423740006081961f0008408012,
  0x2e5698000c080022d02053080820801a4d00d584800e0801da70605b080ba09f6dc00dcdcbcfc015e08023bf0075f8816217e754048402e73400e61c74b0004008059ff00e310802c26a2a8000408105cd0001b08032080018d009274805a0803c5b01c028804c08000c70e8e0080b4081f3630008b8800e07a614001e084ebd7000340800601aa94004cb3ab7c00260800eb70062308016178fec00120801ec102cd0080f6086a61b00002480480801ae30d3554800e3bc0f800060802501000eec806c100007f17a54481f8080032900b6ec8028216e7c01520807277001ae0839c0800db70037b8822e2544740006080137b107300802a08004430800581008a35001608001cd0b8680803c08003f103e838804e0800b99014f64801e080002b250ad08036118c1400300579b400380801231000e0c800a10000650d4220801e080252700363c800c080066500819c80300800737875ea480601cf3d40018,
  0xc57f1c042c08006c50024a480180a351c0022048888000e740744005808009352342048008080496d046de4807e08000ef080015d0a0ac10018189050001608143c3000384805a060810000208447bb00049480a0c48ffc004e080004304e1b0802a590fdc0048080137b094e84803c03216c009c08112a90022ec8054080075501c434817a044a60012c08000b5017da8821c08259bb000090806c080035f018588802c02a4a0003a048e4c001a081e5bf000d7880160860f7f00003c8012080139d1c8f788038082664b00006883d801db480016080026b07a88c802c47bfcc004e01c8e8001c080062f5464b08020c919f000280800425080048b008be1000c02a258001e2eeaa4003ccd25340060043c7400140803d3f0418ac801c0803079042c6c80ce080de6d006958805808317800849e5fe00006080d4590032648002164750000c3381b80018,
  0x7491ec00a808076b500364480640800577061cd48056080103905ce78801808001eb055b28800c08002c5d21510801c080011947ca7880080800853417878808401b1600010176d00000602adec00549d9ca4001402f21c000aa470f00042172374000e566c300064080007f080019111c0b9005072d838015408000ad045ea08032cea1dc004c060da40164080306700535c83ae08471d70001c081d408012cd006ab8802208029a104c614805a8e4fa000080807f5b002b10802e1a85fc0032082735b0007f0801008002f5031410803628ffd4005a0c10b0002a75b37c00180eb0ec002c080204d0016348022992010000808003970800427005321001208d0843000044802a0800755004b288022080c9eb0007a480d80801b05012084808c796d3c00520807beb00256880120801d4b00b8ec800c08199630022448024080034700a8b48066080014b034b488110038eb802b2,
  0x80aac50005d4806c081018100028482d0080033713af8c80fc08005bf004bbc80301a852c00060da41000480806c2901978080220801aab002b44801e0800097137100808a08360d10000e4811608004c70044c081f208009fd006d848052db68e8000c08109930017a0801a080d99f001094800406060c00d2080059500354080120609b401ce0ca380008a083e02900012c82840867a210000bc803608001cd08002230148790070726f78008a080758900d4f480360800e870012a8800821f4a8002a02668c00240800b2918920c80180814705000f748012080763f00f3e8803608012b901208c804608003293844e0801a080078d7bc2bc8070088212d0000248006080109300a380800c080002908e1e8804408020ef02d6a0806003956001840808f2d00181884f215e52c001a03f5000042080432705251c802a03c808000c0a42bdb0000108042128c84003608001e703cfe08078820bb000287c81e00032,
  0x807c8b00aab480280800edb0035ac800808797ab0000f480540470e4000a083a1870000d8855a082ff7d000a7c806ca22aec005e20ef2000060808e6301089c807a07d620001e080017b02d65c801c080002907ea2c801e08006c5012b10800208005659356ec800608064ab0057e08010080615b007a40801e300294000e08023f90049b880f01b36c8001008024790eaa08804439de2000e2408d74003ec59fe000c0080015d080031d016be101a208000c1c486b4822808009435a63cc8026225c400058088adaf000030848c08002ab019518800208a6f5700001c80220800035044b50801408047a5000628801070aad8004227351c00260b2b2800be080e893005304800e2bf1000012060914001c0802bf300057c801801c47c0002080dcb7002630800a0c405c00125d7b480078080017b0800377013ed900080800b0302b4a8801808022db00df58800604342c00662193d000a2,
  0x80d12d00174c801a701f2000040800bdd007e48802402b6b000540a7fb800062c45ac000c03ce34003004acf4000808018d1063c8c805208009556ce670805a08249c1000744800e08008db0b94a0803a0803e23036aa480600800d010efa0c80f0080055d00bc9480ce139e70008a0801e2b00bce480d808006fd42db34800a08b3fb300001880180800bcb012678801408016e10dd000808e8929ec00062fff5800120c93b400020c215000400800c7300ecd0814008e2a0f00001081de080843b00735c805c08032a701e2a4829e080645d000600800e01ca6c002808194570007ec809c0800fd1027f3c801e99b5200162080ea400cc0801a050c111c806e0800a7b001868803a0802e0d01ed5c8002080003b1333708046026eec00bc08000b313b26c80280803925000a8c802001fb2c00305685ec00220800647036018804e08006550b567483441b067c002a080018500a3c0801e,
  0x7c416c00141bd34c000a01d838006c080721100519081ac0809ba7000538819c080d52300096083b00df540002808007452f51d080c80800527004be08076080413f00165c80020800cf70209f0804608000adad199c802c07daf4002e0803607001290805a281304003002af24009208070570011988016080085d7f33d480842dcc84006208001f73bab0080120fbfe4000c8e13a40016399c1800200ebdc800182e3438003c02dad00082160e0c00060465600024080319f0372a8801e08004bd35a804800e754c00003a6c998400080801b550a823c8066080377f002ab0800c080047f00711880aed3670c00ae047da00006235b3403cc08005a70044fc83243b2994012622c948002483156000220805873000dbc80240800eed036e1c80f612c8e8008607c744002e08001f30a2a808018021090001e,
  0x802719001270860402c628011c608590006c08024c5001118804c1b7980003235c87c006a0803103007e78800e698c5c00160800053050a00802a0835a3b00084c80080806c9700033480766de690001e02efbc0018080052f01d27480780804c6100032480c0303e4c000608000a30205f8800891b968003cbc4740004208015cd00556c801808017b30011fc804297d4f8006a08018eb00c9cc830608002bd011748855a080242900088c801c08000d30538d48012080b0fb003d6880144915100066080710500076480120800757ae5b00802808001330460508086080078d01f9fc805a33ab100028cdfce000080800db700be7080122e2ee4003008033250021dc8024080ca4b001d6c8006080015b620a988034bc67f0003c2a49080012080d709006324801208000f10ef73080025bc28c004e08083a70085308066080443b038fa4803480f22c0020b8ba94001c,
  0x9c808000408008cb0024f0823c1e500800a6080001d5f544c800c7c386c0014080009d018ebc80d24a80b8003a03e5440030080005903545480562417c8004c0802605002fd080a80805fd500084080ec1be4f8016c11e2f0002c09f53e30000088030080fbb700093880280800af307ed388008080011b0375088036081da7d00052c801008002a532b3148018080993b00b8bc800c1c9dc40080080290500541c807e0801a211fee088124080170908cbe082d808022e1000ad080b8080013300e1c081401a8cc0002802fbb00026081545d001b9480180802ccb0050bc8046157848004e08000c7080038f02012500200800c83011ee4805e05d21000840809025001608801208011390435fc8032082d6830001c0800408003b300e95880de08027b9000abc80721209d80014080186700b89080a222e46c0036387ec00028080b435000150806808017410030a08046080760300126c800e080e1970014f880e4,
  0x81a02d0012f080600800655014bb083660a0524001a96a2d0001c08434a700004880020800b998fa03480a209a930000a0800529048054801208032a7014b688012080247f00375c801402acd4002e12b2b0000e09616b900001c804208004ff2d92b08004080545300b718804a0210bc000c694aa40004083216500096c8014043a24007e08002bd009130809a0cca8c000208010250853b8816811bef800ae08d6f6700005c80281ff67400920802b27003b388084030650035a0c7a2400160c43500024362cb800240806ac90020a0802c01c5080004021900002a082793d00018c80140801a17027544805a08007b50032308094080002f08000a72c9809000608006232b907480f60f561000740367b8014e0801de100ab3c80307d691c00420805d6d019cc88114080022d080023307d3a1008004472000300801f990355c0806c01e418003cbb0370030c,
  0x14e97000666ebe4c002a08014b7009c108006080004f0800175102fd5003a0800185061890801808001a5075900801e080a56d00066c800608002d75acfd8802408058ab00321080081971a0001c0998b8004e0808f1500bd5480364864e0001e0813d2d0000fc80202c8b2c001c080047f009504802a1a7df8002608005cb07c79c80b2080283101957880320be67c000a080002f06ff90800c08254d700010880b05056e8004608009490025ec8018080a04f000234824008003551af3f481ec081fef70000b480a2080040701d0a08012080061704be4c83fc0436d4000208102170002008030d6c5e00030a0ea4000245f6e18000650a42400181139bc003a080003d080009705fda9001a0bf2da9000004807808091c1000c748028082a94d0003e48068080ef9b00013c8034cadd3c0026030e90000c039458001217acf400060817aeb0011c8800a0800c070044dc802402003400ae,
  0x81f674000408016e51c413c804e0e14380068671e7800640800d5586fa008024039a08009e080b11d00061c82e611f2b000e008001191fef10809472400800c81a6528002e0c14ac003e0801cf901162080482decf000062514740022077e800006a335b4002406de9c004ea44f30007a0800175028e8c81c20e8f7800d00801eef02d648801a08003d70dce04801e0804d650218c88060493e980022a8f7a4000e08001d301715880280459d800240878d000381be4200064080931100bc588042084077b0000b4811c080013701276c803010fb7c004e08002390271a082100800a81001e40843801e65000102e7730001e07d46c001a08007eb05fb408058080391d00075080540800f7f019f08802a08009d929a894801e4571e80006080157f26a87c8048080006b04f2e480840803aa904b2f481d60801247001618809c,
  0x8ba330004e0c3644000ad01160002a08000a7375dd480e07139ec007850b02400dc0800e75018ffc801a1c0430003003bd70019634857c0042080009d080023b1c25a100fc056fe80014080033b28d8c080580800a9f05bef08018069ea0001208008710090e48074080a5350001dc800c0801b4704243c805a1458e801da026e840010081ba3900056483ea0807361001f2080600914a0007201e3e4005608093e50027d0800408041ab001908800208012df0035bc80060887c95000028804e08006d900ad9c809608001d301b130800c081d2ff001298803c08005f3a72a6080f008006ad00f8c0800a08017f503456c80201e73ac018c572d7c005e080a943001098801a1133ec00dc089ec2900005480b417496c009c080c22f00101480060800d8b62d180801408035c3072538807c08000b50151e0828a02916400245fe894005e080d1170023b8804408008055a6bc08042,
  0x8012df00ed00808418ec8800da28c56400a003084c00261e737800a008032cf03f138801e02ea7c003e8bedc0005a08004fd42f2a4800c1337d40004080011900dadc802a0309a80048d3f39800660808d91000eac803c08015d708331c801e0bdd9800b008003a100fde8803619cb2c00c408010a306b4cc805c08410ed0000ac831c075ffc00742e7554006cbd448400d20804087013ee080ac08000a708002a106bbf901da09e34c002a1afb80002c07a21800c4467ee00066082695f00045c80963424c800a8dc930800140809a8b0063b080540802717002128800a080127d096684804414b7440012d576b800dc0801391083a9080a4039f3800ee0804e3d023e148210bb97ac004a9b915800188a893800180b241800601b2ab800360802b99001b5c80240800281358474802408016d300851c8006,
  0x80025908acc880c0081309f00092883ea08004a3034324803c0815b330011d4803a51ccd8003c193680003008000710538e080301ca4c00054027a6800081428280064080007f080013909bdc1400208071ef000b7480ac08179db0012548026084338000a0f240c001208031730583e0800c01eb88000c0800cfb016a10800608005bf00515480300800269089c64804a8a6a70009c01b538016e080086908aacc804e083837100008081c83aae9000b408021af0013b880222d914400300800b1b01c1c4801839b6340006029838001e0f3c3c000c217b6c01fa911e6000160800e7d403224806e0805b4b004df8803a0901b0f000054800208361630000a080040800851002898806c0420000020073fc0002208016d90f9c9c80cc07770c0182180000d080006b16696104020811eff000aac805ec550e0002008002dd0b0c208018325930001008003b30275108048,
  0x730fc001821098c012408013d5001d9480260bb240000c01d8e800820804c7f000c548032080025725c6c0803a35e3a4007888578c001a0800313008f08805e0801c27014724805a37efa8003208181810001348034085b3bd00020480140bc86c000a2dfb70000608000670f0e4c80ae08000c50192788054080156b000ba081ee0929f1100001c82640800ed5011644839c080015d5dfdfc802e3aab98001e0942ad100000c804a0835eeb0000b8806a08009495ae25c803008026cb05b50c80129da9400048087150003c268cf8004e1b006c003c177654003e028bc8000c7990d0000a0805cc3000ccc806ebe46e0002408000a3376b58801665c8bc00060810a7b003ae0802032b72000160802345006744800812b63c00f01f7804003408003c707db4480f8062aac002ace53b8003004db4801fe0806cfd00418c81c2,
  0x99b8b100002480243d0f2c003c08024a10008348044024b9c0036080014b015730806a080383500084c805a09028fb000048803804622801f2080392f000cec80be080560f006e5881a647e54c009a080f50b00439880f0080137b017cb880f608006174ec51c81fa0800a810657e88072080038b0120dc8010042c84004408003a11d3a74800a0e3a78002a080107b00ce7c80200f7a8c0012080064d002800800c461588003a1b114c0032171a10000c0810dd1000148802e080099b00207c803c080889100e10c8006083b01b0001088042080007135e8b480861714a8005e08018430b69c481b80abf5c00a225d93803d807dc48008a0bdab2d000004808a2123c00058080044512aad080542285b8002a080364f00078c8060084e01700030c801e0800061316fc8c02a08594e5000054804202e740009009c5a0005a08009d902559c803005bb6c002a08192130004f8801a,
  0x7fc04400500271ac01ec268e8c0426198d300028080007f08003b30283e101520800dc9028fdc803c9332bc005e0812e410012d88030089eb21000018801e04ad0c004e08001c1010d10800c0295f8003e6fe5040010080094fbce7c48078069b7c001e3d77f0010825b96000180873f000180800fd10027c0801a0800d3f00536c800c0ce914000c2323fc000608000a31baf70800404a988003008037df00bce88018080efc50009a88012080042700c0fc803c090ec400500aaa340274082204f0001a481b0083e5f10000cc827e16b86801561d515c002e0802861005310801e54e88c000609721800e41102e000480801949009cf08042072ccc00b4080008304ceb4800204d420002a08007eb070f4c806a08b21800200824de50000b88006065344000c0e437c003c08016a902388480347620fc0048,
  0x80220f00ff30802c08000ad080040906782901360803067005dcc809c0801e4f00581481a067e004015a0801b3b043da0823008002cf051680814a080204d00f94c806c6b0aec002a8b0240005e080298f0b5c8c80061800d8004a080275500809c80282388b4002c05f09c000c0c628c0034080089f0075cc812caa3ff40038085f64100002c805a3d8a4000be6b08a40018080db6b0001bc805613d8a8000a08000d308000e91b087d000e0997e800841394b000ae080058f027ee48064080026b080060700f3250096151560005008001a300b6c081d23be02c0452085f243000028804605d1ec005a03040800320818c7f001d2480720836559000490804c8195e8000208003130800829004c4d002805a1140198080707500fce4809ea1267800060a4d4c0012080e1ad00290880463f5574009e0a852000120800e9500476c80280800611136224800603ebe00036,
  0x800dcd02ed40803202497c0010080065b01e72c801a0614680004084cc1f000180804e4ba73400027f36a0008202229c00560800eef04f5b0804e08006fbbd139480043c19bc001a080a247001048808e026c64000c04302c003c08003ad0da364802608243e90000a08028080035504137080201103b00028130980002663757c000401bd2c004e0806b8700e370804208040b700642c826c0813ecb000ea4816c08c8fcb000024803c0800295009fcc803808097eb000754807ca26fe4015c12ba240032080637f021020802a94ab840042083cfd3000658804808066cd0034a880b20801d7b0010ec810a0b18800054054b1801f008002cf0790088032021484002e0800035384bb8805008095f9003ea88094043230002a0806f6100ad348062042ea8007003aae8001408034d301c390803008002a102cf90806444fe6800ec0800e1d09c8f08040,
  0x8017a5009058801e082d8d50002fc802a080887b001a9882d043a158031c020760001e080010f01c764807202fa0000180800511064cb0800299db1c0046776640000894e0b000ae081a69f0022548078064acc008e080024b0e6cb88006081641b00021c803e029b40001e09346db00001c8034080d4270067a4805608003973c8750800c3adc6800100ccdc80038080036d033a48809008058d5019388803638a5b400d20901b670000388010080018d3dfbd8801e022f5c001ecd21800024080610f007578806202848c003438718c00329b123800e261a3640030080360700ae6c805a08009ef019a708018080002b5860e0801412461800240806dcd00a79080100b4cf00008080babf000200877e08a295b0000b481ee1815e8000a0801675000fe4800e08010a5030d78802a080009504d2c48016029118003e04aecc00580801727079d648006,
  0x80857b0156a880200ba1b8008e080d951001b9c802c01e7b4000a08003f50158a080ce08014cb0014bc80600800137174ecc80fc08027b902bd8480880800acf00acec80720818da50024488038080993b0048c8808e0825109000384803608023dd035ee08036209a84001a17698000580804fa9002f10808a080011900f12c817a085bc210001f8845009fc780078080480100a12880080800c07023c0880360517c40010d171440036324db00030080b69f00ba308026473ca400ae08093b3005df8803008013bb001be8800c080009d01be308004268ff8000c04083000780802267026160802601e64c000c0ec02c00121bac28001608231bf000a14805a62d888007a3315dc0048b21e64000a11c8e001202302e0013408025ab007cd8803c08126a7002080802208010c1010a94800803031c002a24d9580058051168003808006d97a0fc88018,
  0x8014e303924c8032540a6000965f7814000a080136716206080261c8c2c000c02a1ac0030705d340036024e3000520800e95000f548074080a229003f34817a06b1d0022608000d302a294815808002590760948148080044929cafc806e083ac4f0003e880461c3a7c0050080042d00f35c80361ca1d000760a97dc00780803c0d014ff481ce2674f80032080438d002dbc80400801c2b0082ec804208008bf4a4ff080721a2dc4000208092cb000578802a08000c5080048b04b5a5000c083861d00077c801e3d4e00008a3cd334005289d3a800300311580140080015b0403e8808401fa6002880800d034a1f108010560370001408062ff0007e88028080038b00d068806602f1fc021c080004317316c8116080031d007028809058ecf801a40b2fa0006008000a710b7a080280350d0000c0208c800180801777000b8880ea90069c0066,
  0x803541002acc80aaa3dd2005c80806c67000630804201f194003e65387000242c2fe800060f683c002201f8180078ca66f800020980e2d000014803003b804000408000e902c3348026080050300fd7080cc0a97a49000008804e125254005208023510e94d88014027df0004c01ff68001205f034001810f344002008026150017bc804608004e1004638805408014cb0170d0809c037098001e080310900168c831e080647500144084f85b27b0007408006cd005b18801c08cd30000e0800f4d032024801c7cb56400440801159001844802a27dd00000c080224f121118803c022750006c080334100bc98800a08081a700f03c802c08000a77b5d448018080011902dc8c80060808e250002b080100804021003ed08002080139d1892cc808206b0880002080281b007eac801c03498c006604b0c000380801a3f000cd0800408002f901d6588042,
  0x2208a4030a08030fb0034f881760801391004184804608000bfcf8ca080060801c3d15a734804e61c9f8000e0801795001ef48052080a12900031880122e709400440800ce5002e7c80720800359005468801e0817671001a84801008000a30ddf048066554f400030080058f0b5c208036080035f080038f02321500260800cf10013488012080540d02a7c48030080e77f000d54809615741800040804cfd008010804e030b4c00906d0f1400f0305f4c01e8083d7710003a4821a02de10015808000e304e92080061006e40058a806e4000c08159110000b4801210fe18000c0cbd90003e080040904582c802a0800c8300e5c08078c80570009a08010bb0019ec81dc08069e500755c8012080060781e8c08016060fe40012080003d1606b0800208b96c300003480d8080028301b044801276f5b8007008000df08004c701dbc9008cc932e00034080189d018be88048cfe0e8003008005a71c0b78802a,
  0x5295dc0030081626b0003ac80160809c010002a08002082d7e7000094800a44596800bc1a82b0000a080009702634c80b60e75b000e2080307900111c829406165c014439735c0314045aac01000211440060080048b02058c802c37415c000a08002a501a328805c08231b5000b90802a08000c702a4ac8024080149f00529c8028080438b000354803208016e500194080060800b65002b7c8072402f10000408019fd008e988012080094d02295c80260803a790079288048080275f0430a880b20836cad0006e480f20800257067c0081d808008ad12e1f081640800f67099b7880d6a42e9c003c0801e7101fc44804298f8e0002a080004f08000611209e500a808017f30067ec805c09941c00be0a2eb8000e08017c90039d48094080009d022b6c800815393400660287c800840800aa9086de080401ddba00006081d12b0016ec804a0807e6b009f408034a750f80068080493d000c98804e,
  0x28c5400640806ee300fd448062087b73f00002880540803c1100568081a210f8fc0386031ed002680800989004560801e4a856c002a08009eb042a50801a1afcbc0004080fd9f00063c80420800e6b00dbf08042b544e40042080071305eb78808c031790003a08002ab08004cd0092c5000e0800b1b0048e0802a66b9ec001e1ccdf00022080fa3f00165c8020080017b01958c80f008077b9019e4c80280806341000294801e26bce0003208384d300010480d00801655001a34802408221e900027c829c199c0c04c20802441065a6881d40829e210001d0805202e55400081414940046631290001e08000c502ebcc80025d24b00012080239500662c80040228cc004805ac3c0024080355107614c800c046df40006da1348002008003cb07afa880180805d0501b9c8801c0b7d2000780801d87003150806c0801d7d002aa880180815355002088809008013eb124cf8800e,
  0x83fb0900007880303679980036024a5c01e240100800220801391093fb4802c01e58400120a8bd800b80f93780030037d5800b4082ff4d0000c0840e0801d6300a10480b608016d90e0cf8800c08249fb000220801e15224c004002abdc002008038e30007e480182686c4002408010a31995ec80700800edb006fe480260c78800018837850004c08042c5004a8880540c3210009208000e90b28a4805a080016108001df0b9f7900f41b789000809ea8b000349a63f8001490afc000401284c001503f41a0033c080009da8c498808011b1d8007615cc9c00740431bc001e125b4800a604b29401b6081eab1000ea0807a12aa0c000a234a38000208d6c2100004c80be08005e7cf01f88008080161b0070a8814408002091e5d40802e0800ac100648c805a424d70000e0805e45002d4c801e08007f70086f88012,
  0x8022e1004f8c80083bfca4003618bc500054080130d0029a88070075a0802f0874f4801008afdf800f62066dc00a809321c001e186b70001e08008051dd0fc8044081171d00238c803cc0a954000c3a3b74004e20b700001e08411350001cc80127fdc20001608014cb01485c8026080102b329968808803514800503267580166080064d550ecc80e6110ce002f471da4801ec2d56e00028a8a890005c01bae8002808081c700ec5880300806fcd0008e8806228996c0010080545500af74803251d5a000a608018b9177b7c80ae06217800420803a6d046f8c801808000ef0d4ff4807e0804cf3001e7880960803d1f05ca6c8002085b96d00003880520800151237e6480440e9fec00120800d3d0042b8801c08091f9000e70800e122624002e080025101375880fe0807bfd00199480280b8d4c00b6080378d02ed20804c,
  0x356400003c895d88009214b0cc01f2080008b5d838080ba080016100d9dc85c40800259013484804008010a500bc1c80180815aa500018c802408000c119b29480060801faf02238080967e1b0c00c0080090508b46480140800bfb30f62c802459df04000608005d52ab2588010080060d00f25880440800851007270800608016190209e480640806e7b00365480321e70d80004080751f01b690801e0807b170010748020023f8c008e148e48000611e5b400060851e9f0000c0804202bb9c0002086f13700003880dc080089f012180836e450cf400d07fa0dc00d4080156700c01c809403b54400663045a800080801247004888803c1a25e00040025fe00048080cc0d0005d08006080bbcf000bf4802a04cfb000300805dad0008708002021c7c0012050b1800160806a2b00027c8150112fbc010e5b8c00013a08b5c6f00002c80600925dd30000348040,
  0x2c2c0400220804bdf001fc8803e081df5f0002a4801e0803ad500d940803608003fb04d1ec801608023c5003b888014080080f0122008022085b19f000174802648241000a6358e54000203f16000660804d95000374800ca470940004080fc5900149480422c6f7000380ad5c000046733080056080bb2d00887c82ac0315d40432027d7000100800283005a308062043b2c00640800c2f0a09d480300800709005c94804a080011b256870800408062270002b8800e080281f006de480160801a6b0011a0807e0800fa7009d44806608000c50af5d8806208001e7067dcc80ea131d80004e02a20c001608162d100130880120821839000174801a0803455007fa0806401a9b800420d95cc00608abd6c000cdbb124012c0801273013284809627e628003ea819e400e23309780066081012f004584807806b9dc008001b22400300412b4002e,
  0x274f90007808004075f5ca0813eba4e8c001c023ab4004e0800137191df0800c194808001208005bf056e2c805c51a5f4004e0800b9b13dcc0800a0319bc000608008410058e08078080546d0018f0806208045050006ac80a0052344001a0801b0500d0d8802208027550054e480320801d1b00493081200800e2f02ac10801609887400a8080bd9500201c82b4081fe3b001364806a31f9c8001457d570021c251c9802040805f470125b0801c22ff680030080002f31369880540803d190056d0801e0c3f9c0036089b68007808b1f29000048804208f548500005480060802923000ca880086ef0f8002a0eb0dc000a59fb50000808486eb000200800c08001f72128488052300000371e0ec8042080afbb00084080060803347008b14805008019a90013f4809c0817e8b00060480700e8554049e085b2c70002408410080364d003e6080220d2bdc000e04b3400042,
  0x734ec00122caa4800900800377034b38809c10000594a2c0080dc3db8e802544bc8e00256a8885c0078080030539309c801e0800d03008418802008003f500e24880040812c95002b808006080107b08f964804e080c2d5006ca880060801a0300aa34801a065e58005e08755330000cc80020805a850015b8804801c7a800422788c4002a081cac300109081020802bbd0c002c806008021e50030748118023364002c36193c0024307ccc01b40802033001dc4825a8f4340006a0802077000f24827c0806221000dec814608034a50329388036082de6b00067480226ea19800060977c40030080575f00045c800c26b3a40012080005902e53081920800a3d03f0248018081f2dd0005ac803c15855c002c04f6fc000608002a17f0820804238b5140024383a4c003c189c64006c2e885c008e080991f000258815808f1489000068823808005fb00f2b8823c,
  0x96ade8005a93a13400124d1c90002c080e095001d78800a080875900429c8050080099b00178c80162e98780008029f3800282a2b38004e0804ce100a8848048080b2b700372c806201a7e800040801f67071d60803c0645d8000e04af840060080f2f900172c804e4cab10011e08022ed057e3483480801c4b19b03c801e10f908000c7f17f0003c6884b80020080135d084dd880d8080a0f30003c8809a0800a1f010dac837805c5bc00020851b87000040801c1648380086486d24001c04d7fc00020505400012257b9c001c663294000e08141370000e880288bbc780018044dd80020080025100b158800a0804c8d00c33c80680804dfb0050fc80301000035198adc803a08057af01b7b080187af0a001281000013af28f08028082e48f00078080bc0800e8f1c40788052080232700083480b6080538f013c88810008021e9002d18803e,
  0x8004450b59f880682785e8002e08000e593d3a48042088d3a300007880120832ab500039c805a0800a7b2c6f4081c8038070008008311330003d08058080023b0f0f00804a0808c7b000d9481a802f1b400aa080222b06c8f884a208011a700129c814008002d700a5ac80a808018c71f64448012080030501f4f0801c08044c901cd58803e08011a50013c4803c080012504aca480488a722c0016127e7800540800407083a0080665a2f94003c1a796c002a0803a310120188002c21ac4005806c7ec0012080007108002a5189cf1001408007c3104cf8804606b814000c03ed0c0096122fb8009e5dd9dc00360800a6702e2b080f008000b50155b084aa8da40c02d051badc0034080033703843c805008013f900535c80040803b7100267c803008030a3001b2480a203712800301667e800300801d35025788800887f3080022080143b0edccc80241b831c003c080e04500057c8066,
  0x399f8003a08056170150b4838a0a0fe002d60839c9d0002f4801a0800059080008309d58100220f44dc001a054998008a06b434002a08008ef137fe0800c0e96080006080510b00a5c48024083bbd30003bc802401dd44000a0802f8300214880660800db70112148012053958001e0736a4000e0805293005830805a18ccc4002461ca74000404bccc000e51b9f0000c0895b150001188082080328d0048e4810403bf9c00ccd17c64001c0806c31000b4c80b44ff98c05068cb9a8018c08001154945908042aed274011201b7980030412518002057bed8002e080008b4f2a2c801e08010f300e010807808005b309cea0809e08015290043c480460800419006198800e02c3b40076080092f0249f08002622c34000c0800841007d0c8060082c1dd00008c8028dacc1c000cd4cd5400320803b230007b8802a0d4ffc0046,
  0x8002ab00792c80480800511d5354c806031ce0c007e611df0003202316400e408006f10537a4813c08471b900006c809c0838d250006248038080006d08000c50bfb1d002a0800251327470804c36d998004808006d91849f8809e08191cb0012748006080043f0615a0803003e500000c080077300b7f8803a080386f000414822e0231180372475d0400480801c19017e5c8012080015d1b43808020051dc0001e0a593400120536e0003455e1380080076d9800060804e790004ac803c0bb90c0072081efcb0000b081783ddfa0001809275dd000030803e08001fd00b23c805a081aac5000940801808004cdd9a330800c085fe9300002880de1ae54c001c08006d34afc048048080280300840c80020801e890e9fb0800617f96c000c0bed9c00341336ec008a080061721d9b080f2080358101c094802e022290003c06a9c800d408170e1002e3080600f02500024,
  0x800abd002c1c802001c40c001e081de550011e080b40801949011d08812a08213290001bc8084080116f007ca48030081bb3b00042c809618603000e60e170c036c0800b2d024fc4828208000e9179918800a086670700012c806202b79000281ebc40007808043cf007b908002082d94100008c8004174aec007808008dd00375c800e2983e80004080044f004710802006e9f00024080003b08001eb1bae69005412d700006c4359f8017a080246b08f264800a08003f506a0e0801880571000f60266c40012ade020003c087d24300004880b608169cf00053c817a020458025c0dda3001340800abd324ad88022080474b003a2c80300800a3100255c80020800191045340803c080a2910004a88058033b88000c98730000060237e400260285f800229ce4fc003801df14000c137aa40016080c6a1000390802428222800f608020ab01299c8060,
  0x35deb80014080283f001a8080b8554730006e2db44400520797d000380805c87000460804608002ef0459fc80c008048b900309c8326592778002a04400c007c08014cb0032048254039c4c004e0803a6303ba28800c01d060000a08456c50000b4803c08006a100452480203b245400240b918c002a08101ff000e3880820800101080013301f0a5007208010210c0e708014c541d801a208181670000e480b008007bb96fcdc807c0801c3d09c86480ba97cde80090080052702db28805c0801a8911204081020803d97001c248456080ae9d003a30822e0801ad5193804801e08035090428388018048c98000608000a301d07480280a3584000c080150b1ff38c804e1402f8000e08e9fc002e08003b9014dc080140800a3d09f4e8803a0808acb0004d4814c0800c310c6c14801e08183410012708046026bec007a0800683791dd0801667d7cc00b40800d4f00eebc801a081b4150013888016,
  0x1b490003602ed6c05e0084851d000174802408006b902085c804e0800f31064080803008003a901c020801808002c5086c70801408004490075688004080016701f5c0802008006cd2feb80803603f4ac002808001bb0646ec80562ade38002a01e304001e08036110077a8801e0e445400120800f5b09585880520e98d400805bb01c000a05e29000480800e87001aa08030073c800030ace06000660802e6f0941c48026057ea803c4261a80017046ece003cc01e628007e8befa40040029dfc000608658000240801c8b0de3a880080800fa7006cc8802a08001a50698548004133d4c0024028b2400300acb3c001a080b1f50008508010080d55f0032d08026b67f2c00160753a800385045d800700800419007de8803814fd380024070af0007c0800a490045a880020ae8e4003a083d78d000060821c,
  0x8000df5d4a5880c6334074028a0800b23064448804c080d811005040801e0281640014080c731000394807821f07c005a38255800f6034a44013e1a9350001049bbd00042080015d00a5b480e60800fb30a8ca08126080405d000c2c804208003a1008c50800a08002815e671c804a08004550074488010080139d074fb880360803d37001b24807e03e3a0000c08020ed001c38800608ff4c003c0800883001ee48018724d4c008402136c03a208142b500013881520800cf109820c80120806989000280802a08018d90012a48048081819d0000f48054091aec01e008005fb0b2c2480340805fa100dee480120811bf10000d8800c080421f0006908030080065b003ff0801894bc00014c01a2280010039378003001e46800680806079003c38802ed4f874002008044c90005b4801c05da74005a057630000e08071e10002a4800c0802065003a7c805a08003130052d8818c,
  0x8008330044bc806408050a100078c80060800059080010113ae5100240802add0009d88014d86b20000cc41d380030080112d2b0ef8802a081181f000af48034670134003c01a7b400a8080c0f1008ed48032035180004e865c54000c080640100e68480d24e6ea80034082252b000cc0801a08008590057448030080062b02bf4c8054089adbd0000f4803c5e11dc00280801697006abc80120806db7005e38802c0263c000f00804a0f001c60812a3b3c34008012d3c400520801159002cb880b013ae88000c08005a70333b080a208003e50a71c4803093196c016c39ffb4003c10d9c40012080bb2700307880200b180800040800455038f10801e024204006e0804409000aa880f40801cc902fb50821ec1070c0180080017570813c80d6054f7800324aeb1c000a08002ef0202508030080038f0060908020c6c7f0002409a2880022172df400c6,
  0x12c3d400180804f63000944804e042c5800420800e09001f4c805217ddb00066080157f02067c804e0801999001f688002080399b01035480d802d34400e808011c50015548002087b1eb00002080d0335f40003c0803e11002508807a0826c4700091480580af8fc002c0800fb500343c845608eb75100002080761fe84c0042080285b0007b080723bcf4c003008000fb00f744805433f54c009208002a10407e0807208248630008a480220829e85000108811001d3f8004808002512014188160bd59b800f8080047f01ceb880169186cc000808002ef005bfc8012104078007c080050905bbc0807208001150392ac801876d0340042064ff800180803c4f0005588006080166f0b3094821808036e900226c80043535d4023c2ba804009421cedc00f20504b000160803b4501b924836607a0880020505e08007c971a00000e08a92bf00001c8060,
  0x80504501dcd883ca5600dc000601fbd80014080079d596ab08022abbf7c0026080c3ad005320801c037698000c084cd630002d080140801b5900b9c8800c0810d21002db0809c0804903000da8810808190bb000448805808007eb057738820008051f70028e8816e0c0afc00fc0800481005a8c80160800b5180ac4880069d5f9c0024080041b00669c80060801517003a98801e080f0d3001dc480680802605003d6c80a04275cc002c0828c400842ea48c008e050fd00236a0ce5c014e0d5eb80044bb7560002802d0f00012052be4001e08020e3066270800c080150b0633a88020080b303003c588030080003d06ebb88028080016108001990315d9009601e8ac004e0800d3d01c620822208003fb080045d0058ed01625cb1b8000275bb4c001c1ea554007eb1ee2000380803259004f1080120801d09000c04802a0800e6b002008801e08017770b656c8022080497300c9a8801a,
  0x80043f41b10080220800d8d0025a480b4081bb090002c480f00800fad1a649c821e08000c50c16a88018084917d000098802a0892d3500006480180808baf0001ac802e081970f001338801808002e7041ef8805408003591258b0801a0800557005cfc802415d22c00a042903c001451ec6c008203658800029318ec003a14415000f808003d71aa20083540800083080010f02ba4900c608185e90005248066080047f005f008070080083f001f20809c09ab9ab000018801a0804f4900140c807608839800120800d4f00920483200eceb4000408004c100d2848014083e33f0003dc801201e31000780228a0004c083392f000048801e08008ad009a5c80061260c000066323c4002018c28c00b2080003508002bd235d71007a08eb7402f806cb1c00f208254990004188100080005915bb9880620335d4000a0f0090004208001bb021edc801e71f2b000183d9b00003e08002930ef3bc8066,
  0x8000a303fbd0803055089000380801aab0022008088080159117ab7080246983b80008080018d4a7818807202bf7c00b2080023b010b3080180802abb000f608036259e9c000ec0d80800580309a800d40800d0102aa40806c0805957024478807608a21fd00009c801861da0c000c0800821094d1c806020a24c00bc085c4e3000184800c0512d4003c08f764002a08008bd02cbb880b40e1770039a0800f7f005304813a0801da7000928806015d20801bc01bdd0007c08000c5080049d015d0900480807f130001f8810a089277700008c800408511bb00018c80300800e21003c248006080026b08005510089410054039a68001a4130540004080011903570c8032424aa8000c558460001008001eb57bac0800c0800c2f12f2e8805c08009712ad1308010080025f0555f0813e080c4f1002bbc82e4670b2c005e080003d04b270805a07791c00c03abf6c0008080207d0a372c8006,
  0x85baa10000ec80121ee638001ed17c040016057d80001e080bbdb000324801208001f700f360807e9a1ae4000ea2acb8000a21411c002a0801051006420800e080076101c93480240b4cd4003c0802b7b00198480587b6594002a1800007d0884082720804c67002594835a08005d50096b88100032ad8001ebbb30c0086027fa0004608010a304aa0c80d8080623b004c1480c285cca0002aa46f3c00345d83040044039f94000c080ffa700307c8016251448003008131c500013880f00828d1d000108802002efa8004085459800a2080092f004434801e08047dd000bb8802605fc8c0054a9100c00580f648c006608007c9018348805c0804601001b10830c3fc0b803ca5ba04c00b0080298f0831bc804604f8a8002c0802f81000700804608009a91aad4480264d5088007621d02c00080eca4c002e,
  0x97a70006e5ba8540022080321d003150804a16c87c00ac080166d02802c82e208011270395a080780d2570006e98e72c00a8080243d000b5480280803d330064148014080254b000974805a08003fd05dcc8802a08158690011b4801008006530439d4801e08c95a5000018800206d8940036084c98008808a24c300007880cc5ac6f0003c08001b1015378824008000a701fe78813a250a140036094f880036080e1010072bc802aaf43980022744ffc005c05de44001c1c962c005002fe4c008208006230436e080aa080811900031c803647a6a0000c1dc9a801c0081e2801c4080044f009dc0800aa89dec010e0802eeb028dd080120800aed00306c803208000c108000e302c489001c08064090013b08026b9b4440018081183d00056c8096080041b0164788028080e3510005e880ba01d91c03f60373080020080509f0002d8803008007090194988066,
  0x694b9c001208001eb39e6a0807803a530003ed7795c000608292c300075880cc193150002e08003fb13c82481e208079cd00025080240802d61000838802408000970800137073121000644875c005a4b56e0001e08007cf7ed754800a039d50004808003cb15f000800c0800283046d588026080259700726480f60801f51002ef081300ea5d000620802e19019ce48090080a5fb00257c81900214d4004e08046cf00039080f60817e43001a94800e08024170175d8800c02f690002e080122903e454802a08012710016e0806034cc2001b8027a30019c08016db0028c881940800989032830800a3add3c001a0f39f8004879b7a800a84bbe2800304d7d78004c080002b05529081500804d51018ab0805c0331d801cc080201d001440801e080e3fb000aec80560808c9f0004288042081ce8b000b8c8094080f8f90001ec8006cbef200002043d3c009a6654a8003c,
  0x801f7b06fe64808c0801f0f00107c805aa000a0001c0865e5b0000d88036daba34008a38911800da08f426700004c805e31d1d8006e07bdc40046135d500038084608b0000e0802a14edbc002209377c700001880a802ec08003201e46c00060800e350b5b28800a01a634002c0803d7b008aa48048bc44b400788bfaa402200805c1d000b3482fc082c983000bbc802a01bcd0006a08005950077c480b60804d2f000310801208157c300026c80287d3e4400025dc42800700811d67000ee8803028b82800140800a9907ecd0800a0427140032080d1c30001d88016081551500174c8062555b9800c476698000180801ddb04a250803e032abc0018028e5c00a02aeb1400360804465012858800c084521b0002a080a8c94770000608003a1052734803808093950005bc8096041c980094b55240029a2be36c0204,
  0x80285d048f0480de0ae9c801a2089b19d0000fc80bc9868f400765bac10000c0804639000ac8807808a318004808053ff00ee08801a040f0c0048099878b00001480700801ec700caa4802008005c90b587c835a26b3a001980849e11000370802a02ee74006408946c001e0802e25051fa8800c080043f2ccdc080380800a9715c4d080160800eed005b148030084c45100003c808c08141af000104800a08002e701c818806e6a2afc00280d9ecc004a08072710013e880d60bcba400a2108d08003e0801ba7000a7c801636c0c00008080b6570012b0808201a3dc007e080187f1b669080540902565000048802408001af00d14080060817eff00054c80260840997000458800629b694007e0820d710002e0807804dff0000608b59f100006480b4086d06100010480700e535c00d4080041b499f84816c0298bc01fa01dd88024a08001c10600cc80aa04e340000a,
  0x801c730069d880564b3514000a072e5800240800bf536cbd0802040133000120711ec00481071d4001c081e9f50000b4803e08038ff06e9f8801e080702701ee0c803408007cd00590481ee0800cf7001538810046fe78004e0874e0900002480f20800b5700171880189366e8008e06f414006e085a1330000a0802a0211fc0070d05654001a080055d0183f8803a075bf4006008029650018848018080c9890019d4809808018c1002e04800c08001cf080027700e05d006a08000f101e5e883742364d000120aa71c008e080205f0142b082f40800427003a08802c0809f7d000bf080761d95d4000c08001392c271c805c7dce84001008f19c001408146990000dc80460801c99001e008020081f1a70003408060080001f080008b23cb01002a60980c00300609d4000613a84000a808028bb00289080160802acd0072fc8176080009d02a0b8801008e932f00004880080825def000068805a,
  0x3a4028002a43bda4003032888400420800e17700500808a470a6c00443b19ec0016023c88007a0341cc014a71e61000220800301043dac80b6080d5ef000a008046345ef4004408589400460800aa9008a60816409d5b1f0000088588080da5d0011f88004a0338000180801f0f004410806628eccc0012080472f0202e0800c08039dd0057a88026075f7c00060809e27001550805808000bf038340805608c4d40010080bef30017f4801213b270000815874000b8080008b08000fb9e3911008a08002dd11c5448048a8c3e40006cd33e00008dd6a1000060800815038ecc80360838f510000e880eab1accc000a436170003008000c107a850800e0800ce3045af48222081875d000410820220979c004e080637f0216f080321c0d74002e0804c8d003ab08438080c8ed0004e080060aa22c00300800649bd58a4806217de50001c,
  0x635cc00580803cf1022194809e0804283008ed08276082bfc100026c8166639fd8001e0800d85041ae48056c12c10024a0b106c015208006bb00dda880180800b1b01f7c8801e080207700ab94800a09edc1500001880c63ed654002a080042d00c6d8809633656400020720f8004c080b66f000ff08072080041b06ce348012080010700e1488062082e619000064801609ef28005602b30c0034080040f0048e4800c102f3c00066256e0005002b1c000600800581067780803a0808d3700075c808ad4d52800209c14980010081a2810001c8803e59269400ac08184130001bc812e0800e214114d8814a038bdc010214b93005d00800061154910800a0697bc0018080f4af000954808c26f30c000aaca4c0001230a2cc0008234c04001e080122b386d50801c080022308003fd006e5900360624b40056082247b0001008016080406705f2bc804e,
  0x54bfdc00cc8b9e0c01be2414e0040608000831023cc817a0800c071707608002080001d759c34808208001cd0136c88002070394000a0825a0f0000c08024035928001ecc590400141b829c000c0b7e6c004813b0f400240808ad7004bac8060045dac0078080309109223c800a080035961ff20802c02b58800640a8b4000d20a7a0c02ac25ef9c011a08000ad39cdb0829003985001d82973c00020080142134ba00802e57d974009e4ca288001e080ea7d00020c80287e249c007ec346e0004a03bc44003c035b04001802011400281a71a4004417843c001826c824002273cd88001e0555fc001a08004250a2188802e0800449061224805081e8f400160800eef5b8e4080140308a800600b0278002a01dac400120801e8f0bc4a080dc0236280056,
  0x11bd0400f814f56c001e08000e5014bd8806608135f5003d04803623699004a22a8e7402d2081b6af001dc88024080107b20b6a0801844bc7000100800751504ed080a2080007fbb58dc80120801d7b0029e8800608001cf211c1480120a53d80006080470f0020dc805640fb80001c01de6800440812e6b00014080642a7038003e0689740012080063d084508801639d76400085b345c0072080045d0803a8802eb8a1b40018c6a28401520820755000548815a1a799c030e6add5800700cf97800120802bcd000834801417cc4400360803307021820800a04e51c00060802b8d005280803c0bd1c8013408007c901cbe080e208049e10110c4808c881dbc00649d3b6c006c0801ead04d9c480060813e65001ea8803237f07c00247a0ca4006c08c54fb00001c800608061550229b880180840e130000988024080bce1000a30808e,
  0x80015118fb4c80ec08109750002e4800c051d1c004c9670a402ea0687d0010c09a34f1000018804808000d3056e98801e08054490012cc80740bc23c02ee0800577009808808a0af8940024041b0c00ea059758003608005d53d096c806410fd7c00240806c3500c0548066082850d000690802008132cb0001d0800608051cb000644808e080018500ccd8800c385dd0004222a9c4004a140a9800160b345400060800f170d21e0806813eaf00094b6bd88001208195070001a4806c080349702667c8068104b9c01fc01ae8c00f208014590055408318403db00028082a455000240802c08101a50000e880220819b23000a74801e08055ed013d888006080005905c96480b48925e400324db81000340841119000168802052be9800580800409017958800c0800b5d040da080ba17847c002a9bb9c8009602010c000e08008c30039b0802e,
  0x8157c10016a4801a4a78e0009c0802923046dc8801e3382dc007c064eb400e61698280036082474b00012482ee080360500fd608204029768010ea382cc01aa080011908002dd016bb900460801b370427bc8006112830000e4a61c4000408019971f7cf4803c17bdf4005408003f50737dc810e0814c2d001bf0802a433e54003062da5c003208014710053f88012080044902a6ac802801e4ec003608593c9000138805a01bc54001e0801aad0018a8807805440803bc0713e0002a080099b008e04804808026290749cc801c080006b08000ef08a745001a0826599000130801e0806b39009d54811208000470c82b080800800a6300a870802807c920001208194e900017480720e128801d629404c005a0803925018ea880100800265150408819203f7140008083fa9900013c800a05e4d000381323e00022080a2af0037ec800c1be43c003205c620009a,
  0x80011b051324801403afac000a08032f907dd4880200804b43001138803c08000e5015f50801e05c434009c6c591400ea0801c4b1afe1884d4087b76f00002081c80800d0f0029f080240800cb501b878800408017d500360080300287a0001e0811ff900321c80601d3cac003601fb4800d201a10c00d479175c003c0233b400240801393000fdc800a0433c8002003c1d8001c5301600036ba8a84000e0802485002d0880240802da1007970800a080025f0097d48108380c94002a080917b00241880205b6f8801cc03a38004520863049000074800a73fd8800728a32c40042080006d0463e080024bb75c001e68ace0005a14116c000c45eb0c003a0800905091aa08018027c300024081546d0001688026321c7400a008178790001d480b05d66a40006080958900df70803a08003a1034a4c802c0fb6240028,
  0x804223006ce4800808008e1139304803c211b8c003a461f2800182dd8480012080375d02376c800c080170900bf3480e6087fd89000020802e22c9a4003c99a47c00721ecd380062082fa5900035c8016039ca8001e2bd844006608006a1004e908114080d463003c78813e080a82b000fcc80c81527a402860800089050c7080d808006235204408008bf1af0002a30bf9c001808013570085c4804c341afc004a080022d0ad3008018086a6130000d0807c080030103e298801a0b357c0004ad63dc003e081da95001820827a31658401e61372e000081831d0002a083cddf00054480302215e4007e080016104766080102d288000ae08753470000e4803e080006d023b18800c11be700048080040f003a00804c4c9488001e080044501a16c802608011a703efe08004082ca1d000678800c0345c00044080a7ab004b88801e29cd14001c,
  0x33fbb800aa01ddec00543bc52400b2430d28002a0800bf523a33c800808182c50012d48022084085b00051080a8081196f001c808032080b309002a4c803a08027550083b8802a03efc4000c081136500015c809c080103909c39c8020090c4c00484036e401a2080040f0280b083e0315ef000c608051c100037481ec0977cc019e0800e09001fd080704704f000480809b27004c20803808004bdb4f2f08028b40ea0000c080b38001208ba34000eafc2e8000a02be24000608004093400c880020647bc0022081386b000420804a080051117371c805e08001190d0d70809c08008db5f44c8803c0812ddf00066080d2080021d5ccf7c80201f94ec004008013af219f0c803823cbfc002208e52b500001880120800b150030248020be23ec000408012cd0024e48006080010f2493f080540c718800240810c8d0028e080060800755689d54803c080002b05c2ec8084,
  0x2e018024c080144500ef50800668837c000608007570a8ae88058294a9800180297a800d81346e80042080002b6c971480060c1ea80044080221b000c1080400801c0911c2b080246ed4c8006068875800088af008004c08097cd00048080720800815003294819a02081802b02ddbd8010408012fd0da200803008001f304af2080ca4718dc006cb9f01c005408012370023c4810a091f9b1000038804c0802b310119a080a8092aba300003080a21897bc004a119c68006a08044170044dc801a0804faf00d750801802ed800022081070b004b6c802023e20400481d195c006c08479650002bc809012c0340186080848b00051881a808007cf0028988398166c1800400800923003018804203e4fc00501030cc00240800d2101ed6c801004914c001e10000174b01e08066021a8c001a080394d01c3a080422331640022,
  0x4a6e00028020010000e08e164300004c80120806157007df0800a08618e300003c802a17b908002002a2a8001224cf44002e02bb48000e03e82400c4094180500002481d0081c23b000b8481ba1fe630022e0c9c2402d008104bd002d0c80ba880c80000e671edc002a08000a701ed10803082d7d000060fd31c00901ebd04004e77c2480084080184301c2e0801008023e306e340802a080006d8e3d348008080d727001f4c80460606f0000208022311453848012031d48000a08004ff0075cc801802496c002a04ee10002c0b00f80046041b8c00141ae1d4007069ed6c02b408057890048648006080115f35429080660a264f300001480a0c8238c0116032d380138,
]

theorem S0 : RSFrame.seg 52999944000000 52999944997556 0x410400000151550514411555515514555554554555555515555555555555555555555455514555514554555555515555514554555555555515455555555555555555555555555555555555511555555554555555555555555555551555554555555555545554555555515555554555555555515555555555555554555555555511555555555554555555514515551555515555555555555555554455554515555555515554555555555555515555555554455555511555555555555515555555455555555555555555554555555554555555455555554555555555555555555555554555554555515515555555555555554455555555555554455555555555555555555555555555555515455555554555555515515555555555555555551555555555555555555555555555550555555555555555555555455455555555555551555555515555555555551555555555555555515555555555555555555555455555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999943991808 0x0 D0 8078 = true := by decide +kernel

theorem F : RSFrame.finOK 52999944000000 52999945000000 52999944997556 0x410400000151550514411555515514555554554555555515555555555555555555555455514555514554555555515555514554555555555515455555555555555555555555555555555555511555555554555555555555555555551555554555555555545554555555515555554555555555515555555555555554555555555511555555555554555555514515551555515555555555555555554455554515555555515554555555555555515555555554455555511555555555555515555555455555555555555555554555555554555555455555554555555555555555555555554555554555515515555555555555554455555555555554455555555555555555555555555555555515455555554555555515515555555555555555551555555555555555555555555555550555555555555555555555455455555555555551555555515555555555551555555555555555515555555555555555555555455555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999944 * 1000000 ≤ n → n < 52999945 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999944000000 52999943991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999944 <= b) (hhi : b < 52999945) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999944 52999945 RSData.cov b hb hlo hhi
