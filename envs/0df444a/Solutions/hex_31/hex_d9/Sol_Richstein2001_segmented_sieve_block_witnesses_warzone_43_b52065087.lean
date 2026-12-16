-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065087
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:26:26.408571+00:00
-- url     : https://prove2.me/submissions/30c8a930-6944-4a6c-87a5-b5e6b1812fcf

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065087. Every even n in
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
  0x801d9f003bf4800608013672095e0819201d28c00ec08037d50058248064081112b00057c80024d2e980064c62cd0002009eb869000010801608007eb023754803c08204370004a48014080caed000eb480180fdbdc003408094c300cc24802a0806f0d002b68802a838b9c002c78592c00060802911000860800408000ad0667f88002080035f0091b4800c08018b901d944805802e11c00ea6454f8008c08009a39b15608046080031db1cb3480560800c5b5c307881c00802f6f011e988588080017f0a9e18826a0800b292f9c6480060802fed0471d8807208001b101563c800601db98003c08531e3000030803808adab90000208010080004708002090b0b810014171cb8003008027af018ba8801008002591e9eb8800608000fb13d454800e08006fd02b9f0801839a78000ae16177c002406d654001808007cf00ec9c804801b89c0006080062f032c30805a080139f04504c8034d2678c007a05dd0015c4,
  0x4f4ddc0010080b33f006f9c803c0cdb9c00ba2c18700008080010d080016f0258e10034080c28f0065b88066080986b0006b480440817c5d00161c802a0fa1f0002a080618b00b04480180806193003bfc80246f1a8400ee165c180078080006702da688164289f700138193ac0001e08001cd2acbb48190081daeb00021c806608cf7db000018801e095c86b00000c80480a506c002c0815d3700244c8114080673f000b24837e0805a4d00c2f08034198e5800c20805e85008fcc8040086558500014480b013657c009a0801f85001f50800e0803001056cec802e08016a9002928802c08003b917348080480817849000310801c4198c8003c6ffb400024080062b003ac88006152de40044080486d000634800a1520100048080076d0174c0807212f12c000208ee68001e080008308000c503c2e50040080032b005e2c801e0815175002520835a08005e707280483da082170d0006e880841ec8500022,
  0x804ce700a72c801008082df00372c80021e4ab000540c6808001216a0140006080036d00bc08806a2cd78c0014080bc330001b480180808f4b0003c48024609aac001008021e5004efc800e0279c80088080003508002a50b4ca90098087b2f30001588048080a229000548804c08004690111c080320bbbd40028ccdf44013801c7c401460597b0018a033954009e02a440005e0800b9b004044822e08007eb0030a8816a52ffc40046088676b00004880421732d400cc087b14f0000248176089b47700004080480800a9f002ad08018a67f0000600800175029a4080400800d8501d6408092080565d0004248058080eed500045c802c6efb84001e080446f0056f8802a0286b4004001c3d4000c0862c1b00012c800e0822ae10000b081a2080154902328c83e62e84c001de095154100000c801a13327000542b8de8010008033fd00067881500800b7b0227b88026,
  0x83d99f00023080120ba800b000004803626fe60002ea0cadc00420800035265140806072a38000d20827b6f0001a48018081279f0006b480866a2fe0028205774c04180871cdb0000fc80020a1e2800524c3fd400b4080033503a134801a044a38013655b63c003209bcfe5000008804028b738002695ba3c001e080b70500019080166136140032070540000c08079cd0108b8802208277d900096c801a0978d0005808002d701ff808014bb8ff8000615c274007c08013ff00123c80020802135007f908036080267b000e5c805e0801db71445e8802408002590073e0803630eba4000c380ebc002408036350039e480480a5108300000c800c182e5c001408025cd0454dc80540803c5b05a68c802807ddb4004a081568000a0803ba5000ccc805a01eb1004568c565c0066080004f03a48880540800e355b395081bc14aeb80302,
  0x227ec00580800cfb010d4c801402051c001201c87000402491500066080023900b18480a43f196c015abb2e28000808001bb0800265011e59001e70e38c06e20800dcd01c428817601f58c007808d16dd00003480460de4b0000e026e54004608004ff3f700880300800dd31b5238800e080377f0153948004033b340038090d1b300001c802201ecf00032082d80900055c802e080d3eb005790800608006c5002ae480021c4e00001e6940dc00663eb5c8003a053064001408000c108002f9086135004c0f08c4000e0282880016081d651000f548032a5e7c8006a08578ed0001a481e20801709001480818c08025f90060c8806608002e3018704800a08084af00160880140722e00066ce20e400520838497000090804e4e1dc40014020eb4002a08006850066b8805e07827c00480801a7b00092480120914c37000048803e1038bc001e,
  0x70967c000c08063c500f034808a0810edd000ee080ca0fe88c034e4c0b30008c0800851006d88801e080015d6c235c801203a388001008026650099d88050086b8e500005880422fb80400de077618004e0b52d400fa0802c9f0019c881ac11999000220802f41003e6480561160e00042080112700b494800408000ef11bca4801419d9b400f00800dab03cd3c808e080024102cb5080140800257080032b0184e9000c8e361000640f14e800060800989001c44803c0800c31167cdc80aa1442f000641bfb8800860800ffb0f58dc80e2cabbb800788af1f8058e0801525000bf4800e147250004c0818a91000ca8802a08534830001ec808c0280f40064af662c0044081a2730002e48066080040f29215080062a5d7c00164974d800022709a400c40800419020214800e0812afd0001108052080a243000ccc80500900ac00100801d690320648020,
  0x4029bc00240802ce301cc3c80c0082ee710000c4803408026dd0171b480320800737003658806a0251ac000e0629c8001c0803259072780805a68361c004e082195f0000f0803c080312700160880260800313004ec4802210f038000c2505f00042271bcc00022e7998000a2ac3240008080050b005adc80460552a8000205a7c4060005bf3c001002ca0c002604e1b8000a094026d0000248012080035905c490806858cee0002808180d7000cf08042080008908000c7049ee5000c0c09e40024094d33700000c80420851e750000d8802c0801e89005a7081fe0806c0500298c82340800cb3135a9480580800125021b4c80980543a4002808015b500b37c8012080014b0208c8800e294994005409101c700004c800603bbd802081057680194025b1001120880bc01320ad8c8003c08002090205508090022cb00006080008b216b04802c,
  0x8002410800373026a690028088475d0000d88024091b900014082abe90005c8801c0801b4107131080480800713248e208030080002f324c008042087f9c00260800277088e1080581c908000020800821011a5c8106080003d0c66f0803808010b102300080347d5ab8004e08000d3080023b0d94f5003608008dd8c3fd0810a08009f500d304810c08006f7035c9480ea080bea9004050854208002cf0800641008f3d014a0295780018082ad85000098803c7f079000420765f4000c08bf31100001480640e8cec0008098414500001c80220800f3156527880240800a81b967f0801a08002d727d394801e08011d1003e20802208178df00075c800c8cb554005a08004cf013fb08050041d700016080085f00246c80300803067001dc4800e0800841033058802244220c001e1014a800ba080292101a09480800c79b51000004806a080028d017f40802c0a1db80334080758900138080bc080094d10169880ee0800ad911cd3c83ec0800d8b01dcbc800c,
  0x5e2d4002e11f5e0001a08015c1091fb4803c0805293012bec806c080114700163480f408029bf012c9c80260800dcd4f54e8876c0cb610002c1aa3f800541341500006b74654002e379e4800080803acd0134c8801e096143b00002c802408068d70048f4805a01f8200040080020b02c220800210e7e4000c09bc5f900001c8010031a94001a08009550b78f0800408005c906f498802c040910007609bc94001408001bb00c814808408003d14d836480e20800281029cd080201264700018084828f000040804008004811f32c08092db539c003a080021d019f68804408207950000a0801e0378ac00a80663ec00ca08000491e0f008392173abc043e330860003616c1e4000a0800449821fa0805a080031d035ed480066ecee0000e6fab2c003a080033b00df50800852a08000400800035042f00800e080003b06e87c805a08011453840b08024,
  0xb30e8004208007f76878c4808c3e9dc4007803b3bc00660bf000000a08000250a4a84808c08055a9012424803a0f49200062082491f000094802a080db8f0002f88096093bd40036080391d014bd08042893a14002a7d30f800300808a2301182880700800d1f01291880aa47c63c001244f3e0000c052d48002e08568610002048126031aa000740800f4d01d04880420800ffd020e4c80061fc778002a08166a50004cc801e3d5458001008013df098598805c0e2b8004360b5344014408004a91076ac806e81f950025607191c0008080099b005a048004080a75900725480020ed838000606b224004e0804a2303a2408018087c5d10000d081060800c6d001a1c80ba0b8bf0006c080060d0800655002ef9001408214510015508010080052f0c47d08006080020b0239c4804a0800355013a5080b21b585c001e0e0310000209550c0018,
  0x1db3480058073338006801cdd8001e080025f08006170073950016080454900804083060800463082f2c810e02d79800a407db10006002b03000847fc58800360a877c00360916dfd000010802e080121d03534c80140b71cc00100800de5006414800e1a9ef00054080035500a918806022212800ee0801a4d00f93c837a08070330009c880a6080800f012f9c80240828c3d0001d4801201cf80003808043a9000590800408010690247c8800808005c901079880842807500058080003d080012514f64100722b064400320808ebd0012f881840f26100032080d94500344c8006080028739ec808060cac640011e0800cbb0042cc81800800977051b4c8078080b885000264801408130af00078480100b2b9c001e0800b1b470a90802c0a8e49100000880726a9bbc01fe08e5c8031004be58009c0801619001f80807208002c50a652480601dc0c4000c08002331317e48036,
  0x822f9d00119c8030026aac002a082dcf1000448807808a236b00003880280813f69000d68801416ed00004262962c005222f4e8001e08008bf3a70dc8050080049343c40c802208028d90256688012080059500372c80240d1c64002027e9bc007c0802d61000fcc826c08008c3086144832a0848745000098807e08ad545000064801c0698940024415fbc004408031b1015b8c804c0804b31001494801808013f3010fbc80081b1cdc0034080151f0062dc8042082a0b9000060800e0337dc0048bb86c400b8022314019a0800a2108fbd0807c08002ef08005d100889901ac01ec8000460800f0d5b6044803e259e380078082089d000388805808007273a76b8800c080359900054080c80800241ab5e70801c33547801bc0801f1b001f80801e1a29ec008c0803ba70559ac817801edd401ce0802fdd0a3e60800260affc0040081d11d0001ec803208012d1003e98802a02addc001e,
  0x384d8018c165a5000200800047080028d27e57100900950a2b0000108088080006b29bbc080d41a6c48004e02231c000405a2c4006809c6340018080608500639481b008008ad00d2c480ea080300102c8c080fc08016bd277f1880040802b6d01c8c0805a44ba040050059e9400285fa7a4003808003f1205a6c803a08019fd001b488258081ecdd00049880140855c1b00016081a8080619d00051080140e61280016080074f00426c809208016390e1c5880040800065080010f0a3d710012081429f00257480240696b40036080bde300397880020bee64001074afcc00260804f2d0337d880b4080022d022d6080dc080037308006fd0042a904da206c6400320800295065db08036080ff07000f4480764ff8d8003e0260440030038e34000a0800e210019088044080b1e500104080724c0b64040008002f900e16c802002c9fc005e08001b708001cf00a5610036080003d080025905abad00240409740008,
  0x28ef3c00121335a8013aabe9b403ee080e81b00034880022e77040042c26e30002408003ad3f0f08803608001e700d42c807208012b30264e880280801f910078d880560439dc000a279888000c04a3d00014020cd8005e0414fc004a01f6180028198df800560800aab03269c814e0236a003f60800bc3892be48030034d6403ba08016db054ea0802c08014d52f8688802e24c204006c0800125080033d043d4d001a081393f0011e08052080722f00ad3480b40fa80c000208004d5008350801e0815a430003c4800a032340000608010a553c70c805c080003d51043c800c0e4a240006da7448002a01bc4c0078044fd4001c0792cc00146f181c00960800061080013d0457e900ae080024b04e2e48028080066505d1d480440803bd1003b2480360809deb0009688018083510700014880040521d0024e7e8eb4010e03e1f80118,
  0x892c8f000038800608003e50097f480305c2fac002208003551e6cd8804459038000120800a3d00956c800402bf14002608083b90005c88078c422c800d20c8f14000a08075b500d7a080d40803a0300cd88827c081bfe5000440816e08149c50007848222080013908eb2080340fde18004408000ef1eaaf082160803ea1000f7c802808137c90010148012080020b0e02b080146b41d8001e0800cf112568c80302bd464004e0e39b0002e080cd3d000f9c801e0909387000018805408c88c9000030800e080263b01013c804c08229e1000114807859139c001a080da7b002158801c08000d3080051501aca100780801319022050802a0804f8100eafc800608020ef001d10800c08001b100d2a8c0060805a1f00129c807e0d40100006060aa4002a0800f7f039f90801e0801b8302ce4480482bccd400d208459b90000608012080163900a5248020c42d1c001808085d500386c804c0815113000504826c044a2c0058,
  0x8a6dc500001c801208001f7065d1080f008007bb0327d08058080020974ca00805a3329f400727d68980008dbe36800360836a4009c01ad74001c0801d4b0226d480560800527020d70801e0bf5d19000004802e0800a9746b97880a4080358f0112f08058b9cac0008408034e10009188036082557900009c801e08007f787b010802a0efed4002c080505300ed048046080432501a898805a0c2724009e08035a100fab882eca2b250000e08013ed0021ec856e080011b1634e8806c080003508000710a14c1009e01e6a4000c08012530038ec8028085b3c001e08230cf000ae0800808003fb1342f0803a6fbafc0006080b4350004508012577cbc003e080a37b003d3080ea04a0540046080085100531080021de46c002808008f500adac802c08001c10b92dc804208000c1080027707a261006c047eb8004208018df001b3481080215a40022cb7d500020515690002e3efdb4000e,
  0x806fbb000704801e080a7150001a8800a08092c300801c80c8080014b19c94c80ba92d680004008001d3010500800608026d500321c80329705b0001e93a7a400180800329010994802a085a1b500005080048be0d800083d5308002e3ec58c00380806511006c04805a025ad8013c167c4000e6080d7570084bc806402f4cc000808d31f500007c80701000017bee90c8032081e75700057881261b8f7400060dd18000e40802fd1002548800a081d24300138c802a42bc10000ea375fc009479236c0026081f589000140805a0809bb10013c481080ae8740058081ec4f0004a4807808007b50f923480320830b630001d8811e04d694025e17c400008c08006d90060f8800a0849a65000114800808002f500c04c801c06921c004e23d7b00018080003b67b3c08062080122b3e5fe4818a029aa800fe080249b000f34818a08001bb00c22881e808175a3001b58802a,
  0x898bfd00003c8002cc3d1000162b0014001438dcdc00e4080095f082c24801001cc740048707c040044080830b0008ec801e0820c11000c2080ba307eac00300802e070007b4801606cea000060812973003534805434008c0132080004f15cd6880a40804f6d02d40080a8080f79d0001f080ee0e07cc03d469b19402c4d75de4009c08171430027d4802208001fd02d048806058ace80014720a400064086d499000048800e322cb400720801aab002278802e083b9e700009c80020801a6b0655b880900222e80012047abc006a08010bb001500803c618b5800fcd28d900050803bd0004608000ef121ac480de08014e32896f8848002a6d800500525b8004c0800d2d023cd082a60590ac012c4bf3240020080034720989c804044fcac002608041b7013640803c080017b0171088010090bd31000018803203472c0078,
  0x53a62800100d420800f80802735022e08800659b5a40052080062b5e2888801e08032a700047481760801a7b1408008198160810022e080030186e0ac8258282f4402d008006fd146194800a724a7000080814c8d0022008090080195b0009a0801c08002c5da725880020802a2503bd4c803a607a700030022d70000617573400320548600022080026908ab34803608056e70003f0801e029424000808dd17f0000148076d6c4580060080003508000433a3579008a080bc41000c9c8012048a8000188a0f90007808004550043208054080232901a058804a08000ef080066502089d00480800c73060d6c8012080033b00d3708082cd1ebc01162c68c0054a08044bd04d4b4816e650c700018083a321000360806208020c5119d2c8012060f68000a08001b100cb34803e051cf8004e08076db003d04803a08053db02605880fc0800e09224ca0801208ea6ad00006c8042080010708001192ea3290042,
  0x1fdad80054080118301b33080565f7814016c080831b0073a4815809503c021c080061706adcc836013cc04006a08004d500fcf080746f5fa800047e50a0003809ae1870000108006086db130000dc8018080146f0466c4803c063824005808019b500ce64803008001a539acec800e08018d90715308058080071f350ee08008080b9ad000370804808000e906d6c08016029db400a4601f7c00a00871483000084801808358eb000114801208007f70831a8804e0800b9b0020c4803808001e709d57480403498cc002a08024d9068da8800e01b85c004c973254004e02ddf8038a033e7c008a02b5600002080004333fe2c800a08116b30008b880085b7858001c080001741eb0080800818b3f0004008112080191500135c801e080002908002dd060d21005c079408006408013df00192080543b2e48001a02d9d4000aa111b000141a3408008208002ab0058a4800e,
  0x8027e30150cc80307d6124006017eb3c0090080299b00080480ae0806c5f0119e880a8080094308a9a8800e90cc44001210979800280bddc8001a0c7354003c0805f990020a480603ddcbc001e080d1870059f080241c1588001c0dae50005c0b51a8005208002d71e621c802408e7cbf000024806637bae0007208003fb29aa8c80c8081b0dd0000ec805a01b20803300458f800903c3c38022e0800a9f0427cc82b808005c9027b5c80340800043174f6c80120801b7306fba0808410a4780008080074f080095f001f49001008041ab001968802408000fb026160802a0801ea101da5480d802c33400180813f3f0001ec80022e31d800600801327023078803c02cdd0007c0800e571e89e8801ebf77bc00320803457057cb8800a0805a0d00a19480300877a2f00009c801a0801a9309fe9080820802b4f021dbc805a0809f6d000918807e080317f0594b4801208000bf0316f88030,
  0x806c970148f0800a08069bb000c0c804e180000708000293d2c01408030c70000600804d8d018640800408008ad24ed788084080006d146c708026babe9403940803f590030cc863203f278001c080035f051660802a04eb4c000c08b0863000054802634352800900800f250410988004080003d080009d06bdc10018080025f9047108050082b0630000d08016080028d02e974802408000f1080019902916d00020800c73001d18803c080089b0027808006084a753000044809c0802ea50ac6e480223c0b8800140804d0f01cab0803c71c738000a0802d4d0020dc802408002f500cd5c80621c72b8004621f2ac001e091bd9900003083540252a800260801cb500c64c86900ce0e4002e08016e5248d00801e08006bb90b31c80200800cb5162a24807808035dd00062c800a0803db500348080020800ed10014a4802808000fb0db7ec8026081b7bb001720801e08000b30beb2c8070925d7c001a05ec3000540872a91000148800608233c30001fc8034,
  0x80285b0168c0801808000fb084bd08056037db4001c0800503037cd48116069a0007b6c4922c00045e86b4001813413c001e019c20000c08898b1000048804e69a0d4002a0800a81242d78804a08022e50019048054030be40016c5e83000440804633000998801ebec12c006c08031ed000a648064084274b00003c8036080032927db60802c0348e800100803ad5011478801e0800aa900507c804a1eef18006a08011ab364ddc801470c19c00060800be1003d9080465a648c003c0826beb000ce480780abf5400ea08015cd000af8805605506408ce080006508001c9162a8100060800853003264801808002f9038d3c80380800107080029300e1dd001815e14400300476b40012080295d0910a080405ac1e00006373a3400180801f0f024c3c800e08789710000b8800c466f90002a08006fd04defc801c21b754004a080e5a50003b0801c02f4d80014,
  0x8000c708001e7018f3d001e4ad180000812a25000160a7f04001e08020ff0276d880080800623003868800a064f1400ae05afa80074080139f11f9e0800a08005570033cc806e042a90000408002394ce978803008071590002b880120800b6f042b948012080008bba6000800c0800509053fe8801208145030005f480023ce9c00040080e1b50045c0801a08001c9026ad4801e0800c61004ab0800408013190017b880420800fbb0fae2480a203e700001253c064004e059f40002c7f49f8008208004630a106480740805e570005cc8034080003b0506f483d80800f17648a74853c23c0ec008808029c3001194800e08f140001c080035f012e2880060800239055c748038080099b0e401c8030080144502058480060800c07025520803c45051800369205fc0076080006b0800293043e91000c1585c800120853b4f00030c802a18bac0008c0aeea8000c0840c390000b080060e7f7c0022,
  0x800c25133b848014137414006c080122b01450c80160800b3f043968804e0800fa713dd848024080152900a8b480fe080245f0257988060135868004c0800751043da0801408003fb0275d8801208004bd003314802a08001fd5cf800803a05c514000c082b4150001a48002080353301fd90815a080071f03d47c8002023c08072008592c900008881180800b2d0089b8800803ae68002808000d33afa888024ad472000240800ae504e5b8801408046c9002e30800a081ccc70000fc805a0883edf0000488062080048b0090d4804c08030cb00dd6480365b9da000b6080069d00578c801088fb6c002a28e540005c078ff8001c07ac70003208c026300001c80062195e0005274e7940026088a0d7000070802a906dac00d2080384b00d3188300029f38054608006b90321c480ea1ecfe80076082ce6f00012c804e082f1cb0003f0806821284000240801b910156c880420800bcb02d6d4801c,
  0x4a81480004080001f9a188080620800aa900476c801e08000ad045b80808a080003b080006b1db9c500fa629328012c223da0002ca3bde8000620950400306db2b4000c0802b3d002d8c801e08012c10a17e8800a07c95c005a08028bd000b4080442fdfb801320401fc022003f8dc00500268e40066047d88002805f7a8002a080fef3000954806208000650341c082a6080373f02df34805a0801e131505c0816276cc7c0012026a9800282c52180018089b75b00004880540801505009f90805a0802dc700eacc8056081169f000a3080d20601340004048a5c001808010b10079d480780806e750036cc80ba08c3a6300003080060802a83004c1480081af444005a080091d7267c08754080061100316880cc080013700e580800602f244004a4d276000640a44d800120217140026080e0d7000608801008001df2d62288006085056300030c803c,
  0x4910c001c0809c2f00045c817002f83c003a0538b000540aacb802467c7364003208055d900afa8804208001df0509ec801c0e733c00209f4ad4003a839148000c1d817000440879680006087348100010c80100800e5901235481bc080163d022014814005b8dc013e0245c802280800d1f0344a880540800dfd001b5080704d7c9000360800139041e448090998bec000c14d354000e080ddc500011082ca2ecf24009606bf50000c125188001608045f700087c802a5b8b88004208000a30459fc801803dadc00060868f8006e90211c0004052e6c0024091fc1100003c804e086df6d000030800608022e11352c48012080042701440080080803145093e90802a080737f0176a482ce08000c712de0082520504b4001808c2495000024807a0e454801da0800b1504a6ec803a0e16f000060d2024003e,
  0x8152050009d881e808026c300465880d60de71400d2150bb8009e808324000402517c009e080075500233880060823cf9000afc800a60937801fa08003f500417481a472c6340042080001f080018d27b669005408001b1011f0080820800599007bcc800e08039af001120800a08000e30800185086785006608000ad037500802a0804549008a6c802408015cd17f34c803e084bceb0002f88046080178d08019c801808421c006810000bf037394800408010a3000ffc805a169da0000c64f7b8000e08dc32b00001c80880800407087d4481dc6be8ec023805349c0018031dac00c608041b70019c8805008009d90120e881ec164200000a08025b109b814800808002f982b70c804e0582400016080f359001464806208019b1042df08004158e38034408002e34034c080d60804cfd00072c80060800869025938801e08008dd0128dc800c09101400800a4ec400340807ea70125ac804a0846667000158801e,
  0x21e834002808000a701e6e48032029a80002808019cf015ff08006080955d000dd480200803fad002eac801205f3c0004e0800313305f6c80dc47f2a4006e0827c1f000790817468b9d80540036ef80028080329f00a338801e0800c9d048dbc80360802a89081270800e64bbfc008e0800013309408804e252f3c0014082c4ad00034c800a04a76000320800a57028e34801016b63c00060800833161490801a0800133080051b01c3f500180800d2d678dac8216022900007c0a54c800242292c00060577500001e0ab2c4000808003b3080064d00755d00c6087e3550000c880460800593080095f002bd5009808b0cc005805481c01020539b80072844d940362080e38300301080220812475001134808c08017bf0015ec808a08000e30777e0800a02088c0096080194906bee0804e082dabb000054801a9f1a30001e13e314001c0800fe900f90c808c080025f0185b480ee,
  0x801025000f9c8006024540008a08023270025d4805a028338010462a3d004a808006a3d7a1e0802a45b25c000212084800880800107121b78803c080021d05d84080360800e9b092394803c08000c505f3dc8042280000541d5e8806801d0980042718f5400040805bb100048c80780233dc001a080cd5b000a7880902d0d28005e020d840092080b3870026a880040337b000660802c350a9efc805008051a10009ec805e084f7ff00022880260bdbfc0136045a50002a0801a7b00786c8044080a3e500180480640219cc018c04c26c000250e150002a68962c005202ae28002c030be0020a15cdcc00dc0811ce300012c815c09710402ac0800e210115148038080017fabe77c8036080199900161880b2122064002657bfc8000408004cd02103080260800b1102fbac8028084921300003c80c22766b0009408004eb00d6c8807a,
  0x3229b4004c080015d0277ec80a80a4784004808018ad0117fc806204a5e80024085f10000c0800b51003728803403f0900026078f1400e41a37bc003c0803ed70260b4848404ae740018080fc7300024c803c0fd104001a01ce20002e021f8400140807211000f648022080648500e5c8802608004250061ac8012080195b007c88801c43af7000ce2a4114001e238dd8003a08001330f6ffc820078988c004004122c00900285e400bc0801e6d0017d480be080025f50d930838662053c02040270a4001008003fd07d36480fe0800f47018820801608385b10003848032d45c1000160cd0ec000608f4c9d000018807808001cf3612488002141d9c00460f49980050080023b00c8c8800c08003471a89a0802a08005932e0bf480820807a4b005dd880963d63d400083a5f040030080eedf00026c8084080229d109acc80ac,
  0x8203e70001c8810205583c001a0429e00052080015b04b92480aa491c18000a07cb3c002a08000c7026880800c0a6038000605508c00265413d00160080049389fdf080440800529219028802a080020b0dc244801e067048025c4b76800356080091d00289c80161b532800180808225000678800e02ee9400600800871001d5c801e08005570f962081b6080f72d00027481180800f5332ac0c803c08000bf01731c80060b3ac0006e0801f9100446c80520800fb3003840819a080115f00139c804608004fd03fc00803c080314b0020588008080002b08001c10c07a9002a038cd4001c01f80c020010000ef0db59c81481b9a440024218484006e1ab2c80046a9614c00140abc8c006c0332a4003a03fc78004a08001c908002dd01f245001008008dd0d6f74805008e8f130000148052080004f080006d1062c1006630a4c40152080031307cc30801c080026b00f5288242,
  0xfef3c00604011ec00dc04596c00e6081a165000628802817b608002632a9ac000c080620902396c80460800be90056288068026e28000a08006d9064d4c800c08011d724b9f480020a83e800480800eed00ba988010d4f508008a06b3c4011a08334b10000f0815c02de58003e02d01400160815c1f00015083360531fc01e64eed78003208000590e3cec80128052b00010080715d001290800e099b440004088aa8100002480b6080949f0003a0804e7af2fc0024ae5474007005051400802041b400c40651fc0090480174005008006c5048eec800c40d774001606da7000080812761002bc080c008020510052c080780800f5900119081660802273019d3480c205090000960800829011adc81cc34629c017a080048101c60880441d3bc00048080220300083080420819913001da4819208199e5001d3880b8,
  0x800c5f001210806608000f102de748028080280d000a8c802c08020ab008c54802e0800f173af3e0801e064f8c003002abf4003e02d6680126262d8c0046080092b0afd10850a0f6f0c0038067f84007608536710000c0805c0cb90800460804283009dbc8096080062b09b55080320804a45001414800a08082090004388032080163d15744481f608dfa8d0000188008d9b4a8000c6225e0001c0b3808002608009492c864c800c0493cc001208004a30072e080180b2d50001c019ed800080de6c8000c0228d0005e0847d1900005480060804d0f0006188018047598001808210490001c880480800529a5f8e8802c080095f001f00806a0801b3713a1b4804e080040f02b5908002080150b0037b4800c0803fd3003cd480dc080023b00df74807e08019811eb3408356089c86900001c840808182c5001184804c080017b02f97c804e0800107081810801e129a8c0006080238000e,
  0x800f4d15883485c20666a800060804c0d024d2c80bc080582b001dd480061cacd80016081bb2d000474805a037668000c929c1000380808003000bc0802408013df017cf880047dc790003808000c5069380803a0d2aec002a080122b0103c8802422623002d247955400dc08000a308003ad0767950006080065b005d18802008008dd003638803c01b350003014c5f00088083e24900006080080c3310003a080008911ca24802a05cad8002a0802ac5014cc482122422d0022631461c01520806073000760800a095cac002a027438000608032cb000c6c80269bc7e0002a02a7c4001c08004190a03a4803e08001671416f8800c080ac930005c0831211fbdc00220c0618025808004074da078804e03f26400325dc93800720c88f4001827703c0022083d019000270804431f76800048e6ec0000eaab6cc005a,
  0x843ec10004208048080013300c930804e0800b9b00381c805a080130d011700805a08004451ba1dc8030080006503bd6c80fc08002ef017d6c830e0833c710008a880240813405001090806413891800020804e7901b05c800c0803dbb0021dc8046080b28b00072081581e47f004e408012310190c8802a080df67004e24802008330fb0000ac804208551150000508016080004708002573d8c9d005a5fd8d0000c057f480026955b440024080049d076b14802a01c9300030080571f003a10800408001a3019c9880243498000024080276b000c18803608193c0068080b27b0026b4801608194f5000ab080da5d1eec00b205e218002cb77420001e761abc0054085064d00002c80cc080b7550012a48012298240001c08052090014b8801e080490d017694805c08375670003ac805a184de00018080046903c2f08088080029300ee20804a0803d7b000b44805a4721c80058bbbfd8002a6f2814008c,
  0x2193780078083f0b9000348807a08001013b1004803408012b93f594c81d608000d301d180801c02bc3801a42f400001b80addb00184080c0d70039a880b60805d790004fc81241312d400720800e3b040e90806608003e508005a7007a1d003208000b308000c102b341002a03e41400880db03c003e080443b000e60803401ed3800380805c51000c988070081040b0014288008048e0800d618cf0c00b00257e40084080458f0388c4803a0801421011eb080020801f3900071c801e2a1ed000480806703013540812c4ba228025008232a50000a8802c080045554a450800c0803cd1011b4880762fb61402a827314c006608001e706ef50807002ce50000808228a90000a080300875f9d0001008064038898006008032b3003e28806008005f32b81088050946ee8001e47505400460800407107bb0800208001f3794c0c8010176964002c0800e35003844800608123d9000ae880f4,
  0xdbd47c005408001990800617010a9500423768d8005a01a3c4000e080215b048c98808a1db33c016070de14019a08089fb003fb0833a99e184024e0800167788de0803a08004697a2d348002743998007c2bec30001808001cd1be58080660800aa901a5a4801e09e0e8006241782c004208049b501c190801c0803929000e58801a0809c9700953c80660efdf800340800b23001830809c0917b1700001880e05b053800a00ce628003ed5ab5c001e0804bcb01f2a080060819e0d00229c800c0298f4004e08008db871220805e080448f00036c805008005d59cf184813c03717c001856361c01d675629003060248b401861c911800241a5b7000420806b2700251c80344c5f0c008008044230005b480182493ec000a08029050134a0806c0bc5380050080229f0c4fd8800a0804e05001d7c8006080b11f0001c88006164d840042,
  0x80093504b2b4804884da0c0268080125f02b2b48360044d6c02240810e65002114805a0802eb10381b8806a080637d0099cc800203b330001808009e33e88a080780e0170002808019a3052e6080608d8e2000de04496400d208000e310164080380808923009eb08064082e2590001f880062907cc006807e27400040aa388300000c8002376ca0001825f010005a2a73ac00dc080031300575482000588a400ea08039bb016510804208ed3c05be080153703df9080b20812503000ffc802a080dc3f000168801e052f44001204ba08002a99a14c002a0afef000980807a270010c080040803419002208800e8d9314005a72bb88002aaf2e8c00060800d034c10a880184b2f98002828e6a8000608002d700657c801e08000f14f52408030080155f00a4a0805a8e7fdc000c02097c004a080016101648080360807e4300020c8070,
  0x8018350759fc81c2080036d263508805604d134003001a674007c0800fa30419f48272080872f005630831008019ab004590804408000e9115af880041eb76000ba08004a304b4748054082396b00017480300800551002e14801a03f65000060a8634002408047890250e4803c080089b0033f4801c08001eb0ba7a48020080e0030026fc80c003178c001c269634003c08003df0c2a9c8002083d98006a080013303e9c4804a0803b8100209080a046365001ac4fa948025808005090196b882bc43b7500096081eff7001914801204c8c00032894d34004c286aac0044c839d4010008000bf0800359064a7d001e08237890003008036080355100d34480260f87c800520541ec00f0080189d05e464803c080249b04449c80560800cc700482080223c0d7400140dbee400067cc7f8000a0800d030412a4803e0800281010298801c0850939000060800c0800757015e288002,
  0x802bf90195fc806c080b417002e8c801a111158007e20c62c002404d4f4018017a4c402160801cc90859e8819e030ecc00d208ad4e5000038803008007d319bf6880120c8284005a06802000040642d8000c08001f3927900803008000350a0c20802001ada0009a081ee1d000d7480d4adc44c0072140f200010080abb90025808066983ed4006c08006110245f4803e03f6a0001019dc40001808018df0037b0809c080952d0002b8814408004eb0b3bb0825e08005d100321c826402c31c00de0806faf0017d0808c08008bf001b88804e08001eb080028d0384650030080025f08002a100fd4d000608fa100006147a1c006c3a138c001608018670196e080b433f1f8011008004b103c7b881020d492c0018d3c5a4000a3d2510003608001c9396e4c8002404de0004e080403100169c801808a45a9000074801208000c10df9d0803aa4e35c0060,
  0x80016f01e07481da513430002a0801bd70431d4800a080006b02d168800e08006fd0036448022101d480006025854002608000bf1934b0801e180f5c006a0e2380001e1b20f4001e16a9e8001808ab011000018809608074ab00c654804e440f70006c0800c6d0bc1a88018087f180078206268009e08002bd352744801c0beee400320af24000100800f430971a08018085a5ef000030802a02277c0068084fb8b00003480400a8bdc007804f3a4011a08be7b300007880f21b667c01ae08002bd1b478881f402f20001182e2630001a03e3a4000c080769f0130c4801e127618003cce5f90006c0d5f3800180fec78001609c658900000c801e08332ab0000608078025a70003608016eb00122480c816dd2c000408052a5010dac80300812ed7000bf48036244920005a08016b50dc6bc804208009fd1bc3a881da,
  0x23dcc00505054a4003617940800be080453100042c813816d7e400d40804c2101f334803a08000df012480804a0b3c9c000a080107b0481c88014021df0001203455c000a08013bb38ea5880440801ddb0093d0807207f8f4001c080008b05ced480120805ad300087080783b8440002a080a301002d248078080035500672c8014b67a6c01600804adb00cfcc82545a0d0c05020802a9d0018488044088907d0000a08016080139d00159c80120819c130000f0802c1eb8580012081e61f000074802808aa06b000054801408000c508000df1db815000a084703f0004c8802a9bea64007808016970267cc81d6082b2f7000058802408039b3002350803a0215dc000e08021f5022ac0800a0802923001764801e5e35f000240804d2f02bba88032d5ccac006008163250001e480460840fa90002b8800e03547c00461a2d10003208553090000948018086930d00004480f036154404bc,
  0x8003df0084a480480af684003c080187f00358c8030080017f01525480641dfd0c007a02b960000a38ca9c00740801f010179e48090034a2c00960800017286d4880282b6e78003204c0ac00040800617003a8c80240235d400302b3e54003201a87001660801b2300821481b021e2bc01b811a284004208004c7003f50808405606802fa0dd8fc000a080694300c7e0800807e77000b8080c8290003608218080a5e3000410803608010c101078c800a173af0000e08056ff000fa48004931f1400800800a1f05143c800a08060d90025f8801e19968c005a3cf078004a080034708005930087bd00465c74f8001414ea00004c080c383000708800c08030370219f0805a54d2b4006e3baf400148080335f005730838675f3bc00be0810753000108803c08000c71b237080ce08002bd00604480be0819f330001f8801a05a9940028,
  0x80004908001330570310186745cd400e60ae7b800180805815000e7880940800067080036d033d210080231d6001ec57cf680280b872c8010208031030151bc80500803edb0023b480e80800a7fb9e4dc801a0f4d2000060805f47011144807808082df00c0c480a00424bc009c08022390006cc800e026810005a2e45e4001009854400365e12b0003208009ad1b3d4c807208004a300f53880220d842c0092028a6000106b0280001824fd500104080bc6f0073a880de0802f8300404c8004284c4c01f854af1404981455cc0060089323f00003c801e100004f08000e3042b59000e0817bcf000d6c802405837c00d608016c30f09a8807e08008212aa5e480500e82ec01020800611090c288034088aa8b0000f0800807b1c000243e0fd8004e08492070002ec801e02ea600064857d78002608004070abdc4801e080061f5b74d0803c0800161080020b00d869002a,
  0x3a02d401ae08018b90e5488802a081d15b001b6c801453078c000a0543a800860a5d9c002e08073610003c0811c0804bad018b488010080006b080007f0fbb0901f408001b703e300804099e280000e083c8b900005c802e0801fb5001368800e25cc0c0016080002b0648c080a8080089f027db080540426d8001e0809d5b00aa1c80320bc5b8006c0800e3b0562708054d011b8004c74d510011a086bfcf000144843827878400203c1cb4004e115af0000c107858009008083e7000638802408193b5000a10802802c940002c02a2680046110334007408014e3001b1480241404ec019e08065a5016bd0809a01d0ac00de08026050dea8080023831f4001c02c934000e0809b9f0003f880360800119080023300f52d007208dc88007808000d305ebb8803a080d141000b0480320800d1f1841b0801618483c000851566c00120800527002ff08070,
  0x2748300062084005d000104807c0803f79004dc4800e08030e50945388018865fa800c4080022d09cf008296080181d28f0dc84b0080394d048c7480161b29b800a808001e710876880026c33bc00340803209001d1c80c81f765c0022058938001a109ef4009a0800a7572def080480783c000b4450b2800204b9a580006219f2c0004c9dcd400ba8e56f0001a08002ab00af04803014e414001c0800c9d0a6644804e072288002c080374f000d9080ee0800a7b30ddc48186083bf87000168801247127c001a0824623000070803608107290000f4804c08042190009e480a408001a506a634831008001e7009354808a0fe010000e06c39402ee171638005407e170002a0800aa90dd7ac801c080048108005bf0066cd00425126a000b0580000274793ac022080183700351c805610dc900078080018d4cb260801c0832cc3000198805a081813d00090c8050,
  0x2c61c001e08004fd0040c8803c086047b000030800690ddc400020800065615f808016081485b0000e4801a0e31a0004008027c1001020804e0806113005fdc80329b4560000c0802b55003a78801c05c0d00174081844500037880e40815cb50005a0812203ab7400d6080108501305080aa08011a1003d0c805a7c169800400b05c800141ae4000118080bd67001350805c022fd800520800377063c0c806208001a301abd0802806ebe0004a08bc98d00002c80c608091270002c0822c2243e8004208020c302f7b480440679fc022c08079f70004bc8042076b0000f6084e9dd00003c82dc0802ab901c47c80261a081000164d9ed4001a0369d0004808018fd031e2080180800283a7d67080c43fa9f8002676b8d400060800c770636108036080042d0ac8bc803601b1b800100462d8004202102400382442bc000a02ab7000c0,
  0x8d775c001808092f3006aac80880800883001b0c800c2addac002c0685840064080025f014fac801e7256e800600800c73007ff880b40800e7118fba080da07828400de080050bb79cb080400800f5b1dc550806205719c0010080042742393c8048080031301110c8126080953500d9508044080228700081880345affc000e4133fc80110892ac800a60800b1510575c823a080004f0344b8809880b3d8002808107e7002628803208016eb005024803408004ff319434800e055d5000640ed2b800e00aed1800600db728022c6d2a50007e08029f3012ffc8014080b59900553c8096560540001208003b908003e501a69d0060176e040028080230b01ebac80240800dbd64d214808c080bc4100067c80767b14400290080035b12f8208270080110b003040806463ec5800ae1b5994003e567ce0001c0357d8006c081b27b0013b0803e08445370000448028,
  0x6b574004804f95c002a08007bb002af08008080006b024a408004080146b35e818800808001010236d8805808000d3253de880320807e4101000480226ebd7000f60807bd3003b4c801e08004431cc938804e086fac00ec2807cc0010080116f0602ac8054082a9830002048014080155f0010dc80720830ffb0000e0802803411005101604d00044080fc59003cb8830a080108710bd8c810208ad2e500003080960800679235fec8014396914001808016390297f4802808016c31d3f7c80020800377005038800a08024cb04e5f4800e08006f10165288010080ece7004788809e080c71b00352c80520332b8004a080bb1f00091c80dc01bcfc002aaad6d80036085eead000054800e0801a110009a08006025eac003c080770300065c80120f159800c6080645d011ef48234080015d0307e4811819b9e4001a3b79a001d40802861041d5882621d949c011008004d5009524804e0800b2d04dba8801e,
  0xa9bb40012080035908006c5005d31000e0800b9301000c800c22b32c007808d1ac00047074e4002008e4a40012059bc000180802bbd00103080960806b57007b8c804e082d9170003e882560ede9401e6224c1001ee0800bcf0296b4800408001bb009294803808119c004647e170008408006d90025f8801208027ef002a5480aa2e66f0025011e77000d20800c5f88aacc8032080003b0953a88066080236b00154c801008008c304df4c801a0814ced000448804e118b74000c2829ec007608a9f370000188020824cc800460802f41001adc803c0800af30e95a480265d47a800e42ecb100018080417b017a80811208007c300767482e4080eae50053bc805a05cfe0000a080063d03041480f2080051127b578800c0800b5703f130800a189564006640ad90003208910e7000034807e01ff90044a080986f00079c8018081ee350005e4802a0426380022,
  0x8015910655d4805c32c6cc00ee0801d5d0034c8812e080048b119d94838a0a3958001834cd98031e08002770316cc801e08050d5007d3080760802113008a0c801808005cb02427c80ae029e98006698e0a40002081ef770007488076081825d002634801410e94c005e08072e3000948800608005295e491c801e080002f08000c7ade171003e3a7414000a080843b0003608002099e740096080c8ed001d5080040801709034a88801e029664003c0801ecb00b40c802a0800035077e2080140800445a596c8810c08011ab29e020801408002e7aa8528803408018371693b0825898e4a004a6884794000a0800025080011b13fec1000c0917e270000188056080004fad3bf4801009b03fb00000c800e0800a3d1a9bc08042080430f023c2c82080224f401801de26c005a024828002c080095f002e60801225fbd4003a08062dd0109f88018d9ebe8000204645400427159300028202b000186,
  0x800b6f006120801808043a9000570827e064f6400a088b1d40138c5ac6c019a0a11949000010806a080bea9000264800e080062f005ce0808e066b94001208020e70035a0803e080d2c7001d3c805a0822a2f000c50800a82dc34004404bfbc00a20800269027f5080b208770d500005481020800fa104891880bc08003a902cf5081f6080467f0017348020080153d00151c803a025cb0008a051114003808059f500a5ec8102080ee210005388138083c34f0000f881e613b67c002845a434008a08113dd0001088024080010db8d520803226c32400f408002ef080046300edb5008608003fd0143d88028099888003839f7a8002808059e9007d58802a15660c0018081fbe50000cc818008043bd00b84480f20ccb5000588b07a000840831a3b00007880b4080083f3079b0800208042890034c4803a08026c3002148803213cf5400460803e2f000bb8801e08080ab0004ec801e47c9d0002a,
  0xb7168c005a080025100a9b080140801025025198801c08042e3056a30802c030c3800160a39740006022b00000c03aa88012e01dffc00ae08008f9003ad0801e08001a5a7bb14804008a132f0000548012d96c50003608000716e0a5480386a22b4004608067190084a8806c0800115023fd0802a08030b90620ac800208503db000188813608033a30004d4817c0805671019274800a080037103c0c080c059274000080802d3b01139081de0801f8516a2ec807816ae2c04d00802c0f003704800a0f42f0000808000a3060f408094080009708006df018a99000c6bfd00000e0803c29053f54804205c8a0004e08b451500001c8048022de4005208000c5797670807a0850d9100016481c6080015108001a5048751006e0800199080051501f5ed005acc9380000a08007130056dc80423cc768004a24faac0016081d9230013388014080585b009100804e4e70840004080017f042eac80380801241004f848046,
  0x2f685c001e08003df045d50801e080157f01fb0c800208001cdae9c50807697086c005a08016a903d8f0803608035d5001b2480080801e0b01219c8084406c9c001ecc01d0001c020148003e0800e5700278c80100de18c00202587e40094caa55c014a0802e3305688080360a114c900000c832020d704006c1eafdc01364e561003000800a993ffff0806e03d30c00a001aebc007e08003c7080064d004069001a0841d91000064809408011630fa6ec802008006ad26df7c80340805209006e34804201ed5000b6048ddc0040080049301ee7c8006512958002608008ef01dc9c80ea080fb2d0002c8802802083800140828d51000520801208011a5000e7480040a8e7bb00000c808c080b82b00317c812a081ddd70001f880800800d010048f880340802069004da0806e08111170027dc80c608bbfcd0000288072ce5dfc0012172bd004ba080065b07fe6c80660804d050026108006,
  0x82657b00021c803210de70001e9a603c002208098bf002a908038080011900e4208036080f87b0001fc817a062b4000ee0380f4002a081572d00075080260844cc007015f4d4006003185400c20802add000ca080e2051534004808264a9000a8c830c0800449006c0c823c2e3b5c0012080038f900f38804608a9aad0000b4801808000ad080019119f04500140f538c00a037f1c4001a0812341000140801615b8740008080003d04f3948016080009706eaa8805c083f18b0000e08018080094d4253f0806604234c018a01a190019a080c7c100073c804608067e50008d0801a56c50c003608030a3004a50803a0806cf5000414805a081be80026080429700042480f40801147000edc8194080102b02effc82c20920001000018820605b6cc00281b1644002608001a301c480804010000590ee800800e08011050072ac800c026da4009073424c002808096d3000aa48018,
  0x80050918a81c80040804fdb00660c803073b3e40032088870001209acb69000014803a020688002401b270008c08002b358d188803c23f7e0008808004b11d9bb0805008007cd001f9080caa9037406660824877000c3080a23c810c0002080202907608880300800e210f1df880060888d4007209be395000008801e0350a4000c415f04006a0802f450004b0803216f42c007008022b703629480260804dc90251c08030080064900d4e0800c080179f0cd0288004a5f2400006d5f264003c041eec002c0c33c400422658e00070080056506b28080f670ed2c02a808082fd00866c800a083afe700009080020803fdd00e6b4802208005770091f8803815f158057a513234007a08013d9000d30801c140b0800209ff658002e04194c00e607c5b00016065cc4004203f9c0000c080cfd1000f7880021d67ac0058,
  0x80011901f580802e0e37fc0002080150b017f20802a07534c002a0800c9504f898801c17e140007e2c3484003816a90c00e40802d430b9bb4851a08000590331c880ec01fc00004c0801d63104e38803e02aa84001008009350b37fc8014a6df3c005408001a330798481ec08009a3016e6480041572e4000e080059f045a00803a080b54b002454804e832f50002a0543e4002a0800e9502cb088012047d240036080f3d1000498801a0312a40082080006502e680801e0856cad00030c806e08056b1018bc88066080019138d9dc8088080004905207480020801a930386a88016080210d006e04816a043228014a019ffc032808006d31df9dc808a08018b91ae050801e23c79c0012049290005a082f35d00018c802c080091d5993bc8076080759700b29880fe0801813017efc801c08003a100b67c802402490c003610000d33f63f080fc055c680170080d957001318804e,
  0x80aceb009eb4886a08006a334edc08060407480008408184fd0004888018141718002e0803d3f003c3c801ec1dc70000808067df000fe0800408000c502bf6880020806f3d001b5c800a894780005a44db4c00120802203004ed8803c080260b059550802a080029340e2ac803c0b316c003607426800420a448c700000c80120854b35000030807e1b6a14001e094b18005008000530e1e68800c26f3e0000c0991a80034949920006c080072700c4f8801a0810a4b0002848022394fb000420800b8d03b4e482b809b01c021c08001d300c69c804e0c1248001e08021c700150c8330082cf7d00009c803e0800a6103917080480800071321e20800608016f702bd84800c080e00500265c801e02fbc000162a804c00260785c8002a0bd3a400240800cfb882fdc80400801a230077f48128177ea4002a0801ee309af8880460801de10191f480129ca5d8002c,
  0x86c68c00b8082d2a10006e4802a0800a8500483080140800577007c88804008013f913aa1880a808050530198d880381a58b800b408001010d5a60804008038cf0022e0801208014592cb4c4801408000ef012e4480480804c99009d3c80060801357019c88805e14a45c003c08004e131a6f4805a0821bb30001b080600264f0000c0841615000438800ecf871400b802b9ec0042080120d001b78800e080061f490eec81060af14001da0a14c6900000c81b27322c8026408000a304b32080b812405000240800427021318801430ca000082083319300021c80e403e1b400020f1810001e080041b00c8b4800a0800233223620802a08001af0601148008080227312a624803a080370100b058800608034ff01713c80c2021998001e2e21dc006008356db00004480220837c9d0004c880a2029e14006816edfc000a362730004a080df5b002d04803c08001eb04c3cc80400358bc0038,
  0xc0d7b000ac262b48000e0801a2d03c7c480a208fea8002a08007d301164481ea1a7ff000245a0d08001808048cd0015a880300800bc300c738800c01f200005a080035b026cc4807a0805c390006f884420800bcb00ab3c82720803f3d00325080829728f4006e08002870800493009971001e0aae9c009608023d50007a8806c889c900034081dd5f00007880780800653002aa8803058210800060800e350836ac80241dc8ec004ea22c5800fc658a10002c081df81000098801806a04800640802b27021f60806e0e9f6c004808046df007d3c805208e2bbb00003080020402440010080102500495c80aa081025900020880464f950c00446f484c000c0800053058c3c8012081de850006088046af5e34024e0afb2004d4687b98004601af1c0006b0112000780800bfb0103b080021fbc64002e08000ad66117080cc0804dfb00f9188002,
  0xf53d0000c0ee21800787a8908009c82ce9000620f445400a00817c5d0017dc81400802d610068fc810008031f70135fc80da022708043627441c00129c1f38006e39e5dc00184ec05c00840800c770aa63c8120631dbc00820a8630002008166af000e90804c080ac9d00c468800208002b3080069d007c9540108ddcec00726ed2d0003e54e18c0004591c3c00ae08013c3089310802008004bd00abb080040800d3d003bb8801e0808e75000f0c8090082537b00006c800c339f0c001ab9d700007c0802dc500fdf8801a08007bb00b4148036088d541000068801ea6f5440046080015d0e0ca0804e080ea8900264c80a208002590135c0812c1a93b8060e5d65fc00360803b21003560805a080658d0114ec800c080005302ca74801608155b1000b8880060bd68400140482b40006aa169800644355a0000608019a90066e48002,
  0x4389d80002080005908001671c5e3d0294582bd400ba08004eb01824880600807ebb0007b880f0080968f003e98800a68c5ec005a023e20005408021950912d88308081fac5000ad880100802add00bb08800e09f5a40018064e1c00460802fc301c3b08014055dd8003408000c7080062b02b3e100c202249c004609c4b000421fe30c00300800517c77ab4800c05ee840054080e7dd0001148006085f4410001e0803c67ac28000e949154002226dc78006676488c0230080a3f1000ba48108c2654c001c022ecc005a0e2da0000c08013d5115fc881040803f3705c9c080f61a0a2c012c019fb402880800d8700220c80520800059052a58803003a758004209bc04008a08015f7029eb0803e0805f770065148012080cf190006b0801c0803a3100ca08803c0807d8f009d80801e0800e1d4b297c8008c8482c006a0c28e000a40ac9480004,
  0x8028bd0a605080ba4c5fcc003c08c064003225b020000a3bc2d4007a021a2800dc08000bf05b6e080c80840cf3000490801208043af0003d4808a0800a6709e19881420806317005604821208001334143d0805449650800100807a69000258802a0803aa9007b6c80201ebaec0004080017b3a5bf4806e1758d00064089fd97000018801a080354100178c826a0c7d60005808008bfccafb080480800a31009120803808423fd0001d0802e081136b0049bc801a08001cd0800283051c21001c0850c930000a880aec1ec3c0182517a08022808018d717e50880580800cfb05f748804808002390800397028c09003021fb58003e4e5d2c03243df3dc002e0824493000078805c56b180007005a120016209c21a300000c801a0b7ad8002823a7c8001802f628002008525f500011880040abf60006e080dcdf00076480c40920f4009e049dc000280802309000f908084,
  0x366c800a8673118008208002830382bc80025ff23000281e67200014080101f017d6880820b3ed400140968b11000014803a08001a500e0b8802a080044300704480860802975001ee8801e080275f0007c481143e4bbc008e08f9e801340807781000410829e0802c0906615c81d408028df02a00c80020801fe7001568800a04502400480804333025aac800c086c8cf00005480140a82e4002e17c7a800202486080012080027701b0448018080006d06875c808873bd7400300800b7b004974803608055ed000888801a08001850303ac802e5f7c1803a81e63d801921a19fc003e0806d0d001aa8803634a9e40018080438b0006ec80be08000c502772080980e86900072023e64005a0c8318003c0801bef1cc16080040813823000a38801408001eb080023301193100ca080025903138c81160800e4b0581308084082a34d000158807c0e679000381679000028,
  0x81d9dd0001148060051c2400540800a31c08a84802407800c00082a384400ee08000a3077cb8804e20999400386b6ce4003601be80052208007db02daac8190083e8bb00009c80081a032400fa0800119169d88805014f48800040354900018082beb90002408020425900001805bb1000400800d2b002bb0808602adac00340800fef1701cc8006959d900162080102b00fc24800608057af007800800c119058007a080008b080028d09aa8500240816b95000604800a08007ed0091c880148c51900052080040902928c803c34f3740014081d34005a01a1b8012a08001510a385481da29505004c409b3c80012072634006426504400080800241028ec48004083738d0003248038ac63540046080193100f2588068080057710e0e880600800029c56ae880649a5e700012080cf890001d480321b42c8003c0241700084,
  0x2132ac002a0900f00008080076d00e380802a08004270716a4800a3cc7c8001e2ac00c0048026004003c0a455c00380bd22c001608003050064f8800203a8940240080ac090085348078080ac61001d9c801c787d04006608003132c9ac08002037b5c00520627a8004408011e715c97081780825865000060810a557bb403ac02724c007258e57000480800b93007440800208041cb02945c80484bce3c000a08026270d31e88074080f175006130800a0851d0d00030c8020080273706e8cc806608006fd03355080d80810e53003f20816072cf60016e08002c54a40e4808408352510000b4800e08f8cbf000020801e0f0afc005a0826f810007108018513f8000407f740000f00800ad9911be081e208254b10000f4804208009250746a880307248f8001608000a708001a50304bd006c02a5ac001402176c000c080092f10e88480480f137c0088,
  0x801a931e6234808008a724016e0b4730900000881c60874a7100011480ce080042701a6008012b985440024080136d00d3e4802208006f108008cb0024f100560fa024007c109d6400061bab60006e08249d30005cc8066080021d325d988040060618001a1c6a9c001e0f02080172180000d156d8c815e080b70d000d4880720802e3f006844800a028650007e0800e0906e85c81bc2696f4001e3d22400126c1b14401f8157a6400ec083416f000554807e08001b106af7080820810b8b003b7c802601e62000600871059000020800408740470000a88020080421f0026788018080063d009b18806006e3d8007608113890011f4817c0801b4708371c80580318e40020a42634001c080016f035d54800e543640006008001d305258080660800df3002c5c82d6080011b080014b02a7a9002208013d50020c4801208069c5004920806808000c13a77108064142b180182069c1c0190,
  0x96ed800520800ed50096fc80bc0801d5300521c80ca5bacb801ce08003130a10ac807e0800c5b01e690810e08024a10346d480e6081afe300066880464b4164001e080118d0da34080260802911000fbc8046080033703d368803c02289000060830d1f00006c80380809b6f000d348078080474b000c9482a60898bb50000e88054088ba9f0000b08042080227f004b1c801e182fb0005a08406a300052c80c416a244005008000f107193c801c0809917001cec8078083091d0000fc80982086ac005a1da608014a08006230bdcd48144d1de6c002208060bf001de880600813dbf001758803808037a90088e8800a39ecf400608e911c000e06161800640802fed06396080420800425091adc80020800139080013d07ccd9002e0803277001494800c432b6400500840a7d00017c80e80800f0d0dbb9482044e084c001a07ba28004c0800481034620805c02c338002e08013f30019d4802408187d9001a648240,
  0x7816dc009c080c81100017c80b4254c5c00be04e138008a080099b01cb6c8042080411502793080780802f4d034ec080060fad34000e0800e9b023a38802e4896e4001e180d80001408da365000028800a071e44026408021fb06f264808c111d64000a0808d0b00939080781f94a000202f4160001e0842d6d0000a4802e080307d0026e880180243480014080481300c250804601d4cc022408005292a0d34802408085e10097b484ba077d60010408039b30008f8800c0800b5d002f8080540800f070019a8801001e25800180800049032ce880142c3720008abbf30c002808001010242dc805608035bd002ed0800c0801db7125f48801c080031d080064100b101003292edcc00ac1544c400140800f5b0090c480a2080016f5f4ae88058080026954bc588018089688001e081152500015c801a080bdd1000758801e0800e17005bf4801e077a100070034bf000bc,
  0x5a408001e080049d08005cb0080f500201fcb8c001e08d3500004080080500aa8880140800257025040802813e33000181290c000500800065030c20802e207b7c00180824a3300017480320885ad1000070809c055ec800e808c2f802c408009770148e0803e080975b00286480341931ac011008002510185d480780c49af100000480a01f5ec404560816a2d00024080087b0470003c0800115052dd8803008005b335d47880ca080003d039c6c801e08001b104bd68806c084586f0000f0801e080061f0092f4800802d16c002408031a901afec80120803857042a48807808389c50003f8802e1d4864000208000c1051c988022dab314005601a60800300329f80318169b58012408057a1024f6080080802cb70009b0801c0800e3b004b488084082842f000a50802c0862677000058801c08510190003008044063218000a080010d037dac80083b47ac005408031ff078fd48264,
  0xa83c0004a080010f07a17c801e080148d009bb0801008012fd002d90802444194800140209e00012080b1bf0001848064049eb4001e3424c8001840ec18007e09f1f5100000c80240800757035544801a08001c908001e7009a1100ee08100c3003ef480482ffd3c0104081e6e3000d84846002d7bc0284081684d0004ac805a083b1950004a08028080e3ff0007508026085f3e700002c80240738f4000a080179f008b68810403c76000a23d9e4c003a0fe598003c101eb000740800821c732c8804c08002e300d110803c082db570002588080505318002e0a58c40008023da4004c0801391000e348042286830000808015d7151be08028030990003008069490040b0805a08002b3026a0c8026589ab002e00808231000990834e08016a9005ab4801e185088005073b8d8004802198801740801f8501ac8081ae0800e6b001a1c810a080fe030014f08034,
  0x8a365700008c80180c2a5c001c2473d4008c08024f7057dc4801c2c54ac00800ad9a400044b3b94003804ddc400242f611400463b9c5800540883125000030805608018f509eb3483ba08058a300a330801008188c3000f9080120811f7500017480440801979000eec804056274c001a080057710829083e869d5c001700628a00042214c340004080103f015d2c800c08006850337d4800e4a15600030080015d0239c0809c080675b0075c880c408015c105b500805608001a38d62ec803a0202e0000e0801837013d54800a1d3430001e1bb5bc000c0828dad000174800e2a8440000c02c7b8005a021c8c00520800c410131d08116089abc02160802f5707f8b881b408029c303129080e00dd47002b0071670016aa990c4002408130270000dc800a08023ef000b40806e5a869c00be080016107a8c8800e3d99dc0046,
  0x802d7100ab64801e080006b021238803c0ace20005e4be874001e26281800304c1508002008033a307c198806408010e7037d40801a06af64002a0eec78003a080018536570c80a40802eeb009ecc8006cbbaf0000a08003d70100ec8068080113917b84c806007649c04ce38c6900136080263f0011ac80f60d6578003c100002b99f9608038080178d00c3508066265c94024c0b917c0052048138003e049574000408010f10076748038080038b00fbe48058041cac001e080025902f7a8803c0fd2300008042e00001808081b3000850800aa5c69c002c0de59c0070080008308000c104b0b5003e0802e2d00dd788016080090705ef2c8012081374b00268880f808032f9001c48801c0801c4f013e9082b20a329c00f208000830bc18880fa021f84033c06728400d8080f78100096c80080472dc0006033b90006001af3000ba,
  0x800655213258800835c1c800120500b4003035e5040004080011b08001c1057b65001e0364500026080059f0038a4807208002dd00b60080fa080f5b700051c806208000610bbe2880c60801f4900071c811808004190077c480200c593c04c21d3f0800225375940014080df3d001bf4801e78dd20007e021dcc00220802ff9015f6080120800b995556e48002080005308001cd0376d90018a36c58002208002e702112c80261106980004517830006c082b40f00088880020930dc000408005093101ac803e2da4b002ee080954b0002448034080184900d13480c608000c535b7408018080015b016650801808013671505a0801430bc48000a080303b00060c800609e234d000018802408150f10004b0801e0821f4001e08003730b1dc880623c8d440016080153d0146b88026080075503953c804c080031d00bd848080081ab8d0015c482aa08000a70f2b50818c08004bd01fc98805401d730000e,
  0x2413d4000c08072cb0005dc8032080997d000190803a0b1edc0006029bb000360804771002e8c800208004cd029860803608008f50dfd6c804c080951700bf04800c054f6c007e081e7e10001f8809831e2780004a51c50001a0b8f24005420cfe4002852e2c4003c074904004a022aa8002e90768c001407f84c022208085a5002170803a080004f08002d70b9c050006080157d002130801408032c901ad588058028698003008056ad005d48802a0806539006e1c80240804729007eb48014082578f000f2c8016080009d080032b032f2901a408006530c44a084d00803ed7013f40801609070c9000054803070431c003208002413891b0801c92bf0800140803df302567080402de190001201c02c0032191c08004e080112d00a8348070080046300b91c80140843bc005a08010691dce9080160ddf1c002c080119b170fbc80d665922001c808013570342908024,
  0xa46be0005408d378001225476c000209a505b0000108006080151102a274804e082bebf00099880340800b1100b040804a0d0dfc0006080cdf10080208036080674500cd9c80101960a4002c0800ed1031e8c806c01df0c0034080298f017004805031cc54007c084a7d7000054800e0258e800fa082455d00006c816a0800e6b003f80813e08001af05eb5c8084080fcc50044bc809a0801ec10071288174081d4b90001e08248334c9000dc125028000e0800f43001e04800640c2500036081068d0002d480ac081a9a7001c5c80780be35c006208035b7043478801808097b7006da880102ab628000c0838b0002a1165bc00300805149000a14803608008ef04455080144bd5c8006008002e74724a8801c7bbc70000c08003fd01c458800c07a8e0015e0806a7b0009bc82765693f805f80262c800260e9ce400160800cb5077790801208001eb010fbc80f0,
  0x80125f015948800e0800d0300514c805a17f8a8003a08353930003fc805a0800043080013d03a201019a23251c00d608004ff16a2e0818e28332400280804a8f036a5c80501c3a74004208038cf002a5084b039c5f000040336d8000c0801ab901dc70805605675c003c02fe7c003654d18000640800a93027f78804253127c004806764400621557200016080322900c6248032a533700046098546700000c80240818c40006133b90001a02ce3400303128d4010008009771ead048006080011b036c9080360e23bc004e0801e1302c478801e08f021b00005480bc080b3c50001f48034113634002601a360003a029b1400aa08016bd006218809c0800ed5001de0805406d5f80412080658d000a8c803043631403d4158ad4002407469c003c080ba2900112c809a0aed98000c080030500ac80801e08003770de9cc80d2,
  0x8038c900723c803c080061f00612c809208002a5040348807808003f500387880400595f800fc0826cef000d20800e0800ac12a393480d077832c020a0866d000082a0a40010008005818700c08014067258006085bb680010080083306673880143a57f000281485c0003242e2e40096368ad000c006d250034008009230db6908042511b84001403e3b4001e08121b10010b8800a08002f50068c48050080003b04bcbc80309bc7a401c612613800080800241016aa880b201b5640006080007108000b5029d1901dc08001a300e6508180080586d004c30801c3db528008a080004942417c800e0826c33000068800a0c47dc0026026ff80028c23b6800ec080142f022c0083a80801ac900281080040800a57141078802c0822d6b000d30805201fee400c620f460006cac5918002061e4b80024090d2bb00004080340803ad5022c688030,
  0x39ad80010080763f0010c880561b7c3c00ba01f928009608006170b002c80040ae93c001208001b702b500807e08013df00c1ec832c0809e2d00238c8232080689901972880da08000ad115f6c80660716f8003c0805d470004308042081cb730001dc805252573800862c3fcc001208006f748cfb880760801b5511b584802a08003fb00c5b88048080019102a8e880060800dcd007a1c805c05487400607fde5400364ac46800880800035080013d058f390032080c29f002104801008023270038ac8050085065300005c80a6081da230003488018051b88001460e7a0062a080427d00212c81de080470500069080480800053080006d0cfcc1007e01db440002462940007c02c328005408013931b0ea0800ea6b5d400160535f80026080277309442c8028160fd4001a08000fb080062f01ad99000c08087a9000230801829a1c0003aaa4c6c00621e03e801e4021b40028e,
  0x135840004a085628b0000348010080d73f002394805c08004b1040ccc8016050d1800500801a7d00b828800a059bd400140a3ccc004615cb4000381520500048100001d080009538dc4103b8080017b014850824c08010790414d8812e0800ed50235cc806c08568f700006480040a728c002c871d54001e080b875002fd88028080010d0117a880a41d82700058d27da00008080018508f63080180968707000020807e0802cb7000b3c805e0801e71003f78802408a1d85000060816e047db400e409cf3c00080277cc009608011631083808300311d8002700801aab017fe0804618aee400320f6d70000ad1e71c001a091a59500003880040801fd303ff60800c74f868006c1e849000300800557005af080680294400004080052f02d91880ae08009490945b4807e080023b020820805004c940000c33cfe800220800e3b1353b4802408004452888f48002,
  0x1c2070001e0821475000cd4800a976e000060083670f0000c0800ec774340028080c0310019a4818808006df02fe3c83e8021abc005001c9cc003008028bb02e49c8006080785300b6d8800401abe0004208303400060813195000330804408001d3460f88800a0800355005cac808c0800e750015dc81420582a80230080abaf0012c88024043030005209adc40074080bb4f002fec8034ad5ee4003220505800580f0798000289bd54002a02d29000284089c000127705ec015c974124000c08001f70c7a4c800e0f887000106d2810000202b67c0010095d540020bb38d400160800175080034702e801010a88c8c401425c21280356080e9950001c480d80801c8d064d0c80d6080ede30002a0815e0808a5b0029e4809a06f5100048080280d046320816a0809985008bac808208006470410588002080222b1028248022,
  0x80277f004b04800c0822e310008ec807806da5c0504083672b000134834e01c1c8004c080001d0ca260800c100ae8001eba5d840012082bdd7000618804e9568a400060802c570006c080240800cf101f8d880080801d1b00092880360803ab705935c808a08005f313aee8801c081345d000930800c27dc38001e08000df080085d013fed00620801a9300d238802a05c51c001c08010af003d5c8006182e80001a0800b5d00b414808e080337f00597080d817e38000720806e0300a704801488130c0076081a23f0001688014080909d000be0800c08001c100c0c880a6081a73b0000fc802a019a28050008001cf01619880702e9518006631e8ac00b00853cf90000dc8048a7550400580781a4004a01a19800e20b66340002080010f08002bd029f01002808032ad06495080024b6c740172080149f00721880060801f990026ac80480801fe7002f64805c408ff40006139f48000c,
  0x1ed34001812342400220801bf716c410802a4518fc00300806c91000da4801a08002f900e10880d8080007f01ec088064080335b0667b080c0080016f034410801a25df5c00b406481c00540545e400820805e3100f22880803c8cc802aa0810409004674854808003fd00b444801208003d7012b00806c04742800409a8f48003001bb2800080829297000118805845f108002a08002690265d48044084240700004c80240803dcf00b584805a08000b365dad0801c27f0780008098674b000028800408007f7020fa0806e1998340012102aa000100800239009b40803e01f5f4003a01de50000615432c001408005db4be9bc801e0800edb004be08036080298f0015348034080ca7300099c809e080051508aad080102d8910001e0808293010cbc8014080083300244c807e17e2b000be08003d19e56ec803008322c005a08018070a164080027f59f4000c,
  0x8001fd00920080064ff274001c080a3c700d8fc802a0800527002b6880120800f0700284480620802c0f006b808028080085f043530800c0d4868000c039c00000608024bb00a2e480501ba7ec000403a6a4005a124db8002410000135bbd50804a319ab400820880dc10000a8801a08006fd004b8c801e12b7b800723c2834003a03c8d0003e08000df0b0534800404bdbc001e08004a30372f080723212f4001e1e7c5000da080009506c8548046080594b000690800c08005950b1f48807808083ed008e98806008100a3000df88344080061f003b80840008154d9000180803808010030126d080421c83c400640b66ac00360803ebd00148880c221afdc00100e4d5c009e08e8b17000068804608000490a05e480020819bb9000808802808341870005b8800e08b5940078080d7210001fc8066aa62c000360802351000d54805804e6fc0042080114700e760803e,
  0x802527007088801208209c3000b5481420800f53000f6086a208308f50000b480720800a1f1b0a388008080ede5002168800a4ecaa4006e01a908003c08003cb013180800c080cd57000298803a2daf4400062d8aa8001808409b70001c8803c800640005c0885a23000098808808145c90003488062134c5c004808767c002a09dd04700001080b20800047084ef48008081d13b00022c807c0ea30c0050097e5b900001c80060800065080007104bab900040801d5301f350801e0800bdd31b0848006d4eae80056150dfc00d0021654001a12c1e8011411f5c004742fa7b80030080276b0021c880dc69bac00168092d139000030809c0801d990a4d18814008020270040a8801808004e1082bc88016088674001408c520300007480220d43100006069cfc003c17ea7c011408412db000474802a280ef0000617efd400022f936000161842cc001a,
  0x16b3f8003c0800419017600805a08146a500179c8058048c8401400801a3f0055e481420800223012768804e08210c700089483b4a2e61c014a080046902fd0081a4080c99d0043088126080022d0960fc800e080281f04523080100f41d0004a080290300496c8066065270000c081a30f000598805a08371c50001ac8012080003d08000c1046d21003c0800a990c4dd88048080074b200a88800a0813cc000c68ed4c003849a9e400702904fc007a47d188000a05d27c000e66bff8021c08000fb06eb0084ec0800b1501d4c880d60801bd90405b4802408002bd07e6fc8006080b25b000ee880260d1bf40006080677900545080aed9bacc004c1679c4001e59a720001a05b85c000a0800107378858806c2c7480003e0807f1300091c802e080014b45d2d880cc080518f0028b08036926c7c00d4080010d080012501bdb5003c0e3a44003a032f7000060e55e4009e,
  0x27063c00b40904cd700003c8096239c40009801ebb001ae5a8d9c002608dbf80058228fd80024d2bbb000920363bc027608050c901d7e0803008015cd034280804c19d6b8001808001510ab91880380e2fe8000a082138500026480925699b00004c98a180068022a48002e0800fd900186c806e08001cd031000803a56f94c008c08003f595f7ac80e8328fbc027c0800ce5001464800c0809a57008c1c800c04100400680a75ac006409fea5d00000c80ec10000135c9eac813008002e30561cc82a2023018012a0800061080021d0c8eed001285c8300020175610001208010f100433c802a080011b080062b019079007c575c400036080033d1457ac8014080f85900091c802e08118fd002970810408018d7022dc8801808054610045c880600800b8d0a6528801c080015100ac20801e08005fb03d224800208061e1000ce080240800c25033f688016321654007a,
  0x24084001408284d70001c4804608000611c515080140800737d7a878802e3e8554003c768e7c0044029f6c004e3cce90002a04d0d400d008013ff017a0c80e608032f3001bd0804808008ad0cb6e08030081966100014080720801f7b0287a4807608000f1080042d02e171010a0801ec1179fa4818608004c7004370829e0807dfb00863480b6107638001808029210013b8802208004ff0255cc802a08002870139208134080139f07fe88816008005b30036d8800c326760001202fea400140800af305ad348016080c119007ed8805009d029900000880ac080001da0c470806c0802fa5071da8803c0800065246ba080600803dcf0038a0807a08004e100422c801c481a04016a08054fd0083e080ae100004f290b0c80a008009a318bb8c800803f33401aa0804ded02c0e082b808028130008b0827a724d94004808034f100300c80120882a8001a873364000608000bf018a88809617f9e40016082fb63000990804e,
  0x1d508004a0804973001a5c802a7b93a00004082823d0009788030085f4c70000d880ba08004250121bc804208035ef00414080180212100050041e30000410b8e8006c080b39b0002d081d0d2437002ec0921f9d000018805608024d703ba4480043eaccc00323e3600006408074b1000c48804e0823ccf000654806c08002ab0800469009ad5003803260c011808033a1056fdc801e26c26801fa1a7d04005e442f6800f008016452919d880560321a400120812dd5000248803c08004fd011090802808160730000c0801408001fd01e3c880e896f43800cc081adf5001ad08018562b0001740804ecd011148811c100006d222460807e080f0cb00071c80460716880044080020b1347d0801e080002914836c800a041b8000242912e8002c0800a93003460800a08003b90131f4805c0803d43038aa480ea5a68c002c208004cd0070bc8228080ded100023480840801979117d8c8090,
  0x805c4d00039c806c01980c001e210a20007808000ef080091d010591005a01e8ac00200801297002374801e10ccc0003008046c9000be080ae01f37c01000849af50000b4838c0804b25003acc85ac0800d6903839c800a080293f00c300802a080018d091b24802608021730226a080180801bef003190800a06623400080801b2301c67c804c08022bd0077dc804808002953dc2b480621f4c60002201e66c005a27ba4800141d7100004c0802ecd005058802408001e700c7e080bc15bcf8001c0800d2b0cfb7080141dfc6800640205800050080001112e260803a2cfb74011a08033a3009768807a07499c009c999f040052080101f02c178819a08003551ffc3480220800dbd0015f0802645277c001608010391761a882606b24a803b408002bd00bdb08016252f0c005a08002f9008c10801e08484c00e6081ebc90006388024080232f001d2080240800a8b08cdf88028,
  0x426ce8003058c3b800702d802800c2080f01f00067481aa5c9c60004e0800ae50b62f48012080004308003fd058161001c08133bd001cc8800c08005d52dfc3080122e509c003608005e7010b00802408511af000198803c08009711e96c080560801021063fac82d40800f073f15fc8072080080f0205388048222a98006c3b47200012d0a21400080892dc004c093fc6f00000c8042bcd9f0005a8767d4003c080486b00f65480da8c3450001025b4500014418f8800720800b1107ee54808408089b900035c810679bc300368080020908002d700cc21003c080139100ef78801008002f900e448802a0967e6f0000248008059c2c00040800b8d0042e4804a0897c990000388048080023900db38830c038ea002920803e630074c480140807d3900c05c80360590a8001208038cf000794800411e29c001edb6600001202e95c006608826ed000030801204128c003c,
  0x8002e300d64c80580a377eb00000c801807b05400124844a0003c08084050032288068ce7e4800584e331800200803c6b000868800408000c10a0f20801408002a100c9c8806a294d2c0006080398b05e3f880bcbfbde000b8168090032c0800d55004868806c54638000060505f40060031ec40030082344d00031c80460800b2905ebd88012080486d00279c80c6ca99f8003e8f5fac00460867f970000f080aa7c0f4c00d004a0ac01ce0804799006180800208095810001b4801208001f300e4e8801e090d6c0094acf76400f608011452dc408802c0821fb30000b08072080089b0a58b4826223bdb80236082e66300049480240718940012080555b000ef080528936c40006925680000c5ac978007a08021c10397f48114080e095005dd4802203f8580018080b5d5001fc88078058b4800b408001a5080035501398100d8080f6cb004710808c,
  0x800097b40f5480502967ac002e08099530078188006080ac610006b480785205b4001255c848007e0802dc5006dd4800e0804b0700c7a08006080759100028c8006469b08009c080504500497080780362e003780808af500dff0804676863c001e0258480050080355106dcd880280809299001c388042080aba700339c80d2080015d0cfa5080320600740166a4ce20003c081c289001c08803808029d7050ff8802808000e908003b9011599000208d7fc005e08000531ea9c8803008e054900004880141b7de0002e08028810b92a4800208012df031880804e047534001e0809f610024288054637d0000e40808aa3006fb8841808011ab0042488048a33ba8003608040df000594800e051830004c0bbe78004a041b840088080060715fd148060495cb400021f81d0003c0f99280016080026b040cd48014a3e254001208021a100620084081037500006,
  0x8043e100130c80600805ed9001aa4801e5146900028080d0ff000b4083540802513002ec8802614698c00124845c8003c08fa0cf000010802a080715d002fe4814a0af9d800486d7eb80048080263f00eb1882bc0ae4b001aa2417c400020802d4905f818802e0801223000ffc8032343948002e03b7e40018080634f006ce4802c08011ab14d284807e09d408002808001750800293030889001e3b46e4003e09dfd0004808010c101a56082a4080ec510003d8811a080269b0113dc80720c48c0007e0811d670001a4801408f408b00006480ae6685c0004e3c94b400be080006d095aa88062089c49700008c8186492de802c407af5000421e0eb400101c06ec001e05fcd00012085268700006c805408006c5010dac8012080011986f100800215655400600e047c00c0080166d00d44480400ac30a700000c837a04c898001c0802bcd000d50801e,
  0x8000c761ca2480640aafdc0062080f6970003d0807008006553fc2d080cc08079d90001f8802c023360000c0801d95005cf880182ae828003c0806fbb00a720803a3374c400ce081516300095080be08000b301ad548176971ab8002a08005930034c4800a02b4400014080022d08002810537990006081b5c300010481ba08014cb002358800c286f80002c54b2880070081ead3000708806217a83c00460801fe1001188801a01eb9c0054311fec01129902b8005c0800607007b40806408000fb08001073f82090032080031300ed74801e2ac7d801120800fe900d08c82be080028d2215c88246093e73300000c80080804b1301930c8048078cd4001e0a59b1f0000108078035260009408bd31300007880200800a391182b88024093071500001080520801ecb032b2c814a1ac1d800120800c5b0f276c80563e03f80028080033b04c6988012080013d3fbae48002080f25f000d30805810aa00007a,
  0x1d40c002608006cd008948809a080941300c18c80020237e000120235ac000a0800581013cf8803008016930032288030481de8002c4d857000340836bb1000108800e98cfb400a2080002f05b6a8804025e25800440800fd108198080125c79ac000a069ac8000872a528000c08178e70029e0800a080e8750065f484d6245c600018080120d0431308034080006770ed68815208112b70000f4808a0800277198d908154128bf800e008034910370e881261bfa3400040801e07000b4c80240a1b2c000608000c704bc008018080003b21baf08042080031d8d8f9480a404688c00ba08001510f797080184b6ee0000a0800869014d24803c0800175012474803e0801357002828823208000610800083b2602d020a080315d003ba081a089ba2000280a9dd0000c08000e90265f8801481643000344d98f80044080ae67004d2080b2080591b00074480ae080026b00e8208092,
  0x8016db1144648046080096b169f68808c060a90005e1668fc0168c90834012008067ab00d254830008000b305cf1c805a0db8d0003e02455c003c2be434001e0800305005c6080660800ad933cb2c803c08075fb005ef48024066ecc001e080010f2130b880540dc99000ae4d9e34004016cee40012080062f2cca9080020829a830000a4805a459568006a08024d901628482fa08017f50285f0804e03867c005612edf8006c08028030508f08066080161502099c800602da78001608004a901077c801a140be8003c08022871227e0808e08017b9032e74800e0802a8b0009f88030331a980016b10204000e080612d000340808408627a9000028806608035d5008f9c800a6aed6800140801f0d001ed0806608002831bac7c80ba082fbb7000190809a18321c0324092a3b500000c838a1d69a001be408364004e78d7a8002408007b5036c80802e,
  0x80158f00778c8036d2e110009a0802203000da4800c08050a100e61c8038080a111000424807001c8e4021891d74400340800c83003b4c8014030e4400280800241080079f0084e50044a66244001608003b902c1f0805477a9a8000e084420700004c800a168af800360800c95001c8c8030c52614028e081bae5000090805008085ff00b4708006082fa370000dc80180914fc002e08001f3860da88350080089b0021b882340802ac5001af0800a0808a5f000234804402d58c001808e6e4001c034e9c002a0268f800249dc830000e0e7e54004208064670005f0801c06fb8800660804e9101e0b48026084fe0004006b82000500800043080015d073481012a0803701018bdc818861ff64007008015c1053b2c800e0801537012320805a2b135c009c116bac002852815c00f608001fd00b658803642c0cc008a044c88001a4a56fc0048,
  0xc10c38004808004a3017ef8800e6460c4006435ef5c002c0736ac00240e3b9c007208e2645000040837208062a50003348046023eb000080810d89001b408016049b2400360800a99027648800833680801140800a3d00193080ea028484016e08003f5008cc0825218e95c00160806539000c90800655b48c005a7523d0003c023c5800de08088cf0001bc804e08001676bbf20801e03744c008a0266d0002c08859800700800449004e18804209c054001e08015c5001518804ecb400c002413416c00380805a9500071c8096d98d480046082aa6f0008ac80300210cc0002087a44700002880760fb1cc0072201b58001a090fac002a0800283006e50801c08059ed0047e880783b6e9800480800709018a38826608000b3143a44806a0800d3d0018d8801e0805b490004ec801208002d700a7e8800c0800e21007f8080c2,
  0x8035e70027b8804c08006d3090db08032080a1e30006d4803690082000de08008ef001bac816e0801393015e7883540802fab0058608312080269b00d5748018081456f0000f48006080116f002d40800a080010103fb7c800201fb08000a080019908006c5010d4d00120643b0002a0c9cfc00541a286c001203ed30006c0801a6b002b98800c5f5f20005620b094007c02412c01b6080166f0d9530802604058c000c080078b07cc54801c23b74c00240800dab01851c8012080259f04867880260804c610104148052080df37000978805a0800aed0064ec80260529b8039a0808a8500084c85100800dbd0268ec8014080033b0b625480340803599000ec480026a8110005208020ef00708c8044081141f000c8c8070080346300066c801a149650000a0e50ec000e149780001251dd5400c401d004003808019cf000ae4802408518a5000244805a395648003a8b7244001e,
  0x80006108002cf117c050252080881b000ac080ae648784000408009a30faa0480120804e2b0006188018080026b038f8880120801ce1000f9c801e080317f00b418806c080018561afd0801808013ed139aa08006080da9f000dd480020e7170006c0db9e8001c08005272caf00804806081000a2080016759010c8002169088007e4d3f8c0052080fe9300556881be02da6c00c008007c910c3048022080134f00c888807e1726a40014271e4c005411eab40028081c6c7000b1c804e08020ff034d10809e080005910da4c806608000fb080032b04c4a9018408003ad016f808012080169f00441c8014080bf0b000c4c83040d8054024208004fd203b58800c0dc870008208032290006cc806c06347400d80a602ed00000c81320d8ae0000e080503f018064802808019ed0009548026080082700e07880a825ae18012608023e300c6dc8012164848008808001bb0221888036a203e40024080d15d00048c800e,
  0x80015d0f573c803c0804bcb001254806003fdd4006e4224280004080548f0003608066081233700012c80120801093013c50803c2049180072080009d1c28f48066651a98008c0803fe90007908018084a7d9000080802e3b850c00680800925003e2c80048c50ec004e1c395000e0114f70002217124c003c08000ef08000fb02946d023608835910000b880fa0800a4900cfb480e096e05c01180806d7b0002f4804836737400200b1b740012080eadf0049708046afa064003e08008cb7cbba8823808011fb1b82f88278080356f00347880100803ec9042678807a08000a3080013708c0b5000a1496a0000808001bb08eb50805408001a3080033b00f539003408005170ae840803c272448009008002c5008dd880180856af70000a880840800f7f03c030815808002f9017140801e08082070006c4809001bac4003c3803e4003a0800af139a7888084080138707d250806e08033c10005e4816e0800c0b00177883ea,
  0x367e4007e701cf0003c08004bd007c88811a080bef90002548028080475d002c1c804e09a7b8002a08010b11b921c807e2168880056080327501a58481ea08002b329b998810a21974c01e42b791c00da0daca80012088f95900006481260800455a5b0f883ba1b1e4c0066080044305c87880304991d8001665fd9c003208068090038688016072bf4001e02871000607bbeb0001e08d14b300005480062f719800120800581053d3c8030618a8c000808055b7006d6c8040080927100048c800c01b2f400362c57d00036b79c0c00da08037a3000b90817a0dee8c01620800f31005228826408018df000b30813208007cd004b148282b1fd58003419cec0001a11c9840030a5db5c000402f0ac000602dee800541bd950000c08001cd1eea48803c6e81a000122d14340006080008b0800233027691005a,
  0x3be18006a080933d0098348026081cce50002488034127b00013202edc403e004335402820800623002758805401e0b000460800ab5531594800601c128000802ab08002e080ce65007524800608006411fd520804203e88c000c020ff400421fcb00000291cd3c003a0e4e88007a08100a300170c80180816fc900226c806c08097d90030f48066083d693000040801cd921f80006095251900000c802c0805411004a0c805a080013300ba708034150678001a8b2284000a080317300b040805c0a99b8004c7bbe50002c0a524a9000008808208003370046a480d40801f4900181480e208006ad503d1880320804625000c94821a0800455008cd0816401be38044a027dcc0010074484000c0800283289344808a0801231001968801869bf2800080800a573e04688016080a79500c534803819433c002e089d705000030802408027c10061f8800e,
  0x815fd90000c4800a0802543001278803208003f5015d6c800a0800a3d022350801e09a262d00000c80a80800d2b01269c806e08005cb79b5a880dc080016701e2d0813808072e3000a8081980801c81019410828e0804f09000c0c80e6239af80274081516d000180806e04322c002e0547f8009825cb28001c0801e8f0218a0800c08000e901add880201c611800520808bff0001d4803c0811299000234800e080059f238bd080520800359c11b8c801e0833d0f0000f080080870cbd0000e08048080006509e57080480803581004ac0800c04db78004208000530641a480460800b577737d880b6135064016e088a6b300007082d0080862f000250810e5866cc0048080754d0091dc80220e06400132080152500774c800208002930b793880340893d0000608004430b4b7c800c0aaba7700000c807e0803f8b000b10801a0be3f4018a0803b810004f880ae9ad70c00500801f9d002344801608026810017a0801a2bc5dc0012,
  0x800185080034700dd0500e0080038b2a6fbc8004929cdc0002080016700d408801e08002e7480b5c8058080552b00084c805c240ff400ca08059b30033f083722421b4015008002c504caf48260028f94005a08008a5024208800408021590cb970804e3f429c0020080595700757c809c044ac400ac080006108000e914eac500721e04800006081ad1900021c807a080007f08002a10aad81001c0272b800260851b400480801139014dd4805808033cb005de4801a08007615d62f88012080022d080055100c5ed000c08050c90031cc804008026c9093c54805008007f701549482222331e805d00800805013a788024080004908e70080461f742400780800ae7011a3c803c01bdd4001a469e28000a0804d95021654804a0513d000540801871003c98801208001df056a04800a080020902f2b080480800335011ac0802a06090c004e2552700092539fb4006608009ad002c608090083ec000101096e00002,
  0x8bf74003608049e703f5a080800216a0000c168f980010082694100034880120806c5b0005048036090b401000018804e336864001e0800223273a80803209f66fd000014800a0db49800180800779085c38801203b19c00420800df3581730805acef64c000682ba50017c5f8dc800f40800761ba21f080021cbf74001c27d704000e08001d3033f8880ac0800c950377a0809608002dd004d04805408007270040d4803208bdb1b0000388046080279502f64c80a411ce7c002a044a80006408112e5000a08819a081c3030000ac82ce03e028010e0801a0301adcc807e0910da1000030803e0802669019dd4808a0800eb91888c0808e0800a6700263480f20802cad00e840806008001750800251058581002a0801fff0014b4800a080374f05a708808c500000284bed0c08208027ef001b6c80260800a2181cbb0805208005930e5e84803e08016b5002ff0800a0805003005454808018b17c007c1ae11c00d8,
  0x800a8b001fa48012086ccc10001f880063770f4001405627c004c080c0f100056480ae081a11f00108080300838749000120802a09f93c00aa0806d5d00434880066a1fbc0034045ef4008c2463ec0060080cdf70037f4806a0804963046f688068080107300a80880e8083017f000078820ca92da000880800419022dd0802a0816a81001d348006085f7fb0001b08050b0ee7002f208085cd003774807e08000e901d9d081be08026f5001a9c808a15e120000a0cae84017a08011471a335880189d0278000e08001bb06cbe4803c63db14002a080035f026c00803cb5fb0800121102fc0004b9838c00380808951003d6480520801021020b98804402eb40000420a888000c08000a3080085f01dbe1001e03e4fc00da0a0b8e900001080e861fce001640800971008a9881020807efb000a04805409619c06060802c170030a08018082f74900011080360a1134001c,
  0x1b91800780802923008fe8803c0854d000c008008ef0061b0803008000a7a1ed7080980800679008ea080fa131784009e126d3000046402d800140801d95001ac080b8040e30002c0803ba7005458804e08036d1000adc800a087905b00016880146d592002460dd85404bc093fa401980cd9b4002e0800f07002130802a53b86c0008080377f0375d4800c08011fb0140148022080013d0141f080061d31fc001208001b1008b20804206926400120864cdb0000a8800608028f7016b6c800c2581a4000c08036530004a480121f15f8004e3a4784000208000c108001a50354f90054048c700024080015102c588808e080f01d00060c810a086338007c080072700cea081380800059450b708038080078b002300823a1f546402be08233290000d08010747d50002c9a8a18002e01e45c000608035bf03297080680800191077da0802808065a5000f3080a2,
  0x804121005d0c801e030b10003c08006852a2da8806202d5740306082bd0f0001e8814808000ef072b288036080092302075480240806887001cd48032055460008a6fe42c00a27c779801c2080042557fb8480ee84835800060827f71000144801a2346c8001270dd44001808000a31833ec8078080bd5f0065b48034080060d0eb0a480e408000bf08001a308e01501020800059080023902ed11002a08014b1007dc48024080079d13e324804202d5d0004a62156c00880800fd12a0054812c02fa24002608011a7001a48804208001fd00ff5c805a080188f00ae7081c83d820000d804d210002805a000002c0859bf300006880306e89d8007810ec98038a08055b1001cc4800c0814c1d00332c810c3fa5b4001e7cc728001e0802afb000a4480d80801a4d00ab6c8054080653f000324803c080024b0090b48014080a10f00308c802e0800eb101e2b8803c05e410005602402c0046,
  0x8177df0012f4800a08019450009a8803804e368000c08001f3cb15c0808439cf58006a1c023c003027f9cc0132039ea0006008001f7410be0803c045df800620a16d4000a0801c991c1670801a085051500002c806c01a7740006080321d0019a880640801efd0ed270801408023ef003f888352080180700bde484e803b5e4002e08003f51135c8802c0804369006b6080060807669003c64803a3fc72000200800a99002c60808a08385d90000c4805a083728b000328804602daec0006898d40007e21ef9400020800293045ac0800a08016ed0084fc80120800617553908800e28336c000a080011901eb28808040d1c8001608002835f87ac807e7d7f3000620802905006544802433b89c001c080033b086cc48042390e58000e640874003a0d8e28001e1a2df4008a08003d1060738805a081f5af0002ac805001c6ac002a080006509d3a0800a,
  0x800e87064a2880120801ec100725480ce0804483023338804602958c000835ccfc003c081b97d000e0c801c2bf49400081f5c14006403fd44000e096178007e029834003609cdc0007e04df24013068aa5c038075d07c00f008003e500725c802a0c7b50007c069498001405213001680800d0f0098c080ea0800119024934814408e8c9900001c8010080160f00276c80380802807007cb4800a080b107000cc080060800dcd07d2bc801e080062f008c288008100003d0803a88004081c0c3000120806c08005ab360678805a08007ed32a654800e080215f051938801c2dc000000c6f60d800360f23c4002a1c6038003c26c370060e01bcec0040080116348cec4807208cada7000030800e080077908008dd00267500663c6cf800880800f253af9f880480804a0f003fa880b40800871023f4080080bb5d0001608008db00b4cc800c626ba400c8,
  0xc5f2f8002a080d76b0012b48018080d32b0012e4805416010400500802605002a6480c008002c50081bc82b604e7e0003208040df000ca4801e085b22b00004080a218f5240012080554f0024c880428f3e0c000a080071f002c4080680385d000b408009ef134ff8808401978001cc0800259045b2881b204f864001c0763ec001e07461000202bfc30010c08001f301660880080b7098001663d014008a0803bc3002d78801e08004bd00675c801408bc153000014805e3742f800421d199c002a08046c9000db080020800af19339dc803a02a528000c08049df001260807408001f700d2c88022080052f008c04804a080015bb60b60800608003a11489f480f40844bed0001ec819a07cd7802141b6ed0008a0f57fc003808013af02073480a8080149f011c4481ae08000ad08001c904032102100800c2f019c8080145c66d80040ce79d800920803373029a7c8046,
  0x8022db016e10802408006d302c428800634fc4c004801a1c400a20801aff03bfa88100080144d000e88827808004090c48e88012083744d0000dc808e1393f800120e606400200810bbf004e4c801608008f9004e188026085b03d00007480ac29550c00620c932001f0030180023031802000460800445133f5c8038080771b000844804008000df080023b0417b5003cc50c04001a2eaf980010080021d12a188801e062d54001408000b50e5b64801608003a951da28802008007bb129ef880780804a2300dac8801855dd88034e08048ef0003a4811802343c00120503b800141a83700042096a0c0004080032909e5bc806c08068ff00030c8078080007f01c23c805c1210b402928d0ae002fa03eab4001208002810b9c58805a08009f7b26ac48002080041900d0d0804e08003fb082924801e080097701d308801c0800a61043ec0804a082603b0010ac800634d7200004,
  0x815a550000d0801608027c5028914807401b92c000425df1c000608000f18cda98803208012df3eec348004084036f0000e48038071c140040078e94002c08005c9253444800a61d160002a549b4c0012080108700328880540732c00066080059f0e2ca4804202e590000c080005907d7d880ba0370d4006608043c7001248800c08001e7177d80803e080059514de8c8208080199900327c82ee0201780024080006508003fb0e1ff100b6080ca9d00112c80e2031860007e083ed770000cc8158177e8400723756d00160528f30001a08017e103cc1c800c080833f00022c8030080300d06bfbc80fa0800b1b1774b0802c0802a97041828801808105a10015f880220ce6c40062080031300f6e080300801085011cc080820968c4004a08004c107cf1880940800013177000825a76cdec002808001af0f9954806608795f500015080d808000e50160808126080021d0293f4805408063050003b4806e,
  0x802f090007cc81320807f43002b588042080e339006af480220837bcd000060803201d6d405640800b9900a54c805804ce84001238dba00018080cb290039f0802428be28002c2097d00058080ca010037e080260800b9398bbc4822e080009501a308800a0800b15058c74800c080007f080028d0abedd00b4182cac002a08001a3aae6b0801e0b4f6c001208020fb007ad0803c73b6a8002a588444007e0e71680006080124123b65c80360fd1d0001418a74800b4ce5de0005e61acf400780805c510239dc800c19f3bc004aad3dc8002a08447e30000dc80460800fbb0045d880143311c0009420cc28000c080006d080031d111c01002ab03ff4000c144954004e02d55800960abfd6b00000c80b402858400bc0bb7ec0126630620029422f9b804140905dfd000010812c0802659000f58801008000b3477108802c08040310014808018,
  0xa500b400540215040030a4dd5c0056080042501a94880700800829004a8880121785240006291fd8002429f3100014080085f020fa880a2080a9a3001c7c801c0806d5d00fc6c80860800277009b20800a080051100381c8044080227f0019348024080637f00ac54804008016070c3aa480120818af9001338812c080004308000b536d80106240fc498001e0266f4003802f78c007008031db07245c804a080014b0170a8806a051504009e23f098007e9fb41c00360813633001ee0802402f7c8001805a99800360848d8500004c802a022748004e0c851c002a08055390178a880040800fa70058b0801a4c8c6400060811cbd000410803608013d506c4c48030c9314c00120580c0000c081a6050004a88012c1087c003a080064d0041d08056adc57c00bea68e88008c19b470000a080b5ff00027c801208002690800377008149008c05eb8000ba,
  0x800595982b30802a080000dc910448026462d9000460af554007a02bbb00040080300100bcd0800804c16000c408fc2ff00001881dc08339470002e08568080118100ea90812e1fd114003c080226701c44480340cefdc001e0dfe18001e0803b7b000594805a40dad8005c6618b0001c08004436adfb880920c9da1100000480fa09e6a0000210016c000a080100f03abd8806c0802c6904cd70800c19d4a8001414df7000280800025063420800e08007570ab7048006045ad8000a08013190019148080082580b0006c4802a080009701c75081060806e4500039c80800804a41003c14812008019b10ab40c81bc08082150094f483c00a9ebc00487848f4002808022310816cc805408145bd002ba4800c080037700470480120dd028002a0800a6302e20c80123d6bf0020008002a5182810800a080d82b0067d4808005546c0010080854b002eec804a0253580016,
  0x80059301b08c8010080062b021a74809e15f100001e08032b7017dbc802898805c017c0801d3905eebc802e0ecca000021c8cac003042ee0400400802e570050c4800c080dd870002c4802601d048000c08019a301b2c080101ce4e0009008005fb0028808042038acc004e080143313f6e0802a08000b344b524803c12ef1c00260800fd10cee58801066ee380056080254b00d7b4808a08230e90004a880c44c2060008015fbe000c608001a5080029300d44505d00803bf50083e4811e0802089000f48802608001390fcc4480286f5f4c002a0801faf06dc98802608008db4e63c4807001cc2c006208d6b8001c080075500a6e0801208036ad00375c80ba08001fd080043f01f9f9001208386410001d4800608005db019968802c0800fbb010ac0801608772c00080438f400422dd180006408008f571cd18801e08029a700231c801a4c08f80058080015d080051102a949001e0833340006,
  0x1e6b3000522222040042080031d0f574880480806a75001068800c21b58000c60801d7100120c80aa080ac1b00122083ea6f646c00160428a0007e362694022a08001fd00a07080720baab4002e0809995001230808005c2f001f208005e7cd6c0c801e080102b243650802804c4a0003c08005f30c4248805a08039230073148048040f440002080396b01e220800a3000003bdcec4803c08002f903b73c8062081538b002fb0801012e9100114092ef80332d7cd04001e0802e39000e4880889fa338000c4e8b80000e08ed2c00220801e1300132080ec0827d610000e88006080022d080028303bccd00640dfb9c001208003b900507080180802615084a2080ec0544580004044940003c080430f0218e8801e910bfc00440800fd904a4ac80180801231168c7c804614e66800d80801915009df8820a08090530025a485de080a18d008b5880300205b80006,
  0x50ee802e807e488000c08008c32dccb080220800fb503c9cc800613c4a0001808016b52eb7508044080043f0a6e8880a2082e2c001002961c005008134d700042480280803e7701fe3c802a0801d5d057f00809c6dda18001808000a7080029309b2390024080204d0047d0801a136cc4006c0801faf00ced4803408007d32bd574802608003d105d35080280800751012540808a0399cc00960802fdb00c30080b408012312cf53880120be74c0020080af2700017c80400de7bc0044080df9900028c815a08031ff00dab8805c0b0a4005f455f9a8010201fdd401928aa9700010a43670000819e280002a08027350027c4801601dd00000c080036d020bc8806004936800140807bb3000a008094087a5c30000a8801850c1780012080094d42e9c48054514764001a0bb9b800720804771000fa4800ad65450002c3723880016084ca290003fc806e,
  0x361ba800501d65b80024216e20004e08000d3080033d02b1d50052082b9810001e080b402c44800020bc17c000611e80800100a042800240801c33004ec0806e20d67c010ca5c36c00020800751314b88802a08014bd0e4b0c80781018cc0012059f60008202f9f4011605f11001266889e405c808035e70020dc80d204539000240efe3800c099ed78004a080c8290005d4801c0800a6701d0948042081d25d0003188002080003d03faac800c0640cc0012080030513efe8804e01c7fc004208014b1048fb8802e0d9134009008016af09c924805006470c00460879d53000150803c08001f708003d10088f9001a0773440028080f607000b7c80680800be9001d3c802e08002e7023c588054080035b8856c080080802947000a70801c082c66f000618802c080095f23282080242a16880028d317d800780802197000ca8804a2562bc0636,
  0x5fc9480036080262708c09c808401a39c00280428c4000e080152500f458801ea8b38c0024066634003002913400fa08001370239a080420800ed1010b84810228dbc8001a08030d70095148018080655701973c80c69a48b800540800be104a6c08024080cb350013888022080135d19ffa4800e6cd8e8003626239c00843e9d6400fa08019fd001b9080a808006532dd8608042080015139e4e480200c1f84006c080087134fbf48024086111d00022c809c0800f6702b304800c830354005a073178001208007eb02ad3c8066080472300ea68802a6e4184013e08001eb06f2a88076080011b4dc04c819e081097f000e708056080014b22e3a48046be8a9800080803b7b000b38804808010f10ce7e8806420000053182d080980847123000040804669d13402ea118de0032e58c29c0030080152b01386c804a019750000a080013d00dd94801809c43e900000c8042,
  0x80157f2922d080603d5290001805b460001017be0000e0926840002e09f036900000c801407eac4002a2ea9c800040800f67002820800808013eb0031f0803c080002908002f526c0f9000a8b959c0014080b2a9004acc8066080f9410029f0803634b25400480814b33000ba4809a0800593274620804a94194400ca0803c970215e881f4082520d00037080a008590ad0002d08014080015b00fc5880580828d800a408005bfb3d0b081aa0319e40048a472d40018a47104002203b92800980809e6f000988801c080004f68d450806808009071e5ea082da089ddad00008480084aef84005808645ef000174804203d008006008003e5270588803608eb3c002c08276170006948048082c07b00006480462501e80036091fa9700002481d40802267002bbc8312080d103003ab081080800da30048c0805c06ae58001e080115900d0e48028083f6fd000204801a95a7180018,
  0x82c3590000e8808e0802a8300b7e4800608017b90014a0813e444294001408003770109c4800608020e701cd30812695c29c0132689680039c27ff68024023db0800b4024ca0000a70e0e4003681ab6000020800977093184804e08088510010c0803408014d5031308801208012410616bc808c52297c004029f72400120800989047838805a08015c50014dc801201eae00002080048b0335cc800c08302fb0002148028081d8eb000bc48078d02c24003e08001e708002d702ca09000608020b100105480460806dc301bf308018194e80003608006ad6c72b480201d23c4001c080268f013a34804808073810005dc801808000c7c0f2f4801805f694005408000e5011c34802652a19800161e7bcc006c22fca4001208004c10704d082822144f4022e08038d7001cb081c40800377080064700980900ee0cfb94025e084e0b90001b0801e0ab7a40014080440b000ac4804e,
  0x27d6e0009e08005cb210b74804e035b780070080016f0137b8801e080061100cd8c802608048e5019ea08252089a34004c082b80b000c5480ba25da3000140308a8006a08006b966923482660800e750057888286080143b142134800c0800e9b002fdc80320828c610001a080b208202fd00012c80208457bc001208006d9013498801e080594d000e24801608025d900c690800c080184900d5188092080050b057b5c803a080008b49878080200ef74000520454bc004290ceb80006080e93b001e5480c80d8f8c0342080101f00c9e88082195f5400020809da9009830801855d540008208004558e4a9c807e2afe40017408014e715d00881927138d4003c082602d0008dc8204080454900639c8032080065b1f60d0802a080871700095c802e04da6000503b3980002a58bf4c00301b6604006a1fdc28005a082bec5000204801a08d3175000050807608042890136d4800e,
  0x80129700d5d88096082dd0d0001148006423e40001a080089f0079948012466628002a0800239018af4803a88d9a00066b337fc004a10bf4001360802a1d034fd4832a60c00002480801b5900977080a2bd33f4000608175d5001720804608bac40078080082902952c802a0cf4b0002608001bb05c4f48016035628003222a80c011e0805aa10002b8811a08e5aed00003c8104080d7db0002bc805808004270e8bb480020808351002558801608017ff16f1c4802602a17000463ebaac00200809f770006748042083a1990000808004080146b001458805601be8c007208013af001c8881f6083846500015c801a08000b508000e508b1c904e40bf1000074087fb800060feb7c003a2912b8005a18873c003e08001d3237cf8810c13179000505fcf90002808032a700f2a080840800b930162a880d2080694f0031448024546834004a080771d0191a8801c,
  0x801471004950802a2a1cbc006e08013930101e0804e23ff740094081e1f100012c803e041de00094026a48007204f62c001a08000e312aa208046239934002a080052901e2408048048c3000124523f40078083dfaf00006c80b4080062f0062dc80da08000bf183f80805a1621b40016019920004208004a900342c8098528adc001e08002931d06f0802a08115f900013480a808001df171b8c82a608285e50003408612084f80b000044802a0d4548001c08011fb45a2f0800c0801d0900466880301815d8000615e46c00180801fb507d55c8066110e500024469038007808001190de4688048080d8cd008358802008095810102f8801c297f9000120d80cc00260802c9301f8208042081561f0010e4802208005fb0a0b78806e477554002a03f2c800b2080f0790003e481820808f7100658080ba0e0d1c005254b298004468b5a00034,
  0x80539900108c81dc08011d1000d3480ae440f60013c02a9180008029b2800e20800d5500efdc804a154fc0011807b030001a168c5c00248d458c00040801949017ba4810ec80b50000608002e3398dfc800e01d918006402d1800030080260f0613e08032080074b0d5404806a04ee2800ba093474002c1b4b8c002835a32403741470ac011a08018b3001730801808005110339808066080014b218dc4800a080009d15f36080120801bc502730c8072027fa8002a01b00c0096080015d6bf6b8803003bdd800500848671000038801c0804bad000d208026080089b00221c82dc08017bf012b2481446384c400ea080bf4d0030808004069a6800660837987000114808a0478f8009608007d30550bc80067220a00060c04620001a06200c000a0f5d48005c15bba0034e082405b0000bc804c087d74004e,
  0x80136d25eeb880d8080023902dd38804208001a51969a4808008008830031fc81060806ff70006a880e408009ad1d50e0803e3e8274006c08002ef79b62c800c08014330013cc802e0806409002238803202dfdc00300801af3000c4c800c08022e1078adc804e0804ce703dca080063b83e400d608234b30001088060080161b028bd8802401da60003c35eff80078c9f3d800260803cf1005164812408001150db984806e0800b93001388800c200000740ec70c02a05e0e4003a0800a3d00361886680802077003d28800c080177b000f40806008013c3025300801e3cd0840082021840006e08008bd00346c800a054e7000302d1e900038080b2bd004000800a1211c400721073e8003e0807de9009704805a04f9e8001c08003290397e080b008006a1004fc080e40bbac8001c450240010e0802ba50005dc8018080033d52dc4c8030080e58b001d7c807e08005cb173868805c08090fd001ea080d6,
  0x47aa2c00201ff27c00460800445031110c0a808000a701c5c0803204aa4c0004a7d45c009e02fa8800b4080043f00a430806c080110500255880300802ec3001fe8802212570c003210327000341b67f800500801763265e38828008002dd007fc8803201a29400888b12bc001e081f4bd000078805a45a2cc00020807f6100056083b20cd77c001817ff1c008c027d84000a05b9e00032080024101b2548046080227f0be8f0803c08006b908008ef002cb900ec03a5e00114080206313ef8880ae1ce35c0048080403100fdac806c3b8ab40034400000379e1048002085fc2f00003880060805d190165ac807c2c3a5400240800dfd00465c80240968940006057be8000208001b100cdf4802a0835a4f00007080180b34e00034054588005a3ad07c00a215a500002408454b70000a883ba081780700149481320800013080007f3ccba101bc,
  0x800fb3001cd8804c080a74500078080980800d8d001c9080942db928006e080564b00224c819e5bc5b000100806c8f0004b0804a080136904758480b20800ab500481880080801d69013cb880521a68ec00260801693043be8802808004cf7f2768807231254c001208005cb00882080fc3c3f780500023068006a08002e701755c807808001c1080079d00ab5500363fde1800560804b6d00878c80280245f40018080170f00408c802408003c70236048072080060d9959a0801e3eae94000e0807a590094d8801802d608002e0805675000714816a084ebdb00020880661e5254015c11fe7c00280801c99004b3c803c103614009ebbea600016030f8400140277f4001c080015d05214c8020104474000c085239900002c801e01a240000a0800a210f7d048042080016f080059501e0d901e608006fb00cccc85ae08000950cef008028b6bcb0000e073e7c00160801837005e088006,
  0x81032100222c80120dc4e80006d8090c001e0805c33000bd0800e0800059080055708f385003a08000a30378c080800717400186081f547000074800c0826540022080b6a50005b88044080009d080035b0286d1000a4a4e6401222bb66800640e511000080726a0002805e0b000780826d530001e0801e1df5ec003e07b298001616953c00ae0800f2505d420800c080dfb70013388008080f2b1000358806a04e30c03f80800b8d1f645481f60808c7b001cf880bc04afb00096080065b04eb7480180804445000ca4801e0a165f30000088004361a70007208043a903867c806e084010001608067130011f480720810601000120808669fc1400b208044bf00c3f0801208001330270fc800c0800fd1559fec8036d70cb8001e080036d6251f4800e651650007208a34cf00002c814a080135702a8f880a09786d802f4080062f0a96b08060317df00134080013d9c4c288048,
  0x14ac90004a05596c00402d26c4004817dc3c00e67e8b60001e2883ac001219e7c0003c08000970c5ca8803a080028d0a9704801e080017500a938805c0f9ee000ac11ddf80144080024b079800814c0801ec50548f882ca11ee940324022c4c000a0800b6f41e728800c08000950475e0806808004a30133108018301ca0000a080029305e2e4804a0395d8001e0303ec00a0bd0ef4001e79da0000b40804307000af880802a52880004129450001207aa54014a02d13800145f77f0005245a224000608001390a5000800e08010a5002ca48076080144d043188801e0800fd300125480060800fa10468f08018023580004408013430093f8800a080007108001b708ea1d001206e7c000420800a9f02ec7480720828c8b000198800208002e300cd3c8040090d2c0170091768500002c842a5eff200098080132d006770809a,
  0x80092b77a18c800e080619d002ed0801e08000c504bea4803608015bb01a9088004080456102892080080660d0002a080881f003844803009b90050000148016041670004413ef9800300802b99003bf88018085f1b9000088803a080071f279cb486840eeeb4002a0800dd33e09b88020127a68001604911c0038080016703c424803408168890013bc803e028e2800b408002a50312a0803008002e70589c080dc04fa58001e08119a7000dbc8008cd0244003c028a1400180d178c003c0805219006544809003b87c000c029fcc001808c0fc003608005810aab288028520068001809dada5000018800c08e64fd000030801a081a123000154809008032cf000f0480242cfca400ee08014cb01549882a090a4e8002a08009d92738f480260f7eb80034080026b0c2310845808003a1080062f003f4100241818e8008a15bc6c000c08012230d2d8480467310400018,
  0x804b130114f08014082e64f0001d8802223c66400ae0b8c0800920803c1703160c80a2179080002a04895c000a080065b004788803c153a20002a08003f53611dc804e08cdeb9000030803008000bf648ed0804e39ad940006358308009201ca8400ee08d1be50000488240081d9800e6080a28300494c80cc16b70c031208136db00062080e20800061124c748048cb9dfc001e081c583000510803e1ab75c00be08d5dab00004880380616480012be7b04004208005cb037100801c0893c8b0000188030253758002a082bf4b0000e48002086578f000070807202135c00180825d6f0007b480280381b4006608000ef04d460804a08003b93c731c80c00b262400b2050268027cb8929004143a3f9802640800119080044500f7810032029aa4000c082aa9d00019480581158b4000c08007cf5b6f74801e080010f345f00806c0b7318001e,
  0x8008db00556081780adf7000120b253c000e0807d4d0132708078900f800010081c933000ae0800c080035f0172c8804408004ff0046c0806404ff08003608019150ffe1c805c791f2c005e08128e1000af8805609e03c03ba08038d5069248822c0800347132420801801b1b0003e08001c94ddf8c80280800f6b10feb4802c080049300cc14801c08010854389cc80240a271d100000c8060080680300663c80e001b944002208011e700b598801a080855d00349c803c0387ec000a3dc1b8004808018350013388012080066528bc6c805a3073e0001408140170000e88054039430001c180000b2b39c88036080062f8753f480aa666ed8009608004c7006b148004080ee0f0003cc80720826933000c00806ed51a3c00960814467000188830008009eb41ba6880b8ce5638002c4c00d00024027848009408007db19c8c0800c080110505adc883440514a000ae08172bb0000d4800a,
  0x7dd35406fc195d2c003608037a30128108078081e9bb000180803885a5300054942dd8000a05ad44006616a598006e3988dc006c08066890017e4802a855380001c062ec8003265909c004e08002570446d880c6082b0f1000a2480c00800ae5b1dd8480700801aff026e14800c0801cc90b201480062171b8000c0804bbb0007e08020217b200006168794001808032cb085aa482582ee3a401c8986da4022808a9f40046c7009800bc080022d08002e70090b10040086efe300003080aa081f2670003bc8004080075500f2ac800608005d12a2a78802c0baeb000340800427029388805a0801e4f03915c800e08001a3429428800a080f4db00156c8078130014003c080087100b76c801e080007108001610c3ae100600803b530041a0804808021d7003150800c0802c2305fda880120800577044bd48008080061f0f858480282a06fc003008000490432fcc042080035b0a06b081b8,
  0xa0944c031e0806c1900031880143649c0001e04528c003a08010b106ccf0808008011f50186d0801602d8ac001401cd2c000a080006d10000d3027fd900140801db7041500800a0800185177e4c806ea7ea900022080078d359f7c80c80db3d4004e08bb07300002080b403f208014202ab94006008000e508005d100fe4d000c02ed6400029b91680004080088300243080320932281000034855217af9802be08199d50022dc8006080585d0002c0805e08003b3015b4c800c08005ad002c0480062fdd200014080019902a008809461d610002a01e474004a08004fd1a108880361d927c0016080df99000ff0803605030400380800133080013d00c40501ec0eb4440028080251308a0cc802404f1340002080009d04114080220660cc0042b461f800200861b6d000068800a08a840f0000248060080090502600480060805cbd0002e880087a5e88000a08003ad0130148030,
  0x803c53003bac804a5c3588001e080588d0013348024080040f062af4803418252c000e080bdef006a30802402d2f8003c0811339000190802a01a23c00be08016d30beb00808c05211800f607426c00ba645188001e1d1f34004c026124000e0334a8004e086837700005c803c0800755112d8c805208000b51fd16081a0080201d00e1a083a05e5360003ea20814000407e894003008015f700b7e480260801fe7079e50802803eee00012081db610006e480363dcb3000f00802beb000930811408065ad0009188042063c24003c11616c00d22c5d88013e08914b9000024807a0800443102398808a080e9ef000214802a08bcddf00007080300801c45001970802425d608001808004a9012418801c0800065080009572e34100020c6247500000480306b4374000a0800ae7164a18800c08092cb001230800c080c019003be88038ce10580048539f3801ba,
  0x84392d000160804c425b680014080010d0156e0805e0c750c00300800dff0017ac8014082db3900017c805808157b70000cc800e0860037000250801cd2e538001e02c4fc006e216880000408b58f7000018801a09a91af000014803a08018c12457f0802408003df21832880d2081b08b0000fc8030086b9b10001148038080ed8b0003bc80a008003370b072480060800151080033b025bd900426a5d7400360800ed1353f88803c081103b00036080740800ddb2426d8803408058d30007b080a20812f710005f486fc080642101923c804202ded0002c0a1c1ff0000088034080cbb3000150801808012b310bf60800205001400464b3ed000027b314c0066089c0000780bce70000608001b1014a148016082728009c4bc96000180379500008020120001c080143b000c18801e794bbc00b0aa1f44007e080009702b9d0804808017b9012a00801274a70c00280801afb01d13c8030,
  0x80fd9900294c80560818bf30001108126848c8c00640810525002a54805422b2ac026008153e3002ef4805a0802cb300dfc0805a08015c500251c80ae08072e3010c1080306924d000d0080002508caf0801e38ab94000c080dab3000a2c80263f647003100800c41005d9080540800e57001758802a080008908001f70ead450002084ba5d0003d080840a1b780028080089b699d68802c08f3c71000040801876c330009c2361b801ea0fbab403e40817d11000dec80c22f39f8000ab30d9c002a0804bdf0004b08002081c05100047c801e0853d0001e256f94004c186b94001e080128f0090008032081f2df00031c802a09ff3800582e5eb80054180990000242ca1c001202f998000a080024b0365f4805a08005d5023d00803e3aa7ac0252031fa00034857c5805fc0c9f80006040cb40003c5e23b80004081e2a10000c08050,
  0x80893900406c80100360e4006014729401160800bcb0026e0804619dd0c00b6065c1802d608009550b8574823208007734330088014081247500053080060800a210c624480720800425006b00804808005b300a790818c02a0f8006408001010186f080120800061080019105273500ba08048ef006af8801a71131c001e9318b800720801bd9002b3c804628a6e80012080042d2d105c803e0e6be8004c08021b5093c60801e486174009e4fca98000614f3cc004204d9180070080005312ceb881d4081bc710002d08444023328002408007612aa380805408ae6cb000018801208039ef01dcf4801e0800fb30d3e78809869a318006c08002f500d7f080de03a49c002a848b60008208009fd0612fc80aa0cb70800c6080243d00728c8034390c84001a0800c9100f320803c08061f10002f880665543d40034417624004a08006a1009f20804c0800e2f0162788036,
  0x3cfe400320803b59000818802a8fef3c003043c96c021a0800bdd097e0080320804be500097480360803c01002950812654d3f400061ab52804e67c768401e62a0c40001c080074b010488800c08016e1004c50801e080006708001010af2850036080011b2006b88006080189d0048cc806c081183d00039c80300804c330012fc80301cb174002003118c003a083b91500039080540800059130f98806c08000bf0800107445111000263fdac0066550d60000adb366c00540799ec0072080060d0b4600803e0805d41001b34801c319554002008021c701dc8c805408029d5036224802218c7e0002a082b6db00015c80240837add0001a48002080080001c2bbdf8000c0d62f000c608005e703906c8032a3a840002a4b30bc002a16c228000a080071300696c80ea0818629000270803605b32c003c080008302c4e4801402cce4002e47c508000e,
  0xa41e64001a081300f00017080362a794c00280a5db0f00000c80660801051046d88829a09225c005c0800f670a8b2c84860d525000460800755071ebc802c08001a50a0edc8028080096b02355c807208595cd000108800204c34c005402107400ee519930001a670c04002a0802813002558800419f980009ea3016c002e08097f7007c08801e08b51c300009c80380936bc002e0804ac3007da0803e0801afb079724801e0802275004be880c40800c9d01bba08038080004f080088303db71008859a060036608001df022b3c8072081db0012c081b64f000228839c12b8e000360800455248cdc802a08000c11f5d208006206a0c0048a85b44003e8e6a0800426ac214000a080098500a050801808001c100bc4080740800fa712e648803a067434002cca0144001e08041cb0029f0800a03302400309286140002080ac4f003e98802a080092fd30094801c,
  0x8002093ef664802408006d9004ddc800ea0a990001e0809faf000d3c8084080003d080006d27596d001207ef28017a0800a39033d4c80ac08009f502bf2c801a080179f1c8d28809a08003135f05a4801a08003f14ee1e0827c47c788010825bed800de08004cf028424801c132bac002408010c9013e3c8026080f413000110800a588804008c08397b10000d4803c0800a818ba8348042814358003602e5ec01c27767380010318b580054021b70000c0800175009a08808a06ad1c00420813927000480800cca5828005a0802ff5003714808608007db0036c88028081a4dd0001c881860804a57008acc80060800e1d14ab408404038458011208492cb0001ec801267fa70006c08000611d37788074374b30000a24d9a4001a0801d2100a3488034238f80001e0803bd100d37480200806bef00897480060800449009cb8801e0804fdb01c8a480300800bc3004d2c803c909e140040,
  0x800859005118824808009c7002e8880063673c40028037cbc002c080013d00c07480420517c0000c1e02c800580853777000168807206a07400082abd4c002a0941c7d0000108082530724017c08821c0006069d48001ca2c5d0009608004c701ed4480b40800bdd8bece4836c01b48c03140800a9300c19480240800823087bec800a0800d0301a10080a40802db3001fe880640896fc500003080b60817cad000b14801e89f408000609d7203000014804611f2b0004e08003fb00a3ec80b008014b1119c5480461ec3a8001408001bb02380080120800191018064801c080107317f55c805a028f50004a08012712eac5481120ab7c80156080c473000f3c800802e114003406e5140002625eb00094080032901a1a8803e05bc6c00580800a6f0cc3e481bc08006fd00330c816e0800a7f16294881bc080008b0a21b0800803bda000067bb3240040,
  0x31ca401b208006230024b082560805d170002c4807810edec000808064c9002e7c800c0c6d849000004802a08005150ec6c88054080b8130008f0810801afc0029a08001918c06ec8106080147135bb0080720806fb50003548054080480b000cb4800e306b180012080031300c29c8070080572300c9b48008082364700008c80ca04df1000200803bad00061080107f1d900012022af400726621d800320c35440076d92d080068080099ba1fc188184100006d5881e0815c6c27a800c206f3f400b202ce8001563672cc01d0080035f00fdc481b008042d300ba2c800a0801f9d1188c0801e02cfc4004e0802225008478800208244f10000648040080025904917c801a0802cff0093d0802830af20002c080655700bc1880220a9b24001e231858003803b6f8003c080015d015920801c57eaa801740800e2705100080c80d15f0013e284eb40076,
  0xbeb6c00600aa21bb00000c8060080648500d71c811c264eb400cc0800e9b1bc314809c0800f1702e55c800a08013070348188014234640001e4110c400040337a4008408034c900f9cc800e084ff5d0000f8807e080163d004f3c809c786eb401420ea96001163ba164008a082a8c90000e080183615d0003a056964001e0801b31193980802c5464b8000499a92001380819bb900087080180811cff002280804e2f28b40372080774b016500817a100000bdc2324803e08013c30c83b080a008004ff004d1080bc0800f7f3ef7688024080275f0015d08046080092b06af14800e08001f7088868801e0802b7b0020ec802a4caca800281d212800aa13e88c00ba02fbc0005e08016db000f6c811407937400fe025460002406a38800fa09027c00fc05ae1c000c08005030a401c803c08075eb01107c8038086d8730000dc80580801efd0071f48084,
  0x80e0270001e4800408146c500042c803ed9e60800a20892305000074802a868a2002d0080017f06148082ca0807bc7001d2c81440791fc003a080014b00cd50801808000bf03ef408060080139100d20080e60800f310116d481b602a278000a081967b00009c800c08001b108002e302781d000c0713dc0066984918004208001d30080ac8036c54858003c052e30000e080429703ec8c801658efa80012080087100bcf4802a081e6910000f08098080038b01f8e0801e080425b02d64c8028080092300732c8006080044507f158807e08000a34689fc80060818c5b0003c080c60800115137544801ea57728003c180480004a0801229040b2c804615c9600006195ad4009c080319f0040bc80082c3f7400ac08025e101050c80ba01a0400156092d79b00002480329fe21000de1b0124007808a1dd9000044805801e51c0062042a90003c080017f0572d884600802b99039828802a,
  0x86406d00011c813008002c5080065500bb5d003608085d5002af080740800e2f097378800408003710247e0805a080008904683c800c08017b3033fb48056080164f0183f8805a08087c0016036138001a09328c00be0802b3304b4c8813a0800c89009e8c81e60e80e8036006e8b8006c08001af033400801c0809929000e2880368c010c00d4081e5bf0001248076422898000c080eb390008d080120801f1b0940ec8006269e8000680801115000f70802a0803611028954800a08005c9985458801a0800e590f3afc801623dd38007e9f51fc005c080247f0038548012080102b00c5f0811e0af464012c26070c051e080036d0097c080ee080ea190022bc803c0800d0f00525c802a01f0c800140199d0004208002c50b0644809608000c1172b40801c081507f000df8808c08e09e7000010805208190c001208049690114488036080dc49004adc80aa080bafd000b98803a08228c700012c80de08000c103a488803e,
  0x43c1c001e08049550246e880360808dcb000ecc83881826f401046107e4007e080e423003298800a579ccc001a08002bd0e3090801c080092f00a9f8808a0800e5700ba548032082237f000320800c0800cf1016bf880b24afcf400305896bc0068b636ec0024080059f5c93cc80be08000650800577026cd10192080afb70073148066080204d0078c080800800761177640802a080fdeb000cec80282a0444001403c434004e0800dfd009178800c01b7c0004e0800335080051100a0b50040080008b021c6c801e4356d8003608043e7000d748018577e9c00240857ac00143bcb64005a0802f11000ae88048080353b001888806411c1f0009e0801e950a6e4481740800bcb014d5c808e05c370027e74138c011a08021c700232080e208020b90190bc80ec0aeb9c00f6067d1800900800be1027a28801004c4280054080109101bbd0804208033a30597cc8036080089f0486008032,
  0xb2b318000c246ae0010808006fb037b30800608005770082a48068080abd700079c800c0b0b94000a080a5dd003f48807a01da7c003a08005fb08b9208224947f18015a0800b6f600fb480363091f80038473cf80004080156707110080020208dc00d608005990160b0801e0456fc009208000bf08005f301b49101183d824000324d821c0118032d0c000e9e567000062297b40034080ba2b00039c800608028970056108084080023b080024b02140900b40819b670001e080fe7e28dc00060800d3f037a78806c039a40007cb509f802120802cb3061694822814ee8c02f4080062b6ae6f4801e08145390014f08078085f2cf000140803a05eb9c00ba08003a908ef38804208004550d947c801e0fbce8000c08009071ed80080060800e7501e504800c075c9c004802fe740042023bf800f008026c900166880b40800337008580802c08016752c1628802a,
  0x803b21007d1084341807d800ee0803f0b0102cc8044173824004008eaf400b00800d69013bdc80be08000890228a88072080043f015e1c801a08093a7000b90801c076f68003208001df5088bc810e0800907044af8801e043b4c00402f8224004e08003df005be0805008003d1026840803a080022307863c80029585f80054082975f0009a080ae0800a639d8aac8022281e80001e84255c00d805151c003801a0fc00220585600254080024b08008ef00626901c60819841001e0c8056080492b00700080220800125052f8c802a08001f76e8db8821e080ba5300014c81c00803373011ae480320809539000cf88004080388f03774080180808207000cf08002b9f56400c607c7800004,
]

theorem S0 : RSFrame.seg 52065087000000 52065087998236 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004114000105115401154005145100004154504154111041040404101500554514055054515444544504555544154555450555544555105514105515545555514501555505154155155554555555501545555114115145555554545555510554555555545515555554555155515555555455555555555554555555511555554555555555555554555545515545555555555555555555555555555555555555505555555555555555555555555555515555555555555515555555555555555555555555555555555545554555555555555555555555515555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065086991808 0x0 D0 7584 = true := by decide +kernel

theorem F : RSFrame.finOK 52065087000000 52065088000000 52065087998236 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004114000105115401154005145100004154504154111041040404101500554514055054515444544504555544154555450555544555105514105515545555514501555505154155155554555555501545555114115145555554545555510554555555545515555554555155515555555455555555555554555555511555554555555555555554555545515545555555555555555555555555555555555555505555555555555555555555555555515555555555555515555555555555555555555555555555555545554555555555555555555555515555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065087 * 1000000 ≤ n → n < 52065088 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065087000000 52065086991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065087 <= b) (hhi : b < 52065088) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065087 52065088 RSData.cov b hb hlo hhi
