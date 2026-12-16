-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999739
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:44:47.274+00:00
-- url     : https://prove2.me/submissions/fa887c95-4170-4b7c-91a8-f134d6ea13ae

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999739. Every even n in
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
  0x80de3b000f9c805630f610000c0802c230063c8801c963fc000960800b7b05f76c8036167838003604317c000e28dc60001215b92c002a04c8c800580800761dc2af8803249e314007205e4f00064080078d04bfd880da083ad3900007c80ac08002dd038de4801a080ef1b003278803002a1b8003408012b9000d20800c0800277015fa880060800b6f023904832a550a8804920412a4008c080018500cb9c802e08009f700f8108038044a20004608004a9003ffc800c7a72640014448b7c002a13a54000180b551000a679c0a4004e028cc80008487948008a42fd54003cafb974000a081f0b5000828800c0800e2f002ee0800206bffc003c0732d4000c2a01dc008a0800a9949808880700809031002fb880800802b7b0006588012080078d002bac800a080004308001010b2021000c08000951a716880c6080010f55ebdc9582,
  0x2c88900024080a247001cc8802c08001b10800269008d110006080fe9b00074c801808017230089ec80220801b9102d1508008ae20e0001e0802b4f0011bc8058080a4b900027c800e2f7bf8002a41d0bc00820803e2f001440805a080f63700018c80121420c80038674548005408005fb01c7b0805a0d827400520d588805ea0800985064e0480ae01c62801aa0a3a2400221612b0001e080065b005934800208005f32076d08058037ec0001e49eedc0006419ef80056749d04001209218800d20800dbd2e83ac80a84344dc005802d96c0018085b817000204805047044c006c04ea0c0064080df73004614806208696bf0001f080160803277030a5c800e049358001001e8e800182128f80038080551b01722880dc03b1f000300809497001cb0801e081e0b300024c87281570ac001e08003df00de088028080134f0029b880ae,
  0x8000d3d538a0800c090ee8008408001bb0c0900803e50890c004e0497a8002a10000a35d39c4802e3e8fc8004a08004a307363c80066b60480016168fcc00440807e0100cd6480289c32f4001459464c00040801931003b3480381befa4004821dad400460800a13022ed8826a02e3ec029c1d77e40270032264026a080161b0284d880cc08108eb001880806008001b701234080040839e210003d880120e8d1c00120801e2b001b3080140801a35000a7880180cf308001008000a759cfb880140800edb001a908022080177b05efa48030082090b00086480020800c07004988807c0800059037bf08006080009703ff24804e15c0780084c73380004e08018712263748002080664d00026080ba042f2c0078080033d07cbdc825c8cf2a4055410254400700802d4300936c8066138930001e080021d4f953c80d4080226300d1fc804c0802e030224348012,
  0x8002831439d4805a42e990007009fc9001220806240048080040f01b484802a0af5e800280248e800540843c99000390800c080e327002e6881d608000e30210ac809a080028d080043f00b4a906b60813895002bdc802808006f72d678c8098379b740010093d96b00003c800891ae6c00160df890002a080be7900024c802a0783780014105980002e690d5c0050a98364008406599c0010080032b007dac804804d4540026080095515f080802808dc3001460798940006020b480028080008907ca888002a87c840076081dc41000168803c036060000e0801345019ebc802e32737801b204d36c00060818589001b08800408114bb000270801208002dd07b27c832c0558a405c804e03c001e08009050084d8802c081aaf10018d08028080002b08000df5da801003610fa940044922f34000408181d50002ac80320912200040,
  0x9efdcd000014803008029a1004a2c80ae080362307ed408042088b0ff00001c804608000ef080019901e6f1002a0201840122080eadf0012e880c008004bd88c618820412c2900150080341900b5f0803a0411e4008a37db38000c0805071001e908012080008b6f93fc80a2080046961be28802608027530125fc8076a9df700066080454903d28480508d0a7c00546509d40028080160f1081ec803c2d6b6400320800a8b01add0810c08005cb149a488230080027700ba28803001d218003c0800199080085100cb21009408005bf0b5a58801408001a30206f0801e92a2bc001e038ff80004082146f000090802408007d3030b58802409d5c0004e0613a4006208000950185608034080ac930007c8814a02f0c404c20800047080041905cee1001808004bd0042f0804a083b47d00007480060828b170000d0801c2191080012080128f0036248054ad70e4001e08002bd007bf080440805b190041d8800c6c93100036,
  0x8002a503e3a8800c370820004608529370002948036080004305266884e0088e93d00004882003abe78006a08001a30800773010c5d006e1c5ef8014e080380b028ca481bc080013d00d8848018080023b03e7fc800603fdf8000e0807baf00559480100802ccb0041f4800208000530380188028080adf3002aa88020080124106d9a88006047b9c006688a6800048058d30000c038ea80012701564005206951000560822ae10010cc8046081358900043880800329f8041208000d3080017506615d0338080afcf001b8c805a08006a1003c1080600450b0001202f0fc000a0804f49001458803e08529f700026c80820803b45048fa88026b88c1c0018080293f04f49c802e0800e09083dc081d602f5dc007e0800f17016298802208001b101158c80362042280006080068500932480060b67f00024080025700610880a4080202700b9c08030080022d08003c702cf2100ca08068ed02229c80f064773c0038,
  0x200dc041608054eb000e8080060800a8b03f6ec801e080099b004bc8808a6a004c044e080401b02122880140800b6f8a8720801c0801c4b0686b8805a5101ec0018088fc2700002480d2080095901b2a080320802ddf0013cc80d20827c07000188802a0808be10007fc80120800d3d396220800a0802273000ccc80506aed1c004e01dc90000a08003056a1f1c803c0d866c000208f0095000040807e1747dc0036297fc801ec0806b0f01b400800a043f8c004e0695d000426a00bc009608001cf0377a080ec0889ddd000038857608023f90079fc811e944ca0003802041000108deaf000180461a0001208007cf25cbfc8030057e7c004a0a2448004e01bd540012100000d08000bf3a77f9005e05d99c004e080184300705080480800a973fe5e08018081f58f000630800e03313c004e0802c810886a8803a49e84c006608010395c0c88801e56985c0062,
  0x80ec0b001eb0801c06ba78004202af3c003647aeb800560228a400fa08007eb1c1a78800603741c00c80812c9500070c82102e262c007803b38402d602c87000400800061049050800808001cf01928080587a925000b60800fb30477d4800a080003508001d306b0d1005408007611e1e4880f04c144800560800c613aac14802a16daf800700e71680024080141b01c020804e0813bb3000f8480180811339001224816803216c00e43c684c000e02aaa0001033090000682b1c30001c3f20880024081e15d0003908024287688003008001cf01b6d8801e168dec00960829b8700006080960a171c300000c80020cba1000060f43e400d65365f80012546024001a5a746000b80c00900020080052707e8f0803a047afc003063d224003001d304010a0362d8001e08167930000bc8040,
  0x8fd48008008000670979288018080277f010d48805a175594004c080022308004c1013a4d003008002dd005a0c809801d36c003c08002cf008df480400802e19005b8c80140801aff0f5eac802e031b00000e080618b00ff94801e60719800240801327040e2080282d861000180800d2b07c32080269e9204003a06b3a0000c037218009e080030101ab1c808e7d7b10001a06ab74002808004250096e4801a0861c070000888058786a0800bc08083e900041081740801cb5001148803008004ff002e18859a0515ec010e0429e80010080011b187518800c0ab300009c080001d080003b58eb89003e080ae6b0017d4801c920c640018035634000808066e300d4bc80d6683e38000608002c53d52ac800808059db00065c801608006df0a3b608084080029358b108801e081738700093c80240324e4000e0806e33002488800a0ca35c0042080619d0148e080060800a490040d48032,
  0x8038cf007b1880b60800b7b16aa44800c08002591ec37480240806557008794800c0454fc005808000c709fe6480543f993c00380800b99025d2c800a08001330ca818802c081c2a3000520801c22d8c8000c08042d3002eb080260202c40004080009d08001e7117085002c08004fd00cbbc8022172260008a818a6c01ac0801bef0076f480780827e590004f480061a99c8003a080164500216c8008080661d0010cc800406711c00ea33784801e22f667402ec04523401f80810c6900051c803e080047f94e010801e433cc40010083866b0001a4805a080a6c1000f008014080263f001108807208154b700112c801e172fd8004087c888003c08013af0510c0803e08091ed00152c805e0803a63039d08804408061f10007008006050aa40022080042700acb08002080018d04bb8c8012080266f0d506880f619f63c01a80995daf00000c8692080abfb0002c8806008002a1034558803a080031300f81c8036,
  0x800035078e1c806e0809cbb00daf880042240a0001a081cb070001c4803608005cb0032c080b4080273708da58809c08001af1b5aa0805a08cf85900007c80247646d4000a0276f0005a0803f0d03087c80a8118eb4010408064210135ac8492673a200342c10ea4006408384d30000fc803e08115a9002f48800a10b3fc0018080274d00171c801a0dd1e00076080a1c3004f44801e0317280060382a2800481fe438007a08001bb019f8480d80800407080047f00a3e5013c08b6da300005480180802b1300408c80020800209129788800c36d7c0000608005155af394800c10967c001c08000653f37748018957d2c0026837b38000481a02000187dacf0005405e0f8002015bb1800580800a1f9e515883861e671c0022080035b0234a8800e4650040048025664000462577c007e40fa28001e044ff4005a0801549009d6885b8,
  0x8001b7080023301c279000e08008e100dce481f04357ec0032088870f000028807006a5d8001456ae80008e6f1dc40018080091d050fac807401df3c00185622d4009089b814004e75efe000ae08067cd00025c80f42970cc003698dd50002a080ce150001d4800616797000180413a0000808188c500095080a2a3b5fc00047c968c000201fcc0001c080018d4ef7688020027f88000408018df000fc0805408009050382688348080021d00b08882ca08f69401b608034550043f8800e0800e3500868c803642fc8000400435000002080a829008d44802401e8fc005a080035f6f680080820dce9c0026080147500a6f0802201ebc40092080872b0100488006080ebc1001664801c08001f330093c807e0803a1500ac68801a17f14400b2026310002a084155100023480140804b3b0021ec80600800de70643fc803601a6480082,
  0x800089080016f01f381003c080034700a1e8803c0829a71000150800608011ef00dd348024080002f08002650db745003c04c3440176080100300b408809a080008b019dc4800208010c10915e080360b05c4000454c3fc001e066510006e0802add002a64819008010f300df2c8480080b107001d64802c080067902e33c800a0264480056165b1400940a2e3400300801b55000c6c802601ca3800241a2c400030c7de60004e05e22c00b277e1a000780b7c9001ec0801147438e8880540808a6d01269080084cb8e000660882bbf00004c805e9358380068080b9f900128880100b1a38001e08004270171fc80323eb37800480800fad003bd8805209d355500000c807e08005fb013e7880320212a40072c707f00120080080f426710803c417c38001e08009597101ec80a0940aac00a20800b51428d7881ac0801a87001180817a086354b0000c480227764480030,
  0x27054000861edcc0030080006d032a6480700801d8702abc48084080166f001ecc80800c25fc01720800fd9019f0883e408037ab000630819a025a5c002408033fd07dd8c80240804a0f00404c801c080079d18ab2480060d7c28007208105830036b4801e080007127f4f8802a0800257178d4c80980355dc00480806d27005bfc8028080493d000354800611ec98003e0800815004d2c804208056390009f8812408001f72742f0807808016c3006ae08002080266909f0d480700f9c3c0074080a937001c0c80ccc669940022081d65d00031881760806fcb00388c8010d6d7e401b20801a69000b4883ae08f95c003608001fd056980800a0800a490154ec8006080364f004b6080bc0801b9d0366b880520802225001adc805a08201ad0001b0802402acd80048080bd5f000288802a082cd130007ec80c808044d7008224804008233290002ac80184c731c00060803b39004518802c0cb540001216b854008e,
  0x137d14007e083543b000068800408015051433a081be2721ac000a2f68b0004263c66c000208003a900dcd88148080023b097ab880326c42ec000c316d54005808000c5013ca4807a02ffd800700802e250005b8816e08002f91da7a48552080189d0028688044667f10000402b2180030080ac5b0002e8800808531800280800b7b004d58802c08145df0000b08036a1272c000c11a5bc00040800e8f05163c80060800065054678802608003011bcd3c8082080283d071b688068515198004202e90c000c580d54003c080123719858481ea08200c30006908098080187d001240827c082792b000088811e053f7c00500ca784007c0801e01005acc817ca79084001608017631088d0807a1bf55c005a15c0f800ba9dbcac000c4228cc002808001b7016314802a0800095032748804224605400240425940032841238000a,
  0x8048010045b080120bb8c4006009be540136080259f00114081d4080037705f628826c6590c002a00812f7900020080cc1cc44800ca080b417003714800208005db04da5080840804fa90007e8800408007e107a64080740800cb50388488006054704003a215ce8003208124790013e4804c080006b0265a48006036330002a07e654001ecd3ec0006e08ad64006008001010cab748024049c84000a777e58001408016eb0017608028513570005408010c100c7c880482303e801c23318b4026a0800d3d03ce40804a0800fb32b8cc485321495c8003e084a69500011c80240b9744001c51e4cc000e08017b3004a308028080041b00be208006080149f142ca4805c080187f0020bc80180806751024ebc8046080035b010920800e08e93c0006080002f08000c7526329001c01cc80003e26245c00042242a400543bdbf4003208001fd08002ab064bb10006,
  0x801e2f189f84806c0801d39013e3c80b00821e8300039482100384ac005a051620003a4c86b40002080300d000f98801e0798dc000c5adb04007c08090c5001fd4804a080061f0779c880520800761011cdc808a0800161011f708020427e1000060804937014014800a08027b9011850800c0d4b080024d73fd00068080501d0362c08372a0081c003a08019ed05d9d880600a4658000c23a4b0001813872000360a9e54005c2637ac049e137600002a028084001003323400120800ab5001548803608d0387000054802a0814d530011b8806007d5c8001e080015b00c9cc80a80803d1b01077c8014080016704516c80040804c1500f93c8006080008307f320801e0985ec000208405430003208004080018d224f2880060803bb90130ec801e0805cc30024908048312f00005c3769b800040802fe7018b4080420800f4f14a51c80540800ad9442d4c8002,
  0x69aa3400080800de706afe4800a2f0a4800243ff7800054092833900001880120800755b9d53480020926b27000010802a1762c40046176190006e0801091002eb4802808043390024e482c00812fc1002e8480cc086a23700022c82501159d400424be80800081fcc880060081c44700123880040802fd104f3b0803603a26c000c0e076c003603f7e0000693ac8c00147b7484001c080029300d5e4824208036f7007990837e08059f501547c8010752484005c0d0a8c000625a9f000520801c4f000834803008324c500009c8006084a38d0000c0804e089a54005c08055e702dee4808a080fd55000598806a080061f0025ec806e0313e800489d2808002a0800409551bf480120801c8100136080a00800f6b0010e0808a08002230a3a1c80480801acf009d44805c080a27d003a6c816e080582d01c0b88214080004929400080ae0942ba900000c80263621280076,
  0x800ae700d83c801e3534c0001e080002906aefc800e080031d0a85f88018109ee8007e080615700047c808e0802b6f00ae60803c0991380032082db030002bc8022c2cd00000801bdd000069ca58c00063ee61800580804207002b08800208041cb00054480ea086a83b0000708022080002b0800065056b8d006018c36c001e08012b900ba30803204977400a0cca53c01260803c5b0073e082825038140008861b8c0012087021d0001b8801c080427d0272708050111ad000480800d1f001180812416daa801701c4198012a08023e30d23b4823c080780700fb54801c0800d011bbfc4801e0802965003dc8803e08000e507880c80400b60ac003c01b39c000e023e4800060800b0305b544801e080003d080063d04c941001c0806ca900730880600f8238003851d778001e03f31400880800fe90128f4819ac1635802162924d4008a08001a30755388016,
  0x77c76000fe0df22c006a08006cd008eb080ba081aec90003b4801e3679e001aa3dacac006c0a61640218088512100007480300800ad9001c6c802a0804be302b0f080582264a0002063e4a0002402c6c8002813a4480098043d3800760801565175e6c80960806a7b0151808036c29e2c001a049de000660675940118080050305916c80c608039a1001428824c1f14c0007ac4efdc000c080001f5fa83c802402b184000608b75ef000020801008ebc0000c73b7f8009ca7f6d0004253dda400140807c6700a80480240848b4500024480480e84ec00460dd6a0009e0cff1c00785903e4001e6abf0802080800b890f92b8808a0800d7907599c80d408002870085fc801c0801fe111c6c4803e0c37a801ae09045cf00003c802c080008303ee0c83480800bcb737ce4805e0800f530690a88060ca54f8001e,
  0x800347d156b0801a1546340502028938000c08ee0000060801d6300bfdc804a7d7be000107260c000320cd25f700000480a2080083f0d60d880e80db0a8000c01edb000081c2620000a0815fc5000444806659bd4000ea0d4ba40098082ca1d00026c80540829ac10002a480fa0802dc500822081d008000b50ec980802a0a0a205000014801608017b901d700802406b95800480800c774e928880e408008f900b3a08032037f04000a070518000618e58c003208014a1007b3881aa0800edb01348481a4068d1c001c029b2c00600808639005c34805a78ecd00122102464000a0800c3102614880121a5d640008080028d104e24803a6a1bb00014664418004808000f1080014b01bff900947503300038082c3270000e0833008001990246808030080015d0169a0802e0347ac001e080012500d5a8802602447c001c2a6ad40012,
  0x80742d0001ec801a08004431dc03880060801837033874808408274730000a480d208005bf00812085100801091000ec080780800cb530c7908010614430001ed17b0400ea08167270002a0802a08000170bf07c802008002dd00ec1480300241940270152504001c080016f7eee2c80506ff4f4002e0800a970046f880064647b400860ad6800016080085300fa8c80fe0fb708009602699c00101bbcdc00300802287033b7c8096d87080009023df6000aa522cd4015c0800a930037b481febc586800587bfe28017cc53d50001003abf000600800139206250802c52c07802101d5b98000a029e4400240b670c001ecc8f40000c080028d1127b88014080089f00b180805a08005270df444825008011c51535f4812e080286101db908010082d1370000f0801803fd8000440803307003e68802e08005f3714174806805698400be,
  0x11a6cc0002080028d03d81080be080024b29f874800e3f0ff800a60800f5b007404803208012df00a02884bc08758e900007080ba080159b0510bc819e03e5c000b479658800a2c04864004e36ce180070c2908800082368b8002a082825b00010c801c080540d01512c802437821c000208002c504dad080700800c11606930804808002f9012e408054080b2490005b8800ca5690000120adf1c007404f16c000a080017f0149a0804e03021c00380800119080063d00cf7d008e08008410107e880c2052c6c04a22dc7b0042c036eb8000c08010b1082c80800811e5d000600805e0d01a4d0801e0edfd400060804d8d0013d88004080006b08007cd021d21003c080011b00f88880602bf728003203d16c0052080c691000360804208065210088bc8020080373f01304c800444000400500c7fec7000004801e08055c90006888006080206905df34806ca9111c0064,
  0x36373c00467010b800a20800a8b005ba4800208022e1008860803a080444b02b5fc80ae0a407003620800b511b30dc824c080a72d0029bc800a08003a12101e080ce084517f0000448030461114000a454a10001e3ca344000c02d0fc001a5eb668003a08018491b5334801e08000c119beb88066080a7bf00b784802c5dddbc009a025b0000180413d000206402b000068ba434009a0834da1000090801e087f68d00005481d4604dc4000808010e73fc6f480540800d030013cc801e3172580018039a1800400c7698008c0809f7d00b0b081426aadcc053607fcc0000408002410dbf78800603af440068084ff4002808000e316b51c804e08007e1030b10802c08003a102ac5880900800653322b6880780435e80028cc0ac8002c0806ff5018760805a9bf83c004c066d2c00320eefd000460800dc90103a48078,
  0x20d5e4021a45423001862eb6cc006208063eb000fa0804601d574006c06474c00601ddccc01520817a0b002438806a081c9ab0005f481dc27607c009a023538006008002a100a6c8801401b2f000101223700078080028100b220809808005770382f08030080002f080067f09b5f1006636184c001e23e5580094208320002c093b1800ba08169e10001cc80be11131802de080062301380480120818fc10002c880161f4f1c00a8080a7950010bc801e09c2400020080118148ab80802808050d50135308024080144502578884800836473000768806e093d27300001c80420800dbd049a388006a0a2fc003a0803029024c1880380804b85004b58801608021970f3d2c80cc080d5c70001148042080015b080044500c5d1005c10bfe800a80d62680034080037708008330067e1003e0806a3700e48c821608310e10001888048080275f079ec880d60238740036080682d015ed0806e,
  0x80032b046cd4806873fafc001e08035d5000788802a4c3c940150080235300409c805a177320007c088c995000108800e0b75b4022c080e90b00306c8146080032b0800443006ce9012608008210025b480900804f7b00036480040a6e54002403e96400ae2d2a90008c0265a8005208054b300b8a4803c0801ca301212c800e06cec00036215e7c002808116e7005034800806539c010e0300e800460804109002f9484d608148df000ce0802208000ad022bcc802008001010113a4803a0802983018f48803008004cd023c58802c082d62f0000b0804c080c9e30054d8802608010851804f4847e080247d000b7080b0c901f0004208007510b1c74806c09fa6c001008003c700a2fc80382128ac001e080015b0b01088082080107b00210c801236d920002a08001012a059480020a4008000c0801ab10046708058301a40005a1035fc003c08013df000d74807e0807e6700b9b8801a,
  0x1ccf6801ec7f5ba0001a08001190e52f48018080b7d300047c811e08031c309b2808014080078d002af8803a080009d01bdec803608002f5018348800c080a0b70008a080300802a130bc40080081b5f30001808001af29e0c0804e08017630bafbc813e08001df01074880820800a6f004d1c809e082a7430007b882a001cef800b20feafc0060039f5400446f94dc01aa81fd78000a03306c00540800b9b001ca48032080cff10012088042080187f092dd4805208008ad017ca080020c5ca400780808d0b0067b480160805675000cc081c8080a2f7002670803208008dd07f68480040811c770000cc8054081c415000b94812608001af0fdd1080800832a0b00091080fa57f06c000e0844afb000040809a080b087002c94801808006fd080071f00267d00e40751d401ee864fc8009a08005db7ffaf481228d4cc000101000061c730e0800e08073610075d4804c1e7104003608011fb0012008024024b880072,
  0x717c6000f208043f100eaf4806c15e02c0064080072714ec14823c08e2f40010032dfc005c08668e900005c8010083d3b7000054805a080357701dbf8800c080044f15996080500652c0015608023510039d480600643f40042028b7000220224c400c80839a610006c480223afe18000c16abe0009c0cb688002c080e22d0003b080a8080e663000d40858e0c5564001e081f2670015388022080010d0a19ac8066080062f13be88803006c108000c080151706ebe0802c066848002e02cc7c00da080003b08000477bb6d900340800dd5242250802a080136d04920c801e08a600006e253114002e08013eb00718880b60d6f4c00340807d8f000ffc805a0735c000c808037d50114b0805808000e34e8400805009b6e00034080959b002c28802008010f30018e880285300280038080b2bd0012e8822e081212b0005ec815a1c4d1800da0802f2905c804829e,
  0x825f750000b4833c08023f9000f548068080098f19786c8030019f64006c3b13dc00280807240038c94b8c000608303410000c880042e3860003826b97000300815f3d000110806408021f106a848800e080804b006a34801c08007450049d4806e080532300674880220801ac90148148038080049d06926c800c080015d05ec6c801ea11b50001c03acc8003e91cc3c003006078400788e1b4c008e08001cf0dd37080304cf3b002bab6ea3c0354081fa33000a648216085e9790001e8802e0804e4f000c6c801808008ad00701480360b16f000060da2d40060080012504167c809828877c001e0453b8003488e510004208013870272f4805404416c004a564c70000a05b29c000608001d308ad50801ecfc1bc00323f8c300078055b8000540335f8002e080130d02f57480c608016e1022ef0802a0ac475d00000c84fe,
  0x80007106b8008030083ce5d00026080041a5548007808020a100c58880b4080316707bcc0803c02b4b8006e07e0c4001e16ed900024080094f06d258800a0800f5b009474801a080016f08003f5014b610042513c04000a0c5aa800080326d8002a2d47a4000c0808eeb00180480164421a0001208001b107d3dc80600808af1002b7480ba425a4800c209b2eff00001c814e08107a50012a8820008229f3000fb882ee1a04d4013e08038650076d080c40800455bbf8188020080d06f000578803c087bc670000508030080258d003230800a080026b05513480068ca63000f60809e53005d0c8032080005308000e5087a010004080586f00382880c208008a514a544800a08006830dbde0800c08b2577000078803202f8dc00405068d4005618ae9800220797f4001808018850020c4801e0800c0b036408800c6ef5500044dce008000609afac002e2a5d0000d21efe4c0474,
  0x83e39c005e62a78000561ea6dc012008008f5024efc820a0800065080006b25388100580801de102aa5080380800481036c20802408031f700b3988046080170919d7fc801408005ab03f45480460803b210004c8800625c704001e08002d700b13080020804aed02df9480125ae9480028b178a8006c0a1c40008408009ad007878807808001511b28f8802008858801f208011e70080d483e249ffe001b2080137b01db348046080013d0ce1f0801a082b4750003dc80247ffe7c000a069d20009027e94000300800a7f0098a08012080277f000834805a080708d0007f8804a0994c4003c0802be701ec14802e20292000720349ec004a3858f800340459c0003c0431e800020803b81000d6c801608007eb00334880a8588ac8002011ec18001840997800340c99f000442e3168033a083068900039c80140eab54050e084fbd30000308098,
  0x4ebd28016e08009712860cc84f00be65c000608257230000f08002090a0c000608002934df920800a2a12cc006ed0d290000a0742a40042080136d00f28880a40303b0001809bba000280802e97006d508020080083f1dd65080dc042b88007e08003b3007044803e080125f00176080100801b4700ba0080500809a0f006f2080280805dd7011bb0803608043f902ee2480741fe4840156080061101af90812a080042700afd4817408085b7006cfc840a084f4ef000040809c080ce7b0001b88016080092f1994f48062081a11d000de8803a07a5ec000c080799301935c800c2be6cc0048080010d033f9c800826f2cc000a084294f0000c0800c08001c108001df02a34900720800985005d548066080009708002411e48a90062483bbc009608015d7001ee88052080041b00af8c800e0800905013dd8803c0e70b000763ae71400aa080121f0014b08208100004319ad00806e08082c700370c80780804043002dbc80fc,
  0x80166f0c36b080a2d5488c0004122ae4007202e740003208003730271f4800c0a6874012c08007bb259964804004f0a4000e050290002202a7d4004e082d3310002d0800c080092b015288811401aaf0025804ff8000140c6b9800842be4900018a48be000100d890000180947d21000030801203d6140594080057738609480200800f95000ed481060800805133bd8806e07876400120800b2d14ee088016146cf4000808004eb45e65c804208020c5004478800a8a1d34000216c060003008003b9022f00801e57107c00040801c81000c5480080809ac300800c806c9e4c34001e08002e31c2ff8805408008e92346b0806c08000c5053ae880ae08006f10cd1e4805411842c0016080062300dcc88030084e71f0003d8805a0a4b5c00fc089644300003c803e08004254088208046023a840032080ff4d0028d0802e0265ec02ae,
  0x8001af53f3a0802a01c74c0018080baa1000b6480428e53d800060828cc9000bf4808a82888802c60ef17401aa03eac800280307f800084223c8001c0ecf4000180804465007a708006a9c554004eaada080024080036d3b27a0803c0802d430379f8801808535190000a8801e0800a6132928c806008003c762f43c80ae0323a00078080009504a1308038039dc0032e318c6c00021e5d2000303619000006083addd0000448004506cf4001408032d100a25c802a08000970cc790817e080030119dae4802409e40c004a080493703ce188028247068000c1a03d000960806c1900051c8014345cdc020408169cf000ab480c608006d90035d88040080095f0035b8804e03f444003c0803bf502b7dc801e52bd6800360d8f2401080801e6d00720c801a08709b7000038825c031ad001dc149a5800240803c110016d08210,
  0x80026508003cb01493900045016000014c721780046084db8d00006c80060801d4b1979408048081045d000810800208000d304a53480fa3237d800424f44e40036080007129bf388054095be004b608041bf00135c813e1dea58006c08001a3063060800808290ad00007080280dec00000e0804d2f017a44804c08039e50556bc8002cf4928007003c498004e1dce8c003e0373f000b206fc0c004e054a5000720825abf000504808c09e21c00120800dc902a3508012a8f02c002a0b0c48006608005510184f4810e0c6b5001140828d630005388054080287500d30080ee01d8440008082296300012480ae976d980006080d4270021dc80a208000470379d8801637eabc00f80b74e401da5c1e18006a08005e700db24805408005db05b92c805001e8bc01c8082c495000104805a1a0c48006c6275e0002ed5ae840012,
  0x72b2a8001e45a894002831e69c0002080208901f948800c08488590001008076394bfc001e09f29970000188024080ff2b001ad0802a080118d0d4cc480200a2df4001608005ad185c10805409b32e700001880320c125c002803d4ac0066080002908001fd07ce4900c2080139d080c0c803a03663000660800097019bfc8026082d001000188801007eac800780830df70006a880020802cb300157c8084654cac022e8e9ea004d80801e950026708030b429d00108080303700bd008084080048b47c9888018080013701c2a880aa080114708c7d4800a080007108002ef05676100062e8b4c00780800da30ccda48026080711500ab38801608004090038ac8008091453300002c8016080238f0cb8b0800808307d5000620800c55220800401342f8001a080993d0003f4800a08004cf00d74080900800133080022d021c61001408034af00f74880040800151071c70800c15dcf8000e06878c005a08277cd0000f880c0,
  0xb80bc401600945b4001423813c002e845238000c080001f08001b733bdc100440801e0701cd68802208098e3002ab4800e080047f41618880065d5aa400420800b51042bf880280800dcd00e178801e2c77d4006c11739c002c093d755000034803a08004e10f0bb8806608074fb00048c800808307670000dc805e5989800012a84d9400800367f4001203dcd8003408013eb1538d0844a083b5c02b4080014b01d18c805e026448007e2729dc002a87f04800b608058a9000bb4805a05dfb800360800cb5021524804003ac5c000801cafc00d608fa000014c17648001e04e38c002804d8d4001802b284002cc2ba2c006002897c00240800223255b5480060803577002030801660e19c0084080014b08001b10df3150080080065317806483a8044234002e08004930c705085824c8054003202e7080060,
  0x11ffd40060080163d06f734850a09b9380052487b9c002408075a1008fdc80061a2620004208003fd20bdf48018080080f53a9fc804e08016330041708164032e7800c40816c000189b13f0003e0801acf009574803c0802735001b44803a08005d10364f8802a0ae27c002cd0c7ec000a080018d0a78988012080146b22e5c480600652ec001408c857500005c8088089e59f00006c8044a2f1e4019608251290003d8800e0536e400f02668cc0154983844007a01d900007608013870283bc83d202b6b000e48b27380020218608003008008f524daf88024080a07500ecc0801008001cd02f760800c01fa28007a0e0914001e0812d6f00017880d008dca8001408002a10a50b0806a0803139012edc800c3950940086609368002808092ab008c58806219619c000ca684dc00c608005d5002f2084ce0c7ba40294,
  0x81476500374080a0081b92b000900811c8fdb380066084be93000034805e0800ffd0116408500039c4000ca080392504d63480302ba6640014080690b001c24802e08225ad000888805408053830007e0800caf89a800020801183001ef4802a01fcd0006408002e30346c880328cce3c006408003b300dd34809c08026cb03ea6c81520806f65002560800a080021d0f32ac802a067368003e03edc401a21d29c8003c329c4000200801ca5000d008012639a0c003408001f302c91c80080800e6b00689c80ee080015b03433880383d67680036080f92500316c80de6bfb7000d0080061f3db33081a603e4f4018a080044301ee70802c05bfd800221f698c00480818fd70001748024080d4f9000b04805c04456c00a60e794800c80815ce50009c881605c1c7800264c29f4006401c4ac00020800e5d00f7d0800c082ce0100005880480801c450d1f08801e,
  0x56294002a36ea40006a080698901b2c4801208048a100559880420802f4b002eec80362016a8002017ee6800fa080095f08a1ec842c080002f080003d15c115008c143654000c084c3bb00017c803602171000061e6cac007c9afc5c00140800a2101481c800a0e29b000620336ec011e08077030039f0829442a098000c08016f906c930802c70bb080028552e28007e08177950007bc804449da340042080696500ec0080460f5694001a08000b31304c080b80f68d000f80804c1b01f8208064160218007a2437640042027e20007208004bd038bdc802808014b100264c8096080002509a2c0807e1f890c0062080cd3d000f8081a80815ef900039080620801139066ae4808e08003e526f130806008000c17c4cd080420804625005afc80440c2c8c003408018e50a9d34814008008bd2d2fcc801008003b900641480300c0d740060080031301ef84800e,
  0x80f911005e3083600841f6f0002f080160805beb0005c4809608005150456488024080543500a230801803360000d87ec93000021000199012f1480100802e8500f78c801e0802e1f0055b082300801aab00dc3080ae080120d0fa394800a08d76470000608012847c2c001e094d40000c0801993019ff880a8589008006808126a7000c38809c0802be7000b9081360804d9b039c9c805a080214115a1d08036033ef400080811fc90034ac80280800e4b01f49480020800f17005ae080420803a0300894480360802acd003c1080100806f4d002df080540803eef0083e8801e084b1190001ec82a820e55c00040803f0d020ff4806e0812e0b002df884840800a7f0030f081a008054370016308078080675b0005008022962c04001e5965800026080085d003c44801c08006cd1adbdc80f20800907003808805a040eec00104c9d940078064cd4003e080a229006478801c1bc2a000367059e400389deefc0018,
  0x138030000e371efc00180802b6d01c8ac805e292a88002a031f8c001a0ce72000642b4b98006c0801a511a7a80800208078d300c56c808e0802a01002160807e44457c001a080028d0b9330824c0cd9580046080022d0ed21c80663a2240002410ccc8000c08000530a1a60803cadad9800440808dc5000820810c0801327062ce880c807b1e8023a080c37f001474808435b89400040807af5000d8c800e080014b0133b8800a070a0400e0c9b4bc006a212d3000c0706e30009e02fca4011a080002512430080540800aa9cbbd78801809eb6b1000008802a0825da70000648058087b19d0000cc8048a3668c00720803f8b00741080120808ee70056dc80481685ac003c750534001236cba0000c0a85280176080274d000c5c80100e91b4001208008291be988810a20a10400d211ba60015608005770032148012,
  0x800851007584801a0863c530000888028922038003808000b50c7448800a0a9e0c00140800167080038f021a85002a356528001054ba48001e080012503eb8c8066081eadb0014a08122ab9c94004e88abc0000608601f10001e480368681d800b80800b03007098806608168df000fe482fc0805e9f0057a480460800773004278805001e878003603c65c00280801ab90b17148012080b4350009d8801831c3f800c605d2f4000c08017f300668480ba09204000200880b37000080804801ee30004008009850035d080486e65e000e41ef3d8000e08000fb010b7c80300800b9900e2cc80de080bedb0015a080940540d800180808e63000b2883380817e97000128804c0802065001380809226ac6401bc088a8690000948012080035b0b59c0810ca50078001e08004cda9bf3c80020ae5f29000008803407ce0000fe08cfa4005208001c110842080e00802f45029d208178,
  0x80299b0701b880500802b31029668805a9c4d8c003008010af26875c80180801a51000b5c81fc080102500108c81c8441174009c035f64000e088bb4f00006880180800059270ea8802e08aa153000024801808e35c01be1e2dd0005206e1cc003208001a308001a5034739000c08009f50088d0801c92ca4801340eb430007c29cb680060080049d016068803605d984001e0245700050080065303a8d0804e057ea401a20800277038bb0814c080309100bab8804e04ee9c00ba064b98011e0805e2d0233ac80123f4fc8015e0800f59004bec800608005110a64c0801008000fb20a8a0802c1b71080010080946d000258805a0800133bd65dc81620800dcd08841080c6080010d013b0c80120800293011580802075f4c0007e08023ad00821c8024029ee4005a080214f080ee8803a080af2b002694848e080877f00023880be0807771005724801e080003508000430c0001002c080413b016f48802e,
  0x833d9f0002c0804808fb9001800800d8709af90802e080044f03b78481a002004400d60801de1001938805408006d300eac0801808010510f2010801e28ae5c00ec0c9583f000004814e044fa0027875bd50003c0819f2700012880040802983028290803c2bc278000e0800ad9069f1c80108090c4003608000e314c910808c0801dc5008d3881202c51c800220817e370005f480c6028ea8005608e311900001c8006080319901c6708012086850f0000ac80342ffb1400260a5d88006c0802e8501c0c08120080a057001000801601e0b4006807345c00763ad148003e08006cd02705c8064080356f001adc823a5b24e0011cccc988028c042090012208007c94c26ec80820800013197e68802c0800d3d1b3610802e08000df013d1c80123000003080006b4c83b1004808000ad01bc6080300800d0f00e40080c2028a2400e40800b5d01133c805e080bd61009198804e03decc005a,
  0x80276b00eb28803608009358f2bec802e0800049060ae08044080131905ae78811408085fd002e7081c822ff60011a08066cd0016c48174080058101196c802808001a30389c4805a080028d07a3408036080289f040224800c03e094005a080136900160880bcae847000ac0800b650043f8802a0802ba30019bc817c602834002808001b102e6d4804e080008308610080860b194c002208b256500009080180800fa1011e80802a25512c001808028ed037074805608e010002408006f700c9688094381f60015008003012fb14081bc08f5549000018823408279b50004e0808c0806cfd00cdb8804e0802ea3000604801c08005950058ec801a07e5c0004008003c75d6540805008016af22012080fc080152500af28812608051c102aab482020463380036103794003c09416400841eaa3400122fb1b80002c7429400226421800050080015d01006080281064d0002c0a2a78003c,
  0x80051504efcc801808004630bdf6c80060816ed70001388006a30a340002127df8004c0800815303480800c080024b080052700b83900b4235500000808177c7000ad0801e08018eb20b43c802208002d7023430805c029138007603f294002a08017770babb8801a165b84001c08006d936d35c80660801c4b07b84080d210000fb06f1bc821c081c4a7000b7c800e16e48800060801c7301331c802a0801669001d08802e1199f4000e079f3000e2085a7bb0001bc801a01c6480046080023b09a9748474080120d0fb0dc8126080a30900e05880205f3f98005404bd900078739ea0001cb9d588002603280c00183db48400241460a401420800d2114e8608020033b60004020f8e000360802a9d06d224801410df0c0024090c4400d2439160001608002e301cf5c800c08029a7005184803c15a08c01d608002ab4f406880820c2e440026,
  0x80730d009bd48018080042706c91480040800fd1001bb4800c64dc7c0036211c38000c94d1300030080064901f0b080241db8a800060800251173694802a080325d05221880020800c2501e79c80720801ad5001ca0802e080391d01d7e4806808008f50a5764800a07a460001408026c90009288084080510b00217081987cdf0000ac01e078003c080065b00e3d0800c329568009808009a33d590880122fa32c001602851800a4497ad0035890efa0001e765f5400500829fab0000a4801c081d04d001c14805a080122b0d2a08806058f878002a8f963401ec1064c401320af818000e08011d115946c801e08013f9003910802a0800eed0031cc801008005d101d5ec800e22dce0001e0c244c007c0813b6b00294c801a0800c770e6dc8801c0802273055e0080621648c400ac343dc4018e073d98010e080457f007544855e08000df0182f08046,
  0x800335016058805e0824ee900015c800808052bb0015ec801001b3fc00540804e1900c9b4800608099ad00a9c88048080013701678880328be3040096081883b000fc8801808002dd037808800a08028030341048060080083308c94c8002d35e9000160809bb70002c4800808002690d2f4c803a0800017080002f3e9f41011c08023e30090c8818a08091f10068dc81aa0f31e0013408023f9000aa8804c080348b007c208428425710006608267110009bc801008064f100111c800c32fbd4005683fe60001608009a300f834801e08006d900f2588036bf126400240923c4000e0802a6d00f278803004a1e80042080d2bf0014ec800a080030105b6b080025307140076080185502f88080020812ec90044d48072080177b02667880880801591001ab8805008012c101e84882920800a5700408c839206e9e0018406aab800440800fa3001cd0802222a0dc00320806779000958808a0802a83002cec810816700c00f0,
  0x8000a30450208012069bb4003a02a288001e08000e504716c800c0804a89030c54801e08073c1002ec880380e43c800540801ab100086080a83a79b00106081556b00101480260800107043468814a0620d401020800d691773e0809c2e5a48012c06607002b80801e2b0015e080fc18c0880052080cb9f003d8c802c1d035400220800685086988806c0d1b50004e7cf3a4004208761410001b0801234ff5c003e0814495000c7080941ee298003c083d6510003f080020800a3d0027ac808808000a32129c480140800eef0091dc80284ed02c000c0612fc00de104e50003c73870800120591fc00840801bd9009294800608002cf04b9608084080183b001578800608003a937158c8050a44fec0022329508006208008e100c54481180806737014f64803e0820b9f0009b8801e4895ec081c0ba8cc000a080219501a670802c08e49230000388030,
  0xa713cc000c274e0c0002080208901193080760801391003a748078059d9c001e0919a97000018800c080079d0066c0806008000d3028500801e08014210026348048081505f0002348020a29aac004004c65c001408c3b9300002c808806440400240802a970c1e6c81ec0814be7001efc8078083d4590001ec84f40801d9501e33481260ed36800e2080041b0083f48012080e1f70005d0802c0472180024084fa2d000290800c08091d90002f8800a08011271210ec80180488c4002c08087dd0004648046820dd0001a0d1ddc00300de7b400b4048ac400528e9fb0003008002bdd2ecd080020808c39001d148028403494005008060ad018b2c837008003dfa84fa481be20de60006c07680800280829a53000558801e3104c4007808030bf006bf4804a0800f430073188076080016f09a77c8062198e4801b40800b9300a260810e14127c002c17d1cc0006,
  0x509bb8001e1368ec003408004bd4d592c802a080157f019e9080241854d8018c030f90005408002e7914a4881ec0813c93000e1080980484c0021a35541c01f208003cb005c88803e04a704000408001b702eb54800821d774001c080110500542480140800fa363bdd48012080065b0075b08084479668001822d0c8000a0803623001224804a090a79500001080b40837e6100018881540b8260000e022bc400c60800e750468e881481816f800240800a8546fc20803c0807d1d007a28803cb57010003608295c0024114a5c003008038e10012e480320aa526d000008832a129c64010208002931857e081e008006df0e5f60803017d1c00052c8490c003e08122e7001fa08070310d40005a08001df00ec64800e42c37000b408019970059088028b55d98005a1c3d64007208007cd012ae0801204419c005a1795f8001e,
  0xcc624400460800fa108f59880bc0bbca00040080010707e7e080de0435fc0012349d4000740800b65198238807e0801d5d03b534800a08021fb06f19882ba0374840012082044d00091080b2046b0c003e2561b000a008019ed000ff0812e080013d00bbfc800a080035bb357a0802a080006b03545480a408096fb0001c48040080026900fc0c81a0080630500028c80f6080704f001d48815015e398005e081a3050013148054080184d005484807a17a160000a296e2c001e080007f08001510b26b1002004573002a008047c30035f0803a0801f5114a06c807805c19c00440801faf001bbc802208071cb0146a081e8080169f002f50800c08013ff00279880060f823c00340818ded00036c801201a9a00032084a6d100008c8022080dcbd000a0880967aa03c001808022c005c0944bc00a008003f101e30c80781c472400301f929c002c803e1c005208003e59d7d188068,
  0xb5d9a000261c0cfc012c08052730003048088b6d2c401f40809d27000f74804804e41c00726dbef0001208003c723d2bc801c08036590481d4801808fdbef000054803602c8c800480800125078ca8801e08004e129717480081dd9dc003410b33c004e0803581006d98803817e6a803d801ff280142080011b1735a481f210c5900002116f0c0022be9ff8001a459304005a08217130002808064080b6a5005028800ccde1e0000206f7f4002808064ab00072c80c6043a4001be08023450010fc8042080074f019e40806c0815d69000448807002395800aa0808d5f00052c800a0384600096daa05401b808001d300b12c806083c94400f408005951a9c7c82fc08005f308206c80880804919000dbc8018487dac003e0801a89000d48808a08022750286c4801608000c701fe78802c08013d9000bb080367eca4c009a08000e31913d08026,
  0x34a880020455608005401ef40003c5ca03801bc114250031208005d510d6ec80100a2c1ef00000c805a08010850054488056080b5990005b4801c29d6e4001e081047b00049880424cefcc0050083ea4d000074800ac9f48000387a32d0003c0bdb7800d008001332fc748806e299e7c01f87d1cbc008e1fdcd000680800c8326ecc080040ca2a8003e05d26c00880800047080019106956500364595400060081981f000780804e080b57900015c82000804d59000604800a0800095067a70802a08186d10002ac8026080d9810005f080fa3758ac01ce32bb60002a0800b1b11ec74802408002b30d24748032080059f02eae0800c080a1c50036f8800a0800065d5cc3c806202927000647259e8003661653c009e0c7dc0002a0bd304004e03e630026204b8c402ba0808065007378800c080013d025c00801c11e6080054,
  0x1f54400e40801871001f5480b4080021d00e72c8058080028700950480421828680056026f5c009608004e10af46081bcbb41b8001808000c7030f6880060808047002e248028080ce8f00309c8018082929700006c805477d30c0008086538f00008c800a080004f080015b041821002a48c7d4002a08017b3000e28804a08000b504158480460801105001ae8803e045e0c00400800b29148644801e0801d8900396080080800b7b00bb108280080002b078f90800c03c8b8000e080673100475c801008014e300108c80a8080815300375c818c08032ed07494c803c080004739e7b4802a47821800200802f4d0082a880d0080009d37a2f882b208622ab0000b481ca080149f004db0803440f038004408425e1000080802208012b502094c8024080e22b000b1c801e024498004a080ebed001e94800c0804973011234800601ae000018081ed8d000890802401b78800220801327192a2c801a08006a1023230801e080019926acdc8016,
  0x3ab6580196081782100009c803613929000360806e2901fd94802a082cc5100015080740801b2301f0b880180806a2b002f788046080c3e300492c80300800b3f807864806203fef8003c50ec90003c2afe6800184dff98002408b6a000300800d03028c40800a081d95d000354800608000ef057660805422ad48006e08006a1c71a74808e01f680030e0800dab0025b4810c150edc01e2193d48015a0821ca7000ccc805408005579952a4804208fff170000188006080009702d48c803223f54800b20800cb93a2b9481b008002c5040284801a08001d30a1cc0808e08074b10092c480780803f8b00489c80060868eff000198801408000e503c800801055f9200008080022d080028d020091004205555c001e0800b111d55708046080071f0164dc803201b7a0003c0807f3100bc18806601b9040036c611b000a80800955361d6081de080004f03807c80a80800a6f01518c809001b48c026c,
  0x800151080036d015379002408133d30005a0805c08002d701d2e8802e08002811b2e7483068bf200002008008291285c0800a28afac001a08002513bc608802a03c094000c0809f3700239c804c07af94009802ce7c0046080002908000e5570c4902f037aff8006a0fe1b4005058f3540096052288009008003fb03f50881cc03e28000741ffec800280800017142968803c090ab00008290440002e08092b9001b2480443b5b9400b42efe5c00760800593020aa880184eefe801341f49500010080015190a770800eba1264002e0802149067c388042080fe69000bc480260807bd300134881ea083ee870001d480a215a65000681df9600072284c5c01aa1dba4800ea0805d41004a8c801608002510507d880cc03cbd0002a081f511000e4c803008005090078248002803e2800280824fd300025880721d7fb4004a59f9900294,
  0x4855c000220809aff0104f483623c8338055808080a5001558800a02601c00440553ac000a70ad7800120831cc3000174805408010fd001f748050b04f040060080069d0088fc8016180000b080004f2da5010018cc35700056711254001c02697c00147533f4002201c680000cc778c80042974c1c004e08004fd003108800c081df450015908098080ea71003100800c08367010000f8800608003fb01c5d4800c07bb2c0088080259d05dfb4800608001c908004c701bf1900540800035092d0080b601df74001c08012fd002004882e080c18b000900803c0805db9002538806090d038000e094f8e500001c800c8ebc3400400495e4000c01c23c000e0804025001a20801008009050f6cc08008588290002a05558c003a01ad7801260caac4001e8eafa0004408179e10005c8802808000c103586880200828a8d0000688024080c4a5000200804c,
  0x21abb4000e094e700028022da000fc08145cf0002e8840e3d0e0c00d805d6b400fc0932c400021721200006080075701990c80421d3bd0009018c970002408de04300003880e405e12000b29bcd3c00a408008bd159bb4818a080f637001620800c08004e10226c8800e0808dd90023a480060801ad7003ca0800c5265680034082f6090003608030144c000038a30510001801d4a0008208549c10002c4804220ede8000e04d8f400842a2ce401507c197402c80a1abc100000c810a0309b0010e085b4b700004c824a2ccdc0003029e620007e0800283016a7c8018097164002a3eb260000808000b501745080760800b65264bac800e0800529005008804e080150b13447c800c04634c000608006d97258a88034080069d063ea0801a080001f152ca48010112fd400e402ba7c006090db540182,
  0x1367e400a00800cfb7f515c81f23e39580104080444b0252208042080067962966c81aa1f583801c2080004f2e203482822494c0006008016e5023a8080187c7750003c0864973000188802808022670007c880066fe31c006e081506100106080a6079a1c0018080bbcf000aa4803208035c300ddc08022065db400120800655025878801e200ea40054080e1ad005694804e0800bdd02d19880126af11c013820fa240084021b64009c08046e50015cc806e08001d308001fd00dc7902d00800089045b78830c08c07bd000050807c466c38004a080010d08001911474c500a608086870017b880626b02040132080f42100097080400805cd7000390809808294590004c080460283a400240369fc002608003290050608052080022d9bcf1c8026081810d0003108070080017f279b10800208003f100e5b4800a291618002a088bb5b00002480069cd7b8007227addc00063d81c8004e,
  0x84aa770000a88006081087300138c803cb23f140006096903300001880361347fc00360801d211b6e70808408000a703eb388006457644002c179854000408854d1000144801808083b900c3fc8012080068522111880262aa0fc002843a514002402d2c400a41cd174002202ffb8000603c36c003e080015d0ce77080289a2540063618cf54012009200fd00002480420800029152370805402e78800500807fc9011b2880960868f400460811a55001dd0804a080078b00367c80100be6ec00a214a07800500800e9b5783988052920b8c001a08016150075a0803c0800f59001fd880240800c0b02e7e08012027b24000a0d1a48009e08004ff6c7bf48012da0128009c652cd0002408024df03b6788058210948001808079b7018bb880122309c4002c0232dc003c080044905509c805a025cc00018080336b06a7f080a2,
  0x6a8680005a080d2e300317c801c32add400020800a67009df0804c02bc08000c080011b080031d0117610062080b93900022c80220801a0309658883440612d0015a0834240096081c4930007508012080aed1001584804408002ef0d8bbc800c0833985000644801601e480003629f5bc002c081122500013c81748303bc000408ff42700002480560803533005560804e7c069400101647540002dcb220001e08174b50001048082080003d0e9160826004922001440801a93002a2883ea88cec4006a159a5000180837ca5000600803c20692800180806c2900139880740b3f50002498db18000a0800119137a54800e0832ae5000058801c080bcf3003540804e081539100021c805a080076d00519080082fce60006408020470012d88018128898001a287ee401300f09cc001208004190096f0803c2c5b78001e0802683001eb4801408001af0ad50c808e,
  0x804807000d64802e08000a7080010d46bc49000e080c8e700166480060804409022ab080169ccec40014083c3550003748060080425b0101fc80040801aff08769c80f248593001840277f8003e0b2e4c004e0804955002a70802e0822bd90007a4805c080099b03cc44800c080a44d0002ec8088364be4001a90ec80002228b744002a0801e250f18d88002019e14005a0812373000d10810c08046c700dae880b608181d50001ac801c0800bfb721f8c8068080eeab0000f4835a13aef0002a084c58500004c82b8083cb2d0000dc803a08086b3003fa8800c0800a3d004ce08002dcfd3c003abade48000c080085d0a7eb0800c08008bd030888809c0802db500b7c080c603a46400ce32fee800d807109800221bd3140006204d380044080240b00103080460801b7f0016a4800c08ecabf00003c803c0817ce7001194801e6d5948004808011e714db58804408018670ca4e080be080e6290007bc82d2,
  0x8027af00b8d0805808008bf030c00805a08003fb39cf24802c08045a3030f0480d027a9bc00e618174802460443d400401eb1fc001a08027b300b87880d008026150aace8802408000e908001070458a1001e6277140054081b00b001794804408018d101bf1c805e1000017acac2880242cf01000120813685001cbc801401b0d40018080267b001a448034080890b00075c8042080122302b728817023bd98028e02e72c01c2080aac9007ce88028031d2800ba53ea3400200800773007274805408003d75a1fc480460803bcb0513f08030080010d01c590801a08097cd00d10c802e08003cb256560801208029e3004b9c80242a5244013a080605301be0080b26a881c021208005290220888030080d62d004688801608aee7d00003c8014080850900085c800a0800445434a90800c117fa8005a080d369001c14804804a3f401e6059ad8042601d4e4003e05bdc0004e0813f6d0000c48048,
  0x847aec00842569ac024c65962c005e8dc07800380800be93b43b8804828919800fc08002b3027440847a192454001e080157d005e108004051a38000e0800f170d93ac80220803f3d00067880120800025153eac8030028b9c0036080018d0b82d88026612efc00280802b690977ac800c1aaf84001408011a7001c6480787606cc003a08003ad61aaa880b4080069d04b870802c080037101a918801c0d5180001208003774f4e4480184a369400240803f7d01b8dc814a0f825000a8024c0001b840541003240824b8700014883a8038f780004080040700d0b080020805dfd020fd480401490f40002024a18003c08092030018b080520876cf100005480260802f8100190080400800d3d004080801a08001bb00b5f48004080125f009414808a0890cd70000308026080215b00e524802208007c30a7520803008044db0051c080020800cb3007054802e7c09200098,
  0x8005d50057248006069fd8001e07ecb4004802c8bc007808304330004ec8068b6951c014a0b8cd8027608dd12300001c80b47f5644010808037d500bd34807045f114008c080226300a1a4828e080316d00aa9081080800d1300128080100801af3000ae0800608005ad00e31c802a03ff00001e048a8c0006080009d0264788042080139d1531bc806008071d100120c801e30eaa8000208007cd131c8c801008002f504a73c80060f361800560803bad0048bc80b801ff5c001ec654f000aa258b44027a08016190143588032023464001805471c00100801a7d0086648036080287500f8b8810208624550000b483b0080096b00c82c8028cc8b1400680800d4f00ec9c80667d7d28001c080e63900174080ae1c69bc0012080037112354080083b86d0002a08001af0174bc80e408081890008a4800408005cb012384801408006c503128c802e080474d0059e8807a,
  0x80108511f860807c5c8818006e080ed9500016c80ba0800fb5003d48834608011050064ec80f8167f7400e802723400321d27f8007628f6a4000862e7fc00880803635005d9c80f00a7f67f00000c80b408000c702c24480d808008f565895c80861526f800220800ae50075fc801a0800c3105ec60801808ca70000a0806db7000864800e0801ead004cc0804e082b2b300008c800408012c100131480c61dd15000260980afd000014803c03a5ac003008005d115cc748060176c8c000608010790425e080a2030c4c019c0843d1d00009c8060085d21b0001a4806289c4a002e608002b301ea8c80720446d0004e0800db722619480500afa740378352d0c001c0800199030384800c08009c703f96c80ae08019a3063138800e4279dc00244be24c0046080004f080018d0a2349004e080236b005cc48008249064004e080821f000760802a022cf40082081b257000168802a,
  0xa7b278003601aa9c0032080013708002ab011099000a080033d0800427008245005006a5ac001008055c9009ccc80621603300040a4e05000144f2328002e0cda4c000e05bc10002e081313b0014f48032080020900bf30804c080003b2160a8806e21341c001e082c20d000160807608014b10ca4ac811046009c00d008058ff0005c4809808003fd006c2c80f43bbbb40228029e8c037ac5feb80018122a5800540820a190005c0800a08013670e54f48024054f8400780800eef007674800e080857b00248880461800007d02e7c803e08007cd00d7f080d00801b3b009750801e0810f7500296481b00811da100279c806208024dd022ed0801e11fc840016100004f1b2f888026080041946775c8024081adef002104805e081857d0000a8819237d28c002c074e84007e347f60000c0ae67cf00000880661fde9c003c80d4f4007e07bfe8005208006df00f06c8002,
  0x80618b0234548020cb9c24003001b85c002e0800067080057702dd39004a08007c9009554802430982400c4080187d01e4748032288e80017205c01c031810920c03c67595a00054080266f0981d8801a038e34005e080e287000408801a0804fbb02acac8048080095f0022c48096c487b80004281cd0000803af40004208008cb1dc62480160804a8f029e50801e080d265000fb4801808002c5005214806e080007f080042504109900120846f8d000034803408002e30404048072047e980020043058002a08045e30041a4804208004630800745004541009c1ac4680036080614b000cf480b801a63400380dd50c0084a6e76c00480800b7b02b36c829407eb0c0546080092b41ed908084080038f1dac58801008003550a9308801e080463900c1d48018085f76d0001d4801208009a32980c8807846c1b800840800c2f002640806008017091a0b80802a08009a98cdd44801e029af0006c,
  0x800161055d4881901cf908000e080157d128a348028081eeff00150c804e025b000020084ec000887f82d0004a3298cc001808438170000f4802883e164000e0815ee9001a8080066b071c00340800b1500729c804a080043f094aa8803c0801c81020b00800402ffe8005a020cdc000e0800139010678801c080d4630040b080449747b8007c18c570003816d800004c38f448005a0800035080008b04a97d00900800119080011b02d57d012811e5dc02f8087a8bb00008480605a594c0084080c8db00062483fe0800a6f0aa030801e04c8bc0064087f9b5000054806204172800280819907000318801a0802c0f02951c804002f1e40006080014b026ce88014080490d006f108028080d04f0005408018080022d0787b080240c0fd800147c726000bab4dc84004606b22000362d0bc40006ba01c8002c08002690dd4d080249ceb780022,
  0xa3ef80028080015b06e8988012036c240086a88828001c08157990012c0816a08b743d000034800601c4e0002808002b3130e908074080038b037ec88006080832d0015a4800a0802b3d0345a8800c253a70004204704c01aa0806c730008588050080e0b700180880100800e1d188d78803e052afc00bab79cc804020736840298082715100015c80d401ccdc003011a89c000c080078d096dac802806327c001848594c0026080514700fef88088a9e198005c0804d9b001400801611c43c00b45c766c002407e534000e0a08f2100000880103f490800840800053080010fd5606100ccc7ffc800780857ef5000288800822f7080060218af8000608045ad016654802808004250cc77480269b07e0005808003b300f0f0802003283000fa080dcf90026f480a2080082301c3f8803c080ac6300abc0814a64bf6c027eb49eb002c4,
  0x4d31980010080836f010a88801401d000004c0800d3f57a1888044b8522000ee0801c810642e480120800115017820808c556aa800240808ac1010880826808039ef004dd084a00c1bd0007c08021af001818810a38a4ac002201c9e0005ad89fe4002a08004a3028ed8801e071afc0008069cdc00780fd5bc0018080014b080036d00c28500240802b69005b248004027654000c0800be9005d6c80e60b71ad7000008803a46a97c001a0804d410372b0800c080038f23679880a20814f3b001804804e080037708e9b880f4028fb001eec00f04066406fad40134080590300029c802808063770003cc8014063e9c001c391f5c003c02cf4c000e080044300a420804608a5e710000e480120804cf1002cd08006a2a194000c153b64000e0e8f10001c0802c9f006468803e0800b65045b24801c0874edf00002480060cbb080006024b4c001a,
  0x872a9900007480a80800aab00257c80460806b0f0091e0800c282ac8002c0801b7f002b10830406e2f8004808037a307dda880060804285028eb4803e080085d007b70803a14061c04340802c230007ac81f2080384b00ddf08048454300003608347050003ec804608009f500cf78801402f3e0004231de2400b80e46e40002080bc450016a8801c08003b900f990808408000fb0800101081df9001e08000d308001cd04a40d002a08308ab0002b8802008029ab0159b8800a0801a4d093aa4805a0239d0004208002c50232bc80fc0648cc0038080159b03ebf4808408000831f960482881bf02c020e080229f001e9080603f1fb000a2080473500f39c8032080de1900275880dc080b6d7000150828a069c640006456f1000460c2cac003c081785100009c80185453640012080562300d098800e080184900099480180399140070080c2cf0003848080099a9ad00001c8022080018d040bd8803c08020650009f08014,
  0x809f2f005c78808e0800923321ccc80381dbb7c001608042cb00042080140d5e3800841e365002100807187000530801c3b260801e201b94401f2d8d8d000b41cc02800ae0800b7b0898ac82764d3ec0003a12b154003808012231b66d4802e0800167064800801808013d5006b70802a0801c55003ad48062115e98000604f8c400220800827002208805c08004b1003e30805208039eb005f9480c6080100f006180808a080010d0c55a4802c0c4b040010b9d99c005c083adab00008c8046080009711d0f0805096b450006c080021d0800293060a79004c099420008659abfc00be4b178805d808003a102378880f60810b83000154805e0800fd10042c080080800c9100f350806608000b30750648046080062f166d888018216a980006020c640060079eb401440801e8902a114804e03c138000808003b3030728801c6a73100014080059504ee488006,
  0x3d738c005a3a16e0006c0800199080062f008ea90036080b1d30003dc80c605ce70003c0800f593c55a8803a0800a490022ec801e080011b050988800e0803e1100e32c801e0800e2f0519b0802e0800067080007105be3d0008080815f00091480d2977a40004208013ff000e2c8078c9307c01360802e9700066082340805381004ba8800e0800f5b0de9c480160226b0005602bd5400220800acf019a408030531720000608000a3b27574800202d55000541430c80060080160f0387e8804e08184130019cc805a0831a7700080881301dd3a800440805fc5005a50813697f4640032080011503296080b80801271001cb082f40a87c80480ca1208001a1c72fc000a080015d05b8c0800645e2ec00261a53b8006008000bf01b778803c046130005e0800061080025702b6a5002a0801a031373a08056260d04006c1f8f8c004c08014cb0065348026137bb80082080036d015f24806e,
  0x800059050a8080900803d210068e08082080074f02a00c80321b38d8006c05dca0009001d300028e2189d4005a0802c57000bf08088098fa0002408309f1000078804e08107d1000144800c080e657003ad480500cecfc004608002dd2c0cb880da11131c00a004ba5c00b0624fa4006a080033501f9508390070a7000f20801e8f001b3480040bf97c002008002bd015e8c801c08303bf00005480380800c2505b8a4805e177ba000680812e2f0011508058d151a000fcb0ddc8001205517c000e021d58002417af2000720fb4740006136910000c0801a35002a68800a08235cf00060c85640215dc002602fcb003284a8aa0005c08888ad000118805a28a3fc00ea080046901dfe08012080ac8b0025348006042af0002208001a308001d302d2f5000608000e50ad220802a0812aff00012c801e08000df0800269078a51003008004a91b6db0800e,
  0x4d2a8000408001a3cb2860805a0807cdb00420c8062339c580174081b775000340808a08002b35bfbbc80b80806d31005694803c080115901d6ac80060370c8008a03f4ec00548e497c001e08064c10075c0800c381228002c120190001e0802cb30005d481c698b1b8045c09570cd000030800c01e52800a8045e58006e03d424000a03e35800482fcbc8003054af68003845948800060800b9b60d13c802a0800b03001d98802a44c41c002e081877500025880b6080b69f000b2480422e4ea8000c08002f552c1008048080401b00205080ba0828ba700011c80040803e0500087c80200e903c002e1dac18000e080016718eb8480720432e8014208009492b90bc80900800eb1008d3c80500800aed00196c801802a5a400060815c65002b78801c0c1860004e08008590eb17c80aa05c8f0003a027a2c00ec09b7b1300001c8072,
  0xfaf68000c0800115018d8080020802cb70025b4801c4055c4002c13b25c002e0800eef047a90805425e9a800560c4874010e74392001f60e84ac00140b4ac40042080052901e248801008001bb285af881580808ad10005f8825e075394001c0801d7b0087cc802676446800307392c8001608001850300fc804e762090004a0800a3dd0b11c80420c61b8000a057744000c0ce694006e080083f16f990808208172c002a630918000c0492c001023d8324018201d8b800100800355016338802630fb8c00c608140e90008c08058096b70000c080008301d62885e8080373f000468804e03375c00202b97a40012080dc75007af8801808013bb000ea880d20800d3f099c2c800a08002e7059f40802c081c4bf001118807e0801d2100223480d802e874001c052164001a080306700fb30801008002510e8ad08044,
  0x80630d00ece88036540abc001e0800355029430800e080052906a51c81b0080955700022483840f8a7403e2080be8d0004f8806605d1ec0054080f2b1001aac80260a5523f000008803a080049d9900fc800208340630000d0800608018a7003d6480160800071483078802008007617bf748801655ea5c004e08007377b49508008080028100974080a01bfa8000a8071e50002a2255c4004e06f6c0006809c4c9f000010808a080034700544c800a0db858001809172800181aeff8000e08e2bc003a080024b1a7e58829c0803eff0007a080a04049a0002004e160000a0c4a0400080d966400400813483002f04807a5270c80006c21adc00820811ddd000ac880080adb5f100000880540800ae7003f40801c080028705cf58801e08000fb0b40b480e40f2e4400201ed2dc002846620c00c87edd6c047208002bd030600807e08006532cd87c8036,
  0x3745bc007a0b2718000408007511c077080680812d870015a0807e01db0c00520800b11007f80805008000431c1ce080121e818c007208002a101c9b8805a053b3c002e080017508001cd00cf49000205b324008401e4b4036673a830006a276234049208000c708001a302b5a90050080012503bab880467f7e14004267bc4800ae081268f001c2c80240801de1041f7c801406b6bc0010165f6c004803f66c0002080160903b518806a083508300030c802a06c9600056166cc4001e038bd8000a0800db73359f4804808000830459fc805009a9981000014805a0808f2d00b540800c08058d5004a98801c083b46d000690800e172bbc0004080cb650011ac804808002e75d087c801825ca6400566c52a0000c0805d650031b8800c08000ad0295f080042e198800a40807d1b017e60808a080003d08002a103b2f50066320980001e184e1400dc087bdf7000054802a,
  0x8005571f90ec801e20000030800029801081401a08474f10000948060080007103605c8082d8c528003808003c7080089f0047190022022e6c00e4080c0d900264c806c08068630010a484fa0800265080089b008741000a08011471e2cac8012a07c2800420203c4003c08001afb070e480663195c000206000002d7a9b6c09caa6f980010080abdd001cf88018296868000226b6b400962afaa8001e03bd940022080026b0a3428803225aad40028080585d02865c829a080010d07dfa080140800821032668801e08001b70c61248012080753d001058801008004c7014dd8800e30bdc4001823a6ac0012080305b006298824408001a300dd4083ba08074e701097480ae533af00146222424004c080009d04b12c802cae028c000608006173843e8801c0852291000030800e0800481200eac80480801877076e048030080157d001fdc80300804b07005d3480040800a490bec8c804224c4f8005a01db14000c,
  0x8018c71ebbb4801c080c3850006b482421a9690041e02b9ec0146495958002a043754002828458c000c3795cc006004ec3c003065db7c001414243c0066234da800340a0590005626d23c0052080018d016bc080fc0569e80008d40198000a08001e77a0db4800c392d8400060800dcd0238808048081a25d0000f080302a351000de0834bfd00029480960801b4f1e08e8805c082d1010004d080486e8d600018080042755ba1080b808000fb017f4080e608004cd0225f481000222b400140805c51016c04809c0257fc063c08001910331e480700a61ac0032080015d0dec08804e0803f59002594800a08c3e8002683041c000408009fd09b46c80320800ce3053590801c01bcd80054080594501f530805abf0a24007208258310002e8804202109c00683e3fbc00280801feb0026f48060080175d007cd4806c,
  0x800e1d03b38c80c6080015108004fd00c869026206810c0620080902300b39c800403777c003251a148004002611800140803cf100c890800c08002f9018c6880180803b71003508802843def8002c0883dc50000408070030a20000ebd0b840006080475d00a2588018084cb7f0003b8801e3bb3040082080b2bd0002b88012080993d000c5480320800515537440802a041e340010088184500003c806607ec000066089918b0000fc802c08b98eb0000a480407d664c007e0804b850071a080060cf81c021607afe801945eee0001b008088190077e0809c0e2388008208040bd01962c8062041f60000c080d979000848800a080015b08001a302fae5002a0800eb700afe0808c08007cf077dc8808808047fb00ad2880b6080c54700076c800a0801795050a78811c02804000726b4b84001608036d1013fb0804a08003a900d2f480b808000c5080074b01a7b540060800ddb002d60807808018130041d08032,
  0x8099bf003944804608003f101cf988002081967500013480e208006ad0b0e80800c55fde8006609b3f6d00000c802a35f268004e080425b00555c80aa08c62fb00003880b20d364401e20800133050570814208ba51700006c80ea0800c61001758824e0800e1702d704802e08013d900a3e080320b81e03000004801002187c001408031b1000514804679c45800320800061053b4c8022081997b00030080140a84e8000401b1b00018080dd69005a6080f00800565004440801e08004490e8cd482420800c0b307000802a08007571cf5dc804e0800257048df080360398e400649de2c40068080187f0873a4843008005db029874802c08001f300bb6480b208007f70086d0802a0aaf1c004a0800455012238800c0818a5d000af080c0080033d00cd90804c0801d3f0a6818800c0800d4f036240803e221f0c000613c168001608000e54253c4800e2473f0007c0809841000468800c08000a708001a50916e1401e2cd6840068,
  0x800cb32912a88082048804013e992e3801700805539001af8803602c534004e068830009008025070a02708148080074f1f18e082b4080085d0032688022080048b0b1444800e0800e5d216ae8802408005030096d0803c20bf5802200612a80038baa7f80034080015d01c5c0800ea06c1c004e8d6628008808000fb104bc88006080485500789c8006080d9570001e080bc0806745001138816c0800f29003ff0802612da2c034608007c93265c88002ab96a4000402cc1c004408013eb00c074802e0810003000138814a385224000e0bbf28010e01bacc003a2ed71800147ede20004008035d50074a080120802f7d002994804e08001d36ef0a0810201b1bc015e099038b0000208054080fff100086880420bdadc02d026757401c809727c000601ffb80040043db800240800071022dd0801e02ea040032330c70001e,
  0x3d2fe800180800c4100275881bc6f22c00066080025708002f900af6500823c8bb001c208001e7014154802c08008291231848010668244002653f0680040a963f8002405a120032a080392300122480ba0800f31045b8880420527c4000e91208800280800455006588803208005a702017c802402c3e400ae08005bf0182608010081d64700078080501c2fa0038408008c3090178814e08012df00291c80140cffd40012023770007e01c9f40004080051752413c803e07975000d805a64000660807f310002b4806a1642e0001894ec90001e080110b0019a480300803a0300236483aa08004fd021500811e0801bbf0dc8e48072080d9eb000de08006080a0e500072c80421b0b70002c080aa5900b8a880ba96eb6400d008002f92e272c80023db9e0001c03dc38009208024430055cc80040800b1b167bec8048161304002a08c91e10000188050,
  0x83abd0000e36f134004e03f02801c0080003d164bf8800e24f124000a08022f700e988802c0532100150289c70000a08011a705f4cc801e2b17600086128d0400ac160a1c002a080042522f008801404ce800088122c10009cc42be80030265d880032080032b0a14c480520b109000080657400010cca4a0001e3a554c006603b8080054184530023a03d41c00c208797090000588006024904003aa51e180006d8c39c009823a6f400ae2505e001deccfb1c00260800f7f02406880d0035268002c08312e90000e0830c08074e10017a8813e023294004608126a700294080842b8ac8001208036e307f92c802a22c8c0004208005271628ac800c01d31c00300804a8f0007d4803c08006071695fc80060800581016140800608141410005dc804402409400a2,
  0x1564dc002e0805399003b8880080c5c0800be468fcc000c0801a2d179c4c801e72c1f8005008024f50732f880340801e07005760800808129000303f70900096c8566c00be06e0b803a843891802ac02a96000380806f110030d0806c1bb0080042080100f00bbf4802e080002b135d38802608006ad13b98c801e451ab0005a080762d010dbc801c08006cd00af14801408001a50800259008aad00280907a400bc080ce8f00554c805a080332f016660802a08004c700ca1c800c16c6f400c001ea04001c080082300edcc80b0080fa9700476c802a08011ab005ac8800a05dcb40002d0bd70007e353abc000460867c00240800c5f0124a4800e098318002e3a217400060839ed700006080501a77c00058036bd0002606951403600cdf88b000004821649fce8005e155f94000801c37c002a08575930002988094,
  0x8001190800611019ff900020800edb06bd6480220800aab05349080a408018b900686880ba48d5d401f2080141b032ab083780800e6b0037a0800c0bb5e8006a08005fb069eac8078b1dddc007e08051f700a3088102080107902c694812c08093d7001bcc80300804e1701f7348030080642100921c803c033fe400840807a4b008f34801e080f0d3002df08030080078b13e8d0803208065ad00055c80ba081162900044880460822b83000264806c0805a950186cc8042080031d05463080b00800623003af0801c08058c1001cf88008080026900a4d880720803455000fa4809c080019108001b7016c9d0016080161508f2e0804e085bee30000b480a208004a9693000802a063fcc01460803c0d0242208552576974017808012af0dc98c8006080005303cd80802c01b178004c01cdd0000608006d9018984801e02fe68000c08c1351000030803808069c101fac0809a08008cb002ab48078105e340024cb1bf40020098b3f900001480040a7b8c0014,
  0x8008ef38873c80400aee4c005a080026908002b30446e9004a101d4c00843652e40036180f40004c464778004e47b1f4000208018fd001e98802e080b6e3002ea4806804d4dc004e027d40008208000350e0fdc8408080210d0cfa1482160800161dd2b00804a0803f3d02eccc80a8b824dc004e08005e7007e80823a080098900c44c803c080fb0f0021a4800408010c100f714806208001a5012868802a0d1fe4000a0801223001b6080300ae600001e080011b00f03c8030083bae30000cc804a08003df082bb0801c080001723f3e8800ea87f34002e0801d7d0023a0808c080022d00db88803a02bc5c007a1549600012081411f000944805208004c700cfa8814c08000890b3b408160404b8000320c19869000004818408026b3005cac81e00a1a0c0006042378001a080011b01ae9c80b4080a0b700299c8036080139f00d640800a0715ec0036144fc0000c2d71b80018,
  0x80004f1913708074057ea8001e0808cdd002ec480160800f4f009d80806c080250706bb388032068bfc001e03dc5800702f2a880008362c180018061a98004e08000bf08000fb7c7e65005a08d1ecd000028807601ad6c00183e979c00e4080434f00477c8008084290b0001e48070b19054005a0855bfd0002d08026488ef4007008013271339a4812e758308029e08097f70003b48044082a3fd00006480340800e5d008de480120800e0906a9c8804e080191500816c800203c4d800b40805449000b90841e07886401760960f8006a081e7c001a20d500000c0801d090030c8800a58f704002a14ad80000808010f13b5190800a125724003801e904000c0bb814002a087f4e7000080805a0800bcf00357480280847b2d000414804e080dbcd0001e0805a038acc001e0801e0b00c210805c080020900e548804c01cce0002403d458006e,
  0x80403102f3b080a008000c503111080843537480020080092f022af8802a6613c4008a08004e1002f2080ac080161b09646883420805f350022a48002081740100028080160800425181704805c081d43d00151c80a8a2fb2c001cbcebfc002001b7f400c01e952c001c08f3ce5000054804201d77803a408036ad0016d0808a48b1a4000a9cbf88009206d2dc004c08000e501fcd480fe872bd000a60800b6f03f53480540abf7db00000c804e08000650517e0800c0800f7f0058688026bed54c0010080038f02d23480020806fcb000208800c08005d51a8b40800a0800a5709d62c80e6021fa000f60835dfb00019c803439213c000e3e9a70000608003a10058fc804e08146b900012880d22bc4fc02620800c5b04c9e0824809caf0002e0800d8b0593ac81c409a0f0f00001480363e750000780800d21113830808808001c12e7700806608088370004bc809e0805e4500f1b88214,
  0x1d9d000260daaac010c1a6f34001a08034f1000bf880c40386d00102985704012208072770003f88040080016739a21881ac1310500144280388002801c6c800260803605000434803a080022d0a264880fc08009fd007920811008057b5001100806408028bd006198812c080773500696081aa0813267001eb480500800029258b54801808002c5046dcc803c02ff0c008a08003fb0523d0803a0800f4700af8c80120568c8006008022670040c88126087ed3f000144809c09a2bb300000c800e026a380054275f50004e2a1fac02b008033b907cbfc80720800577da42d0804401eb18002208763c00380c8474004e472168007008002690778f88044198a30002a17686c002a0801d3f12d02880ac0800a8111055081c80800f0d160260805c08088800060800d8700235c808e0800ae7002d00815808001150302b080eed0f38c0062c617900030,
  0x1c6b0003c0804ac50430f880f219b8fc000c08d488500002c80b408020c30022ac80ae02a51801920802831002ddc8096080031d066ff88058861c18003808011a7165c28803a080ef4d000204800c08001f301194c803802510c000408430c010ea2706801e61fac3400a408058df005a2c805e186d08039e07499c004c53f3f40026080011b080021d0d06b9001608003fd0092f4800e0805a5b0198d080420800101080014b01462d005e01dbb000080809cf1000400801608253790003b480240872e6300003c8014066404001c0802c35015474801808000f1064c14807a080567500087881b646f714000a100003b0800047114469008414ec800116080045d0807448070080084183184c81ca0800071214be0808453ddb8007808002e77e2518803c0a3370000a0cbb5c00780d818c007803db84002404419c002a040c200014024398004e08160b100053c8016,
  0x11a10c00840806b0500b59c83cc56b694016213de28000a19d76c000608a2b800780b1978005405bfb0003208007db001c7c8010665cac00240232bc000c0803f4100273c807e08019cf0858f0803879ef8000ae02494c000a0801073167df0800c0802e3f0a98a880303d58e800242c3f70000e0801a6b0008ec80220809e6f0048f0805601f85c02aa08005c90abbd080362e19ac0038085519300008c805a087af3b0000a080ea080035b004a848108623eac000a08007f7004488802a08011f5005d0c801207c9b00066042414002c0823323000644803608052970004a080f442bef8029a0800257009a14803e0800c5f00c418804002dbe800440807b9b0190408060080b893000700802a0eddb400181302740018080017502bf4c8022097ff8f00001880bc08149b1002e90803a3c7ee4000e0811a4d000200803c01f718001c,
  0x8358570007f4802a0801e25003a00801c05f568004808041e7015ee881520809ebf0009bc824c080019108003df00e86d00fc080834d00021481d22bf9e0000606026400a4a61e3c00ca0894d8900007881d61a534c00781866f40018081cd1b00025c8010130614001208d1801000018801a0800dc90239148046080103d01fde8801208000d308002230ecc4d0008af3e94001e08016f701056880b86759d80024ca2d80002c080a4c5002e88803602185c0192080116f0017988034080891b003c3080c62c5d94002a5591100042080013d08001f705202d020a01aa18015808033ad00146880c608004cf54fb74803008008db05aba481b04922fc01c8081ee930000bc80222b0578001a08061ff01024480826f40b000245cf1a80006180001fb94c54803e080163d002aa0801c08005cf8666b880360800329080047f007d95006c04bd2c0024080281f0008dc8060080d1030018fc801e08001914ccfe0801a,
  0xa2f48003c0800be10034e08018947df0007261e354003208075a7001be8804e0800a3100535c8054080074b006ddc82e00800c4100344480a80800c25006d5c81d6033848000a17e074000e0802285003088806a0800df3639c848032d9798001300e72a000aa08003d111365c806c080014b01fb9480220810283003e7081c2081963700084c803808c3fc002a08039eb01b5d880063cac0c001e080007f7061208004041748007e0801079007df4811a08003b300caf88354061140027c1904e8004a0801a2d0264d4800a08009490323a08026080489b000ba4804e065918002208000c5133584810408136790004b4802e08016e51481d0801a03425c0072085a0950001d8802a8f0d2c001808025bd01aa748022080047f23fdf0801a08052e5028da4806aa34238000e33a924004e6a1bd00024083e51b00018880040800199293760801a08030a903d594803c080460100073c8090,
  0x82f68002605d32c000408085fd000ccc8068080037103075480dc08005110800581006dd501b081108c000e091d300054080a6e70001888052080031300524480ae0806ac90015d8801808005d5a959d880c8580888006008001d3008dc880ba0811d11000e74804029d3b401680b21dc00320803661000860806a080067f00756c80e0080dc9f00149c8012028fd8004208047bf00d7a48004abfa14000808478f3000064805a0803565001f18801c0801253026ee0824608008bd55e18c8050080082700e114826235c190006c08004810086288050080e54b000718802413b850009a5b7d3c0036055bf0001a1db214003c05a91c003608003a1692df8805825825801ca0841f2900013c80600711ac02a40801085002c4c802c94583c001c0800b2905025c801e8db0a000020800a3d14b73c800622c9f0010c08018d1068778801e080026b0121a480e04582e40052,
  0x3c63c002a08007db0d11608030080008308000a705c401002008021b505b1c0801c0f3978008a0849bad00021c8012080a09d000630806e0803611018bd48018168c64013c0869bb10000248032080b11100035880040a8ae00362181754003608d190008a08077d5019d5c801e08276170000a080900b72c00364082f11700019880600801ab909aea8810801a8080030b13618007a026abc000c08009891223e4802e0859daf0001e0803c080008908008f501bcd9002a0807e6b0002ac8024080022d080046900732d0092487bf8007e0517fc0030080045501747c802808113ad000a44808cba1c04002a08003b9047f90800a2639dc003208002bd017728800c084280003a0f3bc4003c08020a10710ac80180818b9f0002f4803c2aab2400e60a11e001c008538b500012084200800a67064f20808c1b3a58012408016450069008068080a9430004f080060d74ec004608060730032288048,
  0x80109d00c0848108080cd150001ec80540821d5b0002dc80480802c410009cc8042080002f0800047875a01007208001fd0072cc80260278b0005a1eff4c0048080472300050c81020808785008038810c08009050296d081ee05988400ea08000a703c440806663112c0036032af8002e295644000c0802d6500a89c8024080079f04d04c805a080060d0030a880fc5d5160011a080189b0009cc803e07edf00046c1ccec00060305e800020807d030119848024046c24015a8d8748010e37a634004408025f70016ac81cc080018d34715483080871c0900013c8036059320001c080003d0537788014080b1050026c0805208002590104f480320fff88004808005bf39d7d8800450b7a0000c0817ec30001688080080404503047881d88e7da800660813cbb000a4480bc083a29d000064812a08007372db64080c00800aab04d9408002034c04010208006df28f6b880fa080035f0115bc8048,
  0x6c7b500040746af0005a0801d9500bed4805408007ed01553480080dce74000a080055100393080540230580018944b08012210000291c7e3480781ab4bc01002f8c74029c0801f510007ac80c00845fc004c080006108001750330cd00480801b4f01134c801295772000a8080bd710026d0802a080112d038c3480262184b0004ca51c0800380806493001658801c0807303000ed0803e24412c012a08003f120322081d00800dd3082c0080840af3d80010080f3af001428801e08000258b4afc80a808002f50676148006085dc710000c080740811d650001b880543c4e5002520be1b4d000004800c080249b018a4c81b610fa3800e80bcd1801c4cd49b0002e080035b0240e480369c5898000808009ef10e578801e0801acf0819348028080121f000e4c804e019e90003c08097430032b88020080067fac6a4880580800f3100a128800c13af10002608008150727c4804c,
  0x801613008c40802005890000640804021010f3881fa080321d000604813614abb800e408001b102acf0807808026cb0793e080de080004f04c374811a04bb7000380800f532d9a40801808012df00f0b0802408001a5080050901b8490022080125300c3cc803e080576d025a1880e254018c012c081231f000c6c801419535c00a825199c003c3241c40006080a5d3000490804e19c27c00780800e5d011d5c803c0813a170019fc804e08036e902981080ee08022870008c481d608030950007d8806a370aac004404b044011a0804f9100209880280807039007b78805612580400b408000c508b984803a3404a0003e08066f50023b4800a080009708002b301b3f101f40800259006c988022b06a840078616af4000e393238001e14ffe4002e9a938000380421d0002202c9c400c80e0fa4001c4ed0bc003c13431c0042080056504d658811c099540f0000108390,
  0x800727015f60802604a36c006444b86c0050080044900dcdc806c622a6c000402e7c400143a8d64013e4a72480028080101f0155b88050143cc801d80801fe700121880260371a401ec08003f5080041b010e45003412e67c00382671cc005408002830800463008b7d00100802bf90986ac8012802da00018080102b0039f080600801c0917f79081f40812dcd003268820e05e9a40012080036d00c2b880bc080021d084cb0800a0803c3503b844805a087f19f000078800c0800c95087ab08038080bb5b00964080be2feac4000c080003d08000bf0eac55005008009e300f44c80480806fbb000e54804c081f6970001d4807a01de700034080112726e8a8804e029cac00b40800115080015d0cd71d005a080cd8100087081fe09fe34000807084c0078169e1c001608002870226c8800e69ceec009c080007f085bec8030080057700ad6c800a0801e8f0073208032080195b1d197c80060523300058,
  0x9d2ff0003e172e14000a082d0bf00006080861224dc01aa08024af00164081da08b637b00001c80d60802149000a20801e080163d00168c801a080013927fcb0802a08005d500b414802a81bc48000a0801d3f00f08480f2080010100ecf0801c08021f5000d68803e2a0584007808022e5062c8480b21f57f8001401c06000285759d001022355b4001e080044500b8b0800c080004906ae1880c80801237000d5880422f9b6400160802beb005a78801e0802e9d03bb8c800c080010f5b7c04807e08084f70007c8807a0c623c014e77be4800900806a910167b8800e01e4ac001e0800175356720801e0632e4025608b442d00007880a408100e1000470801007d190008408008ad004ae88062028d5c003c0800b65197e048066080d1d500070080c40801a51006858800e16e97402d60800b6f0071f080a008004633a515080180840a23000540805008004a9054760802e06dbcc0072,
  0x801039041a9080dad45774031e08ae70d000080806a08004ff08008cb00357d0036081330f002c40802008038d502f800802a080079f03856c808a080fbe3000c08800a08016f70ab2ac8012080001708000ad0e1ea100609752a000b408016eb00eb0880060801a890078b4802c217594008a080247d0046c0802808011e700c0f080060803659002244802a080003508001253b3671400c646038001e04c62c02124fd338029a1759f4000c08001f30090c4805e93ccf00024080076101795880300800d8d79129880200806661000c58804008002a50a9488801e080008b02031c800608003b9011b20800c08092a1006198801211529c000c1232f40012080cde50043088012080017b080064701212d005a0a053000ec08001cd00b968801c080037102a180805a0a011c002608027e300848080721747f400820816a41000798806c0802eb7002f40800c08099fb00022880b40812d0d001bc0820ca3fad8001601aacc004a033028001c,
  0x80062300bba0808e08013af000f6c80363193c80060080335b000d68803c0436e0009e173fe4020461157c00100804b6d003dd4801a40af38005208000fb1fb57c801201b30000a408000c5c3f69881180800445148e788006777b9400e40863ded000024800206c4d00274080006b08000a7867ee901e64eecdc001401f63c00be8c9a48005a0864981000084803008001d300c0fc803e7c424800300802fb3086ab8801c080009d08000c103ca5100ea1444ec002c053e24016008002c5080051b007f45008638e9a80024230a50002208001670e6694805a080009508006cd01c5d9018c08034a500cc6080b696093400460800f5b0130c8801a0801cf3001ea4801808012c109d2a48028a029fc00a85f00dc00c216d4e001de0800649003864803808019310024ac808213b27000aa080892d0063ac81060804531002df080c2088ba1d00007c80c608013370b6fc080101f83600018,
  0x80002b08000656b9ae10040bba52000300802755001440802a0836139000114803208000f108008830160290040053088001e0801567054a2c810824a9bc000608008cb002f708024a16538001e11cea40030080011b08006b901374d027e08096fd003f70804808004810737c08094081ef3d00007880cc10001bb0219008032080c7390001ac801e0c7c60002e080038f00909c802c076dbc0046544620000666b034005a024ae0005a0801723005b2c801e08007db02e950807808061cd000780803c080011b080072700f079002a0223d402460805a29019e78800e108a94000a080a6930011b880140807a5900035080040682c8003822d7980024080307900605083c408051a7002cb88072080215b00654c8014080008bd9bcf4808e0362a00014248cc802ee080004308000c1388565018c2b8b4400160800a3d044b0880260801ab11cd5cc801c08c427700002480c027d314002ad6d4c000442ec778000c,
  0x80413f006f30804e0801ead005154800e86e2f8003a08006c50254dc803808015d700f7f48004080047f00af5c807a08013ed001688801c082980052e08006ad17b3d4807ad0f610005208005110065c4800208016f90354c8807c2d219001443bec9800de02e7f4001a08013f30016a88004d22af000260ad824002a03aeb00090cd1170000c080103953f4088022792c24002c49af14004c080074f00caec808008917f5000074805a08022310c61f080060803b5300653c80dc080032b03a6d4806608000c50de6c0803e066a3c00420aa2c0002423ac28007e08006df0ac06c801ca2459c006e0805f77012b488400028f98000630fdd4003e01fae000220a5c24000836e1bc001c034a1c016a08c6e09000080829a246ab400188f40ac000a080061704f248803e08024c500cc5c803c08137a100012480a808018f5000af48012,
  0x802615021c84803806a83400ae0803659009758803008000ef0800623023b19002a024b8402fa113a20002e08023f3008b74804a024f700024087396d000028800467eea000500b2cc0018a0801df903596480c80800e5d000fbc809c0804fa90047ec800608005a7b55e78803a09a6740036080395b0396a8801e08004fd1e06fc80de0821bad000180809c080f60b00589880268964ac0112024be800080340a8008e641ed4006602bfe0017a397e5400ce0800ce500341080b8046ce0023008d5ff100008082e2dc9dbc001208190250000f880547cb590000c5982b80060c06728007808084230003988004081c77100042080ba03537c000e08007ed002a7080465d07a400ae2fc89800060802e3300123c8024304cec002a08001cd088200806eddda340028081160300426c8096259188003e29e62400dc08001df07d3dc8012,
  0xb64f48007e14fd9c000601c7d000cc3977e800420a12d7100000c80a8307f5c000c08019810ab98480785b185c002c080c0470029e4803c057dac0052067638000e08009070060c4801c2396f4000c388c8c00060800fef2d6270801808073df00312080fe08029e30018f4805e645b8800ba53f07c02be08e4b8006c02af60013205574c010e080005908006c503ada1028e0808a6d000e1c80660adc28000e0c442c00600800d4f29f89c804e080737f000200803c07034800ae0801cb506a3ac804c08fe14005676b33800122b756c007e0819d87001858800c08ec10004608052e500567c80080800c9d020aac802a01ff4000a008354fb000780811a08003f105886c80980801a1102b48c804608019990d25d0801a14152c00d60806fcb000630824008010bb00de30813e0a2f20500000c803287c6b0002e080094f00207c8030,
  0x80009701c23c804e0800f6b0a3398800e4d52440076080002f05ab40802608260050008448066082b4470001b88012080276b003cec80040808ba90004a480020801b5908b6b8801c01ee40003c0864ea9000048805098c338003c305e100042ca96dc000a025bd8003cceac6000a20801fe700120c804436ec9c00a208237000c0080017501823080280800a85a728c08012080269b01020c801804c44c00440a187c001002c3c400740806c590093a4813204b5c800cc1b0f2000ee6b6acc00620802e790240408336080cb5300041c823a080050b0ff22080100800641007ec0800608028d501083c80240a9524000c080068340fddc804426537c00ee0804f2d00c390801a0804919004a6c80040800e272130848056a027180060080007f0adcc88004080003d03f9c0808a69c744000807844c000408033f10116dc803608003ad02b308801408090370110008004,
  0x8211870001f080ac0801f0d01cde880a8080274d004188803e0691fc001002466c0062081090d003f38805a08169e7001c7c80040803daf00d8b4803816478c00a003e064001e080594d00330087760805e130004cc8006200278003a080457d00b91c80027af330004e0a26a4001c0878cd30001a4805a0828c25000528800eb451c4006a0800161054498802081ea38000c0801a870f32c0804e08003470554848094348e4c00b402cc7c000281085000160800d3d3a689c800e0a5dad3000008804802b8b8001cbfaa8000b40802e0d0014b88006169a4c00242d9ccc000208000430eec4080060b7d635000004802850dd74000c080908500db2480861000017b085408006080076da3f7b4803c75fc4c009032eaa400a003bdb4003c080bc03002f4c806e1e7688030a0ec934009208019970117708018082b3e70000e0857a080116f0cac448024,
  0x3cba78011008065ad001528804602ddbc01bc0805c7701439481640800ffd001844838208003710e70a880800800ed100b108803c031600000408ca9210000188054081de21000090804a08006f7024fd48060080032b05ee7c80249210140022080037301dbb080544f02a80008080a0750002a880540c18100036080bdef001e9480720801bd918bbc080340803259048e8880b404daf00044080bdeb000248803c0212300064c85638005608013f3140a7c814e080474b0008a080aa08ffd8500002c805a080022d225418801c6374a00228080172304d19083d4088296900005880486e28080046dc91c40026080361100644080120804ea100ee0c80180bc82db000004804e08020890274f08006082cc5d000b9c800c1a011c006408004ff02969480cc7331340054081413700015c803e9cb2880036225544001c08001070b6b44804851dddc00120800269080031300633100140800fb5028b28803c,
  0x8026b300ddcc80a20be6f0001208007cd0076ac8258101d8c0138080cce900018481060800a5701b360804ea4805c00320312a0003002288000042dfd6800b00893f010000c8800a7abee4009e1fc538007c526770004e7ef6e4002051e4ac0076080132706a248803013dda80020080071f00c0f8810c0833d0001408835550000f880a04f3c980060898c680026023cb4001c0800595021174819ac6ead0028208006852dd81480d82ec22c01b008000a304a77c81b65868700018080025f0b8ac080480800cf1041710800605986c000408040bd0030e4801e08010af4291208008080005902f590809408078e5005028801e080d3210014dc802a09f108004408003a10800469010a9100220800c6d024dbc8012080023b0143888030080128f005c5880140ca8a0001608068390008f4804e08022310031388012080275f02acb480cc080011908dec4805a,
  0x708640054abd834001e1150b800228b8d74001a46993000fa0817d2f00101480b40802089015bf4803008004a30079d48008080112d0086ec807008001cd01736480a8080074f01b684803c08000610337d4803208007eb006c98804601c944001447ebf400160531180078080f763000a08801a08056390004348016080021d009ee8803032cda80060080093510aa4880440898a2f000020802808000610800067082891001239329400f2080177b041d28828c08069890098108078059ac0037e080019108001c901e8f502643c8afc001e0800e87013ec0804e5dc63c00320b2e40000c0801e0b0345088018229238001c080004908000e90672c100444bf4d8001c121080002a0800139080033700e5ed001ea7f0d0004a087777100013c803a08005291217588008052f580028397218000e0801fa5006f1480180f40f400960800a851aae3080de5c04a4006c080acbd0033ec8084,
  0x790bd8002c080154300a7608046b2f68c0024080060d0e60c4800e085b817000250802409719801d4080224f010dc080e80f6c3000a8080a7ed000660803008016eb223bc080800f82c00384bcd7a8000a60aadc00900800f5300861c80021d410001c80273d000a002f490003c08004930056b8802a01f2540024086badd0000e4801a200578000a0808a4f00093c800e06788800106be0f8003c08004bd003ea081a00801a891316e0812a32dfe4010a080008301d69880245153b00022dae1dc002401dc04000e1e8348001c06b1900032a5c8ec03fa080074b091c088044a10f500010485af0004e0803b11011cf4801e08019db00682880300800bb723b33880260800a61002f5c800c3b3774008208009070dbe7080da0803f41006154820ab9070801fe08191dd0002e481921296580034032520001a,
  0x1ed7980286c83f4c0210080285b007df48042283ba80036080652100165c80300891fc00620801b9d00b1c8803c0815aeb0005b0802a44a6ec002a11de48001006feb800de080075167e77480142ef48c0030080f0c50015bc80e208150b50002a0805408061f1004f68804201ddfc005608fae8000c5eb71000420801273002a5c800c080040f01250c80f005341c008208023c900c990800802f5600018080036d02e3d08076080c46f00012c8032080017b02fda080ac080018d08002830216190038b430b801f845e1e8051c0a631000160800cb901bb64801a63de50005e0ac2a3300000c8006080009702dc18802a3cfd5c001e083dfd3000168800e080017b033c04807682443000802343d000640390a8000208003c705aa8480060805fa1001c28808212d32c00200803e05002ddc804e08015cd002f98807805ab38004c08006d908c9d0803c,
  0xb1d4d400180435640022165e8800082778380040080215f01b048802c1da3e0001601a8ec002c021af4009008026cb0008548046080002f9c98d0807449eb08005408020c3000ca08006080069d6f559480240547cc0046080006d080008b18d801005408001b182cba880a803e838003c0805453004050807a081c4a700074c80100445d4000c0808945005cf4806608286870000a880e670322c000a08052eb004e788170083454f0004e882e608184c30001ec81e60800cf108304080080472300018080326300110082563883bc00480800599018dec806214c30000340800053241f3880200803c0d0121a880640254100032080120d00151c8036266d400006089441d00002c800608007c31d4a4880165253e400562b35d0014e64c8fc00240660fc00060800d690016e08018406e30001e914a6c007a0efd80012c082a3bb0000c88120,
  0x2135d0007e080326f00eb7480380f526c002a4be8100016080417701983c808a36def00008081d49b001720804e0800b5d001a8c802408000ad03101c8036080340f00d3d0804008b3419000090809e08004d5144d6c802a9da000008e0804945002154808601c2e804320511fc033c08126590001f4804e0808fe100022080100f0840004408e17bb000068804c084a903000060805008000c10be880808e0803f37000474802a080293f006390806628d0f40018080321d04bf2480020800a211306f0805a080055700c1ac80340cb874002a0828c69000060804406b938000c05d800005e2688b4000c6a0a7c005408080f50087548006080010f0d1358801e519ce40018115d1c001e993750008a04b1ec033c08080e700210c8002d77740001008016190c192080ea17871c05d808004a95b3154811e19d3a00008081227b000d90800c080158302d238801e,
  0x8002a500808c80284d08a400260802485004c40801c08313e50000d8808401ba80000c0801f0105de28804208008290172ec80482b2d5c027009c6a9900000c82ea08432d70000a0819c02fbf8008a08000ad070b0c8014080026b0078648036032bc00042080094f1735cc80a808920f500001c80100805a4002c196dcc004202ca7000e202be6c001e0ff2d00014080035b1dcd8881ba0a5fd2f00000c802608049df000578800c08005d5002810802802b9e000201538e00012080132d00ade4803408001c900a46480120805b0009c08035090004f8805c0517c00192080013713949c802403577406360806d25006ef8804808044510021e880125da10c0016cebe1800120bb344003c0db624000608008e9007fe080600800935002b2080120800d8500135c80660805567012930804e0c918c003601f30800480200e8001a080a7c9001b1c803a,
  0x5054dc008a0214080096080019108002d704d1fd00681ea54c01780802a6501764c845609dcb0005040b7d000360801b830008a4802807cc740008d410ec0066275dc80090030628002808045ef00d1b8801e080193308eeb4808c080775d0015c48118083cd8100005480145eeac400a6224010001415a078019805099800ca08015b50327fc80540800049080009d04a3354006167910002c080084101950880040800b034a0130806c080259d01687880320b299400a208006b97beff083d2997b2c01b60887df900008082460a463c0022080073709f4b08024da2938001298eb9c0018aa76b4002a081da610000c0800e073454004208044a50129208004080ca7500157880420808893004af48036089208002c080143b07c9d0800a33a254002a080560b000eb88008028af800481959f800d20803f3d02647480be01bb880026,
  0xdb92bc00340801337013dac801e057c7800425c5b0c009e08022a30280a8807e1c5f94001e0800035078400804e04bcdc01aa551b70002406cc98003c0822cd3000bb0801012075000360800cbb004c5c804208000ef080023901be41000c0800ffd004ed8802a98b0ec00240aa3ac00300bde04005605e48000dc3460f8000608003a900cef480261cfeb00016080010118faec814c08009e30202fc80100b844c00c208010790039688406080d5f5005d2480788e719c021e16a0f0000609327400547ece8c00403ac6d4005a080016f08005b3011779007401a600002474b05800167c4c0400020800bcf1234e880f40807e910029a080a21734b4015611b770008c4bfe480042262b14001e0800edb0837388052080164f02de4c800808a549300004c80c44ce75c009208282230002f880640800de5004a10802a,
  0x88ddeb0000e4801e0802527003180808010000252ab980801208004cf03fd4c8054220ba4001e080fbf3002638800c055d600202087722b000054811c08e7f43000034801c080903b00021c805c080020b01245480300800a57169dec801e3486b80012080025f04517c8016085b463000078806e0807c8100080c801c0800281263dcc80428c0d3002522813040462051e28003099a758003289c5cc005a0800239047d70802808002330082808018080ca25000330801a08b27210000bc800603695000060801319014dac803608001990110c8802e080082108d1bc80a40829c45000de481020438b000580804c2d005dc0809e100aec000a1b67b0003e081415500026c800c0807d5901846480280684cc00aa08005294631a88030080085300e6788016147f0c029008051c102e42c84f808000c50164a4801602793000060600e4001819b42c00080825b7d00008c805208006d300c0008032,
  0x8002336ee89c80360806467001440809601c794003801e40c00ea0803445000a908070080195103d3b08096080048b03aaac80b608002e706339880ac16e0000422b261fc026408000c7024134800405f7cc001e0800191286dd0800e0898b4500002c808435498c000608160f100028080300f2ae000044c819800241cf8f0001a080350900046c801e0800fd1052a2080760806ac90029dc80e60800679004648816e08002b300a18c802e0e35b0005008000c103edd0800a08000bf0800509040ecd0032081fc09000148800a081909700024c8006730cf8003c080b755000b408050080306703e620800408002a1006828803079e31800a816cf3802e20801c8b0055748324080826f01362c807ad5a79800ae08013c3002aec8024080c91700013480040821a9100006c801a0bd7580012080cd3f000c0480160bafd800140800407003eb0804008112eb000e70802c78a648008e080136701afc48030,
  0xcd2db00024d8229800d80803e1d000438803c1278c0000ccdc158005a080020919104c80203a447404de1992180284027bb000100801b0501c8908020151bb00034116b9800440810b610000e0805839f3f0001808054c502afc0802c247b28001011ae88006003af9800c608029a7001a4c80840f9984001290081000180b48a000560a28cc000c080033b91f6cc805e3ca920002408374800ea0802acd000abc80145bc964006008003ad00529480128da3180006081a1230003bc81140235dc03425a98c001cc01f938019408000890a9d008066080009504d24c81022ec4b00078080060d22fac0806008007e1c86c80801c233508004e08002410800269041e75002008020ef0024d4800a080d4ab0012d8803c08c4bdd0000608030080014b811c8080020b2c54003401f50c007e08000fb08001070144d90036,
  0x80096b038a5080a208063710003dc80ba085f4f7000118800c0818f5900148080480800185be94b0800a0bde7c007428f0dc007c26733c001a9549f800120800c5b00613c8042b5f0a000580a3fb0004423ab18000408006a30290a0803608019cf00525c8014ce293c00043d227c00063b8308007269e064015208007737af03081b66e426c04d408001a500caac804208cf299000028803408086c30010b0800cd7d528003008f62800e629a124007e42cd30006a082609500009c804a033d48002a7975ac00220804327000cf0803c12f1c8002c0801b251da3a080400526e00014835678003a081e2bd0001a4806208001fd03a4c0802e0800d03023ae48006080005951e8988050094d3af000028801c0804fff005580800c08a0561000078802ab5554c00020809ab7001510809408000671a6d4880300800e173b2248802a08004e101aa6c8042,
  0x2b7c40030080a6cd00b3048080202dbc000a08000e508002230f63d9004e081c62d00060c80543ee0bc00923e5f100162233914007e09661007ae1556640038080408700053c801e95c798000a080001d2d864c80080808dd900020c802a08008ef0039d080221952340030d9c8cc00240804df90003b4802c05488c00644f29fc00020810a00004ac024800680803f79002f38802807ed980084080050315e4308032080181d00256480100583a400660271e000600976e0001e08003d700ef9480381b020c003608029bf0006c8800a0802b7b019254803e081808002808001a5028cf88014030e80006c2270f800404108c800122de13c003e080969d0015f8802e020ebc00480800af10322bc83660801837007cb084ec0a9998001e08005cb00a44c802a08318050004f8807405a680000a3ad9f4000e,
  0x2aa17c0008046a8c00e46363dc002808766ed000054804a0e7418007e089d93900005c80100800bb903987c8012080b1050010388006080062f048444803803d42c003c0ceb0c00360805c7d012e4880647ac0400176086219500002c801c080035507de74815c080027782c25480c2b42c2000a6080098900200483b01c5974002a0804d81000b2080100800b9b007bc0800e0800d2b0339c4800601f5b800220809bc500a1dc8008199fac00124227a0000a0809d2d0003848012080e61b002d4880560800dab0e143480360c1c90024a1d67fc00080c745400160800167080031d00dc8100380852d6b000230802201b264001410900c00d20831d6900020085ce04d01c000c05ba4c005608036af014120804801ba30003c0d44b8005a080024bccd904802a093556b000010801e080efc500127c804c058f2c0090096bc40012080148d0024188036,
  0x8024b50316ec804e080033b2c3ec8801e0e6a9c0020080045d01798480121462b801d808da38014a08023a7005904804208278e1000d208260069ca00004081f78002008009e30232d8803c080cfef0057a0801e080842500038c80229c2a60005c01ee38001c08008f5019b30809807af800462080037700c8bc80a88bbadc000a08008ad4bb56880a2029b5c00062960b8000e08006b903f484801e0800551004810803416eb88001808005116e2758800608002417fbf5480249c7584003c08011d70228e480120b86f8005a080891b00ef64809203301000f60801f7500161c80cc13fb7c01e401eef4000c080036d1ee844801e08000a31a3b50804e08025b1074334800c080247f0c6f848008080e98f0062bc8004d1e0a4005c05446c028010000530a9b9c82de080233301393080a60802149015bc4803208077e90012408078092a1000307705d00046,
  0x80019103448080b40233c800ba10331c0576080170f00153880281bdea800980396e800045a23100006ce2a34000c110bec00080810a6f0018ec800408a6fc00187ef2640066068ad8002c1e25a00030080f293005bc0804e0804e9500ec2c80280801cc900855c802a04b600000c50c868004442b6e0005808007550fc030806c0800d790020b881e00a3cf802cc0806631002980808801b7b0000e0800f173776bc8076080038b6030a8801207eaa4002003a4a4000608002e700c44880f41840b000309e151000da08003d735f3e48004080028d39f504804e080048b154fc880480279780032077a8c00ca09163e700003080c816f84000d0080017f08001af01092100440801feb0033b8817408004d501bb90802e0803c7103bd54804a08000c5013cc080a88c20d000640c61380098080035b05c99881320802c570016c48178,
  0xcd7310008413384801b8083339500023882701a5cd80034d966b0001807b540005408201e90001c8805c080619d000320801e484234001608070190093488006215e8c00025b7c7800220802f2901767c8006080046307f4b88030034c0800063b082c0006020ee0000c13f2480030a36d58009095050800121ceb7c001e08004c70c07988012c61524014a080011b868170813e081705300027c815898bb1c0084080be07004c9c8004082f9e9000054806e1258280142080258106a734807241c610000e2c3c5c0006080006b08001cd058f790028056f58001a080294700ab048096023cf8016c18f840001e03cedc0038080f2770024a48030b06b9c000c0804e1d00b8c4801c0801a0300309c800208000e308001c103c0a100a206f8e4001008009070b65a480660805107000c308050082ec6f000050805802b32000b0,
  0x1c3f0027466e2f80476029264000a08022b7003ca88008019ec8001e0800265080033702f30d001e08026590e64a0800c055fe800060800239102aac808e90e760000c2dbcb80036190044004813149c001808028610365dc80260802ba30006108046080803f0032ac80800800b1524cc6480365c29d800060802dc502146c8064aa256c00180a9a94001e01d2c800540914d00090080154102a6f081b801cb20016e862f4c0028084b46d000144800c08038050210fc800e080534b0020c0800408018350abbb8804207d30400380a2cbdd000014801608004b10282488050081f04b000188810e0801ddb00304483360803feb00413081500b7110003ab1f18c00420bf268000e317cbc002e08dfe070000608060080003b080010f0475e1000e080c5db0001dc806c08000a301f664801006b7540078080065500b88c801a080076d3ffc88800a08035170011648012,
  0x35eb34004608007c9004a10800c080222b002d488276080095f00246c80020814863000f688054123880002a0804ce7000514800c09148c004c080134f0041ac80200802a5500058c8012080387d01994880f48732d000f80f08c0013608007c3254f7c80a40afe8c0028080fd9f0007ec801a0babf8005808001371ed8a8804a63d8ac0010080224b004cec80140ce582500000480480800209222284802a08001330196a88046080cc1900024c81e852c36c01182860a4042608002a11c1940803808024790158f080100800e3b064dd080c2080241706793c80e298da68007408000c5080020b131f01009a035b8c00081a027c001c031ac400d20a5960006208011a70dc43c8006080017b0800443027a31002e01a43c00b63a7f080016529bfc000e08001d31d8100800636955400060841c810002a8807c08007cd043e308182080f425000154800a0801f4b0009d8806c0805b9700c6008218,
  0x143434006608051f50350208036020854002208006bb6933f080181332c000260350fc002a08001cf0872e081ec0a779c1000008809a084017700023480180800d8d087c84802608002570a1b5880120376b400fc08009eb01df9c8126080006104fed081bc0803f0b00a55880be08009fd01dd54807a05f16801fe0b278c00580800a975161ec8006082c699000510801802ef20001e0800049042a1480428065e000ce0800607023b54800a080134905b590800c72628800500a73271000008804608160730000cc802402b98c000c0803c0101548c80200a7ec400780808d410031fc8076b73bd001080a4520038008005b301522080542986b800282e450800180803acd047508802408002bd0113108044079f58001e08027e301648c80700917f40006080064700438080d47599e80042d2ba3400840801c9908e4cc800a1233d803001d92f8003e,
  0x80009505da0080460800059080025f1b8b15004406528400300800dfd0033348046080a0b50018008068080017b02423080f00660b000a20330d402a6049040037613b6fc01880800101123af4806408022090010a480020a0aab1000008801208015c500887c8022193cb00078dc4ca0005408007c30fcca8802a02cd6c002a0808b5d004cb08014380c6800240e02600040087439b0000608030087000001202f30400060b0fd000860810c81001e4c80ac02cc0402481d07ec002838fa9c0062080458f019198806408000710800641042f0100d4080045d01e62882e00800bfb1eb838808408002230103508044093b980072262024004e794dc80064080062b0ebd4080142b713800420800eef17050480340801f67000ce4800806a4a400a008000e32746448090955824005607c27000640804283000df8801e06f4740024080006708000c5028ca5002c,
  0x27f30000c21ee98008c0800bb702720080060980325000014808e080684b001668802a080bff3000c54801a08005ad0055f0803a08001c9080052700d92d00425659f8001e080b58700183c806026622c00d408006ad011d7c80e2080029518aef081fe0946be700000c84ca08a0a0001c0824e0b000f48801416ed000076b29044007a31ac600084080076100245880421088e400b817ee9c00080802849043dbc8046679ae8002a0802479004fd48024080177b0a46dc803208b1c800340205e0000208006d90440e480100e147400f2080275f00105880961440440012080830b009718802a040a3c000c162134001008001b701a96480320800e35531bc8802808000350ce748801808020b902dc48801408035bf05d5908012ac9b4c000a087264d000048806e01bc8c003c0805da9001cc4802a080042d2365f0800a0806f6500d4dc8026085a23b00013080241036580054,
  0x21150057c0805761005658803c08001df0150008002620f44004201f0180022080138b08d0e4805008016af006d0c8046080444b000c78801a051284005403dc7c00120804a3901a84880480800841001c28802808f7a8004e0518dc002608020690233c0803c0808329013f88801c3ceeb000423d16640044080ad650001fc802422aabc00485770240070080083f0e262c801219c5a8002c309a700018080a295000160802a3d381c005e0859e630001b08038080055d02a9e08030080019101ffc080880801655004590804a02158c0054080f47500459481e60917d6900003884443714a0005adaffd400040800fb51955c4801e042b280032d88264013208017d5020620802a4beb4c001c0800265005f64805ad28160004e09cea3900000c802c1110f4001c080035569b34c80301a793c000e08114070000e8801008032350019988054,
  0x84b1e700004480520804807001e00805a080296f01a8748012080037340c038807208657770001ec80020803bb7007b40805e131574001808003d7006e4c801410243400881cccd4004808002931a5be4807a05f878001204a68c003c1129ac000a08019930137b8806208000d3016244801008000c708006850158ad006e080cf0b005128806c0800e9b059930801c0800641013a88801e048d8c00080800dd317f45c805208001c100ba18824e080004303d004853e08add01000030801a080aa17000e3c80f6613f3000064448b4000a080028307995080c20801a17025834802e0812f350013b0800c22b0d80056080e9e70004b480060801c8d0053e0805849a970001208011ab0714e480301deca4003c080044906edcc80381bc7dc0004287e74001e0800f3100324080380d92d0003ca90c78001c65bb60000808106c7000af0801841fba000540805bfd023588807e028ff403a6,
  0x1d3a3c007207b45000260350840012080144d000bc0802a040ccc005408013d501a08c80a602659800205bb458066008011ab003e68806401ca10001208030fb0005ac801408022850009d4801c0801c2d02169c806608051230007e080207cdde0003aac1e74006c05d1ec00661775e800325be28400428a3a6000c4080109328441881460800115076fac80280801543000f3c8002120d880048080078b00bee8801008004a307e5b8801e0801cf9005ab4800803415400f05b62140016080006504b690807273269c000e0322900022080101f007b9c80320805585000a58805a080cf3b00011c80ca0f7ec0003c033f7800540800c2f036a2080d208fb2c003e353e000046080545300efc4801463b62c00900810f1b0012dc805404bc64017401c00c06580803e810009cc8006080008301e960806209acdc003c,
  0x803c8900887480d20800607008910803005e650026a0f683404268e2330015c176fb80072080022d01ef6c807a0707e00054133e0800180cafb8001c0801619000ff0802601cf4c0036049358004c0fd380002c080064105c548802e046e8400c008005db006c84800e6c55d0003c08003fd14703880540801a7d056cf0805e081713100243c80140265c4002a034a78001808005ab0101788066080091d0d170481f60800959140c70800808000e5014aa0801208093f70118fc802806c95400140807e6b00979480700809cc100cfe4812e0801835005a388418080028700b0b880720800089080011918d10500060802f110027d880440800f07098560806608001a508002dd01a7ad003c08009a9003aac80720801ef7105bc8805408039b300fd10801e08007bb12dc94801808086c500097c804c0de0fc008604798000882250f000ba0ba60c00ea42b688014609a3ac0004,
  0x80026901efa0807c09b0c410000188054080103f003a80801a33a8dc0022080bfdd0071b8800e34fa54002809ca6f900000c8008080016f08006830180c500225bd6e8000820f5b8001c08005a79a74008014080928d002558802804d418000c99a650001e657d14000c080021d0516548044080028108003ad009555001c0e211c004833ecac00840801a350378cc801208036bb01b1e0803e085305d00019c80c40805435015aa480d4080089b018f7c87da37abc000e42e1008005208056f300063c8026080095500b5188034080033d3e91608020080ba65003c20804c0803f5f05d318803c0294f0003608007e11dffac805008000b511dfec8022311b8000180800833001f5080080800c113f994080220800a6f0717e4801e026c40002c082b0bd000128800408048f7048960802a06945c00740800d2d011abc802a09473000700801b73000e70801e0803ae1048c0c80b008031d500eaec812008080ff0003948040,
  0x8e2057000018801e080f5c90001ec80c001a64c001e0b2f50006cb8ad78002a0800047035f048032907e2000780917f0000a0818aa3000f0c80181c80fc003208085e10128d8802a08001af0800295022025008452882c00be08003130558f08060205c50001a08019310051bc80dc0f668403321a97a004f8024f5000424259b40028080222b00abcc8008080026942e7dc8006080008361840080420fad84000a08002a108002ab04468900080a460910000088070080004908009250403f900300800de51e95e880840800b1b002a30806c5bd3b8000c08029e90100e08014080115f0c659880401dc208002c0800ae701ee20800c76b35800161da3cc00308e3d34002a0f5d18001201a5a4001803dcbc00300800ffd009bc480f20800e17010010805a0806e9500362c878037c2dc01f00921e5500003c8018082f5e1000aec8008080076100c94c803c080058f6959cc8012,
  0x801633026be0805a044cac003008000c10e4534802c0800a577339b4804c08a1fa700003c800c0836e1d00018c80440926440090080e7c5001c7c8028080006704a2bc81bc09d0dd700000c8462080001d08000a708ff7100c6080a30100026481a443fd1c019206fd380020083871d000128801e0295ac00600a601c002a50ab68001e133d8c005e08006c5007f5080380800059080064d065721002201d994000e080db6b0038c0804c080009708000c11a4a69002c1d07d000040803be106a218802a0299ac001a08009892434c080182095f0004e024044005a0bf0c000600800959045080806641da840070080006708005db023de502125898b0022808001a3065de0800a0800b3f1070dc80267b4900003c0726b802dc2dc07000100801d710044708030125a30003620465400301c43dc002c03e7d400c608013f90080608084bbb938004c124800000c,
  0x800059c3c480801202ee3c00260802b7b005470812408003a9057558830602b074002c01d30c00960800371029a8880340800a570057308062080ad45000254800a080157f00b7a8843a07060c005808008690180e4810e5d5748002c0800f4d011a208016030024001808ce8eb00006c800e081f8b9000088801c1880d00032151c9c00340365340002d6f0a0001e08058030018dc8018080010104c094803408001b10af8fc802608002cf2cffc0802e0800a9f00d37480561ce058002834d7a8003e20a44c066a062418002602ad9c001ea20d700010080f2ed003690803808080d7000200800601d434007808bfc05000014808aa4de3000480801db301cde080a0080091d009f60813a14424400220800f0d007ed880720804e1d03207c801a08008290025f080240800c9d48c63880180842b9f00003880180ae0b2f000008800a2a2e2c004402353c0016,
  0x8380ad0001a4804808054df001a1c800c080006b0378e480060afcf80068080246b089ae8804cb3c9a0000e09652ad00002c8036080179b05841880280802ab907e0a880560800aab0064ac800a858a98002c57c2f0002215a5e4002414a71400420f19e000dad43ffc002414296c005208007db03534081a606275c00700804eaf00033c8006123798028e44646c008c01cd7400301f9c7c0058080056532a21c80e40800e27004f14833e0813fdb000b0080060826b6d000b6c8022167310000210ed34001802c4a4001e08df4d7000040808a251c6c0042080c6f100134881a8651348017c08032c9093320801206b5e40004108c240038083e98700026c800a08002a50948908030085bb970000308092080021d06381480f608008e106a54080524a2f44007a20c2480006080172301afa480160800fa7061b9080420804511000a448036,
  0x8003370b22608062021d54035406298c00c6083f1800220ee164002c0803623000e8c800c080109d00a064803c31d3b4005e0800565019800811c0a889800782905a8003408001150116708036080004f08000df4cf5250030778e24005a05cd300042081cb0d0000cc808c08043eb02715480a20525d0036aaf2dec0012474e2800123d1c4c0018a575cc006e080024b764b1880100801051449238801e418d04003e7a0450004808004eb0134808150080aac900262080528453c40012080a7570016f8803c080d0cd0079e080b63b0c5c001657115800060801f0f003da480802f4c1400180813f49000124802e1aee300066033e64007a08814a90001308070080300d0511b081340800757143cf880ba08000611a41b48034c26dfc000c081524700033c842ed3ed2802400808b21005f48801008012373605288018080033d008cb88066,
  0x9e36b8003c0800a49017460801a030e0c0060080fc37000104805821d5e4001a01d0c800362675cc009008016f9000ed4801c03870c00200f05a4003001d18c0054080010d126974803c2308e4000a0380d0000808023f300536080060800e2f044c44800c0805d6500060480120724d80028067878005c8a63d002ca0a6b4c02e80804d8100133c800603b4a0001c08009f700616880306baeb80014080036d05f1e0801c080008b08000b3cfb02900a203daf4000e0800f0700b5d880400809085000558809c0842503000210803240c8dc000a08000e99a8bb8805608005f30088cc80a01822d40168080134501467c8002080217d01f898808a62ef6c0030092f80b00003480340800053849324806e0800761001ea0801c0801aab044f28803808000ef3ef2a880062b26a400760806f4d005f408084080d8550001688072080132700518480e4080e4550018e48096,
  0x8001e74c208c80100801f9704aed4804408069290009bc8034023424003e08005f303c2b080340809fa300028880240ec9a0003eb0cb6400660801bc5000c9880040801aa7001a10804a0800a7b9d46d4802a0801ea1005608800408006794d3e20805008000c1091c008006080b04b007ab4801e0804bf10045b880b208005b3014c6482b40800db700149c80821a539800ce08034af000f8c8004080919d00117c812c0800b7b00f8f4821208087f7002e28803a08018f5093a148002080101f013730805434cd180028159b58002aa44a5c003208349d30000a080706528c00026080564b00080c806c080085d002ec48016081bc9b0000f0806208073030150ac8066062b60001e03cd0c000c0847cc0184ba07d403cc057b1c0048080022d0bc244805608053f3008ed080760800de700330c803208030e5001660808408003ad0fed08804e05785c002208050fb000d08832a080013302b5e48002081e797000ca08004,
  0x8fd180020082824f000518801096b7a800cc04caa0018c7f81f8000e080af6d0004dc801c0800d5500891c801208a9f0002408001a540fde880060898e8d00003c80140802c0909e8cc80222d51f001400802a8b000650801884e2600048246490002a515a34004c0800a21b15b7481f80811ca50048b4805008914810000ac82f40508e4007c08030d703687c8122099ac63000010801208004cd09626c80ea1dd3680240287af80036082d73100038c801c0804fd903d1c4802a08010b1027000800603654c001e0a75080026bc7b8c00900823f5d000554803080d61c00040802807000c248044032d1c003a0803fe90323e8802a113e44001e080082127bce8800c67e9c0005a080027725b2f4801aa57cd802d4080014b080019102b651018c080026b034f08846a3dfb94000c080ee63001cb4801208ebd650000288004081b77b001080800608006490245f4802c,
  0x8614ec004e0884fbb000030801a0af36c0018080fc01004804802e6ad550003008009e342efd0802637120c0028161034005a722b80007a0265cc001008017bf001b3c82040801f0d001704804a1bd07000240d3288000a05ffc4000808000e51063f4801e142438003408031c700b640801a18211c00ee275bb0007e255a2c00860c2068004208002e3009d9c80041c20fc0024080a83700c30c80082203fc0084084d6c0010080074504464c8096021ed000ae0805d9500048c822e080013706cbb882ba09bf4b7000014800c08c0d5700004c801002661c003222dfc80060080974300801880181e53a8001005c0b8002c0793c00064080108500451880b6c0c7f40180080e35f00050c81c60ec880000e320954008803036c00660228a8000808000e33eba188054080166d043c30801c,
  0x8011a701d95880aeb2a10c0038538e4c002208769c30001088060080bac1003918800603168c000c08002870507fc80140803ca70079fc8142087899b000048809e080637700258480421db1f800460800bcb0015e48014043474001802168c016006ffe400b40552fc0008082445d00083c802804fe6c0042081db070000a8834e048aa4019402da040106080076d2b8a68800c08006fd097bf080c6080276d000b7c806e080018508004fd012c29003c0ac0d000dc0290b800a2085e369000264805a25b24000060809ef900975c8050089a8eb00001c804c08025270190ec800808b143700001c808a07f23800e445fef0001806c9e000c603a7b4002a6df300001e0f18dc002e08002590a9bd8805c0473b0002a0800a1fa244bc8030072c7c007608072fd007a70817c0801e2b000968844808043e1001218800830a798000c0801ad508ae20806a,
  0x805bfd00d26080e40800c83002d7880b6080594b0137248078089520d00005c8016080018d0eed7080140232b8004208124b5001e1480280800c730058d48020086212f00003481e60b6b1cd0000088048c596a80004054990000608071590080ac80142c223400462ed01000021c97e4006a0800b9987f468800c0800065080031d0258010032080013900f80c801821233c005e0808365008c1080b0946bd000fa0802f810073ec825408059b3018e8483a00813caf00063c802a3751e00012095db1f00000c80780800581163bb48014080049d72407c8034080068300e40c801e080003b0800043050dc100362180dc00720801ec10030308018876b4001740800745001f088006080095f001914804a08088d30066c8806ccb01e0002a352b1c0058080115f000e7c8050085d87b0001b480240dc95400240800329008f9c809c0fc72405dc0805e8500c314805208009d9021fa8800808001df4253d8801647b6a4002a,
  0x86ea0002a094417900001c803608006d31017e080780801367050270802e9e798400e6080501b0007b881c2081f0a300097c816808025b1005bc48274cf180c018857421c003a08002b3662ec880d2b8d34c00020803517001f60808808001510330908008184400002e59e59c002c09d80400cc081147f002f9c806c033f2c002827a68c000c08001bb08dc6c805a08003f50053408048048ab000060800e953e277c809e08315670002c8803403f480001e03cce400660241380026070c240226080079d00492081f8080062b0097508008036ca0001e05f3b400de0862d2b00009882b008002950094f88042080bfd500087c809608004ff00307880661b770400123ac878008c083b581000070802802478000680a64af900001080700801931181e30801a55308400480800e71139db480b49c8c14001c0800371007b84804a085b891000158801c,
  0x107f580066080035b080041b0150fd00060800679002850816201dfdc000608029e30a6680802a08018a7007d4c80f8c3bedc0012080119b001e5880180800191023e48802a0822c550000d482ec080269f092a0c80da0800bfb25abe88004161a000012255e6400c8081237f00011c80ee31209001d608072d900292c8030080411501f1d4801e0811c3b000c6880249996a000dc08002330122e88050080768500032880040800eb913ab8080240808b09007ae8801e0800a6300a3ec806e08032b7000860800408260530001f8803c08c4bf10000608042080265909c15c80b408707e900006c821809bdb9d00001481ec0980a402fa025c18003a096075f00000c8006686538000c08004070cf4e0805451814800540800e711cdb5080362727e4001e081d3270018a880a80804f91001ab88020281c38001cab0ae0005408079cd00460880f60804135005a3c80840800233b46c24800608046270008588014152f300018,
  0x8010730010d485c00801a230129bc800a08002a1005c58802c08000ad282a00804e13dcfc000c3cfd04002243eb28003c418fb0002008001f3023410801e1e4f4c00ae084be2d000178813202317c000a134ac0000c,
]

theorem S0 : RSFrame.seg 52999739000000 52999739997946 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010014514514001515515154505155544045154555554515555555145545555555514545554555155555545555555555554551555555545545145155555555554115155555155151545555555555155155555555145555545555555155555545555555155555555555555555555545555555555555555555555555555555555555555555555555555555554545545155555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555514555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999738991808 0x0 D0 7609 = true := by decide +kernel

theorem F : RSFrame.finOK 52999739000000 52999740000000 52999739997946 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010014514514001515515154505155544045154555554515555555145545555555514545554555155555545555555555554551555555545545145155555555554115155555155151545555555555155155555555145555545555555155555545555555155555555555555555555545555555555555555555555555555555555555555555555555555555554545545155555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555514555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999739 * 1000000 ≤ n → n < 52999740 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999739000000 52999738991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999739 <= b) (hhi : b < 52999740) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999739 52999740 RSData.cov b hb hlo hhi
