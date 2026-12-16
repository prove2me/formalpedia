-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065183
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:36:56.331578+00:00
-- url     : https://prove2.me/submissions/c31ed9e5-e9d0-49f8-9f20-6b300657532e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065183. Every even n in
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
  0x801e4f026b50802005c0300076178adc008c080065b47fb7c802e08002d702ca3080320809a2500a4cc80060802f0b080de0804e086342d00002c805e1093f8007e06c0e4000608003a10243c080300584a000120801f0d00074480020803ba700044880524793dc0438080093500801c833802b15c003408006c501287c800208067e50043288030023ca800120800d8d5d6b0c80184dd9dc002a080016f01eac0812618463c007c9389f400060800623004b30801808003e572cb40804208058a300087c80326e39780022790efc013208008e9007f50800e08004a90800565007755002a0805437030740801c08003012217788012081a0a70006548008a5e0b4000c1ea21c00166681f0000208002411b0d1c8006082faa9000a008028035f700018080013d5a0a8080080810753000850801c0802b3302fc88801205e5cc000e080074b06d3188048631018007e08064c700049c95fa,
  0x2d1fe8007e141e14003a4365a800fc0803aa9023cd08174080022d00f2288378410d48000c08a3c00468888510001214bd7c00021fe8480084087c52500004080109b59e0000208aa8af00008c80040801ea1000b948044024a9c00600808ddf0013cc800c0847b550003348004080078d001e0c80080800301ba5ca4802a0800f0700155880240800065080011b59ce010018021010007c185aa80002080af4f0031c48022080061f0024308008080bef90065808010080090506bd60807a080033d0f59ec800401b8c400120800c7709e4c080203c95000024083a9b10004d8800c0800427057ca0811a028784001008001b10129e4805c08ef89300001c802a0827e990001c08076080986f001a348102025cb0008c7baa480090064768053a01baac00e23a67a0012e080015d0800551011d8d00c0080711500064c801695e9980006080641501caac8044080a0f1005684800a,
  0x804e850008588066a7568c0068d483b40028080210d0041c480240dc0ec004214c3a000c808008693a0390802208298f7000bac80c80844a4f000134806c0800c2596cd24801e0aa3c8005208208250009cc801e0df668000608000c7045894801eac1700000e89c8dc000a0800133021c30802405a258008604850c0088080001f478d94852a08c376f000068822c08724a50000c080480fcd5000540800ac1001d5880721be6ac00326175c0002a081231f0024a4804608003a90754e0809849b190006a05fafc003608002c5048ab0800c0a28e8003c0801fbb05b7a0804a20ed0c001e0e8af000060802c9f045c9480060803b1b061288801601dc640014080a0390033d4805808000a310a4b48062080003b04d2308004083e080056598354003cd69dd4002208004bd0095408056ba3c4c0006080dea10008d8805e01c6bc001a,
  0x80c1ff0011f0803a08005bf0f1b3c803808009ef3fe164805208000ef08001cf0f9fd9001e080183b0087b4800e080026b021a308036b163140006038ac800400d8d9800200899b710000288048067118005a032bfc001001a10c00de0808e690005288194080cbd10002b085620807a1b0179f481680802d4d00b1cc80f008000650f608480502925c4006a0801d990025c8800c080321500951080080808c5d004e8080246d0c880010080274d04549880080801ee30008f8801e686b6c00360800cfb0072a0804c4277b8001a0800665012b8480180482e400040800277745044809830e52400be08001e7015990815206754400600800e1700122c80060cc2c000180802b550134f081444b3628007602268c01c408131390001848120093a591000014829414459c022e7e3a7000280800665003600800e13c2dc00100800d2d00438c801808002bd1c63a48012080035b080d90800c,
  0x8055850011d48012147950001e6e59e4003c08011c30038d480ba0802363000658812c080046314975080040848317000108809c0800a75004ef080f20802921000ab48558080085f02556480f40800191080025100912d00420803aeb05b4d080500800593014ab0805e08064c1025884803008078fb000dd480661a7c18000852a918001c083c69b000360802a35ca3c005008049730201d4801202c0180034080065b5852a0800c08016e1005bc880441525c00028231810002c080aaef0062f880040805c0f001a70805c100002b0800043afb24900460f353400302e55c40036074e800056080108507d2dc80160801d6900b478802002012800e20706bc00d20800071075f00804a21096400760801b55005280802c100001d0d9928869a08003ad00621c801a080298700b2c0801e47d4ac002808093e5000d5c806e08007090040d88016139f74002a259f9800300800e1d271d8880301eb6580194,
  0x8002870694a88012080025f351eec801c228c9c000e080045d05b930801e08167ef0004cc80d6047178002a0a7ae4005a06720001ee080063d253634814e080008902f74880680800f2900d6e880160800e95015ccc80a448005c016c339eac006c080076d35ef44804446c0cc01d8135c5400020b15fdf000008801c4349a0000e01bdfc004008013910039848048080001d080002b1407e501202a0d44009208021f50d5cb0804ecc7084001208002773fbbf0801c080dd5f00364880680808a6d00221880480800fa300119881800800647213b48826808004d5121f68831a083941f0004f4801836933400120d6f60001608002ab080036d029e5d0002575770001c1d8b7801141fc5300138080011b4b5fa0803c08004eb1e6108804e08006d9021c6c802a6cc16800300803bb70013f8806602ff9400260805b25007c00809018ed20002e1d0e44000e08b3d5f000038802a,
  0x1d02f4000a08025d9076098800e080f44b002f0c805e0800e2f1f6f2080980806727014a5080040252a800560de9f400581f1c340078038394003e0805ed9010d60804809fad0001008000e30cbaf0803c080042501e048800208047bf00035c801244b5700004080007103ab1880120802c77040a4c80148d2b4c001208004eb003c988064080a699000ed0800e080244300178c809c0804c7300bd34827c0800b9b002234831212b06002ee0d3fcc000401a33400720805d3d003798800e08014bd0024bc802e080d685000660801e080258d009a5c8056028228001c080def1000180800c08633e50001088050080008b04109880dc086af0013e5c8fec003e0397a80040337fc8000c0800d8508fe80802a0a1a72f00000c803015507c00780800ce3003bc4800208ca880028354768001a4dda1c001608003e5008b3880a208000ada161cc802a0802cb301f3508014,
  0x712b805800d38d8003050c178000208010c9003df4803408007574c4c4c801e0829759000060802008119a5000220806a080023b00c9cc803e231df0026e1b408c005a0800bf55871c080441211a8000a1862f4003e0800133097f88803001e538005808002bdd4032880140837ad10007d0804008117130003f0806e01db9c00940800c11030a2c805a08158410010c8802005ca28002e080a53b002bd4822e0861c000180e2a700038577d60001808000e501bbb0804e02ceac0018046de4012a18963005a02f2770003c0a7808006e0805e4500052c803a0d21680032080061f1311f4803618f398002408042f10005f0803605cc0c00420802da10008c0801e25a1ac00460802d650018d880080829e27000098805e72048c0050683a7400780347fc002408222bf000c4c80281d139c001a766e500042,
  0x1c8b0000a08024cb01d0dc800c08002412ab46c810404273400460c5850008a48e2a4000c0801c1300f12c80360800053033618803092be780078155178002a986004003c4c362c001a080007f08000830860d9000a080172300d23c809e08004c10032f88046080189d04911c8006080352d000ea080a808009232f0550803e284eb401fc1224fc020601e23001a80802fdb001bc081400ce0c0006a34e144000c08000fb03dd7c807e679848003228b5fc001606fd3800662c226c006e0618200124953808001201bb94001e3d5918003008012b5001ab8806608015f7005cdc806e08016a905f1508030906d700028080033d0a71c0800c3cd038001a080410b000e14804c2fe14c008608011a50f95508024048188005e0820f5f0000cc8060080019906438c80ec083e483000514801c45f0b4000e0ed9a0003c,
  0x8021a1006d608058080002f1d3f708018080029502eec0802a080136d0319bc8054080ac3700a50c85181acdc40100080443b01176c831806f0cc00443cabec0006080049311741080361c4af4001608003730413e8802a0a19c400242402dc00062709f0002c0974d8009a08000e9302634803e081b27d000098804608108df004d648030080b7d1000bac801401c4a4002408008c3028eac80040801f1b00cf0c80260812e2f0000c8801e08019fd00fab4801208074b9001558805428fdb0001208002f50083a4800c6626e4006c080286700071c80b2080b729000408814609722c010209f2a801fe080025708008ad00632d04ce7d29d0005a0817d7300034480ba37ea780016aff014004806bf04001e082f1410004508030081cd9b0000f080a808003fb17f3a080140858c150001a88028080006d86f598804808000b308001510fc829000c0803d3f000540802608001a5018c04806c6793c40096,
  0x890afc002608003a1652f78802a08005650a59f4803a0801d3f00138080602ddec00150080b9d100042083269cd39400848315a4000c081c14b001da4801009392b300003c8192a1b4d000c8095f20002401f9d8004c08007db26d000801208001fdae300c807a080843b0017c8801e08053450004dc801e735c10001c2862a80026080089f5ed74c806c05078c00360804f09002d6880481514f80022080033d02204480060586f800ba08001512f8f14800e08007eb0045c8800a7903a40092c3d700016008000c55bca4087c4080062b008548800a083d1e70001a4802007a374001e0806b93000d28802408053630033a08042d61e6c002e080013d0b1300801e1dd7ec000e080380b001b68801008001c9026d18800e08a4b8500003480a6079860000e08028ed004f94804608004eb060fa8801a083f1b70003d4801e281c48000437b600005a0229440056,
  0x21b604005a49198800a8526038008c080020b0bdc50805a442b4c008e0800ddb029580815c025c98036608000b30800209076e25005a07e58800380817fdd0001d8800604dfb4002e080005302f0d0803c24cf48005a0cae5400300528840060081dc1b001b248060080b705000834802c0803c85000494807e73fff002640212a8005ac870dc006a08156050009c080e008003b902cc00800c08007e101aed8803c9bec3000a608004cd0174e48020080055100e9cc8010080163302d6e480380897bc039c21cca401ba08020c500aa28802c192bf0001c609d68006602df84006c080158304b1448030300c3c002a1da6c00012b497a400180800647003b7c80243b4624006c5e3f2c00560afca00136080006d08008bd02d96d01501d103c0068080bbb1003e2c800a08004275005b0807408013670637b8805a1acd040040,
  0xb183fc0046080ba41000f7880440806785017830803ccc818800180803bff016568804615a17c00660900900018080007102e5c0801e020cf40014080e5a3002b94808801c20c00620803a5b022928800cd7399000641bbda800122b54d40660a907dc00080825a2f0007048006083486500006880640800eb11328a0803606c2c40282167e50012624d224006e08003b3004a9880840800125080025f02864100120800f6b00e53c800a08002f969efe8801a0800bb700fd548028040dac001e080c29f000138802601c4ec0012088d1190000c8800c0e05c0006c0800fd9003ea88054080973900034080100806ddb007620803008002e7013a40806008011ab01560083020801faf043bc480180825c7b0004b480840801aff014e9c81fc08000df04cd04805a080368b003078808c13b100019e08003d10041fc8012080028d0150e0805e081a65f000c0c8014081b6010000d480180817c5700140c8010,
  0x65f70007e08001371e956480a4143a4400f008024fb03766481fc11d834000e081ed73000da88004310a70007e08006830072548008080035f0048f480a608008ad0a38a881580801aa7008608840208008bd75cfa480700800083077664806c2d5fc40006084b400090080184d004f20803608013d500843c800208000c1022930804208004491b06ac808202b188006208017a50038b480420801c8d0008e08108080a5e300be908168080261500580080d60874f330000248008039fbc00160802a830a603880561fcff4002e164730001a04d8b4002a0800e17009788803a08001610a7904c050918e6c0084cff13c00a808007c90026848040080012502b89c801a01f0180004083ca0004256717400120801115047628802a97e29400c8cfa2c4007842d4fc01f608017e9122958838c283de002100800a9300704080060e3a8c007c5fcd24005c,
  0x8187c900040c80c40bbca400060804ccd01e480805409df6800c234a0a401de963228014aa6dcf403060803259021f188018080ab4d000f18804208000fb080017f0ecc05003c0801f510019448014219bb4003c08000d308005f3025ded0064092f4c000608003d7022d58805c08003556a822080120803fd30301c4800c0f72ac001c080003d08001cd058e6d002608009350b82a0805e192414000808028d9000fdc809a08000c5d979a0802c0d94d800ac08017d5000ff080e68d64f4055e08000fb08001d3051719005e080024b02c63480680804a0f000484800cbac44c027c3f4db400b40800115172a8c807c080003b03cb64804208002c51581788020b3f7380010080095f001968802a08290230000b4800c080a8c700081c800c0801807000e1c803609bb6b7000018802c080022dc14780800a0803cbf0004d48042080011b00d7b8800c0803aa5055d70803e0803b7b012524803008001e7014014800c0248d4003444ab040012,
  0x810a11000394839c814f9c015c01f75c00300e0ffc000c0800757001e148054080198104193c80222e81f800d26ecb14002a561e40003e90b6d4001063d89c000c029d9c0048d2b22c001401a2e4001c09db84004a0487b800880802c8104b34880cc08002410085e08006239e5c0032038bd00052b0fcdc0062c23738002808015b5005a78801408009a30020308052752cdc00120322f8006c0804be5001b90806001c9b0007e093ce8900003c819808003012c21ac847a1812f0001a2ac8bc00660800577085850800a1e009c0048080363701839c8006080044900b5e0806e08016af16fcc480040800d3f010134806e126fa0001e082701d000c2c807e3a6ee800300a991800e80a89a800440819ee9000350804806cb6000300801933002740801008003350061208014080018d03e4c881f2,
  0x71ec4000608006f109b8e880280800827094ae880fc4d62e0008a08033f1030a5c80142dd4e4001e080314b000f28804e129dcc001e92849001500801ebb00cc70801c0802947006df8802a0830b05000174808a08004c73db150801408042190003588012080208901d1dc8040080083f00a374800e028018000646cd540018b3edfc00460801f4b0f40e0806e08002b30089a4806a080004703b2b0809c1000089173ce8812c08034e1055e6080321bf0940034080050b004cec80660accc80420064de800080800ce50560988052080a37b0093e4800805e8dc006a0331b0000e0800551004a0c805e08f14800140831cc90004f0801e02b84c001e08006a3005f18803007e6f80012095cfc0024aec8cc01c8410974009a024348003202852c001c08e1001000024805c08040b7012a94803c08066730172f4803c08004fd00476c804c0807bb300021c8260,
  0x1965b00084080162501ad5880400800cfb002028800c080008908001e713f651000e08205b100046480060800f4f20ac388028081c18005406363000c20801d3901c63c81260a42c0016008000e3025c80804e0800a6f0017c4801e01fff8000616f95c007808017410023f4816e0803cf703bcd0813a048d0c002208004a314fb38803c080010722eae0806c08002930407b8805c0830b8f0008908042080c6f1002d4c805e01daf0000c0827dff0002b880c608089fb0042e48020a8164c004e080795700e270815405f7180218080a5fb002948807e3849f400ae0804bdd00242080646f08e8008c3128c0000c0801951005708803404b6c0002604737400520801b2304e2d080307f57b000323be4bc001e0803b5f0270b080dc51bd780054080058f29fb50804e187b9c006c080183705402481868f043000c203e5fc0172052c0801166f15a40174,
  0x21df800427268c400560803cbf033748800a08001fd00e31c802a0817c8f000300800608a8dc0038049a9c004208000352e7c00803a080406d0059f4801808061c0140909424003c7b751c018602e258002e08002b304df4c80721de8a8004e20e11c0030080c10300170482a89ba5d4011e6fd710034808000a308001a30cc301008c5dfda80024641720002a07ca0c00600757b400040805d6d0121bc80121cd5e000300800137080021d043201003c01b1c80042027f3c00180ff1bc000e033e18002a211f3c00060806b8900039880bea1589c00da080f4ed0002d880220859a5500020480383d88fc00160d92d800440800b6f020cc081380502300190081d0030000f0804814fa60006e22c02400fc57f22c0118adb29c00380800bc3001e8c81a406458c010c0808405001a6480fe,
  0x7ee5cc00481ae92400646831fc015e06876802bc14343001e832eea0014e0800eed000f6c8096080077303d1e88026080006104a20481120803ba704d118806e0802f2700b044802247daf8003e080101f01d9d4801208006a1189848802a0813a2d0003d48022080100f0049b08018080e34d00042080320800a31009f34809a080dfa30047e88002080047f007e34802e1037b800cc08005cf00363081f40a1211700000880b4725e4000b8310e9000ce0837c4500007482e201ead0008203c9cc002a0aba9800f61ce60c00301446e40060080581500993c812608002f902afc0800c50a61800980a778c7000008801208004c762d1e4808412b1940006636ec0008e080006708000e5030b4d00fe08013af00996882080883b090001088036080276d000cfc806008cc017000054804a0f9f58000c0a5140002a38ba5401e0089d43f000044824608619b10000e08004,
  0x80c23f00357c807ad7b1380766080004f080006b105745002c6b8754000a0802b33013e008012080138723c3dc809e0802ec10a0ae080220828b0b00008480120800a49007b4880320832e4f0001048004088c58b0000548014048f2c004e4a2e5800a6080057714a0e480240e3784000608006170032288054080148d1b2ac08062080eacb00203c803008000a702abfc801c080019904a0ac805a0800373005490800e08028bd001094801e04b218006a08240550002ac804a0801a930014b08006080129700328480480801a51002224804e50132800660236cc005801cb3c010e08072550016e082720800d217db27c840608053fb01fe9080125f3eec001a08002650161d880160804393006fcc801e0803f3b000c30802a080110b025b24803810f74401000a983af00000c813408001152367dc800a0c0e70002a237e94006e362c00003a08077b9000714803008002870871a4800e01e4f00042080010103091c80a8,
  0x66378000c1eb1f00012084a34100012c805a08006fb00e448828e0800655360fe481640800e3b00251c82b00800259006d448072085aa5100027080f22cf89c001c096fe3d00000c801a448700003408000b3466e78802aa1e914003c57c3fc002a2cd4c801ac08000e90f8ea0800c0805189001238806c088674d0000d0805808002a1206e8080025db4c40046080030100a290801a081973300226c80180800047080035f03a055005808001010df58480624e2588008408023630e6d7080283609c0004807d2b000f608069c101142481dc080031d0800449005e3d017a39db2802f42fc350001e0ac3c400060801fe10c4f288060033fb8009a08007cf2987c480780cf00c009c08000bf02835c801e5491b0000c08bf1310000188066080010f03e604805603278000d0668ee000180333f000560818c3500036480480800fb300107c801e0800ae7105608804608029ed0a05b480c0,
  0x3ec75c0018af5a9c004201f538000c0808acb004600801808065a10008b0801008006d9002c10804881456000500802881002c808012083071b0003d4800a02a828000e08005d10041d4801008841790000b48002048b180030080009d016738805a034a6c00120198b0001e025b04000c080c4c90002448054189644001e080004903db9880cc08051a300880084bc05f2a802ee0357dc00580800301ad9604800c080006d080025f03fa5d005c07192c00100802aeb028254803c08d384000e01c5280028278808006e209a7400164f5c6000ae080094f005c4c802a08082450002d08078434b80002a080510d00045c803e0d40900040080458f00cc30803c0dc54800322d73c4003622ed58002a088b5130000bc809407ad54004208002932dba48804a2ca2e4003a03f660000c45cf48001e0930cc0012,
  0x80c3170038d0803203c4cc0082080871d000318802a080314502709c80c09e00f4017a080002f18eac0808c0809aff001928818401c26000180802b13011b50806c08022bd001338809e0800139016ce480421567b800180801a350ce4f880100807211002808804a4edb34007e0800463189c08801c10000295d9840801a0873769000074807c100000b25ac948030111d2c005008076330027748004080092303e3ac8014080008b0266d4801e0800b6f00be888108083cd2b000388808e080002b080006d108dbd001e48d8c000b40800679003e588062080361100243480de083899f00020880580805491018eb883300800bb902074882ac0800ab500e910800208022090009ec8018080556700037c809c080065500841c80760961821000018805094f8c80042407a4c00400800599216aa480d808000d30867b480180800c8900513c800c107b7400c605bdd0008401dad8002c08001b1017d7080880800025080007fa1dd8100b608087a10086448024,
  0x38e7c4003031a514001457598c0012c54ab8003c4a1050002a08006473365d4804c08034370079d4801a090fd0000403f8880014080062f04468080040800107080029303e3b90006199c5c002a08095bd00d278802004d7080046080026b073eb4807403a184004020b4f4000c0802af10010ec80360807b370002a0800c086665f00007880083a5e4800400825bd3000738803c311940001a2f71ac004009b349300000c807408000b312dccc82441664640158080058f00476c83120bd74802bc574290001a0800577046d7480280805ba300440480360807a570004e0805008028d900164080340801ead0d5d68802c540f800022114f2400322496e800340800ed522fdd080623c6754000608022e1029560806a0857f7d0001a4801826e5cc001208000432b891880500800f59108c28820873bee800028b859c006c08006a308056482fe,
  0x80007f08001c1054741006416ab9802e40354d0033408014d5000d988084209940002024b900005e02fb2c004208036d106a5c0800808002f9006970803ca22068001006efb800140806899000290809a080f54700014480480804bbb01d7848012080107b0057788078138b58005c2ecae000221bedfc019a059ff8003404e4800020080042517be408012250c9c00287eb0940152080819b010318802a08052c700085c805208001c1140f1081926cae0c01020800bcf004a5884760a3bdc0006c11e70001c08004550149e880063cc6cc0030080218511b434801e0f2070006c082c7c1000258803608009770030e4806e08017f3008f908006081de4002ab469b0001e08145bd0000d4805a081a3b10007408304080010f08001f305ca79002c01e7a0000a0800265008c7c800208017b91596b8806c08057c5001a30802e080006b247d64862008000e308001e709634d0070,
  0x815b69000594803c0805a130003e4804e080b8f70004388102080208901388480020800e75022ab0800a080ba250023dc806c080076d61e21c80060800713162c48802408017e105c670800c8056c80104080118305f3f080880800859925560816a768e14001cadc79c0002080ee210002308028080001708000ad119401001e0800bfb00c33c801e0802443001ba8801201f17c000c0800b9b00459c80260800071080009d147b0100f0080059500af6080720800949025a24839411f67c01f4575eac0066da9120006603cc0400c608111b30011f8800a34adb4000c6a194c00120800ad90eba288002192efc0064057084000c24c12c0012599670001a251d940034080004711e98c806e06b3c8001608006c5146c4c805c080082101f0e4802e080070902005880ae1c02cc000e992d80005e08003cb197ab4803008058c70042cc803208001a501450080ee02526c00e00800ec30380e48012,
  0x493f14000c08089510093e4803e2522c8004890450800220800209017754800c08003f109be74800e6576e0006c0301a8001002f358000225b0ac002a08009a91e233080102ca0900014034a98001e04a8b4005201b8280068504958000427fbd00066d13364003c08008230635c480e6096dc000cc080ac93000b98819608016a907740c846208027c10098b880f60805b01001efc80c89d847c007208baa80016721ee40096080095fd6698080241f222800440c487000045d0c48007e1acf94001e08000ad08003d7015511000612e3340008237994003008004195722cc80340ad2a400de08047a501f0b080c208021b5090f04801e081500b0001d0801801b4a0002a42d454000a021168003808002f90fbba880724b9a7c022ed02f08019243a3fc03d2294d00000a,
  0x2fdb380052080029310fc8c8032080146b002090804e033c940064080094d960fe4800c080193301f8cc801408008271be94480640801aad002dfc80320802e9302488080ea0be5f9f00000480180801c8b08417c804c0800ad9245ba4805c080c037007d1481620816ec50016d8800a8b13c400061a5f6800140800a81006c2080161c9fa4002008724cd000194825e575a08053a03dfb4004208003c709580080220c44f4004803762c002a04be28004e0800805002454800c62c04c0020d20364000a080078d013530802643eecc006008000c50800115136cad00420ca3c0004c08003fd00c46880182913a800361201d40042084c5a70003788032031c340040080261500138c800e08005e71ff418804c0802d650261308078080113900c0008036080597b00237c806601a4a8021808249e900020881865ef90c023e06bd900326086f2400f0080003d043f1c8094,
  0x8039a103b2b882820800139013cc486060f1e0800ea12a7ec005208068170196e0800c0800f2900220880020919ad900001c80820517800032080045533f154800408010794cc10480480800c5b0016448032080019908001a303e4e100300641c000a608024f501ff7480180801db70bb5cc8036080008966ffd8802a02c03400180d4f7c000e056d5801189f9768005a07ab1400b605f5e8007c094a2a7000030800608026b300441c803c080e3c90039cc8120112554001a0806ddb013118805a089307900002c801608001917b0138802c080159b1292c08004074fe800180e81b8005627e26c001608044fb004a108030080033d0705f0802a0861f5500003c801e0d7640005c05d32806c0082cac50006b8814204fd3400060803571001968805a081f55b0004d4803c031e9c00ae04f0500006082944000e193498001c08002f572a0b08018186f600044,
  0x8c897c000a058aa000323105d400060801cf9000e5080420800f293f12a4804008015b5005e2c8012080222500bbc8806e025b8c00fa04cd2800f202159c009c08003f53abe5c80ac02edf400f66886c80014b20210001e0d43a400220824bc90005708024a40958000608017f5002a3c8014095f8c005a02bb8000420801c13195b2c84961fb63002cc080011b080022301295900be08265270000b48036a6f8f000ea373a9400420966d80008053b4800061b1984001608003b302283080360bab340032080403105e0a080066c073c00340f840c004e08034ff007e90800c2c1f1800bc0800269069dc080120e8f9c0022aacec80006538b9c000e081e611000950808a08001d39c4eec805476333c0064080033d009774809e08010e7058850801608f717d000024808c0815a69002bc4803005542c0012,
  0xa744800ea08008dd001b0c804208003df003b70800c3436680068327688001c08002b399d6b0803808001c925b1c080400800e57127bc0804808000fb04e6f0801203954c00084311ec00180a2fac01182b158c021c09b0f400e47584e401200dc08c01980805dad029fac802c08400f30000f4804204a0f002a008002931ad010806456119800d21cf2b40002080135d0120e08058d08090000c0800be1213288805c08151bd000260803008001e700d4c08024275368002e33d824004a081c19b000368802408002330158c0803c0813faf000e98807c081181b001d70809808015970038e0808a08010c901dbcc813c6b91fc01f4cfe444002e0809469005af08054572fe800260346f400e2081e8a50000d880180806085004788808a0811d830017348200080023b280414801208005e700ca30835208006d93a6f7480a808e494001408009490094b480f0,
  0x8006c5a23ef0804c1235b8004e08005933d1a0c80c007ef54023004d4f40046080085f5c3af0800e022b74004608011c53c6618805a08011ab043a4c808c07297c000a08016a90051488090179988006e0531ac009c154fcc01a208000651c19d08060042c900092080044f02ef3480301bc08c001c0fe484016208010c9000e7080f80cff40000a124cbc0042080bf7b001a58800c08000df014eb08080bd301000e20f89ac0008080050900bee4802a2e5908000408006792316608002a792ac015c080421f0068448070080011b081a7480b408000f128f53c82300d550c00c6033cd0038a9edca4001c04b804001a080201d00101080e808001b7011760c00e084297900007c80647e24b400082389b400d20803c4f0003b8804c359a90002408173210000a8806c08004253cb370802a0379a4003c080567501206c80ae,
  0x1c1c9800220e028c0006103d28002c048200000411fc2800380800a1300b3f8806606d7a4005208001850188e88098020758014a080384b000b8c80b2080009508003590370b1003c515268005608000df08001cd10f73d00520879fb5000078801408000a70800125045101004606bbd400bc080102b0034c480820800f590307f8806006f28800bc081a785000740807087d6e000120800a3927c36c8014a54b7c00b208003e507ca10808a080607900039c827c0800c61006e1c81d40801a4d00abfc80060a9a70006007f0b0004408000a3017648800c538df00036080df1300022480185dee84003016c27c0016057ee803540803bb700f8408014081c23b0006288006153254001e128ef0003423a7c80042b9c5ec002008071db006f04802a2e8370006408011ef020a48802001bcf800ae0802abb006424802a0804b5900089881200801979013a188024,
  0x80524500045c8044634bec018008016e10059bc843608051b900cde080083bc630004e0805855003884808e08004a301eca880442df1d00046055f5c001e0805d670024d880860801d2303f914801e0272c0002e0c426c001a084370000a0819e1d000984803c05775c0036080193301abc881d608019a901783c81ec4886a400e8080397d00093c802608003a10040d8800a0806157008d54811a080518902d5d0803e08043570019cc810006bf1c00320800c0b002ad0800a0800ddb00468c8002bf7d8800164b950400060829ff5000960807208001df0800209025e2502060590900106088305f0000fc811609d3a8003a080002f080009705742d008c0800eb136f574803608002514ef4008010080008b03be20802a083d1f90000548066080092300aa40806e656f1400100f21fc0048080007194e0cc808a08010390faaa080860803cb50005d480d8203564011201e0c000c8080438d0009d08384,
  0x92704000a0803c29000888801408011ef43d90081500800aa900382080422fc1dc00dc99062400900a81d400181b909c002c02bacc0042037e98002206d914004e080040f0800869004d5900540800e751ce0908008060020000604c00c0064080024b69d26c801e08007c9005d30803e079f7c00d206095001d43192e802ac248e3000641e11b800f2080d8230001b4819043fe24000e126f0800be080538f002574805a08005cb0093d8800e4e8084002e08097d90002a080f00802a9d0b93408020080007f08000e34e9f81004e08009f703e59c80a655ba9800240800449192d508030779a9000660800ac100477c800e0803b71001a4880280800373004638812208662c009609d175b00000880361042c4000a08cb98006605231400441c2ff400340800c2595bdac80444d8c040070857b2c001e08001fd185bc8802a,
  0x802a1d00091880420394ec00141154bc0006100003d40b550800a0de9cc003608006df00f8d0809e217724001608001750be818807e081f8ef00137480480801d9500b844801a0800bb7004228812c01a0b0028608008cb00426c822e1f9d5800f2080132701ac2c814a080089f008d5081ea01d2ec0036bffc100002040c54001e0cffd0002a700024004208020c300dd7880a6080f503002244801808001fdd9abbc80360800e3b00a530801e2549ac00240805e4500140480900482dc0026a59560000c7becf80120080677900b5b8809a0bd00c00500805c09000cc4806a080496d0005a081d008000ef02bf0080ae3532b4002a08122ab000190803408081b300e7a8800c138570008a0835ec900080483d4080187101bd1c81c00810429000744804e0801c45009528802a08008ef12b7cc80a2080004f0bf0a0800864f37000700800191074370800808005bf007ee08012,
  0x800e7d02465c8078080e80100109480be0801d3f08fd308008080040711c440806408006111438f882c64b17bc001c0a9efc005a080ac27002d0080a80834231000390818808005db0305208018a786d0000a08005b320d9cc801e080112d1466a08068080038f0611f0804808002c501e640803636aff4011e08016bd092bf880302fbb7802665b16a40084cd2464001c19ae14007803aeb400140cdfc4020e3f15a8016808fe98003e0805e1b011864800c099e84b00001c80420802e370365f080040800779287988801208010fd07f7c4800808004ff08008ad00352d005a125ce00106080015d410ab481d0020e2400c4055b5403180830c4008c04d26c0006082c603000a1880542b9eb0002808003e50080a0800c7f3b78003c08016f7000c9080fe0800cb55b96b480f409a23c016408053ff005624806a0800dc7183e10800e0424f4003408024fb008dcc8012,
  0x80091d01093881fa08c424700005c804006bd84000e0241e8002a0b7ac4b000004806a0800d812366d081e2080831b001c7c805818b67c001e080003d140a008012080701f002c04807a080001d081268803601eacc01180802309003e648146080006509cf4080fa053d5400ae33885000d808017ff00384080c008008330a83c08008080009d8aa430804804b1a00064080b07d0046f8803ea2dcf400780800443010a6c801808634c900016c805a080b00500023880160802b8d03609c81262843100234080232900622881860800fb302262c800e87f580001c0802417001ab880540801a2f000ae0800e6c7a54003c08088ed0073fc805404d4c400a60801d63043ea8807e01b3fc001a08dd5cd000028800c0eaa30004c16bac800200800577005de8801208002e706064c80540815e5100016c800c0abf3400300802a01009ebc807e867898001e0801ebb013d54800c7144540054,
  0x4f4d4007c0800aa90093248024080059500288c80e4081dce10000fc837e17e098025a5c34040028080013d186eac801e0b8458008008004c100e7388006092b640016080163d10bd50802a1bdfbc0002730c1800be65c34c00180a9d04006e0800859004190809c5d73d8005e9acb24002c0fe96c000c5584c40072080063d00cb088078080059507ba588162080097102c31480dc080009707131c803e085460100020080240bd4e8001cc373800078060870005a08000f100f2ac801a40b3c8003c0802f41004e5080761f8f54030804cce401b0080112d03118c813008011a100dbcc8032044e10005e080028302553c800e08002c50800371006669002e0803eff00039c800e08003770311c0801008037a9005d6080185197b000240666780060878b68008a080055d01edec8024081f7e100171c8024081cd150000848042080001108000972bfd41006c,
  0x80023301abe0807415e0d800d00800a9304a988847a0801c99094d34800e080108007662898c00de1319a00002b12d74005808779050001148026286ea0000a080051106f1bc8086080042d127600802408051d30158d8800a08238870001a4800223d6200024080048b04f208801807de48004e08000a338f20c80721a9fa800244d85a00064100003b94d388803608005fb02b95c806c080b37d0064d4805a05ce2000620800fa728b2fc804e08002ab0f3ec0804208017ff000b8c806008018d100204481301eacd403020a0c7cd000008801077c2980014082c6c50000508028080019100ff0080083c23900144659bd800f0081e287000d5880fa0825c4b0000e481040814b490013ac80580800d01007314805c791ad4002a080bfcf0003d080600800cb52daff0802a08414c002408c9d310000348070032514009008004c7621e4c80420a27b00012080187700318c8020,
  0x7fdf00184ce1b280068d82078021c05e8e002ec0829e3f000168805a6251c4020a08017c9091f80803808069a3002e10800408085cd011b088038080003b0d1348800a4ff6ec00200800eef006194802205250000063a2fb4005cb90534002e82452000f652f764001208259000265757ec0090080119b05c90c803c0808fb3000f1c81c6080af2b00c72080ea0801aff094fbc8026212b4004300804dc90220e0809e67e5440028080bacb0047f480147f0634005a030f9800583530880164080014b00f40080181bb330002e080ec1b000114801a080031d018ec0805e06e10c004a89a97000160222cc001e08003cb006c488012a0b4d4007a08008330ee93080660633f4001c9d2f2400180800139015444816808fb4400080e687c015008003fd00ad8c80100800c9500c41480b0b2891400ee,
  0x15226c001c0377dc0074080df5500013c82d404e1a400ba0ae4b0002c08239710002188006140d4400780804b1f001624800c08015111f88bc802a04a9b000122acac400280803c65008cdc8018080877700039c80060800043047b80804a08afdc001e082c0710000b08072134834003608001bb080048b02992100160ebfd40086080692f0184b8804608052db00063c80aa0800089036c28807c0203d0009838d0a000ae113c5401b4ad7264003808018670ee4e4801c08011a71adabc801a08e180017808005771d7270846208074a700606c81280803db500317c8006080a7b900053080607825d00012023c5c002a523078000408004bd00b7908006080d0a3001374804e080157f048438801808314d100088880143304d0001c080045d33c31880320800b6f01697c800c10000172fb064801c0806d990015cc80e60800827007af880280837ceb000168812206d9ac005a,
  0x9a7dd900000c801e08022a30009f0804e0982d1d00000c8006083233b0000488060028ea80012a297a40084081929b001134806e0808bbb00052080a60805ed9000d5c802c08607970001248184082e92b0000fc82be02b0380056080276d00d714802a555bd8001c080062b070440806e0a3ffc000a163b90008404066800320cae8c008e080366b017d48801e0c2ab401d60800469022ca0809c081a915001748802203867c004e0e69280002080006d08001192cfdf500c60800985038218803c080033b0947c0805a0bbba89000004800c0801615023e04806c03e62c001c080079d054eac803608001f70977b8804e0811e1500018c80320783380016080071f05f2d4801a0803fe900c0f880a009292804440501f0013e07cfec002a080000d39960080140800e57034538804e080189b000a6480840aec1400160818b930001f8801444d9e000222d0d140020080152b0042048018,
  0x1c25340198080120d298fec81d00212d401e4053094006e091b0800100800359053f58804208001a500f3fc8384080e28700713480721817b8004403a5a00028069330000208004ff11ac1480420805261000a28805404d660000608002f9102674800402cdb400267605800088080063d00d1d0803c08c8c800d40840477000050801e08e5403000014801c14d234005a080039700c2b8805602618c000424fad40024081990d000114815201ec6802b8080d5130041f882e81b51580066080594d0161ec80100802383000dd480b60801df500d0f08028044fa0000201c0e40028080043f01350c80909080c4002402b6a4005a080413b02ded0806c080269f0379c8800208000f108001f307f1e5001e08005bf7d43988046093c79f000024801a08006fb005ca8800c17a940000c08000c50422f880f008006fd0050d88004080059542e7c08060183780005a,
  0xd75edc003c03ea34002e080006d02c8f8802608000e90394e4802a08005d500b248809a080546b000ccc80ce8797b80004080ab7300126083f008001b1021240801e0803455002c7c80380270140048cc07cc003608003710043d8801c052c20007e0804b65002e8c809c175dac0050080050b05effc82862eab80000c13dbf800620807dfb009e0c817a08006bb028010803652efbc001e0426e8001e080396b04c76c808e08001072c2fb080060c72cc002c1bff640010023fdc007a08022bd04a758812008162803ba0817c1700056c804e136bf8002808007cf18c52880060f2f64000e0801e2f1139308006cd686400a06464f4000e08003470235a880280800577cb23388062080092544582c801c0801ca500d2fc801e030780002c088aedd0000588160080021d013c9880260800f7f05f9448052080010d080022d03ca9900064b6324004a0802c77040aa88076,
  0x809037004614804e080681100f4f88002080010708002b302231d00584a78ac001e0800eb1682218802a11c75400660805c29003b2880f00804a3900c7f882787bb2a8010208003fd00569c81c80f287c003c1f519c0006084a7d7000110800a1da3b400363c45f0002a080b4e3002ea4802a227da801460800139032944811a12c66800662bde1c0066080033b29a250804208011591fe85c801c10003d103b51480240827af90000fc803608002d703f360802a173964003c083de35000294803c080020b00a104810e080094f04d580801e08b38c700003c81741767840488142414002808004ff074c7c8096080006d0800295022411003e080a8370040f4800a080008305ed4080b413c398001a083219d00017c80ea04f030004208b7de70000148028082997b0001a4808a396e8800660800089080035f0ec07d003282746800220807e910004bc8038080900700044c802808005b34fffec80200800a810363148084,
  0x2bf5c005c0806cf500091c801009479d700000c803608506ab0000308056a611940060a511a4003c0d92f4008824a824007a081023b0004a8823808007275fb5188002082b6610002fc801c01cee4007208000710b4ee881200834ecd000048824c08027770111c0806e0814f4700100480a03450e4008a0818f25000150801e0801b6b1215cc801808001bb00ea3c810a084437d00013080cc052528000c07ace0008a0803df30006bc801232e858003c080af43000190803408380e10004c88024054a80003e0800a3d0147bc801c080a59d003744803619896000620edf1c011a082dc5500012882a00831a3b00077882c477cda0003417e7e800ae0800251080035900f60d00aa0479d80168080109300114880040b019001a0103af000361680d4003a0807a690006908018080028d02eaa08006160224000e0a42d8001808df280004080156b002700804e,
  0x800043055b90809e21b384006a8cb38000140809043009658800a4c374c0006080c091007e188050080035904a678808e081c7b70000cc838c08005a700709483dc08d611700002480420800b4700a308804a0803347002344804c08000c1030aec803c051c6c0008709664004808464030003dc8096080467f003748803613943c002a080e833001e2880901c3448000408001c108004d5007dd1005405d348005aa8876c001e080038f0195d880200806a87000db8802e25379400140803ab700f9c4803a080010d011100804a08021f109fa0c80240800c25001274802408000e301342c8006a99ed001200803cb504571082d40802b6900076882f664774c003a9f8d48005408000ad019260802470279800d2167f94001411b22c003c080316d004c2480067602f8006c0bd6d00094669e2800b44552e0004806eb500042aa4b34004a08042d3008a3880b2,
  0x25358006a0abfcab00000c809c08000e305747481980800277ca8804802a06bfe80018027dc8002408004270680d0803008001011ef270802414a5e8001408001fd080034702a4010072684e14006a0800af100286880e60801d710340b480220803805002898802a4b6cb4003808000c70800115015195001c03630c01140855d3f000054805018689c00cc073ff40006080565f007cd080780800bdd0375e080dc0800d8766649882e409d6a0009c08028bd0039f88082080a76f001824807808041150003fc801412b36c004608046e500258080da0804adb00031c816c2c6e8c007e8347c8002c082880d000620801e952fb400286b0a0c00a81a1a440062058600000cc6db0800820dfc8c002a0308d00140080790700b2f0803a937a4c000e084be05000080808a08000a3080010d01fabd002e08004e17111b08018081208b0002a080200c3ee00006081caff00085c8082,
  0x8004b1a5255880163f6dec007a084f28000a0804fd9005c64803c4f70ac0008082bffd0000748042088f47700003883b82cc56800624385840048080072704d60c80b808005a7080079d003d75001a100000bcb3ea0803ab76c0c001e23aab00018041c4000020806947000b9c800a08113ab001ae88072080042501959c80420f18c00270086e269000120822a0800b8909109c808408005db00d97c8040080019108002b30099e5001408001070f96bc8018080317f0006d4800c08004190035ec8030081341d0012bc804205c83000040e4c18000c08004430065d0802c1b674800061a690c000608032ad0639208016080013d0187bc801e08003476769c88030084a453000078802a2df8c4005abc7750003e080107908b6e482ee082f0ed0000b880b4080025f01ed3080940801e0b002fb881e80807a5900584880041ab950000e89bb44004c0800dd5002f4c80fe08033ad000620808808002f900837080bc,
  0x80033b5fc33c8018084b4c70002cc80362f0c9000ae04affc001213d990000a03ed3c00a201d418002a06f9840018080014b02d234810810128c009c0800209080032b028a05010e08ba32b0000308344080916700383880a0080279500f858803608018f50077ac8014080440b00c3a480160800a3d80e698800e082431300028c8064080013d0b9b1480080800595002f24806c9e17cc00e4056434002a111b60007c080030133bf288078080164f000d08801a08057a100116c80700331ec00480aa4b9700000c806208011690038f0802813c8c000060298d4001414b67c001e08263b9000290831010be7004d01ee3f0004e5679a4003008003370cbda4800a08002ef4a3d0080183549300006080027703f714801e08000132b342880a20721bc005a08000891bfed0801a0299ec008e080107301dc4080d20800f6b0012fc804408043e10087a480160cfaf80050,
  0x4225c00280801e2b000ce4802c1815ac005e0801ae3027f90802443e34800084517680034229a10003808012bf001180805808009556676b0800e080340f0109fc801c33d25400326f7138002208007cd001fbc801a44caa0004008005db023d60813e0800bb7049f14807808053e900357c801e080015d00be98805c08001b7091540809a52ef6c00060802383004080801803e250010e9bf184032c033f0400043310ec005408002e300761481e20805957000f2880720804a5d00055c8022080017f009e4080860800805061024801008038b700e9dc802c0800a8b00181c8124098578900000c82ba08001c915af00802a08d131500001c800a0800683002d1880245622f000260802a9d03cf4c80420809409000b80805e5dd62c000c707b14001e08012b509e7f080080800283010ca0803c08031a900e9c8804808001e7031a3881bc09f5e001ea08006550f1bcc807e35ecb00032,
  0x5ee34000a080002508001fd32ea89001e08ad4a700003c801e08000e50708f0803e021104007802c92400240806ee300923c80364c811000060802a6d00433c80b408000e5080024b01c25d003408001eb080022d096a8d0230080af5d0091dc8054080095931cea480d008008f518cccc82420800329080055700e499000408032ed007320800e0805903015f8c807c18ec4c002617df40002202e65c00180bba04001e038eb0002a6323c400080cdb00d0000048054abe7c4043e0b2178015029670800300835891000458803a1ba56c003008004ff0181bc80060b7e8800240800ffb002ee080c6038b14000c14148c0032207b780058037608001e08518c500008480180acdc4010a0801b2f035e1880180637a8001208004bd01ae648054a9fabc00062094a000540800b890ed35880407f2d380266080abf1000cd4854c14ca5c00960800e1d0223e8802a,
  0x81399f000168802008009f5001dc8831843125800ba080027700754480c607043802f808047830006a881100803c9700caa8800a02aabc007208016b5055ce0804a09fbec00100800025143e8c804a080220f109b8880340800185096e10800c6a2738001a3530fc0048080024100f064803a08003f504bea0804208324c5000684806c080148d0316a480607e85a40138c6825c01c4a6dbfc00a00807be9001dac816808090c100018c801408003f105fe84807008ebb4003201c2b0000a0a98af900000c800e084c5df0003a0807808006df0429b0801808005d100998080129e195c038e3807c001740479b8000208000e91f2dc480d20801d35000f10800a0800295011f4c801aba7f4800120258d400180807991013994805a1668a0005808003a900da70801476419800041f0f80005008002e70957208028080328d00093083a8080534701eb40802a087736f0000248008,
  0x8670b5000024834e194fb8037403cf7000d80803f3d01e8008022075894000c0805c0500345c801a08058550018108018135ac0000606af54008a0e4a600010080539f000600810a08014b10059ec800406555c000863c9f400482a8f84003a08003e50b7330808a080d2350053348018080122b04443c8014136ed4000a08002330edcf0805001a330000a080119b014bec810a0800df3341b88807803333800fa08002b39ad54480120e4180002a08038350052bc80a2080028d080065b0090190038080074b4484488126080042708004a900500d01ea0806745001908817050ab1801440800419035b3081f87c9a0000280d2bd000380484c0003a02add4000c08ac5e30000548012080349d02e110804e869fac000e08003c701fb888012026324001008004091b25bc800c080013955f08c80121d9358001808008e90028f8800c081938b000150804a08011270015dc8052,
  0x8a265b000050827008572d7000130834e0805e3100330480220802861004e908018065a60000236b4ec002208001a5026e98800e080010f1edf6480185e357c00428e8a4800c41f92c00012080d96f001aac80ba0800a810a3c38803c07455000500800ab5008330803408000ef08004a30153d9002c195f1000180800ed50111e0800608210970005a4800a08628000ba08990401100805eb700d1a48024082425f0002d4812408006170218f480b4082b8d900012c805408132cb002b8c830c080011b0bd354808a08000e508002a10c162103da080580d0314cc8018080a5fb00098c801208022db004808804898a2180006c4c604004608007eb128cd0808c08c5d8001608005ab003444800e0acd90004e04a5cc008208003d7400c50806e080037303072480120801003003e30807c08002ab570df8801a0800e1d007364800a08017a502e950800e08b546b00002c80105aa7940048100002b0800061133795005a08018670017d081fe,
  0x80008308def0803403ded800020cd754002808002d72fa114804a0807f330008608024194ac8001c08000a311ef2080300800b3f005dc0806623ea94001e32ee780038287ca800780802507004b38800a080079d027924800c080063d049854800c082bfa900075c803c08463c006c0806b95007c7483028c794000943a8b8804804a0da8007a080007f02be74804c08641ed00006c8024080035b0060e4804e08001192d9f48805a1fbc8400a80800cf70021fc803e080065507e6388012020d1400661b7d3800246958d000100800e95040d708018a207e0000e08027c5004c1c80060850531000058802808005170079f88032080420702521480a008016d906ab0c8054438c0c009c493d7c003802f21c00ae1a2df8009accd0ec002a2a7530000e08006471458ec808210b81000140803ba7000ba8805208004e1a7c31c826a29b8300020,
  0x2fe58001208008cb003a8480120802ec30277008006080031354259c803a080018501b1808020080d12f002fc0809408096e50053b8807801a2c8001e080a2af000324800c02d63c0072080089b010ad0807a0d514c001e10001330b2840805408110c3000c68801808025cf0304d8802844efc8001408fdc79000010801630bed404283985cc001e080642b004168800608011a1001b1c809a0802cff0009a8810a27effc033401e0b4001808006790abf9c80d808049d3004434804e0803fcd00228080662a338400480800acf027d748008080060d011594803012be04000c37cbd4007608007730f5bb080064c4c0400060801813148f98800e140ecc006c1ed544002a15a5d0001eb08f3400cc03db04037208012c12467888058100001325ff98854209272f700002c801e0801ba700131880180816e710003b8800a2ee804003c0ba06c003c0293ac0002,
  0x136804001008006fb01857c801eadd9d8004e02b77c00061ac370003cadde58000e083c41900025c803413ea740054573eac001a0241b800ea090ebc00161ed548005c4252a0001c08060f500e9e8803c41bb300008080ec1b0011e08004098208000c0bcc400060080008b04a10080663a650c00c001c65c0012080035b03fbd081e6080207d0f1e2480f0739854004a06af7000121e08fc041408005a718f08c800a1f4a90001e080dca900087c80cc0801b651c809c80180434ac0026080045d0b8a60802859c130000e03fb84007e03978800400801ef7014b98803086ab8800420801105103af480060800de5170ec8801e08028d900231c80f88b6e7c005a082218d000c88801e024dac001e076f3000a208002dd03ca7c804608000e322b06081860506dc05a60800ed524c3188200,
  0x822e13000234810208002c501be5880200800fd10024388058081538b00019880384b16b80244057f600194084a1fd000038801208265d50000dc8040080139320dc9c816408036f702b2dc8126084759900004081980804b1f000fd0812002dcd0004605c2ec000c0806fa30165cc80080eb9c4000403015c0080035bdc001c0800449ce5af48012080236300e868801e09acd9700000c80864b169000d00897c3d0000f080327bc08c000a08000e9048cd8804476177000460e5c8c0188080016f52d884809a080005908000b30c1e0101b20e51a4037e08157190034a0801213e854001c084739f0002f4801ecacab80018080785300337880b4080895100cb10801e039414002a0802f0b000ea0801211ff4c00120801e6d004d5880366c6444001e08001b114d8108024080006b032a788048080723b00178880320e668c020a03f9a000187db9d000040800137140c88801a,
  0x80035f009bdc800c0806a4b00360c8078080034721b18480080802a6500dc648030081640f00025c802208001bb00a3b0802a080020b04890c80445281b403f40801faf00d2fc80ec080059901642c80660a674ff00000881388a9988002e08274c70000b481220872a80058883008007808985c3000018803205d61c005a2d23c000600802b3d0009808010095e2000480ae930001446b988000c08029830166f0800a333f54006004581c002a0800649002778800c0256b00012080059f01455c80c009c42c000e01d630020808002a101ff80807208000bf01716c8498025374001a0804a23008a68803603301c0016080004904ae20800e35adac001e7531a800040808cad00edc0802007e400001604bb1c0020085dd3d0000a4804c08006f756cbec806258f298001008000351e7d888014089ed000d8080089f04b640800403fb280096,
  0x28b6400100d0aac000208015bb00e7a080a60800269017eec801a090454f0000208004080017f00f67880020800c952c7e3c804017c4e401580809da5000e84807008099f100030c8018187a1c004a02200000700800209009420804a2b7dc4003c023594001c080150500fa5c801e7d26e0029001d1800160080095f1ff2c0800c0807fb50061c880060800599b2dde48018080950900c56480f20a418ad000008804e0800679008e4c811e4889d0005a10943400863fefb0003408051df000a38800e0287fc002a4dcfd800160801c7300e0ac80080a88cc00d0097fd5f00000c80380805e0d01e634813608058f1000360806c08000890ebe18807a02e8dc02e808006fb00478480f478b60400485ae4b4003814ab2c007c45c36c013a08013f3158f3080d83031c0003c08016e10034e8807c0837b9b0005708174080adc3000f788014d8fa40000a,
  0x800e8f674d0080180800a1300bd308042080065300639c8008335d5c00ca080052f035b388032080e4710055b480222d4e000026bc74b40024081ea630004e480240e246c00580800119080050b00de8500144e8c8c001e9d3b100012080139300f26c8034080648d002f04800c08012cd01a49c805a080576d0004c8802c13a36000360800463049cac837c0a272c02d6081aa530000f081d60d703c009a080004708000e303a1d1002c092a5800460800acf0036548032080a855000a48809a0806727001b3c801e0800d85001de8810a080135d03dc9c802e080257300d6688026081304b0003bc800c08002c5013e648004a5d77c00a4be3d14001208301fd000190803408017bf007578802603049400120800ef91201b8805eb181fc0024080051512c9cc809257755000f43ce50804dc083455b0004d081de08100e100012c81d0cb4674003a0a5900000837e470000c0800f950718e8802a,
  0x808b090005c8803a01a8bc007a63d490003ca8f77800b808004fd00640880180801e07013e18802a08001a3008dcc804a0802a4f006e9080280815b290004e081080802627000c9081dc080467b016388817801add8008c27137000720800f430344248004081e9230002ac807e39e508009248f83c00280803ea10610bc83ae080153701699880200b6c18004232d2b400048d13d4001e16c9b000320800b9900334c800610b760002808001f37cc1d0800e26e5340010d2d7640020080007f06e7a480065358f801361c4c3400026be8380016080169f0340748012080004708000e55992c90002080093501e1fc800618c41800724ef544008e0801a690041e88032075d7c0012080033500bd70808808000b34a052082180802e0100715080a002d81000cc080121d00925884e20800a7b01d7c4805a0854e0001608007db020f1c800c080944b010d04804e,
  0x5aba8c002e08011810da3b8802608044a500108480b41d011c001603cac8000e0800fbb002cb4803008eba9300005c801e01f9c00030080364f04f7e0801608039af01ca64813408277d900060481060800a9324bf4082ee08000b304a16c81bec407780096102cf401a804abec001208000530513d88098a463d8002a22a0cc006c0826e69000284802809aafd700000c80560802c59000770800c167998004805e528005808007cd5ff118802c080a81d00a040806a080006d080010719be650018285e04000e052960001004f980001e08002ef038fdc80686cd7cc00ea080267b0488e080820aabbd900000c846866ac74014407d9dc01860800883003d08813a35be4c0034081567f0006cc802c0808f4b00031c81e40800d3f35a144802008001df422f5c800c0802b6d01c39c800c04493c0036047d200022085766500009c801a082ca130002d88006d9825c0042,
  0x93ac3900000c80020801279026c388018080059f2913888090082e97b00012880941a6c10019a0800a633f58f48154080139d010a0482ba080046304f960801e2dd744002208102df00012081048ea768006c080018d01748083420804633004b74803c0804e2b007214800a0801d4b001f5080180801c33097bc0803c1215480014a38760004601d5a4007e08034a5000768802c080430f0007c08048080134336ca90819c08009490f05b88066166f1400320800ae54379f88042080056500382c80161086d80002511dcc002808002871135bc80547dd1bc00140834b970000ec807806975401420800df3351d80810208805cd0000248414425b5c00e4368db40044055984001050de7c0054080363700daf480fe3c46c0002409015d9000038800a72f69c00200801a3f01c214804808021970055c480be0316980048234c48001e08002bd08003d700cf0d000e0deef0007e,
  0x81bc610014f080c008013d5016ab080600245b0007e0c99f400e2258e10000c084bb05000318801e067b54000cb9a75c001e080033506fd9880300802ab900196880b0186e48014421ac400024080011b1149588016080097102ae7c80146d4d2c000408006ad1961dc803008068b1002574801409523c300002c80060810b610048e8800a080101f021b1c800648e26800d80800aa90117d8800c0582600008029ef000460290040048091febb000024807401ff6c00047f0974000c314a3c00303d2054023a081ca470000a880de098755500002481627ec16803fc08fe2000fc08190f3000348809e080038f00abbc8024080059500799c80061dffd8005408001cd08001cf0b4311001808170db0001c080a63a044c0006020c88002602e22c0028080503502751c80021dd148001e02669c0016162a20001208140170015548048,
  0x800e7d002078802a08dfa40004080146b00324c807408005930038a4801c08017bf06f18c80209d51840018543cdc004c0b241c0080210ecc0054081d071001afc804608011a5000e4080f00801a35022da08060080334700ac20800e107a04001608002c500c258802c081d58700038080540808243004478800c0801d7504a5c080e413aca80558080003b080035f0a09890072082399b0000c48064110acc006208005150091d8801003d2d800480800ab54c5d38800c077cd0000c75a368005623fa64002ac90e6801060804d0f0068ac80120800aab092c8880600288d8009c0800445003c90803808006490056e0800c08106c70035a880100dc428005c0a6bd00016615dbc0014080170900bcbc80100800f470023c4809008699401040802c0f0a3d1480280855e4000208000898fcd80803a02895c001a3e0db805e2b47d0c00fa42e2200038,
  0xb4870002c0817eff0003888010930738002c081cab30001a0808208000c14975ec80600f6dec0026146c90002a21398c005a9d39d800040800f1700e580800808009a331f85080105f8bf000e62adda4005208a660034a0e031401f2884a28003408027550d80008002080fd670000f4804c08001cd405d4480020d36a000bacf6cc4016004ef0c002a10306800ec08083b10097008082298be400360838dd70005108096080751f00270c802608001fd065978804608021b50040748018087fc2b000114805008009ef002e9c80fa080a5d30001f88074080a153000aa0802a01db1c000c08001cf034f64803a0800335039900806c01c1880018102588008c08113950009e080303a5f800016aea65c03e40803cf100297c832427e61c00cc082f42900006c80140801ea101639c806008095e3001024804e08008ef6d87e8804603e94c0092,
  0x1ef2d00008081231f000220804008015670058e0800c0807597002ec880a892bed800a2027744005a0c5b80000ed933040048080111523c06c802a0800db71bf280801608005c91bd344809c0804bbf000654801e279a200018080575f01fbf08006d00df4005c0800a81007754806420fe1400980801aad001a5c813608000c501e5e881a408005a7033e408044088b71b000038800c082c7e300026080040801db30020b88056160c34001c1906740024030b7c002c0548a400b2ad7ff004c20800a63002dfc80020823bcd0002f8801c080059508006490029d1004a0e0a7c001011f43c000e09cbe00010338700002a0801bd10039e4806e067f700030080da150003d081ae1aaccc003e398078010e0801aa7000c1c823814177400480800c2f01b3b4801e080008b08001c12d3841000e0a775c000a61b510006c46b528006e08243f500011c8076,
  0x802ba900102c806c080044f09884481c40800f430120ac800a08000490f6ea080800802303010a60800408d3ce1000048803209cf4a700001c80302431dc000a080028106cfc0801e0801cb500128480720801ab100132080360800b5706894c804802ee3c015c083e46b00023481bc0802b3300b81482941c6f1400a8081154f004ca481441616f4002c0b29ac001608006fb019050800e080096b211264803c0893d9d000044800603ef30003008018850038f081c80800a7b00b060811808006a38c2590801e0801e0b000ef4801a080020b1a3ec080a093e400002c0868dbf000068804008610310002288014021d00016008002a10657c08050080538301766083480806c8f019c3080182169a0003a5fef2c006c0806b0500119480480f8c1c00482857140014081b415000ddc8252362e58002a47b24c000c24feec00e408020ab0f7c4c800a03eb20003008000b308004ff03f901000c0800fd10037c8803c,
  0xbcf0580060081742900205880c807d0780504080871700098080dc978618001408022db001760807202fa040036080010d08002810484f1001602ca6c002405328c002c08000ef5afde4803a02c550001a08006cd0136fc8082080013708006fd0134590054634e90000c081178b0043c8800808003b9080041900de39002408002f50f2a40800a02f424006e080003d100004f074f310048d73d400040080015d0800269034141004a11df44004c08464810001d4801208006ad5d47d0801205e704000c0820cc30005ac8074080890900688480be080110b00a11080142d3a58002808003d70054a8808c08000c1016dc0802808003350080d0805408006b901db38809c085f50003c0808963012378805c157660004e741c4400d208006d91ed7e085c4081a50100012880d208038d703c73c803a073800002a05478c00440d900c0046aad1f8001208007f7004074806608018b303a158800808006d313b1188082,
  0x803ebf0004d0800a15c63c007e0f0f600104080098f01770880c40ef79001bc0800449054888808c0801e2f006740801e0bbe84d00000480120803119003c20802e0988527000024800640c788000808003ad007598800a02103c001a062ea00018080d685000310801e080a5c10018a480166d2948007e0831b9500021c811c088ae9f00001c82580802f4d000a9480fa080854f0001b0804e08046df011b44806202e810001c08013d9068dd880c201e2b4001608009ef00c6788006471bac006c02c81400cc08043a9021564800808016db08992c809029734c001c35b04402f0c0a3c4001808000e30251e48066080002f10a428801e080582701318c804e023f30004c086031700004880b40403b000120800269271e5480da0818f9d0000c881fe0c43c4000aa4d828000c0800f4f001d70803850fea0002408d016300005880545ef5d00034080285b0011588018,
  0x88c4eb00010480460a104000f8100005936d27080f4080032b12361880300b4f780020086cc0700003880d008114c50026e8811608054550143e4811a080c9110011088156085b8c016e0398c0000c0801dd7000898800a08030d10004ec800e0801c19001d18809a0800551018ffc802a080089f393e1080a808008c301722080060801b2300171c806208000c1012490801c21c258027e0239bc009a06d788000c0802ecd01b1b080a8080092b123000806008052ab0009c0811c0613180172a75e0c003808000f1080010f318c65007c1be1fc002a08381a700010880965388e400140ba80fd0000048036556e08000a6ddde4000e3cfe980058032898003e091ab510000348034080043f6ab81c80e008009ef051fd48006029ae80028080341300a3c88014022ea000940427080038d0f9d8028e0804c0102a53c823808001cd1ee8bc8186080e851000c30803c080035f08e9688044,
  0x80ae7100166880243a97400108873510009c0808a5f0005e880380803d3f008f48803a0800905014a8480f6039e280086034f4c014208612ef000078800c08000a368df0080420807a6900042c80200800e9b01e35c802a08021af0c5fc880e8ac7ce8027608034810025a480e401e7ec00020958a5f000020801008000f12e284080680805f7b01bb90801207ef34000653a640005e080091d027534805c85add4005e08044a100345081b80804b0700716082b20802bf900059c8226090b499000030800c476aa800180617e8005601b5e400660fcd7001d27e6ccc01bc080051b8be93c8038080f1750008ec80280801b55064524803e2658b8000401bf90001402aa18000a0806f9d008a3c8050080d6bd000c3480101676640020080489b000a6c803008015b500aeec803a080bbf9004a4083620861bc000a05fe98001ab7ea94006c080403f000efc8048,
  0x800ed1004ff88054080029301ab508060038550002c080170f0024c8802a04e3f40016080214914c928809e08004a3003cdc80b2718e1800060801fff03ae2480a8080242903fbac80b40801b251c30bc8030020c4c0008315f340034131d0c003602f130006e96c6140028080c56b001404801a0800053033770803a022644003c0800f4f1cbd7480a40800b1100334c81865b565002be48944c02b8b63adc0034082eb430002048030080006120e4dc800e0801273132e60802808002235e88d0801e0800d4f009d14801a0806ca9006220809a2387c400181621d400380816a0900188c8028026e2c0038099568f000014801608003d13512a0800c0f1a8800180801d5d026f8880740801cf300511080040800d85009108800601fd7c000685d4f00048080064d3d32008096708354008c053e3401204dacc4002208352e500010880123530340006,
  0x65ec0006a08014bd166fd4804a052a1801140800065080013d09bb9100046f2a180018080032b034c98801e08005e74043ac8042080048b017508802c0800c3175a82080d6080157f00da9480388c3d1c00cc0808a19001d2c80ba33e5d801ec13d260005e0800f670445a4805016040c003a081486300039080300804dd7005af0802a0890451000114801e08050e3006de0800697326c002c08013690602cc80f008041b701415c81ba060df803c009c3db300001880d8cdce18004a0bb5dc001247c080006a08694c0054080122300b0c480f65426880006080045500bcdc800e0807c1b001a5080700800883006db080080800d8706bb0080825d8cf400141bd754006008009772582248006080011b00d95880160800b5700270c80ce08044ab000ec080840dcf2801ec0801145001a20809c0841f8900008882ee59ca94007c5cde7c009e44ee6800fc08075fb0007a08034,
  0x809e8f001248801e08038b7004ac48030bad7ac00780800a5705991c807a080001d08001510cb5e90136080080f2fdd5c80c005e224006e77a8f0001c08003f50b1378804a23ba44001008094a5000744801808000c508002510744fd000e0818b59000698803c080146f001280847e0806f4d003c2480029d9b800004c42b280026080025f078c7c819c01bb1c019a080124700124080ba03e6fc006c07cd5400b408000bf0c53cc8046080013318bb80800c03946800322241ec001c0802e3300d11c803652ede000260802e6f00094c8004080050900b55c8072264d68001a080036d08003fb0078d500ae0803b03000458807e0800e5d001834817a2bf208001e0cb5b400164260c00006080025f1f13dc803c08016eb001374804e080178d077ca080fc04b8e802d801d9f802fa0824e330004248004080321d00051c80a80815fc5000bac80143946640030080194500b7d48064080bae30006cc800e,
  0x8003475aab4c80240801c4b00e47c8034045f9c00f2276a48004608193e1001014803e955e5000540800083d35178805a080684d0012948004080064118291c8044086d2dd00008c805229baa000240809749002928800c080013d01e3c0801425d7080148080114500103881c80807169005c28802c0729e00048ba86f00022061fd401d614d6e0032a05f864004ea197b000fad8d20c001a3ca41800400800d4f00475880060806e030002c480c03b8ecc003e08006530029808006047bf4003c08032c900db14801008001cf090bc480320b5c0510000088046a773b4003802ffbc003c082bc4500008c82640805921001d0c816e080475d018c2080040800fd301f578801e0532ec00028be1e8004c080a3f1001680802a087976500009c800c140364005404fd34005608056b100034081de760f44001208000fb083d6080aa080061f01a39c800a,
  0x805aa90002c8804675d1dc000808000fb0e1dac805a080007f080078b01ec090016080545f0009fc8006080b7c1000300802c081e5750018e880280800a9706c70880e66763cc001208003d7403c888208083b98d0000788302080115f1c93b481e005740400120b15f000be024bdc002c01a77c002e088023f0000c080b008066cd0045e081480802b6f001530802608012710012d4805e08004439f649880124a9a24002a0815f97000270805a182ae4005408001191155fc802a039120003e524f9c000c0c7e4c0096080fc410044e080a8081f80d000b30803c244a68005208084770002f4806c7dc6c4025a0f8768008202688c001e08210f10015d880181a5698002a080924700d6748030080329f0015b480fe0803fbf00efc8849caef2100006080041900939c800e0816147000aa8804808090070005688036080ad5300074c8010080883d0004d4806008005a7005154800ca801a40014,
  0x80013d053a88801008006ad076ab880020836440054080b82b00514c804258c708000408053f3006de08078080929900ec70802c7c385800340804a390033908014ba06080096080ac5700aa8c801602f3d0028a19eb0c00a2046a1800a00802f2900b538804408005d500289080160214a400b002acec00288d5acc0048080485500b28c8008080135d287a1c855801aa64000c107e6c005e0796b00006081b3310000b48048080037702979c802a01a2e0000805f4d00076a81074003015b7e4000ed241a8000608018eb038e24802e407dc000240800a85220128808003e4e800be03dbb4003c0a5b94014056171c018a0849a8f00015080420806ef300045c80325e407800180315e802f46dec700196080009705ba64801a08004690ada708004080156701de08803c084ba130003908018b32260002c,
  0x80b48b001d4c80260800107636fb8808812ddb80032080812f011fcc809a08000b508002e303f60100240800b152930b8818e0345ac02e60843633000090801a259f7c00b40452540028080064100dfd48086019f58007c080130730c420808c08007cd0055b8800605116403280801b9102043c81ca08007551e6ba88012a58554000c345c4c000a02032800300801af3006a38800e0812f310000ec80280233f400560803e87036850800a019e54000e807920005807c29000780800035071340800208011ef00787c801e089e00001c0805dc10081d88030080c4550004c8802a086da3500003c8072081693f0006f0807e08003d700549c81b00ad5ec03f008092b900030c80086b64dc000a781e900054080006b04e4c8830843a25800c00805b3d00593880905814c80018082349b0006f8800c0800ae5008570802878d02000ae080102b4514dc8008080ab1100070c801e,
  0x8004b10108b0803c08003ad008908804e01c5640004d7339400129f73b000260827c070008148040080704f0002ac8026082464d0002f8821c0800dab001ea085dc0800a3d003b38801e1c96340036080026b0097c08010080007f18d9e0802a09b2d40006113040007e03e1b400720800283028fe0800e2316d40024128d4400240800d8500151c80060800751561d7880360800b2311a7ac80100800d2d004ca4800c097481b00000c804266b4000036083c05b0000cc800c58886400e6641dd0001059853001ec08008a5004de8859c08006653e9380800a2696f4005a08008510097f8803808019b1081e38808285aff400f812d804002e0db3780098051bf800463b928c00840800e3500420c800208097d9007570801204805c001e080056528a5308060080033b009cd080041da4f8001a27364400180800a6f02afdc80120815eb30002808046,
  0x810bb300446880240879ea10000808030088fa0000a029814011a08183650000a88012a4bf2c00486b099400060f589800660800dab0022448080520954021403afbc038604c198020e04c89c006208002ef487a78803461071000bc08012790315b8802a08000b50217dc80d0096d5f900002480060800061947ad880060846a6500012c802c0802629046e4480360804307020858803c53e970000c0eca680034026a30007e081d8e70002f480021f31f0001801ee20001e0805ddd00a5ec816c0b468400b60800049080008321692100488f3cf0000a0803dc900d2cc810a20ceb80004085cfed0001208042051ef400ae6003c0032a0808837000234824008112e5000114802c081147f0003dc802e080027704df28800608049e1000a5c801a0804db100471880ae0dec0400189a452400720802f75003fc8801e02e72c003408a3955000024801a,
  0xcc690000853b040001e2c2f4c00660b11b8002208004277495bc80480800aab00eb14800c080006703468c806e1aff30001ca95b28003602a624004a062ee8000408003b307d790801208022030015cc80a80a1182300000c819a08009d91152b880d808008e90d66d8813c1c3fe0003008c880000608011830182ac80441de9dc004e0800053080006d034c11005203156c002408006d9004cbc830298b72000ca2fccf401f22d7818002a0800509004614805045928c002a080009d026360800a080122907b03c80020801a170008d880066bffbc000a08293b7000078804e4772ac03740861bb90000448042094b12300002080ae08464690000348030aff94c00180816c99000224804016097400488d497400189955bc005608000df0167d880de28159c02e0b13c540104085b7c0006080017b080028d0122d9000a071544000e,
  0x52c100216320cfc0094080051b02cc4c80b608817fd000070821608072b301566480100cf39c000608a68a3000078803e09616c000c08010af390cbc801208005cf005bc080d84db870003401abf8003c0800e2100ef10803c215d1801100e28c800300801fbb00165880400800eb95784788126080074b00dca48036080002908005030eb681001a083466f00069481744ac39c04bc5161f4000a129e58000c01a6400006080b49d003a5c805a080025f10e000800808001a3014f308048a15720002a0800c9d00bf24802e0856093000030817c0800883250ce8807804509800d608cd1c9000024810a0800b150b2658801e080031300e8b4800408560110000848042080050b8add40800e2ae27c0010080142f248694805a0872215000090800e08002d700ba1c804608029bf000858802a0e73b4004e0801993033648802055790802d609de2c0450080098500adcc81a808106910040bc8006,
  0x7763c0046080386f073de8801808041ef0458888038080080500b4c88066049c0c003401dc340074409c3c003608761870000208012040c94001e080253d001c408042080048141228c806442d89c0104080867d00994c8018a4dbec007856cb6c017eb4ddd0016817e9800018080021d015b70801408080030026d8801607c3bc000e0800a57193ba08010080087118c540811a08076df018624838a3672a8000e08662450001e48078092376f000044802a083585100033880ea080061fa8cca480a00e0fac012e08000e3080011b020559001e080025f0e0f9c800ab77398001e08009779ffaec803e0814cff000160802a08044090034248060045ca4000a080011509eef88098123db8004e081762f00085c80a0085a9f700003c80204daf6400128d9e38001c08019991f7a30800e092a7f3000034801649df28000658596c0084080a17d0009e4805a080015108002f5050f4102d8,
  0xc434b800184ea6c800240813c790004208030080070900ea0080120800407b3f9ac804801ab5c0024027aa4001e08009eb001c08803c0800083379110801e080113900171c80240614ac010801dbec02d0081bc350000cc801e080052702e560800e4f4dd40024081831f002164800c08007bb221ec4802a02717003302d107000185f06800016080397d0006b48062027f50002808010f1002340809e0803b2104054c8082a52d00005008003fb14a6e0806cc72ea8001e3945ac001651126000ae080022d0bb6a4800e08525d10000f8800c66c65000700800c730a2630813426f458000a230ab4018e1c373800700800397093be8800808071c900e2a8804c08ef34b0000308018025e6000600d9860003c0807633000a08803c085c5f1000090803201bfac001e16219000d008001d3c7c050810e0886c9b00006c840e0431e80032,
  0xa98dc0036080009d0800305029d21000a080135709cf24800ccfa0440002080464300077080b2080007f08000f115bae50062080103f031058811408098dd00056081d4080010d08001c903a239003a08016d3040164808012bf5400dc08002dd00b934804808005c900d3a4800226238800160800871018e9480120bbf9800208a5d3800220ab804003208000bf022c0083d6080bfa1001374804e080051104f09880600825d9300067880080808dd300a768807003efe800081dbf58001e08016bd036dfc80460800b3f0079b0801218a59c0086080006124f8008010080006563ff6083d40cd61801120809b6f000a748018024ec4001a16f3700018080023345a180804c525408000827b908000c08004a9003140807608072d90005f48048080325d07d54481be0d50e8000c0289d0017410d1e800c6084034017a974d98004e080a3550006348016052080005008007e10168a08004,
  0x249800048083f9c500005080480800b890034a08076082296f00012c805a08009a3116ac080440800959020b188034080010d0397b0811a0800dfd02669482f40800c5f01ad84809c0804f090009e4808c03c694001079980c039864a4ec004608016e12769d8803009084cd000018806e0802519003044801e08016250314f080060800241062cbc8004080260501397480205da62400128814880034083eb790004b0805c0833c1d000268809c08055ed0039408034080f8e7000258806e1c235c004e08010c904d4208034080150b0cdb188018c5eff800080804b31006848802a1f3fe400c40800c9d01b8648134493174014e08024f50067f880200650f80012045824001e764df8016646af64003608000c1072000800601da9c006c10f074007a223468005e0800737039d2c84d4080082902e28480080392a4007e0a87f4b000008805e145be400141ac1dc0024,
  0x1ae5440028242c3400082a06bc002815a52400241db22400060816c000c60f86f400ba08e7400014054b080034080021d2bb150803c081a7970007f8801e080227f067944805008023ef0010f48012080981500d17880161444d40156162ae0006046eea0011a0800bc33a8fcc80aa08037df0004d8805808007c30e6c8883440801b2f002d2081680802813003010801001e870008002f45000180817c0004690666c006e516f8800600818bd5001aa880240376f0000a0e8dac008a1c972800ec09559e700001080100800595004d70800e026d5c00100805c7d008c34801a0f014001f6145914012c0d347c005602b1900006047fec002408049ab0004c480308db30c000c6f11d40048080121d01d5b4801e10fb38005808003b333a15880181df6e8000e0800223007bec801e,
  0x805bd5012108804a088bcab00001c811a0d7b30009c18edb803f00a546bf000008802808018a70a8018800e62faa4003408006fb20cd2480120800427003cc0800c0cb7a800422a1b24001e2f7a3800863b8b8c0012030f8800100856615000108808408001610395d0800808003fd3652008006089f69d0000a4800a0485a0009c080078b00e358806e0800a75019dfc81fc08005db218fc4838019d9b400943d680c0062080abf5005938800c0804fff002590800a0a08d2900000c805a1df2c8007e01c644001e2f4690003608481330003e48012080008308000950326410050025c60011206314400e6080033d02fbf08010080022300a4108098058220006608005fb08f7c4802441e72c001656b320000808061cd0018b080fc069dd800524f449c031431b49402e208000d3088bf8801808017b91bc5788046080051b002dfc80ce084b9110000508036,
  0x19e030003e445424005e080093501cf088032044b34003c081e6490001348052080004f080018511d8e9004e083613900020481740e17bc00e608008dd10092880840800593267260833001db40019208035c300f17c8028080035f008a84800e08388250000d0801212b684000a027228001e0800199008b1480320821cd30000e880be08036590027b480fc1026b4003008442570001d48296d2d478003008012c1001058801c0801a2300d5c0800e082888b0002b4800a08c0985000030809208046f900332c80a2081f7cb001088802e08004a902703c803634632000309b550000301b25e0002a08005573f0e94806604db800026080cdc1004f9c82b00800869190e848122095d49f00001080160f2f9400360508680018035dd8002c0800d8d007310803c03de38005269c78c00080807beb000464803c0882bbf000134808e8e3650002408000e335f3b8801e03aee4008a,
  0x800cfb0297c8801e6f1b1c001c0398dc003608002bd04d988807e0e444400e09ec6e40144081c30f000be4802202a4b0001e08017771f6734804e05e218002a08092c5004c74802a08003ad184e908054080029308b938816a8702bc044a10d3200036068d2c00b2062610002c080022304848880580320e800b408013570c2820802a0800ffb002154802c08012b50cc0a48046080011908053880a41b84a0000a080103d004794802a1892e8002483b8f0006c080002b080004f1c5c19005608b327f0000ac80128dc5f8004e0800f6732206c8064080010f08002e30107ad00208f773400948fa354007a1d2a480010186df80020080004f0eed18816c0805f09000570848808001a5205040805a02aa0c016c2a2cac00206c8d4c001203cad0008e035bec002c08037f70044148136719070005051a7f0008851a2c00048,
  0x80bb61005dd8801407b140000c08026c9046e8880640804de1022ce08212082be790001cc861208004550657b88202080065b01aed4801e0801b2f006fa8800c9a86c0005408050a1000c78804425781000300808065008390801808003053751008018081268f0004f0801608007458643cc800809146c001e3cce0800040801f7b030c30804805904000301b16e0007e07e7a4002408019810720cc80082ae71c0058081770d0000b480c26de6c8004e081e540042080772d0011c8811e0208a400f64f0dd001040800503014fc880e4227bc00010080058f97866080080800481080063d005c51015c08609970001b8838808d266b000018810a1850ec004007be34006c080a53500162c809208022090014a88018080268f0027f8801c08000e317ba1080c808000c50800185265341000c34077800340228c0000608045ad0118148002082fb81000470800a081845100024c808a0817ad30015188098,
  0x1a5c5800280824313000fd880506ae0b8002e1a234400080820171000094801608000f105c040808a0801d5d0037d48012080064d457ba880200800ac10049a8801c080015d00da7080801de330000698c14400780812605000254800a08019db030600807e080014b2a4b6c8036080d6ed002958811c0894fab0000208046080010d161b4480140801fff0d5c4c804c080183705700c802c0c9a7bf00000480161376d000f00213900336025a7c03980830307000074811808000831997c480960aa8c800380801d990259e88018080349d03fec88012032e9c0054021874001807a79400820caea80002080009708000e5021f5d002208030a90127b0802401f4280002090c07900004c8006129db8000c0801a7d0029e0800a080038fb6b05c806608001a5a195808084809ec8002608016070034f4802a2e0bb80022035db4002c0803b110026bc801605dc300044461a580010,
  0x15fed0001230105c003074ba1c00320801039036128803a0835ab500033c806022cee40006081d3510008e8804432c720000a08003732d99b4801843011c00ba1a4c78001a08006bb07a524801c04e8ac006208019c70015b8801c078240002a354d8c005a08001376f001881d60420a4004016b3840018080722500072c809c08111d3000714804e08125d1000318803e01d78c016e0800119020b7080160803d6f03bbd4800608099bf00ab7880360801f4b159a74810a1ee458018008000ef317a9880940bcbb0001e1ef03c000c0934465000024800c081bf3d000864802c080753b009c8c801e080049d009310800cd4e108002208025cf07767c8032091437300001080100800f7f0267f0802a08011a100546c800c03ab84027e01c3a8004e08022db00184c801c072ad400740801de104e2fc84ec0bea94700000481f208008210073d0800a6cfc24001a,
  0x80513500c2f48066080024b080046901d0a1012608005ad0a098c80201d40ac001c04395c005c0800f31007f94800c08182470000a480be080006b0427b080300802f4104dfd08096036f9c000e48e098004208292970001f4807208002390066408010080204d05316080900803551001c8083ba18a4c4033e08041ef020b30807c74a948004409db700058512b20003277876c00700800be908c4248066049950001408003fd00adc880120805a67003944806429762400d428f034005208001df08005b300f6f100128e224c0026084c1ff00028080041ac44800120805cd700081c807a520ca0004604fa34001a08005651437a0800c02c6f8010e08006f70a14c4828808033f100d30480a2080110501ad6883a87eda6800d60800b6f0bad44803214e7d80088080033d0cc6d88096080023b00f6fc800e0801e07045fe080661df6fc00040673bc001e080236b01c1708060,
  0x801247002c2c8004080010f01b75c800c081d7f1000b04804e044718012e0802383008a5c802843b0fc03ce2ea7a000225f5b6c001a0804e530019d88042396e6c0004080026b09a02c80140801a2d02c4f480d0803c9400260804831000488809a081a99f00011480426f3c9000f8080094d002860804001d4600012081763b0001a48090089903500009c81fe3289e00074080040f00e0388030b73a78000c038680003601f0dc0382054db000d408041bf002fd8806c0803cc7039230805229ed4c0044271aa400160283080036080004f3404ac8006af5540002c1fb1d800843bf42000d00a8cc00036081409300024c803c09dd01d00000c8050080d5ef00533c812a593508000808115eb000218802836cd68026c04b2b000d20800a9f00f0bc803416bda400128c8f8000ae7307dc0008c6fcdc0034,
  0x80312d00121080c40e6c5800720800e9b66d1dc80e008001f305129c833a316b30001e08001371f031480420a5a5000200817eaf000650801c2aefb8000c0800551002a00807e080211310ade4809c15b0040012080021d008d788044324ce0001e0813a9900035c800c0801c8d013244807ebc53f0007e1b73b400e220b2f001e00800095080015b0a7fd10080433f7000600cf770003006c19000a808051cb00032080340ec148021204ff04010c081e91700038480020877135000038804607adcc03fe080009509c61080041d7378001e080029501ffec80860803b59003aa08006080128f123bfc802e08003730058088054037e30001e205c8c005a080b66f0059a0801e0b67cc000e0801da5002ae880160db354002613e3b0000a8c796c002608016db0705d0803a0800907001bb48236080d4930001d0800a471aa400a4080010d080018d0ced2d01c8,
  0x8026590aa844801a0b0fdcf00000880241595f000462fcfc4019210da00005c0800e350a3178801c0afa1000300800269008f7080980832ca50000808114080f44500096882e60766ec008001b2a400183a55ec01ec080340f0156ac800460ea9c00548a09fc008c02a05c003a080c7ff000618802a622ca400200384f4014408608f500011c806a027978003c080991f003060806202b2ac005808008add4fae4803c041064001408188b9001fcc8076080017b066f608048081c447001770828408013370cbf68809c080002908000b30b58b101840599580018721d88001a0805d190007ac80a0080020b317ebc800c0801cf904bc6c802657370000341d57b80014080033b009830801c0800af1007cc880a21d6eec003c08059db005dfc802a08001d300916880d808447bb000048815e2844bc007002a15c008c03d964009408006790175748056,
  0x805297011370801e08035b705f2a4808a0801b41015de0801203780c036e01ae600036087328300016c80ca45d560003808055b102ff30800408005d10067f880240801b050014a08086a1681c001e08023ad026678800425185000021b6d040034086343700009c8032b91340006c0801807016558800a08007550028148008068a64002208001bb05700080429b44a4001e080079d0039c0800e080005305c9b480120800eb7065900805e0801c73000e1c80f0d88bec02f60a1008004808008a54a5168801808401dd00038880660802c41002314801c07d04c02460800c5b08446880180800b29017b088026084c73b0002fc804e290630002a0801b3b0017148042080080f048c588004080008b08000b5044a910056226b640070080015b437844800c0905209000054802a02a348016808013d5001cf88086025034007808094a5000f7480067bd8e0006a099354002cdae07c0004,
  0x803ba70028208090080010d04e18081a608000b50290b4810c08004cd00a43480de08001990800277009c61009c04d7d800983c8e78004eb96c0c002a0cc5c8004e0873691000064804e0803e290020f0801608002330800259043bfd00321800007080006bd98dc100222a72b40078a74f2400560d1ce000963b74dc014e08aa833000018831e0804c8d0050948050553004004208029230128a8801e1ed04c00160e7db0001e08001a305ccc48068085b9330001848024368d8c022e08f9f7f00002080780800dd3068e908022082fe4b00006c8012080411105a9d88026069b1401000a2263d00000c8126082d92f00021080200803a2b015590808425b50800060800af300ad448016080a5df009150800808bd04f000020805253613c0018080128f002d9c804424350c005802d4740078080c00500021c845843a59c002e1e3528001a083c35500005c809408092d700018c80320639b80034,
  0x28d8d4001a0c63a0003a04ed4400300802a8900909c800e55e250001c2f1a08004e087dec700003c803e7d6b6001ba221f4c01aa0800ed1003c78800c080020b08003b902550100f2080042d0f727c803c0245d4001201ca8000ee4d1a5c000e080bbf9000a4880183e26e8001e081599700320c8010084248d00005480309d2a14001a0812c010016488054c2fd40002454f1d800600805a13005d08806a2b9134003e080868700029880a008000a7080022d08872901ac08287000be17ada400b6037d1801aa0367c400840800d03062764800c3f1da4004608000653cf3a8806c08037c9019f5080146eb38801081e9158026a0a9f1c00dc60c8dc00020804b5900248880763ea024005008001eb1a6aa48034083bbe70001d4801e08007cf0069a8804210feb4001208001370800287093151000610ef6c009208004a3017fc080d0,
  0x80c4570016e8801608009a90067bc80ae0800c412d11108032c7fcac000a080121f299cb8800608036cd00045c804a57c7a8002a03f91c004608001f300bce8807208034f1001e6c8050a0b51400041356e4000608e3f81000060806c081d3dd000d688066080077302c55c80180801cf307901480a4085770900014c8010080167500681c80d80df3d400ea08005ad009de081760801d41001d5c85c80800b5d01ffd480086e2bd4000403999c00383a898c0016080066504197080382e2f8000180801565002450806c080055d0048f8800a08002f91a771480300803509038a8480020801ee3030200807c0800e6b0f2958802c47e6f00004254328001e0800c5b005f1c806c080251303b57482340801bd70355bc80680800a6118f2748010050004000e0823b250000e081002318a000260804eb5006e2480105fcc7c001a044780003c0a25ee7000008821a11f24401ca080094f6e56408076,
  0x806c3500374c804041190c005008000e303ca0c804211e330000408004e1012e88801a27b264001c08792fd0000cc8038041d7c00247492840024773314002a0800209015268801e019b4c00480800371753dc4800a356ce8001816a478002a0800b6524183c80aa06b7b0003a08005db01a1b4804a0b5fd8001e080047f0387ec80ac080485900d5b4802607e98800a80db088000402577000aa0f1ce400d220f678071a08002ef1c61248042080011519df008022b5461c001e080004315348080d844cf700018083760300012080c60b438400626d9c7000221382f400260806e45000640802808136330000f0802a0812f77000264808c0807b1d0002d4800a3a15500030080005906243080201e2470001c080028d12202880020801cf909df24802411a6bc000408006c51be4e4800602c868006008373370004988080,
  0x8032f903164c80c4091602900003c80a25a92e8053a080041b0085d481d40800e7509ff54800e0800a990d5080800a02ccc40038080013d1d23cc801608011810c7bf0800e080ddfb000d0480060277b8005a02ea5400460800b2d0208c880080802ccb000dd88070076638002a079f1400201401bc00060804d95004cb880b408009ad01a6308030126d10010008001a5008910803801c6600004515e08002c080365302ad4080a20ce6e400124dfca8002e765e7c004208001b1080033d04b4390080155f4800780801ac9010d6880480800ac14fc018803609e55400060800805019000807c080801500a608800e0dd06c000604b9a000180801115000d10802801a16000022e8a9c002a08001d308001f704bd79006608009eb74f32c801208004c169e55880240820c2f0000d08088080064703b6408384850d28045c01a40000de08004930d428c8080681adc0018,
  0x8043b50033788444080fc59002670801403f9f80004420de0009e080d6870010ac801608001eb02caa8801e08002650d29e480080800709041b8480423ba698000a081653d000504802c03e2dc00161d65b00014669308014e0800b8900753c80361300200060947a6002ae6409b40024080e43b000ab4803c031f9c002208038e300eb8080260329bc0010080108500318c801a08069970035e0800608032cb02a2ec80181c67240036084d581000248802e0800a57d07f7c821c1f5c6c03560819661000f688064080006d41d63080200858a1d0000508028080006107896080962184b4004a4297a0007208092bf00cd5480be24a380001808003c7007dd0819ab9ff9c001e37d26000300800a3d02fa8080282935b0001208432d700006c803e069cd0001205720c005213f4e8003c022bf000620807ba100022481180804a7d000a5c80ec,
  0x8006d9878134802e08002d7009768802609f37c002208002a5018af8803208007c303197c8024080020b4fa0d4801608004eb787530811c07efc800300804087015e48802e0805d4100357c80022a7ee8003c9b15e0004608000a70265d4805401e26400362724c00246080010102e5cc802c08002d702ca8c801e461ba0006c082924f0000e880703734b801e85a4b5800be34dd9c00b608008150edb5082c20255e400780a4664001808001af5ce8cc804408000f100f01c807e08022f70ee7d8801008002510800649009b890038080006d2a4018801c08051a700444080140801a7d0015088006080065b2e6f7c8046199c80002cb5d24800280825d810010c88032080349d005d04802e0307680056142c9c006408017e906327c80120801069102180800e080163318d3fc805209cfc0005008002e71134a0802e0ddd9c00183604ec003810eb2c00303eb12c0136,
  0x21c9800720800d0300484c8066a9b118003408006235ab760808c083d68000639f614002208033c105f5388024080068306d950807403e128001c080035f0b41b080262d44fc0012a29ca00018080ce2f0031308058080047f00d980803e080020b2f6b84804e0822d690000c88090410d380022080064d00354c80d801b69c019811795400c0081819d001aac85be1b5a4800061b885c002a08089b300046880085d1088001e0800a9302b0ac806408009c7006aa480020805eaf00725080240802e1900221880240801a2303efe080ee080009598d27c80e6137a8800d202dca400307625b4003c0805ced00b6e4806c08273c0204081239d0008a4803a1e6948006c08012971e28508012080d315002e8c8032090518000a1177ec001808008c3040824854e360da800041448a0000608012710402cc801e0805aa900106880660802345000e34805c,
  0x8685c002423084400420e6190002a080028300d10480200804e9b016b148096080004708001750c6b51002208000e56fa80c80a4080d9510060bc805808002930645b4802a30978000061f536c005409fa44000244346800220945ea300000c805c080018510cd2c81620800aa9001f2881aa080501d00175c81020803c85001150829410c43800227df0f4001e0f05e80006a0fb6c0014b22664000408024b501173c80487e66e4001e08006bb10aa0080240816d5300205880321e8ee400120801c33003f10804c57b7d80090080033b0800841005bf900d2431cc400b60800f2509f628805408021dd003940811e0800d3d294bf4800c083c64900018c803c0805597002cf4805a0801d21000e40818c05cec8000605349c00aa1cb6b800063efe0400460800043080004f072e71002c0f51e8011e08010a30024cc8260084027d00010c811801dff401c80207b40032,
  0xb9b50c001408660d9000074802e01e69000680800e3b00b5c0806c1d0548003c7901b00016080024b026b148012080177b008b20806c0802527008ef88030080047f06c798811a2116140302080228700e290814ebae66400ce7d0d9800c60a7adc00280801d1b0032f480364b6ff000ce080041904515481a8080e46d0002dc80d40821b0f0000a4804c081960f0005dc800e08008f50f48388054080007f03cbc0803408006a3117ee880300800115031a28804a176d74003c0874aa100016c801c0b38bc004a0816fff0006a08030085bff3000040804c081745500022880601d7648005adc1b740062080977f000830800603dffc006a0915601000030800821be0000100800b57914be0804826f2500134080534b000e4880407a6cb803e0046df802c4080029318f6e0811408052c3000ea8800a81b2d400fe01a0380016080eb39000b348042080020b0ad958804e,
  0x800821021f48803008098830004088042071634001802c3dc0042080f13700012081340801f910068188100078b8800a20836de7000564813a083a739000040803a04857c016e0a3d10007e08002cf0313d4801a0802e79000640807c080207d0072a880140941c65000020803c100003b05837882bc5691f0003208005297a0024800606694000460804787031434806e037a78001608000b5080015b151075006e080457f0012b0808489850800ba08027af0009ec809a08011631855e0801208045410228548074080b23f008b04800c0800985002d14843003e58c00060805fe700039080020c5864002a0d8f5800520801615063c0c801a0801843198f208016bfb86c001e026dd800a2021684001836930c025a0800f6700bdb0801c5da6f8001408005b3023470806608002e300a244820a3e18f000e80219c0006c0807957000dc880020803577000e3c80120487400016,
  0x61e54003c0805617002db480124412d000780808ab5000de08018139470008008005d5a84fd080be0800d2d1f46f48014087757b000064811a08e673b0000588204080169703673085f208021410075e4800c0800c5f00633c803c08029e902427c80c80801073009c9480167eb2e00006083de3d00030c805008006df01bdb480180ad954000a5192700036ce901c005a0800047092d3080140802f57031f288048081a70d000488803a12354c00180981efd00000c8008cc42dc00900469f400eecf538800260807af50110bc803c095f240030029abc006a08023590042f080440807b2b0039e881ea080709100fd448164240f6405b81a98cc0010080035509e4cc80a4186d04008e80cbc8001208686c500002480080800a491456f4802a4f2df0001c080937300bfb88026080219700087480181bee8400120800fb30c43888012081066100013c800408022bd01a064808a,
  0x81e4610000b0801e0e793403dc080110501278c806808002cf01d774801271028800ac080bb430001b082d608047cb00201c80020805441003d6080e408bd5f500002880ca080019105bb3c806609589800320c71fc000608016b5096a28800c08026c309e410802808002f500bbe0801e080422f002334801a8d3ad000280811bd50002a080501354400066080474d0173548072080b0b100bd50802e28c224000cd0bd5c00023d1b180024080296f0b5f90801e0357640028080079d2402ac806e2ae9780298982458046a6350fc011858bf0c002c3c9c14001e80e8e0004008162ef00012080060787ec005608016e5106fe8803074aa88002408f129b0000408016080025900d3a4805a14e560004e080038f022794800208008dd0206c0806c0d65280006194c8c004c0801d41033cfc80680c8f74004e0803c6b008288801e080dc270009a48058,
  0x2f920014203318c00babe0c08006608009551f62b4800808086170002bc803c202dbc001603b2c8008408005d10073e0806208020c500266c8028024dd4006e0805efd021ef08042080119b006fec8004081bc9b00024c80260336f8001277587c006403b334005409177c00c608208d9001248800c0802573088260801e0c0b04027808d3d40310080166f13b72c821e080e275000de8800479bcf000540a1088000e0bc9be70000048024081e8ff000d3c804861ca2400940a410c000603ccc0012008019cf0a350080202809c0002e0801edd000f3c8018029484005069eaf4006408020b10064d48044080159b001b64802a08004fd083a10803c080411502f668801813d42800460b358c00320a37fd1000008802208001a3074f34805c0819775000a4c81ae080320907b600809c4c83a8001808002570467e880063a0aac003e,
  0x80003548c22880140816a77001910802408004d535b94882aa08dd5e7000054816e0883693000048803808001df1af348802403142000462c11a40002094d91f000010801c080026b007878806801b06800420802f4102722c800c081663f0001ac8016080a493000240801810c410002c082502d000688802401e670002202c99400480a03e0f00000c8032089a28008a41d16c01ba0800e710094b0808c0800161080018d051ad9012624a174000608001b716c6c081aa0800be900148c818a07d5f800c24d1eb4007e82be0802860803ca700452480126074280072081c7e300015c8008080f977000104803408000df08001bb1edefd402a2254f8003c0e5e0000060800305034134800863d21c005408023b10135bc806a0803f590105d8803c08b164700003080381df1800072a1c81c00ac0814b8500012c814a42243001040ad45801ce03af6c01fe09d1c470000108078,
  0x44cc0004808006830091708004089cca300001880180807b170008b88002091f27f0000448022080015b01155080545f5ae8006608dd123000054806c08010a3156714802a098370000e03dc3c00240808365000bbc810817b70c0246019af0005a4c46540256062b5004a60803ae5006d5480040a0d04000212e5b8000a08001370c5b74c006080032930964880200800bcf004a78801cb94240003e0e58640070045c6c00180e29ec000c0801f7b1686548050080316d020404807c08052c30007a4801808006d902d81c80020800a7fb0e2d080040813ddd0012d8804a058f5400040801e8f007fa4800c01f47c005639ac88006608003d7080044f005e0d00160801afb00c6f080f06624f0002c13eb98000c0f4ba00012066d040046085962f000090801a191fec007c1d981401ee0807f3301328880dc0800b4706c09082b2109c74002a,
  0x804cf3000bac805abf3dc000321db6c4003608006f72c5c10800608025e1002d7480421c44e0004e11537c00281a3dfc006e08007ed9f32c88048080022d0133a8804608031d50006cc808608237830000d0802e27836403ae1007880002087d4c001896f934004c03ad9400c201f4a800e808001eb00fe8883aa3317fc00060f13280042094c659000014806404ea5c0020030a7c00480800b9900a5f4806a080058f0116e8808404be4000420804b25007bcc800e0801069046ae080160800859033f9c80927304b00004103a28009e03ad8c011a037ce80010080641501a748800270978c00e20803b59060c3080060800059080006103a4c5003204298000720c4c8bd00000480a6236cd0005001ae10001c573a3800d20811cf50008dc803023364c0576252a080054080016f080026b01fb610032060c4c001e,
  0x1642380170150ec800220eb94400320802231001520803008000c104480080840801c2b054b48801808006d91a48388108080019900c0288030080688700084882cacb651c030608019490022a8802e0818ac70003e4801842582c0018080058f0440dc80260262f000043cca9800180800eef27b8f880540800827005f70801a0803623000f7480160802c8104bc3080845abd18003c70acd0001ed374b4023c0803d2d02a3d4804208003b30052588048ad5588003a3bb26c00a8087cc3f000054802a0802867006f90804403d648008408045ef0084808030097a20008e0801a4d00d41c803c08d83e500003c80c608001610800175091801002a080001d09d1ac80c6080038b14412081940802ddf019aa88048080183b00bd988004348420005408008c3006288805a044d0c01a6080c7fd001cd8817808f688035408002c500d4a080b408006ad016e7880320809467001b8c803008089ff0001cc8040,
  0x800d8101a6b8805608004fd0629cc800a080038b295b4880263f5a4c00780800fe901d4c4801c08003b312d644800e11b648009617da4c0042080018d088fb8843ca482900032080059f7196148088080480b009e34805c089197500001c80e2080018d00e28080381212d0000a08028810005f4800e02cf20009a081631500162c8006081d243001320801e097b27900000c803c0800233034c2c800e08008ad001c3080a00807895014bb0802624269c00120801147009860807008026cb01cd408002080307102c44c80ee6b526000620818c7d00011c813c917c940086331c78039a080018d15b63480187af8a4001a17ae80004e0812275000664806a507cf002d00800cf1032a90801a049804001605a210003803a720006408004a9009648801a0800e57075cd48054075bb400240804dc9031e44800458728c002a02b818004a082e4e70000c4801208018df00832080dc,
  0x8000f100eb448042080c2d5000960802008013271de760800a855e34001208000432442a8802008131cb000248801c080e1430031b08002081764007608009ad036d80803208021b50f071c804e2d0580001e025c5401f608000bf080039708c7a9007208032d100311480da0800ac18650c080780801607001070800a80d4d40030059b1400860824ecf00007081b60802e6f001a9c851c1c37fc0016080bae300018080140a6058004c036b400024080006b02845880300802047004368801a0c8734001e020e48001040d26800323d2dc400580845b9f00008480420258300056080029301ed64801c13f49400b43b2ee40002b670e0000a08039bf01001480140691e4005e081c8d9000cd8801a03f454000412a53c001a0801a3f0029d8801e1d7664000408170e7000d2c804808001fd24dac4803003f924005a029cd00072082830d0006248042,
  0x800329056c50803c08077b9001358805e08024dd0048fc803c0288e40054021d8c00560a25f000344a4d6800960800e0901f3ec8002079bb80028ce70a800020494cc01e408034c9010f1481381b4d4c00c63d476002d27fc5c400be080026b2f9400806808008dd2684308046be824c000e0801d7b0085b880780890b29000038800a180fcc002a080c27d0004b0802a0429fc002a10000e9044928c04abbd54c00b41988d4000c08001375ecacc804e0722380028166218006e0cba64007c9579240074080085f002d34818602cbc000100800313dbe76082cc08002cf026c7880160346ec001e2405a0002008021e90018e0804620c5bc000608002d7005b68802001e568000c08001bb00b69081c605db6403800ab394000608005ad1bf9b8803408a03af000030801408115250005f8804e039fbc01e4,
  0x369b3c023e6fa87801e2da63d4001c04d37c004408003a1003df48034080fc29002c7c800614e7700006267c54003224242001960801a23000f3c82761911a8006e080d68500141480180802653007d9c800646d390003a3082a4000608d69000444cb3080010080259f0f607880860800c410086fc80120800529d4ffa8800403a530001e04dd2400ce080030102a4b8801c05718000380818ead0002b0800408a26590000d8801e095e2c000e0803b89002c50808a080a18d002ef4803c080e2d90023b482640801b370afd448516080179f00acf081080477a0000a8d2d9c004a22fc480034068610009c0bffb800120800e2100186c8018080031306e3dc800608001d300a06880187e59e800260687f4000408205ff0000fc80120c825000b0025f700070080008985c7d0809e080a3490006d480040821899000144803e,
  0xa6814004b608028ed002c2483b411926400160800161d76040800258e794008a3727d8002208030c7015d5c80120820825000cc0803e0cab7c004608001cdb4bef8802cd0de60002a08008dd00a7e480280800abd037f148048080016713bccc801ad3c4180064055e30009808007f7bc8b808040080003d08820080360800607307734802410a7e400120813e31000c188062d289bc009422bbac019228fed80036029b8c005008003e508005650095bd004c0800cb501737c8062080c203000490816286a604028603b9a0018246d894012aa1a3a800aa08221db00095c802404329400160806ff7001a4080263160e4004c0802507000b4c8038529aa4007c1cad2400120f8af0004e0816a330026ac802a0800151b0a1e08002138494003606f85000060aa23400424de9a0007c080017b086bf8806099d4280152,
  0x800bcf01a2cc802a0800eed068740800a0205bc000204bf38004c0298500056650e04002858182c002c081d38700046c8016d013d00018081e079000c608042124c74006616d8b000c00dbf9000144b0db8004c08255730000f0800e09a2440036080056502fa68804689c64c00c008003550071ac800c419a54003c0800c9d0b9a848002042778007c7ba8300450040ef0000c0dca5804e0088cec3000048802008010730021f8806a080295d018894808008010211513e4801634a6e8002620e3fc00360800049080006b03d241000c086de37000058805a6c72a4003a08001cf012d808020041740005a08035ef001a6c80360811ca5000620802e0802af1005b7480368a93d8000c7533c0006e43a7ec009a1f3350001a080251900105480120800305347008801e70811c001808345f500049480d00800ef94cdd6c8086,
  0x80037102485c8022081460f002c7080240851e8002408016d31a64c0801869b49000740764d80054080003d1f6400805a039af40004b48f1c009608001af2576588044291cb00028080486d0210c0806e5e9b740012041d40002a124db4000a08001df11e158808a3ce64c00480801ad7023c9481e20804177018c70811e03bbec03860802ce90009388270080227f003008806a08001396b48c480187ef42c00240800407080061f0066e5002c080033503b83480220800067062fa08084080050904201880080abdb8000c6597d0000c080012504ccb88064080017f074fd0803c34be280044080204700109080280d1100000c08085ff004e188030080112d00acf880d20801af304ac7c8068067d44003610e5a801003095e8005a08000ef02ed04808a08016eb016860806cb40528009e0841dc01da019a1803dc081f25b0001e082c02503600126,
  0x80bd8f000e7c80064dd4c8000297e33400160b1e28001a08007cd001ed480840805ac005402a3c40018425a4400ac0801e0700173480e00801afb02747c829e01f470001a08011a5000fdc807625515000360e727c000208060530154c0866c046d080036081761d00149c8010080312d0008048036083617f0005108006082227300009c801812e34c001408437050001c48048081ef0d0001948004080048b022cbc80060807e410044288054039cc00018081dc41001ad0801a08035510199b480700800067144f9c800e4b33a00054067e980004080003d08002a5221431001a0801bf700325480d608007cd24bb50806c0c38e80048027408003c0261f0016e08081b300156c85482c8d14016208e4f13000040802802e0b0001a080c6b900094c80fc099920b00001c800a0304b000140a7314b000008808208000c708002a107ca350008080030100724c802a080036d26e2e08006,
  0x800067080008913d04500301eb65c005465e46c01fc04545c0582cc79500026080cf4d0001e480160b8a8800e6d011dc000412fc24012008001e70112a4803c707874001a0599d8000408026590014d080b00801b7f01b1908004067d58002a0800623ad36c480180800eb72021c4803e0800bcf01cd68801c080485b01daf0800e0802e330009dc800cc3e71c00108175cc00204bfc7c000a080715f001728800810cfe8001e071174001e81bd200072db727c04607aa8f4003226de48054401f23000264f0f4c003c34b12400161e3f6000140271480052080124701080c80367703b8002a0803b8902187c80140800c6110403c8004080037300d4ac80860800f0d02411880409ac038001408034af006110803008372eb000190801801a420003619793c001e6163a800063267c4001c,
  0xd0f4c001271cd68002408076b700026080221dfae4000208186d10022b8801c7cd0a000b08dd7c000600800aab3a7a808022084cceb00020481c4080faab001144805804e2c4002a080067f00249080801563d000462db85c0024080350900057c80082be2e4004201c9e80096080b735000ca480061732f000640453180036080021d01959c8072080189d02cfe88020027ff8029a10124c00d003471c00140800061080017b363a85003408003a10800745004705005a08000a7080025706216100ae08006f700912c813e3d3638021c0800ae5cb3f7080ec08029a7063cf881182e7ad800b408000650434a0800e0801d35018c94801c7b8e8c00120800c6d2a9f7880e004d578007016ecd8001a0ee264000c3ecaa400160800175014850800e080051b01cfc480280801ca30013a4800e0d56580042027bec00160803571008598800c031bc00026,
  0x681dc00a808030fb000afc801e0804b1f0033a08046083bb0d0000548060098232d00000c817a0800b5100f7e08012080007120259c80020cfe48001e0801f1b058bd4801c080336b02cf4c800808007c300326c80ae0b381770000088100941fb80372293844001423f53c01a835ea34001a03239800b2080112d03e1e4807a0801139053930803a036054000208034d300b8d880f4398fd000300801e2b0291f0803202009c01140814aa900050c802a0800eb90052d0803a080058f0fe244800208005f3036f38800c08007730068808016080b7130071f4801a572f6000820802c87013fec8026080068336d9f080060800b1506138480248fdc5c000a08035d5003c78815c0800c7708b590803e08069b3010874800a06bb200050744c800018066d3000300807e2f008bf08048254de000240648e8000408000d331e4b0815c08015250074e8816e08011a100144c83a408183bb00062c8054,
  0x6121c00040c174c0032080142f0138b0803cd55ee8003a080bc6f000474807808009f7018d44802a080176301b960800270d8e40088080187700756c80120f10c800d20815c41000984801a080009d01e3b0802808b06690000c080a40b62e800848f8db000724b8d8c004608000170d4a00816ec81504031e0800e9b1fb85882fc3204d000e208116ab002d54806830763c003008016130eff24806c0285ac00220365a0004e0812f13000e4c801408007db00526c805a0800a6715ace880180802a6503c088801ed0c2c4000a5d6f78000e08429df00005c808e0801e6d090c9080720804b0d009ad4803c0801c2b003f3c80b001ba6c025205a2f000a008276b3000090802cc8c158027608001d3017434801008003fb01488c8018080260b0915e4800c0801025015cfc80260a64bff000008802e492c3c001801e2dc007a0802089042248801c08259d9000060807a,
  0x80246b003e7c8030080031d080089f005b15000808006cd232f1c80180ad57c0004080076100573c803c081e90d00039c802c02a3a4002e03e6a0000e08080e1002efc804c0a3316d00000c80560805d95005cc0811e82afdc003c08073ab0008ac8048161a3c005a0800c310122e882c6085e267000214844805cc04005a08004190049f880d497b1700052080284900306c801e08017b9004e3080081666600052080259f008f04807e0af5c00054ca8a98000208001bb0218d4803608156bf000f08801e082fc9b0002248016080006106aa40802610de1c00781fd654001808008f90df52c80700801c27000ad48074080463300c634814a080931100075880220803d7b01d7e4806005fd84002604eba8008e08001f701a25c80620864397000038813002c4a801680802e3904651882300772e80106080041b004a648062191b28020408066f50025a0802e0802b9709ad7c801408230cf000f5c8090,
  0x4bfe9c002a0800a2101cbf880640809a61003f90803e0818a870008bc80ae0803e650098c8805a080a9850032448004080015d0106ec801208003e50f4e48801e0a1d9c000c08037750007d48020118a9c000608d1fcb00002880ac25ec000128b52b300180080016f0533f081feaea01c0456d443e80030080ea4d001a6880b40715c0003a12f054005a05eba8002ac174240014027ac4001e0437600004080cf6500064880420260340018080364d046af4801a0b7e30000402335800249877e0000e080ae4f00028c802808029e901a724802407f4f4003605c4000074080721701b7d8800c0801c2b001d00801005ac6000063225fc014076b32c002e0800f7f08239881620800511003654804484706c00e40820eb50001f4851c0433f4023e081f5fd000d50802408003fd1c98d8806eae7a5c003608045ad0047608016,
  0x394a1c00145a3e5400160800709130d1080320800347028e8c803608010a300590080040253080020270bf80006080026b9c11fc803a12d2a80048080138b2ad1b8803c080017f014730805a046d34006214568804561fc154007808148c300075480b808024a100d4dc8038080227f00c074801002fcf4006e7a3240001e19a78c003a08f393d000030800c08000710800151539da900620801da5021efc800a93a020006c07744800122304b40048064dac007a08003e50f9820802808012df04c410804e080230303a6ec80180801ae300135c801208006076826e0800c08203800ce080fabd00170c80cc08192d30003dc805802f34c001208001b1136140807a0dd56c00b208000a3135ee880ae080445902fafc848808011fb0640ac811e0805615002940821004faa0004808000bf0cff3080024b5c14002e080177b0017d0807e03831c006207dfb00012,
  0x815f9b001a8c803008020fb0031ac806a08008c300229880420800683048fb485b2081c393000270804408006fd0f377880543c40c0002408008e901d5d880120800d01564b3c800a020640004a093fdc0012d66618001e639124000a09850800440801741003e90801e258c04001e08000ef08006fb019c79001e25da040070081fd990000b48068080335f0042c4802808004cf00edcc80186a0b54000e3a73b000a80a23a0001c08009adcda9b8803c080033708003770062d1003e080005908003f105c7c5000c0800fef03bc44801250cff8004e08007550057ec80280aeb7c00a43a6b7c001c251afc00145db7040030037d2c00600c67cc0036080413304952881e00800dd3005f08854a08003f53c008480260713680040080071f0b1ca8801a1f4a64001e04b6b8001e0808ac100e344802817db94003e08012b3020a4083529169440024080a2af0008dc8018,
  0x805d47003d9880140d99600024080269b002e5880b2080103f003f6c80061453c8000e12b65c00fa080ba170005588020290f9800c40800013afd430800e088de3300001c80280a9974001a080a52b00983080b8080684d0009c0816e08068710177b4807208163990004808008a51430004e0ce89c000c2ccbf4004e03746000462989d4002c01a63c00a608000e3023cd0860e03523c00300815d690000bc802e080018d0e4438801808012fd00f4688020043fa8000c4f16300042080077900f8b48016080074b00e2e08050080143b019b408096080eb85005a8c802a47eac000340811147001d28801a195e9c000c080006508c20c80100800e0919df1c802a08173d7002c888050080031d025cd880480245480034239d00000e0800d1f00443c80b4081ac0f00043c80dc08005770dbf6c80de1b6048001e0b10e400300806b7500027c806e0800b1102dfb08042,
  0x80438b0083d4806a08001370107108114080015b86ecf88032089654005e0223c800aad45dec0010069c240050395bcc00400805705001bb4809860d7a40036080062f00f53880540377b0004606d53c006632eb78014002f5a8003c080018584c6a082382fc490023c1165480030080f0710007b8800c0801ad7001900804008001cd17b680805a03669c0026083381700008080d814f990007c05722800120804a1d000384814a08227b1000d2082605a48a0005a080149f00efb480220800aed115158800604461c003c080051b35b41c809c538c74004e08001853abcf0805008012c1041ad0804e7ea8c400480c0a54002a080279b00d5d080600809247000230801c080116300e1188042194d3c00128bd91000ba09e77db00000c813a12377800060c37863000004806008000b30800301023d75003a45d48805061b3acc000a,
  0x804fa5000774869e4f9148000408297310000c0802608047fb00d08480700800bcb05d6548006080040f00c018800e48e8cc000c4b091c0004042cb4003cb95674002a080243d088e008036080332500432c80240803cb50013ec800e081800d0022d0808208005e7013f4480140e065c000a0800dcd0c26108008080021d008f60803c0800acf009aa8800c08090af0003d0804c080017f08001b106fa69001e472f5c006c08005ab039eac800c550974000c08134050001748030080fb4d000b04812008006fb00363c81040830b0500037480180800e4b06e1ac803c0802831000cdc80120801297015400800408021f5035718806008005810452b880a809dc12f00001880020800cf7001784802208d81c3000060806e083ffbf000544804008000b508000e503e60500e02b96dc025017525402f40800c6d020db48108115494001801c794000e0826d250006a08024028478008e081dcb90000b480da55a048004208036f7007d848030,
  0x3ef9000a0080307100801081f40346580046088e44b000114809e082cc4d0000a081e404e61800ec115940000405e1b800720805ffb00066c80b0d9c874003653a838001e080c7390009ac80480800a81001acc803002b69400040800095080050303e76d4012080013916afd0801208016f7000b1c8068081e83b00007c806a080006508003b304ffc9029a06d554006851fde400720ad300008a0818f11001c8481d8061cd400c00fa314000808179db00023c802a0800f594a375880c605e714000a0268980062080b76d00085c8046023c58002008018c1102f08800a0801ef700237c802a2c63400096082dc1f00072c804e081d8cf0009788014080060d005450800666cea40052080629b00582080264d22bc000c080074b0c4c8480640821c8500030c804e08051df0003a8804a0816d3900063480e40c72a400de07f0c0004e1638d4003002160402e0,
  0xd76880002088318b00002c81a4bda0fc0468036a3c000a080050b08005d1004189003008023f90019c880480804f7b0053b8804e080016701e8ac80142676f4001e08002092c6b18803c0800d21628270805a080302903f73c807008005110ac8248042080003b08000c57a626900562586bc002e29dab0002a0800b8948c7bc805c2109140006c67d480094a9c9b0000c08034e1005e3880c60a38e40002080a4e10042b880702dc2b8026a0801c1300f92481b201cc9000940811ea30013f88008054998001c08025b1025200800283db3c001804a62400124d7698005808001255ccad8801e1b941400ae08001f708002690211210086080597b001124800c082973d0004c48070080c9d9003c548074080156500628c80a60804549018d9882600800665329a6881c0590268000c03abf000020803ed7000c648022080033504a0e88024085c9ab000240803808055b7002ad080840846a75000218803c,
  0x80020b0e5278802a1a034c02e43db2240078081e4eb00017c806c0832c8300023c802e08adb27000018800e0807e0100038c8016080007f0847b0802a08d1d4001a081b20f000908800408013c33118e0809c077e6800060588b4004a77a608000608003050cd7cc804c08001a304061480122a2280000c584c88001407bd4000b43bfa38001664d22c00302538840014080066516a9a480be080028d006d38c0cc7c3e30013224129c00620802f2709d2e8807e1015f4009a080d7210001088498a115b8021c080015b653310800e02572c0052084e28d0000f0803608044a501b174802c08021f50191b4800c2ee58c001801cbd4004208006c5005f008016c25a940014080bc3b008fb4804e0ee07000480803ba7000b80824a0800f43002124801414849c0004c84654005a0800175037e18806e080125301ec1480103124740072,
  0x80112d00355880020801b310018948004080c30100090c8002080832d0009888030080970f0002388024080144d000ec0803a09839e300000c80261a1f80002808021c7019d70801e2681940032bfb210003c0800de701fa6881420800d85007fa481ec08029830428ac803c73f4dc00260801a2d092f0880480229280028aceb8800240eea7000e64bd304001e08003290923d88168080050907d938835205bf2c001808097d9003bf480440d7134008402dcac003a13086000800c49a00034082255f0000d880380cf44800ca14b55400080822fe500084480be08006c513fdb88018072e28006e34b44c03be041be000a209279ff0000248008080024b09257c803003231400a6088591f000060803808001bb02a530803c0f3278007c04dac000c2055e640004034e3c00260800a99001748800402bce0004a2437b4000a,
  0x4d5c5001c205a39c00f608001f705dc0080480e949000322f356c016608000b50fb04081dac29bbc00bc080993d00176c801608067cd01d8c8800605c01c008c080049d0146a4801822f75c000608000c50800287013ee9000c1f5350004e03c8d40040c464dc01e8aad2e401f0080058f003b7c811026eae400180c52ac001008004a9679f44800c080016f08001c90404f50098c380ec00b204d988030e081405d00037480a008c3d6f0000848014afeeec006c0802fab0023cc80486bf80c005a081d7f70001d880400800a3100b1d8804221b0f4000e0353f80004059940009c077d180018074628001a0800833027d048112080010d00ed00801403b78800dc08007db2782e0803208005950033148148080496902e02c845808009f7074efc827c08011fb012e9c8022080020bc91a408030b7c5a000fc1a4ee800120800059a6f2848066,
  0x8000f1080013d3008450006080625f01350880060e455c000c0803167000f2c8058080031d03816c801e048918000e0801d99001f24805e0800269066fc0801a54024400d608001074e9de080200805a1f000320802208018a700c05480080de8a4000a08f2f8001e0418a4009c08001a307f86c801a0f4a90003c08002a52c6248801808038dd000bf8803602a8a400b20805999009768803ed6d57c00b408058bd00197c8156080848b0003f8800a0802da900296480380800cb5003a0c801e080019101b0f882140801b231e77a0835004100000947749180188080085f003f9880780800425005cf880303e8838000a08003fb1e8814804206462000300803ec3001380806e0801e49002c3c800c08020290018d4808808003a908005e700792d003cbfe53c005a01a310001208a471f00006c80a407ca54001c068c04004417e414002a080013712a570803a08043e7002ff4801a6c164800dc,
  0x8244c00029dfe380006185e54000c1e6f2c007202cd700004080042d0a3698800e080df99005d74812c04118c001649660800900773b80020dbed68000a080485b00af8c80800803491000ae480ac080380b06507c80a43c44bc008808023290c3b7c825a08214910000b08016080795d00228c80ea91ef30001e080add5001a4c80600a5eac00a80800371026a3c808a081641b000690811601aadc01c8053c5c005e080149f008ec88018081012300010880020804faf0010848004080044500888c800e0801a9300094080600844abf00020081d208016130a8b048008088624900001c8012096c58005408003d1223d808094080417b00da288092138d4c00a00fbbd400d408001510174948094094d84d00000c80785f24640018080d97900152480aa09a09002e6345b64001a080116f4713508016084a9030001bc804e250d280252080085f61ac648248,
  0x80040718259c80120800a9306dad880f4080569b001e90800e08003b31a278480360854ca100003880b4054200017e080346901722c80aa1569500096af7524001e0889b8002408000838b880080040573d8000677aaec0062370e98001608115d90004ec80682e99b4008808005652179ec806c044acc01628a6480024c080013d2c2c98806e0801f01006bbc8048080043f480d7c801008020fb0a470c803808002f902151481c6080011b00eb2082f49f9618005409419c500003080060805beb001344802c038c9c001e080067f5d91f0802208008bda1c24480560801d0906db40801e0833bd700037c802844b08c004a0a91e00024085305100006880640808ac1000e70804808037a300258080200800139080039701dd410030adf2a0000c023918008e4f7bd4001a08023e300a20883a03b7af8003c0801ca51a1240802408001391c6368803206ad2c003c0800c6d104e948010,
  0x2f260002a35803400c0080260f00ab6480ba11bd1802da08032f302556c802a08004c108008210031510050a927d0001609a8f2d00000c8026086a5c10000b8804e027d1c000c0803aeb0009ac80104ca6dc007270ce000020351440004008000350e3640800e0a8efc00a608018ad0439f8805c080008917af2080120800c5b0022cc8054540cdc00160800b3f09df98847c09d72d700001080060aa684006408005fb00a68c80986ef08c00229b2428001a09cb6c00180800eb7033e2c80040c375c001e08015830677408060080006d14cb8081023a368c00621dd69800122daa24009002030c004c080243d0067ec81bc080025f08002870092c5001e085e1800322089f4000c08000c74c46e480a00229bc00720800de701d0588078080063d0023e880561531fc005a03b7380054098e76500001081120870a45000054819208084110103f88026,
  0x800c77002b34803408034af00a4048050055ea4000c65f45c04660284880032073294013e145598003408008f9002c108012080022d0aaafc800608001eb161be0804e080813b000444826c080668901c34c80ee0800be1026d908030080247f0009f0809008000b50e83b080260801b4708965c8016146cb8003809cbc8f000008807e0802309075a0c801e8ace500024080018511e5b880e408001390140208088b8ec90001402e2f8021a1ce27c0048080086947417480740840cff000244807026088c00d40800bcf0017ec812a06b160006608791c9000054801a0801093004ba0802a037edc00f02a57d4003a08145e7001ab8803204ab3c000a06b1c0002017eb8000ca03ed24001809515404aa0804a8702ba588116840f4400220800bf50017288036080426100eb74800e080467f0074f08028124560001e1c66bc002693c9e8003c,
  0x5bb78002a02844c0086d9b328022e08646c9000184820808001f30aded4818c08006d901ddfc802c0369a40030082fd3500049c801c080aa350080c48060080f79f0001448012d9e690005a1a86ec00060800bb90a941080563871dc0076131fe800201654480042080010108001eb0456650142025ef001f208000716f2bec8050080e1fd000dfc812008021fb000acc80ea0a7bd8005a0a7f5c007618e4a8004a0c866c005e55b4080020080016f026b88802a26214401200813fed000ab4828008001a3024e64800e58ac9800b20938ce500000c8002080455500049080a0081b91f001470800608006d312413480780892ec002a080122911c160817408004b1012b58811409d170002c104d680058080728f002c28801202fdb40050080042500f26c81ce0808365000388803426dd80006c0803cdd019ae8801a08029470013e480822ffe5000b6,
  0x17cba00006a41b6c005a08006df006620805208024f50133bc80320800b4701be6880b20a9e54003808001610147f4823e08006d3bf6f28803c0801a6b00d170802444ffb8004e02b0a4004e195c30029609a37c00d2857e40012c08006c529898880600933b800040811015000120800cc7a148001e4b23c4001a026728001eb952bc005a1554c800e80818dc900058882f00800b5100383881140800d2d0025d080780c36e0001c0801b7f0031f88018081fd030001f88062683bac001805908c003a0563d00014080055d0196e8803408008cb536d008092335edc0036020090001008000ad0159f08018080057701992080800825a4700016080c40798a8002a0322bc006c0feba40072086c8e900004881280afb7650000088054067eb000be01da6c006008006c5003ce4802cb26e4c00460805957025e308024,
  0x800d4f055cf084389b2880005808248ff0004b080549160f800725e7934003e0800683002a58806c098889f000010802e08009711d83d480080354ec000a080fc790026108066162d740038029c84007208007b500757080d8416c200078080014b1c3bd0801602649c005aa10bb0001a080465d00728c81141000ae7001ebc800a0800fa10076e0802c081cd1b000a8880524d529c001809599400e66d23b8009a0804531001f44808c0c0b3c00520809ca3000528804801cc98008003333802200800df312fa0880c2080425500089c828c08000fb04796480fe0801e490015d080049a1448008683239400b20800ceb08b3f8800c080100300df80801e08085c00061c5a680006116c1c0030080048b606534801408b1f61000044803c080009703664c80a8182554010208005772cc308804008046a901d29880d40800611007ff08286081c7ef000c6c8002,
  0x80008b0509708030c74610003079e390000e0b780c007e08577b700021880701bd2a8006e08e7f07000014804eb97c4000820e3a84000c06093c002a080458f00057080020800d031f235c803617abe0007e01e184002808004191991ac846e080002b108b588048080026907a9b8800e08002330106b4823e082a1fd00021082408a1590002611d0f40010c6477c001a7fb8b00006145064002a080223100457080b4080235900b7f88006019a5c00060d7f3000222285c4008608149db0020c080060842dd90001c48010080069d00aa048036093b5800fc08088910002d0815208003f101f1b4818c20b0f400640807af50051848054080017508006ad00d3ed004a08000c1256c90800c91f86800605519c8003c081302b0006e08012186c5c002e0e71e000381f67b000162841e400060802bf30009a880244ab5300260,
  0x594c0004a00801237332bc0800603da5400280800fef338844808cd6c75c002806417c003e379480000608011a700e0e4800a0800d812dcae080380800e59009f50802208091bd00f6e4800208031c704ab78808e0800871c290c480de0800eb70042f08030,
]

theorem S0 : RSFrame.seg 52065183000000 52065183997444 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004104104110405155551145005555144504545514155115551545510405154551145545455155545555505555155555555555555555155555555555555555545515555555555555555545555555545555545555555555555555555554155555555555555545515555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555545555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065182991808 0x0 D0 7561 = true := by decide +kernel

theorem F : RSFrame.finOK 52065183000000 52065184000000 52065183997444 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004104104110405155551145005555144504545514155115551545510405154551145545455155545555505555155555555555555555155555555555555555545515555555555555555545555555545555545555555555555555555554155555555555555545515555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555545555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065183 * 1000000 ≤ n → n < 52065184 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065183000000 52065182991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065183 <= b) (hhi : b < 52065184) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065183 52065184 RSData.cov b hb hlo hhi
