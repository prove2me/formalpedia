-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065321
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:55:44.425938+00:00
-- url     : https://prove2.me/submissions/f4db9541-d649-4b0c-a660-e90bbf20dc5a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065321. Every even n in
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
  0x63e28000e080766f001e5c80940805c6f006414805408023e3000984802c082e87300061480640800fef002e74801e236dc00006119f4c00ae0d1688005a08055270315e4802408a62e900002480140802ae30028f48046689f28004213cdc400080e032c0046080315d02d2888036081244500153c802014dc2c004e01ffc000d80800a8b2c29108072086627b000094832a0801f9d0036b881ea0800ddb2a1af4826c080033b02e124806a080914f0001f8801808002590316f88026080946700035c803008006d300ea04805a147d480042080006523900c8082080024b009fc0804209bc1c0036134730008a2939040002117748007c08043330081c08020225100000405524800066ce10c0008080145902465c800608000a7016010802e343cbc003002aa8c00500801c3d0058e4800c112a240090164a44004608005f30113d08056080356f04f3949546,
  0x80009d08000e92ceae900080840d95000448800c0800e2106b210803408007c904de3880060778d40078025f5c000601f7a000240805047000348800e02c2e40088081275b00030c81220804b3b007238832a08046d3001d24805a08016970065e080160909afb0000248006256998001408001af5624008010031f200018020e50006629cebc002a081b3d9001230800608017770fb45480481478640054aab38c00f008009c72e6674809e0800c2f006f1082b0044bb0003c0242e80018526b4800140803f7d002000801c5a856800d442242000120803fe90061f4807e06c500001e418a9c00040801e95033f848030075abc00fe080081500962080540ad15430000088010146598003614d1a400140805035001f2481140803925012d9c811e080036d10f4a0801ed0229402600805ed9000ee4828e0a31c800b40829f11000620804208004d50174d4800a,
  0x80015b080026b01d91500b208c7dfb000018800207ff5400ae0803f91049bc88232083239900012c814a4093e0005c1135d8008204302c004e15b7d800ae0800f17051a5c803808020ff001b9480460518100158043e800148080012505f9d080f808000c508003130af001000a080015b080017f00dc15000208080e70012f88016099321d00000c812632571000380b2d000012080332b0004cc80166e8530000e080e58b003194801e08451090004e880540b9530007e1ee7d4000609ad6800820800ad90072cc80360800337056d488084051bd000840959c6b00001880d408000c7149a8083000800481051f8080a2150c2c006a304878001e7f02240032080033d30da68801e085c0e300017c801608009efcc1f20802a09c02400420d3ba8001e0455c40018080132736b6ac800ebd230000340808441001ba88026037144002a08004cf021778805e39b40c0042,
  0x80058f00f29480140800f4f2c0e0c827617395000660fe99c0024080062f00543480040802fdb001c8c80500807be900029c806c080043f00521c80d010ef9c0050058aec00ac08003b901ee4c80c608000c108000e511f2c9004277f00400260415580024080049300dd2080600804ecd00e5a08010038f40008608021e501e584803003b9bc000a3a91400012100464003008044f9000a5c803208015050028b880400802851001ed8808c08001df02c84080064b728c009608001370145188024080a40006c08248d50002c8803ccf8d50003a0804ab1001c5c80de020c4000bc08033eb00197880460829eb100012c81b02a30e405a80803d1b0042a480220243480014080e0050003e0801008000ad0c03008032049a84000a08000bf08002230dea0900140800371288020800c0803a63004d38802e080cf3b000fcc802c17b68400664feb480010080015d00d098804e88dea40038,
  0x8575e3000050826e08007137fb0e480b608047e1001fa880061186cc00341edc44005661b3c800240269200072080068303bc14806608001cd00dbb08046080049d00e7cc802046c28c0336080135d002cf880585624e800240e7a80000e0c348400126a8740001c080004f097818801e080bd3500522c80060803ee100e7c080d21e8d3c00d808004691a3ed480cc066ffc037a082a5bd0004a0812c080011b1ed9788006081cc25000424801e1412c00028510f900032126b3c00ee0800089053a9080020800bdd2cf95c802a08026dd0dfee8801208001eb0077ec810c0800c8300c99c802a0800f473b2518805424f4e0007e08054fd003804800c086bd4006c5e1604002c08345b90000f48082084482500004880420259a40054099f76300000c8008082747300070c80060802f75005bf0804008005cf0800827002791006201a0a40034080230b00fc24811008000d3c3dd1482e0,
  0x80057708fd2c802203d620008c0802d1d001d08801e0813ccd0003bc80607ab034000a0c48d800540706500008081a8ff001240806a0801727054834801e08047ed0039f08032be15fc0078080fe41002834826e08002ef00ca8080bc0a9ed17000008819e0308b4041a08103c30008d88064164a3000081084c0001699f75c0030b59c440044080026b020e24800c08c1055000014803c0803c1701906480400801241023bec801e083ee00074080047f26559880040800ab50024f0801e04be9400080c153d500000480340f4f44001a080198103e0088004080037164b480800e0804729000a24800a0813f3f000930800662fe8c001a01eeb00022067c5c002408001b701cdf480540800745598164838a080fcb5003138806c0800053080006510d8b10050080d6bd002090800a0800aa900b85c803c09338f700000c80ba12e1300026080008308002570f541500b4a96fe400460256b00080,
  0x8005d501ffe080360f6c9c004e05b0c8008408e102f00003080cc080001d0a696880b00866cb900018880040803b23006ed080140803659058108802408006416010a080100b07c00078100001160009080500809a8b0018b08082080007108000b502ccf5038c25d38c037608029bf0b4b888090081b389000558800e080082100390480240801de1015a64805e08002775c9b68803206b2dc000a12b2b0004208001cd02703c808608001a3a5c32080600801fa500d1e0802a12ef6c001e083cc4d0005508016090c22f0000248006a5c3a8000648483c004aa428b8001008006fd004c08806c2d15c0006e080630d002b7c8024080262705e33c80880ebdc402ac0800dbd00dac484469fb18800e40800aa9004ba0801e08017d5018d1c800c195d24000a080022d071fb880200802a89000628803008002cf0112a8801603c2ac002c0ce11400460800d2b07fcc8806608004e1013ac480540802d3b03d29c8038,
  0x8001c91c2ccc80260803199029e4080a608008219324e4801e05878802180801727001828800608032a700ac6c808e08000f1127f208032202b74004c0803cf700045c8036024b88002a0800949004764801e4c7fb800320801e0100257c80d60911e80074083c2ff000070803c080050303792880a6c2d06c013404cde401a408011a10d5524801e01b64002760879f190000948028c9966c000e3f81680204082a6000221df5bc0030080004708000ad055e9d002a4af778000c3e7cf000500800df302bc90805a62575c002809237c0032080cbe9003e48804008000ef0cfc1880060532440078c8970c01581711e400a20da458000a080139101fa04801808029d700c6b480240a5ce4006cd346340054146634007a0800eb70099888030080107b046d1880520800f7f0659ac802608000bf08001cf014f0900160800b6f046b0c805a022ff80024,
  0x8951a1000028803001cac800540821d43000ef0802e080086904e86482c0080fa2100541480065f63c8007816a8d80046142554002408003f107dbd4804405eebc02321aeba8013a0b7a1c02d645939800040812f49000ed0801808047bf000600802a08136db0001d480120800c7703724880ce0803e4101132c80c008005bf199bdc801e08029e3002530807009951000380676a00046427adc002a03480000300655200074080143b007258800a0800277080092b00609d004e0800397b05ea880de08010210d71fc8060189b4c002a0800841529b488006080028d011514806008001370378e4803c08001f306bed480080805d05000d9c802a08000df039d10802205b6140126221d0001220543d4011e080223907bd8082ca0800b5d002dfc8066080011911dba080740800d013fccf880300800fa7004438800a080739300132c800e081ad17000478802a0230740028080728f000594803c,
  0xd1cc00270080c7630017e08004089d5f100001880020802a0102197c807e0800595003458802245299400380802a55035cb4800a08020ed06cb10801208000530a7acc8036080024b02e38080080802141001e50801c05eab8001408039fb03c490800a08009ef010ddc803e947c8000300801ea10214a0805488cb98001601d2bc00a83b9bbc0026080b7cb000230800404e1c8001e080002908002f935c66500780c13ec0026157c9001540e8308030009f49800320800d3f09abdc802a08ed457000010802e08158410006b4837208658d50000f08018432660001a0a1b0ef000014803408000430bdec4806e64c7f8001c0395d000ae0815d49000174805683001800300800713624298803c1afa500070068010002c17cc38001808015290136d8800c0802e0709b690801e08000351c4a44806c080028708003cb00662d0006080068513d950801c080062b03f078803c08011a10010808044,
  0x3dcc8002c087cf43000020800608003350299a48040080036d17c34c803c01e2dc000283aec800220841ac50001ec800e08027af025c7880520a9704001814b884002c080005306022480480805e2b00076c806c08008bd0e88ac802e0801fb504654880a408b1cef0000408072090ff4004271409800a21e6b44004e080159127bbe8806a05a9e401fe0819b2f000108813a080f7d3000a34800a22c56000925a73f4003c0800e1d001d448006020eb801ae080094f0075e4819e8c99a00078abc210001208043070048b4800808000bf021d54800c01c87400c0080033715e59c807804636400100814111001a7c80020808c53004d908010026a90005c080ce7b000118808e080050b00dbb480800804e17003a3480340801ee3024084806608354130000d8805a01c4f4001476d7ec0054c60014007208004ff003280801008004cd21ebe0810a0808867001cf48546,
  0x80b2130010d482160284b800ea08015411c827c803e02dda800427717e4001c080076d00ce948036081966f0003f0801e080a20700081c80ba019ce000181ddf900038029380000c07677800668b385c001c0802a8b0007448224db295c004c041f1c003802c8e400303669bc0072080417b01b07081784684e0008c08000c5651c6880be0d4d24017c08009a300a0e4821665bb68000c08000f103dd3080040c4668004808077e9015b588044065510005a20b41400044e60840006080455501a268803808006231f89c8804074593800200496d80016080016701d8ec80021421f8005a0d6acc012c0802507068884813c080039703f174802a555750004e07bf840018080062f01adcc801815e03400ce1d54d804780928c5f000018807807e5280018a241e8001e0502d4002a,
  0x73e458004c080091d00cd50804819efc0004e08002cf0594fc80fe02cc080100080281b003b88801289c814001e01c068003e0803daf0198ac800a6780180090080121f000d08805408059ed01a0d0802a08da8af00003c805a0c046800fe0800935427cf4802e08ccd0005cb66038002e080732100ff9c803e08002e30050008018083c4690001108060080134507da50800c08002e70246b88708086b9e70000588024144e60001e080201d013324803608012232232988034c557d00024080016707474880080800d2d0839a8800408023dd00549080121430340054080357b00ac748032080092b006200814e0e364c001a080047f00b41080f07638d0005408000614cee78800408e2d89000060802008010c1004760805e080319900422480323d8bc000040802f75000f18800c0802635007f20803c0825d8003c93d65000360800713018fe4801876152c002076c4540370,
  0x80246b004b78802c05e8b0002808003fb4a0b2080680800f5300f830806a83073c023408bd5b100002480980800f25007a44807c08de4c016203598800020c59cc0036080b7d3001e0880240800b2d0028f08040080058f461010800e0801933004e44800c08002ab006c5c8018019ff400287313dc00380800b1500ac1c81380800d8d4d475480be0802b3f0013e080a208001cf09005481940803a270007cc80c4080c8e30036b4807e48a17000802914f0019005b6500092080b0cf0007b4803a548bf800120800c25202b3c801eba7bd800081715c800ac08000950800139619ef1007a08011a50010348088020394015e60f19000460818c35000144800c32436c0054080137b000d7480120501c00008d48c30002817232000860242e400180a6dbc009c0c844e70000048012054728001c0800101946fb0808608007550020b4828e0c01780240,
  0x8991610000a08078081e6d90002308036080139d24cf44802207998000380800a6f00259081261dd4fc015608004c1212a28809a02829c01e03b702400d202958002400802543092400800c0833acf0004988042080153d07edd480cccc2b7400060800925024b408020056680001c080025900c978806808094b5002518800a08009ef0083dc803206d00000660800bfb0066ec800437230c003e01ff90004e080303b04e66480420801159036a90810e08011a7110f24800608042b5000488808eaf632c0080c25c5400d00814a6d0002c481400800a49016a2c8018082adb700011c814a080fa7b000a48800603c044000408071f5005acc804e08000fbcc97c8813a139bf400d608006171caec882b8ac525800120d9fa4006c0e36ac001e08675290000f080a21e8094004419454c0048080417700731c802408000e92cbda4805e080dd5f000db080d4485bb80010,
  0x8003fd01cf2c81b65aa398002c080106901e200800a303084005601aa4005500800a312ad320800e32bd5c001006cb4c000c080e50700603c803208b15d7000058803c0800be90165b0803a668e74008a0800581c54048800e080ddcb0002b48024082a6d3000254805e08253db000978801408015f701e9a080060306340028080ec5d001ecc807a0807895010a90803608020e30576ec8006080055d003d1880040800241630b708008118540002a080051b0f539c800408105430008f480140800335217da4801e080003d1000008084080092f00ec18800c08fd1890000208154080020b8cb90882220802c170007ec815808026690754fc823ad5343002080806b890006c080b603031c00280800607002754801405802400188f746c00c408091d90020dc800608000df08001c1212119003608000e502b2e4801a37fb68003408c1f5100003080020435c4000408010bb00a5e48072080023b1408e080560f0b8c002a,
  0x6fd97c01120295f8004208104ad0001ec845622ab6800060478bc000e08030df00c4f0802a08087c5000424812c1a683c002a08df7000c40802e07002b68800e1d4394001603bf40001e0800653012e348006080016f080019104b349005402e1700050095db0001209cc74001c08002e70800313007ddd00440fa114002408b6f9b00005c80a8487b7c005208000c70567f0803c0f10c80050b199e8007e080c8a1001bbc804042e88c00060f93300050080112d3223f08028080003b080060d05fa0100da01d95403100b34b400f208050ed00ae68801008002cf5e9098802c01ba10007e57c95c00d006a68c002c0445cc001610ec90002c2e7ba801240800af1242bb0802007195000d8080038f292360809c7b2a58003a08000650c0a14803c0d4bec001a0342c8002808010fd004cc880487bc4380192,
  0x36870002a08000a301ef9c801e08004490a2fc080560ad1ec003605b6d80030080006d1d3098801c08003770040b08096080121d33363c800208127a90011e0801234ca74006c0995140042309ca0003a01992c00f80801c4b002d1480700835c7700017480920800647014b8881b00801f850bcbd8800a2144f4002c0800e7140ee84801c08018f51874c48020ce67f4001c08008230060b4801a29f0080010095fd7f00001880368577fc00de0800551002d0082162c952c015e01e178015c258c20001e080032b004d8c800c10fafc00120b0ae91000008802808068ff017bf880300802e33000e8880440cfc50001872fe80003a080121f3227c480500910f4b000014803ca6534c00d009eb5c002002bffc000a0800283083400803008a61950000608096d6080c000c0829b550001a4801e019aa000260800511080095f002ead014e0808f450070688056,
  0x801021019654829831b95403ec287f0c006008412070001dc802808003b3003e7c800e0dc14800060800d8740172c807801ba9c00a60d89f0004e0738cc0018080872b001944801a080013700bbf08004ae07f8004e02a33c001e0801aab0f04b0800808075a101a60080ca08100b70035ac80a808331f100033c800c0852b550002948026b7ace801326e4d540270048a0c00820807b4f0003308074080b5af00015881780800083080035501d719001e0801ad718ed54803208001cd080033d015659000a08000df013a4c801202e440009008058f100036080480800269acfbf080500803af3001c1080780802abb04dc80802e080065b3649bc80440e317400406256440038087ffed0000f4801808053fb0029fc8058263f7c01bc7474ec016e08035d5004e4880f80800a75009958801e080021d09269c8060b490d400b2080137b001fc880140807ef7002500846c08088cf012d3880686249580004,
  0x804f910034648006080eab900155080660806ceb001234803a02589000ae08001cf0101c4802617b53800040800b57001aa08014083f45b000058800a09aadc00da170f30001e04d1ec001c0800095080014b018f9d003c08e3e1f00003c80780838ec00180fa9d40024a59a74005a08003ad0b191880aa080085d0069dc81420215d004a604a914001609682800140809d3100029080223d0c2c006e0803b59005cb0806008066b9000d9080a8080281b049b808012080019900d78c80340808eeb003c0c806c3a668c00120800a21906b28803e0800aa920b9e48034ce9e5c002a0800949001bc08060089d0000c6073d4c001a5a6ec0003a08053ff00042c8066080e003007200806808001cd08002770380f100280f46200072492b94009e8b3e40016604c3bc00025f4bf0001208007f7017a448046080037100ef4080501563e000a602fc040074,
  0x8006855adde8804208002d770d0ac81ca04633001240803497005b38816208fcd1b000024845cb127240026080017b115340801e0800a571eefd48024116774006002299c001008010871999d480440c0eb6b000004801e08575110002c88006426d6c0036080022301a6608010080015b038a00801280c63400122f32080014cd933000a8091fc0002a0883cc9000154803a0809f370076c8809201dc4400540aff8400040638c40002080bd350005e080540818d1500104880040800e5d68a7b080b6086f139000074801c08013f9134e2c8008037294005808003df0516fc800e082847b00007080300b92300030083c34f0000b0806008009051d25b0802408017e90a1068807604056c000e01e560003c050a6800486980c8008a08040eb0170b4806c094755f00001481206caa44044e062d90000e04097c005e0809d61000378809c08ea400152,
  0x800ffd003e94801208019ed009a688086080587300683c80d00800359062a84800e080040f00c1f080040800af101cb48803857a3b8006408001df3abb70801e020d9c00240801ff315a7ac802a7342f8001a080235300397480061984e800060249640064080cd5b0006cc8036dbea780056037ba40046145e60003008005cf482280800c08c2495000078808a080051b007d048074080535d0037f4802408044a50005b48022080f2ff000720800604e62400120803833000e70804a0819c5b0001b4808e0836323000300825e3294fc036609940802ee080042d05f8d48026ba6e30002a080090716457c801c0adbd4002c27746c002805cb2c00260805c2f017930801e080050b01ba6c80221517d000680800373108b80801e0801f750b962480062aa4a80040080052919dce8802c0be9a0004608195070000e4804408008db036b8c802201e378003808007ebd8f5688058,
  0x555048002008d1a80078129b4800340800ef9144f3080240802821010278803e06fe3c002a1ceb78010c0801ac90014a0801e0800c9504f434805a01ea500030024e10000c080a48001408a853b000050802808000076ac980c002084861900023c80460800f2511d6f0813e0a538404e00801ea110ee3480ae06e41800260816d2700044c801c02751c002a22d580000e080019100e0e48004089d74500008480147ec83c011822cb3c00060805527010a88806e990c4c00400370d400320529480018091b41d000038800c13b470010816ace000781fbdd0001005cbb0003c0800f310311b88026080069d304f54800c0418c400b40800d2d001754804001dae40020080a80500698c8004153d8c008c0807a9b00884c844a08001a5a64878822808019b5000ec88042080011b08001f70e2edd00821584c00048036810008a,
  0x6d9bc002c080d69d00021480ba0f20d801a4026dd001680806283017bc080d80800b5701da1082a608038c501975481da0806f7900121080be089c83500009c800608875cf000048805a065664001e08031c304c48880720801ec504c04480060ac2180048080160f004b7880027445240010027fcc005c08000890274fc8004080e05300707480240800f4700a17c802022cf1c01480800d870047f480b4080010f017ebc80260800c311d6df8802e080ac37003294800608010c11fd880801208006d308700c803e08029a70308e0804608004bd856e848018086550f0000cc801a08003fb03c05080840801159049198807e4ae7240040161e74031408005993cfc9482be3d4948000c04d2f0001808000ad241480805408f2221000038807e08108a7000134807c080076dd9446c805a0c9e700038084f9d3000040810808003b3007810804e0801ca300418c801c180594000609bb500036132534001e,
  0xb42bd001b0034fd0000a080336702880c8048080619101a1548012ce6e6800320801327015fa480281732d4002a0800e0907dd00801ad2b7c4002e080006b080011902ddb102a201e374000a92c208000208cee9f00008c8012080674500ceb0801808109630016c0800a3d35e40020081ce97000914804608069b301a6a0802608149e900031c803a080005306c2a080b6058fb4025004f80c03000807901001fd48026a95718005a08002a500878c800a140a00000c037ba8009e081a86900008c80040800a85002fdc801a08019db033310800c0897d2f00003880d8081a4970004e88024080340102d3a0801e1f6a0c00280a4694001a27a6a000120888b7700012480280803c8503aac4800e08025e1001490800a02960400020b60c800781f52f8006010ac98001801db58004208001bb080045d02533d00160800ae7af1d48808c08000bf028a30800608054e90024448010,
  0x80016f0560308058080028d32856080620891b0100008c80120bd77800403fbaa8000c0807db70037e0805608076b7004ccc804806fc640042d5b4e0001e08004550a71648040dc281c00088d3fec000a08011ab004380803c08000b511785880020c6b2b900000480d20800b8d0035e0803408013f909f34883a8038dd802e20800e7500165c815e08021b5001c78800a0800b5daf1f1c802c0804d51000844807808004190056fc801608dc1bf0000608030d84a4000025bcae4003c0d018400100ed77400140803a79007abc807208002dd007e38807e0378ac00180800fbb002504809c08033a100fdfc801e08010af102e088028080008921bcb8808c08000fb3c0050807c0800427598db880e60801ab1001564801c08008e10de18c801a0347200022080077901682480b0080144500269c83a8081667b0004fc80760802b3304c980802a5f18f4002476bdbc002c08000df08000ef06b43500a6021fc00008,
  0x84df6b00003c800c043fd400ba080d0bd002d18802a6e580c005054e8f4000c0fdef4001c080010d0800191013ca5402a08006491d84108020080136d022930800a0800ef91bb70c803806485c00486f199c000a10339800121f9104002c5002ac00ee332f1002fa390a1400f8032a74001208007cf004358803463c8a0000c03a518008a08000df02793c80de08065b900073880b401ebd000e6aeadb40076080074b0026288210080069d94f27880180800d3d047718802615c9d400480fa3e400064667200012021b3c000a0b75580018080146b0c0b8880440b1df0000c04ded8002a1c14dc003010e7640390080059f00b4bc841e05d468002c080ca4b0012b0803a310bb4001e08013ff06090080080801cc9001330800a04dfac003e080003d0564a08040203b20003644a8340092,
  0x288f30000e0803e5700243480100299ac00b00800fd94bcc2c84b63fa4a8001c335d90000608458830001ec802608c3577000038806c0867e0001e04e8cc00ac080047f009f6c80120802e57000528803c08000c7145b9080480800251945ae080b40326580032085600b00004c81560812ea70006888004080006b0fb8208014080b993006448818608007790abf748178080101f001a1c80620847c87000448801c080010f181140803209077c0040a74ffc00180800397007bb48002a59c6800b8132d080116080023b03862c810c080029326e0bc817a390600000c019b1800fc08051970008d080028d151400300807c9300072480060800175197780800a080452b0153fc805446e534003e023788005e027a4403980800bb714370480240276ac001cc835a4008a080026501c368806e0800b7b541e4c81bc080143300302c80cc028acc020408ff740010,
  0x807183003794802a1740080046080009d0236f480c80800f0b28fa1480b20f0498001e08dce55000054811c0818e290003bc81360aecd801dc08052810188b0809017ccf0011e082cf5d0007ec81bcce0afc00f00197dc00840802047044eec800808014e701c8348066080100f005f38810808afde7000058800404b2a000300802e39007800802c0800617006628801e0c4820b0000048004090f28b0000248074b7260c00460806c5f000450801ea58f1c00601e1644005c0800b89002554806c0ffe74012c0801fe1003df4823a080f67900039882b608002d70c450c80560800089052580c0282abd90005a08018a7097af480660801835015d5080381285c0004c0805705007ba8802410c7a0007808031d50089d0808c080d387000118801208010251fd93c80fa08017d5000e40802c080478301cdd8802a080417b00e65c80ea08007273f7c40803c08079b100b8a8805208027e30014dc803208007b50305c08058,
  0x804ecd0022b0805a03b844004e06f1e000844de3380014100007109f3d0801c0801ddb001d288002db004c0016b36478006c8978d000a40800a994c11f8830608209ff000aac809cda11cc00f60805ad30022d8819008038c9001158800801fe5800960bf3a40022190b48000208c8da300004c8040401de4001408004c739701c801608003f101f6808032a65d24000493b01c0012157f50004871c3a000ce3b8814007008022e1003b34806e17f5d80094081192f001860800c080887b0004c8803284e1d4011a37acf00082080928d00255c80b478adf403e4080010d2752a481d0862fc40010056d24004e080028708002930103e1004a05b0ac000c01fcc4004608003d7bc0478801a0847ca50003d48018025c54004212bd8000b20800abdb3721c800e080115f00c200802a0800cf102396c800a081056b0002b8800e,
  0x801d951797cc802c6c33f400340800e6b020f1c81380800287096054817c0802ea30053cc804853acec003c2116cc0090cad6fc00c00801c130060f480a0248b14002008013bb003b8480460aa97000061bd284003608261a7000af88138188f88005a02f24401e808005db00649c824008685b70000ac8096cdf4f800600800b2d6273b88004071310001e0258e40090082e87f00006c802a0824cb3000720801202841c00bc0ac24c003652cc2800cc080826f0031c081ec06a4c8006608264c01320800949352eb880280800f25360bb8806008013ed0158e88024090420000c0805675005bc8802a0840d450002348096156ee800265aca3c000a0801c2d0010c8800608014cb005e14803e05c620000a080023b042c0c80f008006d37e20ac819a09e048003c08011ef00424080b208010f300930c811c20a28c001c0829719000294801e,
  0xb094b00004596058001a0808e6900062c801c08014e71c0554804854bba4004e0803c430006f080240c3dc800680812143003f8880524e5a0c0008029b54012c0800b030028c4806a0806011001cf880240802333003570818810ab0000160800f6701b14480ba3f3ae0004e080bd5f0010448050063244000a08007bb00ac508048080119b0769808044088d5ed00006880462168c4011430171c00363c2ef80056080023b40ef74830025280c00ca25cba8006c08034d30068408032080b6e10004b4801c0b1b34004a22603000d80801ecb00b4a083b80800b57099330800241dd34001e0800a2160d1b080180802d49085a008004080c5db0001f8806e08002410770448006080026908003fb009cb1004c083e3ef000588801e0607440030072cfc000c0807a0f011f7c80500845a2500037c804c0800751022b3c814c05432c01240809cf100026480d20803bff008808801e,
  0x81ec0b0001f88018080025702341880a20800aab0faa64801e684f4800185f0ec8002c080251900e3608018083a49b000070801e0811bc900061480d20a063000280800371054000800608019fd10fd64802a0800925042ea080b40800df3152b3880307d70d800961000043080004f04659d005408eb54002408001bb031284807e08046d5000fc080144f1cc8006c08003770070c0807e088aa81000034801e080239501d558805e08000df4ed0bc808408002330263c4813a0800d4f159d3082149c808800bc087097f0001d0830408725e3000078806810959800463262a400442d868400340800be19e48ac8030083f0b900008480440bde5c002a0800a4914a1608058113370001208198f50003e480b608005fb0040608018151730003a118f2c00f8b0273c000c0803e1104770480480800101080011900fe0d001c101424009c08088eb00285c8176080640900c3e88012080422900652c826404cc5401b6,
  0x5fe048001008001bb8cd3788050786898002421fb60008e0801a8900b364801e019788008a0b18dc009004fe9c00cc0800161080017f0c8ae50078088c7400480800f2904d184804a080015d02ceb8804202470c00407620fc003c08010f10344ac8056080028300bcc08018080015102eed0806c07f74800be08017d5000f9c802a0800595068688813408000e9060f80834008004a9036c008146080242900490c801856eb1400724b2320000c3a18a8016c01c41000440800a5702e9d88016080d28b0086f4805008004bd064274802e07bfc0000c08002831da6a880260819f4f00139c8072080b2bd006d288058080013945151880065d6b7c00f620c730000e05b08400c00885c4500008c801c0800b11002ba4801a0a7215f000008804026e7b8005a3a8204006032c064002c080ae4900084480829c163801a608004192cedcc819e08003a10c1f9083ac,
  0xa8f708005602298400702fa1ec010e083c655000060806208153af002ddc848c086950900002c813008003470099e4811c0801565003d3480100800f9500e3f480060802479022f808038bfea50000c2cd5680016019e54000604e84000c808000e908000fb60af91002808004c135e62080de3635f4002608001af3d4cf8806c0801e95003d008066080139d002e54804e119ca80006026164004cb5539c0090080136d264024803209a5ef70000108004080001f080007f2eac59000e02cb34003008322ed00026c8004082c8b50007ec803c0d5abc018e0803e8102bf3081d4081e9d70004d8802252ded40186747eb800080813447001508804e0803ee7000f64800a080a585001d88804406a550001e157fdc000a9b7cc0007a696d9c02ac7cad2c0010055b54003c08b8a950000b48008204fdc001608000f187f96080900800071021d8080240800a6f001c988008,
  0x352c7c00dc04269c00565879d8002a7b1db4015c01b47c014a0813e0d000668803401e1b0008a08039dd0034bc801409d954024c74f53c0064080fbc5000c0c80320e56300004027a080048080040900889880448c76b001ae08003298f6454804408003d100526c803a08000c51ba998802a23ba7c000c4a916c001a087284d000088801008001af4119a88044080063d01429080d205abd400e4080326300580c80340806f8f00051c80301c410c008aa364b801be03793c04c801c33c00600e8dd4003a080098501e2e8803008006cd0073c88072339714006e04e758000a08002410b4084803609029bb00001880180803d1f004cc8801a546e540052da5200003208e5d8900001480ee081005d0002408060cc7b00003835e21000900252d000280800e3500f060808a0803f0d0446ac8008084b6c100026c809a,
  0x80952700038480660310c80062116584004808001395c1d8480420d27700034085512d0000788008048628001e0801eef000cf480660844221000050803c08002a1010e288012037d3c005a0800bdd69d7e080160801fd30376a4800c063c240032080066592a4488048265d78001208001eb0184f480ac024bf400060800cbb1fad60800c0256380012081f8cd0004ec802a0800fef0018f08062080074f00f244801e08000a31aba30801c059988000c048300001408004fd76eb488046084187300003c808a0808b070003d8837208001258f48dc824c0800c7700528c823a081c3930004988042c274bc000e9fcf8800402caa080032a1a9d40060099d1c004208933310000808024066e18000c08006f1bab5a080464e26940048080064d004dc480140800e7d02b49c80ae083ba9d0000808046047ea4007e080804b002658802cbf3d200070411cc001b2,
  0x801b65000bf480680ffde400040800e6b15e52c805604ca48005e100015d067ca481144b06e4018e274a78003403360000120800175080059500bebd000208002f900a0b8800a0800239006b4c802c08028ed000c7c80480ec2ac0084080089f0025fc802a2018800580080244101d280807e08007cd019cec800208038c50183808018080368f002090801201e29c001608001e731f50081144606680084080312d0340b0803c01bf780012080028d3889d48032080151f001130800a080090500e0c4802008002cf088174801c080161900128481440cb5bc00860801d410cfd708006080025f0081ac801808015910057c4800c08696f700008c800413a43c00c63c2d4800143b5b20008408036e901ef58814e05f2740048080095f1f908c813a0800b5d01c2888006080004f080006590327506ac080264b000e64802c080021d00847c803a1fbbe8000c0854683000030801446961800100f2028002a,
  0x803127037a10803208024cd00171485a608001af014d20800a0800049080024b176c7d000c08e04cd00006c805a08004cd0099008030d4f3a00068080043f00899080283cbe8000542057e8001808002cf0740e8806601f65c005a080102b06e53880308e783800120801f970630248002088fd9d000020801e080035f00877c805208005510162c0803008000470800119787c210272057b1400160c3a50006210856c002808007cf08e41c801a077d8800400d9a88003e1134ec002a0800727002068800a242ed40024507024001e7caee00048042810000c048408001e548b2c002a031db801866d34ac001a206818003044957800a608015b51431b4822e0801f0f057de08042080694300069c800208000df048418802803ee680032b1dd0c003096cfdc00540801ac902c0d480060805bc9003730810603fe1c00c80804e1d000eec8064,
  0x2f663c001c0801e2b000b9480060800509041d1880060cc5f400b0082522f000064822603a98000de08003970a2a5c80500801ec702b8ec809cab9db4008e0802f7d0020d080f8080c6910001a0800a0800d2d520644806e022570000c072268003408015c5018cf0801a0e4064001898ebac0016038460001e08030bf002b44802608378670001a8808a080877f00314c83fa0801237006e1080500805c47010190806402a5280002aa9894001c0800d0118b4b4807a19d04800402f4fa8001e082cccf000204804414563400660800611004e88805a0c424f30000048022080d2470056d0800e0802a6d00925c80f6031b3800fc291cb000580802d6508c10080020800823003a34803a08000290ac398807e0800b0300cf0c80d202509800187dc95800060b6afc004a0805a9d000278804009a968002a08023dd0b838c801e08005d506db18802c0eda100010,
  0x801fbb00c4f480160800bdd0014d080240815adf0000d880d4476f80001207765c001e06eb6000a60800595003564801e0803b1b0013c8800e0815fd30000d480dccbad440036081e0a9000c78809c0802bfd04ef60801a109d44005408023d5002fcc80b4080b0e9002aa480049ca2b40038067eac0096085e53b0000588006082801f0003c48030080006d0214cc825e0af5b0029e4fcca4003670a89800380752c800160800005536d6c80360800653009120803608001af01e15c801e0800e7100c3d8804a08001a505c344800c3565e4001c087c18d000024801e341178007e080a5d30005ac81220802975008f68814e0800cb9094ddc8002bc68880028081f99f000c788068080032b08f3c8804608010af0023348032081e1ed0006c880460208bc000e201a00005a080019913cd44812a082e4cb00007880180d5ca8001a0e6dac005a20e360010c08b76550000488326,
  0x4e83000fc03bdf802440800c5b583d1080f00810e77000c3080306d4670003808022a3024c40801e80e124000408012bf00a7f48018080014b080058101104d003e1f7f50000a0936e40036080011b08002a1071fd1002c185cc8004207ad4c000408001df080031d04db45007404922c002208156770000c080500800469003da080dc08030ef00484880385c1dd8001e0807d1d000fac807c0841e1b0001ec8146036188019e0805035003af4821a082df9700061880cc07077000a408069e3016028813608006fb0022d480020803e3305219881b604b6c4002a08026f5004df8801c0802b8d001c80802ca92308000a081cf5d000dbc807ed923d8004a058dec00d008003e5004a4c800851ed7c0004281a9c00241652dc00244eb37c00540813e370001bc805a0842a002ea23473400825380c801201d75e80008080197900a9d8805409035000ba,
  0x801a3f033620800608028bb00ef24801e4a4ef80046c7ba8c00e40615540086080317300cef88174080095f0a3670851008017b90581b0803608022e5006844802e0804e17000348808010cc480060080040900e2d8806c178ab00034080bedb0023e8806c080931f000b1080a80800b5700384080360800d3d0288b4801408889bb000044801c083ee870000e480080c137c00301c4d5c0034082d56f0003fc800c03ee5c002a0331b000604d175000300809127000ed0801eac9adc02c008033eb01060c807e08a94f5000068804808cdb55000028800417154000424f6b54001e08000895a7080802a08002cf00660c8012042f18003208005db80af5c8040083ecd700051c801208001c12a5a0080320a54ac000a0801f6712a24880620875140034080060d00606c80240811d3100048c80600804643004cd48032080893900071081f0080005302de1080660824d0700081c82a8089cc730000c48042,
  0x800b9b15cca8802008005994118d8801c05e6e0000c171588006e98d6f4002a499e98000c0802683002fc082f452adc8017408284b7000470817844ce80009608002f90ccec4824e080069d00486880820827c250000cc802408007553f54248008038584006c11b03400640801e7105f334801802264400380d50ac000c020f5c00280834cc003837838c0022044a0000260961d6700001480520e14500066083be8d00063c804206e640008004d2400232080033500747c850a080365902a198804a761a940024169edc001208003b31e848880460a1b5c00069f6c900008080183b035ba0801006258000964e063c00024b2d50009a197de400563b1910004e6157e4003c21621400060800a8b004c30801203274c002e080023900a29080020801357003c8c80220c0e280014,
  0xb9fe88001c10f8f000fc34e108003003352800380850147000178801c08983470000908050080b56900025080060809e23005f74804808011d108c80c80400581f400e0080007f04b454804808003d726956c80120834dfb0005e08004090d81b000048805c7cd0e0001c080028d2c2878801a083627500028c80600340040018022144005402e6b400060260b00078377060000601d19400420be19000460800c1101368c803c0547a4002c043b740018080dd9b00067480420800443005680800a080a00d0026dc80b00800ddb09b12c80a80da51c0060096eb4022e080037109f3e0811a08040b70086fc821608001670182c08004080f6050007c8802a08024d908ac5480361992a8004a0825baf0001e48174c036d400ee080022d0495608030080019128f140803247a374007020af84006603b370005a0801741053e2c806215d5e80010,
  0x788d0002008079ff0034d0802a07544c000a08131950001388020082f71300035880100e9688000205d0ec00480800c2501d99c8042068470004808000c501f480811808016cf00387081dc0805a3b000818823e55f9a4002a0804067000c7880180486d800380801655002158803a02a09c003c06b34c007808004c1083bd480505bd5cc0034080206906c9cc804449ef0400120557a8002208001c10800277015355000e08008db0399388082dac01c01a002314c018a08002810125a08006a63fd4006808019ab066a0480340800d13299a3c803c08019b10032648002080c71b001ee08006212a2c00061517a8000617e8640036056fb000048fb098000c0811f330000f0800e2c7a3c00240c0ae4004ea0ec1000e227cc2404aa0801fd30c3048802c222100003a080010d0149c4805a91d3b800a40822ce70001708024,
  0x3eb5c80078089be0300003880522488bc0012032d3000600815d85000150800608172d50000b4801408868b50000dc8040037704004a0804429000998803c080003b08000adbc3b910054080004308001a51423b900340809aeb00a5c08030080067901d820800208005e7136a2c804c52f83c019e0800233056ef8816e08001610800293045bdd042e0999d00004040cc8001a01c78c005402a754005e030e70001e2b2234000c08004d5004e848008080406105621c8024080315d033f74807c12f594001e0804e05010710806608000a308001191294a5005c0805ba300815c8010080499700222c805c2c1bcc00407262dc006c08018ad00588c8020353b24003caba3cc002208007eb008460801e44bcbc003e08006fd051428804e0801fa506a484813c1e8c1c011627e978028c08189a100021081460807b2b002b0c803608012b5000ce880588a87d8005c08001a525e8908028080446f0019208018,
  0x26f5540094080257300074480180c8a0c000608000970d0b6080200808acb0003e080240cc3280042afcf0c005a093cb290000208022080025703264c8084080d50d002db480020801d2302bdf0801208525c50001cc803a080007108004b106403900b4080023300eeb0804860aa4001105b59e003d00800049551100803c0802c2f02d048804808020fb1281a8808c0b69e000a8080c6850001d0800603eccc0004081bb8100009c80b60832f77000410801608007738e03a4822808050e300345c80e40805c4700042c8098080941300622c804c080028102565c80aa080062b047ef0800c0ccaa800161d490c001408062a500103c8018a19644001608018df007ff8800c080058f807270802009fd6ad000010800a0cc3b4001e080e7df000540813e0802b6f000dbc821e0800dc7001a48801208139bd0002a481de0814603001518810401c160002203138c000e083d47100004080ba081a533001fac815002ad640012,
  0x3dab8000e08005fb77b7748042066698001208126490014bc802208001f3080043f007561006e36b28400480804021000464802e0828603000078806208083e70003ec804c081087d00138c81500807c7300792c831808006476eaf2480d811195401320ddf8800f80800745023af880880800dfd00b958810e08006070800683002a0d002011542c0064080041b003da4801407a38c001809817c00b4cdac84001212505000240741880006021bb4002405c38c00540801a5100128c803008000f1080061701d825002e0801d4b00345080060676d4001e0800133133bd8805608014b10516448058056184002425e7a400800802e9d007b74806c08010870c789480700800d7931065c800608023dd0349208014a12448044808040a3022e78824e0377d401f8084514f000274800a10fd280024cd7700004a88e454001654f240000c2137c8000c08000c708001b11cc4710026,
  0x8051d300030c802a08006f7003708800201fbdc004e0309c8001e080520900d13c8006025ab0003408040b702aa0880500874b5700002881a2080013907b8dc829608007c30021e8800a558f0c0018080033b00f804806e080064d65cb58800651babc00160843bad0001208062081689700123480fc0802ed300068c814a2b9690026a035e6c000c08001f703e08c80062b64a8005a0938cc00220801e0b0bda20803c080319902344880381806b8004608001df00a434800608002b3080032900f2a1001e084a389000054800602a55800180fa30800503199e80046080059f948ce48080bcdc74035a10c8b8001615edb4015008ef6e7000024800608002f501ec9080320802303009c34802206e0e8002408000bf43770080080ae070006a66996c0122080561500032880780802c930011d881fe0fae340016080008b08001fd0452410036081a7e50000cc809e08009490044f88058,
  0x23cd78006e0249dc00160800b5d009f30802008028510026f080040801cf301954880140576a00016171aec000c01b264001a01dd88000a08008290615fc808608087a900acd88078025ee8001c08001bb0436208030b13e400060080f4ed00660080080804553012ef0806c08005810c1b88849608002a10203348006080063d05d66080260810f0d00434c8084080044906becc802a080021d26cb4880580814855000528801808011d700c22880121ee8ec0012b31870007883eaa0000c034278000c0805ca7004a70800e08025cf003404804208008bf0c5ed0803001e79000705270700014080568d007d68808808001c10251e881d06430780126410684002e095991100003081200833a2d0001508026163dd401c008002b3084084814c081a80d0001f480d60831b790000c080a40800e9b0a0558800a081947d000234802c080112700f18480887c902c001e0811e6f0006c0802a,
  0x4b52f800140802077000e60803a080079f3b79e4801a021d4800120804be5010724806c080d7b1000b54803610af50001c0800c3105a31880300801d35018fd88030084f96900010880980800f072609088090080427303d6d88186046db4011e02ee000186080142101e03c84aa08064f70008a0801405e7d8007c0804e0b004f8080201fd240001c229038007208d6363000024804808141d300177c8038080169f0ac68480300f38d4001ed2605800362154dc000a08003f1ca1208800608008f50029dc80980801093002b0c806601d5000070c4e2a0004a7bd424000a0802fe700f0d8802c62a0a0007e0801e2f09ccc4802a117bf0015c08a9945000038800408060cd0006f0803e08004c701172c807e08ae9a3000028820808002770077888158054568036c0e7e00004608000250b9e7480121b411000b40800dcd004d28800e1abb94000a0803dcf000a688030,
  0x7f1d401420800b11037dd080ce3fc2d403721b251002dc01d06800122cfeac003a03b94000600c48000008052930000c02d508001023f208000c082d4ff000420806606c774001204fc5000b41c2d3800240803d9d05bb00803808018c1016ed08004020ef80006084c0c003c2a2ebc00140805ad3000e2c80044005e400980802e2d04ff9c80400819907000114801e08004b106877880421312bc001e080103d5b81c880d203294c0012254520000e0800c8302a6dc800c5253940010086b4d700003c801208017e9064218805c08000bf40a8d0825c08024190f88988158080018d00d838805e0acca4000c2ab2a4009c085355500003c80a20845b800c0098b080008080ab4d00083882ee0806f830002a48064080083f00cdbc801a080013d05f450807208006cd019b94802e084d04500027080780806b41007aa0800c,
  0xfcd5c001e254af00068082fe970004c0805e08043270004bc801a082055700083080280802501043500800e0903ddb00004480a84aaa4c000c080926b00254c80340bac2400380801c2b06cf348012080028101a080800a080cf790021b48072080088301e13880aa4098bc00480800c2f3f975480d235aa000004080051b05e9c880500829de3000098805e080464500960c8056080094900475080fc0800bcf01bf5880c029ab78024003dfe80064046a1002300800ce300d27081369be47c0020027d6c0004080374903c5c480240802dd3001644805a08001eb0857a0801e080402500378c80660804ac5003ca880200a43980040081736b0005e880ae080a29100228c802a080163d002298805a667fa4003c08007bb3721bc80a82a084c0038080f35b0001c4800a0cbe980056080175d001394803008002dd080048100569d004e080052701810080180801ce1000c70802433399800fa080a0fd009a748140,
  0x80c8b7000224806614e5f8002208007571d592c801401a24c000408015d700e7b4801a080003b08002e722190100460caa3400740824bc009408029ed00062480069bad38002a0809e810063248044a614d400360806e330005b080a81c8a40003408020e7020e3880f2064f9403e40aaa64022608030850104a0800e0c54bc00060801c8b002eb880d21a741c00720802345002fb080043bd798002a02144400620a3f90000c080258d03f778804608003f1006b9480020801ba70eb138801e24ff94000c080260b01f7bc807e7a5288002244826c004a080262701bac08052022d94001e44f52000140800101014848805227c3cc004207bc900036080043f03042c8066d7d288009609852c014a09366e1000018851c0849189000120818203fc1c00280800fa1022194801e0801b8304b8108020080312100c350801208011d103da748010,
  0x8006232cfc2c801603522000a208000b5a1427c8134080035f431abc801c09e3f40776308d10000408000a7080010f0abbb9000e080016f01e9048004080c7e100225c803208e5ef50000408010123de0002a080006715804c805417817c0012031c800006080098f001f44804208003017726b080363a6e2400148caa9c0022042c7800082a3118005e0fa98c0006080023b1ee4c0801e14b194002a2f8ad000440800f4721fd18800425e060001a080c34900071c800a08230d50001688008134be8000a08083b10002f480aa08009ef003820800a034e6c002c089361300001c80762c3c88002a08017f50043d4802a08496eb0000608024080043f163cf8804850f718001e08005ab0346bc80807962c400461ca34006380800161033cd08166080135d334f8c8078080096b004614803e09db6970000088012d210f4007206e270003a1f9ca40014,
  0x30640002296f084000208031c300167880280358c8005001a438000408168bb00048080141000017080014b162fc900d8080107b005108801c12789000f6081a78500113483480801de1024b64800608431ff000198806208158ad000404801208001bb00dc0080545b6da80082094cf0500000c80080ba64c007608002c500ecb880080811a3d0009c880240803e09033b0080061909c4004e1d2ad8008e081985f001f2c800e08005fb00b1a08022047754000c06cda4001e08025310007f8804e9bf54400200805c51003bec8054082d9a900005c8094098713300000c811608001e71a171083d808001df09e600811e08016f90b2c8c80a408673cd00012481a40804f7b00a54c8072030a1000343fe5080072138d2c00368a5a78000c080009d1975808032085c7a900026c8040125bbc00540801a6b0027b48020265d2c00540808d9b000274801813f504002e716b80001a,
  0x4d79c00026c09e84002a0804603000460800c08065f3009ab8801008030df000dc88006080416b0207cc800828c3cc001c080501b0156e4802006c89c000a080134509dd4080e60803d9d00e8b4800605fd68014e08018d100a98c803e08004cf02dbb080120807151000374806aa5a638006608019cf0f4524808a5f59f802820c948c00020800e71002590801e04b7cc003a2f1fc0003c2ee7f80444a4bec00050080051714f060802808011e700255080260800d21011abc801e08013670901788018081dfa50001a880a608171850002948032412cd8002808004b100c558800e93a20400460b5bf0003c081600f0001c8801a0801f8500c92c80a8b713c400b40365e400040806f3d00dc748032080092f0111e0807e0801e4f01333c80480806bdb0006a4800c08002ef00613c81fc080007f08000c50a143d402c080574d0044bc801c0800e591f17b4809808b8525000034806404781402de,
  0x1469b4007283b1d8001c08000bf04797080142c9588004201af3c0024080093505c9b4800617c410010e4c3114001c080019108001df0aed75009008117df000ad4800608010fd0033f08122080392503b6d4803417b86c00780a611c00fc4f557c0132080092f00f858828ed4a05400ecc1c6dc0048428ccc000a0800101088680801e08004a3419ed480c208006df02f9c08024080007f0492c880fa08368d1000294815226f8600070080017b022b00800c080026908002950229c9005c05fa7000180800a1f126800800a08001330d38b480380858e97000074807e08000171d8a80801c1d2a88000c3916b00002129b54004e01bfd0007606533400660fc288024808011590c07a88220d50ee80036080c5fb00035480c691d6100044026588019e1d73bc004e3df9f0008e96570c008003e15c011a080010f080015b03a3a100d0,
  0x80500300af9c8034080013d00b694803208174550028f0802204b81c0012080042d01ad7880b0255988001e8c3d1c002a08acef7000028808408086cf00167080520716f400c82003a4005840ae8c009e08003ad027830858c194808007820f41800180800f170908888026080e2f30001fc806c0802113000e24806408045e300486c804808011052e0134806e073300000a080099b00993c805001fbec002a080092300195880120805123000d04801e080d5c10006f8802424601000480620c0003a2c34b400020606080016080c7c1000aec804808000b5080011b01394500b04264f400a00ab48c013808095cf008a9c802408119e700329480502de1ec007c2062d4025a0822dcf000068832a7aff2c011207b6300074047228004c01dd30003008005171038f0802c08050710036e8801c26250000800808675000200801008000e508001251945e1001a,
  0x80064d006f9480100805b1f0003e4800e08051710242e0800408001610586988080091c5800160800065080010106441d0032080108700e81880a608387f10001d480481c34640122082c2390002a8803aa5ba9c0036774eb800243b85c00002c03dfc002a082b8f100005880700832e910000d880cc0800fe90c0090853c384ae800fc08000b3080022d048801008e08005d10179648002080043f08004c1006821001063bdc0003603dbfc003c080098f3ed0e480301738bc00505ae96c0046201bd0006e01ae24002402e98400160803c1104dd0080120940a4006808050770032fc802a2ec208007e066db40012052d08006a5dfdbc0030080084156f67c800805cef4000a0802353099fc080022edce400160806ee30010b08218081c43b000320801c081adf50001988002080263f014a64804e0800751009e78803c08001f302aa90802401df08001e0804e9b00089c8018,
  0x802cef084df880440800e1708e4c080525eea8c005a0800d4f0973c8801e08001c9650fc480541472f4001407586c01a824152401825bfdc8019c1d01f0006601dbec00780811a250000fc800c080031301d0948006d26bd00018080038f0d644080446d55a8003a08000f109773480120800eb90040e080380808f710004f080d00444f00002080589700e62480061ecf800040a4f400001408000351efab8801208030790037e480de564dd8003a303da4000208000c10800295038781004608000fb0800329014b45001a020440026a0815fcb000434800c0802581000a64804608019490044e8803e080045d0050a481560f1a6000ba095e0030000148468080285105d98c807008003d70039e4803e0800bdd00d88080288bd9100026027b8c001ca1fd54003c03ebbc00840803ba504b4ec802a0806947005a48801208000c508001af02c13d009008177350002f480c80808df50002248054,
  0x813d0500297c802008fcf9700005c80060289a000101635c0003608016e1000bac801e1107780068084a51b00006880520800199029b8c805463341400020802b69009bc88034084a903000030800c0805d95000738801879a3e8004208066b90067bc804a08f56ad00001080640800d85028698809c0814bff0035d0808c0801d23079b888486080688700eddc822c080ac090004bc816886ea04002006dfc40018d5080c00240800b2916376c800410000491e4ddc805420dad4006e081183d0002608006055a740022080baf1009e10807e01f35c00120800599025a70800c2b6f68001e0727440038085874500008c807206d8b8005403fb200018be8670001611d5ac00120800dab66fea080260f8d04000a750a800018855f3000120875e8d00002480380801a0505404481741add6c011805c5bc00141adb3c0046080048bb406908054,
  0x147530000a1ead34003204f628001624555c00481f87740024080026b0079a480200804a89000e8c801c024cfc003608067910081308012b9be9c00127e02e8008c08011a706383080400802e1f05cf1080720295ec00b608035d5008d408054022598006a08021490013ec8068b0dd4c02e20dfa9003e4028dd8009c01b2f000360943940022080003d6c9f00807e0bc0c4000c08000efce6184805c185dac008e0ca2a8005a1f5bdc00240800083080049d01dd6d000c0801183001e5480067efb28005a46908c001e080354104660880483bb0c800301dc4a8000e702ee40030080099b004a9c80160802ee7007b30805c080188504ec3880100800f5342b148805c08de2000880802395018450800c080e4a90026e880360800b57002c34802408000e908001c901f02d00320f5aa0002808001f3028b90806c0568680066,
  0x7cabc00160813f990001e0802a0307a40044d0edb401a40801af30088cc80c00801697025dd48010081bb2d0002c4808c0820315001744800c0801795001324800413d03400060803cd10008e88018056bc800060800f3100102c806e0800a7b021340806605c27c01ec0840b8300037c8058080591b0025d4801208048ef005b688012901194000c085bae300003c809e1e91d00028080035f020280809c4c7b98008610e95c0192080260b000848800c30ad0000640831013000768803808018df002ac881ce23781400280850c2300003c80a232aa980006080887b0038dc807e08002a502a090800e03826c00522dfff000f2056bcc00060645200046080055d06b4b4802a36d800001402cfd8003a112f14008c0802ff900207480d6071460044c08011fb003148801c0800029080008308ceb10002341224001204968800f45a9cc00038,
  0x3d0c8002a2f7f84009c52461c000895acc40048080059945caf4802a108b38002a0a06b40006c411e8005e0951ecb00000c8026726c70003008001bb039850801806d8a0005a064bbc001c080042d004eb480382677540034080051b10101c8158081b2a5000964800a98d7c803300801241301998826a0389040002080004905dca0803c080029389dcf880220801ad5006684804a080166d018f7080ba04556c010c08024c5002ebc818c08259f10005048024082602900054c801a684e3000960801b4710555480361b7798004c08002ef0c60c080260801ec5020c14802a08068d1004f60802a2b2d9c005208e46c500001880080805dfd002ea8801c08013271951e0806e080177705aa6480f008000bf01363c802a080b3810002f0804808453d90004c0800a02406c00420801e0b0073c8805409960000600806ff700a14080800809c2f005bc081c8080149f0111508252,
  0x802467012228802c0812ca1001cd08030d7077000280803b23000660801e0a923eb00000c80020ab3a0002e0800059080020b0685ed0032034ee001de58aff4004a0c0610006c08005a700b6a8802808294d9000bb880d4197a4003b8020910000e0802c2f008f2c802e9f4de8002438cd900020082715b0000d0801c086c39d0001688012080047f142eb4800c1087a400500529cc0160082c9410001bc80d408005cf099e14801c0960b8b000024807a08004a30036e88102080134503482c80a61c0cf8004808025d901d628805008000b503d5b880129ff1ac005208003d7054420816a09cf6400fa08031db000498808c0809deb00038082b008016190844e080120846d5d0003b48014080d55900290c80220a5bd00050080002b08000593508110034080a05b008268802404074000c2080330700775c801808bc6c009c08000b3bd094c80126cc010009c08045e30076b880160803979027e34811a,
  0x26dc4002a1c68a00036072004001e9efe48002808a52750000d8802008014b70cdd48800c1c7b30001614d2c40008098374002a08009a90245008006806aec003008048b9001d5c8066330518003cbd583000780800047081e2084780804ce10219908032080051b0509bc801074bddc001203dc6800200400d8001c0e9b50001a08014d50260b4800422443c00660803e09044a48809659cc3400968a93f000680800119014a20824a08041ef02cf4c80e409ab7d700000c800e080448f001c88800a0809e17003f24805008041150052fc80120800a61003c50801c0727c80036080060703d76480063fa4a0008608002a500556c801e02141800420636f40028ba2364000e308df80048a3b388022e080296900089c8238c7ef0c000c081077700015c801a0805d6d00134080280562b00056d2bd8c002e,
  0x287c8004e0810d23000154803008001f70192ec81ec08083570025e4807208010e7004ca0823408474ef000148802208116030000e48020080bfe300013c806c080bd3500115c8010080153d00825c802a0800269124ff8804ea9f824012802ffb401aa1f9348001201c4a4002a531f1000220800bdd00fb94801808002cf173c1c806007a46c003208024dd00e338804208008cb1af3ec8054080b07d003d9480d81c271c009408002ab080061700ef35002008011e701e76c80160803b39045a98808a05d96c00180800da30213248012080006705fe8080500801253083aa08052a672ec001e0802b990018008006806ed4001e075eb8003c1c41c00018080351d06ed3080140807b19000b3880a037dbc8048c03a530006808008dd0065c08088491a90017417e3c8029c0cae500016080015b01d6dc800c64bf0c000205b508002259247c0024080010d24d35c8044,
  0x411b0000a083272300006c804a095db8007e08000f104e6dc807c080059f0053f4816408030c7003b5c81d4a0ad440184083d1f900003c800ec9b9c000f407b1f8002a08001cd00918c800201ff00000a0800b2d069c54802a080014b03c108805a415a94004408692e3000134807e086706d0000e0809c0810279000e78800a0800d2b001adc803001c3bc0006182c580006430254001a0728080036080004f08000652da45d007e020300003c081909f0002f8800c080181d027bb0806435ce9800120800053080008b08c06500e035446c02b6081490f0022c8819203177c0008049844009a101f70001e66fcfc003c24c48c001270e1f800d4040bd002040848af700003880a6097fd9b00000c80080804db30003dc805a0808b0d0014d8804c0800f25035940809c08051a7007fc8801a5d23fc0040316df4007e08033b900a66880080802077016e088018,
  0x85a2a700006c80020801fa5007d0080280816b0d000c3080500800269006130839c8d5de8008a08719a500002c802e04b19801761bdfcc016810085c02100295f4003408008ad00870c80020801b9d000ee08010081cbdf000f0080080800ffb015df080040805a9d00256880300346980018095658001a0b46f400040801ab102f0048072080010d063f78803c08060d90009c0803c080007f05f47881862a4b3c00143b3a04001621b9e800300812f710007c8801ed943dc00060ea840003604d7cc00480800259080040901b9cd00300414b40002cacba00058084817300009080960a725c0006080074f00ea1880124415f4002a080a673004c80801a4f94bc00700800cfb006fe4806008000b50272348006080402500ace0802646771c006008004a304241c801008327eb00024c806c0a64940006080359b005f1080960fc8ac008422c2840176,
  0x776544003e0b9f60000605ea9c012408054d1000534873a080144512c8d880060cacdc00160802cb702e86080020807c4900a754802403251c002a080201b00f500801c0802fc3008928800e08c18d900001c8028915774000c0800dd3527c64802457d104003008002e748bd9c802008003a10082b4800a08004c10b84e8802a0801f970027e480480802113025b9c804a08001a30c13108016042b1c002608004eb00635880ae0239cc0046055470006608001f7012ccc803202a740007e0862ffb00006481e40800b9b00276c85ba1d7568000a080050306fcfc8002034690001c089148000208001d308001e700a81d403a021fc00008087242b0000d080ae08029470009d480880800107022b6c80060800dc700af08806e029ca4001208007095c68e8802404ad70002201b714000608000830b7ba0800203b0740036080ecbf001850804e0822d0f000b84801c080062f06912c806c,
  0x80012503c88081ea0816c390000e481f402a6440006081497d001c28804603f90c002408000e91c49f48018081c14d0001448038048db400de1678e8000606b84c00060801db30015d0801211a52400120920180084081756d000d608052080391d00359481f47c498c00d8080153d00448480460802c9f001ba8800e083b309000344803c2242240046527748003808008ef015f68801202c84c000c05c65c002a27b9c80030080591b005d98801c01ce6000180801a87002cd0806269330403480800175181474820208439510000488008195b98007803def8000c0806983003a0080b20801f51001b9c8006080006d15c6f08006258d7400420800af105a000803c0800b570043088068087f88300006880d608026ef0af82481102aabac000435ecd400080866b3f0001c4802ac1d98000045b15380066080c3b5001e3c8044052a5c0004,
  0x800133293fd481800c410c000408104f900108c80420800989003eb8807e08011d7000e7c80420800bcb046488802c2046e001980442d00378733fc00058077250002c227fc800a608060f5014cac805005c44c004602b740001e080214f0027b48054080217d00135c8096383370003822edc0000606d4b40012080040701a29080880856321000180800c08000c708001bb1a15590012080015108001a504c9bd002c47215c001608028bd006e40804204b12c001e06cc00003085cf200036080017f019ac4800c12a1f4025e080015b49caa080e00b25e0000606656c0034080642700e6c480e608006df003460802e0804c9902354480f20ac120028008001b701c3e0c02c0806845008e488018081193f0024f8803408007cf06b670803208142bb001b4480340ce544022e0cbef80002dacad4000a0bdff00008081bd250000a0802287defc000e,
  0xd6fe0000c08e51800120800fd30049148008024784001c080011b024e4c800e6531400058050550000803aa80000c080357701722880640ad8e0000e0812bd50001e48112084f5d900006080d80f53d000680855b9d000160813008000ad100980805a0802141001c14807a04a48803e209c5c8300000c801a0395e00006081c373000a3c805a88d1a0003a023f34003e05ba90000c098498006c0800119024a40807c0e8f38005a097088d00000c80060ac9680002083ceef00004c80120e5e200016135aa4003c0eb68c008cd1b93c02280464a4015a18fba0001e0800e7100639c803e058ac80058080006713cd88804a0b3f5c004005649c000e02b348002803967800386dc9b80040077b6800bc080043f6c2c30809a0c90e4004e06c7800080235280019e,
  0x823ecf00049c801c529e6c001e087c8950000a8802c53e8e0006a080085900222c803208006f12965d8807c6da250004e08001f30a09ec801e0804db303e328800203124c00300241940022080e71700057081940b4f0801300800f170051788116080a8d7000b5481fe0b428002160860a400f00800a610841e480462e01b800120804d0f039c8480923033e0002e0800cb51f752c80361c618800020800827029414802a2be680001c08010c94d0508803008011272c947880380807019016138802e098f1c0008036c7400522a2ad8006607070400ba080c4b7009138815e0274b40078080005303a054807005e68c001808004c100771c806cb1c96c0008084667f0003348046082317100007882b4080657d01de1083ae03c73400100802a8304725c80360802ea300ea48801808020b903fdf8805a0806a75001aac800c08010af1ee57480180863d19000174804e,
  0x8002a101bb9c809c6c39f40006612f3800340ff33000420839d070001148006080002b286980805606f11c0034026e74001439512c00be0826dc10000a880920abafc000a080134902f5b08048080069d02490080360803f67057cfc809009486c06260807e2f0014a88102097c225000014802a080017f01001080480800af354f2c080ee0940ec00380800c6145b49480400ed4bc001208000a77e2250800e042904001808005f3008b0480100f5c4c001208007730239408024159e28001a11585c00820835fa50000c0801a080d8bf00143c801839677c0018691dd4009a0800a7f1b2fb88096021654004e01b3f005b83c8dc002e4603848001c04a1c0000807a9900012080260f01777c800c080085f04aac4802208012971a631080140877bdf000068803a21f2f400aa080e6090001c0801c080026500dbd880021dd7b4006c,
  0x80118116b014800608040db0533688070080015b080020b0afc39000249a84c001201a7d000340800e2f00112880260804cf1000764807e0800679002a40801808001d3049510804e02c3bc013e0836857000238825c0800e9b002ac08134a92a18001815248800420804d8100ccec80a018b0640168804fe4018608030230013388002095564004c080049d0c23f4805a02026800a408001f70294d080a0080025709a3b0807e5e6644001acc6700000a09339c900002480146e392c00760802519001d58800c0800f6b3ab540802c0f92f8002a0800c9d101cec813e080241906020882fa35fa3403ea059390001e0814719001e7c8042608710000408369b300019880080449a8001c080017b025a40801e08003550253d48074081f5c000a0b61780060080103f1cb4988008102c9800c4080067facbe708018080001d27de00806008001e7080064d00d8c100900859bc90000608032,
  0x8031a90005b4800c080048b04d83480521a7c300024bfd1c80014080013d013c40810810df90002e080c1cd0001a4805a01c02000446bd4a8000a0800b030092ac80482bb7a40054080013d03bb5c811c14af7401da039820017a0fa8ac0046080023b080062f00d7a1009604b5dc012621e598003008000491b5928802408065c500ccc08048080a5a7004650802a93be740060080043f0079bc806e1907c0001608137e7001cd480a804bdec002008026ef00184c80d208008ad0019a0800424a1280042080457f004074806208006d30041908048080025fad750080700383a000060800fb5041a24800e0eaae800de0a83c4005808119ad0002dc8078080de4d000984806e08013270f254080300801b91001ae0810848199000c60804261000d6c81ae0807c8b00073880962fd57c00662e5510005411b8a803300801693029d788024080d2fd0014a0800e,
  0x71aa8011c080048107d830802a0801999006694806403c12c00d408084130103cc82bc5f2c5c014002816c001c9247bc000e08119a5003a608024126718001c080f48b000660801a44e084002235ce6800ea025e24005c080131905612c802208002e3ad19a8800e3dbbbc001c0804ee900e1b48012c04ce0005c01da880040479a48007e080276b0378fc80aa0800fa105a488825808002bd01a1f8800c080c065001c90800a080038b00ba3c8030081d80f00056480ae0aecc001f428478801bc7671a000462d603c0024083ace500009c800663e70000720fea0c00364a4870001a08093b300716c8046080025fabd7108056d49af4004608002a5246cd88018cf98e800aa08004fd12e5fc802206d530001a08025ab001fb480180ad7d400360199a00006087a6770000ec805e080041937e2e880ba164dfc023c,
  0xa0c7d0001a505034008e08168430001e0807a01dc44008e0801c0909bc70808c080098f014bd8813009557eb00001880e0139fb8022c15bc40019a597f5c008408002a102132c80a20807703002cc0808802e6500164717a48004e0eff84000608001330154c0804008006d301b9c080305170200066d08b4c00ba51ba6000320800191141a6c803c0800b110014ec800a0804d6502a150800ca3f098001e0820f93001554809e081b13d001760805208001f31fea8c800e0b54e0009c1ce6e80112080931f00027c82d6203b6800840800f07022c50801a08045130009bc8192298a38012a04724400c008017f500c59480720802acd01a3408198082914d000bd0801401a098004e080025955b1e4800c215954000c07181c00221645f80032085048f00004c80160634980044080130d001ac080540804735000b08806a0801a511c338c816e,
  0x80a213008ed4801e0801159075bb8806e11db7400a267cc8801aa08024bb00067c8004080092500480c807e080032b007170800e08058ff00061c8036132b68001e01ddf400340d8e6400620e3de00010080008908003290a7101007201fcbc00325381c8009008020a10bf67880608b4ab800c4578b5000e4a8f4980006049c7400144bf11c005a080010d02392083ba080a05700072480600806253016ed4800a08664210002288024b673f00036106944009018f294004e174558014a043e5402480ea73c005a082390007e08005bf05c4f48028082ed75000b04800c218cc4002008041bf0009dc802224004800b005b5f8001c019e3000260209a4005205d060003008000c132334082fc0ab2f8001208013bb006164800a3e9af000ba038fac00140802bcd0135bc801807fd74000a,
  0x8eee1f00002c80f601eb4800640800a3d051b40804402aa7801320817b7f00013c8192042d1000460588cc000c6d33bc0078b90e44009e080022d0272e080360800a6300334c800a118da00054d6ba380024080358d047190803808003050606808078080014b0a13b080160800d790042b4805c08029e3000bb4802235cd780092023e34004008003cb915d2c80200802be705664480ae01a8b80040084fb430000d8804a08003977c328c822e08193030001b880fa08189b3000bf480020b00c000060809ec005e080006b063b588096228bc400a80800bb701aff4807216ad18021604a96401320840d8012c1092f0001a087ea3d00015480fc033424001e03ea9800480800be900e6f88036080004fa0156c8064084054300009c80782052fc00143237a400a2080187d03d0b880a808006a30f780880a003b23800de0800419006b94800c,
  0x8032cf046668800e4228c400300801b2f055bbc805808008530151bc8116491770007c080028d1e2598800c0810b2500432080540a0e48002002ed38003a08675dd000024814c1d3bac007208054df001f48807e56386c00220803001009348806808021fb02b6b88028080343700e6b8800608de1af000024804e08034e1057180808008085a5004880807c115de8007e0821e830003fc8008080032900c14c800601c63000d2080244300065c836408ea34035003e774001653767800480b9448000e01eb6c0010148ca40026080139f002ea0803c080d1b1001408801e3a192c00061294600082021dbc005a080232908359880240801bd100cf60807e080076d00396c802603a678002e08002f5008634801e0802dc5027a80804409b308004838dd480024118fa0005808007f7938f1080202baa7000180806037000e0080fa36e9ac020c,
  0x71bbc0038080a3af0001848006081325b002918801c0486600032080025fc8c9148084273e54000a08001afa5b5e08030080a72900c180802008001610c90408018098f5000d20b2d0c00a808019ab022e04800c998684000a01d0d0004a080005308000831f8045000403036c0044080139d052ef480040800851009e94806208016cf001d008010056fa000b4080092303c7c8804a080220300c2d4802808046810056dc82a0080038f00627c809c080116300c1d480a2033a380014080026b84de708024081c98000a1f5d440024080a70f001b24800812e0b4001e025840001208089d10016e480b409941c004004515c003001ac6400080a00dc007208140590014608004019f38005c375e6000120801efd021b54801e1e694000c008162b30001408156b6eaec0280dc290c023608001cf0594b88034080909d0003c080260803b810004848016,
  0x82325100040480764dc430001a073d2c001e9c5660007e0811bdf0001ac81c808013450044d480be08005a7020aa88032080133728524480120804e5301ca50805e051f84001a080136d01a6e0802875b910002008002e3006b3080fa08018eb049a348080080354100982484c008009f50018b4803008046d302f7cc80de08019510df380801e11fd54000815fadc003c080f19300094480ba03ed68008208070510143f4802aaeb910000237507c0010080c9eb000a2c803c0830e09000144801a08001b11e0ca0806cd79db8003a0b4fb4004a08018d10041c08040080a6e7000e4080480220b000120834bfd0000cc8014080467900f224800a080009508000ef3287d10014080222507b9988036080534b002c6c80f008002f500fe54808208004450b42b8828808011150205f8818008005b300c5b8846808e8c37000018805c0802d7102b6c0801206fbd4000c08004eb00908c803c09e134005e08001b7029610801e,
  0x28ed4007e193750000409f9dd700001880063609fc00501b1f0c002a08017bf02e31880bed2266400060801871007200805a1642bc005408001e713cb0c802a080091d0045f08036093204000208006f7012160804e0e4bbc00700800aed17a5ac81e00842a3f0000b482a8081881b000104804e6098d800e8080028d0bf298808a0800e5900be74802a080258d001680808a433df4007805958c005a1d03e8006e0800bb70016348054aebc84006048a204002a08000830244f080040800377080045d00955900500802da9002ae8801e08005ab137eac802e0dabb001ca080203300cd848010042474005006071c00060800a8b02bbb08018080e4eb0025a080220556bc0042082518006e167b34036a080085903bdd8811408000f10e5440803602b74c0038080025f04f7ec800408013ed000d14802c08047b10003dc80469e48e8002008115d90001d8801e,
  0x80043f039f3080260cb4ec004c0490bc005413e05400d208010a3064380808608007f700683c80e2070470003c08092f300022881ce7f1e4400e60800fd1091910804605b89c00680800d3d0c12c4811415eb7c001c080c48700063c802a48e7c000124ce2040038a1ca8c0046080263b00cba080e608060ad007ba48198268c04001e0786f8035ab9ea24000c081831f0002fc8028080933d002cf48012080154904f7b8805c028d500046080aac9001ee4803008004b100a44c80143d2fac0012067f2801001c53480018a9bc48003c08088cf000f9080243598980038080277f000a288046192594001e3010b0019a02c18c01a208002dd13e76880780802ff50034c88042363eac006e06bba800a005c08802d8159c28002e080363b05d0b480020c4798000a038d2400200ae9bc000c,
  0x2d0ee8004208009594c6a9480540803aa502b8fc80240bc73c000c080011b031314801a0832953000268802a05e18c00520800b5700300080bc08010f302fff8807015b92800c0082261f0007388230082e37b000508803008008e109bf688028b8bd68007a080006d2fb75482760803991000ff881bc08ede2f00004080b80800ce31602f080120817861000ce48002444518001c080033b05a2d0801808002834e86408042029e140020095d2c00120800c7714a6688016083d157000144801e02091000440c10e8003a072b3401940808c270003dc8186a686400210080010f14ae60801c46d3280006081a13100114c802c023ccc0046153a68000c0804aef0005a0801208004bd006dd48018085b2fd000114803208cb28d00006881920803437000464828e1181a800b8082a0950005e88048209e08000e08df8a700003480040e7dd40030080112700a79480080804a45000a348052,
  0x80232700bb588166080038f0342fc803818f92c000a01b7c800780a6f98005a3e11a4017a045ff00264037b4800084f6df8004206ba2c00223c147000020803145007054802e08027c101ce30803228dc3c001c080025700afec801a080033b025f60806a07bad4003004599c000e036850008808003d702a3c080200800059080011504010100122ae984005a0af3c9b0000088042103db402162b92f8015001e8c8051c0801343000d6080120800f4300385480340805c87008484803007964400320803707009d30803a48012c0072080903b00130880120819fc00480800a4909429c800c08006cd0502748026080009d0635e0803c6fe8b8001e0a64d4002a081780d002348802e222edc00481b2a3c000204e1480046080051700621c803c02becc0018080040700b034800e080510d001e68804c08003710e19008024,
  0x80002f08001390a7f59034a0806857001684801630000035565788042080032902b58480180874e3100002480240801237059f4c800e01d7b0002404a038000a08326470001a4803c080d7cb006c84801808171430002f4802604f3c000c69eccbc037ed91f78018c409520000c977578008a08112f90002e480340c8f1c002a16849800320856069000134803a648ea00008c9e2d00016080007105bbfc80060801b2501798880020a184c001208004451f0490806602f7c40046080013d25e2e88036083a3c10003cc805604510000821175c4001e035ac0001e080170f005a3c808408009ef533b2c807808000673980ac80200b0c1400606a7f0c000409d650300000c8024080011b9c084c800c74055c0006080035f0213a880064b9d2c001808421e50000e48024397eb4006c08018850a82c4802a08015cd00ded880a4094580500002081d20b3fac0092,
  0x80015b47b4f480b608024df01a47081c20801cb7024bb4849808017ff0036148108080bd1d000e8c801052d16c0024080af7f00036c8062088f4a7000020806a081b27b001974800e041510003a08089230007bc803608b9423000090802c161938003c086de35000100800403ee08003c0822c37000180806c3b134800300806a69000828802a60a554002a080077909e0a0805a097d340002080751f00f068801208012d10e01d480940800e75030624804408044a500210480cc0800fa1002fa480062008d00070d7ca3000da080026b021d2480340801091015a2c80a80388a4023008110bd004cac8162080b87500b50080a64fc014005c0800d21329c2c800a08b6dfb00007880660a199400082e061c002a19ca6800344d1ab0003608006f7009f0c80320801b2f00148080460803607000abc803821b4bc00540935d39000034805208084130017e88086061ec40076080038f8706c0806c,
  0x8005990c6050802225908c008c0806c5f00088c815008008dd01450481740814d37000c1c809405d03c018208005a7006520803c0ac76050000088010082ca1d000078803c08032c90397b0808cab81c8008e080102b036474802608553f900023080120e5784000a8d71e800e00800a753434f88028080a03f001758800c059370004282862400360808b0d0009c0849a08002ab4890ac803008007cd08aee480820576480036080040f2db3f4801a080013747849880480cdfe80058080155f14ef3880144f3120001e0800a1f01d0ec825809ac545000014803a1b4440001408021c700f26880247f025000d8082e1b90000a080280800f29001d10800c2c7e8800960873a2f00011480300ad28c0002063278001008c3ffb000018802a0802417107bec8018080393d050bec802402079c001e080010f080013305988100200800c910e2c40800a533a3c009c83150400aa0f6ee00052,
  0x37f64007808006830ba34c80be5368f800d23d4334006c0cad7c05c02930740036081a945000a10805a0800d8b0e04a480186b162c00180800bfb015b84809408004c7707e5c80a40800815001e34807208003050049888088080092507a448803008ddf0f00001880140a3bcf10000108028a1622000800582a0001c0828e7700010880240615600038b923f001d808136c7001bc0811408002cf0064f880b0080d4330015288004458cd000240801d4b002838803608040df002bbc802002f864001c098b7400360345780008080220300732880fc08001eb07291081560a21c4028e7c63a8002a08a609100008c801808172e5000fec801003492c012c08003974994f48026080003d119c0082fe08100a5003edc809c0809b8d000c6c803c0808f83002814806608018b301aef880060800aab002d24801e07bb40002c080ca25000148805224a0d40036543a380014,
  0x800eb1003eb08006080017f00f49c80962a4d38000c080a7c9004e40801c0800e5703e7d88020054908009c4bd09000600621700042081cfdb00107c80ac080010736e5a4811412264c000e04fe50001c241f08000c92f160002008003cb0121a080060720c4000c04325c00060801369066d30801e08270c00240816a6b0007648030395624009408001e700f56480321c3b800012a4ed9c009c689c5402d408f0dc03e46ee92c0014095fd400180802ba90033d480c03e894c003417339400741b9ecc002e0800347036bd0801a080018501cdcc802ad7c488000a1c0a6400260803f0d02da7880660800f6b002354802e1286a000420fb094001a080085d04fad8808208004ff0d1394800225d360005a19474400be034830000808036230006e080360800ad9015ee480d208004c70129b08006,
  0x17dbc0001012ac20000608002770800281009e4d00120804fb702a1b08030080019908003d1019231004403b7c80070080050b0109c88002080028d0130e4800c7fc8a4012a4b42a80050ac2b4801a208000110ef48483a208001a3320cd0809645f6b4006e70d168001695bd4c003203ff8800a0080271900ad8880740802a130008b0811406bf3800364844ec00880baa44003c080b5af000c0c803246b850007c080016f0f3528801e06efac008408008c306732c803208003a9009dd0800c040e5800300cae68003c0800a49097cc08034080040f066318809e08c17c000c2cede40046161298008a080004708a80482668e5028007c080728f002460800608085a500045c84320801de102fd30816208153490007ec8032160ca8001c0800ce50ff2d0803608000a702a6248038080919d002fe4800a02d960000cb003e800501684b8000c,
  0x15e02000720cbb3e10000048414089e9230000ec80a0080089f00423c802402d144005c08001d3108ed480900a5194003a08005150fa80080263b1974002808204670001a4800c83d99c008408004190f2a9c804e080501d00112880320803067059314801c063114005008016250041b4800a08205330002588012080044301248c809c08308c300006c807e080001308000c11356010032080033d021d048052080023900748880241aecb0005a027cb4004a08005ab332af880580809a9d0062e8802a0801f4b0e6a548044080154901ccdc805e2a7320001e0892557000054801413eed400f6064370001c03c558005011c228075c1468c0000a0a989c0014bc21ec001c0801d710007bc801208003fd0076688042080f72d00276c80383dd25400d2083e03300005080280800287458940801408016e1003a488022080275300d4ac809605356800cc080064d308850804a08026c3029d8c801e,
  0x38fc002a0080009d0800107050f0101260801b2f08debc80a627ca68005c0801025006d908016080074f811efc801e08018d9003f7880560800347004e5c800a0c64f800840800095248280810e09770d3000024803204c60000d823ce7000341918380012080036d092f9480240801c8d00e49c808a0801741011178803c0800089799470805008010f300e0f08010080006b028d108038080788b0007c080100800fb30c3d2080669d947c00aa0800cbb40958080840801c19000958814808005e729d108808c086dcdf0000d080300804de100875084f604761c000208012c107e380803a08005db4e4d6480081acccc001608038cf00753080145451c80018088933500014882f26805bc000e080417700ab88801088c578001a4a8d6c00104b9c54000e0801367099f288022c74f4c001e0800251045318802c2bf6d00052080004f0446f4807e080101f0020d0809022da90006808004250080808150,
  0x8002c5028c08839808040f701d30880540807d0003c0860215000058803a075024005a0800067030690802408000e536a87880380806b75000e688018cb285800c40811695000180802c08013f32a3878800a027f840006095a799000018805008135590005488024080016700dca080340805245020a4881a00802ae3038a38801670c77c0002080122b001fe88066588a640046080146b0550b08018d86840001a02020c00763ce8200044080006d0346e8802a080055d0070c4800c01f4840094080025900638482a6080c019000ca8817a08004c701c224831803f53400620801c8b068b90800a0f16d4002c129574000a0800f4302a930809c9df518000e0283cc006c07f90400040e256c006e08010850595c0801801b9d000340800ed1001ab880180801543006048804e0803fad0007ec803e0ff3e00012080022351118c80b23cba1800860808b090013e48306,
  0x46ddfc0038080733d0002e4808a061370003c0801c4501787880220801b410066fc8014083a661000044803c08000c52fff2c80820802af10549f0801423eb58009c080003504519082fe0257dc002408016090022ec800c3f1dac0032080fca70001708016d098840062471920004c023178001e0801091001d94803e08011150019f08070080c56f003450809803478002e808002e7013b1080a21681cc0052066b880078080039700cd98802401a790003e08003c7036754801e0922e80082211bb4004a0572c0001e86ebbc002e7ff788000c08cf395000030802430dc68009203f484002408017c900ed1c80160a50900008080275303926080288207d0007810b8a00030019b000020080dea70049c0800a9ab0b4003608000e3052d408074080016f7834a8803a080018d080061700b635003208018d7010280817e21861c010e,
  0x64d824001e0f32e0004c67cd2800140b6fe00072267764003408e5a4b00003c800802a6ec001e0fce4800060801f7b05e83480180806ff1000bb480280830db50007a4810e0e6a6000202883e0002a08008e909ae0480a8abeb0400c00801c3d002174802a08034c9000d28801008002b3109848c01e08000e50cab0c80148a451c0028082e3d9000384803c05a5640294d2738c013ea1e2180048268ab80002d0d68c002821c9b4001208020ff017070802c080247d040318804209da1df000014802a0800359032e00800a08683a100002480140800cc7001534811a0800199014a708024024fb8000c523df0001e0836d5b0005cc803a2956800302022ccc003608002a50a1a10803002213000b40af2de300000880700800713007f6880260801f49006b14800a08f043f000018804e04ecb4002c0800e8f011edc804c050dfc0054,
  0x8000e3013d2880300ba19801200800527aab338800808063eb001778803433b2b0008a08043e701a64c801e08005fb00eac0800c907068006217603c00280b7a14000e081d3b900150880060871b40006138fe0000a082e1bf00006c801ab2f8b8001c080c9df000a20807808006d37a5c508078081b21700018080787108b00002080711500049c80340800ffb02d33c803208092410025c080a6086ebe1000024801a08016f9005a408046080007f080011904890d00720299d000240804e4f03caf8802408014e700744080660801ebb00156c811a080002909bac082d0079020007e0871b610000b4849e3ed13800d40304c000580a7f700002108bcc00100800593947b2c8020081d8a9001b8c801008004814c80fc800e062270003c08002dd0178d8804808027c5072dd8803a08041ef012abc804e08000c70237a88014085c537000050800a083069d00099c800e08005db78fd00802466f8c8004e,
  0x67b8400240800089080017f0280d5000e7d71d0004c080028309c4988050080bab500024881142e7590002e0c033c004a0800047051260806c137498003408006f11111208006087f3c0050b55af400760807a4b0025c88096082160500006c80a4081a1f1000394819608010fd14a0488056080eacb002c14807e1800005a6550080f0080025f01b76080160603b400840801c450ec184826a239928008c0800089050c00815a080090515ac4481e60800061080022d090781001408001eb00aee8801808076210012c88016285ec40014080167509950c802808006fb01584c802c0806dcf0016cc802802c4240032029ea8007e0ebb04002a08002e31d2d18804609759c000208030b9004138801808071cb000e18802e08bd6400420bd94800966631a400c24e5bb801f80806b570011c8862402daa0003c08007d3008408800a023c9400020800455004c3080281620c0000c,
  0xaf9448002a042a6c0046072078001408002b301b1308028080020b081360800c0802e2d000dc8809006085800e0128998002408ba97100002080520802f810042cc80080834c930004dc8018080035b6c067c802a080044f09ee8880220800595008724800c1185b4001808008e91e8ae4800608002f5006bd0807808001a5029d608090080050b049440830808321c5000050812a0901ecf00005482340803dab01535481a00beebc004cce217c006c0800815006b6481320800ab501c620801e08004d50059dc800e080177b024b38801e0b8322b0000048048406f54002e20a120002c3d1bb8001c0801fbb004d1080020800449004ab480280d6c44001a080148d17b358801c08050830206d0800e2fadc4002408066e3001c3c804008010f10e96f480d4080050300851c80f012806c01deb3d5b8008409d0e0004a080069d0548a480660800e35022d80836a0800ef94dbadc8062086ca2b000088800a,
  0x800e1d19ce90805a080021d8895b4806634c5300056080049d004004802808005ab1ffd6480480800061032fdc80c20800d3d019c4081da63e2e4027c080ee630004e4806a2bfd40001e0598bc001208002e7137ca0802a0d749c002a082ee850001088012080823100099c802001a924004c36f594001801e144001e080018d080032900c091000c080146f036708801e02c634000608007db01f1d08048080044f04296080780800949003c9080960329dc01c40801d21007f0c80a6356010005c1ddcb80012080014b08002e3032f8d002a0c48400096c9eb24001008018d9128ba4801a04bc4000100800133017ca0803e01b68c0052048f00006c0804fff000498800c07b030000e88c94c00fc8bd1ac00a0081a53f00012c8086023390004e080376100298c8132080f04f0003d0819e8fb69c0048035ce400b8081bd9300020481a008007cf006d6c807e,
  0x8001c902c604803208002cf028808804c0805a2f0080d080360800e5700246c80120808483003de08008080062f005510806608874990000dc815c5967ec025c08557870002ac804e0ec478002a2ef92c00300801dc501926c80a20800167010d40807a01e8bc0040080c6f1004f1480b608000e50800329081561003008000ad071b008054080c3490007e880e416175000125238740022275e38030e67aef4000a080021d5812c8801802c598002c080013d08002c500b39100700800b3f01c650804a03589c002a0be89800ac08005bf028590805a082db3500087c804e110d00013808001c102c4f082d20381740024100001d47809c8030037c0c0010080186701017c805a1b6db0001e080d86700024c801e0800223080031300cb29002c12a76000540ad9077000008803a01b42c006e58658801c2080025703a28c810803adec000a080035541b500806208001f702d11c801e455c000058,
  0x805ad302b6b0805008009a3007fd0839c3512f801f00800f59021318806c05b620000608020fb00c2dc803005d1d4005a08070bb002340800c2e4c28001e081737d00009c805a01e228000e26a59c002e0800259010bc0801a6b00440156402e2000c432659800380bca280022080052903fc0c801e080005308000a30998290024081fbd3000120803808001250e1eb0801c1614180020052558006601abc404fe0801979001450800a080042d029f048012039798001808000b504e6188012acca4c008c1e72740030ca29c4009064109c0102081aa07001478804608012fd005604802a257fe8001a08811df00012480c4080d015000174801a34ba48014e08007ed235224801e8bb4e0001208009f50016ec801a081689d0000f88028181368000c08003770b6ee080960800c9103d11c801208683f90001508048022b00000c0809941004788801e,
  0x1e00c004808003b9089d3c800e0807e91007370802808008bd1173c0801401b518009008231d3000418800609421c000a08020890065e8801a080061700260c8066080090500cf28807e33b164000a080002b07fb18807a0819661000154801648fc18003e035fcc004e254ab00070b21af0001a0800e8f001f0480280b40b4002c08024290c4a0c809ad7fee000b6c17ec40052021d50004808001df8af30080060800ac10257c480140800cbb005dd4805419b24403c00518cc006a66a530019a0ec0a401f2080334100cea8800a1aeb0c009208001eb007e80806a080eb63000a8c80540c00b4000608613b50001688002080023928a83c806c0800dc701f2d48070082e769000084800802013400161ea800008a08004ff009114802c0818ad900010c800408001df22058480200801f1b00088480b208005c9004f98800c03f9300098086ec330000208058,
  0x80188f0037bc801a493fd800240801d71003520804608004a902ad14807805f33400bc0803db500400c801608000e5080011b03f4810018080079f32cbb08054081fc4f0000d88024080004f0800095165661001e080027701911c80060802f75001ab8804808002ef4bb89880260800bcb0049fc801e0800a755ea6008016080ef6b00045c803e0800e3b051128801c8e4a60003816c4b000a2080009708000e37e4ec50066080110b005ce080660800ddb481f9480b2106e3001e0b0b4d0024602c85c003002d3cc00500804c2d002a64802e0e26380084080161b13b3c081d603751401ea080c4550029408096080157f0023dc80320796d0001208052c30319f480068760800028081ee230016b0800e023c140018080037708003d10052cd001008006f108844c801e0397f8003208006a100a454800608001b7079a988006767a8c00181602f4014808000e5089e8c84fe0801d7d0bb350804a30068c0018339ed40028,
  0xa30ec028e08011470079f8800808b26af0000288030090e78003c218830005a08039eb00050c8046b5aaf0002001b8f0000a08047890058d480780af08c00200b945c005208005e7002c58801a0800f070916f4800a0800ddb00fb408030084bdc700012080024432ac00180800ab50e8e14803c080034706b804803a08020a10006c0808a0801b0503bed482ee080007108000ad17787101e8aa210003de0328c4000c68151400280800db70734c48026081c4410000b0804c0802635000eb88026080076120defc800a21e478001e0800373099d1480441c59bc003a08002dd0159608072080649300b184800c085c2b700006c801208000590849c080500800e2f0446e0801e0dee9c001e089c5e3000068801e13751c003a03f4f800323b1c940180027a04020401c73c03cc08015b5095bc4819297e13000220b9a0c0036080116f0158a0803c080024b0170288006,
  0x80038b007f68809e08000a3018b8c8174043a3c006a1e5a30002c0ab1e1f00000880300803f590008488004138e7000801e8d70004e08013070016e481ec082106d000524816e04a500026408013ff021fe8809004047800280800397034c988036082f155000144803c7ff02c0018166284001e0800425007188808c85bc2000d0080018508002e30099c100140801337002be88028d021680080d10f78004c09b8b000960800d3d006da480600800d7915ed0c803e5b21a800be0933361000024807a09b998001c082ca670002a080ec0885f800600805aa90035f8804601f52400301e95f400388f8e34040608146b70004e081e608022b700093c802408105230001a4802c080051100db1c8010080121d03618c805a6dede000020801d87000eb48070080009708006ad01c7f5002419c7c400960800e7505d7c88020249c28000c080489b02291080061a10bc0058,
  0x800ef907d998800a080172700f15c80260800185d627e88004080015d9dd8808032080008917cc14800a19a658001e0800ce30701c4803007d31c000201e8d80154532ec000060802db300198c800c0800a310b655c8002127e08001828224800e83b74c800260a7ca4002e0852dbd0000308062081b6cb000a8480062a1ae000820a5f9df00000c802406b3ac003c08006f1077214802c0802b4b00249480a6080156b001ae8835a08000ad01d8ec812008a6240444050394001407a6a4004e01a6a80012043e6400160811f390033188026080119b0039d480342a2c04002002224400282d3c24000609bf4390000188032081eb150001b4801e67ff180034080006108000bf0959710008080ffd90025c0807e3bf9cc00306228ec003a0809a25000c30800caf603800127916ac0068080085308518c807e080ff850026988054d0fe40001c,
  0x8be7c000a0800059060a9880a8083b0d5000588806616f01400900806785001614803e08033b9002e40803c0960645000028807808015d72aad7880b80335e8003204e22c0040080832d00026481b817f82402d4080093500186c800c0800e9500a434802c3b348c00ba1215c800100844f7100043880200ea9c8005208009551af8bc806c609c8400200815c2300032c8022063e58005c08060ad01e37080b20800a8b003e4c80e60800cb3012dc0811410cbe8001012cd98001813dd180006080010f043ddc804a0803c17012f28801208093dd0002fc805803ea6c00a40a2aac0004082692f0002f480483388bc003273447000541c55d801140800277080066500b2c104ae08013f904bb1c801e0de078000c08016eb002df080a4778b38004e3ea2e400060a50e00072122ad40028dc2984014608007450312a0804608194e30000fc8176,
  0x8000ad039d08809622b5940006082e11d000270801a25804c00360854a2100007080d20802273000e8c800408008590083348116080a6e700a89881081df368051a08006cd0eccac80da40840000604b2a40001803eed0003606f3bc0046797b980006813ec4001808028030014f480420800ed10057d880a20d5e94001408cf3c001ea0b4f0005e08002690f405c8006080033b7a1e58804a4bbf8c000603aa4800120804e8b000a6c800402dd740050686374002e080004303a9e0800603ec34005008021af002a14802879a9ac00c8080279b0265b480a0080010d889cd4814a0801dc500ccc080c608004c729b8e48134080033d08005e700b89d0028628f2c002c08197770000ac8036082f6830001888070080075510cdb88356094b44d00001c801208023c9002f4880a60c6294002408004fd1394f48074aba07c0064080092f00201c80500812f8f000c4480cc,
  0x2d1d100186077e5c02964cd7c80238080f6eb0003488018083c4030000d88030080013902f0288008055c58001c08028bd0008d080060802d1f01ed748024080c15b000bf480800a7bcc002a080020b416ba8802a0803c0d03535c8028115ac40002081a85d0003a0802e082291300030c804e724cf800484f34b8000e0e1ae40004ade14c003808031430006dc8132080042701c2a080ac11f178001a028d74002a0800443003e80807c0322980054080007f1f48e081a0479660038a0800fa30019dc80180cebdc000a4bc52800cc1067700050228130004008007736d125081022e2534004402753c001804f4e40076084cd9b000078804e08007ed00393c802a08000fb11e608806c08001cd13b720803e1b06340022614b20006e6b7554001cafca4c008a08000c103bad8802a962244001a0800a210045d08004,
  0x93258900001880f0096b28004e08138b30010a480ae08007f705fdf080ea08001150cfe348050080022301c25c800601a530001e23bb340072cdfed0009a080016102c79c80200861b77000274807609da10006008285a7000bd08084073cf8001208010b1004bfc800208008f90044c0804808000a7072610809c0804819011c088024080017b009d7080be151a7c0068070f3c008e08007cdd86288818ec2e74404143efcfc008a080125f2c0dd0803a601464002c1885240046080598900a218803008655d300025880500801807005578813ed80adc00040801da501c0448096ae9528001a08927c004608a07ab000018800e240a0c002e080366100c39080420801b6b02dc54804e0801e07068d9080420f41ac001e01dfd0001a959aa4002e080003b08001df0459c1009604d9f40030028b3c00b0080058f059b5480767f49b8012e33dd24002e,
  0x8004b1003af48006081d75f00026080b40800d55003898836a7a18c400200d7144002801df9400f6080510d0325c8814c35f9f0001608052e50013bc8030080d58b00144c80aa09c6265000010804608133c30000e4806e0924580070080089f021b28806c080011501d37080da0800ac10c36f4800a2d91c8002c0db59000640800f6b080988804408003fb0800529005b61008a01e424003c8f2d5c0228080013d098474820a082b4570001d0809c08002f5022088808e08003a902d51c82360e11300004082d9670005b880420887f110001448056436738001c0804ed700444080020809b9500555480640d1e8c0126080366b004758800c08000a7073230800808152bf00340080400805585000d80809ca786080032092d5f100001c80469ee998001e0800727b758d480a2080566b003c78807808027ef03a36880180800449074c588060080085301d3588014080033500b3b0808e07ae44005a08002650abc00803c,
  0x21a188005a0801615008cdc806c08000ad0d5ce4806608019a91130a08066080819d0020c4805c08012b90418cc80100801381173bbc81f4a3f0ac00ae08651800a67016c4001811379c003608006f701395080662a68040234080187d02d264803624a29000320b946b50000048046080013d275a00803e0804bb50003ac8018520ec4001208019ab017d70801008012b3005a30803202932c007235beb8001c04b0f0002c080307d00a4f880c69c046c006a089fedd00001883cc051cc0002c0a190800823949ec005008013d500ecd4802e080078b0020588048080dd230009488056084868b00036480ba08014b1001c18806a08003b901d22c813808002e707f17c8026083d6e500066880300801237000d1880700453a800081bf7b8000c2461c0009a664b9c00120802fab00e658808c04b1d0003408072d90007c880061b12b4007a08004bd003308801e,
  0x218fc00d8233264000c0221e4003a08013d50030488048081eabb000a38808a077ed4001e361ed8002a080321501698c816a080637d0163908396080e423000df4819c08d97710000248042086d78d0000788032080c27d0026fc80160800f070553088006205e0c000e080100f0ac43080120801a2d001e8c801cd6cd1c00740802875024394807608007bb00bc40803c08018fd2391d8806622e68400140ea46c0060080003b080038f1c208d000a08009ad003480805408011ef11b60880260809ef90009ac80dcb7eab400a8a8e09400143d758401980809ba70013948480415fdc0028080139d304e54803208005b3002a58801e08000c112f55c807c080267b01dd24801231cda00002306a84001ccce40c002a4d0790001808012530037e080d2081d8eb00014480922603d8011e082893f00021c800228b7b8005a080ac57004144800a080007f02ddb080480cb4000024,
  0x1b44405c40800653004ecc8018080060d0044dc80020820665001030801e08302030009ac804e082987500056880241d6c90000608349930007348006080031304edb8802a4c7104003c51305c0052223d580042080011509c5f480181341fc00083a5a24000c080a24d00764c804208004e1485be88004c594c00032128b3c00d21d948800120e9d64000671ec48002e03ba6c006c080043f0a4ae481880764ec0058085cd401a001ce7c000c0876c8b00017c801c081e199000144803870ac3c01260801a6900b3a8802a0803235000d3482280809b7700d8dc81e6050a98000a0800f290d6fd481083c31bc001e02263800120e766c003201bc10003a02becc00660801aad000e10806e86f45c0052113c700012080015d6b484c8026032740006a373dc400060800139080082300b9a1006c08001d3046158801a,
  0x135100002249bb4c00360360f0000e080018d16330481143255d4021c30c82c002a080010fb3d580803408002e7644a788080084084d0001b88004a86ed000060800269136f8c804e052f38001875ef88006e4b5b3c00b2080127d08f958801808002830800313015f7900380e8af80018279788003c0817861000130800408061c9000768800e080044906c06480940825ae3000b0480b60d4188010c0800c31001860866c080079d06a81880121ec4d400960325680080c8bdd8001c08000c702568080060a7149b00000c800602e9c8008004b7b800340800065080014b13380100020816e2b00236c800c0802905068f8c80061764e80034c89af0001423f54800840801871010ac080c608007cd007da48010089b84b0000fc801a08096d3001ca08040080030102f0a0801a08071630035cc804208067030084588030ce64e80082080007f08002dd06603d015603fe580246,
  0x62b8400094080107310b798809808348ef0003c880765b7544006c08015d70021fc80a2080025105c5e0825a08004270057d4800608010f1000e608040c778200122be577c02c2080629b017d1880e016bc980010080050b88957880140800329007d50804069eeb000a80800095545a008008080b6b1007670805819164000505e2e60004808007d3262ff080220808a6d001074808612ea40007c029bc80048030af80060cd95d80020276748001eb5b934003408009433571d480360e1dc8006e0800167080064700b54d009c6da6840136080006b080025f09190941d0080155f0016e8807008c2f800181138c8001a9b440c001e08018f5003958807808131ed0000c880a0080007f40e9a8805a080009d0dc62c84a0093e1f7000034801e080018500ce4880120800e9b00137c808eb20308001208002bd00a04480080800e4b004dbc8034080045d0071dc801e08125030042308008,
  0x634e540024039b7c0006080029508002c503786100540809025001b4880b018dce800be07ded400a42a8f9c0084226244019008000530fb52c80de0800f2903d05081f204725c006e028870001808031270016c0807e08037f30613dc828e08000c7080026b014be90088080059f0054d8807a08010af0339bc802e3c6a980006080008308000ad0251dd00720803b1102269880140816249001010802a099124000a98dd980002080273700bd7c801e0a2ef800707162c80062075dc4002e1279080090080313909c4f880060806737009ffc81100803e87000ba48054024124006a0d1c4001881e443001d2080e3690025d4829a0db0a8002608b17eb00001c803c226c6400c643fb98009a08002d716be4c802477b884008a08020e70010c88014040c30012c096478000a858bc400240803ba5003e04802c63061c00366fc058000c,
  0x388ecc000e0a124000c4050508005435ff10002a1a1c0c003c1d2344021208018ad02096082ac392278000407efc000920806947000ae4801608006f12ac8d080200dd7d00052465a2c0044080006504b6bc8028030f9c0044081f2b50006f4800a08035710052f8804e08004810a955480363b17b00038080f421001ba08010080089b33f780801a407144003008009f70142f48028080142102bd64802408115a9003f9c817a08018b900792081a6141a240162080648d000d308124080009d08005ab017fe902d80800ce506da9881080802185003ba8807008ce07100001880440811c5d00056080100800a4901ecc0800e07dbc4004e4553a8000a5a0a140048694a64003e279088000a0d81ec000626ee180030080085f0046f880320c474570000048082139800001a0806e7b0014e4802805e53c00362a6bd0000675e21400a8,
  0x525640106810cc0013e080024100696c82d202f020004208001011c226c80462ecc50008a084f8e50000fc802a0237a80014043580000a90e55c000810907c00060803e050003d080102101b0000c0801a110065e8801a080013300e78c80600804c99000cd48036079f8800060812d550000d4804e2255f00150028b50026208056830006fc800608050ef010020802c70bc6801ec0680b0042608003013b1ed4801608190670004f88006080321d020364803e0818efb0003d08046080b8b700419480061d8d880006160d1c001808a45c0036080028707a6d0805608018a7035e7c806608008cb003d18800a0800125080035502cc05008a08002d77296f0805a08343790002648018080224b00ed548002483f88003008000fb08004ff01a0a9002a0bb2a4009608712fd000068802e08026f50010a480360800071076800802408090370045d8800c082bd1b000a2081100801a9300b0808112,
  0x8007ed14b5b480bc080194500d7ec800a08e0c800748fe28000a00426c004080eea700044a54d1800100dfa280014080cf3b006460804608009c700741c805a08000c1a5d9e080260806d2b0101fc8012080110b0af7308034080d535001c08800c0802ce3001cb0802c0801cb50038f8800c9031c0003a10f1ac0020080112d08258c807804e37c004834a7bc0034073d7c000e0829d2300006880040800c6d0033008008080230b1114d080de080159100b90c803a080055102904081e202615c027c54278c006a08014e32e82d0815e0c71f1900000480602a8a640016081cf4b0001c880aa048434002a08058c7026560805e05f01c0006080074502470880087645e8001c3a04d00026080e8a50024bc8016080008b3b26f880626824ec003408021f5001d4c80900803d43002afc801a0802e85006f68801c087f0d9000060800c080146f0091c8806c0800bfb00297081b2,
  0x80002f080007f0635d90004080204d0256e0801a080700f0003d480760800025080043f07ec0102c60803c11024fc4817809c354001808085f90001bc8032030b900006084b88f0003bc807e04c79800760800ec30e4984800e08033cb026ce0803a0b1abc001408006f100490c80be082b925000078805c12c9d000a0678e70016808039cd002a0081683d98f000207f4dd000427248f400660467e000520816dc5000684809007c2fc00200804faf00a4ec84d8080032b00a26c803e080121f4973f080b20800049080005308a0fd00260801ec70943c080463335f4001408000bf510044800608009fd412f00803a082afaf000144800205fa9800a6421c74001e080009708001190fff01000233c58c00480411bc0024117e84011a4c32d0002808053f302946080081b751000841a9d38001c08263030000f08002080df4b003fc4801e2ed1b0001e031e74003408026830038c4803c,
  0x80343703af408036080cde700448c804e0800209020c3880044a80b0003805f8c000821706c400720b3688001a08004ff00ae748036083d579000128807868c0d8005a04c4240082d7c970036ec402ec00120361f000b209698cd00000c80560800d21054e00802e082e34900021c81ec2167740242080032b220498800a08391d500021c803208014b11f6b708030080064102fc90800a315abc00900808353000b1c803008001190289ec804e04ee40008c08015650037d8808402882000361bedac00221df130000e080b8f90002ec804859a97c00720965e0003c08104ad0001588360083db5f0000f88034080397d001ec0800e08036050008e48024a9915c005e02e3e0002a080b1f500030c801807e3cc008a0800da31379888020874ac8008a01975400a60801a7d1a3e08801808000e50568f8803202ca64035e0217680038,
  0x940c0006c08009070745588006080058f0a352c8012b54ee8003c49c0c00052d38b34007408119a70007e481904b5ba401880210f4001208000ad35bf60801c04a478001a08011274d2364805a081ba4b0002c0804608060230022d4802608000a3080029501cce900101e6be800507b0338007e1cb58c014a0803491008c9880240800067080010103a611000a080008b13d814801e08006fb269d00804808000611a0f7080980800fd90012408064041aa8003808017630039f8806c083401b0000d0810008015c51459508036080b43d001df4802038bf1c0016080d745000af8802608079ab0092a48004447f9c005a080085300c1b080c6208d1c049e084425b0002888102080121d01874480e408000c15cb8cc800e08011c50012a0801808003b300b330800c03333800840801db7014990800a0809d2d0001bc80c60a00500018d5fa80002c080299b031378802808001d301c428802c3848800060,
  0x20650001e080f4bd002bf480360800cbb084d4880060800fa30038b480361f6390003a0d4db40008080013908002410113a5001e0800ad9001af080480c9860005a080022d00d084803c172b04004e0801ebb016c788048080f241000f2880120823c510000a48084087400f0001cc813e0993e610000208064080107b00c04880d408e605300005083fc0801ca51a03d88022047a3c00360800c9d04f93880480800bf50339788020080c2a7009d88801c08002f9cee8c0804a01df2c00460800059080035b08af6101aa05940c013e544950002c08075bb0006e88016080022302d7a4805a0648a8006c219240003808003a112065080d20803ebf003c7c8096080010f8632008004043f68000c0416a0001a0fb2ac0004080009702ef14800e0801993038c7880361184d4001c28da0c00620825949000e208066019b040028080205101b2c48404a586b4002a0ed788007602c094003e,
  0x44b57c001e080020b0a8a18807c546db0000208010af001f048034080009d03be7480380a779400880915240030083466f00018c801a5637700046080199703dfec8002081b00009008009eb2a17e0805a05a14c009c08006d9008944815c08a53c01901b71f4011c08002cf435f5c83d68fdcd800140823e210011b080240803095000a788028036a3800680804417017ee8806408001a308003fd00966100420802a0103465c80129a96c8007e39cbf400060804e2b000c308068a9a0e000b20800337080064900627d00b408007c900390c802608132af001e288034056520001a0819f7b000bb4803617924000c40800ab501e948834e0800b8d01a94c80081247bc005808000e902f2748062081d5ff000808803c08097870066e0809a080f755003144816851627c0246081ee4d000c908018042de000201a16200016080160f000f9c803011cc7c004a08000138053008018,
  0x800b5d045060803e080124100454480160801d89001bd88054c68eb0000e08108c00ac08000bf08001193b53ed001e5fa4200024d8b238003c0800b511cc32080680800abd41cef082ec19d2f801320e0fac00c80801a2d003f8c801012d2e40036080092b14f628802c121a20000a96dd3400c6103380006e0801efd0022c4801201bb800036065c44000612ffc80088120b28003808046cf03c758800412cd800018030d500036080002908000e9b6931d0102080048b00852084082f9f7000123e100c006e080022301b2b0801e031894004008000a708001d30655450014080050b0a98048036080060d005a80800a7304f4000208083b90092188018025fd800640800d694e681080a870dd6002a008001671a86e0812601b8ac002c080075700db94804e08016cf0cfb208004080191b01201880127fe09c000208034f101a330805ad622bc003c,
  0x819cdb0004c48016080065571ac488008080406701dd0880ae072554006a05566800080801127000ce8801008011630037f8804e3cc744001e487c50052a0807d8d000cd4838e080d0bd001320800e6997840016158f88000c08000e91ad18080a8b667f0006205c7340082080006108000b30a0009003c01ee7000480f6720000804b7f000109ce2500026bb6c24000c0800d8100bffc803c29de6c0010082aec3000b048032d30bd0005aa925a4001e08abcbf0000a08064080042d18751881020800529095f1c80600802a250030cc819a080a6ff00292080ae0801a030055e4802e08006cd16eb28835608109f700031c80c008003cb07d17c81b60803b9f0478d0807201f94c0006080c96b003ce080c033c3e0003a080f6610026f4801803d7c4001469767c0030047dc4005e6cb1d80054080011b080025f00e4f100780800b1102b26080481e9c900078,
  0x71594010ecfcd10001608000c118171c80800587cc000a187110011a080fc0100120c800e0841e9d0001c080902241200006083c9a700004c801c7f5354003208031990217e8802808021f50008b8801a080010d08002650a7c2d001008019ed00b2a4804a080125f1a69c080528b509c005004f31c0048234a6c003c08006f10a46bc80060800d3f003da880060800209059aa4801e0800bdd154f60800a08441c5000354801e086351b000030804408007c900c118807e08052810004fc805408160570000f48336086ab8010208011590044448052085385b00027081ee080018d080031d0544f5009648a0b800420807b4f012c348046080011908002cf010129007e0801e17002ea48014082beef000064801643c60800600812acd0002e8806608002f9080061700c9cd00180371c4008c120004006a08005c91df880800802b3d000ac08056ad007a58800c7f6500002a080094f056eec80304aa4ec00300856e610002948014,
  0x80ef2f002da0801c0806e8002a0801d530008ac80320805747005d70802a08005db109bac8028080cfcd0016ec80bab9b4e800384772380006080051b003034802208043b5009fa8806208014e700622c80300802c170229ac80160801bf708f238806005bd2800ec0821a9100007080580800fd30600008350080094308c320826a112b040126070c40002e0800ad9bea8a480060805a01015258803808301910000c8801e0c506c00460800095080025f1c61a100363a8c9c004208005db033bd080da028454014e6de4e0003202e2bc00060805fbd013c30803c080063d002ca8800a3ba654000c484d4c00180806fbf000414804a074ca8001808149050027088186088f19b000094807608006a103f66080184aadb0000629b31400620e9fe000160809eb3000bf480ae025d58047408005770d2b1080320802329027b0c801e4770d0003002aa700016323844002c,
  0xab67140050080fc590028f480064f1018000608172070000f4804c50643c005008361b70002e4808208013d906c75081ee03ef8c01d408136bd0000bc802e081b1b7000090807e080023b18213c80a40800fef003254828608073810056a0810a080b3030002bc80180806c970116b4802e0800af3001a40800e08016bd008ddc8006089b359000028800c047b00001c0805341008b38803692360400080800f7f002bf480640235bc004e0802303022c68801408006f1008d40808a0802c39001904806a0800bc3015a388054037e900018080011b3e8200800655a5740018a15e0c0032081568b00152080e408006837c38c88214080019102163085de1a4dcc00220da5b0000e08046d501d584804c080008308001eb21faa500380801d690016c4800a388878001417f0300022091554000e08013df000d10801208055e700215c805808000bf66a9bc801a080090501cc48800a080595d0057b4801266e7f00008,
  0x800fad00a74c80140800443097664805e0a411800a208021590444e48090042ef4001e080002f1763b880140944b0003a0800db7455064806008068bd00f20480c008006ad1000a4833c080855100027c814408059bd014bd480240a463401dc08042730062748010110db4002008029830caec4806c3fe24c00481126e400160801229007ed8802c08224830000b0807c0677e8007e080026904805480380d82cc0012020408003408013450b85008008080f0a900013080060aefa4004808001e70afe7480540800bb902ae0c80c40feb8c0020080e43b002f0c80e2080022306942081c8033cf00438156ba00018080048b0055b0806608000290800133ba75fd0066315bb8001a039f5c006608006a31512388016a369a400061ccce00038145d9000240769a8001e61e34c006601fa200012c77eb4003008010851291cc80f60744700076,
  0xa14fc0090080359b00195c80500802e1f09aabc800653caf80028080020b1377a88042080011b01d4fc80986308a400be080199301e2e8800224d0f4008a25a1a0001e0800fa301d2b4800c1d091400364f62a002e008004694cbba0801a53753c0166080011b17d8a0802a0dac64004a0a6f2800b408008cb003c1080300cd430008808052e50085e080680810b5500049080062d590c008419864c000a080064d0b0928803c08027950091508008080bc3b0008e080b43e025800ca01aacc00500823bb700114480229e2e00001e109af4003c075714012008019331552bc806c08000612de7cc83d408016d302213c813e09620230000108084080008b4be0d880ea03075400060800a3900f118801808018d70041d8800608002e7066b848028100284007204720800780383b800300804be90279d88012080d9a9000564802603afa8002e,
  0x7d08400dc02fc6402aeb34da8005e091f23900002480020800d870ae9c880a0062628003c6e88300092337d2c00be525d5000029813ac004282a6f8006a0b0b5c00bc080109103566c813208038d5019dc880180800c950037a8800a080090751f51c800c08002e3023e8c80447be02c0058082d08f000564804e08004c1093438805c037370003a08010e70011dc81560df6b000120a631400b00800b5d00ea4484d2063d9800aa5a30f40004080213501686c80141375fc004ea6583800460803023008c64800c0666b400741f9ae4013801fd7400300235e4002e7920f0007808045af04eea08060083acfd0005a080200801a2d015f20803c0800ed50030888034044c400108030a5000de080040752397480628dbed000400812547003e70802ad09104010a023ac8028c0813d330016508156,
  0x8007db002cb8804208ae64000605815800300801ebb0024a8811a1a2374001a080015d080038b0231e1020808000b302f2b080c80804723001f40801c0795a8000c0801a5113dfd0809e081a25b0006ec8024041f24001c0800b29004a7c801a030800000408003c7793cc8803804e4780004080220f065580800884071000220b82b4000e08143cb0022308096086f0c00e230b5e0000e080032906e254805e18b6e8003e0800a850d4da48180080096b13915c855e08012790130f08096080040700f28c803423901c00ba0425b800e637c06c001e600000288ed8ec01c0820e33001368806e03ab940016080060d0030c0802608010af020e84803408565d300003c806608001cd0768c08012081aa370000b480120540a8006006f6180054080079f002d90802a08000e908003d700f30d000c08d515500006c80200800af104c564814808139c9000f0c80200807859004f0c80a00800125034d3481ac,
  0x24d04007e0801bef00ac408004080032921fa68803672834c0024080302900c0548006081447300388880141412b000060800c9d006964800a08014cb02c1f080720f2ff400d808039cd002ea480840801843001ca4823c3f775c008220f56804500800053080010f15f559007808024670013c88006080051700b5d4800808307450006c4805a39641800280800b8900c4f8801e0862ee50000cc8002080103d0175d8801c0c1ad000300800cb903129080da080e92d000b448018080abd700038c801208000ad025cd8802a110d440006072368000c08002e76621508048080300100b780801622e09c005a2ce4a000e008004190148a082b208023f9021d9c811a08f87710000288030089794500006880182bb938000a156b040002038ce0005801af10002a0805a6700258c806e080003d35a440810e0890311000034830c080040f043a0c80040800bfb0018cc80de080094f092b08800c08007c9038af0803c,
  0x8fc4e4000608008410949f8800e0807e2900073480580800773004d64803e0805701000350800608016550010cc801c0804f2501410c8002080074b1e9f88802a6db28400580802867003444800e08095890001e8801c08005650b00108006b7efdc000c0801c550032dc80e0080beb7000bb48184036d2c00305d582c051219ef2000ac0336a8001850ffe800122a305400444b4ccc00460800f950113a0801e096b7c003c08109b7001734800ea41c1000221bfad400e0629d4c0006278fc0004808023ef1141d0802a08009050b2c94813e080033d0cdbe0801e07c2f40034021294000608012711915b080a4080b573002138803408510bf00018084a660211400cc0807cf70063bc8016080017b08002d7012751001e0800d6920a5948012080a4e100baf080920807a9f00246480c617de200030080003b0800065258a0101a8080004f04ce30807e496f740062080481d02a3b0805a,
  0x8005c9005ff480cc6c5a9c003c4d883c000208006f7046ae08042080392900e984806408002ef031d9480020800e0900c4d0804232ab8c0070080195100ede480b632b3c0011408003fd1eda38858e03b894003408f2561000054801a0800d85015320806408003ad0282788060080026b08003a9007399009008002330220c8809808008e1024928800a080052900378c8072566e50003608004550283bc80aa0800e1d002dd0802e0802c3902166c803808008236fbb848028031efc005a078000000c33643800140800b8da2c7c08030cedce0004008560a700006080244d1a98007a214fdc000c080139100791c8030080130d0a29bc801008003f109e13c8020080fef300053c80ea084ccb500014881cc01e72001680e811002d8080092b002e60812c080020900ff88801c08002650935d0804464a2b8008808b6980054080210d003db08020c35a5000e801c800004414efd8009a,
  0x260d802ac080014b05d580801c05b24800900800e5d60f4088018080018d0e28a880060aaa32b00000c8054395244003608093c70114488030085303b000168801408002e31be3b0801201b3ec0078024b2c02b802aa3402fe080077314f37080b6796ccc00240ccab8700000480e80868b010000b4801493227c003a0883623000030802a0800287bf8bb4800c285aec005cbcf654003a1bf5e80042080060d0dfbfc8050067c94007208005bf0aaa708028304d40006007fe00004208008db0367ec806e080654d003860800a0800761074574812c9fa284008683a00800542e2b800088086bf75000030836608001070243b482fc1637a400420d4d980004056fa000206859a000400800653032ca08048ca35f000080af540003c0800a7f011f48802408000fb01600080ba0800b7b00382c80be0780f0000e0800dcd0027ac8040,
  0x982b80006081250300017c80280801369008214802c01aef40024101c74005808166690018cc804808eb4d100003c8084082e68d00081c80200801e89000914811e02c4480176080063d0b18fc81a2080099b0176b8804808003fb1b6258801a081d52700008c808412ce140024081a97b0000c480180751f4010c08008bd13f4ac804e08162a300234080a202018400140806bbf00490c805801c01401ee08017d502388882762cd3f4003ca1be1c003008184e70000dc803408121f70005c48008794014000a3a5228004808002411ecc4880147a5340001c080011b06cc78804e080d71100687c80660808a190001e0814007922001de060c24007e091feb5000048804e02f21400320800b2906fc68803a08002510a75bc802a08006fd24e9a0802608000ef865b8c8028080438d00e75480180b2cd4002c079bac004c02c88c001e080006504d988804e08009d905e50c801a,
  0x806ca10123e480962c4e70009e05b504003c0800ec318e53480be08001070b2d408062236b840028d900ec020c1bafc4013c0b4624003c0800f4d00c4bc80540801271013fbc801e39ad4004e80801d350113308022080096b004a1c80140805243000d6c80161de218004a08018d9003db4802a058250007008083650006308006080a1fb00968480242bd10c0026521e900028080004708002cf258ba1002602b82c005a0801b5906aae080120861ddb000034805447a7c4003404a5a4000e08011fb07ac508070aef330000808cb6000901096c0002801c29000de50a9e4004a2713a00178be5090008c080005302e958c05e0820c710007a4812e0801b23001400827a0ee0bc022a19ce38001e049cf4001808098dd00257c803c34aad4002a08029d5034880804009450000840801d09003a98801208026dd00150c8056,
  0x80293f001a2c803c080980900c56c801228bb48001e0808441004e64800608075b5002a408012086d27d000044802e080009508c7c080602c1d800086080080517e6b48036a70a680166021ad401d6080e4e900127080162ddd34004e080001319edf8802a0489e40044050014001c0806b57005fc4802408007371e6bac80548a6954005a080079d612e10801a0406e4000a08081b3000468804e0c3d440006080094300b82080200902e000180a56a170000108024495638000cd58210003c0801c2b00ad18808e0806727002f7c81520803cd1000c2881d808070ed001c0880da08027c10809cc8330ab45ec00220920700050080493d0003b0802e080006516ff74800c0806439002a6c800c099a395000024802014f7a40004028434001808000ef30ec048020b78c9c004608065ff01eba0803808058ab01423080540886ba9000058803003ffc8002e080071f05cb2c8018,
  0x8003cb07e70080040800611092ef8803e0751540006080207d01abd080580204c0005008095cf002aa080246d356800040832c3b0001508048080071f0684c080aa080afb70001cc80840926c2f00003482280813f61000184816608007794b2fb880a867a688000e0802c2300322c80400876e6d000114801e08007e11e4620805a15ab84005c6ca91c00281f0914002a08bcb000bc0805111004b28802208091f3000fe480c20827eef000070838e25e26400f03f24e4001a080023bb0cd208006080041900af64805236171000500550300030928f100016089f6bf0000548320620fec00520806c7d001ce0801a2b440400163261000020347a400076485de400120801183119e508030042e7000600803a5b001410803202b8dc004e1b191000060c2a140046474888004208011a108682c823045485c02b0080b7550050348008,
  0x80124710da848002080075100626880183d81e8000c08009c715400080541096880012335f5c001e6244d8003a01be04003208fb60003a0800b8902799c80060875fa70001208038080107900127080f4080305b0031f8815e0d3eac00d6080153d001560801a1b47440006081ea390000a08030b3f2c000900ab3e00136ccc17400d40800dc90746b4821a0808963000be8824008014210562c8810e02f76c000e13d020000c08001c900c2c8802808002f92bac88802cccf160000c03d74800280805873002f5880023deaf4001e28dee800b46354d000b40801f67003248803a3dfdc4001e04d14800ea0800c255226e48234080010d296a848002021958003408578bf0001508048081b95300060080500801ff3000920809c08001390676d8800c0e1e50005a676fe400d0088eef500003c80f0082ca890000b482060d46b00168,
  0x8a0615000024800e08001b1374fc080060252bc002202475000fe93958c005a080a21300304080a20583c4000a0800aed0e359880540aee400002c6ca6400b208f92fb000018801e080028117accc800205ebc8003c360a6000540825dcf0004e880400801777004e1880362ca9e400624ba7f8004e0800dcd02b0cc831842a07c030408000df08001af011e5d00b40293dc0006028f80000e02a464000c0a806400280819cc900023480860688f0000408370130001f881dc870130002e20a57c00140801cb7024c748024080009d09d9048084080729500d594800a0c2bf8006c08049e5006db0801208021c1003f24802a0bcef8005c135340001c029388000223cccc00600814dc70015c48052080051b4f1460801e08001bb9161948036080055d007fc880600800a93003f4881ac08005bf11e76084a808004bd05a2d080660800a8b1f04c4803c,
  0x80055d007328803606680c007806da6c002e0b8fb000a4080582b02b5288006080fc7900123480160800e9b003030805a5fc60401889085cc012a08096ef0002e8801208001a50800265010465009e41d4480004080218500669080080802ba5003200800417bf08003644de7c000208006473f36f8801e09c6fb7000014802a08064930018e8829203aee4006843fc6c0150c41954011807004400aa24f0e000f4083636b00028880380e73880034618ba00042161f940006080e70d0025b08012311cdc00140804e850002d48060264e14002208000e919bfc080f808001cf074f908022129024001a080085933eb1880124a3144002e080315d000828804203daf4008c080059904054c803c13accc003008011590093048070080052f002ea482c0080c30100045481186f4df4006c08020a100159c82e228c008008a04467c0024,
  0x9cf68c004208006a3003d40807008000654cef608056c0eb6400600801343070e1c800408298f7000204800208005a7cc107880221638e40072080206901fd40809608121d500018c80845e124402ca1e00a8017608813f1000164849e08adc45000050801608027a7004584803808124090037cc80ca216ba0002608f548500001c800c4a5a24001c08002ef30b81480745b6964001e01b8e0001c02ebd8000c080038f08003a9005f71002c01eb98004055ce48001e08005c9b9a5f48026020d50006c080205f005bd8802408446a5000070802213e9fc005404227c0024080758900c7d48020021b9c00b80803bcb00096c8120baddac0044055654004608005ab0800751002c8900361380fc00a82c846400200a52d4004c081e71f0000b4808ad50d50009608004e10800599007915000e080028703b3d8802808007f7478cf8802408a69002fa08012d1001dc4828a,
  0x8003d1018f60801e08000d3013f7480de03d03800d2083660b000624810a093605700001082820800649281af480120803ab7007bc880360801ca3000f048010303684001406f4c4001608005277bf2288036080947b0110348024a2b6c4001e0a6ba8002092645802100883dd7000118811a5fd2cc003a0202b0004e0a5ed0300000c8038766cb4008208092d7007560804222617c001e0800407550e6080bc0e2198002418e120007208009ad00577c80c46f97ec0036080049d5322d880600964f8000eb7628c008208000e50b55a8800e0833a6700005c806409bb1401ec84104401e8080008b5c008c80a0081577b0000e480e6b85bb002c403518800160806d27000f9c80142d5cfc0076aa0f28000c0800409266a9080380804d83005b00803408002a1a41438802c080029308002bd005ec101365c49fc004408059890002b4807631bd20000e,
  0x8027af08d474809608074e100036080da08004a9018aac80160800fa3001c8082fc08004c10ed088822c031710002c0800be9079288800c08154010001408040080058f009540801408005110b66188012c556cc002e08036b9058d28804206864c0018225d1400208bf31c000c082be4300065c80b2080061100e8f880140800029bd1000813e08028490027d4805208000430f1fe0803014358000c06bc10000662b7b1400600804dcf0113c480d8080181300c8ac807402a134000c3b5d140226a648c80152b265740192081257d000cb0807e0800bb9007754821608017cb001a98801c0800b03003570802c02d56800940217b0003c083e30b0000d8807a1c7eb4003a080061f0279f080121f6ddc0044080a2f70001948052080008b314520803063c840001408004e19d4ea880820800313004f44809c080040919b90c800e080062b00ed40805245cfcc000c08001610194948012,
  0x80028d031c1080de0811f6300418c80700800a7b0c219c803e039028006c0267e0008208003b3017f4c803008065fb001fa4801e0805c4d0030c0801808000ad080011521baf1001408014210011c880121db44400100800b470068348056a9787800e26d886400183759e40012034320002408008bf73bf7880a4080147504559082fe0802383000eac802472452400960800cb5167b2081da08735cb0000248032080006508001016a16a9003c0801a11030e908268080023b00f90080620ad0a4002e08000d3012420800c024a68000e081ea450000bc80d0d6848c004408001b1ab9c1c806c3d2ea4002e080009708001a318a531001208137e100123c801a0851a9d000058802403a9f0015008051c1030a7082be02e6840028080585d0007748078d621ec003008022db079734805ace4b40002008002230daf00806608008151bfefc8010088535500003c8068080037304195c801808002c50057d4802e14a0180096,
  0x4f0e0000c02bdb800440800b15032600800c0fbc48007c034d1000c64a80ec00f81bd03c00120804bbf0004d0800a19ac4c00424d4588000808ecba5000038810e0ea3d4002a0802e3701eb388024073690002206b0f4001a08004070aac088064080fa21000e10801e080003d08002bd085df5003c0800071080007f05a655006c08035b701de8c83ce56bbc8029241bf2c001e080dda1001c98820a080074520a564801208006cd0033908032873b24002251b83800a84f2948001e08004b105c6f4801a080003b03db9880040803841000a808050090dbf9000020802a07a89c0006080063d723080804808002574e38f080245db0c8001e03d64c00720849980078165c9800060800abd0032bc802408010af0016f4804e080636d004e68800a081732d00212480741e838400960800107080011b017681020a08005d104784c801c0800d55016d7c81a008007730fa4548252,
  0x8bb29100002c8370080040f0c3a5c80b00dcc34001e080351d02b460800a18303c00081252f4003a03eaa8005c41e7f000586c0a200002081efe5000454801c877d6400a808021f1074b1480aa40bac0002201d3c4003011c75400088d670c005402c1f40046080587b0108a880d26cce1c01e003110401c402ccbc009c0818fd7000bcc80340802b6f01976480ba0336d8000208006c506313c800c284d14008e080006508000a308fee100060801b590030fc823002a0bc004e0800137012488806a08073f300422480145964ac001c080067f46efcc804208002cf0a7d6080140814c450014a8801808f8f0900005880d008001af05ce68800e0802335001a24801e02edf0007c1851d8002c040040006402f86800263e470c018a0808995007bd8808c08008230059808220a71e4002b408000c101731880040800053091cb08018,
  0x80025f00a46480600809e9500159c801a080004308001c1690141000466dff800260801d2300133480a23c9c380040081f16f000648829608013072a371c801e021ac00022187aac000e1110a0005e08070e500060c80380c6d017000004803c084126f000314803c08002930780f4800c08e93c9000014809419737c00180802fdd00072c802a08003cb02e080803c08001e7d2580880ce62c12c01b6080e6c500170080c4633ca8007e08083dd003b4c80b613f0700052080890b0130bc805a037c68003c0800515034d40806208126c008408081bb0083e4800404a82c00320a3be80034080115f01ffe0801e0b430c001e0802eeb03b8f88036080463d0147b480ce080031300a5a0814402970800100e4048000c08216c10002a0803808002e7055ab0802a08032f30134fc803a0801dc5087e58802a0800b65002b5c80440868e9f0000c4802e0800b890034b08006080017b03e184814c083b26100019c80d8,
  0x28818000673c11c00063086400026022c64001c080a1290001a4802c02453c006c080e23d003adc80a8080090536b014815c0242e40360080254f00089c802a0803a8702ad70804c0804f8700bbf882300a1c9801ec0c5ce0005268cd840074234e5c001205a6100040080003511fd90800601ff14000e080265301ccb8802808027e3029a78801a21f374001001fe0c0024834fb4003e08044bd03416080160801a87084fb4801eb1c108008a075dec002408021f5008f04800c0800dbd0b0f0480541c6a0400320800c315691388172110d84016e818058010e0fd6ec00301a028c001e082d30b000180809c34c81800080801529035be8801e4381b4006066107c000a0800905001ea881bcb6bdd002e29651cc00201c81ac008a12e00800180800abd03849880900802777001918800a,
  0x18b708002812928800140f3340001c0804115000be88018080de19000c18800c0802a5f0005408042032ba40014049804004008c064900002480180bf7240042080017f00efa0803608002230b15f4804a0917a1b000020801611bddc000635a8b8003e63132400060800083080038f0348210004080013d080020b0bd139003c08012c1003ba08008226550001e08000fb5fc8dc818404614c0104256f7c00a003b4cc00208b73240004038f1c00247baa34007a0802a4f001c00802a082995700032c809a0804ac300088880022d597400042a4bb400860801a170010a0800acde4a40002080c17b0001b8800408000d3028d40809601d9dc000e080188f0022788022039eac00aa0660a00138024c1002f44e0458009001f6e8002801fdb800360835a1d0000cc8066c41b20002a1897bc000c080823f0003cc804e,
  0x2b7568001a080011501d0a4801e02fd68007c156ab0003c063c78002a0c9a2c0066064d280062080015b01f07c80ac08005b30063848042196a2800140814a0100097080062de5ac003608006830a18e88036080026908002ef012dc500520802d49013fc8801227bea4002403054c004a080e2af0001888042cfc7fc00549a1b34062e08086ef00cfc08032bd7c54007608b590006c0450d8003e080109d00184480580fb7fc004e08973000e008002bd0069b0802a080151f06c5bc8054084231700029c802a0852ccf00014080160800265328a1c801a4901e00010a119c000600800827010e0080620bae203000004801608035a104371080a208011f514736c804208001a3016ae880140800b2d103960801608093a70001a4803c0800469b5863c80fc0801c4f0f063c80c010000479b7fcc819a23813004f2080721100466480042c5cbc005004ed0c0006,
  0x8030cb001ed4802208034570006788014268940006a2ca93c006829b78c0016080049300321080ce04540c00a2bc2bd000c6052f1c00640800fd31eda3480180800bf50019ec800e08d8949000070809c08074fb0001e8806a08034ff011ae48026080035508003fb004469024608bf31100008c84a85406cc000c08023950db15c80300aee7c00380802eb10b113c805403ace40070080554f0019d48006080337f031ec08030080274d00972080b408007d3007908806e08f7bcb00001c802a08001eb016e68807008001c9ab9a08801e149c1c0038080037700ce5c80421bab88006a080018501278c801208014cb15b04080181dc4300098080015d09e6208054086f36b000158800a080044f1370ac801a0652f0003c080095f003488805e0809e5f00bb14805408051c10002dc801a081dff50003a0804c173e6800560801a11000f8c8070201bf40102080064700250881f4a1dfb003540734180088,
  0x800ec30639e480540839feb00014480e40804f7b00ae2480c00801e2f00edfc80a208006c5003090802c387ec8009a080116300714c803208003cb0e7dc0825008042dd032b2080e05ef4600070080017f947a0081e2080c1c300173c82142a2334003844a214000a02c5b0000c08005ab0094f8801eb2c6d40026298e70002208309f1000414803207fa98007e08057e50166848078080071f004cf480a0089e76700003c80300802285000d14800e04d6e000300800c071994c0803031ebe0005e0804b31000a7483ae080afb700c5e8802c0800a6f014fb0807210001c046608051890006c0800602532c00608031e40066080064d080388800808010e700bf688012080529700361c800c1111c4001601c470002001c310000409332c10000188006088aa21000024800e03814000960801efd00172480180825bdd000904802a080826f0013d080100800e590031b080443bc1e8001e,
  0x432540020174284002e0800107052a5880b408004b101bb7080ae7a685c00420802e370013b080480800dd5001e60803c08008bf002388805c0803c53061cf0801c080238306f9a880260808b130049fc8016082c531000180806e092ccc0058074b440066080134917641880060803e87031a9480020800059080007f2069a900180c506800280806037000318803c080a2a9007c208078080087101ed5080802eaed0002a081d7a30004f4801c15e6dc0038029abc015616f73804c2080178d00348481e697e3080004080ebb10007508018080006b08000c724ff010030089760002006e66000483862d0001e12e20c001e0b46edd00000880100263b8000c57a4a0002a080a4d5000b648012767418012c664530000c0803ee1002898801408000f10447d0800a080283f03f024800e77db600022243a2c00260801855168410802808005db04bf00803c08001b700ab188012,
  0xc4c7bc00044e83940024081557d000dbc803c08029bf0086dc8014080571300559480360815d8500022080102a00c0007e08002592d1194803208001f3080055d01a861003a08064c100045c80420274680074294c80003a08230810000848072a89c78004e08026dd003ffc808c0800599027f4c8034080801500753c800608001750201008072080001f07a4b48030080181d08c2448014275f9c002807a88c00124f5660003e02c27c00dc13598403020800043080047f0d4d2902dc08001e7017590801603176400080803d1f01982c80580802ec10076d480180801d9902eb3c803206c2b0004008014e7104490803c08039bb0093188006080157d13110c806c,
]

theorem S0 : RSFrame.seg 52065321000000 52065321997730 0x451440000151550115411155551440455451055551555515451114555445515455514451554515451554555555550455555555554555555555555551515555555511555555555555455555555451554555555555555554555455511555555555555555555555555455555551555555555551555555555555515451555555555555555555555555555555555555455555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555551555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555455555555555555555555455555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065320991808 0x0 D0 8072 = true := by decide +kernel

theorem F : RSFrame.finOK 52065321000000 52065322000000 52065321997730 0x451440000151550115411155551440455451055551555515451114555445515455514451554515451554555555550455555555554555555555555551515555555511555555555555455555555451554555555555555554555455511555555555555555555555555455555551555555555551555555555555515451555555555555555555555555555555555555455555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555551555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555455555555555555555555455555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065321 * 1000000 ≤ n → n < 52065322 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065321000000 52065320991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065321 <= b) (hhi : b < 52065322) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065321 52065322 RSData.cov b hb hlo hhi
