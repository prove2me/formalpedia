-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065061
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:18:53.127485+00:00
-- url     : https://prove2.me/submissions/59ca8b55-3ff4-422c-b6a0-f50343f5cd8a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065061. Every even n in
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
  0x425c8400720283d0002408e14801548d2ca0001219bc6c001a080067f50c8e8802209dd5dd00000c801e0803b7104e108802a08016130b7c3c80200800f4f003964805808056d500989480140809e9500107c80120eab0800420800359043b1c8094080006b080018d11ec2d006008008150049bc80202d35d4005e08028ed0007b080240802573025d28800c2574f000607cd970002c0803a150052488010080d8bf00010880ae331d3401fa08012fd018d7883a8095bb803100800065080008915f3a900e006db58001e0e23540010080377f00045c8054a1a714009608000b5080033b0418c90012123d7400540800fa700af2c800808010fd35cc84803425e3540012084db8b000120802601a824000a08123710003c0800e21d02400120800101281200802a0805ddd00614c8004080010f020f3480f608005650138d880506b1ba8000a4ec714000608000f1020f58800808935d70000e89638,
  0x319a40006080005313f740800ec6a8ec004e083b18006008000a36dc59880040800503021cc0803e102e14000a08158b1000390804a02a4c400040fb10c007e087a8970001088066668eec07ee080da1d0002308012080cd5b00025c80640a3f08100000c800c08a123d00003c8014080049305d64c80480816d71000e4480760807673002328804e0800355016f148048037e2400140800b110084bc80b42ed4ac00162ebd2000600bf520003c080010f080011901eb89002c08034d300a310801e08085a500937480160765d800e4080032b05aae0800c0800653003d0880740800065080080503b421004008000a708002691870210012080091d1978ec802008040a30062bc8046062f10004e17466c002033d654003a05e4a000b0081f37b0018808192097787700001483b40dd534028e080055700d41880dc08332ad0004208002080031d028cdc800402af2400a20800e57052530805446fd28001a,
  0x821a4b00009c804408008a50022c48040889dc400b00917ea5000014800c0ab17c006417f0f4000608002e700a710803e08020ff000adc800c0eb18400060800329015890804604a82c001408026b3002144802206d548001421abd000160809cc100b84480440801d4101030c802e08186950001208020080002f1045a0802a994754001c080a723000294801404450c000c0804f3f006a34803c08151b5001664800a08002770566b8803e01c3fc0040b0865c006608001eb04d580806c08000430800233061939004a080044909e2ac840ed08bf804507956e8000a08000a70a02fc806e0837187000088807280332c00ba08033f10006d0801c07f098001a4bbbc4002a0806c31000b90805e08014a114e0bc80240805e070007bc80181b4e24003c03a644005a02ded00012080038f03cad4801e080b15b000330807e08023dd003cfc8006081a49700064880060246e40018,
  0x2423000761a6364000e0879dd7000058800a32d23400081ce674004808165b9000c0480540237d400ac01e6cc00fc080763d00086481d464107c01d43fe034012630e4c0001408004c10054e8806a0486e4005608028db003e18801808d95800f6aa01ac000608001c100aeb080587cfd40023c07361800720814a4f0000ac8012029bc0002a089d4e70000ec802e08000a70800251021391002613163c000a08a903f000030800e01d62c00069ce068003c0815aa5001b108024ab01d8005e095e2c005a081cb49000a98806603a0d4006e08001bb19b1d0800a84c09c002a08e894900004880a80a435800200b4278000ad582a4000808001c904b76c801e08000df020288804e028ed40202058ab8002409e550072c283b7800540cd4d0002007ad50001267192c0004,
  0x710c0005208032b700426c80201103e4004cb221a40014080007f1bdc6c82aa4bbb98001a080024b022a3c8054605a8c004e08006795e8e908046080081501f98c80a20800a67095a0084b8080c91f00055080644b1ab8004e080017f0141e4805a0800be101147880ae04844400440833025000154801808e214002e4b9678000e01bc8c004e080af4f0002508016342ec4002c080091d619d3c8010083f23500018c800e0807303005dd0800a0805c0b029b5c801a080521500cae8804663147c004a0892053000038800a085fbc003c0802a1300a9a4810a107d380006080013307b9bc80220f982803fc08678470000c0800e080025700647c8034030084003e04fe4001fc080074f00250881d05bb54800b80804faf008838803c04b840000e182dbc00a093fb940008081087d002fe48046039918004808019a3106ab880086916a8000c,
  0x176c8c01ea086016f0000c0813e08008cb004d6480264e5f48001e08076850026d4800c08000490ce09c807e01ba280040053fb8001408231d300040080286fbeb000380851a9d0000408078035bd0004051639001ec08010a33e1078821608008dd015a5c807207a9e800260b480c005408011d703c61c80d0080057700314480f6027708004a02f0a4001c08004a90227f4800e11e48000548d12c8007208003fbb0cef4802a0f9b60003008092c30002c0800a080146f00ff9c80380801115006d7c8018afa404001e08157870014b080c6051ff4001e05d1d801a40b7d4001ea0802cb3008994804e1e10b0002a08004b1031d1c8026080fc97000130804c0800137014268819e0806bdb01cca480f60801ee3098a908014080098f010538805a0557cc001208007eb084a70807808002cf235b808030984220005808013bb00381080683399a00030,
  0x8022e5002fe0804c08008710b2f98805a08017e917738480140853cc0022366be80012080582b004fd4801a0805b4b00c3d080240690580198080013708001850563a901b60801d95024d9c80342243c401703bcb6c00cc08275b100016480a8080aa83000d6c80580802c0908fd54807abc8f480048042f3800a80800b03019948803408522e5000090800614157c0012019b60003c080ef71000108807e4bd08c00385971e400640801c2d01c76480720801c4f000e70801828db20002408110c90008288024080252704e390807808008a50afe6081ca0b959404d804a8a400020800067080008b3f86a9001608013452d2e5c802a0c29580060080006b08c898804e37f224003208009d9001dc88018030028000c03b6b000041373e8002408001a308001c900eac1007208421a900024c802001bae40030d5c0ac006a04ecd8005008cbba50000388030080121d002078802a,
  0x3df68001208001672241cc800202a5800018080040f80a650803a0800025080003d6bf4fd000638061000360803c85029bd4805608005c901d518813008051a700cee880126651fc001243c59000240816e71002658800e083c1ab00014c8064080356502b3bc8068784c2401180f429c010208088eb0001e08030080023900fd8083481168b00068089f5b300002080700806be10006c0826c08011ab0b651880240800bcf1c142080720805c770098a480360803eb9000770801808083d70002608030077740001e08009230a940c8064080c5fb0006548086080028103409080d6069c540018080008907ad24802a0801391333000806e899c54007e0800641002be88028080040f2273888026034064009609160a50000208214082af41000528801809c5e8002cc4be50007e08d24fd00001c803601e1a8010803afb802803708d801be22961c000a389958004247a7140122,
  0x8231530000bc8190080010f1b2d5480364acbe000066daebc000e0800b510710f880be0836f2b0006b4801e026f400032019f7c00520854e7d000258804e21b0340128722d44001e08001f30e2b7084ea9c768c01e60247b0007e4c4db4003c0800649032634801a0800955002288807c08033070083d08008036f4000423ab20c00480801e0b0f2d1480340c3f24005c203b8400120a8998002a037e0400040aad9c00a40800cf100b744805808003c70e7a2c804816910400247c1bd4002c31097c00820a75e00020028060004e08009d90538e4808e08001f7013ed881760882031000034835808006fb80e14c820c02dc2c019e1301a8001c092040007a27f3a400760805bf30097e0801208002e301ef6c8036080292301cb90801e0815ddb0007d4809e1921e800cc1910c0003613aef40016,
  0x80174101938080a40800859067a788004080022320b05080624a2f04001808012af0179b4827c01d86c014a0805713000730849e6a26d4006061fd2400040800527005d5480120801fa50046c88054081f9e50004e0803c254538003c080c41f0005108044077f9800b208003fd04446c80c60808bd5009648800c945a20000807d65000160349a40012080082305070080140800df303cbf8803c0803095000ee0804245b3cc0010080185501593c802a0d459800e4080749b0005a0800c0802033004788806c08015290ac8f0808c03ced80160080283f0723d8801e86754c008c0d26ac02bc080653900039c8294080078b29b61480d408654fb00010c804e0b3660002a080063d0fe39c805401b5540016435dc8004a39041c004c082f8a30008ac8044161c0c005e0800ffb01e5e88014044aa000526a968c0006080095f008610806e081a7f10000dc8054,
  0x80073702c318803008182b70025a8801c08016af084b1080c08630d000780800b5101248080960805387000dd4809808010514b7d5c802e0d1c58002a0800067080028108a0fd006e081f79b0011a8800a92adec005a5c11b0008a7ec1a402be08000470d674080cc0803ca7018048827008015650049f88006280000b1dce5c801a87cc380090080017f08002a105e059005a030e2c004688c1e8001a0800ffb130a24808402368c008e44d93000380805f270078a0804888b41000a008c790002608036af016a44800c080006b0800089044a75002a11f81800460802f5101d0f4805a05ffb80006b043fc0008080215b001eac804c1f4e44000808116fb002f3c800c08011a70086fc8042080595d0028788012080028d009a8480422c3230004201ca0c007208157c300035880720800fe901c01c8010080048100e43c80080c6027f0000048012a5d07000281a766000080803341011bd08088,
  0x80123101a6b8801e06eb44000c2083ec00740800b8d078794802a0819a1b000bf880306308f800581ba21800240800805017820801440019800e41b653001d808035ef009e4081766abf6401fe0a68d71000008804c03edc000502d3860008a08000f145b494815a080009d080050902eb7900e61bf5b4004608007d300510080381bb1d000300800bf5219cd08076081d39300012c802a1dc2b0001e085579b000234800c088f303000024806e732140004e77c8dc012008031ed04b58c8040080244d090a8c804e59fa780024032880000608003ad015a448024080ffa90025bc803e615ef00016080206301a994819a01dad0056208636970000848012081ba51000348802cc4d410001808025cd0012e0803cadc40800b808001671bafc880020d3f1c00880800aed513024801208012790af2c0804202dd74000808004810414ac802a08018b900204880a8,
  0x808023015d08812808005e701b14881e008008f93a8e788354511ed0002a08003c700c6bc8012080793f00473880760820dc1001644801804a7fc000e75c4400028178dd00042d01ff400300807f3100d704802a83d07800320809cd70025f48006080184d022fd8801c3e9010003603ce1c0002077c200004080007f94d8c880720801ac9001d048134080024b01c7148160080023900804c801e08005112f5950804808033d302d6c0806e08068c5001574803c038104005808005e72088e480c0080f58300033c80262a2b1000dc8b5828003e0805c87000634828008000e90123b482060800977153250802e0bf01c001808004a90a25c4801408091d900a52c801608008cb0a8bd0800e3f4d54000608026f50aba58805a080b6e1007dfc803c0304b4016c51222c016a0800f4f0ee070817e0800425927cfc8120081ab13001374800e1252e8001208645dd000044801c0cf24c002a,
  0x80001f2d76b08018969ea000061059cc003c063a8c002a083ce8004803bce80008080486d03ac7880d0357a38002a080017f080018502ca25039c03bd840006b9721000200800e5d0123d0804207f2bc002208006530032b8807e4e3954000208001a508001b7047e7900dc5e353002ba025a24000609c565500001080460800239008ba48042b92260002a080015108001c100ba0d003808002d701bc648042080b88500036880300c6cf801140800a6f5bc970806004be300154080246b0d8318847a0804fa5005ba48002553a90000a05bb8400140800a49034924800a0813c7b000120800208086cf000214802208006fb0abf78803208002c52246d4800a078360003e083d1930002e4802820000030800083b917fd40020820fb100035080be080040907db748056544d980022081d72f000e0480da0805fcf000cd082f80ab540001e08013c337350c800228e4000084042f280028,
  0x8125ad0003fc8018081690f0001bc8042027ee800e408012df0f0f608282478d94038608002b3007010800608017090041ec802208004496777008006066eac000608001eb045ca8800e080009d01972c802a080037718fc68810602eb9c00b00801237002264802221718800140643a0001e080035b0ff7dc8084080a7b10006ec806008004c707eeb4803010e5a4001002efec002608001b7016c7080283f1c80004ebbd9c400c8080097100c1fc824c0ba6ae1000004806a08002870293b880d808005cf4dabe8803c08000b508000c74743c100f22c7074028208004eb015c88808a080022d0cb91481d408011d703f94480460215700066080c8ef00921c803013275c0020273ac4006a0800083028c5080020805bb1019a8c800a07f87800140800c830014f08016083e21b000234802008031c301675c80820804021015660803c1679b8003c080151f00b910801e094914004a3eb1e00028,
  0x8011a700b424823a182e380008390d2800f008000c10800665016af9001208045110003bc80180801ecb00cc0480660810f79000158801e0839d610001e4809a09b23800600800191028728816208000a31c0e548006080cd3f002ef88024080023b00c4e0802c081610b000148806a02cc04002008006490037ac801e0806011006988803c0800e2f001c40801c58ecd8002608000c121187c80520a85e800960b7444001e08001cd216ab0803208035bf03389c8028085e06700003c805c692524001c0d19340020081f0e7000074800c090558700001c802e080011ba019288080193838019e0802d710005cc844216a2c8004e1f262400844d5884000655c90800020800fad00d034806c15e48c00040803c11002d6c809204a0e00054089d68001e080862f00190c8030080187f01771481240773c400b00805c0900029c8174090fc4000a080d55900499880e0156128002e,
  0x1117300024080028d080034700a34900ae080043f7a7ea4800a08009efacef48804208008ef00d1c4805a963de0006608108ad00017480140800be13214ac80e4d1cdec001e0800c410726288064179760000808f0900004080982900c25880429fbf3400840801a2f005ab4811c0518cc046608000ef032208817c42f2c0008a08034c90343e480460800083080025f09d921006032a4e000420800c5f0388ec8048036414006e080018d053bd08106080416b00557480d80801693004074802007640c00420808a790001d0800c080298301038880040804f7b0003f080720800fa12d9c24805608015290031c0804208000b517a2148012080232f00518880e20da79c014a080052f0bab40804405a188001008008dd003a688050086cb7b0000f8800603b8f4001c0804ec101185c80260804bbf017368801c2223300054021fa8007e08002f500e70c80ec02041c01e4080032b04178480e6cfed20027a,
  0x80377f0008548148d47eac00fe089cb51000040807e0804b5900042480aedc274800e4b24f2001b4072ac80006c2442c003208325ab00005880100802291004998801808008e96c62288078398e0800080ae188003a09513c0014b04c44009a0800053080010f2a6019001208001eb00aecc80ba49c530002008044bf001db0825c0800a21006648805608003d702029c8210080040900ca24807e084f6810000b0823e030d8c001e0800fb3004a5880060880ec004e080c8a10001b0801a22bb5c008e0808483000960802c1246d800b26ff3fc0032080c59500650080dc080432500049880443db940009a080a2d7005afc8068d3275400ea080183b068c48804c08735650001b080660c824400148e464400b80802033011c3480260800cb9410de0831c1f5828011c0800e2104e710826272759c009c0583d4004a326e60001008001f310cc808038,
  0x800047033aec804a039598000a0eaaa400a272f510020c08006d3003bf8803608002a500a18c802e08000a314f4908014062338002e080154900ea9c802a080a60d0005e8817a0800101080011537a8d500c804f13c005405e904018008009772594d4800406fb4c001e08007b505c3b8803c0e535000301358d000c808000130bdec0801811c350006463a518028e3e096401dc0806371003e0c8030081da1700019c8058080027708898c80180f2b7401761cf82802fa322ef40022080753d003c90800608002d700cf6c80481ad8c400500205040030c6a00c000a080149f003660803c24eb6800660204fc001e08000830bc76080080800191aeca908018025a2000cc816ea802b8affa38003c081741d0008608082080013713e4d4801a0803b810061a881241fdee000240800a8500157880061b318c003c08034bb009e7c8044,
  0xc897000e00805d170002f0804208013df004ebc80040ec724001a04f61000101be4f000120287040006080033537d1008074080d2fd0002f88046d2936c0012080c8110067f880600f98e800300801a03001c08804e032d8401ec0802681000c0c826c080c5470001b4805a100002b2893188124080006b08000e90f420100bc605af802f88e4b6800488d73f8002408001c900e4c0800e055ff40036080134f0033f8800a0831cc90000fc80421b16e0004e1a10cc004408c8dd700001480480800b03003cbc806c59662c00044e473400086d1414000608003770672d0807c08052970002b880d4246a9001f003f750011c080541900ce4880906868880084080312700073080b20800cb50898ec80d208001a308002bd021d990018052488002a0801b7f0013bc803808016eb000d34808a029200005a08024dd00113c800a0801723003dc880206da0d8005e,
  0x80187106cde0801e2a6174002a029c10002608018d9003764801e04fad800460827c05000e4c80bc0b7d84004c080d7b1002f64806212060800ba080571f0009bc814e2108280008080ed3d0013d880280810e530052f88018173118015008016c3006c4881860c8ba401fe08018df0010e08104245a680082080033708003f500b52d000e045ce8004608009073cb03480421019b8006808002230f39388006091fe97000014803408818d100006c8066080013908001c1023569000e0277ac002e08003970571e08012b941a40044076034008aade7200066080650b003994801e0800481076688807c08035650287a0801a0f97040036058d00024c080030103953884b60e1db40078122ef400246e083c0022162480001e0801f1b00afa4801408008c300358c80161491f0000e08223f900019c8004080046306006c80569613a0001c09a3f63000018800c,
  0x6db26003c621490401547a2a4c00300802f6f005a0c802c94b91c0012087b35b00005080700801e4d096510800c0837cbb00004880120801b4f0ad784800c0823987000114804e080094f00ab00801a083995f00013c80780807219005b4c8006079330000a91b1d4008645365000100eba10007201a94c00549fbfac001406613c0012080254b0007a880180cb518000408006171351808072080064101026c80e401d7cc00141fe3ac004008017c900489c80a40804c61010e4c800c2fef5405d6089ecad000020829a0c9af4006c08001010800283013685000a080118d00ea00801e13da3c000e12fb48000699c1b4000c650e3c005e0800dc7147c4880747748e000041cd35800860800337633994805e0803f8b051510804e10566c0044039b9c00340808fab000924806608008db008bf8801e080438b002a84803008001e7080029500f295001e,
  0x8006832457a0804c0803d75001518803c07dcd0000c0801471109a888062080014b08002d703488d003408016e501806c8066080025902958080384febb0003a71175c0056080ab05005e30807208080d700ae3480049416c4005608006a100cce88022037284006c03f444004a0801391143f38806a08006a3004c2c800202cd10002a57ed7c00728c1e180028080064d1219c8804808084f7001608834a036f8c039408002d700ebd480146248440060cc643c00d60d3ea801f4080f7a5000380809a08001010800161037645000c0a2cbaf00000c800808034a500c31c800a799e30000c0e47f80044082da090001d0801c0816183000258800e1b64340024085b740058dbea3c0056084939d000088804602a5dc007e0aec90003e2ac3ec00a209cbfcd000010805808001cf0565808002080401b02c4f48010080269f069b04802a4cb3d800e40809a91000b4083b0,
  0x8064270114548054a482e400260801fe7012d4880240802c1705cfc080040803367050bc880c8080206515d078801e0453ec0010b0ad2c00cc01f62c006047225400060800925016db8801a049ffc000c1eeecc003c5d430c002e0a8d380042c4c62c04aa0801a6900cc9083d408002d7029d68807c3fd2f0001483a5c800160827e590002c4809c080188502100c80305fda4400ae080031310483880440811939000a008048490150004e0b7b24002a0555800010080059f0070e0806e0823a5b00007c80068d0b98004c084ba3f0001e0803c01e8e8002002a1b8000c0800b23002c908010080112d03cff0801e081a50f0005648078021bc400e0080018d013e648010080413b00ca44805439a2b4003808c7a2d0000148018019b340064a507140092080023307319080e4080098f002458823a5cb9b4029e0801d9504c57882cc,
  0x806c6500285c801208002a51ce450800c680d480018080450502482880fe01e664006008067130062bc800c5dada40012080033d69c7f08052253f8c0302080445104c2e884540801fa5017a0080ce080d9f700010c804c08001a50371f48002080017500a9788006081653d001a9c804c11c6940060080276d0025bc800e911398002e08001d303f80480a808258a300015c808408001bb00b5a48012087a129000150802a49005c000218180800b2080064100605480209ac49c0012144d30000a584094001208b876f00001880200824abb0000c880643bac900002177734001c0812ac70001a4809e0ba5780022080037301e1148348055b24063e080160f0015b880220802e57009f6c807e080029508003cb0215e9003e08027c1004594801224821800309840980006080025f00ca0c80300805ebb001604800c312b5c005e0d99c8000e62b72400480a687c0010,
  0xaf2d8000c08002416d81508038080147116210080366f02b4003a6afce000141864e8002a080032900db2c8018080bd9d00013481540840e8f0001d4806008a0d3f0000cc801e1cc29000241be92801a47ca4c0024e080019908002330134fd013e08a1c8f00008881c2055c2402b601e288003e0802ac5033b3c8012402bd8002e0800949022e548038080227f02d4e4802808351d70007d4801808001f700e94c803e02f35000ac20dbe8002a76c32c007e26dc48001e08023bf04428c8002080a9bb003c98802a0800ddb2cc15c801e08059b1004568802808059ff0022c8800608000a3520a1c808a080c5ef000a0881e60761ac047008053410348dc80465b5db00194145e580054590720004608006f70fa2cc803e0805d4f000c58801c0800119010560801408008e12fa758801e0802f2701984c8034080762d006b94800e22dd08006408007eb00621080080287e00016,
  0x8056f301209c8032086f4010001c080300810ab700326080ac08002d700d9c8804208003b302dce4800e36cdb8004c080018d305bb080a80800c8900ba00801408018c103a94880280800137011b38812808035330008c8805a3a12c400720f716000ac08002ef39da2884da024fb4008408001c101a274804214020800200506d8003a7a916c005008003d71c3f7c802a0805ea501e6a0803a14571c000c13d1e4006e080b0fb009db88042033c74006644ced8010808018d10048c880600808fd50002088012195484000c08092e700ea748028080047fc8f7e4c012265398002a03152400361d86f80030086c71b000108805608046c9001d8c859a0bf6d8010e0acccc012008007f714ef4c81b608107c300142080280800d3d004350800c0809095004218803c52a5800030080be0001808068ed000450800c08ddf8005a0801367004c5c801259ee00003c,
  0x80031d055ecc81980fa0a4009c08991af0000548228775c2c00e40804717005afc81ee080217301a6d8811e0800d0100513c81460800d810e6a7080060342c4006408002f9080052900e22d002c0763c4000a093504d0000308038080038f0c5c60803408096d30001c88008053e580082c84b64002614808800060820a2500007c800608016e1027740800c6bb798004648d0bc00aa0803a5b00ecf8808a080a7ab0044848130080011b00dd1c80600b511c001808003010081cc80749e62540054401aa4013c08000351c7d0c82300804f2d011c24844e0d422000380801169001d50802208017f5000b1c804e0800fa1102cf0800ccca54800240800b5d0485108084080035f5024b88002083efef00036480061e7d0800660800043080009530ed65001208012531dc18880460801a7d15d6ec8020266a4c00160245d0001a0800ae70019fc802408001856b752c80a6080161300d7288138021948002a,
  0xbfba40020080e83d00488c805a039be00018094c291000010802a08003130cf72480de08181b1002020804609992f700000c801a0800fe941396080180800f6b00211081aa080cae500227c8022298cc80080083f68018a0c5d6c00441f8ddc0148021ad4000208046f9002a68801c08157670004b080180801795001980800e10456c009a080059f00beb0801e2cac6c0114080fceb004bcc80741dd23c03fc080684500022482100801ddb00427480240b888c00d2465c20005e08948d7000114803c08210b300093c802406a2b400066192180030080681100736880060a87a4003e0800f07007f30801608007550025a4801e08013f30023e8802608028490015a4803c081538b0001cc800a0a8570001808045ef0153008008595fd000248a9898001008934af000048801802aac8004808019a3233c28800c080010f025830807e37149c005a08043af0132008006,
  0x800ad925f31080880874d730000c0802431f3f8000c0807faf008e20800830e03000c60364c4005208096d10001e0808a080023b053a548090075924006208180490007a881380bd388000a2fd354000c08023330626dc801e08000c7017b50800e08086410003648064080250700069c801e022b90007a02f8b4002a08750910000388058059808000c080036d0ac860804e021d2c006c08003e51229f4802a051a6800300804d2f000768808c0800397006a608022080dcf90025ec800808007cf006a7c800408329c500033c80ba0818ccd0000f081da08012b50cc26480b0c117f4014ed820a0002408007f705f2f8800808005d135c6d88036395b4c010c08012fd00191480f20802a97007520805804e750000808004ff02ab6080100ddc40002c0800d8b01faa8806001f9b8006ab1fe7c01920805ae50038d081d415628800a208027b902fe448032080005302fa208046,
  0x39634013e080176325123080725eada400d0080667300317481e00800151080017b1655950026051620006a077a3c00860800175060c80805a080276d0036d4807008000ef080012511934d00140800d79033d4c8034658af400120800c070cf28881f853980800080f9778000a08002690800293009a8d001a080754d006f1080040b035800080d07c800cc0802b3d057f40801e080428500244c80120297a00438082b81f00025081f608009230136ec800e08014330885588016080036d031e0c806810b4b40022c31f08000208427e10000dc80480801b25048bec81ba0809ba70002a0804a34543c0072081ffa5000088802e08001bb050364805008057a9005d0480fa080eb810064088002922ebc001c16020c003208023d502303880640ffb70000c08017d50151f880140800dd31b4a9080180813019001ba0802e09f984010e080823300a398805a08000e5034e5481ee24db3804d40801b6b019cd08030,
  0x80195b11e470802c3f5f380082080f6350003248252080025f03c1b081206ca6b00008354b800036a76774004e08018b3001f188064080e6ab00357080200804511001250801e0800e9500257c807e08018c7011ab881ba0802ecd00173480d402482c003c04589c000c0805197000fac80280800d1f04946480420800fd901e07880d40808acb0004908136080800300078c815e0805c4b02bca8800c0803653010f1080400de87000860809311000c5c8030080008308009f501c35500120df940000a0897a1b0000248092088e08001c0869931000030841c0801c550060088010080001d08003b30f22390072080048102559c8240463584005001fa540036080843b0032188082080a3a500045c800e04dcc8004008001df08002a505d709001408d83d90000408024080073703da9880b81b90a800420a66b8d00000c811a08001b1013dd0816a080020937d36c80420801a4d1d7718805a080fe930021dc806a679fb0012208005035ff32c8060,
  0x801e010077fc80b208015251154b8811c7d58e0001e080a00100092c801c080429100833480660801a8905a2a0801a18aeac00400810b2f003a7481203f12840014080078b0033d480100ba6fc000208032b70195a0801805057000be7fee1c0024080a3af001f2c80de02fb500098352fc0004e082453900061c801c0803635014d848032026bd8001c091735b00003080fe08025310d6f848066084dfd100038881720800e5900e004817a080082334737081380801f4b03f540832a094a46300000c8216081321f000fc0807208018e5000f84802603bfb0003008001eb01ee90801e080064100b0fc80340bf96400020814a35000538804835ca9800240800e1d001810806c0842aab000088802a04b62c0018080d4930001848006080187d0016a88028be282800020320ec003a137b8000300800af3118560802008002ab65b76080580800097080051506303101b8080062b1bd9c0814242606c0036,
  0x3415c8005013d998001e0808ecf0021948006080002f0800089d42d5100349a80a8008a0800c5f00bdfc8140080a45700790c8006080556300071880241084c0000c0308f800a008072e30009788026080e77f00170c803008045ef002e6c8060d34ef400128fc0d8006a09de3c001805c4b400021f055000b4157378001c080098f20091080660802c810058448050080062b003bcc801e08002e30800757007c49008a06d7e40042b90f30001670af1c008c08005cb00ad5c800c082b14d000bbc82447cfe9c001e080b9890016b0800808008830b5040800c773ae800300801c270077d880dc138f30003c5a5a78000808007610079e8800408000e90279008020080240b01274080a0080085d1f0f808072041d9c000208027c1035d68801c080181d0073e080389a3c70014a0801b9d004dcc80cc08702b30001248048083774b00026c800ab900a000c8086001900005083ea,
  0x973abb00002480da498da8014258452c001a0800a4903d040801eb74ea4004e08fe357000038810808011fb004cd882260800d2d0040bc800c2ab22c00120870925000030801e080025f080027702dded000c044d9c004203adb8015e0290cc001e30ae80004e08005db27e39c80b808864ef00002481c408016b5002be48040081d2c1000114803208002230800335007bb9008408055e7001400803a080522702c72482fc0d156c00120fe65000e80801d750368a080320801871005d7480701177440062083f3af000068811808004c74e6438805608013eb042a84800414cb44001e08044ab016b18800c01f7a000860873b7300003480f0080028d03d79c80821ae77000b408045a30006a880780800cb5001698802c08c1af5000040801e0809a9100874c802a0802851001d508018083466f0001008070082e6e50001e0850a0cd71c006e090970011808002570fc30080140844ec90004888028080002f080004339ded90048,
  0x8084470001d4801e0800a13213b708074096a8800541c5ce0004c04cd580072115aac0014080017b327424802e0d51e0003c0817603000138802cca253000821848e400a20803bd7003408821c2265f0004e05e5fc05f4020e5c00f60575a0003e080403100042480160800dfd02b7e8800c3f8a600008381a7000241809580036c52f1c009c175f04000608024cb006d188018080079f47f6788006080205f07b16c8004081d369000cb4800601a6e80062029224000c33404c01020800269040fe880660803ffd000544801e08016eb001120804660753c005604eae8002a20686c001e0802159021cb880ac165f0001640803e1d005b1881a208006a300249c804a08004bd010760802a080025f4e818c800a08017b30015488026034e8c00240800f2930f44c807071cc94014c08051d3000734806a09f69c300001880f6,
  0x8004090efbe0802008028670076a08012080138b00f854801c080d181002364803679a2f800e60800713002c5c804e4664b0021a5cfcc401b2080908b002f188018086ea7f00006880040863c7d00006080140e94e8003c0a2380002805d210007a0802f6f00f5548004080065502c8d48056059318009436d92000060801b4700171c801823c69400421279e00014082667b0009b8809c080015b1012c0806a05e704058470bb5402940958cc00349b9e140018080a2c50002c480360801b6502ea588078bfc628003808071c900030880362eb9ac002e16aa90000608010e727ff0c8068080ade700014c801e1f87a8000a08001df0098048072080b82b001800801a3197bc00406268ec001a0802a8b0640a880164642a4002005fb24004c0800d2b01f4c4800e0800871046b38802a0802ed3001334805408107b70023e4801608005e7003b108012,
  0x8004b1005020819801c930014e0801159005cac810a080017f01d74080b8041b50001208020b901659c803203de68003c0801b83000f70801608010af027c248074080759100350c80fc0e7dac00a01402ec004208000df0e1a808024080997d00997880f01e43c800085af03801144f5460005e055df400b608008a5115688822e92f41c00be0830b870008a08048722b50003cd661e800fe080a5110001e4809a0b4a98013408000490800061073281001e0801d870033f4808e0deb28000c3d5d500014080669b000458802810000834b36a8800e0698ec0252186c98001c080055d006720802a0805567021d7480120802eb100796883c2a7c32c015a0805c51002af0801a08074dd000b8c805aaeccb8008808051110008e880261f0f34000a1970e8000605b7640024080ae6100bacc806808c4b4700005c811e080244d001518817008001eb08002d700ad79007c,
  0x215520003c01c2780032080007f43207480040802c3500c3cc80320816f2d00014880040467100018037020002a0801d350a0d04804a08008690272c8802808001c90089288006c0df74004ea4058003440802635030148818a0a5b0dd00000c803267bf800058080465d005cd08008a79740001647ff7c0068080122919ecdc8028080103d0089c480180802e39052464800e067a18001079b4c80090080009d01b7f8806c652e300122040d44019208051f500975880520804483028404806c080ce7d006c9c8044ac0d8c0084d3ede4008a022718007208010a3058bac80220804a23002d608086080363b000e84811e01be58000608002f5006b6480362afea0004808002f91a0a90817c583bf8011872bc5801d00336e800060800c7700634c803c08002b300ad0c80821eec400018083f33700009080540558780032c8f3740072,
  0x802e2d004fec802a0250500026080285b0011e4800a08465350004b080b40833d3900007880081d66d8001eb819540138080051505f83482d40801edd01bdbc80060ab108000e0918640024080163d02d3ac80345f2bcc002405dd14002c08008e104a7ac807e080139301f370802e0965b0900000c80120801cb7000810810a02b48c008201e948001e080015b00d5e4800c08002ab0083f4805404c68c003c06ae8401685125a401a00803bb700097480a2196150003c08008bd02d9b8802408011e7002e70800668acdc001e0832b930004a88012080e76700019c801008003d10046bc803c071d240278080020b00a7bc823e080f6ad001bc0806c08000fb0970f8802a08002e7007dac804a080010d85720080460800a3d005a9c802a0822e170010e08044081fe5300120880400800dcd013c0880f2080041b5c165c82e208023e303e4d0802e14fc64002cb1567400d2122498001c,
  0x95346400162dccd8002608052c9003d1c803402736c0008080112d0040e480520800551087a50803e080017b01e1fc803a0800059071e8080080800f4f002b10804607dc4c007a08006df146ef080360813f55000284800608cfdc9000028804e026384005408004eb5bb964807012981c001808011a710866c800e09f42390000088024ad03c0005219394400b66587b0013c8a550804642357f000ee0802f11005064803c68c1e4003608085d30080d08038073dc0003c62a778002a091371f00004c80c408538ab000084818c9f1ee40122715510002e080444b000564801e0acb48004808009a90540a880023e2f9400540804f3f000b5c801608001990424508008080033d813b8080400800053080006748ea010002152b6c00040a5b64003e08008e900624880183a170800ba5fea7400a8081ca530000bc81ce080276d000f28831808069d3001c28803a,
  0x827fbb000a1c802a0944a8006608013270066ec8012080008361bef880180893203000038803a03f74400126d94d0008c08020ff000988800c081220001c080023b04549880309904c8003c08000a34e14108002080035f236464807c080030101173c81aa0800097106f80808a0289a4001a0801a2301635880e208018b31647848026080358f00114880d608005d50b89bc801a11792802e0080037307b34880622bf60c004e08099c700d688807c080071f0328b0801a0800593005924803c0766240118080094f0150cc8080080646700a09c80368d47d80034080e1ef005e80803008016d30115208078073170007a0801367014abc801e08003cb005e008046080032b006ad4805608002876a010880180ae6880010080137b0aca588002027dc4005a0390400052080007117f88c800e15430001e40da7a800f00800fa7001ae886540806d7b002e5080120800089080015b1dec15003e1555700006,
  0x153ff4000a057ab0004208000e367f05c801e4dd4b0001e080305b00bd9c802a0c2ee000060804a7d0158f4804a0800f59004ac0806c08020ab0e32d8800c0800869105410811a3d28240472080332502164882ea3deb24019e0804219002258801c0ff870001e0804045005b2c801e0e4f480068738ad80004080013354eee0802a0800cc7006aa4802a01cc0800560f534400660810dd1000280802208000950423548008022c94000a080089b06a548802a0b5bcc000e3673a800340800c6d59b140800c0804e3d0023e8807a080059f14652480d00800593005874806c080e5850004ec8018080a075002d5480122f01a800d4cf4fc0003c0945f8004c0800313007710803e0804e5f003614800a01db2003f2080279500719c83520836fc700004880aa080240b002e0c801e08025d908c2b880a8171808001808004bd5a51988004042a800024045f18000e,
  0x21fa2800fa438e34001e861a6800620acea400461092a800140801e0b1129c0801c08009071353d8802408002cf0318c08006080037300c42c803204cf9000a00946b0013808033790029a081aab5506c03de0802077161190800e080f521003664801cd1c52c00080979fc00823b4ca802ae37e814000608011c5004c4080120800aed00f6c48006098af670000108030d0c330000a08001d3222f6c801a0800dcd016cb8802e849084007e0800ae701dd30806e08000df0800139013dbd00460800067026598803c08002b30197d080260836481000674802a03719000a808001b14326408180080269f0011c0846008001af08d000803c59dd98002a080002906095480320801b5900161080a808000a79ac88080c008007f73a4c0081080802ec30056b0806408006a30b4c18802a0642e401700802cdb01f09c806ace8fe0001e0800209422acc8012080084100fcc0800808012290014508036,
  0x800f7f018060809e202cb4001e9cc7b800045b3c2000060803941007794801a9d6b2000180471b0011803bf40003e0965f1900001480120800053080007f0df8a1001001fc80001e08293390000cc8090057fb400b6a27948001e2ff0bc060608000fb0d17b0806002eb10000c080083f034f58803a038ab400060aacb800061aba1c006c08006cd0025d4800604e888003c55d5b0003808000b3191a4080700801fb50149a08008143b100004080141b04f48880aa08009356f1ccc80fa0800095037200802c02edf800280800f310c6a38800c86664000442e96d80022171654008c0c9c62d0000048192080022d127dc886181b87b8005408001fd0161e080181e6a3000660824ecf00059c800603d5b8003c080020900bc20800411644800240801ff30d79108066082c05d0003cc8012081831f0005a0803608041bf000c848026,
  0x80195b06ea8c801602c38800d408006ad006430801c080015108002570d18c901340800ceb055ff0800a0faadc00c608029c300e7f080720800abd06b3c482a0085b087000054808008006b904de9480100940ec0006702c600008082238b000530800c1b0848008803595801083afff8026008003d700ec9880f6119aac005408054c5016c8480120800c410015e0806408020b9000bb8803605520c005608003c70a99c08078045fb00048080db1d000ec0817208071330037bc806c03edb40020cd318c00340800b51061d7c80d8080060700f21c80129ebcc8002a0809725001c5c8020096369700001c8006080386f0533a8803c080026b0ba490803c080292100f688805408032cb0034f0802e0801d53011afc8002080022d02a2b080dc08001f30090d880fe080771d0032fc8114080144d006f04832e2f6ec801209bdf18004e06767400c0c15bf400b6080b939000d9080728efc7c0016,
  0x8220c10000a480160d13d0003e0de004001c11b05c00681e38bc00820801bd101b858804401e620005a08168ad0011a4800c0ed8a400600834c3f00008c801c0572dc0014898da4004c145fd4001a08002570230788048d7ef58008a0800dcd00f1548102080296f00148080b449d8280144080b1050003b080280800035143dc0800608025810202bc806808f7069000044802e080031301744880020a84940040080281b00d80c803c080ba5f009c6c805608028bd01202081a44924880372534c7c00de567b9800280801d9f067668809c0805179001950808a08000c1021b1c80060817cb700225080060bf52c006ed55bd8001c0241b0000211ae5400162029800024080076d1c1a7880aa01ad04003404cfa4002a082e10f000678803003388802000898a8002e3e9ebc00360800a81002a00803e081c8430000948060,
  0x22a90007206eca4000a0801645000d388024080002b0bea708036080051b080064d004f2d001208001611d9e80808c098738009a027e64002408123dd0001a4806e0800305579ef0803c4d9e78001608706ff00018c80320529d8030408005cb05670081a00801981008fc0826a01ea9401b452a7e400140debb4002e08002a500870080260809a250091048028916614002c0266e4007608007eb5b2de08014038d38001608002f9403ac48062081dc4b000d488016082b17d000204803c080abc100050480241845e4003804f954001e0350f000d28e346c00105e88dc00440804a4102689c80480818377000c94805808093b5009864803808787a9000044801c080c1cd00924c80fc08002cf16a76c814a080e203001bf080d8080004708000e9585c0100fe080539900126484b402e9ec002a0800fd3002b98805a083111b0006548068ca2d7c003608024af0405c8800c080028d155cc08012,
  0x8000e30a8240800208035a10059cc802208e944d00001880066fbf7c0030b4ca74002a08024b5000d38801831408800f008026dd090108802c08105250001d0808a0800949bbecac808208045af0004388030080095f01fcf880020800137015c5c800403cd4400322072a8004c08029830024908174100002f6924a8801e54c1ec002a06e35802f408024bb000690800e0800aed0c9b54809608110c500027884cc0803659007d70800808000c75e3300802202e4c4000821fa7c0006080552b002420805e08005bf01da6c80623dca2000160800bdd00813c803e0807027000688809c08019a30364c080be040c2c00020807fc30001c080dc08008c3001a2880fc7515f000680800737095b4080040804a89016cc880420816ec50020dc80320800a7b00515080d608016ed00fa5c807e080e14300130884e808010933fb27880187389c8007e0807c1b00037c80543bf3840034077664000808008ad00efbc801e,
  0x6c2968000a084584d00006c801408107cb000f7c80242e82fc042427248400d2080083f005058800e24d01c00364f42d0000a7dbca400426bd408003c08000f108002830245a10056080037172a5bc801e09dd0800300270680006081bce30012f4800c79b4f400700800529393da480124a781000c240f9e40238081a20d0007ec808a080b21f000258808401e12000500e9e40002a3370f4003c08c8bcd000094809408002f5013d64804425bd0400408525c400080800eb10c2d64849e08175f90011c8807e0800449051b4480c00809f3b00074c806a0800f0b0dc21880600808a23006ac8801a086d6f10000dc800483dd2c00680800259009e14801602d870001e080a35500812480f208031c3003c70803c019cd8013e080384101d7a4805808033d3011a3c804208030c700af08806201f40c0034080046301bf9c802408003478a0084807808001bb03b13c80a2,
  0x80156b000d0c806601fb7000340adda800440804df900070080422e26d40048497c6c00a2081b475001778811e0800161080017503c955003243af780054080013d11cda0804c0801a2d026a1880021702640036c3c81801cc08008f501d040818c0800029061698802095cdf800340805f3500bd0083480c27f0025e420e640062a7ca70000c1d4db8001601b5ac002608000351692208016407afc0026aaa9380016081d72b0008f48050275cd4006c08e85fb000014809a03111000560801ef7002ddc80820802fdb02efe080de882c54001a0623300024080082904dc1880901b02680010080023b2933b88012080295d001344801a657dd0031008006d3002b5081e00806341004170800c0800287038aa8803802906800123387c4004208000a3026180802418396800180803b0304c2b8801c1414b000323c353c0042,
  0x800aab1a02f8801a2d042400040801e950277748018120c9c01b81e0a240096212390000a08031c70210e48020080016f08001b109ade500280803865023a3c80362dfe40001201d58c00b4080130d0028a4801e080006d026ad880480d7da800180802add003b58803c080026900bc40802012f200000a02a2c400320800f47001658804808d81800fa0d21bc03e4094065f00000c81b208050e3006e388010080006708002230c5d19007a08020a1063bb4802a08008bfd34470806c081cd290000c880300a6227d0000088010038a48001808000830344e8801808707a500004881b008355ff000828823a0800b5701d82c800e0800257054ab8802a27d364000a25b660000e08001bb092d048018023a4c002417102c00a008003fb17e3d48006080dd9b000780828ac4dca400ca10000350799f8806608014a129079c806088971c000e155cf0001008081df0020d080968411c40014,
  0x8057a100706880c8080b051000b0881a808001e700f8b8800e08002811efc34810c080080f00f834800c38bbcc003801f624009c468bfc04380807f7901630c8022381b4000060721ec000e585268006a144684005a06ca50001a08017e1009664801c229fa400380803b7100b14c8168804f0400400832a890008048098080269f02ff6c8028080010fa4bc4480140801549008494803c08060bf0060a480e82001cc00268ab498001c92ccd0001a080e6630029d48022080158f17098880a22c57f40090096b03d000024802c7985540046281af00050083be1f0000708034080239502a918801e090be6900003c8032081374b0004d880fcb80c1006340ebde800120b31fc000c08000a7025d64802023b354004e022ab0001208006fd24817c8108080051b00812c80ba023048002403bf200022080014b35cea4801851bb8c002a,
  0x8000bf01497c80200824c5900027480222bb8280036c8817c009208201a10000b880c49cf7b0010808002594b3ba0837e08a2ee100006c80080802051000b2c801203b630000608001b700a6b4802408a1c400303126f400461301d0003208002d7040774804208006fd00ede8806a08010af004d1c80180803b2304953c81460802cdb015658804809bb23d000008800a10b5340008053624001608092ab000b288020b9bac800280810523000f4880c20811d3100032c80f00803cf70022fc80460800c0709e3e8800203baec00c60802f4d001cd882aa0807e2b00855c805008095b7000ba4849e14c548001c08029d7005460805408ce36b000018801e0804d2900e4548026040270000ac9ef4c001e08007db12c66080bc0801051009cb8807613857c0048071ebc0098081642f00115480640826819000594801e08002f515c1f880080801a2102b318803c081f7cb000230802a0800fd916926480ca,
  0x8007c90091b080420800b7b1a4a8c802c08043e70060d4816e08002f5016a08837c0e9ee0018809509c7000010801808079b10071e0807c08000df01f2a8800808002dd027ad8802234bd74001818a62c000e95f2e8003c028070004e081061f002d14803007a0cc015602bb88008e084aff300036c80840a4ae400064d9388002602dcdc00a60802ed3002d608078080e0f3002790802c08005cf034bb8802234977c013808004cf08008f9003865003024a44c003c0800665bbd964800c0800d81002b8c801802730c002c080032918cc4c80d27ffd1800f002f40801fe01ab0c014a10e0b801f2080158f0f1f7c80ee0800107015d08802a086654b00003c80360806d310048788024080141b0449d080141a33a8001648201c001e080fa43000cc0812c02455800440800d5500122080400800137080013d1ed0e1001a080556300bd74800406d2240006080022d86a3a88066,
  0x9cbf9400080801a89003eec800602366000287b80d0005a3ab06c002605acb0018408006650075a88206270674004c67a7e4017a900a50054c08004cf784248801a08a86cb00001c803c0804a6b0088dc801e036d10006c0800ae7002908800c0800949565a0080061f408c0022080002f0800083a13071001e03522c003c075f540042252858001e0806c9b006144806e080037703b560802808001b739b25080080801085002500800604b86c003008034370068fc80160801d5d032508804418256001fc08095f9000348807aade64c016e0b6610d000008820a080a279001cac83100801b9d00b6f48072080075100210080480d5750000e080189b00836c803c04253c000402688c005a25cda0001808002e300b3708020058d30001c59c6b8000c3977a00038b1517000ae080c72d004fcc8024072b14001e0c75100040,
  0x80050b0233648038593794005a0558e0007c0800241011fe8808c0805245016a9081180801a51022620805c39d898003607598c004ec42fe000a286478402c405707c00060321c8018a027ce4000c08030710060b4801202e8a8009c0800071023f40802a094b24008a081fddb001188802470f5f0002c02aef8004810c2c8005e0801795000c3c80c613f02000020814543000e54809c09abcbd00001480344a1a4401e80800e872340ec828e08001f708004cf013731032a93e51c011408009fd00d28c8046100002b5ef6c8805a056ff4000c3fb6f40024314d8400780802fc300e3c4800c08001610dabec801e0803ed70024908014039b480064080065505be00801e7d20bc0066080316d042be8800c3f7fe00018080017506e010801e08d6540036080022d0067088014097f627000020802412291800724385cc001c,
  0x8057a9000ec4800e0803ff100196080300684400046d0923c005c3e860c000484f87c00aa882c2000220801ec100107481040803067001e44805808035bf0017ac813a06b8d000243b26a8003c2cf8d0023208016070135fc8080080037307c90c8300080587300595480240803f3b0009ac801e080101f1131c88094aa952000260b05cc00460835083000438800c03249000061a2d340032080064d04c580802e0ad2d40026080029500c898817808018eb0011e882369c37b4000a0800851732768800e019f4c002e080011908001330f705100d2080092fc345e4804208027b90c7f38803008000430800067134b690032080010f1ee1f4802808003e5007614801a080d94500088080460c468c007804478400302257ec00060803605015e88800e0801db300451c800a080040f7601e880440800371106b20804e080050300598c801008016f724ad1c800808b014d00001c806608016e500e0f88202,
  0x80040708004250110050050080ac450003bc8010100000bc16b3c803212b830000c08073030016488006043c6c002481e93c015aa5fc30004801f44000383ec4500064080009707936881fa02dbbc023a68afe001960806ca90014dc8036080000d153a68803008087dd0002b880060f73d4001408047bf000b8480281baf14000e05d998028808046c70462f8803cbadd8000b80c2c70004419b098000608072170037c4805208008530044e8801208007450063fc800208001d3c838908058693000002c3c243801481d8e18004e54312c00200835b4300058c80dc0801f4907128c805a0c34b00032100001f89ee6481120803c970145f88342048354023465af9c003803913c002a080139d020968805a08003014822cc806c06ccf40006080013d048e0080040800209085488802001d3f8000a0238d4000e08011150010a880a6,
  0x802735005730804e0800acf06600c825408045530146448036728c8000280800061030990c018080095900d800801205427c0084080f96100015c8062080236307d05080120468bc030c08056170190cc803408013c30092f4801201a3e80018021888002008002c50161d88010503d18001e08003a101494c80320801fa506218880040803a1f01e7508056084cf730002e480be080152935f2c88012080010d03e4e480360824e710000d880f608181db00071482c6a868e00016181dac005008010a54dab84804608003599cc318800208085f9000f5c8046040158002a08009fd3f386480120800c2f003180808008067cd000280803408025f70048d88030074658006608002cf080049d01266d003e26c5300012080db730059bc80580800101080059f010fa500300a821c01c415910401ba0323400020080023b00ca00813c0803edb000bb8805c08046010167f08024081c80b001a0880ac08000a708000c102247102460669fc0048,
  0x58617400422a4a68008a04222c008404333c0072080148d0eaa788028080a2470023b8809c7c1eb00008080157d026300806608259ab000c1c808e080010f08001a51aa0d9030208014d51dc5dc803a0801aa7023fa0800e0b20540012081ac1d000560803408004c104f608801a0800b3f002fe4801608030290024d881380800493017358826a05ed4c034a08067bd0002c08028356cd0001a0800529898294800408006a3860a3c80300800a850293f48008081538f00125c800408001af0800853008c0500320800d55001358801c08013d50029a0808a08003010106bc800204b1e80076029e8c0012080012574c4d8802c080128f1178e0802a080155f001cdc804e080008b02e4908030457e5001c0080009721861081944d0f1800a803b67800341f59900048852a20010a0803a6d017f0c82a0080062b00536c80661968400012d42ebc001c080029321627c80320802d0701b58080042a9d680024,
  0x1db5400160809f230060d880680805f6300d1f880101aab88000e0286c400240c678db000004802846d1fc00bc6d74f4003c08000bf02681c8058021e1c00b4080016722afc481bc6dd004002c082af430000c4805408001df008b3c8006168ff8001804f408004e08043a90014b480160801b23001050805c084994500005884ea0818eb700234c816e0adec8001a0879db900002c80060804205029d388028080258d0079688044a8bd500004458598006e41497c0012806b28002808122750019c8800810000174e5d08c0060c2acfd0000048018080cbe90002b4801ec8773000045e5d9800f6b92e24001421d01c000c080013308004ff00d73d00a20802911086a688010d16b980164b7d69001ccd1a0a800602c0088000e12058c0072b8677800040802ba3015d50800c5b70580024080289f00cf30803cd2b928000e,
  0x8021b3131980802eac22f4002c9bebec00221b5e9800726ec784001a0b9530001008011ef0033308018166fe00002080469d02fabc8004083632300015c806048e2d400307c745400361d410801505db32800682bebd8001c080158f076b608170080011b02d10081ea081583500059480180805135007fec828804815c015608000b508005d502f341010210719c0216080095f032c70801404db880040a3b228002c3219d0001e099dfc000c9394840012422fc80052080149f23264480600801a7b00c59480080801acf02c26480060802c9301406880420800dff001d24802a02f540003a08008e127c75c80369c2b2001ac080327500bae882a603dd24001c31a304005c25fef4000a0834b2b000078803202344c02e62c57e802a00699780030080e58b000138801a0800bfb10b394800a080071f0082e0800e,
  0xfa7ac001e0800af10036c0800c4ec4f800ec08000116f31f0801c4b7758001e08004c00421359d80044817d90000aad456400061d81d0007e080426100060c81d4080850d0040d480381cea7c0006080d3210089f080580800e1d0c6060815c0801df5011e6880320e1bcc0076051dc800fc06f720002c052978002e6c79ec0014082d48b0008d4801c080406700123c803c536ff40018d991dc002008080230006ac803c0b4274000606c3e000300a1f80001608000430e4e1c802a08000e516140080387a12b0007e0801a400d80803b59023c6c812092479c03ae085bea30001188438489dd800cc080014b080024b0641c1000608000c103a96c80544e1c4c0010092cac0030b34e4c0018083386b000174804e02c4c0003008016071950608068055a90001012fc30002a080036d0ff6cc800e,
  0x8024790068e0833608182470005bc81505992dc012a089dc0000608060f50033b4800e025d98001602c394004403b55400247111cc002408001f300e4d480460801fd305d048801801e7c80018381a980024080283d0193e0809201b88c010e080064902422082260e3b5c0018080025900ae8480b034835c00d604228800a4080058100455080ca080005902b76480c60800cb52321d0801a0801b6500677c80280276540044080092b003ab480100800d4f045c9c80e608069970172b8805206417c007208005653ea450806008201d70004b0804e12a6d401dc08001cd102be480060c8690001608019fd01290c80020802ce1011aa0807e3aca8c00ac080da1500075c807a4c54b801980800b9b6a788881b60239ec005e08004ff288a80802c0301a8038a89bd140006080109d0039088034704e20002a08029a70b25cc80260220000082,
  0xb4594c0050080038f080046900ae4d000412894c00321528a800427539ec000a08003d12718c0801825bbd0002c08078950003b8804608008a50324e480ec0b928400069a1de8004838fd6800420802cb70108ac802e08039fb05e848802608822b900004c807ea8ba500088080003d080013703ff01000808076210002f0802e0396cc00ae080217d0367f8802a08092d7004f4481140fa01401b626ee30005047c6f0000c08196210003988072080cd930068b4804608023630927d8802c083600d000070815a08d26f100008480ae7bf3c0009008a060018607f17c03120800665005e50800c0813a69000168803208c16d500001480a833e11c001608088f300a2a8802608001c908002b304a0fd0024080975b0052f480100800923032424800e039428005808024d70030a88012080011560156c80260ac56990000088016080092500f03c808c080033b1db65480480804f2d008efc80b4082f1df0003c48096,
  0x800cfb0120b4801e08000f1080010d1796d1007e035dfc006e02aa18001608000bf8f7ec480080843e2300032c80068bdd10004e0800167011c0c800a0b52600024023f58006ed002ac00420800251089d98803002df880010db34f8000c080bfa1009ba0800202662c00580800371008a0c807a08003fb07b5f8804c393720002c074e180096080116312d73c8006576af000107a649000fe6c35fc059a022940025e01f814002419c3040042080061f002788800a0800eb70013ec801e0806053001ab880027de9b400b2080000b0800139173401000e08003770099f4802833e034001e080220f000a088060080a3e50009d880440800b93420410802e143b44001e08024bb11dc4880b0081097f000488801c048f60003643d45400240a9f14007208000c72219e8818c6aa0d0003e08a8bcf000064812408009430034d48368199cdc031c,
  0x80042d3c03548014080283d000a94800c08008db03eca48018124a2c011e08003ad00ff908014acfc7800a680910c00500fd91c00048ef9ec00120801ec500c81080081000053124940801e0800c7701ccdc80520800d870495608098be3690018a03c26400fc080160f00e0c481e80ff89c000c2b990400720802dd300a478813c08026dd003de08228096450000c09328e30000188008026b18006c08023c5000f50804808023dd06940080c408049030436c880ea3a167c002408050710004d4804a9e3cf800060d0b04001e0800301555e808018080230900ab10800a08008ad0037ec80024e2a08004008001eb02ee48802008000b5080014b03a0e9005a080067f05c65c800c08000c501f0e48030083314b000064809a0800925005bf880c808010c929d578871808096a10028c8800c0801b4104c44080963573cc0006843fd8001aac23a4003656b5c80040080010708003a904ab39001e,
  0x806c5500a4c4803c0801b31000fb481100ccf1400160fbf700018021180002008125cb0001408012abf92c006a5d69d8005487ada0025863d890043e08c91c02a208027b3001550802408058c1020338804e08006c5006b8480882f00c4003205d7b8004808071ef011dc8802845f948000e0837841000094800a08002a10800305026449002c0804b1300ec5080cc0801dc50c66e880424e3b5c002e08002c5cdced88080080721100ff68801c34d64000140e931800780cd988002808025f90046c880664d92740002084766b00021880103a8888004e0ca32c001408067850002548052c3870000ccdba248004208002650b1c9c816acec9500132d80e54034c41a4a40134080153d006f2c8256057000000c0801981067278800e91a36c004618cb40005a11adbc001a2d7dc8007608002593fc6fc8018,
  0x2bdd24001808036b900cdbc80a408f2d17000034801608003b9004b0080a205b79400b40801e4f120a74806c3e28e4001208039b3010578804808018d9009fd881c25dbd6c00d2080000d4c22a0840e4f821c02ea1bacd0001c12ec5800440d4f3000460802a5f03fcb48026080034708003f500eab900060800c8996166480460801ac900fa80800e08013430034848066080026b0863f8802a08363af0001e4801ebedaf80006080341300115480dc085331500005480180d926c0002080055d05ac708046080028314a8c4801211c22000326519dc007e08042b5004000808208340630006e480d460854c023208003d10573908434035d28014e5059d400a8080055d0191f480020802d7100de38803c082c7c10009e08078080952d001490802e0801849000ffc802a538680002a08b6e7f00006c80848b5aa400140805cdd0026ec801e0466c0004ea453540006080803f0010e88052,
  0x802911001a8c80b208001390867c080ec080b8550078e88034bb0f800090081a96b000de080cc0800b15025fc88014085416d000160827008008ad00584082040e1e7800040859f0f00021080320800b5101f2a480101a244c0108080280700e364803c0eeeb400da0800e210016308090083fca10003d080900841ba30002f0800a1bbe8c00fc0807ba9004f748086080150b000f38812c08002650337408054097fa80048080055108a0e8804608011d7130f748036ac70d0000e4df8fc000aac2a20000c080064700e0888026080365300e2c4805428cf7c003408012d10019a4801808061e100d53c8006080085300cc30806c05bea8006c45588000303ba2a0003c5e2fd8004217bd7c008a08068ff00f57080500800257007f908030022b50000426b338001813b048000c0800aa90468c080260805cbd02c29c805e08003c70041888030080c1e7002c88800c08850730000c0804e,
  0x50d24009608004c10a683080560800dab02397480642302bc00300808f8d00168c807a08005a70161988012cf5c54029807ff7401c4080249b0150bc809608001c1104720810e08015c10093a48210088064500002c8010080004f08000a7081c0d00187c4fc400f614c6280050080c88f005eb880720801f850d8bb4800a87741000122fcfc400966b6ac0001e14d5ac001208007e100de608002c8d5fc00ac080a2230004a48012080003d08000a30826e10002093a7c00780f0d7c005a02fb88000a0806427018b1c80301549ec045e080245f0c5c08802e13d55c002458b3e4001e0800f4d0473888002208e34005270c8000182582884007810dc5400ea0325a802a443e63000bc080019100ae988064234d5000366c0ce40008512354000c080118300362c801e080d4a50048e0800a50ad2c006c080b0e10047048068,
  0x4cd630000a9244bc000c0686640054099a8c001a1bc178004e084a8d300007480043556440056080bf71000698802808007ed0bddc8801e0822ccf000a5c800c080011900cd1480c8ccf13c0016080026b021708801e04c254024208003c7080061700818900340801fff092c10801a45e0e4000608003550ab3d080282786a000081bac90000a08397c00200800e09015404802e080013701cb60805a08001997f95cc830c083387500021c80f202a7d001cc0257e80042080085300cf0c803e08024d90059d880660804e0b00142c802a080009d3eee58801c081d7410000c08050516160006602000c004208034bb000cd0804608002d7008a0c803208054110038e0802a091dcd900001c801e09d3957000010801008087c70066f0805a0805b250002ac807e08001990a7100802610e994002a801260001808ff53b0000108174082825f00020880642e51800036049d1c003c,
  0x8070cf0010a0809a3c162c050c0231f4014408008510162bc804c0800d21809184804401c51c000a10ac880018080795d018888810408035c3026360801c08003d701f4288012080246b000984802c340d540120027a4c0094046e6c00060801d350015d8803001d7a80074091e16f0000108016080260f0c8ab480ea080fb0f00021080320373c4009408062fb00627c82e40c255ab00000481ba139008018608012970011dc804e04cd400008080013d0117108018080041b006c8080c40244c8002008003290385488084080066500511080123d1e6c0048080446f001354806a08001f3759d388008a6bbd8005e0801f4900251480960804813024e1080120801c2d00a26c80f2080b7470005d880c60a7d8c0052cc33a8001a0801d390032bc800a0274500036080d4950046bc801208000430389a08096114dec015e0802f450015b8833c08149f3001e4082201aaa800038,
  0x800c2f2d9a40800a5dc864000eb4671000101dc010004a080023308004cd0192ed006064c514000a08552b3000228804a080045d0142548088080017f04587c80300800e09014a848042080015d0ab300801e746bec003c08004d5037b9c8050027964002a080006b4a5ee8801c080023b0800269015d21002ac0e52c00120807271000d3881280805f0900894880fa01f6d40026094768000aadc5bc002001d0bc00220800ae706f48080c808115e7000950811208001a5080035902855500380800b2d5f683c80e802f97c00844a1da40098087af0b000034819013bc84027208a81fd00005080180804f0700242080600be0a00012080144d003a6480180801727158fd4804c08000e57cbfcc80420802d070205508042080012508001fd04f2cd009e08011ef06ead080361e2564003c060cc4006a0800443003c18803202aa34007008006ad00909c804e08a35f50000a8802c882740002e08004b10165cc8182,
  0x800d03002b50808a200bd4004ed08f60000c08048ef04495880540802fab03c7e08032080b14100613480360801a17000c7081920842407000154813805191c02a608007cd011ad0808aabb11c0066128270002808000b308002ef061081001202510400180b5b3c00320800241011348822c0253b001a00808105000d3080040419b800061406ac00ba01b558003c0808e150004b0802a873294003e3371e000102e734000440c56a8001e08000ef0f87ac8034081fb010004748018081d0f300036c809003284400fc03582c014a080179f15ae788014080069d0226f080182cc4e0000a3c29ac004e2e9ef00026025a6c005208004090b5d4080240800c8300b1788002d5a9e4003606b8d8000648036400180812c7700028480301ced7c02505daf8c02060d3e4004627a8ffc00063abb500018,
  0x8269b100077480200382f40022080813b004320800c0800d8104d328805c02531000840800f0d08960882ec06f75001f42f28e800ca0800061080026b028f5d0032160930002e08001c916911c8018080048b20319c800806b434000a0800dff01062080140951b80064080003b0801f080ec080009708001611f4769007c08007130b93a0818808001c9016570807208042e300f3bc800c0801d7b0d75dc8022080c803001a108006aef3e400ae031bd8009608001852acbc4801a0800a9300a7f8803a0800c9d06c81c806801e74c0024091a86b00001c807e09140000b801adf001c408083530087c8805208041cb033ef4824006c33c001a08066eb0164b080302499500030021250001c021e28001a417bcc00880800083064bcc802606e3380096080863f012e1480244a0aac00dc09038401b60802987015f30808070675000520801ac90210548014080c1bd0090a480fa,
  0x8002b300ce14805208022ed01a65880180801dc5002268809c05ded0005408000a3155358802608004c708006b900410d0034080009d080019901db2d00b40800257020004800e1dbdb00016080008901fdc4803608001d303832880080c710800280813e650001c8800203d58c0108a71c94002e080021d6eeab8833e08009076bfc0c813e01bef0055608006f111ddbc804210008000140820b1f000448801c0d27200012081a47f0012fc8032080018d01bd28802808030fb02aa088044080011519cf408040858e40003208032a701d854804e1ff7c0000a085af9d0000b480120800463b65a28800c08001a50211b08030080eaf50047d0804a08002ab0a3b348042054328005a14135c002e9d35480012831564009e08017950c32a880289f805800141d8210000a04af4c015e026d400072033b2c005e0806f6500ab60817c0800e6b00711880a008002ef0234a88122080aa590046948040,
  0x4a6700038080c3250038e0801c08070a50040f8801408016eb008240800a65837400c807255c000a08012730e650880ec05dd100258080049311140084aa08011ab004994805ed1a7500008080001f08001610d67e1002208010f1001d7c806008005bf0031ec800207ea580006132cbc00a6080007160f780800808009a9017ef08010080f40d0001b080360805a3b00057c803207a98000a6113d3c00320a1ebe7000010804c0800c910058088018080189d039798800208235cf00008c80b809d8f5500000c8036080035f016998800c0822c5b0000f0805a0800949012d2c8002080c149003068801c0805a110005a080f20814f57000304800a08022b700efe880bc0800c07005690850806456001dc08003fb077458806a08008a501ebf480200800ddb007aa480420803749062f9080540488d80058138eb800b6080032b01d4dc803a491178004a080a00d009a6480906361c4005e080029506235880020804f3f01021c8054,
  0x83f2ad00012c80c692944800484d69580008080004716bcb880181508c80076281b4400e0080e68d001e7483e208007c3003c48800e100002b6a42b4801025d61c00500536b4002808018e5004e3c80a2075a080020080d8730002388076080893900ba54809058808400783bcab4022208182c90009d8800e0a2a24003a080025709e928800c080eb5b000150808c0840e8001c08001610372008014080049d2103c88076373aac0002080394d006bd880280804eaf00abd8801a045fd4002a08052b10016d0805408047fb00056880780802197005ae880c601cdec03f408018b9004d64826a0902649000030801a0800d69001fdc801e0801d4108b7c0807008050a101d2e0803214b75c00120806601002078801e0c2a1c0066080015b0264d0800c973ef800280803ec300190881462e2164002814fa6c002a08002a508002c50379390036713e740012035ad8000c,
  0x70c0a400020c4d38009a275f1c004a08001f77f29a0800614b88c00100845d6d00012c80980802f29008374802a08007510046d08012d488dc000a8b38d80008d589c8008e08024cd06d1ac80300551f4001e0800d8701851080180800d0f1c128080380eaf10000ccc6c38006002b0780078080dde90006e8803c08000df015e9080f4027a0800780eaeb8002a08002e3080065b00c5f5004a08006d3610e10804612a88400201cdbe400a2080076d0178008156080e84b0060ec8210109b1400e2609f900278080087116af8081860995e35000014800a080067f003a20801e1e3ad40012080035900b700808c082f3990000688034080002907ff8080e0c5b04000308e16e0004625932c00780800119400584808a04dc10001e3c59c40012080aa57000cf080500d5a30005e08d33c001208001bb04cb308018080015d0bdb408006,
  0x80010d01da00803803c5b0002a081631f0006a480360ed370006a08000d30e4d2c80b60378b0006018c5f00034130c680012041e2c001e1bfbb80056d9e4ac000402ec8c004a089b4002282fb210005e0804e37000a448024042a5c004a0805fbd0215f88018080004f0800137030339001c0807063001ef080140802ae30944088106030a2c004e10000473f20a0846e096345f00002481140f95c4002c0817f9f00120480540801613000b7480160809caf00e7908002b2b34c0028080514901f23c803c9f792c0060080683f016014800e024d1800c6080f18d0004c48012cdfd08004238567c0010081e4070000b4807a0a1380001208010bb07376c80cc119b64003c0805fcf00073c80640802cef0101c4807e694f3800a2080007f080013903b79d00f0080b5a300024c8038080050900683c805408008ad00962c803c065c740060053f2406f4,
  0xc435800ac0803571003c00802c0464f8032402a2e000183227f000060db44c008e080002f0800269158bc9001e0831e8f0000b480085a01c4006608009eb5dc7d08054177e18000a081572d000c0c80060801aad031f38801e080855d000fb48018100005316cfa4805602d7d0002808002e70a5b40801808032b3000f30807208214370002dc802008003b3171754810e0801dc50118f0803631618c00ee080110b006048815c08229670000f080500800b2d00b27080d001c3500192080045d04d904815ca887cc00323ae7d0002e084273d00009c80626060b000240b0f0ad0000088004080013d010e6080b66ba754009c080177700b644807c083d6e50000fc826a14af90005c0800a7f3c19b880100800d0300bce8802c020ec00004080012508002f90104b900362cae4c002073939c001808519d90001fc82da0800ffd3649388374080006d3bf440803408007d3009bb8801a01becc0052,
  0x8352130000a4800a08002cf7373d0805408079cf00de18800e8340bc009608000a308000c707b401009c04646805e20814765002a14803c08443ff0004ac8024c8f8ac0016080094d08bcf88024080427d03873080240800e1d000fd8806008006b9002238800e12e39c004208003130067e88052094cbc00120800761118aa080d2085422d00003c8026080dd53001b10818687590c0016080063d07b0488084086476f000030812208013f300155c82b8715cac006604c81001bc0804453001178802e3b31fc005a08343d5000078800c08000bf08000ef01e8d1005c08ad12300008880280803229008d488024096b40001e080142f117e348084080013324bd84808c116e4c003a029e50001203740401bc0ea41400240801a4d0576cc800c08001a597872c8002b6c9b0004c08016cf0a4b088006084fc0100008480060300c000aa08006537a89c4814208015110095e882e4080325d010160800a01b8ac001a,
  0x81a4c100008c808e247128008008028ed033a1883be7cfa1c0180086886900002480964334d00014080009508000b305d839000605257c004608005650072f0800601b9b4002c6b71e400060800a992f03c08010080392f000960800c080799300fd3880782017080050080010707f618802a096e53300001c80300802b6f00209c805a052970006a9d70dc03f844196400a009aa80300000c812608000590e70c0801a080b3c50030a4803009deec001259e7c800340800fd905b32080aa140254012cc234ac01360800bcb008c8880e602978c002831f3d4002404056c00780e366400241341540036080014b047700805c080043f011eb8805242da94001208002dd7c128080440ad46800a2080dc990029a480cc1c223c005e080146b000c608020067a20002a08065a100032c81cc3e39ac002401c56c001a080003b0450b8805a,
  0x8002d7080089f006c050016080019106ada0803c0809fdf000d688072080f8f900026480240805e2100077480600e0d6c005c21940c0274084849300003c80b6493670019608d1291000024803c2314d40014080161b03892480288ec53c0048754e3c00360806b5701aad880720801e6d00da1c802a080aa4d0001e0808008000b301cee081d20803ba501f0ec80e61025b0002e747a5c001e3684180072080035900a68c8024a50dd400020812a01001d18801e855f2c00e40801609096e9c803c0806781002cec80a0085ee400320808acd000208805e080028d01067481f20800a6301d29883ae289dc4002c0800f5b034e1480220809ef5001ad0803008959c90000f080a408079f3012478805a08a69f90000d4800408002512ae3ac8086080079d0800829002ec102f40845a63000068800c504740002808007eb02ffd08050022790007608c7ae3000024802401fa64002c031b9400103986940038,
  0x99b5000300830a190008f0803a08006df286af4808608004c10bfbf0804608022f70144e481e808011ab03e95c80d808000710725e480a00568d40056080d42f0014a8806008003d1818e188004080612d00117080c20801d99000f7c80341606d40036859ea8009e08116f3002bf4804e138620005e081c4b30003cc801452945c002471884c028008041bd01011c81e008010f100927c800c080038f1282ec802a080004308000e908b51900800801d4b0404d881180801297000ee88350b9e85800046e2b90001ec27f84001a0804adb001b80803a11badc008c0290bc00ba080023908002e7006f81005e0255cc005008082df0067548016080010d00e358801814c7480026081512700057480480833be700084480a008004fd26916c808608718c100002080480437b0005e0800be1006f0c8008515ef4004608006f701336880846dfcb0001e3fd944007e081d51b000f78805c01e5c0005a,
  0x21b70009c0801b0500334880620af66c00a2140cb0005eb6fc7c005a055c200024080061703d00880380283e8000a0aa8d400800802c3500c8fc807008008c3006edc812c887afc01340803a6300d784819c5a38f4002003dfc4001ca64424003210000bf795220801217a1840024059a1c001e0800ec300837880c60815d2500103c813808b5e4d00007482d411340c012277ec70004004fc500006080d68700213c8006080faed0001c880322619c4003c12714402160803c290064d0800a0800c910a0c2c802c0801369209e6c800a08046cf0030f0804408002230e652880540825eb5000b00806c082b35d0009c88012080aa83000794800a071bb0006c0f89b8001808a3d804560279cc001204d6e800360963ce5000024808c08007ed69196c806428dc34001201c0f8001207bc3c0026babb180024,
  0x16cbc0008408002d7295068800e0ae974003a089f5cb00004880444416a0020a08001e71d825c8016080029508856080060803bc3011db48014080838f00206c80280623f4003208031ff001798800c084df5f000160800a024e0400060800d3d0033c0802a08002f508003010075e5000802564c007e0800d1f2b876080400443a000426549b40072087ae870001988098080c3e3003cc8801c0803bd1034b9080360803aa5004e6c807e08001af08003cb031ab9001828375800a808014d50204188162081636100039c82b80803437000b04801e08000fb0106f8808c0809161000820800c0a822e9000008804c8723d00074cdac980258080319900f09880b2080016f05834481340800089080010d2e68dd001240f6b80046080007f0578f481260545d000320dbe8c000c0828b9700022c800a087bf6d00018080120b5a640030080349d00056480365b2c30011608002cf045b2c80f0228adc01f00ed5c4014a,
  0x80090500fb18812ab5083c00b00804a7d006bec821c8e8964001c26940c00840800ce30b760c801e0800713003b408080080006b0b7dc0801008291a10004e0802a94a3f400d4851954008e08000e3080029303a42900265f183c002485369c000405199c001408017e910e2b4805a1b0d90002e0803037033fb480b4080017b0930fc842e48e6f000220800dc7425154801e08770a500015080500899b0007606c78c0002080152b27fc20802a0801dc5000ecc805e10000110800029c20f71004201e53400ce080006b568e7080ea282ee4036c08002b31db0b4801c080217d003654802c060f8c003a08000470c4e008014080124101bff880163893c40048080390100939c802cbaa7ec00220800c7302f28080424f5444002a0801a4d00f1688014082102b00028080120bd02c00820801051003ac8803e1d720c0228080076db4049484380801cc9048c1c800a09312130000188024,
  0x8003e515733c80ca080250700c7388054179d3000e40801edd074d48818e01ccb403ba5fbb38005421fd70002e3a914c000808000e30d2644801608236ad000c48809e080396b0004cc806408310c30001d480f6bae8f800fc08008f90fdc50800856b880000a0982d4001808bf9c5000024803208035d500065880120dd414002a082044d001520801e0801bf70a538c8084311a1c002ecb91c000500802b27001220809027040000240824433000a28803a2afa8c0066080007f08a9a8822e80538c00aed647c00384080044304c4b8803e85491400181d6d1c00360991a000122000007a86e5c8012025168001e08365c30000bc802401ed9c001011a594000c9a23fc00a861eb1c0026080043f007600800417bae8002604dc9c004810fffc00067d81f0011a0800409015f7c801c080019103c2dc803e,
  0x1ec7380048924318002a080017b138a148030080834d00045c826c039bb400168d1c80000e73ec1c0004080118d00c294803e205420006a060e6400620834a0b0001888088080050b3b7a0880a408071150003d0805e10001151f6c5c806c080006b08f55c800808014590019548066251980003a084f5d700015c80060800c110693008026124d840060135ba4002402e00c008206eda800800805cbf000db8836c3ef8d0028205ae740040aebacc0008c8e39c0016080403103bf7080720ef7fc003c0dd514000c080050936e64c800c0800d03002c1c807a07d5d000fa0801f9d00138c80e036df04001e08003fb05c1e08010080e423001f808012080021d08005db009fe5008a0227b8008c080142f08f750803ac2bf44000611d6f000380634c0003a0801c9907a25c803e0800af32c24f0800a08004c10411cc80c80809c1100251c8030,
  0x4df2c001c0805f270003e4807e08014bd0277c8807a082396b000adc80481c17ec006c0800029078244800a4ceca8002a4cc1f4003e3aae780046080045577b41c800824c02c01960801d71031170808c08030fb0189588006080edf10038bc8010080022d04284c804803051c007402b74400720803b110060d080766d6c44006e0801d5d000a788202468bdc014a089612d00003080360789e4017ccf320c01ea080040900460880a40807f1300257080460946a85000024801a17ebb000063399dc000a062cd0001808044650013808036049bcc002008001bb008b04805a1cc9a000b41ed34800960800355039c1c81b608039bf00f76080466c9bf4000808044400462171b8000c0b1660003e6234a4004e6a20280064b2dd00022408bcb802740800f67002430803208d874f00004c8006080139f0edce0804c,
  0x81c920002208002c500c78c801a36ab98004e046b940016063120008a0800bfb006594805c8460f4005eb43be8012c055d4004020a251db00000c84400801c270021748010080018d0676bc800c080fc73000564806623ba5800380a29df3000008800c05c8f0006469e538000e074074002812d32c002608001cf0918b080160e574c002c0550ac001808043bd00367c802e115560001a081b3b3000314803a083eeaf00004880fc27570000180804f19008a90801ac085cc00420197a800722362e4001e09f2780006093d64014e081309100303081220800119074aec818a080c9bf000648801e0a226400022295980040cd54f800720804d9b01bda4841630a35800a031dec800920800cc73a92ec808401e1b4002a0818e0300090880040800de700402080500803a27000740801608002ef00f0b480a4,
  0xd7428000a080de9d001f5c803861a4c4000c08010c900b7ac805e1015a51000240806c0803ae5016608803286f21c00767e21d8000808000df04df98803401cf20002608010e701aec480280800067080013971d27d000208001a300f28080700864c870000608098365ff0028613b74401b0080010f080017b07197d01dc230d74007c08016e100bc94824c080c89300198c800e0800cf7001be080042a32280002087d82d0000dc8076075f48002028ad980004139c2000420800013c4e4ec804ac75dd80078ca9898004e08001af00892480160a2810004a3f7b1400720621c800d208001b12712d480ba080348b007c00800608106af0003bc85da08003cb080050b008641005030ec20001208005d1002bac800c080ab1900572c800a080074b051e1080480800025193bc08036028af4002a0801597001e00801e08403250000b4802c0802ba500055c8036081515100010080840800883001c4880cc,
  0x809bbd001354800a1e0018001a08006a37f9144804e0306e8002e105e9400c60809185000de081280f3d30007c02e578034a0801c330142c4809c0d413402ac08009a3005a048022080b5ab00063080c0080030515c1b08002631f6c001608010bb013f80800e163aec008eaa8f9800540800827d0fc20808a083e48300018c804401b6ac007608014e7009408801a08000df067c6c8010085dee100003c800e0800071080040708cdf9000408001070428a0803623736c00060d7a18007e080454100096c807ed9d910002cbdf118001c1000013080008b6fe3a1003c08002813968e88044080006b0800259087e6100301db0c00042080a65d002734822e4b4ee005741c2af8004a080091d003d24801c080035f00819c800e0820cd70000708030080e7610010f0803408018ad000a688012080052710f3d481880ccbebf00000480286e3c7c004e080f697001788802aa913dc008a0225c00014,
  0x8034bb01118880d808018d1208fa880340800d1f0189c0804802cf70005c0802581009908801008000710800199027a39000202edfc00302b68bc0900b42294000405dce40014c9610400100800065080010f0734050006c155e8004408000c1020bd080040251580020658fb800400918f9f000018817c16e6500034080094f002f588032080cd150002e4800408062e90068048044080524b003d4c801208003f1147e908004ad0b98000608002230c5e2c800e14cd20005408006d301aff8804c026820006008000250800167cf4fe1008a07caac0002080ab71001dd880044318800036473a6c02fa8a98a0012e294b44050808026350013ec80487f938c000c08168c50001148042080003b08a6d88014175de00030021e0000360811b0d003f7c804607ab0800080800641002fa88072059dac00060800abd011a58800403cc00002c08045e3000638807e,
  0xba9340024089119900002c802a080017b3244c080d208b1d310000148118080335f022074821c96be14002a08009c701c3208032065ffc0088a05b4c008c052a8c0064080766300561c817408359dd0005648192080004704f800809c6b0f28000212774400c008040df002464801e0802c9f002bd88034080032b039ea0804a0801b2f0052b4805408000e507669480341349f4000e0800017080002b550221412608457f10000c4800c0329e4001006a20c000e08010a3014e40801e1ef9f40028063474007236e970045c0800517002c2880a80800065080022d044c590080865498001208012bf28a3b48010030abc009258f8e0008408000c508000f103cfe900520807d4500672c801a6c9f80002a28202c001e080ce7b000d308024332b5800220800ab51421f4811408209b7000f0c802c080763d01405c801c080021d072204802a30b6b80098080023302315880240800c730028a08084,
  0x80040701b4bc822e0802c39002580800e0fcaac00245dfc8c000a0804285001158806e0800665220ed48162096158004e0800f47016414802eb296b000562c413c00062808e80076022764012e0801e2f00569080c602366c0084080b821001e8c806410efb4000c2239d400380800d87687dcc801655d52000b6061b8c00a808017a5005a8c800c26c36c003a080110b00bdd883420bdc6c006e08006b9071d98808a0801c4500464c802a01d6b000400843bad0001b080320800de7010f6c80460808af100e160800c068088000c08023ef065a30807e0803af3001a94805408002dd00cb1c83f20811eff000a18802803ab1800660802f0b00269480b4080222b0142148060080419301188c801e0819f7f001e78803208007610c281c801201c7e000102e8900001a352a140054083140300086c8042080010f08001250489e1006608196bb00040c800a0f18c00032,
  0x1cf3c0004100007f643734805a166f6800560877a2f00016c80d0080028d23673c804e08ceb0004e08000a308001613e55b500480800b5d0f4fec80a809f2c400f00803f59000cfc80a4111914005a08137110008d880662e0a6c00107fd7e4002008002bd00e8fc802a07d308001c83bb00005008013070022a08150835940005201ef3c01fec26fa0025a0bc96e9000004824a0800abd8af948802c08003d108468080247d3578004001b6780008180000b1955c8807008000c10800119048769002a080946d001a4c816427b834003a54e478002a08000a308000ef05175d000e1e9cf800be1aa21c001ea6c71000742b5f9800460800089022b3c808c080004f3e443c804608004a9158358800808da78007ecada44003c6ca564005e085632d0000a881928e9e3c004a08008a501f1008018555a9000100801b6b008670814a7d32740120,
  0x9d770007a037a8c019e01d360001e4ee39c049c9639fc0018080b5fd003c6c80060801e8905d1508006081314d00416480b6c29a8800960bf47c02a61ccf0000e42911b8000c23b3600058080007faa691080420801223008acc800e080735b000a10800a026ba4009c080043f00651c805626e468001e02a65c00041fae5c00060803d19005b68800c0914917000030801e0804bdd00750c805c07364c012a026e68002003e85801fc09c570006e02343400128ff6b00012084e3830000348010080011501e1ec80240802597000924808c08003d10053d48076080445100fba0801e080004305439c80360802f6f001cf8808a16a09400180998dc0018080f7bd0011c4807e080009d30d3c8801a080094f092cd481a40807aa10048bc8046080005908000719bf641015208271210002a481f608001fd02be308080080244d03cd908046080539900066c8038,
  0x7105c002a3c89f000660961b4000428614c00a20f55c8002c0283a0026802bc5001b65c1dbc01042046c400cc0f019c00640236ac00420806db700706881ce08048e50007bc80cc026d9c005408005996d566c80e008139670006dc800a080107b00e658808a080138703fa5c800210a15000480801cf300182080185a03d000220830f830004a4801a0436d80024069c50004e071c24007653c5c8000e1c03dc02e27953b803ee023724005027baac002a96f1180052080149f0015b4802a08785650000c0802444cc58003e0277c4004e08000a7064d20829808002c50164d080925e9ad400365fbe200010079e000002080220900487c800a08005952895a8800c083a67f000150801202e5b4000608001150f6ba080f00803ffd0048c0801e08000ef013df48038d5791c0022,
  0x800b1b083d54801a080a29b001048806069f68800e20808ab500029480807f1b54001e080a42700c5688042b66e3c0012080526d0180508012067f84001207f688001825f568004c2ca1200096080044932fafc8024080128f0013448050056ca4003c0a96fc00120824d87000290807808059f3000440804e842d1c018a08000b30eb5908006080010f03c6cc806888cdec00760804d2f03b5688026035e6c00300802a2f00695c80360803b810151708010082c93300075080ae0800af10062f480da03548006d00800617002ca0800e091066f00001c809a080064901e450801208224210003848072080011b0ccaf88008078538002e0ee53c00868b09d000460913a4000c080e07b000f84802c984dfc003630d1180010033d0800380fa858001008005b3014b688002080058f02540c801c08009eb3a5c3c800808000c50637ac806a08008e90093d8801a,
  0x22ce9000fe0802ce305f59480660800e21001ce8804e52df24002e044eb00060083acfd0002d0802a019bfc001e0a9aa00002041af4004c0210fc00c6b8d1a8001e0db504006608056d50004b08068479ea0056e062cac004a0704b0002e080028d00eb2c803c03fd7400503a6e140010080096b012534800e080004f0b0000801212afe4004608000950800137038551002408010bb00f0a88038080357d001a98804e080599f003acc800a0801e2f09889880aa1f51ac00d208f21fd000010800c13f478005a080035b07a5048012080bea90002008030080056501c52081860e851c00541738dc00960965c0007651f594008008007cd14071c800a08001b10227408012c857c4002a07fff800840426c000480820ec3000330802c085db5d0000388064080059f01ec9082ac08013df001308840808008bd2a06a8801e042bdc0030,
  0x2bf0800183f00d8001a08433c70000ac801e080076d820c78802808172b7000858800201cc6400a00239c4002608099ad0006c8802a0800185080040f00bedd00760810675002c58802a04095c002608013c31ff0d880040cd2c0008a08003f559e41c806e4b965003f4026208005a080152928a19c817409990c004a01e9b800d208006830040cc808e080fa070008e880c2023224000a1a44e0004e080025907143c805a08044bf041c70803801e620008226f72400ba1d5818001408105f5004900800608005b30037b480288e5f6c002c61efd400460829e130009c0804e08006a30310448060985e0c005608005ad03c2688024902090004808004694c5320839a100006706f56481169e668002fa0803f370133fc801e08003550886f080300d3fd0001c154c08004e08001bb011b8c80360800e71002190800219b0c4002e11a2100090,
  0x399dac006a14ad2000a408001c9023b28806004071800303b0d38000c08002a50060e08004080179b0372d8801a072bb40034038bec00bc08043ed001d7483a026ccf401760815f3d000bd880845f8850009c08004811bae68802808001df00a668800c20b83000b00206f0007c0800c4100b898801e03414c016a5e866800b42951e0000408000f1080014b02614900360a262400420435d8006602900400aa01af68001c0af0b0001406ed88000a08002b30101ac8036080cfcd000f48804e1c81bc00e40836c6b0006b4808c06199400660800313016c608016195d4400260800e2701c2c8800a19079400e0081698700013c81a20c0ab0020066dc700208080002f1ae2c08042769ecc005001e884000411b194001e080057700a7e8813a081d9c300050c80cc080090523d3c48186080028d09f2c0804c,
  0x92432500001081300800119a995908782080098f003d84804205a938003a85ce84001e08003fb008238807a0800815025b3480460825add00034880020807c1b000ca4802a08093a700d0a080100800061168b40801801a0100030081e707001710802410000435286a88020024658000cd5d430010e065b7c0006776378003609243400060800cf700365080780800511174e008034614658004408001750c14f0820207e0fc02b20811ca5001218827808007d30257c880820246b4002408005770775ec81440807897000c0c80183ea7440138080082100d764802608052c3000ef8801608042b500e844800208011a7000e78801e05fa4400603141a4002a6f1eb8001c0465c0000e0821563000af4800c080d01500038c800614d200001e0804043001bbc801e08022f700a43880580800a7b001db8803e351c0400b80866ac0042080064d006c4883060800481016a648014,
  0xbbf544008e0805bb1008940807e080e2bb00041480660801d53036d0880143b96b0003c08005bf045da88028376ab8000e0859929000044800608374350000a080460429b4003c080023b8f442c8026c2747000227c169400120801b55002238805c100019902b490800c833c98009c0800fad53a7a0801c0803cbf000c78804a26df4c001011eee40014d6b92c006602ecc00016b341a4009608be1c500004880ec01a7500510026b90018a08002930cf26480ae132f00014002de80005208164e9001584802606d3700028080078b06bc40801e08039e503fc84801208007272a8fa08012080049d4a6cdc80240208bc001a080085d369ac08004143bf8006e0821c01000d3c8030233d1c0096092390001608004450086948006044598001e0bedac0044048fa400240800515002df4810e0a13f0005e0801f01001fec8032,
  0x8012bf1929248074222e8c02340800223237974803608007cf52461880040802351006b40805008009230085a080280804c2d0359108026080051721a08480040801d7b0454bc804a07e3c80006080059f146a8c801c0806ac100042c804e344748008a0813f990000cc81f4084f3ed0000f4846c316a64000e7c0b58000a080fbf30013a4805414f01c005408003ad0048b4800603fcd80014080eb09000b808042156e5c009a080fa13000498831a0804423000dc4806a080052711e5c0800208002b308003d701d435003c027b8c00040804465003abc80120800151080049d0352f90008522b7800a2b49b74000c2097f4001c0801f1b01b0b48006089e9bd000018800608d92400500803bcb0017ec800402e04400600800c2f00b8bc80c68274d8002608004eb080068500616d0022087c7030001388038080004f0800097087e390300084cc1f00017885c20a48e0300000c8006022638002a16092c000c080275f03327c8008,
  0x80d9d3000798800802a8f800425b3354015008349a500005c821a15f6000044080006108000a30318f9007c01a880004a8fba5c001804a24c00060804879001fd0802808000171958a0807808000610a7cd080681d12600142080bd5900302481a40816baf00033c80260324f8019605a93c02164068f0000601bb04001a080078b007910804c0c5f58002c118d00006a7e9c6c004e0807e430023708020080061f31835080840cfab800480801f010eb91880a60802fab01d13c820a4b2f2800a808033350037c8800e08013c301b28c806c08016450d9c5480240800f43069094802a103588000c60ede000c6080009d080016102ed9d000c0801ec7001e7c806008003e5715f6c8004080091d04fe3c82102de484044a311f4000360804c6700165c8032278bd000240801db71b1da880420485cc004606e1a8008c08041ef006d0080ba52d9240004,
  0x8003c700d110800e95e664000604f538001208621950000d4800646c388001c080955d00bc4080060822325000e34801a74d20000460635f40008323014004631405800300823623000078804a03856c00f6080077300a52883be08021af000bc4825e080553d005c40803c08a5ffd0000a880420800c310201fc807a057e30001c080005908003d104f99900180ee0c8001a080033b00b84c803403c63c007a1386880004080008308002950236710002080232908a674801e080033d05717080ac0801c2b0af7e88200049d98001e6e956c001208021b30058188052081ed81000264802c08025cf000854801e08003ad004960806a512b2c047a08213f10007f88224080172300e2308046080083f006b4c802c0809b9f000304806a08002411f8bb8801e0800b570035048020080467f015cd480b20dc2d8005442b130001e080010d06573c808c05902c008a081695b0002f880220804f7b00090c801e,
  0x613898009403d890004a02b9f4009425301401a60800095080009d02f2a90426045b4400e4080036d005ca4809c08c59c0004054954004e0803b81029388802a0eb0a4002a6af6b000680434c000840800059171628803608011ab0026b480400a757f100000c805c46b4b4001c080011b042c9c804802a24c001401d9fc00ee0837ad10001388014098c20006a08000e30dbb1c8036080033d460ce080a2080058f00ad34806e058fc0007008002d71de6e08012080bf8d000834800c0de2f400664a3f2800384324e8000a056acc002a0816009000d80803216a05c006c08013f3001144801e212708044408007c90beb8085b603c9cc00060ba4c8002c08010b1003770801c080074b30f1088026373a5c005406dc3c003a4b78900012080013724561c8032080016f08001f7025cd90004589980005008003fd080051b0069e10088,
  0x455b4003c08004e10af1b480c008004ff00a54c80787bf1f4005a7f5a1800124234cc000c080048100481481260c8de0007c691278001206edfc004a2bf190002808009554d9460801e0812fe5000a44801408096d1002144802401e44c033405256c000e1ee4b00004b81598001e08004a3049eb4800e08130cf0000d0806a24e70c000e08005290462a0803408004250db288805001cd4800f608003351f7a34803a243918008c0801741000d6081440803cf1026618815682fd6c008813ead400cc080064915d1ac81b808006550b7cac801c0803037006da48038088dd3700002c800609877ad000020804c080359b0011588044036f4000dc3961c800de22c2840012080b56f00463880360803d9d0098ac808a08293800fc0802051000f90800826e3a0002a08178c3000394801609ca20004e02a894003273c36000e4,
  0xa2a22b0000088006083ce5f00005c80060802383063100808403f628000a03cdec001a023fb001261b5efc01c80804f87001e1c82ca067e4000061e0cd40016080c4c90006188002086991d0001dc80281e44dc00300def6c00440801de100099480100ca14c00380807183001d24800a080010f182fb88030c1ae9800546360600008026b10000a0809f0500030c80da848db802ca09a99c006a08035ef003ba0812c054ca800320801e0703206c802808357d30002c48020080035f0975048106080021d01e8888014080015100f560804eb55d4c001c024bf40020167e0c0036dc28e0003a0800035080016155b2c50030080d393001eb480660c75c000d214aa2c0024080013d04a85c80e00a81f4010c080065b002d3c81b8046ba400280802bf9000d5c828e08006bb003ae0801808000c108004fd04b75100364c1b14010a081ca030004d08036,
  0xa329c0004a071a8c002e08002a501e7b0819a0800eef00127c825608e230009c08fe380036095318d00000c802004e01400360800bdd002360802e0800d6901cecc801a02599000360800ae73ceec481a2083363100006082e208000ef08004e101046500680238cc0022080028701c6988002081bc9b00076c80e40d79fc00240814d31000194800a08005db00fea0809044db40000e308224002a0e3470002293ca5c00143cb17400f003e1bc002809dc8df00000c80020361f0007201a9fc00120514b80030080326b03bfd88186076fac0064080bf7b00030c808c265dcc00280801949001be48048080545300f2ac8026085e5b9000050800c0c2bb8004808015c5000e48809ab1abe4005c0891c91000064827a08174a1000fa88026080016f09f50c80061909f0006a3b0a5400d8080155f00300c802c08003f1016d6c803a0800a310060008074,
  0x2f3e0005212bff4000e0233e000540808c8100f7788060025fb801740802ba30a523081620802d6100a1fc816c1b4ac4016a1b8320001c08a052b0000488014030d00006a4e6a14001e08001c908003b900db310044080069d0025888028087e65900013880844363500008119000000a080163301bc84804408011fb003994800a0800a810020d080bc080006b1fed5880343c087000d25cd6cc005c24d5dc001e035ed800462424b4001a08064c1000e68813c64722002040803c9702d8e880ea081152700132c800e25d638005a04664c004208000c7080016701b5f1004c285f78007a2b657c00c6080748900f93884060809133001a7c800e080020b08002f900afd1001c080178d164598800c4193a00014080afab0001a8803a0800f174b04148084084dbeb0001d480860800463039d90801e039214003cb858ec00340864a3500003c80a4afa9440046,
  0xa0986801865a703c0024100002b3cb7948040080035b080037101329d000c080332b000654803c09827400322c61e000340800a13b91168802408003e5147f9080422b1f1c00e04c83dc007c1d808c02541c471c006005c464003a0825a8002008d628001208002ef00fe8480a607051800b6048cc4012623017002226ef104022e0801d09017d508016080082915264c802a08298b700099080a80800049991380802a0800107212d3c8002080062f05cd5880041612e00024080146f004188801e268ecc000608000a304515080a2088cbd900006c835a32575800120820a400380801b4f129694805453e29400361b641000124fc34c0004c113f400360800a610031f88156080008b08001c1019a6500e6080050b632ea0801e0a3cdc005208054f7016b00805c3b3cf8014831e108013208002e7051e34811a080132d00bd608020,
  0x117f2000280800a21004110801e1cc2cc0038682c24000a01a1f000060880d8500003c80aa0800c110028f080645b4118008a01acc4013abdeae0011408023c5000928810003385801ca083f1210005ec800a660690000208027190030bc80e20802069011148809e08007790738bc8112473058008a08009ef78693c812208013af0018b0811a286dd4001004b354007284f8e8001408de03b00001080160363fc00080894b5300004c80283407f400304946ac003c14060400c80801dc50012ac800459e464001a0800455d8d9c080f0576160000408013eb116d48804241076c00140c074c0028086a9c005c08c6fc052884fc5c000c07641400640a8830d00000c80180801a6901ebac800e08132af002938801203f14c002a0bc95000be040e9c0042080025f0108f081943e01c80150,
  0x80a6f7002248809c10886000602fae60006a07f6d400f80800f5903cf7c8160080be210033cc80020800347008c98800a1f209c00c0080008305dfb4800608c1013000078801e08002d7005eec808408002cf1a2b0c81dc08017c9003b0c82f407a0b402a663b4e8000c0d04f00004397f98008c2a92500034080018dd0a86880540b1f00001a08077d500071c80040576b40054080cf5f000bac80180800d1f00b37c80f802469400580818e7d0002f480720800c73121c38802403ca2000682864b0000a0bcb8c005c2a8c0c00420a0000005e08004196d4acc8012080021daa30a080780d53f00050080609d002a1082dc08265d5000298825609f5d5700000c800c084c93d000114801a080030108912080b80800ddb021ff08080669a70001c022218003c0800b3f3c12c0805a0301ec00500801741003df4805a080d2c7003548800a0834e550004ec8062,
  0x113d5c001e0f712000042d50e800c61289c400240a1022900000c803616015800140ce7d0041a4b2dac001208013d513e4588306a15d8c0046080025102dc00801e080b9630079d4804e02f80800780801fb50d1e088006b2b504002021a7b4005e08025d90034b08036828eac0048080467b000a1480501ec3dc001601ea98005c08004fd06271080100802d61008250800c3c7578002a0699fc008a07eab0004e818a6c004a080463d02c3e080a0080026b08007090064e10006080531d018ccc80842f5e3c000c06a2240024b5fa04002ab0d0a8009c08002a17c40a0802a01f6bc001e08000357df190801808041330022e08012082027b0014ac801a04feb800220801d990008c480301b69e400301c7ff400364116d800500a3858f0000088012080eac5006cd4800a07cec000c601b834000e,
  0xd41d2c0030125604014004904c00ba0827c65000100805a019ebc0108059aa4040608038c9004ef081ce080204700119480140ca10c001c08008710a36bc802cc831dc001c0800d0f002364804e08005270030a880200827c1f000cf881060805125005f04804e08000bf012de0800e08c7c4005a08012af00dc9080280802fdd06e700801a080058f04ac2c801c0809bbd001a34801a08035770093e0801c08044f900049880140807f6d002000800c08002e70a155880fa08613bb00008480f805548c000c08036d10657c480469edc60000608005cb007f44801e08f95804280801c19002f18800608f00c00e80813fed000144803874092c01b408311fb00009c801a08002650640a0804eba9304000408006b9102e348002023248021c0800047080065506e80100301705a00010080a17d00048080204dfe40000408001b10473e8801808c92ff000018803c0801dc5053c10803c42e2c8003e,
  0x80268f05975c807c1a4a44003608812e9000030810e1cac94032602bfb80084b52520001c080010f054a0880860954bcb00001c801276a18802460fab44001608015d700354080180f34b000ba0878b4d0000248026081300f001a5080160806f4d005e8c80240857ee900003c808c08000670276dc82200802f7d00224480327d612000060895e0100006480640800c73001fa4804e08006a3013770800e0d1d4c002e080017504d6b880480819927000528803e139054006a08019ab0031c8803210f3b401ba080032900a50080c80e67d000e40859b8d000038802808008539793f8829408000290b65b080b41cfba803248c0e80001a10064c002a080267b02ea18801e10034c001e085c76d00028080365d08d40028b0cd2400240803be105a924807a08002e31dbb98800c01bf10007c08081bb012eb880ba083c79100050480b408014b120ac0c8008046dbc001c,
  0x82b31b0005e0806408008c37075988018080015d06c618800eb5d7c40012080ba650005c880220866bab000024806204cd2000be080e0f90001448062080bab5000320807c2779680068523b58027602458402fa080083f00f6b8801c08079d90004808048d90e90000c1492980048085d1bd0002b88014322a20005e080291101125c80061db12800620801ab900d0b48028080017b01f08c80020801051014a40802e091123f00003c82300802a2f00062c819e05e47800460a0e94f00000c8072080045508dfa8800c08007ebd72bc080125bead4001a0a0fe49000008805a87ced4005e03ff1800140aa03000460803c85007d1c801a080013d030af0801e9ee73c006a0800029196e00c11a03d014009e08072110065908226080064702c04c81740800d791d9fc480380e77cc000c080118d00de1c8028039864002c03a154002e080007f490c508008080fabd0021408006,
  0x80089b00cb28803e089c6c003a08002594e1608803c5cf8b000480894fa90000c08008080c4b7002a70802e0800cbb04212c801a06a2a000040803dab011808801831da780012058ee40030020f04005408040f9000414804e08001f3015ae080660801ae30bb7f480560820efd0000888004056fa0001e0802033001d7c800608021d7001c6880380800115306ff8808801cf98015608038350007d481e00da7e4003208028ed00dfb880a221057400180802d9d00119c800cbef47400400fe694004e0804bad0007e080e69bc30c002408006ad00315480b43292fc004c08f8440378136914005c1429b400100800d2b0329c4804a1d08f00078080059904df00803611699c004221b3500046da0b5c005a027030001456a698000a1e42840078125a6c00ea02fb5002cc019fb800941b33300098,
  0x524770003c2ae06800288fffe8002602072c00221186f800261563dc00300804739022e0480400804e850095f48014037ae403a208003ad01aba081020800f7f19ec2c80de08024d9001a60824008092c500f8e080340807057013128805a0569dc003c08003d11e189c802a0811d0d000a388056080139f0025fc801610d6a00032082909900008c809a0800f5300af388026170ca4002e0800fbb009ae08054080035b1c4da8807e08002ab007bb48050238504002e04e180000e08017f3186304803c08006a300524c802205fe68001e0802a6505d42c8002081fc990017d8803a08017e10040bc800c46f2b4000608651910000f0806608361db00060c80c608005cf0b95c88020080195b21efc8830005cc380022081f6750002048036238398003613311c0008080035b24cd54801208af76f0000388070541848000c0a9d100056080002b5637c480d60800dd300193880f0,
  0x69180001a0b61a40006c8d4c000120800c5f001f3c803ad49b08000891b8a8002a0d546c0090083acc900025480420800acf2a6b60834c080f20f005fe8803ca6947000140801a7d14d93880ea3913940024046abc00420803ec500e218800c0802395001850800c08000df02ee688010080004f1bf378804e08000ef0103a4800e0dbac0005a0802753000b8480240801c09000b3c8084161714001c0803b4502957480020801459001b80800a080062302e02c802a0802dd30ab07880200808ba3000868805408192bb000d30802405e5980012081193f000b6c83580802c0f0005ac81ceb952a8043a6b09e4004c080055d016cbc800c08002652d821480360801fd300136880380817deb0003e88012080e8db00325c80540815ad9000664801250a3980052055fec0026080052f01493880340dbbd0002a086bbc00500829f3300034480760800c6d0266708044080138b003458803c,
  0x3a5a1400b4081dd77000084800801f7d400280282e4008002ce9c002e08dfb3100004880380e4278004e4adb3c00722eda08001e0248d4003a08002770800833006b5900120801f7b00e27480ec0245e401e408061570012e481be0803c8900cfc881c208006cd00f27483300800e7500ad84800408001b1015d2c80440802b3300070c80280d691400480812f8f0011dc800608005bf00dae8800208037f1000f9480460806e9f00913880080800209007328800a08a264000e0800f31042cc880040806e170055e0803c0811c3f000108800e080009d08001b716301d003c153c44008208000b5044cd0802a08006df0800727003955006c0800463007284809c3fc23400187b1cd4014a8861580008080298f02d2f8801e5174bc0004025df40024af977c003e0801ba70024b08046235a940150082f5a5000144803808001510533e4802408001619c7264806603496001182fb7100258,
  0x1a2518001408e79250000108024080082900be1880042c5e00001a2929cc0064080299b00273c8128080286102623c81cc8604fc002608007cf0021b0801e24ad2c000a08002dd004f80803808017f50017b080606033d004ae305bbc023608009c7008678802208005db0294e4802c08016070395ec804c0800fa1589fd48054088b5d70000248006350fa0001a080760f0027448010081adf500030c8018075da4001aa005c80012080062b00388c80421c06c0003c08052db002b18808801b55800180800fa300139880ba01e83401342b3ec4009602078003ea0b6e5404120b3898000c08676250000308024082791f0008e8804a0bae0c00401b969c004a0800067213c808030088d60001c0808a190006488006082189900105c800e0847c00024084f903000058801c6de3c0002001ca00004609b35dd00000c80621de2b0000a,
  0x9eef801080800151080022300eec9419452b95000a02601f0019202763c008408075a7000264800808005fb01c69c80120801ec100f7f0802a11380c0004044904001a032140004008003e520004080560800fd3003dcc80340808e7900081c8056080009701da8080fc081b0590003e880120800e6b03ce8c800c2ed524000408001af035f7c80261cf7d8003c08d880f00008080280800b9b018b70817a37385403fc08008db06d68c8252026ee0007e0800a6f002e2c8020080008b065dac80303b7ff4001e08013ff008408801c080038f013350801808004933a40a0801a0874dd7000034800c08027af00193c8090027e6c00180bc36350000048024acd56c0024080fb3f0051f4802a0804255008c608010095f40007a0809fb30002e4803c261524000a080043f0864c08014080007108000c702da79004608000b303bb8c8020586454000608f6c0002a72c98c0030a60f64000a,
  0x8011d702ad44804808002f5063f0c801208137b9000a2080381868f0018c080697100b2b881e608021410008d480300ba8fc013801dd44001608a630003e4856b40004080254f00435c804803d4dc00360800a490f56d0804e08036d1000e0480600ac95c0036080032b7eff48802602c9d4019c203c64001202e4a0003c080064900d728805008b7f370000288084081aa2f00178082860d3014000e5f68180042080a5c5000e2c8004080fc7900039c802a08028d501924880720800fad16c3a480425c457000080dc400003408008ef005ad8801e0e47ec001a0355480064023fa0002c080072701e6c880a602385c000e08001f30174e0801008018d916f080808c08002ef00db38800a15075c001e080045d0333d88078080101f018fd8803627524400802ee124007608000c50dbab0815808fd9eb00002080b80b8a70011c080c95f0010288328,
  0x19daa40040080565f000d2c803608e162f00003080420800a2101530c80420806d7f0034388056080059f0ddaf480460801d2101fef0804e080058fa46bd4801e019cc8006008044a102854880440804c4b001df080ba080029508003770061ad063a22ab380006080832900221480480841f1100047480e4084a4ad0000e48018c6fe4c003e0800a13196ad8809c085fc00028080279d045c90804408002a1009b088034080097100ff008014080385701a7e880401062a8003808001e7013f888094080047f19dc40803e2b951c005a08003a901405080220c72240056083faff0000a080184f13b0004221389c001608000c10374408026a6e35c0078080349d037424801e080b99900020880121b6f04003608000bf08001c902c489005204c08c002c09515c000c080035f531664804804b25c00881266fc002c08202ff00041c81600831e4100098482a20808ee70005a880640800fd31913a080aa0800c83008a64807c,
  0x309f0000e4751fc0028083aa4500006c80240801cf305e98c80ba080005308001750ab1c9003808e0580004080b477003030804e154494008a0806803000960804a080059301362480c617440004da2ad024029875efac0018080aa5d0004a48042080016107e648805608001b71dc1a480c4080071fa48b0c8084080290502960480780800137016fd480123de34800440805e45014290800c080adf3005cf8802a08c5f8100001c801208000e302350080220a284c000e0320200016080062f01836c80ea080bd9d0007e0801aa82834009006037c000a080259d002b08800e080033b03e0fc8006c963d000060807d77000f1480727593a0007804a89000c4080d0990043f8821c1d8e900062080715d0107448450355fdc00e80d2a5c0018080ad65003a44801a080759700cb3880820831c7900033c800e57ef380048399c980012080f4df00049480045e73340020,
  0x1e696c007403637c004608006bb00729080fc0804c0f003d6880440800653126b90801e1f2e74004c11d7a401bc613cd400f2080b9ef002260817e080078da4a0b480f0028fa401c8056ea4008cca5ab4011e080285d0116a081080800d3f0c66f0802008046cf001450804e18be0c0048080082100445c801202c540004208010f10f8eac80360a487cd000010801e0aa54c0018080018d01213c80e40804b650003d48066080005308000591db8b1002a080141b0046f4800a08024fb0beae880380800fd90646b8800c1d87e000280de450009608026dd00ef0480060800b470120d8802a08177b3000dd480200805411009f44820a0826b2b00011081320839973000154850455cb44001008004090d3b6c80720800c0b0b3f408030080010db5dca0806c082b73b00007880140800ce501432080c60800b230016dc80280800407a345a480860aa1f8002812e4780032047bf4002a3d50100040,
  0x8a95df00004480040800fd300123c802a12d7100038080002f0800347159501003a080ac93004c14801a713a2800580800f171474c8801201b15c00185f3e5c002608006fd00b488808808002cf0396a8809c0801bc50b8140813e080357d00ff0c8066080de77001c38804238fff4004a0800c3101e220807608000ad04cf8c805011719c009408005fb095c7c82a875e5cc008a080019908001a3017b59000a2bd994002008036cd00e45c800c080132d309b448034449e14000e08059ed0005a880969a532c003c080094d003bcc80645f2824005603c7c0001202000c001c023ba4000c0804e9b00048c80660df80000383caff003c008004190f5f50800cb4dc4800240802dd300ad9080a008779f900003080140546b80036030164004601c4100024094ec3300001880140317600070080049d003c0080260825940052369ed000180800293047520804e,
  0x4ad18001a11468c000c152354001c08045d901b6b4804208009050075008008080084102ad3080645903b80092081077700010c8010080064700f90c809c6707dc012e08222d70000d08198081fcaf0000a080580800071080015109e4f100365c16cc00060801d3f03082880ae08000c5146ae480241402d400180800c310019a4804e48b2c8009e0c6eec009a0800233435c4883900800f47123ca8808c094db3b000020807e080359b011594800a3edff0000e02aff4001e0802b4b059978803a0800199273c5480c0082c7d90000e48030347154001409360930000348012082e46b000118801c426f6000e0080aa57002e60800608087dd000bbc8042585b90003c01af4800220801543001674806808006df00394c8076022128009e8d619c01e621d150036c1458e8001c08011c5008f408002094bc402440836cf500021c80200fdf54001208000df03d8b08102,
  0xc09ed8000a08001df024e948056d056c800480800b1b010108801e0801ab90160e4800a08006fd25e108804408002cf1c03308066100022301b3dc80fc08005991c8a2481fc0805bd502de4c80fe4748a80120030698015c01b3a000280800e1720931080ae08029c300770480180c348c01dc676a0c00d005c934004202b128005003345800600dda28001c0801ead0023708092080dbcd000e0c801833aba4002e08015490f336080d81b66f000860819fc9001bf480a08fca840014cda36c01260800949002090804c08005113366d880180b7348003082d4a80008546dd80034080143b02a7b080c808000490800647060e0103b80800f290ac6508092080fb93003cbc80d808157b700012480940872c0500009c800c01c0a4008c082ad570004cc82400806421004a2480cc078fac01020d53c8004c080076d1e9570800608637e70001bc804208000170800053b16de1000c,
  0x800dd5004f74800c070fa4002618f3080064080002508001a309fd81000e2c6354003008146b70016c48016080181d01fa888008080f359001a4880c0720db8009a080026b0c12fc807e0800e6b10552880088bebc8002a082cf5d000074807e080091d108da880961c235c002aac0ef80070c35b3800ea6c89c4005408682c900002480aa08010f1001598803a080bb610029f4800e0800095018d1881261a18e40054080206901108480160455b800c80806fbb0055b8804604e384022e7cde20007808505e7000030801201c32c0474088a86900003c80ea09118a7000030800e13f0cc002a080051118f2e08028080002516fe908044b00c38000608005170cec9c8018089ae9700001c808808000c7126e64802601c370002808003371162e0805a08007d314448c81100be7bb7000004803c01f9e40006035d68000426e500001a70b37c000c0808153001534801e,
  0x2ddd4005a0d89780062080157d05023c800a02679000060800d8b00447c804e080227f0cd33880f20f18dc019e0315f800160800a1f1cc26c80080808b210039dc802802310c00060800ae51c73d080360801fa500fb4c81220236c001b003836000340800fe908c4a8802406a8f000546dcd280012080004758f764c02a2453d000480802db3013200827e0db38c0012080010d1347a080280384f0007a081572d000ddc800609da54b0000108016035ebc0066a1c7d8002408004a901755080480800b995b374080f204810401fc07443c006c0271d4001e08a16230000908048031ec0004a0f7084002208013eb0012d880201fd6780012086c7b70000348018552de4003c08296b900010c803002038c06406d581c00860806371003170805e084c8f50003248024a61b44003204d9380024080195b001cc0800a,
  0x8001a3cfc6b4801e080032b080059500ddb900020800c0b0019cc800c06730c004e0800b570059c08066080005332054c805a08021fb06d540809a03e694007808001df02543480600b8554002405d8f400200e11ac00420801da5001b50804c7b7128009c08005cfc85c8080840f0768007407d030054a0931c6300000c80c00da8140170080005308000bf038a5d00280801a2100093c80062b2e40001e080071f04c6d48006d4fb68006809cfe0b0000088016171b6400504c8b14008e0800aed03e7c0805c087dfed0000888022d481dc002009b51eb00001480a20807c930032c08010080091d073620809808009ef003250803c08001a300dd18801c04fd40003207f0fc00061563d001029ae38c02e20802a01008e5881da6315bc00180807b0100365c800c1cedb4001c3676ec00b67d56b800220800a570633fc800e0894980010080109d012f188006,
  0x4c428000200280400024a7c0f8002a080800b01502c803608002d7006688818c0804a810029e080e4080b7cb00a65880a2082965100017c80840496dc003a0800d2b5a124880481666f8000608003c701f53c801a080582b0004e8800a092e5c008033415c00280800071038214841c0800bcf0903748064046734004247b9e0005a0800815012084801856c52c00420804c550043f8802008004c10227a8802e086212b00008480b4080033dbd8f7c8054080023908003a100b91d008a0800359080041b0052f90026091e8f500002c80040815f8500015c80788c10fc006205a4100018038c8000300800dbd511fa081320816af90017a481c6215790005c0800e350531688018be87d8067c0800071080016f06dd710002084e01f0001f480460800a99089940803608030d70058448006080467f000d988008075278000a080035f01af1c800608004091c01e8807e08023c9000654800e3b5300006a068394003c,
  0x8000f12d687c801e670ce000a2095ed4006208020e30032d88118080153d00442880780800de5002358809808082f10021988444080e93b00010080fa0803ba7011b2c800608002cf1d4300800614c844000e8a0e380006080040916a45c800a0800f07002bf880ba0800b1b0bf8ec8054092754001e08005d50b9760800801f790004610184400480b6acc00321f073000ba080074f00698c802219e91800380e27480004080109300b2e080080e3c50004c20e878001e0801d4b020e44802a084f1ab000078805403e64000d8080155f000ff0835c08150b50002f880820819c810001a48036131538000e08070910023a4802a66a91801ea083e76b00003c822a0812e39000530808862a84000801634c0000a108924001e080531d005c70802408e49f50000188008919a980024260a1000220801cf900267c802a0ccf1800380be5280064,
  0x463780002a1a0b1c00dc0881c0100012c80080801a6b0009f4804889cac400180809b77000ee480047c0914001e08020ff065760800c0847fad000258800e14d644008808000290800043d7436d002c080010700e5cc801208141c50002e0806c0221c8001c0800aa9012f308056b7c164003c0801b231961cc80060800167011620803c08003f500534880128cacdc00ac08018d70021fc808c08f22e50000148054080e6bd00610c801ed9871000305b0f10002803324000f20bc7d7500000484de09d260000c080f5210001088006080d2e900084c801409eecc0036080109100bfd882640801d53006260818404b2880110066dd8002808000250800265126bb9003c08002a500bbb080360a9a04003608f624700001880265801ec001208001bb1d520880040801a1101c620802603b0ec001c08004690800481003d8d004a0806e030037588010080009507ccc8806e080030508cefc810e081b551000d10800a,
  0x10e4dc001008009d9203bd48018034494001e080040907ecd880060800757006a7480180800b51ba9da4806c0800b93085aac815e2782d8001e081c2e5000424805a08059990002f8806408014450b1e40807808002a100eb50804e08000e904c794c1260232680074055e800010080310300c36080060e057400480500ac005a08038ff03cb7081040800fbb0a8578875418b8e0000e08026c9001da4801e080020b0091d8805212ba3c008a0874a7d00003080560815ccd000134802a0b86f0001c080aa8d0001f8800c100003b0726008030925da0001e4619940050941b84001608006f1003318813a0804c0d000cdc80589b3f4c002a2f56e0004a080155f000af480841b0814001e081a59700020880300612c8000a08001a301ac0480240803e8700174c80920809bcf00327880e821aa8800ded651d404fe08007bb0aa16080263ed58c0046080010d0811c88044,
  0x80074f2c101c800c080107901b1848036032a40001839c950002eacb92400124821300098080114700cb60804e080748900d694804208006bb5804c0807e07cd74004e080033d06368880120802c770956b480a20419c00006af877c01da0800d811f4d808078071c3001900800dff021690824e585c74021c081b9790001348184080035b16c0ec8018080246b058d4c807808e4f130000548006080013d3c8a4880140803871002e40802802b4d00012510e4c0020080049301fb44803408008150143dc801408001fd007084806c06089c00041bdc2c008a08388db000048807a080628d00af54803a08159b30029a0801a1bde3400d836e974000a3feb6800181182780036712cec003e080043f9be27080cc080431f00bfc8843202aeb402fa08006110828e081b4080092f163cf880bcc96740000a08002832e82c4800e08009e37c4990800a1000047053d3c8014,
  0x380d0003c6acf380024080108519f2f0811c084fc800d2096795900001c837e0b69f8004c527fa00042080083300a11c80422b3248002c01fd8001b6080085f001ad480a808003b30a6d74800401a85c000e02d22000d613ea44004e0b9208002c01e800002204dfc4001e080043f05b380800c08777c1000078806608005bf01cb6c801e0800fb300a620802a0800829016d7c812008242690001d48008080078b00f974801c0803e3300960c8024595ddc014014465c003608003a900461081380800151080033701b9e1003a134694025e08043ed03b2b0847a04d88c0120080048b03a53c803e03a70000300805b1f000a608006066284004009968fd00000c801e0bb6c800320e114c000408035dd004d64807408b5cc100001c807c08147790000cc80a808000e91594748002a4b6e80030550b68003c0801391000be080181b08900036,
  0x8047a5000b248256080003d080075104659103440803dc10076a880520814a29001b6c8012080109d4b756080603b57a000c201ad5c00101f587c01087f1bbc014c080bcff00611c804671680800781085880050080008b1574f8802a08008e1010d84800a08022f7000f3080080807bfd00c0808046458724003c203c1c003608012710043b0800e15775c00423bb3d00054080116301c0788016080017f014b2c80f20828dab000c6880700800e873d49b8801425ea30023e0806fbb00051c804a0806e7b0005e0840608009fd1081ec801a080077901eee0802a08ba31d0000648004830f94001e4b3dc8000801e538005231bbdc002408026cb0245f48200230d6401f20412a800520802f75001ca4804408168d90004c4804e0800c7300aca0801e08068d70003ec8004083f0e500015c807e36bca000540800a1f002f88802009c2197000008804c080008908003130367e1005a08027ef002544804e,
  0x8021fb00139c8046080033708003470056b9002c0257e0000a082a71b0004d4800e080345500bed08052080001d0cc90c800c0827afd000084803c080008306a56c802a08003ad02ffb8807808600a10000d8808c02a6a00042080df330012348022080305b0036a8802c080116f01474080a00804b6d00180080c00800095095880813408001eb038bd88010478a580030036d3800c0031488003c1060e001ee0937b3d00001c8400080d2650031d4814a422eb0007e080ad5300035480325c3770000c0800a973c2e18801208268c90000d4800408004bd041ea480200804cf10368b48010080083f0cc204802c5ee3ec007e748538006c08003ad005b008046080025102dc0c80481d3ea4000e08023590018c8806c08000610659b0804ea919ec008208024af0087f0803208000d3080024102e2ad00160440400098082c03900053080120842ec9000284808e08008bf3b6df0803c0823dcb000a0880540801885050430801a08e076100004480f0,
  0x57734800c0080c0b30015e88270b5914800960802c570010ac835e082d22f000780806c080a6d500091880420803d730623c4800e024bd8000c08039bf009fb0800a022ac400021ea23800a20270f4006c08002090399348016080610f001f50809e1e35cc00100821e2900018c80180494c400924023a0005e299b44000608004cf007e48800e21a0e4004c15f96c00540806e77019a048084081421f0001d48024126a74002008162d1000a84802e024c9000de08007cf001d4c830e0800f2900a55881680801ee30ea4a88006046aec0042a11848005e4dc3640014080044509a42c80e20801a7d0846f0835cc64c480090080023905b8f8802a0dca14001208021850a7420800a0801b31004884801e08016190024f08090081fb7d0005d0802a08012fd19a694801a09c518003408000a707d040802a03c8f4001860a9440014080881b00028c8048,
  0xa0352100000c80142390bc00040802e3900525c806e089c64300002080d808000df07e5f081720a8f540206208e8000b20bcd54005c0929c4100001c800a08239110008108032030014006c0806b410157fc80040c94ec006e0800a9f00287080940653b80030022d5800085807a8004c080015b00c900801807527000140802aeb0127a8802a161df4005a08000a309182081a42cdaa8028e482d1402a608040f701625081ec0ec128001c0e38e0001e44f87400480800b7b6c68348032086e425000130804c21eb98001e151b0c005c2a866c000608016970030f8811808498a30003788078086cfe90000a8800e0803f3b003e7480100802b3f000c84803c0502d400060834a87000138803c0801ebb148a408036d334c4006e08243cd000148800c01bda000a008001a5024ae0804808031a900d8f0809608012cd001c8c8102325aa0014c,
  0xf8214005008032a700292c80700824e5100032480fc051b4c00080800443007f64806629f12000820988a4013465626c00880801df905e85480ec19387400220c0c18005602956c005e08004bd0034208042a1784c00620808c8f004988804c08025e10b5ec0803e0802b99035aac801c08002f901580480540803afd046b2480a208001cf01056083fc081399f00349880242030a0006815e9f0007808086750029608004759d68000e08011a10193b481141dbed400220807415000b10801a08018d702de3c80f4085936f000084807e0800d0f0138d8818208002770396dc801820d8e4002e080004308000710baa99000e0801bc50042d48022080063d008ad8802408008050063c0800e0800a6700190c80d208002bd0cbe00802a080033d0302fc8012080187f000d88800a84d14c0006119b380068080040901a94880302f2678000a080017f0191f4822808110e30024fc807825f02c02dc,
  0x571840016486d20000807d0f0001241a854000a080f0a3000b88801a08016bd05054c804e081e79300155880065458fc001e0801241026c80802e081f7d500009c80500807b37005aec807e01e758000c028570002a080029301335480726226d8000a0837e250002c4801a0e74d0003c19c528001c04ee4000060801da5000b348078a8099c01140ac3ec0224286034008a080015bdb0ec0804808040f90011b08100080124726817080980ed8000018080100307421081025b441404181a0a5400300801a0303d0bc80480803d0d00245480120876a800500802dc7082888800c0800b5d03c190802208b80c0024080067f00b52c801219b4e0001a0a65bc00360800989001e808042081e911000094800a02f2f800540800257059dc0801a03a2ac000a2263f800141be290001e0864e5300002c800a0801e010718808006,
  0x9386a001500812c6b0032408002080f8ab00071c801804ebd400c459ed7c020c2e3c84002808001e7080024b009c85001e08004b100d620803c092328007406f400013e10bc940528612f0400245bea0c003a18ade8003e080cb99000484800456e5840018080044f2085cc801408d22c002808629890000248074703acc00040c2e8c002008395c00420800c6d0072388004080010103eeb0801e08042e3010494801a08066e3000460801c389418004a0802cb700a8f48042080035b559750800a02250c00320807c810004a88022080073700b3dc801408df5b9000034801c080085d01163480a23018f0016808274e5000ba081b019a940000e08086870025248610afd37c002c03017c005408a98c0006422d28000413fd70003e47219c000c6def1400600800a1f25d084800408041e704436480200f62140024,
  0x80085f0079cc805408056d500853c801851ffd4005208014bd04ef48803001b948007a0813b0b000e24810809563c100001c80baa7459001bc022af800a80800293014e78801c0ccab0002a07eb7c000608000e9082890819a61d594000608046090006d0812628b074002e0cd54800b49728a00006080894500b0f4803c0815d8500120c8066103b90000c03a2a8003608def400480800649abf324802a092898009c1ffd7000d20800c6d08fc4c807e085bb4f000270802c213898002e51f7bc02de08c783b000020802837de50002008053f3000910800c4f6bf8006a080160f0ac6a4803c08009c705c43c806808024a10571dc80de332ea0033c0800a6306fe48806a0801073008e14801806e184000808001250443cc801ebde72800940800907004ad0806609082e300003c806e080139d04a858800a080139105e68c8020080a3fd000224800a,
  0xf3e8c00100837ea300009c803253b41800602470580094086daf50000908110080094d0022d080ae068044001608001eb05dc78809808015170e15488048b70088001c0800a67619ad080660866bfb0000cc83663f148802520802e970057548092080dc39001eb0801808013eb0018a0801e01ee44001e088d6d70000b8801008029bf000d08803808002a111a4b88084b1c07001f0130890006008000ef016e308162081fd4b000114802c08008e908153c804e02b8b8001c080db67001f8080200800d01006a40805e08000c70345b480600489cc0008080114500916c8006080017f080022300c959001e080055d0037e4801008052c302f88c800e0800c5f922450808a02ab4400580805077008d54803233141800660800337010ec4804e0801e171458208012080fe9b000284800c18a04c006408000d36a395c805a0801cf309d0f880081f7e780006080d0e7002a7480301c57cc020a08b7b2f00009880ba,
  0x288a800200803afd067b888034081b917000270801e0803941000b648096a0c2180084035a0000260817e7f00043480642936c4001a502d38000a0804243000aa480380718fc001c19011c005608068390010308010080150b006e1080180800b2302910080780803a51047610800630858c0024080f697000924802a080d195000978812c0803067002c70804e08000c503528c80120802add0008d081280ef800021a0bfbd40080075d64000408006bbb255c4804ab9dd300018080c047000200806a083767f0000cc8002a452680030080388f004898805a383a44009a08041bf012420849a08009d9002b0c809a080e6210019f880420517d4002c12075400222363b8001e0800cfb0011c480842ec5fc006c2de91c000e079760000a080016f2e581c803205033800602f60f800fa080006d78093c807e08039cd04ea088090069c48000e,
  0x8001cd080021d07af5d003a080170900d72880723fbcac00ba3f17400098156830001609cb21b00000c8006040038000c08074b7000540803008001df02d5a080080800fd340e7d08004080016110b0488050100001308000bf18ce19000608007f70abb2480782c2484000608002332316e08018080c37f0056f080d60823575000504804eafeb28009852739801fc0bbf80027839041000060e3e9c00540802185052c0c817208041cb00307881460b1934005e072750001a0800871008474804c0b58cc006c0a5e9c700000c801eaf03b0007e1268c40032145d50002808073c1011a6080380807897006e90803a0800097081e7c802a080064d06313880440801feb00f8e080121eb89c005a04b0280016082c74003c022a7c0042080151f02b26080ec08118b500029880a8080857b00488881b60801ee3003afc821c080159700e3e482be0802c770008a880ba081f4990008248046,
]

theorem S0 : RSFrame.seg 52065061000000 52065061997642 0x410400000110501155000114541400454410454410145155040051150415410015514440555445011455511411451404011551405551410450450511555440451551551455455155551455555451555555555555555555555451455555555555555555554551555455555554555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555515555455555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555554555555555555555555554555555555555555555555551555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065060991808 0x0 D0 7644 = true := by decide +kernel

theorem F : RSFrame.finOK 52065061000000 52065062000000 52065061997642 0x410400000110501155000114541400454410454410145155040051150415410015514440555445011455511411451404011551405551410450450511555440451551551455455155551455555451555555555555555555555451455555555555555555554551555455555554555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555515555455555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555554555555555555555555554555555555555555555555551555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065061 * 1000000 ≤ n → n < 52065062 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065061000000 52065060991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065061 <= b) (hhi : b < 52065062) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065061 52065062 RSData.cov b hb hlo hhi
