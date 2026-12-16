-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999770
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:52:32.676943+00:00
-- url     : https://prove2.me/submissions/9004e8d4-4d05-44d2-9284-57060ac65b1a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999770. Every even n in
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
  0xd04f4c003c03b7e4002008008f90046cc804e01d9d8002e29fe44007422583c01bc19f02400280813a590000fc80aa08fe18003408000fb4624e082e808523b700015080182832600038517210000608054d102470c807ca41594000608001b11559a080625402d400840300d40270080068500877c815407b8c40008243f8c00109ea29401140922ec0072080015b080084100d411000208dbf85000014805805d6b400205c0e7c01d408042550006bc8018080e35f0015d480120325a0000c0802479002a28802a0b50dc005408003f105f54c806a080063d0057d8805420ff7000ae052f5c00f60801393001f08804808001af5afd98801e08b95c004e0800125038fa0803c039768000e08161230000c480b23a86a80068080867d000b78801808018a7000bd8805408001c1010600803a080451302394c801410b5441636,
  0x808441001f60811242729c04d608002ab006a908028100000d080001d18678100180641d000260806ae1005f548060086e17f00002c80b81719e400a80814917002bd4800e081f84900059880300205280058180b2800120800e1d00435c803e13fad800161942d400c03b72f4001a08019511c33d8801c0229e000180ef8b00008080f0430028a080300802ccf01100080c4100b4800bc0800df3107f0080a208003c7013c4c86c00801ebb0a621480484974640018ba28fc000a08000fb37f96880240826621000120801808005bf037b30800c080038f05cb98800c08001df07af40809e0e9d2c002208008cb006b4080540800acf0368b88024042330003c082a33100022880060275c400486d20840066080fb17002190809c08000830befc8800e08058d300120480060800d3f00e83080120575ec002e08011a50132f0806299c8bc022c0800029233bd48042080080f03c330817a,
  0x805135000c648058a8531c002401ebdc000e1ded80001008481450001208036080016100a65c80200801b310013e48006082646d0000c880303520b8006608012230035848076080df870001b0801e08055c9002ba4828e0802a7309bc288092081faab000964811208003cb004710801414b52800580818f2f001338800c08000fb041400800c08074b100733880260816501001f1c80ac047fac04220801cb719c6008006d6bd1c00047a022c004e080bc1d003b10804a08005cf006e548064080fe4d0000e4801a0802dc70286408036080103d001c94800449b66c005051fa9c016808007d3004aa480a04c5c5400c208022a3047408801e03f8ec004e0801f510f71c080e808023a706ec10812e0804be3024c1c803008058a901ada480062d49b80052090d44004e0807d39001b488096080864d000594800c043314013a08046d3042f50805409f29a1000008802253dad4005a08063710048908038,
  0x8f5aa100006480780440fc00400806ee3001adc8080236bf400dc03a8e400024a0be800040807ba9000660802008897610000a08046080026b3310bc8516080032b01a2f88380182d580046085795b000084800e08228ef0010c0801c08001a308002dd0133090018080007102110880500803e330333b8800606322c002808000b5052d6480b401b60c00200809fc1000c148016080020908002390071590038c944d80004081f76f000330802c0874e8005408000ad156650800c081c2c700027880104b1e7800440801169390cd0802402de68005a080033d00eb4c801203ee7000ac05ec08004e0a54c4700000c8014bf50dc0058080009717bb3c802c01a9e40024127dfc059a08003b900d6f0801003a4d000720800823008e74804462191c00762b2f78002a147da400120801df506342083b00808c0b000ac08028092b10d0000308008080077904aaa08006066bec0060,
  0x81ab3300024080c8080b855004690802e0820f09000714802a02b98000320806475001acc805a0398c800d00800b6500a8d881be080470f0006448028080177b0054fc801812875400c8080035f985c54802e6b96a000e0080ecb90005e08246080026910014481da3b52a0017a08010790017448082080654b000498806e02485c002808005e70522fc802408036370813548014080373f000a4c801629892000180800269aa52908014969368002e03e79c00d201cbd8002c08240f70010d0804e08c60a3000044801cb0f7fc003098e68c00240a11cc00e4080029508f16c81200862a8300003c819e081663f000270828a2cc1ac0196254e50026a3402e400181b7e2400260330e00012080281f003734801e08003590d51c0800c3c6c980004080071f0098a0802408020650016f880300808c81002658802019142800840802a6501229080340805471010188801a,
  0x89f8ec0024080232f000bf480320802d4900c94083f4080006b02f4d8803e0802287000b9c8058267dec002a0801433001308800e62326c00d2050288000408b51f50000308002080267b0006bc800a080319106166880780829b63000228800e0b588c002a0800c73001ec880a8bffd9803340824d3f000de08114080275f01e64880963c41f4000601e780002c9d9138004ed20f2c000c16efd4003c02d65c006c13c74400582768340054a83b6400c63fbac003000da340009808001f3008170800609d31c0040081048d00084c800211f380003008281f5000ce0803008028510b2fc0800c08002dd1a7f88800604d884005ec8d8a00098080cb650002b083dc0846789000048801408026150021108012080628d0002bc805ac40d3800180b7608001808984fb00009880c40808dcb000570804e02d2f400120800cc70019508048,
  0xc38ac006e41c8f000e808006531242c0800c081e833000108801a0800f250e522c80120800d87004af08028493f80004808004d50110d0800803c1a0000c174a58002a39f91c00c40d565401800800eef0fd5e481fa1f8a7800ea05ba3c00580801475007a94804e5f07d800842197b00054802ff8003808003df01d2b88004cfeaf00128080f9e90037a0804608092f300657c81d008043af00442481080bf5beb000004809c08001c901c94c817808005d1002cc4800c080ff7100075c8006078198001808011ab00f588800655f5e4003ec5e360001218c76c005e080056502ff4080d40ec3a802e82463e801323e0b040022333c60005c080095f986ea88012028f84002a5bad10002a12bf5c006408068030020ac802408381a70000e4800c0212dc002a2ff1600006088362f00015c80f608151550010c8801e,
  0x802b6f0006ac800c0394340006080012510a6808072044b840006020d500072099a54500001c807c08005bf080078d0035f50060540c9c0018082bb2b00009c803808168ad0007b4812c0610f4001015a11c00c022670400922ee368011801a0e8006e08000c501b8e48066080aa8d0091a080a84c9570013c080366b00055880440801ca50f6e90833c0c41a800be1d1bf4004e5b0380005a08859970000e480243e5c44001a080020b4655f08028180000b2e7700805ab2122c006608004b10460808032081545d000d3c808a215bd8001e0801da502806480d0080a2af0020ac8024085c65f00011480080800c8300c3ac803a0800a99001fe0802602b42c002a08005ad002e40801608000ef2ef6748038a3085c005a02557004b608032b3004b94820808018130078cc80da59be400010084f60002a0804ee900b70c801e08000d38f45d0808c586f880046,
  0x832c890000fc80120800043040dd080262e942c001008003290c9e4c802c0802c9f001124800a0a3878007a0800fb500512c80460804f630062e88030aaee7801d602278402140865c5100021c8276088120f000168808c391fc000180800595004f90800a098a0c005408001fd080024b02118d001a08009f5abe9e0800607754c00cc0ba9d400ae02d3e00022c7a724024010001a300a074800c04527c00620828f63000080804c0806e770003d8800eb8cae4000a0800443005358802a080012508002690a7095009e0800101801338800663aff4005a9c072800d00eb4e8035a08003fb006d7482e808059d102ea348074080155f0017d480180800b9322510c8042082e2f10001b880340802987070a40806206c9bc00300800abd80d494801eb6ff2000529dbda4001808d3cc003c10707c0060952f2c00021f067000160800cc739bed4806802fc5c0018,
  0x3471c001808008410046d4803834306c002e080010d01e3c08032080568900ff8c804e0944c0000401b618004e08035d50008ac81ac08151db0020cc80404c7f94008c0ac234000c080036d018c8c804e080152917b1f8808a080020b007ae4800408023b102fb148030201e4c00b60836dab0000d08490080069d00b8508050080476f017d1080061b39640046080a5d3002b0880240800161018db080260808a4f00403c801c0800871058674803e08018e5001b1082ce08037a901d934808408010f300ba6c80840477cc00f60801f490b6418805c080a079006320800c046288001808a5a0d0000388022080296f000c54800807dbf4000c01cc3401b40801ab100f9b4821e05741800b88c0aa8003042d878007a6cb5b4014401c1b4000c0800eef002d64802208004eb02e560801a08012cd0083a4806408002cf068cf4805042a7fc0264081bbf9000094804c09fd5c0018,
  0xba894300000480405537f4000608623cb0002888068080078d0255b8807009c5b800486696d802c6199544024c080683f00060480b80801e490149ac80564f4408000a080e7c50001a4802a075a20002660124c003c9da38c00460a2030007a08026f5007334800608260f50005308040280000378cb1080120805a770104dc802a0803d1f014a18801a08016f701d5f4801008003df689364807e08003a90172c8800c06ef700006168fcc0024100002fb1549c80240814545000fb4801401ae3c003a081b4a30015a8802a0801d6900954c80020d2760001c02bdb80018117138001202c94c000c0806bef001c8c802609ed2fb00001081c00812689000e10803e03ced402080843e405e2080008b073f2080141136980006080b8af008b84802e080001f080007f0aff51401208013d9016c14803e08003b90228d08070091476900003080080800161062480800c080052f1cca188016,
  0x802fa5000940804008009892a21c0805a080079d280dc480360a58a000020801f1b001a3c8036080377f07c0f0801e080e43b00037c800c146a7c00280824b0f00012c801e080008b08000a3019d71000e80347c003c08002ef0593248010081593b0000b4804e0809e53000a8080540800c07054c78808c08002b30055c080065f1ab4000a080259f009720803c0800527009ca8801a8ac37c004c08004691be694802003d924002a08007bb055e688090d9a31800f4100004f0c4d40804808000a7080011503477100801534f000b4ae540800a8c573f805dc7473400046080010f0c7a4c80200801b65000a8480060889480018080243d000dd8802e08008ef9d67f480481a985c005a081d4e9000708818e0fb3d401620804553005c188012080023b022a9c80640800d1301073480120805873008268801e080ee7b001d648006080aefd0043208030080ce2f0004808024672a38004808000b5080010102e519003c0801633008d90800e,
  0x800a7b0f13d4802c108d04003c0801db301ef7c80c40802e1f0062f4806602f1c0001876aeb0002659dcd4002e0803e6301d20880480800d2b04f0388018079878003008040b700244880a22b689c033e0800b7b76605882f408002e300a46080ea2c6ee40046043ec0000608002830167c4801405cb8400225e3c980026080010f014dec80060802897002ef08016080035500f12c80a80d8c9c00180800a9f0060fc80140800c610019f480f608017ff000e30807008017f5014af0800833f8c0001608876b500003c803c080061f01b15c807808011a100300c804853bb240024082de5300023480b6080003b091c5880820802fe7003c3c84a612e2d8003a0803b53022eb483ae0800239080042501d8090066374b2c006e082906b0006a080880800283045cf0801a08007db010dcc800605f5f0000c0815bd10000e880100c7bd8002acee80c0002080042d539b40807e7464dc0042,
  0x129eac0014080139101316c802e08010c9011fa0800231126c002279eb58002409d710008a08041ab0166bc803e0802429026200804008000a3346f8080423429fc005a1a317800f26457240010080392900398480d803ccfc00540801f910224c480322d518801440800d8d033d00804e42d09c002204a46000060800065080011503aaad40022a6350003062b330000a0821fbf00056480480800e8f00240c81500800d81007884805c0803a6d0004c483d811ad54014a08e250011203ef64008c08009a900241480100816813000414801808244390009cc8020080095501453c801608000c10159d8800c08005090214208060080af330001e080080800c112f65f080840d13080040080158f00181880543464a000508aa3c00004080453100445880a20800b5700afec803c080052704358480120806a870007c8805a0804b31000dbc801208004ffaf5f0080440800f43001d18800a,
  0x8019150025e88004080006149f260803c080189d0013c88092a90b1c004014ec8c003cc546b400200800257aca2f4803671d2e00090081ce0100008080c0b278000010395b2000080800685011cf080ac9729a80012028734003208035d5004130807e04396401da0801e2b16a9c081c8080217d01d9508046088d5b700002480e40805f570003b48030514adc0054d3c1640054080243d00a7f4805031195c00ae203950004c0800067080008b92e8790084080004395b9b0804a0804751003b8c801c336d2c000c5006c4002608011c3003560801c08000295387e8803e080026502ef34804608009071d6220803030e1c000082c9fb0000408023bf007c988066aa0cac001215e5680050080010d14735880343fab90010e080122b001a948054080089f020574806830865c004610533000140800a8b11c57880d2024314031208007db23d4a0823e,
  0x1fde00004082278002408001b7286b90802a081e0310000b480180825fbd00039c80185e7424000e0800161097fc0801008004e10b622080840804f0900061880260283e4001867d674020a08539b3000268807c0804c99000cf0802c023d5801980859de30002f882828306cc005a1092b0000c080095f28fb9880100800025216ee8800c223e0000fc080003b0b2ed8805603a19c000a08014a1000bb8800c0a0350000c080094f32ff8880060b9514000c08052a500d2e4806008014e3000ccc800c081023b00012c80080850b49000094806a0405a8000e057a4c002e0801db7000e40806c1d4078006211955402a0080040705519c83224d172000380812a85001310822051c8d0003629e8b4007a027a1000960dab2400460800af356a798803008d438003c08034a5000900805408001df08002c503ac09001a08317fb00075480100807051000fe4800e,
  0x802e1f025708803c085b63d0002b0805a08048cd0016c481083af25c009c85eba4000a080001d08000250f24010008094fb85000010803c12438800102bed980060d21e18002c28a9c00010080cdd30007e080302d504000a2aa83740006024bd0004a3b9114007821a664019608039a10030c0816a02ee2c005260cca80222059b8c003c024e6401ca9615e8000c081b5c5001ae0809a0813bbf0001ec80320275a8005808027af072618803c068820001e0809b95004554803808011811bd2c48018061ff4002e638868003204508c00180f58b401140845f91000484833a080adcb0006d8810e080eaf500017480140c799ad000004804e32c1c8000a08179bf000714801e08018a705f778805c026510001008012370013b080aa321bbc0004056f6400d802d29400320823ced00104081802bc3400270,
  0x8001f305ba048144080065310d214801a08006851512888046080027703cbf480140ca79c006401a7fc009808009550bcf248024081ab400160ac698001260189c002c08020c30074d480300801343028dfc81060d4ac0000c08913090000d8802c0802ccb0847f080425d3cec0150080095f146f5482e2ab108800d60800af304751480203fb1ac00ee0494a000a20834721000594801801d544004a0800b2d016ca8809c08154f10003e080720ed844001608123d3000c90800844d44000161c24a4007e080008906ce58806c080078d1bc3c0832c080766f0013d8800a01f89c000e0800b23004f4880221f8ef400200800551080d04805203d710006e0807bf100137c801c0846a7500003c837a2843f8025616e834002a08059f50006188008dbca5800100812319000108801e080048b010974804438ee34006601bef801de08016ed0028d48002,
  0x8065e3004f988002080095901e9ac8004b96db4006e026b30000c262618001e1efc44003a08005950f2fb880a4080348107540080480807039001150801c08010513f97f8801e0fccb4003e080551b001780839c0801391005678806a08014bd008ba480360805bf1002b08802a080568f004254802a661c20001e06701400020902ae5000020808873c35003a40804ded000478808808036050028f8802475ea3000300800049080010704dbb100240a63c8001809dc68007a0800b1b001dfc802e080063d0027d8801e01caac000e800710004e0807507002b64804e080570b00bf6880ee054f6c00180801279060b34803e01dc30003c0813a8100023880180800d5573c888805e080335f00333c800c0800449011fac80181338cc001a080501d0003d0806008029d50009b08094086bf803c6100006510cc4482c62fe39000280800017541800802408009ad01bdc8804e080016791f374800c,
  0x2bc6400165ef9c800080ce8d8002a080325d0301cc800c23cec4003a09919c5000018803e080f0ad003814801008037ab0199ec80125305c8012833c5c800401217e803720320dc03a40800f3108dc8c817808024c5001efc805c0c6ee4000408058030002ac806c0801727093d2c80060803c290117a880b00b2304b000008803c08010e74bb6b0801c08149b700175880080275d8000c671990003c7c8308000a08002d7153684801e0e11c8002453f220002a0ce7fc008609e380001c080040f0e6fe880260800d850012d480480a3d84001676f8c0010e08012fd181cec801a080033702021080f408004450051a880620806ceb00094480240af6ac004c98e764001808015d7018dec80b0064024017201b93003aa0802c2f000f7c810c023c1c006e0962b270000288012033bb4002203b04000e405bba800c0,
  0x38c950003602adc4007608461c5000078802c0802777005060802208062ff0002ac803805eff400228b5a980002593e7c003008001cf01dcec80160805149003408800e0c8dadb000004805415c4dc00c00808cc00dc0802b3300df5c802a080d0bd0002e8802614ec7c01380800a49003524860a0bfc2800d4080006108001510b5091006c1a6258003c0802b97047380804808000d308004eb0252b1000a080546d0003fc80360800a67093930803c1d76d80038142e68002202e2b4000ed8d4c80054c94b80005806f2700012080011502d78c801a087aa9d000158800430d470002408000ef63bcb8800e0805c6f01fbd4801812c10c00581df93400f008016970ce61c80f2080025905fdf881240e71e003000800047077220806c02d078009e2c84d401ba080009d059e98819a0802e3300071c80520800f9500b340808402ffe8002603cc04006c,
  0x1edd5000ba0803ea1002d2c804c0a64ac011c08001cdbd69f48066080035f1d27c080222faec4007466781c00345e281c002408007451f6374800e029fc8004817b38800c6080127300136c82800800b1113f29c801e0805399000750800c0817c800060800fb500918c800e08f07e7000010802e08007cd3bd4a480782d551403960800b470043c881da05d06c017093d564001208032f3001a0080100804091000420809e23dfbc004c27321c001a0872967000038800608014d50bb8dc803c08018d908b5ec801608001b703628880083f8a68005809661ad00001880386a5548003a080133700144c802a3521d0004403edb80016811554024227b6d800348b25700234028e4803cc0804f67006bd080da1a43640006080210d02b190806003d810001e3e838400a808579fb00007c802208003cb74a3c0800c080ca4b000198802c,
  0x801e49166078801e9f2894004608003e5442920804e084ec490000fc80488b161c000808f6b4002e09778800b40800373015ba080380262d000042647f8001809d5e13000018800c5b3860004e140814000217ecc0001204691c003a080030101042882e4080008903b4208154080018d0800239011d79010808014e72b5c48806ec2ddfc004e080c54700053080100802c23010350800608001c10105e4801e123fd8003c08000590800139040591008c0fe228001c0807ef1002280808a080001d080038f08f30503fe08071d1000430801201aaa400120845be90000b88016096474003e05918000164015bc00562dab680040931d880012083728b0001ec827c92166c008628a80000f00817dfb0004a0800c4ba2c8005a092c6c0046643fc8009008016ed007038802a43b534000e03df2801f834efc8017e0806e3301dcf4803e,
  0x80cde7000934802e0803ad50009d8800e71bfe40006080074f4d62a0800428351800ce3752e4001c3fc444004a08001cf08002ef046f31001201ba6c005808c93400061b0b100014051fc8007208029e901ef34804c081d65d000864803c0a0ecc000e0282e802f40800acf3d4770807e07b494001c0801393001a94800c1998e400360f78a8001e090fcc00060988500102080374500141c802c094a5b100002c80100802ff9031b0c800c01eb7c000c08000b508000c5055c750200856214001c5868cc02045dca44021e050cf80004080214f0046808008418910005a03edc400120555c8000a085f84f00003c806608004d50479b88024080017f24db9080e014e0f0007619ab2c00440d4b1c0084080316100049c80040803457011dcc803c35336400b4ce31fc002c10197400de66f4b802e8,
  0x80031301398080681b47f00088487f20002691fa5c00520801709004590801208004a303d23c8116080443b0069a081360358a4008a08002f5053be0805008019a9005ec08078080064d10c6308118113160029028d6000030080181d0027e0802a08011452a15ec806a0800af1010f6880bc0800049080009d08d1010022080127d003d8c800c0802285068a6c801208a180056607b8bc00126fb5900048086145700010080120219140012209c98000c3573a0003a080136900cd14801e0801b4f063c9080d2080247d0192e4801803d6ec00080839cef0000ec80120683a800400836b800780800b11077d4880301762c80042d4577c0020093d40100001480a20800977002230800c028538004008535370002e8832a0802831011c9482a00809167000564803c08002ef04fc2c80b6081a35d002200808808002d70062d082cc08065b9003b7880243b8c10000c08003cb019238802a,
  0x800bdd2ad5e081e008008c3006fa082340804109000a48812c080013d102ce0807817a850002a08003ad04dccc80220807d45007608806602ae7c00124759680018c20dd8001208000437a9784810e080009d0f1d88807209056fb000024806008066c500369c802a080095f00330080060807b710004a4802058cf3c000408002410f34ec8024021f840036195b88009c080001d07bfc0808c03a3180052080007f54344480020800fa70205008024080730301a9c880ac0801697000f608030053700006601e9cc00620807d750098308018026e400028080427d051f3080ce08b2a401ea13b780043808019ab19e150808c0806ff70040d880a008009eb0dc1b88044057550001e080100f007a148040c76e6c00380801af300608c8006052b58018a30e664002a038130000808068bd00f8808006b90e8400220804c0101a97080320826c9300073c8042080958f0030888064,
  0xa4aee8001808000f1013518805a086333b00002480120802b27000900802408000ad01efd88036cbf67c00b402205c000615b1780014080016f02a0b080062d6d54039601ca7800100800b9b001ed880180801e3d0e2638800258081400360809c23001d68801608004b1043134862602b240000a080d41500015c804eb44cb00060080078bc88770800287d0ac002812573c0062204c58001e08009074900cc800408004bd0050348060085b519000144800c6ec634000c61afdc004e295518003c0800067080018546b2710012d20984000e0800f0b054d90802ad4da4c024a08000ad0bdd08803c08053b90002d0804808004fd08064080320805cbd001654802eca81800002118a8c003a080d951000f4880540521a0000c0800d1f0270a8803003cdc8002408020a10008a0801a083ba1d00004c801c080034700ab0c804e25bb88002c08685570000408270,
  0x80445900215480720802b97002e9880060800313d916ac801808000e30136a4800c080069d021d14802c080521300e554803c7a50fc006a05ae400030103860002608004c7008854803608edaeb00003880220802a5f0c0d2c801408b0e4000c2313ec00040737ac001e08001d300a3e0807208015cd0022bc80065358f000186bc640000e1eb00c00124c9f0000165b4f34000244ff5000462a28a400240d73ac004408b6bc7000034803c08003f50045dc800c08000e30af2bc800a08f9d0002a0b3e44008c0b5abc006c0811659004cf48040476244000e08005151af75080100802ec3003f30803c473e08008c08057d3001b40806008003a1007580802208042190004d4804e080da7100786080060800373023cac802a0800443071ac0805a0825bf50003fc80620800e17003248802e080a0f100113480420800265080040f0242e9002a08001eb00b06480600813a03000ad48066,
  0x80047f08007510037b1003608004ff3026c48428c1cf940028080085300306c807e1ed5a80078957fa8000e94fa44001208001f710aab8800c0800581003580801c0403f80072080103d02172c810a08004cf29bdf0801816aae0001008000670e8800803c0806a8d000bb8800c123c90007a01a6fc00120804a03033f08800a0a950c900000c801e08399650001c880b008021b3000ae8810e3268b4020e0800329004b30801458cfb800a00819621000108856a0800aa9004fec808a080a001003720800c080157f22dc888072080397d013a04800e0396f8003420f3a000080800f7f04acb08060080023b01b7d0803624811c00041e80f4001402e7bc003a824c40001e05ea4c001401c00c003c0801bf700116c805e0815391002f28804ec9d19400620c2e48003c72ab5002287e3e0007149e0018003a381dd4001e063e280006,
  0x8f67c0001e08007bb005cac80266d56280102080063d00c43c805e080f8c9002f2880b008053f502259880340492f0001474c45800b408006070123e083ac3b63e8000c08024790614108032074c2c00240955dc001e770ab8004c0800409141030804208001e70564b48450046914000e3c09d0004808103a30006e0808208027d101458c805a08008bf11f23880540800685043e0080900800ab50074a0800e18e914001e4362b800060800cf72acfbc800a7606f8005008096650004e8817808031ed08986881bc0800cb9002520805c08ec1190000288096051964001e09d1c000121c1b540018a86464001008230650006b48068089315d00003480340801b65005d3c80260801e2b00083880240801da508f90081bc08009551c032882c4080006d48bc0081da0820f7500103480100801aff041514800c2920bc00120807b55000e10801208b440f000024806e08010910057708010,
  0x22ccc8004808000a308000c10160c90038080065524092880363dd954004c080097103069c8048029424002a080bb9d0025208006108204000c482c4c0012868008009642cd2c00660841e0002408090250005e880020816cc1002d14800a080010d4da300802c04a0f801180804c73000738801e01d00400565a0050003a33c63c005c3fb7a40034081254b0003548020178d14007e03ee4000580ede70000207b3a4000408006bb0d17fc80ae1a7168000c8160f0002a080b22d0043ec80d20829acd0000a88300080116300ecb8805aa43634017ab0c5500294a5cb28009216331c00101035240020080244d0aa2fc804e08004a3004268801e08000df16af44805e08000ad080020b12e071000e08004a903ab8c804608022e10071b880ce4a9a1c015c080e8e10030a480420840f730004d0802e080742d00200480300800e2105acfc805a,
  0xb5dc4000c044a6c0032871490004c2062f8003c21a9e000140874fab000098801639af4400120be038001ad8b7f4000401a664009008059b300048c8348b046fc00960c5b50000c0807a4b007ae8831229a39c004a140680001008001194961a080300805f7b00180081c8080074b009f90806850c0600018080986f001570801c08024050165a880ea080b98d008e8c80180800565021e4c801a04a5000006684aac0034081000100015c80620808d79008b88805a080245f001004803008522d100010c801e08042cb0006288040b36a48001a080098900238480062b139800a6d6e78c006e53039002fa0800eef0017ec80420806e33000b48802408035810617f08498080056500c62080220814bf300018c80120659e80092080452b008c5c800610bf68001c0800a6108b9b0803008175e5001b3080627a187400be0928500054,
  0x99550003c0806b9f000bc8805aaeb48c001608014b7008b6880da08002416b67ac865a081f55500025080360804f8501a2948042020f2001180808477001410805c0870043000028801608004fd32e9ec800c1b360c000e031b08004608001a3009924803e08c6229000050801e1d45fc00463800003593e68c0983dfca80042080a6b500b1a4807807c42c00040bdbac003c0800773003f5480420802ecd006d208002026c8c0040084fefd0001748006d3f590002a0802f51012b048066080094d04bf90802c0de9f8018a1b8b8c002003112c04b00801237002edc81aa0811953000b9080b801f560002608200270000948058079b6c00306b751c000e080637f001ee880287f4418008c315f8000161563fc00361837c80014080027700ebc0806a41775c003001ad5400800801c331ac58480280ca7c400b608016e50032b080b2,
  0x42f444000c08000e592313c800241ebe8001c0ef1f0003002d27000920393c4001c0844c9300006c800c0fab24001808014cb017004803c20bbcc002a0fa8c0000808003f11834f0801035a33000900801ec100bfd080840e47c8009835172800841001b0002808001bb1ebee0802c080014b016138804008001750af03880380800233080035f02691900100cdea8002c8a27a00112024804000607c5f0004808016ed0bb26080c038b86000e408010693d885880862be4dc023415290c02d4082145100024c81160800c7700a0f080160801837298044800c484ca4001a04b84800040805567000330804277bc440018080332f00095480803261640006081e99100013080520417e400080802795004c9c804808009430292fc80d60a722000d80800d4f002fd080c03878100006084fbd900006c801a0f6dd00030,
  0x803b710005f8803a08002dd106cec800e0a770800fa1b9dbc0008082941100028c8016082154b0011b880140bb3c000120816c03000aac802eb1a8c0002a08005d10afa64805a0800607020f58804e0809917000e1c800e08222c1000380800a0800e4b001b0c80420803d91007de880240e38e0007e080011b1a89d4802c38d11c0222121ee8060608235bd0000a4801e08002f9b2334080160800c9119146c80300aa03400301e425400440801a7d19de0c800a080299b02515880d8b91a0800141ffe20002809514e90000308036b62c14002a080017b20d690803c049278000e0588ec005a07ef980006080013701bc4c801608000bf08001eb062df1001e08009fd05d924808a22e48000080885f310000b080340820635000348802c08029e900aa908064082e1230001c880a40815d630000e0807c087a5e1000108809e36d4cc002a08becc900008885b2084252300024482ee08002e30077d8803a,
  0x7589ec003415fa5c002008a4d5b00004c816e08005bf009da8809007a3f800060800175dacb04801c72f054003808009d91c96f4805802d05400600803edb002fc4804208027af06ba00805008004bd09fc208010480e400020080c919001f00800c08005fb1ffdc8803c080763d00e9b0801008006bb0069f0800e080337f000574802401cad4002208000fb022398806808012730027c8807c0802ff906bd60803e0b4e5c00b2080184900480080080801f0d0007308012292bdc001008002e301be1c81620800de51c9e4880d408044fb036c40800a7c5c5400140819f21000104802a1c3b50054c483458000a218184039e0800f5300dbb8800a0f0534004e0813865002ef8802a0289140008111914002e080098f00d518801a08012290ce92c807206d640001079cda000060800cbb3ac104800e01eab8003c080349d00f5808036080041b0070548022094b0ab0000308014,
  0x1d521c026e0d9e48025208000f108001075edd0d00060803ff100058880122463cc002608123dd00066880160800f432655cc808411229c0006080007106bf588012a6a3ac001a080477d02ef70805a252d240058080386501f314803e08008270049d080180808d910053e0802808004692a18f080380800463073e2081a42f0d0801320d7bcc00a00800dd312f6248158024ed401aa15fd10001e5ef1b401b60897b190000e8824079df6800400802afb001398801808000bf08001af17ee79002a0802027002acc800ec6c608002808032b30004988042080253100359480300800eed6357b4800208003d101415080060801d95055c6c80580800c25060c6c8018052f2c00261a6558000a080236b00aadc801e20794800a210563c00d80800bcb070be480a406b77c0436080388f03e58080200801607000a40803408003a9024228801e08002b3006d8c80540802a6d0074c480d20818eab000c908002,
  0x80005308001250a758100620802a9d0006748006033d700024a0cfa800ae08435cd00010c814e080a65100b25080b60802f0900bc0c802a05acb0003408001cd07693880e60d8944004001c914001a083565f000538801c066cf0000c21f798005a0805083000a74804a080036d1761b08022117f6c012808050d50011d48018086b58d00004483be0800833001d10802a5f41d4001a0805b2b000a488018080c9af0004788082080006552769480064cdec800e00b112d90000088340052e780180080828500067880368aa62c00027f4668005e3789fc0036023df00008080006108001611fb9410018080048b295af080100b6a30002c0805e9f0176f8804e2d2944001e0800623004fc080b207ddfc000c6f60b400b00804cf100031c81901790ac010408024bb074f5c803408060bb001c5c80080808c0b00196c8066080047f01a518801c0f7140003eb7f05c02a0,
  0x5061c002ccfdae40006025810001c080121d09d128808a0521340188061acc032a49b8e0024c0815dbd000118801c0245700048080058f011d00800c081d3e70005e8801e341acc000c08022e10299c4801808296db0009e4800224f5e0001c08008f5004ae8801e0800779278a54801a38f7f80010038ce8005454a41000740800821003278804608f034006e0801faf0019a0810e0550b401200266cc0088081fddb0008048006088d0f5000078802608000ad01519c80108e3c5c01520a634c1000008805824b32800a204479c005a080653f02115080c808010250139a0811e082f43d0001d4807408006a101970c805e08001a5037e00800243079c0016303ed0001e081008d00078c806c8b8f6c00ae0452a000b00800be119d200816c08d3b8b000018803808002231e7d78835208024af0021fc80c0080079d0023f480020ba2300088,
  0x800fb3001b4c807e0800d8d001360803a0801f9900c4bc80aa0801f9702f588804c7b37800344080762d000488802a08005bf01ebfc8088080e68300018c80140805efd0020fc802808001390114fc8090080221b053acc803e01fd8000c4080006d08005ad0250f900b60813c790004f4801208014b7015ba88028055848001e0801a93003534802a588eb8001a66a65400e20805ffb0009908044083c2110003b880e408252e90010408184080074f5662f885cc08001a501a4e0805a0805f7b0078f4800c51f4cc0042080010d080014b0217f1000c080019900bee8801c6b6700000c02e2a800060800c5b025bb480249e7cb4003c089afa9000054801408129b50012a4805a0801387006ec080040801c09074148800e080017bc8db6c80fc08009eb00b42c808a080016740c5b0801c080188f001068803c2581e0007a028d14002e0800f670023108036c1773c004e080049311bea88026080b8210019c481fe080004f0e20c0807208014e301badc8034,
  0x801367000f3c81440803b53000c54804208004c70636788036bb305c0056376f900054d2d3d8001c0800aab0054f0801a0803a2b005a7480540800649162e6c80300827f3b000064803408088ed0022a4804204c638007871401800d8026208051e080b49500049481540805045000c9c8054080134500384c805c049174003008901b70000ec802208053ef002ac08050441d600060080129700b5a080162197ec00780800943003da480140e833c021c1520d40048172094002e50af18000e0ee2ec001608007b504b7508060160ad00012080003b0800083068f050020029194003408027b300098482ea080582b0024d080d8bd18a000ee08038c504e5f4801208005bf0475e0809e080045d02216c8052080000d345e40c02a0505d40044497adc00f408d53fd0000248026393fb001a208008bf06255c8162123a38003808017770076488076201cfc0038,
  0x27ae0002a04ee640012044148000808001391364d8800a0800a3100ce048014080cb87000154803cd8ac0c003a08003590ade50802a02d21c002c07387c000408034bb0179c4802408000ef080044f01e7a500b008397db00051480780801db3000d0c8078082d49300008c802805bcd4001e080218501240880180802e970318d880140926799000010801c08018ad007758801a08016130fdd6c802e033dc8000608a08400e4b353a4006e086210700005884120800a6f0024cc813a04c0c000885caf30008a081e2f50002c4801808001bb08003710123b5003808003df0bbfb4802e08011050082e080180800e6b14ad508006080091d01c77c803208000e9015380804252a7c4001e4171c000e40261f80046081825d000cfc82b808000e308001af0745ed01d6037a900024894748002808043e70018d8808608004bd027b84819e086543500007080c004d990006692ca14003008016c300323c8028,
  0x26cac0006065fa00018080010f08001e702a6f10026d1752c003424efc4009208006110027f8803408004c100b130801408016e5013fd8803c04a510005a0a89940052080009508001370ae5b9000247bc7c00242e3844012c039d3c0012080097703c2b0805a081e8b90002ec80040847af500006c83140800fef001fcc8096083a7b70000a0805e058044003c0349d400440ee2bc003c023254012408000b30d1cdc817c08019c706b5b48094096507f00000c806e0c08980010080006d080063d032959001e081d351000ad480920411c800220819df3001584800e08063f5001e58805806b148006e0804dcf007c24801e08125c900208080480804091003df08042a2379c0034080291100567c80020801da702c200802a0800ac1b982d4804c080160f001d4c80141203a400400803ea10198548030080898100ef7c80bc8bfa9c00e408afc4f00003483840801c550056b484620800a75019f008070,
  0x80026b0107a481f20b4de80066080075500b5ac80ee080007f080011b03b79100480800eb7009d2080e4cdba68008c08014e30f8980801808019db11b8b0800408000ef04f758802a0800cf1081114806c080019103e4e481080815bbd000d74806e08006df032ef082ec080042d626538802a0a21dcb00000c800c0802c770b17d48056139fc0001608014cb18768c8012072e7003927c68a4001803a954001e080046911966080f00609800034080010f050d48800e080a3a500bad4802ea6482000180845bbd0001b08036080139f1ac04c802cc777c4008a083c4d900057880b208000650800209077fad027c080481300399c802c08030a901b46c804622dec8003808001e710d1688018081b20f000428800c08008a53520a0807008133bd001d40802a04b8040086080f77300422080160800295080051b00675d004a0c3920005aa65f4c0006080028702d82080a80801f85002bd0800a0800df3001ca4824e08006fd016420825001a040002a,
  0x183984002c08373eb0005a4800c08082b10001c480d2636fe8006a086767b00012c805008348c025208005cb014170812608140d10002a480c0adf354007c08018370a2a5c80300df11c003e08021b300c970806a0801da7013d948008080023b01d74c818c0800d692184348010080074f02970c803c08058550044ac80480806a6901b74480b00806d2b001b2c80d80d459c01860800209056b70802201df0400eab26428003c080b01b0019e0801209a614003c08074b70035ac802ab62cb0000608131950003cc801e080236b028f38800c080085106f810803c0240180026083f46f000184805208001c1114a688012100036d0078248032769820002a08089b3011f6c80d00804ac5014e8c82f00803103024b6c80d208000fb0587c8806604a534000a50dfd8003c10cd7000240800425009d3880141afba00040184920001a08003a90154c4809008022a3003734813cd46934002c,
  0x19a3bc01e4080fd31006174806c08010b100891c801808020470972cc801408072d700185c80d808003712ff7ec80400801e13011d9c804a06347800481f5ba8009602ad3c001e0800e570028a0800a5ddcd4002c080378d06d06c80421af950016c04a68800e63e34a400e40800a490160cc8028080463d0334ec809c080152b0064ec8098046dd4007008003739b74bc8030081052300164480c60e49c000023003040064080006b366ec480320809631000190800a03788400c80802add012aac80ae0801b41000dd0816c080089f0089b8808c081c5bf001160809a080059900d554801e284670004208006110261fc80060841a0b00006080784419f0001add87a40004080151101a2a48044348674033a08137530004988138080005909ea488036080047f003dbc804a08011390058b8800491f080007e0f80f400860827a5500012880be30732c00200550540040,
  0x87f0d4001e394148001008f17800840801381050460803204d38c0208080782b003ad480b608010f11f2f40806a0800a1f4c0b54801a08f47d7000058801008002c506169880020801f7b00e75c80be0800f59005238812c080d343000240805608004812037c4807083e35c0374080052f0400dc8012080166f17bb88802a080009d0b7e54806a0801e890c6c00800c080a98500b2088132247ac40042080012502a9008008a8ed1000420f5bb400461d5b60000e080c349000f3480d20800061024b2080f04ccb4001cc0800949035c588002080130700250c800a080037323fdf0802c28eb48015a08002230f45e480500800bdd00826c80b208010c9002e8080240a47d80020080049302d0c8800c5741600030080077902288080ee08005f3002d6c802a084ea3f0000f08104080336700854880700800347083028807e3e8bb401dc19ba8401f0080028100c594801409f0ec0016080045501db808056,
  0xb2b114002641bc28002e08014e701c644808a2e9ae8006c08011150113a08018877290000e0cbf14035808ac840120230ebc002008017d5000c64801008003b900ca4480bc2acd3c00360975a0000cd3f0580096080060d02f21c803a080154327e1a88006082bb4009c080057707602c80da3b9b90000c182c180006aeb17c007003a89c008c080107302d74c8088046fa400022cf60000fa080048b01c674807208349bb0000d8800808000c51bba688030080249b036088815c0800083050800805408013eb004b088046080013d08001850aa7b500ced3abf005344556c800fc2301100010807f3000200712f00034080127d000dc8800c3a46d000600991b000260811ce30025cc802e08030a90005b880062bb63c002a08ffc9700001880600801609020ef88018db2c88006c080005308000b51ad42100c2504644006c,
  0xde4940052697968000233ed7c0016103bd800082e16d8000a05c0f4001e080006dab17e8801208000c50212dc80dacb06900054080187d21ef3880c6080020979e44c807c0718d400303af284003c099d73500000c801401c85c00100800d3d07f17c81ec2948ac04be1e5b30020808010250010808024080cbe9000618800224b8ac00060800061045968803608059ed00028c80640282fc00420802ed300063080200613f00036081a05f000464808a080064901c6f0800a08018c1001584803e274d6000463291e400182b0cbc000eaaba78004c080490302f1f080329b501c00180cef0c0016081cdad000090807e080538f002544802a274560002a080065301cfbc8006026ac0004a0a9244001e08d17000ba0433dc00460801d35103fb080c808004cd145d2081c2097fd970000148322099af9f0000188012,
  0x84ab80006050bb4002e08016d906e5b080120af554001208000470aed08804e080064101758c80362582a0003c0254280012080ba53000744804e09b05800540800329005ac080021d326c001c080ff8500036c80060ee5d800320800ceb0165f480060879b800c60256640048dc349c000a083c65f000468804e4fc26c0006080006d06f21080240800b1b00dde88060080f595001ba8805c8e19f0002e0385d40060080406100ee8c803603b5680036458f64003c080011b08001610516fd004208c400003c0803c890033d88036080375d00075c80620804d33012f9881240800119080017f017d310152080521f01016c8624083dd3b000044801e080016700f4b8803a080045504bd5c80147ee564004608001070477c080360b9acc003c0802c090550bc8054080bf9300024c802a080018d03a3e08020080013308001bb031c6100167eb844005418942c005c080007108000ad5d46fd006c,
  0x26f98001c080008302d6c0809c08e33800ea56b08c000e02a93801140800265345d9080160800175010eb480f0083f6d900003c8138856c5c0066700a880014081a945000d0080360800fa1001b7480060800f0d53c5b880220800f5900480c80b00808d010009448030155a44000c11870c002408004c701221480fa08008bf001b30813e10c3440138080050b02bb248002069d40001c08000c1080016f03946900321b64e4002a38cf30002a24e2dc00240805a85005104805a080002b1a09008004080745d008c5880ce080353b001fcc80ee08006d3009a8080141f9b2800c0080010f01ddf8800c17054000ca5ae1e4003228922800120801bd91102e4804607c158002408016190a60b080480802a1d03084080f20802ccb00252480d008015f71f5b94802c04822c003a080a98b000450803e3b99cc005408005db329cbc843e0807967016910800a3d3adc0332,
  0x6650b8019a0800e1d04ed94811408062d7002404802803a7dc00260e752000ae0807e9d00154c8006080201d057c68800a24c8340054065c7c006c08009250d6bb480126c03c000060800e2700171c80060800dff001ab8804808008ad0305b88048080033b071808800e02862401ba403f08006c0283e00032054e8c000408008590026dc801e287ce8000c080c5d700042080260801af3003c7c808e08049b5000468803608001df68565c80c0024b94005a038478026660a5640036a8b5a0041e26dc3c000802c59c00040800a9901b8ac801808005cfaf5a2c801e03ee200006071364000e59f3480046082017700159c80380800755016144801e0800f29002380800a1b5b44002c664ad4000c0802fe700260c803c036d1c00c0d9aaec008208008e901740083d45ee418000c1b75400010080cbb30009608014,
  0x2659c00360800727038e908028026640002018f88000840802fdb001c28801c23b2c00002080020b08003fd01ac2d00300dcab4008a403b6800602cf2e8001c08030370042f0806620e7c4007e0800347005988801808062830011b88042080c62300012c81560808d370002e8827e0eb38400340a0d4c003008021a100182480140800be1001bbc8046081309f000a508014080b14d0025a8802208032c9000cfc8060c3db24001268d2a0004208d3c87000054801a085d3fd00002880de4060040156361ac003d202fb1c007e080006b02a9a0804c0800101551a78801a08015cd0547f4800a3d3740001e84941400480800095096c848008083456d000154837e08058df0004e88022048054003c6a49ac000e08010690d1cb080422b105c00280800f0d03f83480846d824c001803bfac001208006c5086d60801a0801a8702c26c804042bd6c002a,
  0x800e210028688144098ac0010a5bc8d400e2080040729eba8808a08001cd4f5f6c806208067130064f0800c069bf80096cf0c640078080730300151c805a0800823269e28800a0802d49045da4803c921aec00da03f818000a3756540008064c0c00240f3c2c006408263a100024c810a080018512fca081420801a3f0c9fb48066080046958251081d608076df00f0a482680813157002db482d0080106907506c802c085c7a90000a48012027838001c0800c77017e808080080258d003080801e02b97c0018082d85300005c802e0800115080028d028909006e0e9774000408669eb00018c80084fbc4400cc0801b731e988c8024081928300076c80222e2ae00036239b5c004a02d7a000120bcda4001c08007c3006a1480183121d4002008a46a100003480dc0802303002994802608020ab013cf0802e907f1401dc18811c02ce0800d03008e2082d0085b8f50001808002,
  0x1753f4001e080008b08001750580c10054103b98000408039af065f10800c081e185001ab8804834d2c8006008000c5080024107b43900a2080340f07245c813e076d8800de1136f400bc08042f1002524808405bc340034080022306c45c81ac0800a750b9a8c80461e2760003e83842c00d00805f7b000f3c84b86c5edc0060080ef930002b4801208131150017f0801c2578f8004e6767ac001e085278100006080207ade600018bdfcb00004080183501417880180430380048d8d248003808021c1036e48802a084aa5f0000c4801c0800161018b6480300bd06c0054080048b056cc4802408019cf08f1fc82f40c3fe4003c080023b1a298c8044026044002408066e3001a14803c080098f81943c8054175bdc0028080a2b300018c80020802b6906c608801e378a3c00360802b4f00413080282175c000b0022d20002208251210000e4812e0802e3906b6c081fc,
  0x26bc3c003003ab7400e4080007101feac808208002690210308494081520b000c08805e252c2400ba08004cf0172c88050dde07800180800e7d0c6d88802408000e508005fb011c61001819f9f0003a09636c001e08014451fd94080260800a490043948004873f6c001808071c90008f480547c6bb4032c0835f9500004c80960802cb70010708022080246b001bcc802a27df0800140819f97001f9080225a1944001808000e914c25c8018210c84000c08005b300303c80420801ca3000ff08018080263f059ca08032082aae50003648148050f0400ec0f7ff4002408007d308009a9001f1d024c02118400b4039efc01920803e87057bc884a23faf5c0012080de29000240805a08000a3048384801e08000ad01afd08018b1fde0002608048130343648004bcbe6c00080800b3f030ab480340800e5d2daeb4802693af78004608003f1089e5c801230c5280030080001d243a08803e,
  0x803581003db8816208034810005548004080919900063c800202ebf800467f5684002a0b8788006c04c86000ae444f540018b320740020188a940034084089d00005481aad75548028208344230003fc85a29fafd0003008000ef6b3a5080160335c4001e08001a51774c8800c0833929000510800e0a4c5c005a080174108786080820b4d14000c209bbc00081423ac0018116104003402f40c0038080130d20056c801608001af0c948080060800c5f00219c8056080035f010178805808000df04ffc88080080125303d928800a31518c006208002d740b5c0803454d878000e0dfea4003a3f2fe8000208030a3044c5480b408001b708002510302fd001c182d6c004808067030095948018d1fab4002a08002ef004bf080fe08085a3000b4481fed2380800a00817b91000198803808337df00020880700800d812a8f88801e0d928400c8,
  0x24ed0006c08001f303e058804e080041b011a84801e080098f0184e08018080090700c690800c0d2a0806681693a80010080002917d3d881345c6a4000280e74b000f66a913400080429a40034080364f004a1c800e08009a3004c30804c1808e8006c0803fbf006780801e0881c400380808209000524800408011273ad04c80440809e6f00265c802a0801a2f001bb0801e08005cb01cf3c802804efcc009e648d1800300804a45001c78805405f3e00052032c7c00e408180a9000d74801a080988100728080600803b81055cc0801caf09c802060808483000c1c827a08065210059e883aa524594001cd0401c004a0526780036063e24000c087514003676047800580801871000ee8804e4cf5cc004e09b310007a0804325015c5c800a08002e3049908801844e518000e08347cb0002ec8006080ad3f0002f0801008006d30048308014,
  0x80b0cf001d5880aa08038e3003a4c804603a3380002082967700017c805208035990024c080fc0801951002fe880ec080015102ce70802a022654002a69e0680030086764900005880de01b154006a0800fa70064c880e41a29b001646953780024080002908000b50d660102ce080565d00267c801802bbe400b6080405d01764880600800053080032902fc3900160e55fc002a0dc7280024080003d0a26c080142604f801b6080021d008bcc80d8080033d0115c4800a08000290bbf68808c08023f9019570807e90b7bc01860804a0f00066880e4a23b000028291ed00038915d4001a408022210016e8804c080002925e7208014b5ec08003a083796d0001bc802401c2e40042081001500016880080806c6700c2188022203a24001a0800a9f044b70802206738c0030080052700e9ac800208026f5007c7880460804831001404800c08002591b60e4803667249800480822b71000ca8800c,
  0x800a39159cbc81a864d9040150b47b84000c13d19c0074080049d004d2c802e5442c00030085ddb50000608026036bb4001c0801fb500159c801a080b179009d8880060801981013664803a35689800140d0d800072080071f01055c801c01aff401160e1ea8021603484403b8080006b05c3f4812808009f536eee4801e0800d87063d308004080080f0b11388012080406d052f8c8038080b62f000994814a674ba000240b0eff50000088010080dae9007ff8801e08016c30f0924801e0800301009600808408126ad000a38803c080094d12d380809e080013d03d34c803a08000b3080028d09aef100b6080062b01d02480be080017b00dbd8801208071c3010b8480020800d790125c080b2098f9d300000c801a080006d0800199110a8900a0085d94700028880440802b330005608052043c8c05bac13e2800360b2f24003c53aacc005803a28400480804fcf009fe4800608132d9000618809e0855aab000044800a,
  0x1479bc003a08164fb0022c8806c080137b003cf0805008047bf000d7080180800035080004f3a02e1003c080e34d001958800a08156f50004bc8026080715d000388804808004eb114f3880d208020ab041ac480b408a667500004c807e0804b3b00979082fa11045c003a4f981800840800449006c00803c33a488004220eb84003820a20c00d022fc74005c93136c00be0294c0030608018c1001ca4803807bb3c001228b6e0004c080055100a5488054080480b0004e08038031430004605f13c00843715a4003e080014b0ac0a08016085a17f00015c80500802bf9002d2c800608012b51b5cd8800a0800977010dc4804e71641800200802c0f0014c880e4817390007008440630000f0800226ead404840800151080019903a825001436bd4c00340800c310c89c4805c15848c003a98fe68004e068ff4009208001670aeb08803c0d76b00118089c7cd0000c0801a,
  0x804d33000390800201d1140118080029503a3a4805c19e35c00a8623f540028aee5d4002001a7940042081d65d0003e08004080028302c32880e4080003d834c30800c0803c65020e98801e0aee7c002607d870000a0882fc00bc080267b003f44800a50c3d000b44c5b2800065d82a400da3555c801540213c001c80800a93daf19080aa33bdd4002e08010a30058808018080135d014a3080600800aab0e0a9080e60803091070624803a3806700174bc6a18009c1a1f30007a0801faf00239c806608008ad03b410809679972c00240800c25003df480ae08e9a7300002080221249d40060080078b7d38d480bc01e88c0006082801f00017880a2080179507f9f48130088d415000024801e081c00300076882ae6d90fc015c08004ff00ded4800a080d6a50012f0802a080017b077664801e0801d7d016f80802c9472d8004e74ff6c0048,
  0x8029ed02a19c8112077a30005a99ecac002c0800c7300ecd48042080149f04d680802e06bfc400620d6ae003ca080011b27b28c80304fb924006e0802af10036b08030080123701535080c422ea080026038b9c001c0288fc003208167cf00014080300f9d60008e083907f00012c80862a6da8001c433b0000f201ea7c007202e8f8024a7a075401b21720c00028912630005416891800020b8ff400e2080004783298080020801ea10016f4801208007eb00c1e880400d97e8000e1d4cec0052080373f0127c8814408bcd73000030817c33626801540801327096f90808601de7c00162334a8001408009a901ecd0803008000c728a950801695a18c002c36db140022b8f848003c7e5b50004a0204bc0024901204006609168ed00002882c49460c0014a254114029e,
  0x802b6f0bc90480da165cd000103456f0006e0f37ac00880801d3f01796480c2080b567000c2080340b57e8004a080769f0111048088080021d026a8480480726e40008080044f01a2ac80300802593037afc800a051c000110080243d006220823e0806607000354803608024c504c5a8800c080002b05b0e0803e4dafec001204c7c0005e1796f4007e080042d01975880c008009230077e8808c2b9ed001de044d54026001d9a400420818ebf0000d080060800949093ae4803a3a0ad0001e09acec002c080035f163354800c06623c006a08430c30004b080e00800fe900da3080543721780004155e8000ec55893800162fc40c017008018b3000acc8072080b5ff00725880286dba68002006f8c801ae0804fa500170480566a3ba00058080080f013230802410990800fe10dc140070019e9c012008004b10a54a480ec,
  0x83cd6f00008c8034028b0c004e08014a1192e40805a0800241011184813808b233f00005481ce080000d08003cb4fbc01001e379df4001eb59f3800140922975000020802e080051108c94c8002080043f0371008042080d4f5000164803c0807d09000e84800a2de670000e194a44002e0801bd71016588020027f3800824a615400d454b38c00a00802aeb0187d481b8080a1050088e48318081a54300077c80180ae83c0046080019102bb908020ce6210003408007550197888042080b61b00075c80200806f1f00071c811a0800683006bf080340801fe10f946880140800511003ec0804208045f7001cfc812601d3b000ee08058bd00135c8012082a2a50000f08014080e6e30005c880be110ae40018080b381000984801802d05400020bf8d8006408012970041a080bc024088005e0802f6f01d5d4803c0e9874003e0800d2d14e258838e04b7a4000608020fb148c5080180ba8a0001e,
  0x44879400ba0800065238b788036037e5400240801a3f0049a48006080092b2a1db8803e0800e7d04033c802e081400b0007e08002aed88c0004080dc3100105c801a05c8a000340800fe901e79880a80800007245658802a0804903006c9c806c07dc1c0032080215b00c0f880300800a13001af88018762bd8000608007bb028eac80241bdaa4007801df2c001008142bb0003848504080230b001a3483ce42340000fa0806e0300441c800208025d9002a58800c0800acf0b4290804e7466d4000409c18c002408018c700387c80505463ac000409980b500000c80320830a79000298807608003a100f9cc803e05f950000408033fd0052988020607d6800840802fdd003c4080105e0260000c435fa8001e06f6e40086085540f000040800629eb7c0018080012504d44480420804541000500800a081acad001a04804e12a590020c055aa80100092fd15000018843a,
  0x80008308002f514292d004e378b58002a0802b130b5194806e40fe98000a08001190528b4804a08004a9003e008006041bcc00940303b4002c080102b0030948034b5d5140050081a2f30000d4803a08260f3000b2880260800f4714f6cc80be080098f0040b080ea08013f906087c800e0800071023540804672570c000c0b2d7c003208000b504b7a88046080ac5700021c835608005177ee90080fa3100d400c2080c4730045b8804008003cb00c0d8812e08597d300019c8196152e80012e033d6c0048081a5af0005cc803c33b6bc001c393a4400062e91580006080013d0331d4807405d3040036b9eaa8004203091c005e040f98000601c8540050080356f02272c801c0800ef90013448090098e740024080cabb003864802c742c24002410001a502ac7c8016a62a2000e40848d850001388050046ce807180957b53000018806203a484004c,
  0x95a460017e0803229000474804e275a48001e0a488c0018082c041000234808c0823167000b248042654ec00028080094d0056d0800eceff8400342a7c5c000e08000b3022c10800a0d9eb405a608001cd008c7082ba08caa4000608003b90c5630801e0800d81003b5c801872781c004230268000229106ec006c0800053080006743d60500660800161117048802a102c0c00560802ee70028288012080191b00338c800688dd38013c0cb6100008082f173000260801866ae5000460d653c00201ec244006c057074001008006790090e4803608007c90a2180800608083ff00125480660800af30126d880620c08a73000004803408000e908001c10a6cd5009008054190016748182080002f08000ef0765e9006c0815799000380805e7097dc01c4811d7401d402a1e40322080d12f00225080083a99c00076110c4c001208000bf1f15b080ce0802659003e148010,
  0x23a600024080277f083bf880020884a7f000134806c0800fd1004f9c8078047c84000c0f4b940042080492b002ef080de4359a400124d8ab0000608019150ffb7480b40800d8d001814806a080024b533658802a0aad54001a08021dd0010008078099a21f000010800c28000055d93c8847279fb9c03da0808edb0006a0806008082f900e92080120802e0300067480644bf7ec00364ae308005a080085371bddc809833d12c0040083568900087c802c048e44000601ac80005e08062ff018504801e255588001a080a2a90004948018070eec001c071bec000c426f8400120800683a04b508050080448300389082320801139043af4815e080040700d630807808227dd000100801cbf75e80104080c46f0008c0818a11c9dc00e014fa5c00480725ec00542cb79c0006080be2700188880340dc740002a0594cc005418777c0032,
  0x806db70015cc801e055500001e080158f0106bc800c080035b26457c80420806965006648805408197690010808062080012509c6bc8076069b1002a2080307900226c8148080302900aadc80da080d92500044881f608726d30000b4800e0800a8b05f5c0806c08007eb5c8948801c02ed10005a36cb94008a1befe801d073ea4800fc0800bcf001e1080064b4bdc001808027190007cc8078b0149c001c08850c00140825c630001c4800674ec2800100800191260f58808a952884009e3f2ca8003a248eec00180725f40014067f4c00de08034d300d94080280803d37009390803603971400140804219030bd4804636c990000c08001c112c43883f00802db500f6d884620801e49126f2480184e099c004e081c4db000fa8800608002a1016dac806e0397a00042cfb834000608004ff0abd10801ec2ee1c001609439bd000018806e0c119110000048016,
  0x833e5d0000c4800608000e5063d7880b4084290011208002330b7dbc80c2080289700222880460800089029184818e0abf400408083b0750000d0812405a888001e1691dc000808041f300056c802408013af005bfc80040800815005574803e0334100042044a340070081235b000f0c810e0567300030081002d005910801208201b300171c80060801475075b4080906e9d60006e2a2584000a16e69000180800257013f80803e0c857f7000004804e08086090133d8801c080059900a9b081700801da70040f0839c08037df018ea883cc0800061170d8081f8080049370d630801608014590397748008080183b075b2480240800a8178154c8006080006b037a00802808013f300ed308002080269f048394803408038dd000444803010011ab0016ec806609c5f97000018803c5bb36000304b5c4000209ac700001c08075b5003b5880260802849070e2c8034080783d0067a480126461d0005434d4480006,
  0x5dd2c8007c08006411761c0805457e0580170086fabb00002880a808064a3000db880660c40f4001e0858e0003a4971e400364e1c80000808003df4f6af0804008000a3080010d200c71407208062fb004f44805608058270057a0806c0bb2e80028098cfa100001880120800083080029302cb8d00a808022e1000da48036581fe800480801bbf000b88801208016ed0089f48006080316d001e48800c080084186088080bc08174010006288034aef4200456062a840210074d3c004a08021e500a7c0808e080010f0734ac8114151404010e0802c69001fe0800e038e04001c08008f9026bbc801429fb0c001e08308b10000e88006080074f00791c80109d4364000e082f1c1000920804203521c005e0807a110016e08032104a7c000607cf70001e08021b5002ac48090080023b009af4803602a628003c081fdd10000b080069683140022a445a000424775f4008c,
  0x8003f106759880220800c6d09f174801208001df0ba0c0811608086e900cb848054180bec004e080074f075e3081320800fef0015ac80960824ecf0001c081cc08001010160c88024cddfa00068669670004808000351bc1008046080007f0a2bac8068997da4000429a4ec001e9a1220007208001fd59c82c802a6b74080012064aac00140802af102afac803008041090142e48094082a8a1000954801e0800455497fe8819402bb5001fc08006f7002aa88180059fb8019e823bcc00de0800089059100805c34538800ac0807c8100117080567eb51c0048080109104b41c80120509b00048281500001c0801b47031e48808a08003ad00f00c80cc01a7cc000201c65800820800e6b0046ec802608001eb03cb0880120807d3900026c8046080317f021f48802c6b76400088080007f212eb081760803e65005dc480460800ac1001698821208002b300e71481d408018eb0dc28c811a,
  0x8002cf745ba080280803f5f0441f0813a118ffc05920800257009708807a04c9dc008e08002ab1daac8803808241510006c880482370f8004e03fe0c030cb0cb8400600d987c00280801fbb000e3480360806cb3012948802c547f6000160801c8106cdbc800eb1ed58002208006df08670c8012864b1000200804b4900e450801c08000fb19d688800e16302400400816b7d00018c80361ba950000c08075b90007388036084a0e9000234801e0235b0001e080f7d3005d3c80b4a28a84003e01d470026428a91800de082362d0007fc80c4080743f00120c8012035220003e04feac001c0800557268b54804a0802c09060a58811e92706c0126080069d03b7308030080030102a210800e0b263c006001bbfc0004080009d01fcec809c0801471001914800e0885ebf00006881660839eb1000084818e6b495001e4080114500a308809c08000a72a92708014,
  0x400ba80002aa367400d608007370134b8807ea991c40156868e30002008002a110021080fa0800373008f0482a2080052f1316a881001a5758002c0b98a000962dd2ec000a08a96000780801cb500819080060802a8907f854806e02777800c40800053105900801408013912755d8800a03bde4009e030488002a0826e9d000cbc801c080021d0089dc80025d0ea8004e03e1c4000c081267d00017c80760806ac9001fc880780807861000228805c080071f09cc70807008005ad07e2d0827e57ba5c00ae080004f066e788136080aabf001c1480bcb9a8740058085d8ab00003c809608018df03fe58811c12bc80011855cb3000f60802405001cd4805a080024b1358d0806e02757400121faa50001608fe44002a08034c9001350802a3aaae4002c0801afb02053c800acf8670005a01c8e400380800dfd1f88d4801e096cb4f0000108018,
  0x24e70001a04025c003c09661400160800119352758805408012d1005a9080067d256c001409732400de0800905003d008012080015b1b73e480541c3774000431b69c002a08005f3045588805a0802d0700d7dc80080631f400ca08002f9006180804e0800097047a3c809c0800a31001a348024080039781dbfc800e4a7c3800180a34cd30000088024b52e90005e08011ef001c8c810a08001151c540080c40c78a800fe07714403f056c984016e34da40007c0805c8901ba688012044f34007a0d7cb0005808004eb07530081e2375c2c0028080036d05109c800808030c7001874801e0800a99a9cd608022080013302145c80240239c4003608016c30050588038080003546f8e8804608004699810fc801405896c00585d213c000e222d58006c18556000460fb5a4007203cf90001408024c5008c18801c0e7c300024,
  0x805c4d0108d480fc080374f00a6848018a668940042080a65d0004a8801896d948004003de480002088333b00005c800a08007d30f73b08030033f30009206607c001e080043f0088d080360800295009b4480660452a8001c0800f0d09c3008150028da00020b6152000400800c5f7793a08014676c58004604d76c00a80803745005d6c8032058cb800700801c73000a08801416e650001c080025f00ad588026065e3c0052080696b01537880060800de7001b54802c08000bfc7b044808208019970e1c608020080018d00e0e0813616c35c002c0d4eac00428746180184080059307a1f0810408060530072c880480281480316080380500072c802451813c0026031d48003408003f102d2d0803603390c04160801ec5000988802208260cb00053480360800241007158802a22e4bc002001c24c00101bc78c001a080015d00ae208058,
  0x8002d7080052f00d6ed003e082eb110001a0801608001250476dc80142b0294000408014e70f5a848050b41084006adcb5d000622ba6bc005808010f10090248014675bec000a0800751024ae0806c37e6a800568742bc001c5fc6f400265dc6b8000c08021d70013008010063960003e080a1ad005884801c08004497d10fc8050387d9c003c0800cc70034dc80460800683086b08805a07a64c012e01af180016080286700a11c8006080006502c7c080b4077b68021604f50c05ee86bd70005a1e3d2c000c0800e7d0028bc800208097b1004900805a02f11c001c0801d99057174800608019c7008f88800e0803ba70327dc803c080082709526c802408001cf08001fd05a875001e2886d0006a0800c318f475c80620803e0f006c08801e20f80c000c0277940042080001d0c0f808084029588006a080f7bd002e148042080024100792083666568bc02d8,
  0x1b31f4003a080f12100406880b4080052f37c290805a0494ac03b00808ad70002ec80520368280144080092b460ad0809008000df09d650803008111ad0000f0805c29018800120810655001c84801608020290524888038082324b0005a8802402b3d00012aaab9c009c0803c4f005024801e0c2738015a08074fb006da4805608066f5003db88120080265300086881f608019cf001284830c0801319006d74803604c6c800500414f8001e665144004008010791276bc8056080476f018fa0802e0802501003b4c80fc08172e500296480d404231c0010816ce400661f3e78006209cbee9000014804e08273c70002c880240828caf000dd080400801b59060cf0800e2e6f7c017819b24c000e080095f1e7798806c499d50002a1e89cc0028084f279000084838c080033d1465cc83d80800c6100147480280800b3f0082bc80120806079001d708002814454002408007c9001f548064,
  0x80120d001c4882460807621000544800c537a0c00180800a7b006b74801608003054b0ac880440809d010007908358081f6f90017408018084ad47000210801adb17d400c411664c000e0415d80058089a8b50000188006080001d0800061bef5e500020d374800520804c01000edc807408007db02bf9c8082080edf70001088110570508002a8efe3400c00f6074006a58f3e00018dd2470004204ed2c01da080013315ac0882240620f0032828e4200048080b2b7001830801405a1e800126f787c003c091ab40096a8f7a000121b5014003608002096c94f080160f9e1c00e0075c1c016c080d12d0002dc800202f0980004415d40002a080214f005b2c806e080042726b330801e080630d00035c809621b9480094080296f02b800803c02cc5800780800e3b003f7880360800b5d04e1a4801e08005153db51080260800c3100d91c803c,
  0x8011c3002004803c08000350f6c248012d60b4800380800f5902490880400806341009618801412c6a00046080bb3d00147c803c0804b0b00174c802a2626f8001a0800f95003fac8028080e339000294800e01fd680054080003b08000c509e3c1001617d75c004e038e98005c054ec00078080002f1137d0801c028ba80054815bb001be08003470a62bc82260830e27000318800208005db161b4c802809900c00720273f0003817c50000dc0800b3f2b699880120900b4003608000e95e4e388026080063d037eec816002d0e4020a819b28000608008210569dc800e080011b08001610db5910030091bed10000108106031e9c008a080021d04b5d08020080048b0488b080460800167011dcc801e08017090135a880446a60a000464f5fcc003ecf63f800dc082643d000060803808001f7022ab0805802ce800038310370004c01c9f800f008101270009d88050,
  0x6f83c0034085584002009443c00340802831001134805408004a90f0d4480c0179c4c001401a23400540ba3ac000430cf6c005c0800377015644813e0845b0b000128800c02062000543ff08804deb1948c000208030cb0016b8822c08010b12cb4a080180800cfb0687f0805a080238300aca4804835c45400300812c49000264802a080052f19d9e88068032e78001601ef3c009e080071f00458080902d7ea00030080253d02440080ac0800a8b00dcf8804e0661d4001842d29c004208017e1279d68806c080042d03618080544257a8001a4a7794003c3ecffc000c080db31001b94802a0800a1f18b84080104775a0000c10cea8001e0b7da4002c08000b306f94480040804e5f00ca5c8050080045509e914802e045030004a1d7c440106080070006808027b3001280844a080c10100764c83f001f0f4007c,
  0x8002f52d6048801a080207d0009ec800405453400243ec22c007804007400fc0800cf703ac5c808a16cc6800440800bdd1ce070807c107a1800d4072df00022081b95300018c805c0800065080010d0d30f5007208000610800665042471007c080074500a60881c208101870040bc8204080013906477c81be081b347000190802251c72c00cc08003370278ac808605e92800240802ec1031d20803c0806d990023d880420801c13060f44803097b43c0052082b7950004e0800608007b501917c800209c375300001080480803455016dc0803007b860004cb543b8001a077c9c00f0033a24002210f410005408005e7263a7880380804c79003b08801e27c9d40700080201b00137480200dcb4c00460801fb505de10802410117800020a2d64000a095970007a0818a7b00019c8048080244d029d7c807c753e7c0132036d500008080e557000580801e08037ab00b81c8024,
  0x8062e90004a480ea1fb9a800d80800fd904bd08812e0800d850157348078081dee50003d4805a032a28003608da64d00007c85140813f27001f44801a080062301acc08058bb1f10005608376d30003c48028130cbc000618d6980014080025f3169608012a2ec3c0004094f440014d725c400d008000c53f4c748138048d74005a9bc568002a0824209000da4801423ad0400460800065051fc08032080548f000724804e075a40001e5055940058095574005a01b4e0007a1cc2d400460825877000420806208108af00026c801c09536d900000c805c08082610005148034080036d00a044807e4178e80032b3f83c01ae0800223028f0883d40802813001520811e08001fd16068c8044082a4f10001c4806a08066eb0016c8802c6909d001900800a3145f270801a63d53400060804c2d0012b0805a08133910002ec8030085ef8b00005c8016a2b0d0003c,
  0x8034e102337080e00818ffd0000d085a008008c37226f08010080004f0d917080628d2dbc003c0800e3b0189c48036179bd8001e26e72c0046035a0000781000065043bf0803c082106d0000a880480801e3d020cb8801203072c001408006ad00692c8028080735b010fbc801e08015cd000b10804e0293c4005a080028100e2e08044cd2ae8000408001bb35ac90802a08003f121bfdc8006080085f016cb0805c0802e7f003ad880420240ac019e1ea91800ca0800b5d081cfc803227bd80024ca96ce800960800859007604808a0804f670002f8802208009e30030b48008028cb4001c01f0a4003c08064f700102c800e080413b0016b8802e08000590800397101725004e08002f90c9e108108202c8002180805c05003b3080162ee384005a522e70002c0801091002048800a3490140012ac73a0003e01f5c4005e080032900ffa880b0080392f023d58801e0a2ca40040,
  0x8000e50281b8800c0800e3b013c2080c63ad43c000e4a33d80010080003d08000df4b4d5900020837d8100029c804201a2d0011a9b4b14000408005f303ddac8018c81e7c006608011270038b880b65502c400600cc7e6100000480de699b50001808026c300538080043e671800b6053a34007649faa00018036a5000240214c80216265a1c06f20e5948000c08022a302ba8080060bf4c40004080074b003ec4809617ed4000081959b0001208171df0000c4802a03491800120802e0102116480100806d3f01c4dc80320e3870001008010c11099b08012270e9400600821de70001ec80260f2b400028080395b01b690809c0803ec9000498801a5f6764006408017f307698c806208448eb00003880a60803c5b0019bc80842f5c7400260bdab80018085623f0000b8802409a1e000a008008597705e0801472fff80034,
  0x8002dd0058fc8076080134936b880808c0adfb4700000883f40800fef27498080360848a870003cc801e080102500e20880cc34d940002a0801fd30991748176659b00009c080554f001b08800c08097b7000bb08010081cba7000d50804a59b31c004609765000249be6080006081b45100168c806c0803491073a1c80aa36db5000d2083e059000364807e3dda70007206cd6401cc08000970908f4800c02d0cc0006469dd0005008001070ab4f0806488f9c8002a032e5c00aa08020b1001c6080fa08013d911c5d48096080006d02628080a808001e70c9f908008080006508000890e16a1002a080013309bf1480e401e3a4002e0803f370005e880380805213000578800a0833a7f0004748066061e78011008062530037e880420802dd309d33c801e1db9d800180801b550228c8804617a4ec009236968801420800065066b7c82ea0801139006c40805421b3c802a6080001d10c304800a,
  0x8000ef426fdc802408082400360800293754558802a22b49c00220800c6d001a1080d2080011b0146ac8030080e4c7001a64805030c75400b4085334000a08000470392d080200902cc7000010806008035ef000eb08118110ee000fc081381d000fa880ce0800fa12c68b4809a0efc28006e080fad900376c801008025270f40d4800e02c3c0004ca8c0a800aa085cd6d0000d48190080006d47865c82ea59bea0001808295d30004d08036408f2c001608003730476b8802408039bb003b108002081a9f90002d48012080be090001b880161cbf840084081ecf700008481160e16e801020803925015f2c8012085f3d10000e0809c0c4088000a2e7b2c00925a2e900022071724009c081b65f00029480b6080745d018e78804caf8330001a70c804002808006cd01b0cc809004aa84007a14cfa8000a08199e500201c804e1c348800380ae6b80006,
  0x9967000900803d7500071080fa080082301d0f4801e0800b032f64008044080acf1000578802a08fa6fd00001c80060803d1f002d88800c08085ff003700803a0800e170080c48036080899b010b60803ea217ec02520800e8701cd0084bc080229f00e12882340a9960001c0800685264a68807aa11704004602728800060825e5f0000b480480800f7f01be348030077e5c001e0276f0000c080031316dad88062050b54004808297e50003f4801608002590f6a9880140542500022080138b002f4c802a0800f5302cbc88008397a9800360800185081824802e080008b01b900803606365400060836aaf000108803e0220c400460800527057a80801e080546100fa8c808a080006b0508b0802c0805437000e08811e035db400c0080001d080004763b9c5006c08012b504989c8252080249b0de1e0802008041b7024b60811e08e18cb00003c82580c993c00620a2fc0100001081bc1df96800764019c40008,
  0x80041b00db60800c912498021e0800b0300211480c40c34ec00320800b1105c260801808024cb001670804c5e5b28000808e6f1d000058803c080305b017990801841b160002e19127400ec10693c014a080c4870004e881f20324ac0010410d24002a080004903f4808032084361f00051480040801459395214806859756c006a080175d0067b08006458d3c003003a134000c22e62400260897d630000208034080098f01abf8802a082071700027c804e0800dab081fd88020acb66800700800e6b01f2188042080438d000ce4805a080762100a230800c137058002601aeb4006ccfd9cc046631156803da03320c000a14f820001e08010030065f4809002b7ac000608000710c4248800808005810e3a88800c0208f000180811eff0000e0804c1efca8000e080042d0065ec807808019b1239584801c0800a5784bf94800c0834e4000e,
  0x80122b0020908042091a06100001c81963ec1000098b9509000be0802bfd00fabc810e224f280024082850d0001b08002080a9430002e48036085bcc3000080805a0246ac00420800511080061700444900be080087104fe0c81e2080bd410002388024043b40004604d754001e08016d3012e28802008007cf033a188022080002b0ef694801e022938002617012c01140800185009c8c807802daf400c40800241013a048144054a14018208efbb50000408114080a9eb0004888174590b1000a05f9370004408005bf0230c8801608000ef012dbc80240800fd306a4f4802a080005302dd2082284709d0002402dcd8003801d55800060800101045e84808415808c002808a06c001ad08280002e23ae34007208003b36161408098080016f0136f083720b3104000c080008381d81c804008071db00a1ac80060802e330095b880320e7d34004003822c00a2,
  0x8011a70b59ec8056610630008a0809ac30024448102121bc8017a0afa0c005ed3b708017008b7b630000288118080143b0118c880260371740022080628d000408801207b3cc000e0801885001288802e06497400140209cc04bc5643940028080cc890007d48014150ee400162b1bf80012080022d08331c80c00800de5134d84803c0f438c004a06d56800be0801357236db48054041d9c00560206d8014208405710000b4802c08079f300c58c806008116a5002c9c8046082b3250001e08032283afc0034d85ae40032081430b0011f0802e0804333052cbc80360800da300fc7880080a9178012008018550018e8800a042384005a0802719000ed080840809199002b9881e209484c0046158868005a0aef54003c08021d70e5aac813e08024a1000c308248030640007e02560c003408141c5000a4480320800acf0e5be88024,
  0x8008dd8e7b5080f008008590c8550802608004c10c145c802203fcc000200800283317600802426b62803520801fe702466c8062036550004208001f700ac04804e08026b3005d50800c0800481080051500a9a9004e08001eb03afc4804c08024cd011de4834a584cb001c20800ceb4b7724802a05a868005205ebfc001408029210633d480060800959002260801c081188d0004f8802a080454100c6fc801808049e5025e9c804e35b158006208645c00360800a7f003118802218c5c4001807ad9c000608016bd008028803830b068010e7890640186553400022c0801ecb01c5488020021208000c05dad00064080064d00328880723886d4003caec9e4013807748401bc0370bc017a052a70003e08050b70009d480225672d0000e05ccbc00603fee0c001e0828e0d000068804008001511a70a88008080467902af58805e01b3e40018,
  0x8011a500c0a880120837a890003cc801e02ac180024885990001808005db039de0801ab383fc002809da93500000c8012038238009c0c7e000320a0d3c0024432ab8801c40802d070005f0802808001a300aaa0800c080280300ed188008080035b022d0880286e6a1800261abde400460800a490026108066084403500012c803e08068e1000bd880762a3e4c000e0344c0007e2a5c74006c08ce023000044801e026090005425caa8005802a918002a081244b00372c801e0f244800e4080000533420080aa0800acf060a7c815c0636d401b401b96c01fa8a61780022080758900845480e00ddfb401d208001190181b0804208015432fb49481b00ab72c000204356800240800ec3002bc08018053050001c080078d4ba968805a83d30c0044c28814000a3684180012080089b12200480c80c0491b0000048052,
  0x80001f4ed8f0800c02bdb8008001dca80018021da8001e0f85040078080136d1887a482040e1a9c00340459fc0054061e2400300735cc003c080386f05efbc814c0801357009e8c800419322404be08035bd004490802e88df0400320802f110032308040086c49f0001b080380941f0500002080100805e1b000fc080364ed4f4003608012bf0087488002028d2c001001faf4001e0e91d8001e08018430dc53c80a2ab45a8001a5919f400408c676c00380804fdb001ab480101205640018d9c134002a08000a301b6c0801201a4e400063e3250001e08009ad026f1c8060074e8c00020800f290019d0802ad1e5dc004c678c84000c080161b00422480620850f1b00039880220800c91002934806ca312ec0012080ae67001518802c240970005808006f1009780802a08009eb006e04808a07f4580030,
  0x1dc20c000c0c89641000004801e3fa0a0001c080004f080015b1878d9002a65badc0056068cf800360be22c0096103af00028080064109390080b027e36000fcd7a3e80028c9ff18004e0b61e40002070b98016c080019108004bd016ce1038c07cbb8019604881c006608000130fa7d0802618e92c00542bd624002e08022bd00be8080f20811ed9000d3480be0800011080006d13bd210072080103904fbfc802c6da944002829993400020800b9b0e5c90805401ae1800945ceec000c865b390002e8a7b24006604dd78003209c80f1000014801e2dec18021c4cb0d00108080071f0e9960843e3abac40094080279d008a24800c0bc64c004e52d1d800320801de101d86480180801741065804801c080f8a100210c804a1dfb480046080199700e364809c080033501c1c4803c08003e500891c80360482400018,
  0x72b76c0002411a480052087a5c0072080023b510480802003afc000460851b4500003c81101c2f7c00520876f00050941450013008006c556817086a40805d1700ba58803608001f301033c803403d0ec000e081e475000148803648f5ec001e080002b1207d080a83154c0009608005c9cd2b5c8004082a8b7000114802408037010428c4801208001391f37a08006080d15900090c80726502b0000e02cf840030080150501291c80342307fc004808013ff03de54809e086fd55000080800a5142fc004809ce11500000c802c08000f1080034709557d0034665454000e02db00004e082a8b100020c803c08008690064f4811ebb33b000060806e810002048198080062b82704c84040565cc012a0800d03007ed8805a080169708ee24800e08003d10119c8801e080011908004fd0160c500520808c170004c8808c71509000460801549001b0c80c24aa7c000643fc8880002,
  0x2edaf4002408201a10000d486b208012410efbf8808c08059ff00cdd080121764ac001e08036110045b080a0080079d9cab30804a09c51eb00001c80045c0574001e0818efb000108801a08074e1000304801c0800b518b8aec80060802dc5006a2080780803d7b02ff1080ea080059500ca74805ac93e580006080073700216c802a08008e91ac77880300403c8000250792c006c081d9e90006948054089037f000094806408061c90089648030080015b6cc56480300c9a4400540801979090b1c802a11c7600008080103f0af250803a080161903f3cc8072083f8750000a880c8137b7807480800b7b02038880ea08011f517badc807a08011c5011bd080e216fcec00182a0d5c0038827f440004080cbe9000ad4801208003f5128700801a9f36f4002a0802287007cd8805208e23c006e79fa48003c0803299006980800c0865a230000388018080004f03a5f8c00457eeb000020801c191368048010,
  0x80b64700708881f00807969001ba8830c2f8e60003e145d4400a80800655004844804608000e508005c901f4290014068420001c0800089023fb8803c09e670001ab4c3f40040080114706ce4c804a1e9d78006c28181000180801d39000b20801e309b140022080004f0443a0815eb7a114004c080020923ff948038189584003c522d940022a1b3e0000648fe7c00140cf094001e0800101080091d010f9100e408041f9007108802a0800ffd00968c800a077880002c0801073000ea881320802965015a7c81c608042530008588300059ec8017c02a4c000783417b0002a376e1c00120b510f700000880a80802fab02f1e8800481ac80003614f274004208119a5000150806c24f37800c62ad884016a083aed3000178807642bf9400120b9e680020080024b022ad880306a9ce8002e082aec30003b4800e080d2350049d080ae,
  0x8039a700b2748014227204002a08002e7087a18803a080036d03d61480120800377009e70806c0800dfd3c4f98800e08005d5055a5c802808080e10010ec802408003df06429c800c080020b0151bc800808004bd00b61480600801fb5094c0c80060800b930055f080480800595002900804e08031c30127b4803a080019902a93080fc0800059080006b377c89002c0801025005de08082093784b00000c80b0080161506eb5480e40807a5f000464811e08000e50d56a8867808002b30209b8800c3b1450001a08004e1028804800650ab30001018c450000c048678007846c638003e6cc1dc001c080109d00348c80080800943003674801805e9e400300807039006394804e0800257018358806c01ee000040080017f104b80803e03173c01000801c09175b24800e353228006c081eeef000e30803a0283d4003e024760001e52e04c008238e5600078d7f61001b801d480008208020ed00299480f2,
  0x819189000550801e08029ab0020bc80222490300030080049d0084f0801208003d708007b5003cb5003608002770090c0800608000c7048e04806e1a0ab8001c080092f2f4960802a032dfc006e0800e7500299080f4823fc800380802135071db8802803f4f8008001b8080070080002f3bc29883683399b8004c579000000e15490c0016091d58007e08008bd0066e4849a0800821002f1880160811cbd000294800803a4a4001e89aeb0003411d16800907c21c8003c08076df01a3d080500803929003230805e0ab49e100000c8020082550700010480040807a1100a5fc8012080162508a948804e08022750093e4803e09b02b300001080660805f7700e24c80a0d80d8c0042d639e000080793f000fc05a898001e01facc009a0801345007b7880721ce444010e280b7802720800a7b00febc8400080106900744c802c18a5d4001e278e300046,
  0xa14fc023c080036d0045c4810602ab88021812131800220322a4000c08000dfd26bf48014080072704dc0c80546b43a4004608009a919722083fc026c58001e14a0e400d8080904300c8ac800e080023346fc60801e09b08400040802f570093b4808c0336ac001cddc304000e89e070004e0818aff000be48142080007f075510816e0800e87014d0c8068718b4c0036083c1750002c8801808175f30003b8800c732d10007208006b9002a8c8010064674000e4f96700066080130d001a2c8022080127100138081d60800cf116d2ac819e081c0910002d8822c05b1400008080079f080099b001d3100285ecf200012c401940012b436a80050040888006608013810013c4803416e8dc00425f16c0002a0322bc006e080028d34193080180800239017da0804e04481c03ea0809401000610803c79e928000aac5f54001a,
  0x2382a4002e12b6a0000c08003e584664880020ae1e40030081d7fd00095c80580803d73014ba4803c3f323401340800745080076d002d2d02080800b510013d4806608000e50804a8805c23bb400052b9ad440014a0c9fc004e15cc5801b40800061080011b18513101680affe0009206797c0178080135d00e75480020b5418001607034400500e449c01201873dc001c0ce9dc001e0ff258005c0803d8500e870806c080587b0006b880a08e2df800149cf770004608007c9002814800c080ae4d00050480380fcb8c00d60952f0900003082b2080882100072c83ae01cf500042080ca9d001a0480e4080174123f19c80720801cb5000a20800808075070093d0801c080399100376880561dc0240006080399b050d20803a080033d02877c806e27bed00124080011904a358804413a3c0007e080032b0c8c3c8030223e340006083e1530003f88046,
  0x81070f0003c0812e0431a4048095be44005e0915c0d00001880186c4cc800c002bf38000656852400320801843003688801e0800b8d02f684800408000df4b65648006080a4f3000708803c080004f08000e30ea9c100b6081596b00016c8198080cf6100501481060258a800920800241080038f00d69500280c4cbc00321d1040002a01b404003c080051508005950080850076080729b00fcd880660800f4d19698c800e080ace10003a080a80800e5d12149081184c3aa002a84f3e10004c028db800060803383007e0c80720800eed0079c8800635daec0012083450b00073880a8080d8e90010688018ba23e8002c0802af101ccc080660803d37007f1c8058681144010e084d1f500004880aa352894014a02f3c0006a0d20fc0014080289f001d548022080bb27000300800c0801d3909c97880960800065080014b07335d41ca0800bc335fe18800a77709c007e0812509000108804402fd70002a,
  0x801e4915da108036080547100080480620800107080016f00df01007eb6bfb400ac0d21a400720690d80044080075506adc0801c2e4898007208030a902502c80500262fc03d290dea0002e0e70fc00060285a8003c08003010d9b00809c0801a69016008800cdb77d0001e0820a0100026480141a851400060863c000101e696000322bbc1c000a080061f003af880c60a6ffd700000c801401b4e400340801bbf005de4805a813438000802ed7800b40977e0019808949a5000050810218ab5c0016177f0001020816211002e14806e2bc12001ec08008410d680880160805b0f000abc801a081646b0003f88318b78068005a0f772400765ed3e8001801d47800120800593082c448018492ad4004208000b51ae050800e0801ebb012e5480101e1be4005a037aa0002c080041950ef18804648bfdc007e,
  0x2242000580809b2f001c50805c9ca1a8001c0801e2f001440802a080152b000e4c805a08021b504ec788018093f57d00001880240801f75060cc0802c3d973801da080014b08003df019265021408001a500fb04800c080393d0294fc805a0800bfb00d8c0800616323c005608049e70046d8812a10c8e4002a08009ad05022080506dd740007e0808d4100026c8172d6722000500803199041140800c0a05380094025f8000b408002f52f28a8808c0802303009b0081bc0b23d8000627cdc4000a08016af01d268800c08000c50ddbb0802a080050b00f66c80a808001b700e9f4800208019a300158882ce44c31c00780800b5724333c801e08037f3002e20804e086a8eb00003c801208024f7003c6080060800371072da4803808f3cc00120800517007d808022054324009809e92c031c080413f007d64800208006f12bbeb080065914f40046060a38001409e8ced000010802ec7d16c0042,
  0x131520006e0eb8440022079740000c0801c1300f528806208b28710000bc8138080015108003290301c501d43aa344049e080049d0082f08070053370008404ea680038062cc80070080d29d003dc880020d2074002207a010002a100f2c002605ac10003401bdc8001e0800f5300d9bc8084410cf4002a3ecc10006002eb30000c0807741000b288038190bc8000c080f48500055080160804cf300036c800c08000832b43c480500d2f34001819631c001e1c9640001603636c020c14a85402d024a214032e080006b43bf00805c18bde800040780c0005a08088a500b36480060808ab3011580804e752dfc001412844c002a1659b8006603a1b40024080f2b90005248090098f3c003a08108730003c08030080037193732080b61000035be792c80540800ffd001a3c801001a5a400e6,
  0x6eccc005a080033b5788b8801e080673f00041c80060804193001f90802812174000480510f0000c080aa5d0004f88012080076d6fe82c800c08152330002ac805a026a7800420808981000a14804a082cf0002e080006705150480260800e750a4ab88054080e0f3000f40803402b03800500d78780010d32b88008c080004908000ad2cec010034081add70005e8800c080009d07fc8080aea5338400a40801dd700740c800c38891c000408610c0054065a9c00240c6d5c00c0080005916ca4c803657f42005640801b7300172880ec1e334000180869f0004c03fb88007212dbb400425dec10003c08a04800140800371007a3080900800ec300133080f608010790b76c480be0806d5d001428805a080015b08001c9061e5500267c23c80010276fd800180212b8001a7ee65c001c080022d00d35c8002661c8800544ce3800010,
  0x808a490061c8801a0812efb000344805a092fc6700002080280801d9502ee30800871d940001e8b16bc001c06075c00320716d80112080095f5af95480ba0476d0004e9f33fc00020bbb7000301ce91000d6bb323c01aa080002928ad90848eb54774007c080335b00456c800e048860003a080022303b9ac8008080021d3b672c800c40da1c003008d9bf100002c800a049950002c0e9588003c04f040003008001f70114e08028080016f024db08096080007f080035502727d002a0801343012ff0801a0802cff005204800608977000120810cff0020ec80ca0204d8004a08124b1004154802408061cd01a20480fa081576d001cc880089258b8003473f4700008082d32b0001c0800c0b651800100801247002aa880140831a750006e0801c0800a97008b98800c08000e301e0f08008080041b0d6c008036209bb4009c080273700331c863003add40138,
  0x800329080056500720100120850ee100012c8012080071f002868801470e350003608613e70001dc805a022730000c08038c901e1d88030080281f00db288058080003d06c138801801f848001408983210000d0807e02d3d4007c08068170016a4809e0227c000e2081e83b0000e4830e03a160007617c3640182081187f0007f08006080154902c114810c089dc27000024806e0f0bb00048080033b0209e080a22c920c00160800241597b108018052a4000780800481047250801a01d774001004491c01a416c59c005a0800f4701ab8081880a1d86d000010800a1627bc005c0883f4005408075eb0012ec802208fe5a5000048810a039cd4006a0804ffd017b50802c080e071003a58800a226f2c000c0805c7700099c802c0811b810008e4825208039bf00c0b0826837d88000304b43200050080013d027c80800608a30ab000034808408002e7008854807629a780003c,
  0x1b2628035a1eea0c005445e6f400f00250140002080113900483880243bf60000160a8090d00000c80320801471086110802808003a900e5e08012080156b08541c802605125000060801e0b01946c801c081131d00011480aa083ec750000588030774db800120857e4001619ec18001213b8dc000eb0c9d8000c02d9700082105e0400ce16c6f005d0081c8830001d080c449fe4801e04ff4b8004e10053c005a0806fa300037880080834b31000118800a080002f0fdd7c8066080157f0112f8800c05d7b0000e080564b002fd480060295d8004608003a100c084801e0a8cc0004e45eed4001408023330049cc80d208008bf0034d8802e1f19dc002a085e4f9000078801e080045d01bc248068080b345000f1c806008097330010cc802a0a29e13000008802a0327a400d0080076101f9a4834407d32c018a0446e8003c,
  0x8084470005e0801c20fa4800120800b11538dc4802c0800c95015b74803a1ccc9800980812e3900068880bea5c72c000608000172e4640802a4551cc0042157ab8002c5293d000de0807b2b00021480360b37c210000088010080132d001ed8803808110c90007a8800c3e7440004c08154fd001f0880423214d40030081034f00057c806c0219e406c221c208014a363c4c003608003a9080055d00c80900405a1f38000608002650e295c8054080dbaf000144800c1a3b14000c0802c3500ffe4801216f260000c08125b90005e88038080eb390032f880040820275000210806edb6e6c002e080019908001fd00dde9000ccc33000036086dae10000e48012080078d019bf080260802b9900116c80160918583000048802403b730002a01a61c00ae1d4000003c080143b09f2e8809213e0d40054033c74023e0411c0006e0810a750004cc81b405985c00ba,
  0x80051b007a14801c0800043066c2480da0801ef700c5c8804266acfc00e404a6cc0030080440b0028dc801647640000243f41b80042080016f02ce44805a54e580002604f03400660800593046768806a08049690004ec80c005190c001e081668500022886cc7bd440001203413400a4bddc5400826d0ef000380416e0001208011a50233ec800416dd6c007e0827f4d0000a8809c0802ec1008400803c160458008689652400900800a85003cf48042080069d011c98801008a0ffd0000188032082bd17000074808208023090131d080420800cc7007b84808008008bf19690480600800eb1000fbc80883c684c000e062260006008001cf011da0800c473fc80016bfe28400860830c11000430811a6f5cd403a2092725f0000288064080527300be508048072900011408001c900dc3880020800c0b07ca7481981841e40018b17714002a,
  0x80103d005fdc802a28e6a80050081e07f000c388028080096b0047888044425680010c032298039e36922c0010084638d00012c800808e335d0000448010c87474002c02a5a400360818c9d000b9880ee0b322c00c8b93c8c0016080048b029e80800211dbfc00c403dd4c005a0800be100d5c08066478a34010a3504a0001e6b720c001624d3f800149164f0000c0800115473ca880461612bc00560800b290adf80800c01a8d8000a08000350800059111ffd01340800c7700211c802e29ce50000e0c742fb000004802e328c98000e0301ac000c08049e1001a54802803fffc007228eed002220202ec02ba0801645123e688310145068010a16edfc002e080003d041958804a571a440010064df40032080006702a070800a0848ba50001bc80060801d4b000c30802a08043ed05253c8062020698002a,
  0x802e070953c0800608003d703d7a4806a081001b0005a0815e028eec00e808281570000e480420808231002c70821c03616800024428d4004e080268300c578800c080004f0c1ca080a0080075702f76080080a316f500001080520800a3142f84c8168668424004a081cb0d000248803c06fbb0010808020290293808216065bb4000c0804d1b00061480dc5d8d84004208016eb00780080a2ce373c0062080007f0247e8800a280000573f86cc0302b05e4002a29dab000c208014e71a6dc480420621880004080631d000c60806e9541b4002e30cca80068110a3800723767a400700805083028e9c806e08037f302ad2882c808044a10003d8805c0800827002810804c080025700df98809008001a501d68880ea0801ebb000804821e08018df007918802a0803ab70005d480240910a1d00001c801e08050930017f081ea080db7300348c802a0d5048002c0d98d000aebafb9c0034,
  0x354ab000a20a85d1300000c800e1891700066080017b08004090169550094080008908002691b4bcd00c20805071008d3883f008002cf008728804e027ddc018a08003f117d40880980804e670004a88012080146f01e38c80e408071590002e480b80800509021c9c805a080878500b418809c080013d1a8830804402df68001e5f4b54009601c5a0002a0800fad00a94c800408c6f5f0000548012080266f0c32a080420b0a240006c0f9f000549efc880024080d99100666080068c321400840a9cd400743820640090093acc00120808dad00bae08030080025f10b5c080823eed0400f6165e70046aba824c004e069160000c086f5b700008880180800a1f16265880640800e5900bbb0805a0b208c005c080004f08f854802a08010250561b08042753524000608007c300980080100806ee90079e0803e0800443442894806608006c5bf5e98800a0d0af4026a5337f00038,
  0xa8ae080004656130000e080259f0032cc80160802a2502cbc880c61a178c001e01bba00018026eb0006c08009c7469d5880500803e65005de88352080138100abcc801e08000c712298880180a0ba800240800419089ee08008080213501eef080540892c830000e8800c26ddf0001e064a5c001e2c28c8001c5bdd60001eb90454003c08001f705340c804e080021d3245108012081650100017480064159e00014081400b000178808ab70eb40028080dbad00053480122e8150004e23963400e608032b30008a880d202ba3c0306080055d01cda882a413abb0002c04a3d8008e254a240018080b1a900687c8084080132d394fa481d6c2f4980004080ea19000150800608012af0396fc804e080016105c928804808000b503022880fe483ca400c4039c240036065358000e0a7534000c3a88ec0028ac9914002a,
  0x80011b080019101da69001e327304002a023ca8003408000ad02fa9084fe0942b1900003c823a0800011080020913fec10030027ae0002008022bd000be080b21bd95c0096026730000208137fb0001cc80160731a000482800007080001f2bb931002605ae5400640800a674a6c64801e080013905b38080200800e5d005440804e6116cc00160801b2f00dab880329d3afc0168083f44f00011c803c057004002e0801b6b001b3080260800755082e348042086de0001e085ecdf0001ac812c105bfc0028a2eb7400b0080235113469c84740802881000f148094ad904c0068053b94004e033d60002208008cb0111cc809c08000b5c57eac800c08078e50012cc80320d78a80030aec338000c01c3f0001c03e238003008002f50441a8805a0800397008bd480480868dfb0001a4801e254748000c080033d082ec0800659bf5c000c01cc8c002608b415d000070800c,
  0x8034e1000850802e0800e7d1794b4800e0800b6f002a9880060808423001f248006080247f0a88e080a20801d6902aadc806a083f9e500013880fc0821a2b0000f081e89c52400358080349d011610803604d0ac00720800c9d01b540801a6924940024080061700452c807803701c000a08003b3087840801408001f3a9faa880040808b0700303080180800f29001e60803c72c0a80008081f0390001b8805e04cf7400ec0d118c007009c148500000c80022c52200018080087100787080fc110fa80174080177712f3d0800a08030670155948098c1888400a80b39e4034e4ab2e00046080636d0010ec807e08026050361388014080138b05adf0800408003a10240d8800603333c003c08023ef0687fc80420802cad01ad60800c081e5b10000d880620af67c003a080010d0290d0801488ded800040803acd001320800c04f878001408021af0347e08012cf04c40010873ef4019a,
  0x25fe90002c18e378005a080abdd00386c806408000a33bdb1c803808002651f6ae4803c08002592589c480b4159a3c000c037fac007ed99808006608018eb07619c81120eca48002c43c6d0000a080927100672c800e0800dbd05ab208034954ac8001a4ebd1c0022c20400005008fce0002808000837cd79081d008008532fdbf08040080112d0529b080200801f39121c7080a60802b6900738c8090020c94013a377a5001080800d3d001640810e0800eb1000fa480d0080006b08001a3029b4501f20800133080022304476101108a5200002a0808dd90087c480284a21ac0020080103d036d4c80d60806713012e10802a08006650027248002080051b03cf58802811b9c800260801ebb00385480ca08036b906d1b8819208014a100a9d48012050d6000422cbe54000c0807d5301640480260805dc100030880720800577002ccc80487d534c01fe080ae9b001168807608025f900222c8056,
  0x7c7bc02100800125131024833a0803a6d0089a081740811d8300034880182d076800060802309006a2c8002219988005204db2c001208e4d00030080003d3dea508068080085d083740800608058bd01b1fc8046080392f0007f8805408063d9003180804a066a0c00520800985265db8815e0821e830000dc80461b6c000032081fb0b0011e48046080127300c9908008080003b09530080180b857000a008000df019710800c08178430005e8802608dce1700005c805a084a68300024880a2080758b008074848408000b30e3454803021dc8c0002080751f000a2880120802405093254800457921c00c001d2bc01520804bdf001e98802808007ebaa19a880740802b3d000ac080060812037001e74803a080007f0207c08006080090705a5f4802001bea400780811291003aac806c080082710102c808208001154e274881ce084ec170002948026ac1bc000b80800e4b002d90845c0256c8000c1b37800078,
  0xac8d5002102426d00182080097700290c802e08096e5001830801808000ef0146a0803801ea3000120a91ec001c1c5d2c003239f2b0004008007db07bc3080e015a3900004080760f00028880500801d7d0069f88016080215f14439c80360801cb7034290806e2084d4006608a70cf000028824609b412f00001c802e27f66000a4743248064008015250013c88024232590001a0fe0a40004080068501e54c800c08007c9100b6c800c080013d080014b06d915002008006d3002584800608003fb017c788076404a54001e08003a9005d30802008023d5009bf0801c0a09c80038083991100045880220813153000f9c80f66dabf80092210aac00541914c40024149f9c00be0801b55118cf880200ae7d6b000008806c293e70001c0800e210ba76880360831e2b0004bc80742a9ac4006408132ad00269480b00818e290005ec807804d50c00d00bf2ec005c,
  0x8040f7004648803608711c001064cdc40048080327700434480f2dd92e8010208039bf0021d4807208eabf900002083969ff32c00e416afe402ca5490f8010e080059501a09c80ba08000590395f880640800a2101e78080a201fa4c002a080269f0e86f88018091e7800240802267001d70804e0800fa316a70c80080854985000064809ad24cb000120829dfd00036c8038080a351006494800a0802195010bd8802408051df002220806808001fd8005d0802e0804919004f5c80420800aab224070811c38e928001269c64c000a08007791018808038080062b002f908034080803f0008e8801808533a7000048803c080166d0e0d0080240f9948006608003fd36b8ec8056081374b00224080520805fb3024fcc80b4083869b00047480120800277025770801a04486c006405a5ac00ec146d7401de0800373008b808248080a0e50022d080240806641001e0880100897a4d00010880060849a8700003c8036,
  0x23b6b4007608016193045a88026737854002a080003d08000c5048ff9406c08c47d7000040805e080629b00032483a41e64e4000407e9e40032080094f11d290800c08000fb0825288036369ae400360818985000d6080404340a000122ea5a4001e0813c69001680802c050e58002e0828c430000b480f008002dd0eabdc808c0808ce9000244810e080013909e9a88232200000b639d44812e027f2800f6020c74000a1be478004e080035f01ac048042021c18001408012b9017f9080c408003f101060880180807663005058826a1dc72400560800137595ec8806a08039290311348006637f68007a7526cc001e0bfee8003408001df964800803c09e099b0000188062084579d000254807e08001a50daa28809a08000c5080024b03ee15001e08183b300022880b0687a58008e0381e40012047088006e0bb087500000480180801acf02825c801c08001011ad20480ae2480280068,
  0x800095080050b0314c501aa08001eb9d978880061c69d4002c08008bf046724803c0812d55000814802e1ee3d000141e8728004001bee800180810a2d000108802a8d9bf4002a080009d04a6d08014084ecbb000368808e080246b0294cc806e08ea1c9000010804202b91c00de080152b0aa930805a01a9ec000c081d2970004b48036047e18002a38a6bc05dc0801169003ee4825830d784000c6df7fc0016081870700178880180800251006858800c0e9bb00020081e38f00059080580a06e00008080035bb9b5d080040800a99392d18802a0b21f4005604a498002a081217300010c801c0a02e400260803bff003130801e0801dc50011b480107370dc001802a36c002c09835c00280811f75000edc808a080397d0016f880de082b9390006b4807846eabc01b60800599002c10806808003019cb740822008039e5002a0081c20869e5f0000e4800ed80b60001e,
  0x4b2a9000421467b400140e13c400341cf14c00120800a7b671148801e074cf4008408647f900003c846226d990001205dbc4006e08000a3080030502c291000410eb580014599ae000062d328c00040800a490168fc803840667c000c3413740030177f64005803821400a4080f00100145484ba08025e100bc8880620f562c001e645a78004608008cb0188948026042aa0002e08047ed023ea480324af320001c08004454cce188140069f980066527384023a1daf6800040803a87030ba08042029fdc0042080036d09490880081c9e980010082f85d0003d8809001ad480018030e280008038248003056db98002e1c64940006023dc0000e0da21c0012920000018c2d2c680334080f4750049808090558ae0001a13852c007c08004a3026e74827c,
  0x801f91011d60803e080006108003a10e0e350046080037300697880325f8bc4002a0804d29026ae080c40a13e80042c6db540060080006508008ef02360500c80711c4003008012310191e480720815343000680806408004cd6cca9880d80803feb05ba5882de25f5d400281dc0dc003225aba8000a103d04006008901390000cc8036094008001408023f9002230803a0819edf00030c806e080005944782080d2081250900067c80d2080ee6700156880a2a3e8cc005a0802f51024be080460463bc001e081ceb900022880060834c0700072c807a467e180090082b89d00015882560664740134083429b0001f4801c093324002408156a900078c808c0800f53015de4805e73fe30001825c0e0003e08000fb7fb4c480240ea25401da0801b59001b2881ea0887f9d000024810a080006b0800293070e41003a081ad0700018c80fc08008c304dea480200b722c001e0660b800520806bbf0042848012,
  0x146870008805a66000021a14540052084aac10000a8802006a168001008004492504b88012962694005404320c0006027f00007e080006d08002230efab5000e026ed8000a33cf3c004a0fd4c0038e08128d7002a0c8012080001d1194008008367f700034080722f000618801e08097cd000d5c800e080082100c430801008004a90096f0804806be80008a0a45ec00a808002f508003df006025005408008bf530ae4804802505c00320800727005180801e32eb2c00e20801ff3003480802a191ba400b60b06c00028080022d132750802c080043f0099c880c008000b5187fb8804808021970168888058165a0800da080079d01b4b4801608096a1001158844008021f103c478804c0800827042ba080140255c8008a08ae7430000a480be0800529019f38830e089d93900009480120805a9d002d88805a3203b40010083d445000054801a5b1de0001008000970362408030,
  0x9c744100001880d4080074f0ee070801c3030d8000616d31c00185f9094004808003775aa4c4800810348c0060c27fec0076092ce09000030807a0800133080040700cbbd007e0800125bc3ae08016400314005a08022630d7f408008080a11b0007d0802802c2e00054067c3800aa0bad04001208226270005c080760803dab012da4825a01bce0045408003a170ae68803603b0dc0096032ca0001e0802ccb007efc80060827fbb000618805408002dd204d5080060517d400680804b8500dc1c804608001fd762af8800e10058c008408078d3009e5c803008018c700216480402586fc007a08c33000a6080368f04734c8036246c1800720809ded0056dc802a08005a703a020805044d6800012019e94006008013eb01879480400a536c007815fec4007a037078001e08007c300394481ce080048b023c608132080183b000d3c809c0222ec026a,
  0x22740000e080e0e300349c803c39b68c000a08002ef024a0880720389c4008c01b304006008001f302b58c815a06466801fe0800b230078b48012080b5870013c8805c12e030007208002a517ea2c808808a016f00003c80020844b550002d8805208049ab039ccc800e2b0ac8000c08027c100aa0080465a4efc0084080103f0013448002158e1805f419688000424adcf400100800557031efc8030982944009008055f3002b7481b808001bb00aafc804802f174002808001390117cc80320cedf8002e1d793c0018086e9f300009c809e08019ed0025a0801c08000c1024b588020273658001cbd26d0001810a70000360809e5f00867c8006080191b010e1880c2a2e68c005e0289c800d4047260015008001c926d4008072080b8eb00188c8010919bb401e208003730e4a8880f0080017b080021d057399011805c7180452087186f0001b48046,
  0x228c000560800e5718eb4c80640800ac1002db480480818ed7001df4800c8103fc042208008bf121c6081d808020110007b080300814b0003008012b30694b0805a114324001e0801ddb000f00804408001a50406a880063466ac00181029ec00d6057ff0002a08112c0078080b2d3000f54802408016f9001b6c802c96c94c003681c5c00072081605b0005fc80820800e6b2e86188146080024109c1cc80720f9668002a0800511003fdc805415097c00dc222d2c006e088e68013c080353b0395a0803603378c005c0800119018f4c82aa0800dbd0763c8800608131e30003e4800208004090a55c880820804067009f9c81f4080003d08001fd230835002a08002e701c1f880103ba04800180819aef00064880de080e14300108c804e080ba7d001cb08264ac7148000e08004a9008014800c080299b0832fc80300835f9b000184802425211c00402bcc8c01e22bc0780064,
  0x1a7818004641c97c001283ff880002d72c2400340888111000054816e0f6e7000500800f31162eb080780aac0000220b63040006080162520493080060800af10605c4800e0800cb3003668804808010b1005f7880a2086d64900007c801c0802be70026ac811c0825a7500039480e2080006d102480803218fac40028080048102dc6c830c08005d1002f9480ea080086901bae080d23367a401e002b20c01c2080092f00190880442710d0001eac582c0024740b54003c0800b5d027a0c803c0a6a6c00180805e570240148064217e0c00f001c4c400140f0c7c0042033c38002e0a0afa900000c80080800be10028ac800a28af58007e088704002c08332ef00007c800c21788c0036274420000629d3140270060c4c01b0082376500049c806603206800485fb2b8006a60273c001e080038b006f188054,
  0x8000891731f4803c0802c870904cc807c08009070018cc80b60800b930446c0809c08069a3023578801c082a16f0001508068048e0000160814f57002eec8018081adf5000144800208013eb13d620801602712c0096080ed650017b8817ab38c7400aa080018d028000800c0a42f090000088042080684d002bb4800c15124c003a0800e2f0011e880206b88e8001e39c16400340800841036bc4806e08068d1007978800c0ceb0000069e555c003a5b3680005a080c95f0002ac805004034c000a080188f002298804a6fcdfc005a0807267007870801c08005cf0121388012a5b91c01500800209080025f00f11500720803e33013e90812e0806d7b00a33481f608017c90342488074080017500a9c084660800977040fbc800e0800b89001d68800c04f24000640823f99000078800e080085904b0ec80fa433218005a0a3fa4000e368978000a082d9410001bc8032ad0aa00006c5a43c0006,
  0x2a66cc00320b0e5cd000008804c40d100003c0801faf070188801a080af99001aa4807841d32c009a08008838071b0809020d09000ce1930b4004e0804f49000ff8813609635400ce0d193000ac1a5608007208001192c5e248078256734001a5b3010005a08024cd00779c807c0282cc006e0216e8001008001cd1343b8805408001390b7ea080a4bca418006608906c02bc080018501da24803008003590262bc81dc0505cc0024088583500008c80fa080052f2d99c08014080028701a0688084c630100078034a2003b818747000360806d5d005f04800c10f02c000c080107b00264c8002a8547000360529dc000408c4b5b000024801a08020b10009688004277da000087e06d000165bb1ec00120802ba5000f00802c05c9f8002808002591f32a882b8080c7750002588020081fcc1000da8838e0801e250028ec8038,
  0x80020908006f700c60500ca14808002b2a0f83c012608002931b063080ea0800d79005e5c81d44f0ca40050080463d00538480300801087238d0c8018110d44003c7e17e4005a08000fb4bab58803408003d70083d080680803d3f0005c0800c0801af303ba38801e7a6ffc002a2eba18004612c78c003c3c393c00ba1cfaa0001a08062fb0024ec80280868a950000e480a40278fc003c08006531afc44801003165c001a10000134c3628c018080152b01730880120a2664002408008dd5e20ec800a080358d00460880500804091001e98801806b3080066084db690000f480ba27d19800040d0440006808016090487f081440416c802ec81cbd001e00800239a8309080480800cb5139bc0801a03f7540028080363701874480ba2716080008222de8002e474d44001409e7d400600800773471ca482d00803df302a43480f412bb740078,
  0x8035a10037d080060801c130049dc8006080032b0432e880400808e7300c5b880020804a7d01ab1c800401d76c0062080017f01577881420800d1f00ba6c81520802e2d0024808196080189b005004826c0812f970001fc81e60568f000d20800fd9001fe481720800acf040b188024080014b7256a0800c0800133057438801ad8814400180813927000ed4801229a040003c0800377080060d00b4c90016089c4f70000548062080098507eab8801c0850e0000c08050470061f880320800a67707f248046080006b080028d03e7d900540800101011370801a02fecc000a323b38002a08001cf05d93c805a3a24e0021208bc95900002c82a6080788b00401080346ced18012c5883f001520869bbf00008c800410c2cc008608001df0f8ca8801696fbf400140800977180de48016080127d281ad8801423dc70002a01a5ac000403414c00540801e3d0df9a480380802beb00097c8042202c5800244657d000de,
  0x80263f0a001481042f8dd400a871e654002208000950a5d6884ec0ea300015208006cd02948c800a0800335131c58800e080396b011b64801008001df4259dc806e08027950afaf080360801f7b0058cc804e030c0800240829d410000e0805e8f90ac00082fb19c00761673b8007e04c0bc000608004550131a0804e08007f7219f3c803c0802a6d07ae7480ec080b5e700073c80d208005114f3bb0804c100002f395e6882e808e200100001880081ecdb800100ec7a800aac498dc000c08002d708002e70095ed000c0806c190072bc8006080062f0060f880402cce9800c008045f7005e08803807e1a8021a088b52300009c827817b4d4004608001e707f96880480805a0d0002b88044129fd0001c56ec98001a0800269080066500606500420804b6500104080720800223375c7c80100800061297444817602d49000100805fc500555080480800be10013e080200264a0005e080570b000bc4804a,
  0x817fad001c8c8132d08228019a0bd0640108530bfc002a08026690c56c0800a08068ef0071ac8012080028d01c42880140342a00016086394018e080012571de48802209306c700000c804ec195a8003e08000710800115272d15001e209f0000d02eda6000f047fb8000f0080016128d520804808515830002708044c2409800460b2fd400021da6380024258f70003c08d7a8005e27213c00744bc974006609156c900002880ae0802f510013dc8076080055d04f980821e189f6400fa080064100bb5080c83c4340003a08092150003e4811410dbd401dc08008830091948030080157d087c5c804214e9280066291d3c002208000e3536838803208281cb0000d4807c11099400fe1a4ce000dc1355280002080b735001f2480282a2ae40008080bb09000724801608046df001c6880d208053ff0012e480060807c8b000708805a,
  0x2bd3140030080fc59001ff4800a0a840801d641e57400820801a0300a938841a08035d50006548044081154f0003c48190080576100134480020800161080017b013da900220800241013c4480d808152d70000b48012080154302997080600458700036080035b08006f1005bbd002a082aa070004b080084fdce0001e0825b010007f48024043c04001807eb8c00101ab824001aa5e128005a08089230064b480c602b9b80022080810500068480bc084acad00006480181a692400a808154fd0000f480e86589740032184ad8003604d35c002e08072ef00192080a48b1c18009a4bf75c01f208000710800277099fc1012c2cef98003002cc28000204699c0016080224b00fb58800277bc84004e0c27080042080143b00862c803c0805aef000fbc8070080119b00f21c81e2038c680024097eb0005a0c6b4400405eb45c014c0d635401e4,
  0x80074f011d008026029f3c002208022a302f9d0805c570e08009008012790011c88048080293f0079b88004080089b519600808c469eb8004e1e01c401d808001a300c1ec81522ad058033c078c80011808000e901ce30806c080944b0118388042137b8c010a08000ad01612081560802c5701618c801e08006d9002528801014f478002a080043f0ace548050054f4c00940801505002fc4800629b230001808001b10658808090080cee700036080020801b4f005abc80360e66b00060080134f0249d0809a08001997ef714806e3e9f60001017a00004fa080115f083df4817e0219300030082358b0003908018080002b0aea8081380800d030017d080121a4984001a083749f0000988072081ae31000214804c0800259023034803808604d50000ac80220f08880038080153d01188880546e761000240801f49008de8804008017cb004398800c99fb10002023089001c2,
  0x3e7b54009008fe7c100002c811e5ba1d8024e02381c01fc076ddc006007c76400c25697a000160801c5502313c803208043a900c7f080360800a93002d4c80160800871003408803608003f1020b44804208001510ddb08800e080031d1dee7c8006694f60005a080038b08003df011fbd000c06068c001c0201fc0014100000d99dd74800a17dea0002003f1a00082021bac001a097b3800ca0800a6f01889480bc08015d7314a94800408013df182d5484340800e09790b1484f80800c0b063f748004678b040014021cec002e53c730005402ba5800262fb3c4002808061f102792480020805e85008738800450cbe0004208018850089dc802408001990800313017ebd0050024374002a80c4a0000c081205f003f388064080082102598080320800d138cc3d48030081365b0014bc812403cf8400060857a4b000078800c0eba70002608009894df1d48082,
  0x801565215f54815a0804c8d0062d0801808000a726dd8080480ea2d0000e0340540006139f88001c0808333012330809e0824ab100008c80ac031314000608026b300efd0801e5412cc00244556ac003806007c002208008150d2be8806e08070ed006cec80220808f3f0016c881b0065838002a05da8c0002453220016e1480fc003a08a2100522054fb400088dd66401b6081e62b0000d0806a0801c19009ef4804e08c220003e2af23c00060803fad0584f8801e08001e702fb84804e08055e7000400800635a754006c090110b00001c802896c4bc000c0800593002b74809005478c004a080ed41003b00801e153ff40016020da800ba08003710093e4808008652f300004c803c028fe4003c081b60b0000c4809a098400001a41d1dc00160801aa701536080365b34dc00440cb9feb000004800a0800d5507fb788002,
  0x68bf0001e0800aed7fd9ec800cdc312c000c08034f100121c803c080026b007bec8028080202d10a3ac807208004a908004bd005dd9016ec11d54002408003fd003f8480300aa60dd00000c8038080027721a004801808009eb0cb344800c0826a8f00006480a28caae8004208000ad0800239101fed0006655aa8009608002c523356c805430058c0138074d740336044d98003408009ef001f50801e08001cd01a45480060804423023b68806c0800209008fd0805608000df08004bd014cfd005a08020630058f08022c863dc0032491b880016058a3400bc0803d430003a4811408174550014fc806a08000ad08000c708c7a90050086c9d7000028806c0800427007910800a080039700615c802a080162500c9188080080302905f82881260bd6f91000004822c0809d0100680480680806c9100160c80240b671c000c04793c001675cc78004208005ab028b0c801808023bf0020c4801e08002a1014a188146081a5eb00089c828e3835d00096,
  0x80426100597880340800c8304efc0807808006df91ee7080960587dc000e096838005e080bf3900171c80140adbf400280800305119ebc800208006c50023f0803c1c8248000451393000e4048b8800d87c79e8008408006176940b080aa04890403006493c400a2080018508003b9021099000a080038b00891c807a24db700010195270004208317ed00008480560800dab081a60802203873c001e1ff02000e40809d5b000f48801201c32c00180801ecb00e5bc8006058818002c08068e1021e208112080283d05d02480b4080078b001f74804808005273e88fc8008084bdc900013c803c085b1bd0000a480ae080079d002ba080ee0853e0900003c822ab6749002b60800acf002ab48222060c00000e0806d6100164c81180802c1701b7d480060802b4f00df388012a76c04002608611ef000028807821eeb800346dfe600150774b40003e08002511ac00c805a,
  0x97074300002c83960801169002468802a08001cd05730480280800b6f00171c800839641c00220ad5b0002608052130006dc801608003df025c08800608000ad0174e480542f31b4001a100db0001608000e506975c8026080f7f10005788046080025f008ebc805437bdd4001808092c30054848024080142100d86c8036080260f0006c0804208008050099cc80140804e8500e5fc803a0822f9f000120809e05d6740340080013d09852c8008a5a2440022080029300b1f0808614be2c00ac6e01540090081be6900020480300808d5b00374480800950c37000014801c2ad164002a0e8620000213261400348c5554035006338c00c40800151080022d02b88500720804cfd00a3c88026080024b06a414803c0252ec004e0823d5900096880600800c9d002cc8804e074eac00be07b9f0009c08005e705bb48800c236d6000020800a9705f9e480601d0d64023a28569801e0,
  0x807fb50003cc80860801eef002de0806a080dccf00024c835ca9587400ae0800c310027b8806a2d92c40014ac5d4c0046027a50007e0802519018dec805412557400a20800071055a288186080341b07344c807a08009d919b278805a0816249000b74807807c87c006c0802ab90009ec806608000590763c0806608005b30629548054d3943c00280800bb70f180c800c0809b17000834805a0801541141bd0804a0cacfc001e10cb20001208039a7068d048048080d4b10001b480061b72e0001c08002b308004070145f9002008015970088b8803604cc4c00be08172bb0000c0807826e5f000300b32b0000808002f527cd6080ea08008bf96b79483ca08012710015a8805408000e30ec55080600f83d000140801c3d001c788022089062b000024800e0802e97000728804c15a9b000020800083235b2c80725411d8005808002f91cef7880660800287941b2c8042082bb07000078812e080017507f204812c,
  0x82bb55000060805008001df0744808042080035f0419ec805e0ffe40000608006c5038a54804e15dea8007e0807105011a2480060546f000c63f444c001a080033d00cdd08064245718024c0525900008080165527902080047cd9880042629f940012085be35000270808c080413b00efc8801608009d9024d7480140274ac004608002230149888008092ae800101a10180060080051b0045d880081f72b8000c53b2e000d00801ad70012008104119eb801a80815c790005e882f008052c30176788024080002b08000672244810048486310001608158ad0000fc80140879f430000ec8022080007f08000c5ba4e19000c0657c0001e080013900c60c801e08001851c56d880147b412000120800b1583177c804008018b900eb74804e08000e308004e1027061008a09b266f00000c801408002e706f55c801608011d73c0e8880840d71300002169db400108aea6c0012094d28001e,
  0x801a7b034098801208058d501368c8068080164f005ef4801c080c5090027e480022ba2e8004c0800611b589c0805c01e5d80088080364f000468808605411c03000be9c4009a08002ab7462f882c407ddf000380316400172080068300345c816e51420000608316c0008008086390002c0800a528c3c002c59f3740058080160f00146480081884ec006008013c300185c805a0804859011de08018ca73900042080094902a1e48006049a20003408000df080014b020ad900560f3844001e080076d648f10813c080040f36e89880860800f6b03688482d60d51a0002e0801127003444803008007c90051fc806632b8d800620802e85001fe4806430cdbc001e3af77000c29abd04010c0801f9d0bb134805408094e100426c8008089734001011c79c003c0a3308300000c80920800e27001100805a055ccc018004e61c016e135a900028,
  0x1711c402bc0802a5f000bac803608005cb0202688024080085907afa0800608065930013ec805c080075508009250026e5001061a07c0036297f900060080122b13aa908048080074501d1008002125fbc02f402d9ac00660817b4f0002a880d203b3440016a51ed80006080977f00b4e4801808005db548a9c802a029a780024080006b140be0800e6e6a1c0028080015b00dd1c8008088775100011c8016080076d1e4ae88060050e38001408003a11b7510819802462003ee0aba44003812e7740070083005b0001bc805a0a5900001208000f1011bd4800c0800af3547f5c800c17376c001408121a50010648114030e44039608000352d26f0800a0abdb8d00000c80669a4070009807a4a0000a0ba264003001f554001208000c108001c1030b59003208032e9002dc4804208097f700f260800608083a70009748004265e8400540800e750025a4807e01dc580030,
  0x22f380000809c3d0000427db78001212ea6c00260b6db8001e0801ef7000c2c807e0803f59010ac080240ee138003608030b90078ec800408004e1b3aedc80360802ff90179b88066080023900b67c80d220e818006c2e479000200800d0107b23080a60801e3d15e2bc806e0af16800b419ac8001025c1fdc010801e07c01d40919c40028da50d4002a080467f0044a08030080009708001eb189841003008004cf01d3a0807a0800233a886bc807cdbf6540168080413304f32c804e0800a7f00bc58803e2919ac0082080007108001b70c7099003208122ab00013c801808012d1006db4838e09223800ec375e0000124f7f0c000c08016eb0e87bc80040832c630002c48006020f1000780807b37014c4080080c43d000285089200030080005307bc00807808007c9064d70801208079d9005cdc803c219d44001408220250000a4801608000895812e0822a,
  0x801ee3046ea0800c081ba7f000cf88028a0f93800960800943121e8480081e05fc009608020c301e0d0800a2b026c0002080a1a50003e8803c026980002a081e9c000a080052f039a98802408c250005c0802c5900d0e8803a095f47500002481c22566e0038a080187703389481d025369c003c080206306c5a4800a04ed20005c080e995000a78804608004ff08019c806c84ad4c003e0800259015928802233fa8c00148e741400e2080492b001518803e0805dd70113ec80240801dd70051d4805208488e70002d0800e081073f00372480100809caf000294800e08010fd06a9d8805a085fe210000a4811808044ad0003cc813209489002e453cbb8001802c7c8003008481bd0004a8806c0800053080060d03aa210048080080f1da7f082082112c0003c588ca80006a6dff400240beeb4009208041110032f0824631d05400ca0800dd503dbf080a80902a00030,
  0xae26c005808027c101740c80c608006d900f69080020427e4001220ba98001e33721400540818017000854811e187248009ecffa4c0390ce2e1c006408021c702583c8012059d0000c059da8002c0b0ba00002208093950004bc801a0800f95344218805808014b7007a88803231e76c005a1a1ac000160800dab493ee4800804c244006008ed9c500002c80c00802197039404800408004c70263c48030080946d00033c80bc27130c001c080030503ca7480180531cc00660800b9303b6108062080016f009e8c801c08006170161ac800e07506800400800241022098809c08000c10623a0806215b0ec0340080bfcf000aa4801408000f13d08948004080011937a0f4808408aad4003e07fc28005a08066b9000434800a11862001a00879837000020809008014cb009f40807016e06001640800f0d003ae880e8080002f080011b1e41b9006c08005930028508008,
  0x8003d111974880080350d800220ef88c02f40ffcfc02a830379c007e0800fef00b470818a40286400c0080051b761de480c04c73dc007413150c0048b818340036080569b003518802e1a0b440018bd73bc000811c50c001e0847d370003a0807e08237730000ec800c0f826400a82ecb2c00182681d4005805e77c011a080568d00d0688008268298003459607000020800e1d026f6c808808001fd5e752c808c0800371065c0c81ec03f6bc0210895184001603b9a0017a080035fdadedc802a3ff8e80042080059302e05c806008017270045e4802608001c91a2538801e081f5550005fc80ac080747b01c43481f208038a7000510800608526fd000234802a0609f0000e40f2d4004ea6bb18004808001e749949880580818e6f0009a8805c080078d00e84080900822a1b0009a0804601a1b40140d80bec0024,
  0x823ac5000360806608000d30dd8ec820c11c6a4025e3dacc0007c0800427b47908817607238c015409e904003203f710003621dc940046549a68005087072800129ae3a400340803aeb002c9480ba046698001808013bb18cf48803008021350315d880140800dc900be0080340803a630427c8804804b678000e08c18c00c408001910d3a1c8018152a9c003e0801cb7000f2880300805b01012ad880160820825000b04802a03e74800c0081b9c100049880444dad10017e080095f8792dc835a08080cb000ae08420080099b11d8a0803e080056501c4e4801c0800dd500339c803603aec0002a022c8c002602726000240801bd700a4a88084080077900bd1080728c078c001208003b30a60d88024144c80000c03eeb800160807ef7000b1c801a081d5630000f8801808006650100588012119af4000a08000e9018ba08032080038f0100f48082,
  0x5e49800180e5aa800420744dc00720800059093e00836009cdc0000a0800b653fe70c805c357c1c0028d576a4001e080060d0144d880680b705800303cf44800c63d08c4006c08095210019e4804c080722f00719480ec0800013080042d13e73d0028080017559714480da090e60011e03803400900aaacc01280c5d5d7000004805a0803497010780801c0803cdd000558808408001f70ba6c081f2055ca403fe0800119042320800a0401f4000824ef5c000a0ad628002a08182a5000234800610025070028c8807a08080c900b224801295add00046080026b01a70c800c080095900660c8038295154001e04b7a000d608000490ffa5c81c4080a5a30001ac80040802485054e1c800e080d15d006cb88042aaa23c007808003ad15c974807c01a90400ce080006103da00802459fe5800420800ae5074a0480d20801d1b113690801c080006d0971b8803c,
  0x22925003f6080a24700a204804c080101f005154807a08028c1004f288064485610008a0801d630033cc803e05074000be0804337005664801204bd20000c039ca8001a0800e7d01c2a4805208002390bf310802c0fa79800a0080016f0d84f8801a0fbdc4009608032b7012a48807808053e902be08805e0800175016a4c801e0803853000750806e0801387001b14806408001cf1333ec804208003b31a6418844a080b1d3006f248078080016704cb8480600800043047304803c316a1c001e08012370182d08008a71920004823f8f000820806781000f54805008018550125e4800a080035902e2d880300804ed101825880260800bb9038edc807808029f302b124801808004a33b2384808208002c50c20288038,
]

theorem S0 : RSFrame.seg 52999770000000 52999770997964 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010410510000114414004515045504110451514454514554504111455454451150510514100514545154454515554411514515414411555545051455554555514454415455555515555454555554514554555555450555545555551555555455555555555555515555555555555455555555551555555555455555515555454555555555555555551555555555555555555555555555555555555555554555555555555555554555555555555555555555551555555555455455555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999769991808 0x0 D0 7633 = true := by decide +kernel

theorem F : RSFrame.finOK 52999770000000 52999771000000 52999770997964 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010410510000114414004515045504110451514454514554504111455454451150510514100514545154454515554411514515414411555545051455554555514454415455555515555454555554514554555555450555545555551555555455555555555555515555555555555455555555551555555555455555515555454555555555555555551555555555555555555555555555555555555555554555555555555555554555555555555555555555551555555555455455555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999770 * 1000000 ≤ n → n < 52999771 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999770000000 52999769991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999770 <= b) (hhi : b < 52999771) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999770 52999771 RSData.cov b hb hlo hhi
