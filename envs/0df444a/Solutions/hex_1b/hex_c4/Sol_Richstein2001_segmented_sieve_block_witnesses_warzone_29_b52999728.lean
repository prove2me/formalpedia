-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999728
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:43:44.34801+00:00
-- url     : https://prove2.me/submissions/7002fbc2-dbbf-4bc0-aeed-6a36cdb9d8d9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999728. Every even n in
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
  0x43748400800800f4300467c8096080010108001cf026721003c0801ce100ddc88046083633700018c807807e204001a09b158001008028bb05ed5881d008002770800709007ce9000408005ad01a0d0801a0800fe900d30c800408000a72a4b9c8078080247900c09c800c03b7540014080085f245e3c80400f0ad4001e08001370800199077e3904b86939e802e2053e940004080249b097a4c808c082b17d00064c80100800e2100d5848054080c4a500077480920800cfb0e9138803c025fd0004e08088d30039ac800461ac1c0020070a14004c10000e90d06ec804e080032b2f2ab8805605eafc00060800125036740801606663c000c080045d511dc4802c1b33dc0054081fbc00280803853006a14800c27b3dc0024066684007a01ae1800340a35f0001a01eba400126e4458000a08000df5fd39c800c092d9c001e1340700068169d2000a60815151000f3c960e,
  0x4d26c80098080134f00407880240801343004930806007db1001306a71f000cc0801bbf000e588038071248009023ba78012a10cc1403840800b65016b0c801408008715a7864802a160510002a085da2d00002c80240800251130d6c809a4fbe400032080c49d00228480362f36500006112bd40024080179500c044805a086699d000028805e02fc64000e0800da3050cb081f608077b300021c8026080786d0071a8810e9fef6c002e0821deb0002a08140097a427000020801c080010d0800347018f19003c08003b3004230800806df600066080013d00d484815a906ea0003c100001d080008b4d4be9007a2ba0fc00161061b8000808004cf088018802808000890470b88020523a18002a03b5b4009c08034450004c485e6067c5000500cc3d0000a091c90b00003c80140805ae50037dc805a0794000016080b5ff001d94804808b210f0000548036083a2530001c88066,
  0x80003dc97f208014d919a80004123150004e0d073400500ea5d4000a0803383000a20802408004810800649003b590218080010d080033d018059020408018d70033e0801c0a09c800540804c55002280802a08001cd08004c100caed0044adfd6400a808396eb0003ac800a0834b550003c0802001ed00001c0800251008598802a08182710005ac8020080207d01dddc800601b05801da34227401980839dfd00025c82e00800053049314801808006a103ff24805065c4a4001608000891f9c38800608018b301f374802610000291d9a508042019f6c000408c544002a3ea210001e2df38400aad0bec0008208709d900003c8030080789701716c802408030fb05fafc801808045f500341480200800e1d0042048034080052f00941481920807f5b016e4880fe080010101336480720227c800284b5aa800840e35e0001eca7724001a606ad0003a0805975001bcc800c080096b001824801e,
  0x45cd8024c038e50000e901214000608088cf004a38801e0805b1f008a5c803a0807b2b003d3880a20800407bd144c802a080048b08005770034e101a408928db00010882940311d000440b10f8007602d7a4001a2e58c800060800581038e3c802a0823e910003588034080b70d000300802608025810ca40c80060a1c9890000088048080064d0169b880be08008f504ea5c80302365bc001a080040901fe88801e08002a10073fc8012ae2878004206aaec006008060cd00126480420800c2f0030208054080ce47003c98809608002410a17bc80c626cd80028c42eb38002608020ff05ccd4801e08001330200208016080127102db1c808c08002a507711c804c1526c40084080013905d45c807805736c00e60813429001240836c05df58020e080085d069d2c8056019fa0000a7ada14000e0911a45000010800406da28001802e6680008080b25b0002088034080006d08000831620c10030,
  0x8157870013a880a0080c62300058880f6080194501e27c83560803c65000890800c080443b01134880ba02650c00181fe04c002e080040900d5488054080006115db3080ce08003f550d4e48172125070005409e508001a0b3344015c0b07a401a86c3a5c003c08024fb009f6c80500811e1b0006448060080368f003cec802e0d3e480078080009d08000ef39658900320de424006096215c0034081d2ed001014809608004fd00b79081a008005d50a52508040080b5fd0045908012117a7400620b166070000088024356440007608009ef0a491c836e080045d09d288803608b1df10000ac802808a0e670000cc8024082869300012c8002021370006a0800a4947bcd4800e06c80000b45cb9b802b020faa8002a08000c51df0ac80420813c690004e0803808017d50eb030801e027584004c0220740002080d2a3001208802a0800c0b008b54806c080875b00020c80100acb9c0072,
  0x63e1940138080017f012b9c803436896400020811eed000388806c0800959008990811e08001071e405c807208012fd031b90810a261e44011288b138000608006bb02643c800608043f9002ac08056080010f08001f7021aad40180c14559000004801208046c700b440803a08005b30d4544804a08359110000b88004080385f036b1080c008000bf057f3080c808002833ae9e0804612d2fc0008080009505b864804208026b301e680800a0800115080026b01b4ed003032aaec007e09153003540b57e801621084a40044034d2c0024080c42d0003ec810e080d96d007118801e0823321000ee4801e213bc0009c2237a8004659f87400540800f4d0040d4813205f2b002b8020d000002080033d010214802a0b69cbf00000880422ae234002a0803b9f01cb50801008000530336f0800208268cd000d0c80180806b5f008c0c8004080057700dcbc80ba0801367257a00803816b2500082082dd15000a148002,
  0x2973c00301426d400020800f4f0033f880120f09c4001e081dc1b0005c88052080085d0072fc80200996f2500001c803a083fe8d000390808a08000e98d372c80c807fdb4004618cea0000c037b78000c087a94d0001508014db8348005401f4e000241e53a800f408004a94edfb082c6080035900cd34809a20787000ce01ec740084080247906384483dc080153d2348dc800c155f040080081e36d00052c8024039a84006c08108c100174480dc0800eb100108c80d40804c07010744800444826c000c024414001e4b186000081799f000040810229003e888012a7484c004a080099b7c8d30801c080429d003888804e080a5c10016bc8014080048b197d1480c6081b8770000f880a634485c005408006832bca4c8056080dcbd00686881000803631002c88819a3c5384000a08014b10e2fe0807a0805ffb00049480481fa2e400dc08311cb00017482c0,
  0x800fad01a2a0800401bf180114087f4a10000308024080008308000ef01fc99023c08003773890908142167ea400bc04e724003a080007f03a5c0804a3d555c0024022fc400180897efb00001c8300080049d00e06c82a6080aa59000668800a1ff5cc002c0720ac001e18000174bd540804c08014210097688018090a6800120800f0700134480060801c091c4d18801e09fdd400060800e2700108080429594e4006c8833d4001a06e8d0005e103cec0024080013d0112d48014086adb70000d481021dfa4000e2080268309dd4c80140800c5f12958c80060802c7700077881cc080f911000e708006080074b00d7dc800c019e84003850a55c003608000c5180770806ad53bc400922045c8006a0bbfbc009e08023f90068c8811e02e674010205776803727a14d400aa084f0b700007080280802e97004aa0812608008bd258fe4803e724b880016,
  0x347c88010a17e51400540838340022048ca8009c08a5fd3000030801e0c02940024080485b00059480380800bdd00b5048004080b17300036c81160802b99003748804280be740078060dfc003c080109d00cb9c82500ce34c00ae08031ff05b7408026c14d04000c57b11c000a08064c1000a98800e08175f9000b14801e5bf0700022082b00100018c83320801079002dc88082081068b000834800e2ba2e80060027d58002a140c5c008e08023350050b8805424e0d0005a080049d04e9fc8054081023b00129c8102a9cef0010408075890009388016080293f00098480200df03c0030142f3c00060801613000a70801e08087f70036d4804808118c900017c817a0806dcf00737081d2080011908006f1013675004e08050290025b080420814e8700063c800c0790a4013a045700007e55283c002a08007db010ff080060802cad03304c800619dfc8003c,
  0x80221b0954c4801e0801307006080804c080023b00b3888032cbd8ec0004080913d000b348036c6d17000ea0870c4300009c802008008150d565c80420b78680022642c84000e08003730ce5d8806a15b0f4004e472a8800600801a030371e880660802f4108424c80b604b95001fc080006b0a6d8881ce080089b140a2483c22557b80030858a4800b406a69000d80834cc300016080280830d9700093080e60800b8900cfd4806008018df000afc801010a61c000ea598480012081e2a1000f5c8046135918001ea732a400081fb74c00220803607001008804e0a8f10300000c80300800af1b654f4801444960c00180800fd301f0e4807e02406800dc083528b0003c080500bf72000ae6f12f402085eb4d400360804dfb00121880540209a0000608010fd0096fc80f608008bf00d038833e0800e2f00b954803a64d118001a080663b01141c80be,
  0x800469006d5080da223a3c0028021dd40042142d58002a0800503008ebc804a2b0f60005e0802c7701230c807a081dc3500091080f00947f000d2080143b00391c805a0ea5d8001c1878c000a4104df8016e1dff5c031808009fd017b2480160800fd31bd740802a7401fc003608000b508001610ed001005603c304000a080006503c0c08036042744003e0886f8f0000c880180abb48005804e1c80042c08bec00360800fad09af08800c080035b01c050801208003d1004dc4800c48e6dc002c0800dc91c7bb48036080e7050040d0804c6285d800a2266574016a02a5c005a6080539900de5c818602e4a80070828d68006609e1e40024094c440006056f2800120801297036fcc806e02e358006c0d07f00004080024b0342788006032fdc0018080753d002ebc8018387e4c00240806fe3002ff4808c,
  0x8058d3000384802008030c700160c825604d1480032080015b037bf4801c080009702784c807e080025f0374a0804a04ef1c001e32a650002a3ffaac00400800a1f0476dc807e08002ab4fac40809e080522700087481060800f4f0a4ad880c0266e6800200a73f80006080386f04a43480520ae6a800143014e0001049a1c000360a3e21900000c80d4080079f05a1fc804008000d301be34805a080a8b50081a880360800869001f14804e5c805001680b05e000bc04d9a800840803ab7007760802208010bb01aebc80140808c0b006e5480300801b91000a1c81ce080a04f00b0c884cc11e7a000381ce110000c08001853a32e880220c197400320800955004b10801208015cd00e0fc804608000350800175043ec1001208008bf1275b4806e080017f0346c0804001a64001b20b7be45000004809a072a68007ebf9d6c003c9f8424000c99d644003e08000b502312080e8,
  0x8026f50040688050257e880058d513f8000e1b2e3c000a08006d9006af88060393078002a9051cc00f20371f00210080014b1da4f08010080623b000bd080e0c6f010000a08000b324663c80023e5088004c0800c910fe10080620804253011614801608003fb14451080300c68d0001e080015b013be480900800de7007854800208017f5002830810c2dee08017c0800223031940804e0834753000064809a08006fb007bf081bc521f28015e08000950b6434800a080336b001cf8807808003fd0d3c0881aa17b32c001802d1ec00aa08001b708003c7010ca100960ad98c002e081ab810015a8800608078770005dc80140800ae700fd0c80ca084437d0002708032081b425001bf480120886af7000028800a080a5a3002db480b40802b9903deb48008081bc350001fc802a080033b08005a70056190078080b64700219880720800b1500d024844808001c903d824803e149b4800100800427269388800208001b1059a7480a0,
  0x60000029aea48c058080094fc9f1b0816808009d902958080c0185100003e080074f008114807e08007bb2a25e8803608009ad11dae4802806738c0092146c6800488a6cb8001808066cd00047881cc08003b923ff108038082e94300046080fa0803cd1044fac807208000bf08000e32f66b900500804633008f0880e208009ef43830c811a4710900092102374002422ea0400060387980036080092593a984803a0d3d5800ec0804625000ac080c496c8b8003608002b30054cc80742995040042080116305c12081ba0417fc02540f403401f808012fd01ad34804c0867993000024807e080014ba25340801e0800c0700143480ba0ca530000eb4a574001c860bd400023df6b8004c0a06e001220804831008b9c8022342dc800062f7c54002c311c84009602892800040800d8110398080a22733b400c80800eef09923c812c0801bf7018ca48016,
  0x2dd0c001c08004e100711c801a0801f7500c2f08010080280703921080b6080e197001c3c8006222c38052e0801c2702a0348082080629f01a8c8804e4fe42c000608033fd001a7080180800a210040e080120300fc006608000250a3290806608005cb64244480420809199000d2080442c8d480046049a94003c09402c006e0ccc380036080c2890019fc805a21e79800d201de540006023c48003408003d7022b0080080801e8f0095308018c5a4c0004e080269f00085c810c08012411fd9c4808609610000280552f0004808002770922e0805607871c013627d1e800cc08048470008d0804e080413b003654804e0800d7904f5d8806e065edc008e29a6c0044a0800eed426bac801408021c1045a4c8058027d7400323f02b00040080076d0023d0806208027a705dfac802a080fdf300222880240fabd000060800e6b0052b480180815af1000d04802a,
  0x83e5ff00003c804a089a285000068800637c684004608008052a7dd0801208005fb00372c814cda816c004608001250dea08800808008710196d880720802f4d0038bc80a202c89000120800347007eac801c08042dd00bacc80aa08004b103692080280b2110003e08008592e82b480280d43c4001a08004bd0b4fb080a003b730000201e06401242fc0dc002408002f90fcd44802c080235303a664801c080063d004d1cc012738f7800980adbd80058045dc8010e080335b000dbc828e18f9f002e208036af004434807208007c302aee8801a0802ff5039a6c800c0800b111cd83c803c0c4b29b000004802a080468d0008f08054618c8800160800f6b050a3c8008080031d7e4ed4800608002ab08006b900830100780801237284a7082382319600030710340003208000830800089097edd0028082f7a7000294800880dcbc000a080179b005ce8807a020bac00283d997400fc14c1240008,
  0x94a514001edd1ab0002408021c100271880180809bc500529880420800f310196448014d3de640006080213500e8a0802408007c90050c8805e1c40dc003c056b8c0014258d540022578c88003c0800623020640811c0836e65000368801008005570b8c3880060af464001a04fad800120800f951304ec803c08509c005408016191843dc80580801837092f04804a08003b3006ca0801008020b105820083420d5eac03e4080144502b6ec813e0800a4927e98881320803cdf0079ec80142664740018d0c4a4002e08005f3332ee0804a13b1ac005229a88800142d4c4000906b1be0003c080ea350023088036a2d31c00240819769000d6480180809953000cc4800492ffdc0026697670003c33fec800dc05d0c000a208370450000548014089a765000044802ec77538002c0800aa9415de0813cb7c5880032080157f01a92484e4,
  0x3e8698002a080007f080017b21e88d006656a9a8003e0800b2300731c803c032714003a08002e70da310803805a16000ac9030a8003e080f45500023c801207bea8008a67892c000c080023902281c805a0807a150003e88022080682d005b74854e0806a910069888034080017b03cc008014083680f000128804e064364008808005cb06063c801a0805a67002b8880b4344a10001008000c101aa90806c0278280020080c88d0021e880122e149400a6134c88008a082a3350002f4800c4292dc020c08307c100031c803603b408000c0890ca30000e0801e0805abb00d964802eae3af8000c131010001486b568004c08016970046b0801a7f436c0058040df4007868016c00200815aed0010b480581f1124002008012c10032cc804c080058f01638c81880628ac04da029e1000a008cb6f500009080600800e2f07c830803c5605680066,
  0x8023030ad568800e3129f400ae08040f9005740800c7c3078001001cbd8002608027170066ac8066080257300eab08004022c9800ae2f89a4009808079b700100480662df4d0003c080064906bd58813c0805f5d0287a08002080146f05d8cc801e0800d690024e0805e08218e300009c805a83ea10002c0ab9b80786054364003601de600004b7742800785a5fe800aa0912ec0012080021d03e170801608000e502262c80080a837c000c081013b0001c48034080e98f0009e48012464610000247f65400460831ec10000c080182fba1000360801b5902f85c800c08005170a60bc8038234e0c0040176724001e0807c31007aa0802608036d100076480e40809373002abc800a0854ccd000078802a08016f70bcb4480a8c3b964008a08004090d938081140803167082a888162080098901dacc84740d3cec008c08012bf02c1c4805e08c5e070000488060,
  0x5e4980016080048b006c6c802408a3cc7000024805cc1f26400a20888ca90000388012080a24700ef9c804e1a1928007e080d7b1003c9480a00800c2f004a9480cc5b626c00023cab40002a0865fc002e0275d0003208078590008bc814408003fd01d9ec801004a0ac002008b9fcf00001480309f4a74000c01e3d400300c6a38100000480de081bf000ea0801feb062e24807e08005bf0073a08142048ffc030c0809a8b00108c800c27069c00080801319018aac80661619f0000a0925c8100002480440ddb04006a0802d1f0181208200082c06b0000a080b42f9c480160080539f00310880140830300006080d72100226c8016080001108000fb1a4d9900c2088e62700005c80880800cb3001284801e080229d028cf8800201ef4400520802e390017a0806208169df0014e48042080040f03d7f880ca03ab9c03de08003c72362988048081abcf000888809202b7ec002e,
  0x801b6b057d2082540802ac5000778801cc3c84003ea0324e400180801e89003d44801e56238000241a13a8003209338d900001c8082080030102ea1080600393f0001e080015b08001fd0ecb450014cfc68c0064120ad40030903294002c08018ad0e51bc8096080017505ed00800c052dd8009a039f9c006896dd0c002e0800abd025bd8800e4422ec000a0802b33001c08800808000bf08000e5077b2900580cc438009c08007eb01926081260800eb100dbfc80060800053505428801a0818bef000f6480121e18d00006080704f000f7c806c05f5fc006608036e300980080180800c312bcdb0801808029c30d8a60801e17e034000c2c8714001001a8ec002c080013d214264807e0812e0b00219880900810d1b0025b884060804e9100266480f005b76400860800e8f00cc40803408004811e00788012080356f00206480021fff90003c07d618003a080038b02e254803e,
  0x803d9100fbdc8072080153d001d2880f6700dac021843a36c007801ce140024048cc4002234e150002c0863ec900003880368b369c00060805c05001300800611bb34006a0801d3500f5a080540805d55003648801e1bca2c00081851bc00460800c9d6d4be080aa08011470012dc811402f8ac03ba0b71f0005a0806fe9006124801c0821cd3000ce4809e0c01180016191784004e08029ed08e5c0807808a2f190000308020091056d00005080a20d682c0078080443b003c4c80c6080010132825080280801237047b808020962cc0002e02ef8c000608009f70caed880121b324c004408000ef19f744807008001f707c0d4808a080006d0ef358801206aa640078081a10700033c801e085b01b0001088060080071f0035b8801e08afc450000cc801a06605800040529b000129f0c840008080021d00dcb48022080187d006f488078129e880054,
  0x80d427001ebc8006618b48003487a5f0006e080629f0002bc801c0800dd309d3bc802c2dd66c002408040b10008ec80180801a3f00095c80160800329264f0080901c1220005608003f15a40f48030683a8c006a6df800017645bf0c01a208002570cd7d080440802ccb0591088040082bf270006d8803e080863f0002ec8498080003508002cf0e24b501020800c5f0014088022080079d2fe0d48048080366d0006b4808a080205f004f5080381f64c000180262100034039bb80078080927d009d3880a409b43910000108028317be00002065cd400165e08900006080059901439480386b5534001803928c00460d0398001810d5c80012080c3830008ac803c08053ab0015cc807808811c0036043fb000dabbc30400ee028c80013a08006f73bc944810811293c00d6601d70000c09b86800d87fc4e8017c0801d9f0048d081a2,
  0x801915002940806808005c901751080060800aa90018ec80520801327000fc0802002de80010c027f7800b0080471702b0d8810e08054b3000af48478080018528ecb480125142a8006808004c1134fd880d8080bfb90001b881180824b6b000078805008182c50003e8808e080db9100116480120801393015108803e01abf4000a0806295018eb880200804ee9000ef880180800c5b0076b88040605bc8006cc7551000180872af90000c08032c161a400a0080a1fb0011ac804a0800251036c08823a03461c0006080149f004238808a07013c002a024460001c10b978001e081ba09001efc80c60800be90fbd608050051e00059e0800641011de4803c08049970090e480203cbd4c0054211b94000a052fb00042083392f000384806c08002870210548066080227f01e618800c08068ff001530803008014b7350d90805408003b9025ba881d008365b700035880220dc614002a43e3300026,
  0x213804002a08002513e758880680269d800a80233c80034080052900e0a080b4080127d000c7880301fb49800083a01d800520d254c00028f1620000a064dc4002c02785c01da08003f501178080ac080002f28acb881dc0800b6f529630807208014b7003f74807809691c02e20e1ff8001c08000350800047a6a9a1005c44be38000ac2cde4002a03378000b031b0a0000a07fddc000e080016103dd3080220975b4005403d62c000603b388002cc17ea000d011c10000020800283006b148208023ebc01ce080004708003e506963100c8080119b25cfc08030080f92500232080104ad5400020080999b00190080304581a0015a05f9dc004208001f30abc488162080049d0041048006029b08002a08001e708002a504dcad0008080031301bd3c800c11f23c000a0800071020718801e02ed3400322aab680094,
  0x801bef03b8ac81980803995001a5480b81fc3bc00120800a6f0d3b78802a080100f007aac8042c957c0006603ba6c00120800283dd40f08080035230001008000c708001bb1129b1000601e564001e0801ead0182b880780801f01075918805c0800277009f408034080065b00937880140717d0009c51ede800360c73a4f000004808a08002410aef58816e54319c02080800cb30047ac80ae09ecd00006777b04000e0802e3f004598803a117eac0032080006702fd50805208001a500a3ec8056080386f044e60800c22e5980012080056500576480a008003379843b480a20475e0002008d3f4b00002081840800083080013775cdf9006808024fb10ee48814e081474f002964812608029e3000a2081fa080027700624482980945acf000024804479e154003a062b8000362f2494002a2e0d40002c0241280016080003d08000a7276d5d00200800a1f0030ec8076080006b55ee70807a2d8fb40010,
  0x80035b08006bb0054c100083da0f000460800da300405c8008080019927671c80520e829000620801529013c548030080a93700166480de1991500040058cb000a8685a40006c23aac8005c080c7e1000310801c084e5ad000348803e084d54004c0707f4009c08071fb000ad480300801a2109927c803c080177715ff0c80aa791d8000125c112401f208035990059a883e40a6723300001080060265ac001c18de0c00181233b40026080006b08001370326910004bb58b800060802a6b02b23c80260801c3d0250908106080003b08001a523b8250008049f9c002e025ea800180619f800f2080040f46f67c833613c078002e05775c00180800b1b00299480320802605001688804c5d3870003c08002871a5098801e08009d9004d4c80f69e3250004208b1aff00003c802a01e888004e08e3ad300003c809008003f11eea0c800608008bd85eb7080200803925000f10805a,
  0x8003cb005f44800a2943300008080055108f8408054221798003a0a529df00000c806c0c34ec0002021e98004c0804555001d70803c0577c8004808002e700b838800c08004a300fd508026080b8cd00224c804008d024008c0ae26c008a0800c2501bdb88082084a87300006c815008001c91daad4865603365800cc08004070baeb08022cbfd84006e08011e72a2b70803c080035ba734e8802e034a34002608002e708008ad0067d1001208006ada9d24c800a080550d000e88803c08008334fc2c0800802f4d0000a10ee34000208001a30913e8809a020cdc00c80804c010184f4802808004fd57ea0c806008072c7000c6c802a08008f53807f081a40e0b38002408070510073e0803877741000060800c0b009a9c8154080862f00209481e24bc62800ee05b37402ee080033503e940802014198000060c1b885000004803c1a88640096080db23000c108042080217d00b4bc8046,
  0x8004450b2de0805414b9b800a0080c12b001bd8804a0808d37001084802e08001b102434880560552bc00220806fa300cbb8804e056a0c0114080041b08772c802408001c95b905c807e080015108002ef025711002608034a500068c801601fc9800020bac85b000004803a1492e0001408001016ec87880340800d4f009b1080381cf8a00006080817d00089c800608053db0040d8801c081a2a3000090804808004eb080052f00708100320801093001e14805e08005112eede0811c08009a30063f880700800f5b0de1988026080013700c7348024039b2c004e5cd27803961c343c032a080189b02b6d880460804dfb00074480860801df5149500801e080052f0da66c801008008ad00a014804a041d500040080025f00c0f0803808008f900e0e0801c05f47800b698700400dc08872c3000024806c080022d014ae4802011cdd4000410cac400480800f4304a93480180e71ec001209f840004215bd84002c,
  0x84c2ef0002a48054080f0e300010c80640830f8b0008c4817405dbc40480b44944000c0800a6700ebec809e08011810da06080060800259005fe4802402423c0006c2650000be5fb7ac0008081088b00124c804c27f2c4000e0800d130014c0801e0808b21000304802e1d6fe8002446d8e0000e0800de5002a74803608002abb7bb48805408020ab0a71d0803c0828759000aa8802a0801ebb01121c8040c44f4c006e080510d0245c880b808045ef00910882600800565003b3881ce036bec012414b1c4029c0800aa9004034802a0801073006d28804c08001bb03507080444a81c80096080008308000c50964650006122c50004008040a9003db0800602e41c00066c2b68002a10bec400780dde2c00060800209038bc880f60814905003054801408069430005ec80ba080035b015d60805408001af047e5880400803a4b047508867e1ff6bc0012081da5f000198803c08002590229e08020,
  0x800b47315b388004080012501f650800e67fc4c0210080179f11ad648054090ea3900001c80a0080732b0020ac80140800e876482a480b8080156702cf9480420891d0f0000308090080016104bb708018446fa0003e219694003603fd5800100201180054021db000e00802b270006108028080b7a9002ca082d04cddc0001406fe68004c7ad180012e0b06bc002203c12000e015c3a00196080508300942c836604dfe8000e0805c510015ac80228bce4800240824acd001080804aa6d02c0006d2f020001e080624100115c80185a389c0046585af80014080d73f002b40801c025a5800140800359065ae0801e08108110002bc80360773d8006a03a2b4004a080b6b10017f08018025be000e808006ad653b50817a4de524000c0224ac000811de1400841b0814001eacd230001c01ecd80056,
  0x24c40001608008f950c28c80420805e490190508014100004911ae18804009a57800260ab80c004e2b5e80001c08037a3045d38801408000e973c06080a008178ed001da0802408001a30165d8800808007b5398638804e0293740226080034700b5e0800208003e572a00c802434c0fc002401a3fc009406e4fc01700805db90015f4861808010fd02024c80120803fbf005ef0801008080c900597080248ab808001e0976bc000e0801ea1066a10801c4ec6780012080022d012ad4801e08002a506ae788008d880f8001608014b1294d5c8066082443900075080a8080006b02c100802008009a90032c0800a0803c1f00123c80200808df70005cc804631b8a0001204767c001ab69fc800542039e000ba080043f00a33c802201d6b800020976a3500001c804c0800ddb01c584802008001bbbb7494801602cee000429a6104005a0800cb50081d880ae08003fd1e0b6480aa,
  0xb15f4c008a25b8400026576194004001f704005a0802ec102034080260807dbf004e5c8054080afb7000b8480cc0dc684015a080017f268b008078080004323da50800639de9c001808013af00e10c801206ee50003004eb10003e01f5bc0160dd4c8401d40308dc00f008000610709bc81501feaa4004a08092c5001a988028080076d02d9a8807e084c061000084801e01e930000e5539fc002a11b3600018bb37b0001e085d8c002a67d720000a08138b300030c81021c7aa8003605cf7c006202e928001219978c00060804c570004e88004080153d000ba080862574ec00fc0e74e400ea080015b1b2c9884f00609a8011a0823c1100006c80f0080de6100039c805037f6dc002e0800d130b02988002bbc55c00240a2dc40046080031d007c808090153c60003eaa794c0012,
  0x80045500a470802c08023a7001f588028080a31f002a788026080743f005384803c0941ec005e05b3080024bc39a000300800c5b02a48080240835c930001c8802408010f10020d0806c50d7f800540800aa90a8ff08024080007102a3d880d2080112d0055bc80060801d230bd798806c0830ed7000a2080d2080443f004f44807a64ff5801b6b627bc00280800623007fd4804e080f01f0000f080c801a720001c164d1800a2080032b9460ec80aa080006d08003b904d71100300802773000ef0800a4916ac004208139c9000228803008013671c63388002c5a07c00761907e8006c080001708002f51a75710084080134f0364c880060fa98c00f60801e25072810831408004c70240f88060080b303001a7882b80800805003158804c2000003d9bac0c0320b7df4001c0850bc001e08000e341833880fc132bd000ae01b7a40014545ef400423bbf78000c080010d080031d015dd100786315200046,
  0x8057d301c84c8046080074f34045880f0152118006c080001f07cb00809e08075b9000b3c82f40255dc043c3999e4001e6ab6a80024080e6c5000360801406992800100558480014030c50002a862934009601b7300016080035f253d1c8062080137b004c00804c08028810028f8802009e4f8001c0802ddf00171081dc08c162500005881780807bd30008e88032505744000c04e40c002a07c9b8000408063c100bbb0805408000bf0df93880bc08007edcc0830804034c590001e0817d4d000324803c0800f29000f9c800e75380000540820d2500017880344fa430001808268eb0000c080de0b28cc0014080597b00dd2c80540800f7f36802c80c609dc65900000883c610b3bc0034082e4b10001a480e636c478012c08000b502c3308054028cd8006401c0e0006c080004908002a52525e90074080279b05ad6081aa05246c004c0800c9522a8448012,
  0xb7ae800185fd1a800823e160c001a27862000580863f050001b080489fe5200002080205f0a214c804c7d736c0006080268100a4e8805a01f6a4001e08fa0970000188060083298009608704930000b48030086be390000848024073dc4005477493c002008003370089bc8046080001d143700801208121210002f480025a8cc80034083cf790001b0850a080be21002eec8006080ef4d0001b0803eccae5c001e0853d07000118801e0801a21000a3c8016475d700056068da400460800b8d00c5e881f88518c80008937588003c080015dbd1780801e080ae2b00085c803c10cb74005208650110001f88030080071f74b1e8804a08328d50000bc8004080042d0f9d8c8050080276b002f848042417cf80042425414002877a4d4003c083387500012c80e601a590006619636400484a71ac0046080038b0380888056078334000c,
  0x80065b5d55d4805c1392d400240800347081e14802a04fe20005808016190032d080480763e0001802e0500026094db4002e4ef3d8000e0851a4007e0802a1300a4f08004080092b0297d88032081034f0005bc804608214a9000e28808c08012fd001f60803a0391d4002c080ede3001424801e26c91800241abf3000364e58fc04c8081a43d0021f480521000029aca67080501388f002a62acd3c011a02bbb000180801e170009a08004083178002a0801625000e4c800e093808001c08005090037b0807e07e6540042086f137000150801e08168c100264c805408007bb0134f4804892e3d4005013e50c002808002f9163014805a0800f4700499880080ac1c9100000880480800c9d11ea18807c08004257590008012a6a97c002408cc625000024802ca3de3400d82e128404ce0a3b7002ac01ba880060080e97b0001788048,
  0x61acc004608013810217b080600807ba9003330801a66886c007e01c66001720800fd300c15c808a2012e80020080388f0010b88078423178000c080e593000b2080460f2fac0258080080521b5bc81dc0813b3d00079c81c67ab8600032044644001c02cf4c00680c839cd00000480640821b4b00020481a4077e74001e1b0768001a259cfc000c01cd5c0024025fdc0048080085118f344802a09e3c67000010806a17d60c003c08006d30601748020190474006681fa580042065b64002a0803701019b40802204091401340800b571caf74808a0800aa91d0b00800a69713400140800dfd0169cc807008015970b3e2c806caef5c4008c532a3c00280805ea5000ec4800c0841f4d00011480f208024dd01023880040801a89030ae0806802525000068c58c4021408002f5080041900ce05037e080b3e300072080cc08000a3352f98802a,
  0x800af10143d080568d5194006408189d70000b4800c044acc0098524974001c0800a6f0b865c81220dbcc803b20816a89002cac800e529448001608001d302dcb4801208072f5019d58800608ae89f0000cc80720800f9500f5888020107c180004080020b08bad0806e08070ed000b5c801004c04400085ffb6c002a85e5b0002ec6a05c00080486940006726a18002408007cf02a71080e80800305061aa0805a082c76b00089480da08011810bb3288004068490005a0ccb7c0012944208000c08160f1002880800808007450196d081d4124dc800ae083529300081480d6080005305b8c080e008008331bc800825e0800e8f0010dc82400af864005a096347b000010801c080082900c4f88006080222100234c80de080e1d10026708090080058108c9d0801808000590800119570b41006609e5d4002608bc51f000098802808588890000a880180803209008088802a68406c00bc,
  0x800f25136bcc80720800af390019880cc08575a100006081380800097317e50835a08208a30000e4801a32612800300805abb004238801208047b1001e14801220966000060823ff900077c80960643b8001809ca4800040800e59061fb080268055d400520800035080004f2a7e01002008008150073c081186c85500398081244b0000e0800ac50f040038bacebc007074a78c002608002bd0064f0808208000590486fc80d408006d904d5ac802e156e88000e42373400340af38c009c0806a0700227480e6031a6000280732300008083e5150000408036037d2400d2080033b01cd3082f415e9980064080007108005a7046b01001407ead8006008002410658e8800a080040702ed7c80242e4514000c3b082c002402238c003e080002f09f920801608f5b37000024803008010b1007a9480020800c2f1599d080120801357327814803014420c0124080074503951c83ba,
  0x801079004b388076d96884008a08004eb26a4088002021fbc00520800c610075008014080127101c8588004080b7c10002108018039a20002609ec223000014804608006531641a88054080742d00fa20804e056a3c0012080179f0126608086c7e814007618c6d800021168ac004c08000b508003e5067d7d00300871bc00324183d80060020608000408048f701b24080060801e13000f2480720800e090018f0800c08001a5101238801225fe3c002408022db00ef64807808016e1026bbc80241ea35c00780800e5d0aa0dc800c08032ed006c3c80600802821002dcc80980800a93035c3c83600808ba300103c81980832a6d00037c80fc08099910007dc810c3430440138080946900033c80600a33a400c2080059f05bf888018083e131000068800408006fb01809080380801b830ca3c08066080033b0225c4802a0800cbb001660800a08d0c9f000054806008001df08001f300df45008c080f5170001b4808e031038001e,
  0x800d810106d8803a0a414cf00000c8062cceb1000a808efd1d000020812401d08801b008009ad004248805008075b5000238852e08071590001fc80601a775401fe08001cd01c4008010080144502a8a0800808013ed001d30803408006a37da43880c63e7864000613b6f00012237834006e01c5d0000636664c002208000610fb28080240802bf9004ba8801a402dac004608003b908a6788038d62518004008002811728788042080a1e30010a4807a08004271ac83080b4080f535004328803a0d32fc0078030264004e080122b062418800c08002770c4950801219266c00e604cca00384080434f000b3880100800df300658884a0b0c4680006077e4c0042080008b0c2c18801c08029ab0035d0800e7705cc0030080a83700b57c801c0801feb00075c800c084f2010003848018080013d018234804208003cb0116708054080d8290010f88042c7d364000c0800133019ddc8002,
  0x8011390103d480d2026550018208186130001b481aa08019810023c8800402163000061a0bbc005008004430044d4801603b568007a6fc85c00ea08cf90000416d8f80024aa07c000020213f4002a08002a519dc18804e08023a708384c80160ff660001e14e98c0032080ac61000e00803a213c0c0036625da000ec080ab8900827880160517ec003c0f57cc006613912800302299c8001208058c1009984801e080015b22eb8880121ad1bc0038080055103c724807ca0a04c000c17d414022408040310113bc85b028b594001a08091510008488022a0dd6c001e074bc8028a08001b1115c6480101070340012080010f01bfc0800e0803dab000434800c08007610ded24801c08009c7023c348002080a939008770801c29fa780014080025923c650802e080028103be748020080064d00283c80180819c550005cc801e,
  0x534d0003a0ac947f00000c802408001750701dc8072081a8090000908090081f127000090807a08031db0010fc801e0801e2f0a7a208010080010727858080320801fa5000c94808a080006d08000c1066ea90006080e4710003a4801c1a03ac00300800cf7688224801e04e4f800140800175082000800c038438033a08cd28b00008480c80804c07011eb480340da994009808010f10c682480840800fd91b69dc80d2080d7db002de082f81bda700038be30c00048080022d040190801208aebc000c3538f4005294db50006005f730001e080156b063d44803e0a174f5000008801c0677a0002a076fec00da080679100089880940807dbf0009f08018a2054000601000013080006513320100680c5b100016080655301149c80420800161011580804e040d64001a0801f1b00623082c40804b0d000388826a080975100a8d48022037170000603c0b400262e3c480016080025721a6ec806c,
  0x150740000463925800381f8b480042080306708332480d6ae1d58006008018e503c7f8802c0860fc500010080608299c0015607f0cc04f6af7ef8025a428cfc00120368f0002408006d911f81880e2080028105d6cc801801f1f4001e0800a99086d18802015290800220e16fc00060800e7d002148801e08006a133b0948026371740005407a9f8002808005930139f8804807909800ba1463c4005093abd4004608000b3325578808004b30800823cdc2c000625e0d80054164be000020800f0b64fc6c80360801aa7014150803a100002b921bf4801e035f40002602004400160a3698007a08089cf0010e4800a080050304c140802c07b9b802760800dfd00d67c81c68253f0045e10f07c000a080000d1753e080304e8c40002ac571140008025a8c000c088ff4005a,
  0x80136d0758d080660802fe70042fc807e918f48001454ede00018080047f3c55708028073ce0001e0800acf032e2c8054077994001406cba4007208233b7000310802a082b37b000214812c18520c0046080d3a500760882720f3fd4002a080037349f880803c08182390000e8806c080397903f7f08004080099b10f78884f40800a3904b9408046080363502316c805a08011f502dc00801a02917c00065390c000040801475031818804a080078d0173d4806c08000c506ba1c803a01efd80042059ff400305d5394003e081895f001ac880a830e25800e20801a7b00bdcc805a2a17700144100001f08000292b1329001408004fd00ce00802e08002951af9c48002080696b000aa080540802e9700828880540616100022063f3c0026080012505bf4080040801b9d013368800e081c7710000f48006c050f0006c08198e5001238801c113280006608071ef0002dc801208703570000f08068,
  0x80055d0069a8806e0800151134a1c802a0da0080040a3a38800140c3a9000060803e65046864805e021438001e0800061080066505052d003c08004a930d38c8060080030501d49c8044080042500ce7480f6080006b03b00080166a485c003205a9b0039608d17c00d653122800620802db3008f0c80460801867000ac8805c08051f5001870801008060ad0046b080a40802fd100053880b408000fb02c84080580805b0f000a50802a0257dc00b03dc09c007008001b79d74fc82ba0801763000e4880100812f83003d38804e08003c7561234802008fe7c500003480461c398000c808000970305f080640800fe91397888072116ab4039031e714005414907c0032045548003689bc7c003c078efc00a608001b708004fd0111a900740800de701130080280801183067110808608107630000f480120800c91027980803008a020004008009f70e0460800e556da40084081eb6b0006a48016,
  0xca0d400265ac79000061d0cb40066c59c4800183e619800cc080150b0019d08004084a9cb0000d882f6080ecd70007e48012049d3800b808009eb0408188302082fb0d000aac82ce122a78002a08006490027fc801a08013490555e080460ef58c008c0800061130d24800a0800ed1009828805c0d77d0004014ca900014080013902c6688054080110501d3e08052898794003608006fd006a5080121f03d4001e08001910800551009691001202196c004a02c09800280805413000318805a080043f05307c801a106a8000a208025b100098c802e080384b0007e080180272d00050093c565000010815c1f718802e80805d170034288082080026b21b0dc8024080044f09bfdc802c0d004c0178080028102754c80620800f671a651080f4080337902e488803c080139f32d030804237863c001e080062f004350801eb3cb1400b6447988003a2c58540036,
  0xd7910004e08000a308000ad03c36d028e36df6800fcaf080000500a11a0003c0d065800420800b5766d0b480360a8cfc700000880100ce3880048081e4f90000a8803e081a6a100038c8036081a0830005608018080463301f2508010083aa2900021080b603a8a400460806b57009d08801eb6fae4057001b23400487ac6040068208ad400060804b6d000830804e037454005a0800059080007f07da4100248543080006080813b015d8480720c1ec8006670c31c0070057dbc006c08004813dee4c800e0800c5b4150d88012206d94002a088cf45000130801807b1c000240825a6500008880580800b51007638802408126ef000180805008001390156208060042820001008001df020d0080020807f130093dc80100800101142e0c803219cce8001613b30c004a100003d9b2f78802e03186c000e080d5970047c080360b825c00220297f0002a,
  0x80092500a2ac80ba08078590049b884000e668802ae02a0f4002429471c00188cfb94001c0b7d8c0060081fc1f00018c802c433dcc0042080284902ca5080be02a9fc001e59cb98000e03d4cc004e059740001c080020909b32880060800bc3002214801449b3640046033ee8001a629c24001e4ccef80028083d05700007880182ae8c800360827e5100006c803c0808cad000594823648f7a800cc12bc5001600801843028d70821c08003d1081df8803203fee4011a08018fd01d1e0820e08012bf002eec802001c73c001609232150000188006080135d0700ec800203b7b8000ada1c54005c0801ba7001994803c080280d0046c48064a15704006c0901a8300003c80360daec8003808132af000a78808e080122300132c801e0802c4100237080f803df40014408219a10014a880460801e1709c3cc800e0803a030008b08070,
  0x80060d0d6248805412c900006e0803f6701b754804634252800020806e29000bb48076080011901039880240571e0002a08002410f69b48030081365b000c84806628e7e0002609d1240024080091d00f164800608012bf003340801c10d38800420e274c000e0bd7d80004c6792000326005b400280ab892f00000c80b60e5dc006c00758c00010774f60002a177384004e08007557b6690813a0800edb02194c802836426c0042080038f02d918802c0dc630001603b124001406840400362dc2f000ac19a7a8001426b150001208009fd00e71c805a7d1a2800ac03e760001805d0900036083377b00009c8036080150502d19880420800455006114800c080090705ef74803c0800c7700819c80720800a81001b60809c08001f73cb568802a0801bf70032ac8044080175d00a99c803a0800c890026288068081e1990000b8807e,
  0x821bd50004248034080397d00080480060802209000840803c0818f2f0001388002085f84000a03def00030257a900024075048006c080a4c500129080428489ac002a37ea38000cb66dc0001408591490000888024080035f004db0809c01bab800ee025b5401200887ac003e0800061026f80848607aef400901cdbb40012284c50001c0803e0900043880d2080023b2bb984801808000fb012414803208024290ac0c0800408005117af89880840d0e30003071f2b001080811a730024c080c008714d10000c0807408065210021e880540800c6d00b4b0804609fb1c001e0805fbd000558800847cd280006b690fc001e037310004c08000e503217880180800e95001b48803625fc14006e14290000529e100c000e0802cb702dd40807008002a5a74ae0818e8dbd1c069c02a88c002a0800ddb0c78b8801c070f80006c,
  0x3c064002202c058000e226afc0022080061102a2e88066021b940074036704006c08007eb32fd6481ba0800abd02587881e8080094f00206880280800bb900e59880180831ab9000408807408003730cee6080a201c2dc002a80292800300def08000a0259a4003208001d325ee5080b80e154000cc080c0ef0024d880e6968404013c0800aa90015e480180803d3300204c807a0865f170001408046080151705490c8032825370005808003cb33a620800208127130016e4803a022cf800140802c5906bc80800412a398000256452c001005e4ac0104028c1c03e806992400680804a5d0027a48004080020904aab4807208029830084c080d4525de8000a31d1e40036080010d08003fd00f799009c028da00044080085106f5f880280801da50f9d688030080955d000258800264930c005216938000fe080205f00079c821c080016f09acb4800c,
  0x539e740014080e2ff00019c802e081e7af0011b8800e080975d0009f4803c194b9c00100801d390362ac80fc18faec000808cd5fd00001c812c27f82c001601c818000205d0a40060080006b080026b1317dd00960800b47005be880107ea2d8005408005cb625170802c29d8d800103ef118016e07ff8c02600807759001fc480ee21dfe00072082bfc008c08211b700076480302b8e5c00a60dc15802660802a2f00af1c8178080050306cb7c8014212d64000a37008000380800fa72ecf908004068508003601b78c0042ddb75800200801d2300c0f8800c0804cf302744080528f04fc001e7eba60002c08046cf0004b8801616a184003c0817e33000834806c0809a570005ac808c03eefc0054826c7c004262c0f8004270279400dc0801a2300da9482a60801bd9006b408026100002b0cb32cc00c0653440030,
  0x1c313801da0e479402ce32c2380008080322900308880040802807003c6080480806305000270803c062f5800122659a40006080016f637ff8801a081cce500055c804c19f794000e08000c116bdc08088080018d017070800e01dd5c000a080348b034c80805a11472c00ae080008902a810814c080006702bfe88468047848015405eda0015e08a64cf00002c800a0cc810004a0825cf90000a4801602efb000382b44e0003608000a306259c800a08003291cfda0806e030f8c00300800a9918d22c800a18cb10000c18ce58001408002f900d370804c01b0a800120802fa500654c800608b6641000018808a0801543014f7c809608021a100ae4880240800fe9001500802c1b5068014207488c01220800e270034a08082080156b000e6481280803fcd023dd4821c0802f0903d50484562b6948000c3648500052080c62300836480242b86e4000c,
  0x3d446c00020800287029fe0800409b07d9000018807408009c7003d9080160804bdd034c44801e0bf3b8001a080035fbe9a0c8072080acab000250801c045fd8024e080038f06c19c802a165208006408000a708006410273c1000603e39407080b81c4004a1f9090001c01bdc8003c0800757005be0800227310400a85b7e9400180a1854002229b6c80002028b0400180826dc002e093eb80044029f800028080061704ac70801a08019a300e444805e0b2a400014082118700116880160403440012080035b0477d8805608000b31da9f4c0420b010800285f32c80032080074b02885c804608000a31411f8800e4b334c004c0800161030e1c80020765a001987b6a100072a163e4003c1452740042080cf65000730804e0806343000f7c81e4080020909453c81340800b890ecfcc80460800053080006d08d2e900682565b80090,
  0x3e793000180820a4100024080840807cf70007f880020b09ec002808000a308001c10f771d000c1c7b14005a043f380012080b01b0054e480440802c930009ec80ae0813c5d00071080be6cc2dc011608016e5000e18803c080032b081ad0805230a7c400ce08119750002308058080010108001f701fc81007808001fd080024104fe31001e0e151c011a5065e0010408253f7000de8819e081842700083c809606f4300012080aaab00090480a0185d84002a031f98006c08000950e0ca081820803e09000de480520800269081a3880aa08013ed0076ac8034083283d000114803003ad7c002c45a5ac006a080dd0f005370841403877800e408005ab2094c0805c025ef80006080203309b0b48004591d8c0006080076101ace880bc088210001008028970180908026080acd90004f480f03693440282080002f080025759a0a1012c071648002802f89800a86d8f780002b13ebc0040,
  0x12fba0007e024234004a0f4b7000240800161092e788028a0ae3800626f06d4004808003f1016864801e081ed810001b8804605c3dc0002133bf800780802f75016d38802e080645d000684801e08031ff0064b08018082c09b0002a0803e08055970024bc806008007cd0020bc80289c27b4006c268e6c061e052ec001a401ae3800503151480006081fedf0007e4800c08002ef01f844801e165f68003a236f040054080050900a3bc80560ff7d0008e04d22c006e151ee8009c0833cd7000080802a08020e3003bec801c02fbbc004254a9500038080010710f400805208032e900255c80666c78f0006e64e0dc01bc082413d00052c806608005cb01117082640aeb18002e01d19c003c5794a4005aa8ae6003200809497000fe080480858ce7000230800c06c848007608003711ca64c80360800cbb39d6208078,
  0x9c4f4002808004a300324c8018080184d015b34803075ba8400126f2838004201b114004e0800757031b4880422267ac00200800d135b061c80580802c6900701480201b9fa401a8101d9c00b0080ff7f00058c806408054f70211ec8036061ef000080657e0006a6937740042080263500334880320801421003604805a0800d69001210805808018370d1040814c0f599801680c7748012ca05b00010c0815fd30000a8812c02e290000685f2cc000c0800905003bc4803228000053149c8800a0801a7d001554801e8a8dd80002085595500014c808847ac6c002a04137000200a5db55000010801e3461840096560728011408135c5000f80842a01b36c007404f98400be08c6b80020022e88005201fb9c00066b24e800b408006c59323d080860cfc14006408000c108001bb016555001a08149c50006688004,
  0x3ee970002e56bee4002408005114def8c8014086c40f0001e4801e08002e31d6d38806a0ac56c0012a2d95000d8080d0ab0009c0809c080025f215958804e13155c0098080253100c74c80a008017270070bc801e080099b761c40802608027ef057fc4801e066958001e2fbfb4006a0fd1e800e4080260f000660838a1e516c000c080735b0003fc801e08001f7475f68803206197c0070351ffc0038080068371a74c80240828bc014408104cb0001e48054207b2c001e08085f9004eb080060802fcf001b8c80108398a40036284208002001b8c8003c0283c00030db4be0002a080c45700670c8046080004318d80080860800db7001814818608004a30067a8826a086683500002c8006394508000a08000e908000ef1cc92d002408003d700969c805a0800b51045f1882660801f01000c4c801e0c6d3002dc08002d701d1c8800a08002f500756c8032080610f00a640808a,
  0x24a40001c582678000ead8aec00640d1f640044064514001c6acbb4005009f2bc01440800449007a8c801008e15110000548068080c8cf00380c80a802e9dc0094083ba730000fc816e081f2770008588050913d4800b408bc300010ab90f00066276ffc003808030290033ec8082080164f2482b08584a65338001e038a04005e080025100a3b0806e276754001c07d5d40012650ce80014087cd0005408002e700dbe880061caf5c002808001c900b61c800208530510003888012068ccc00160800fd909a428809c080129714c5e080482735d0006e1c84b400400802ed3001314804230000053f9f90815c08000f1080010f087d69402cbf2360058007f260003008049e7023940806603d98c004a0c71e00018025a90004808069b5002120808a070f3c002e080177b00a6b081d0080bb970001708090,
  0x800c9d002094804a1ad518002e020ae4002007f3c400b20800025080035f1e5989006e08008f517c79481560800d81002cf080961855cc003408034d3002e74801a2efe28000415b8e0004208005295096dc8090080709100a2cc80324a1f98001c0806485003060809e03517400183d290400a60800e35008fe8806608136490002f4801e0800f1700cd2085300800d21064a00806cabf028002e5c0afc001a08003d1314c788040080468100c5288026080485900fc5c8034080030108006ad00555d001e0806b410004988018044da800240e8fb001d0d0f690004c08029ab01540881341ec9b0001c0800e090b2cc880140801cb5017890802a08d6aa700002c80460215d0007e0800985001df4806e6d8458002a08b1e7b000014800489baf4000e0823c2d00008080160201840054080050bb188448456080159b00cf008140088049500008080400624000014d92f58000c,
  0x408980010080112d0159188038077128019026cb68003c084aa770003c080020837f3d0005e4801608105730001b0801e0805a17003774805a080059f100f20806e0801e4d00203c80c608021d701ad28833613e6bc00361659a0003c0a4f2dd000008802208003f1013c14801e0804c4b0179e8800c17bef0002c080013908001a306302900a608002810c2db48012080022d01087880ba080d8a100045c80500800a49011e3c807c080002f08003d70677ad017408008e10262748170080c46100362c81fcd05da40002231508001c081e407000f00800e28c114006c0a0f1c0100511e9c00e00803afd03025c810e080103901643080ca0800b2d08b554804e27e40000601cc2c001502eb060004e080160f010614801a0200f0002a082d39b0003ac801e08010212e43c0801e0803ea100071c808a0845ebd0001f081122a7e3c023608034f100fd6081cc76db3800d20815f230015b4817c08008ddc09b2c8070,
  0x810ec10010c4806c08102230013c48030080df1f0014d4802a0801cf90036108028075e40002a083972b000174801e0801a69000b10802a02f16c004ed40dc0001e299b44008a796cb0003c0807beb0005288026cd35f400e20800161080047f023a490036080078b1f3734803e750f800036080299b00880c800a0e9d0001f8033ab002dc2adcf800a20606cc01ec01ac4c00320514a8004e624734001e08057ef001300802a03c0d4002408653e3000064801608001b10acde88032080dac9001a8c802808003df02f7b4809e0878b2100011880a0041e380020b0a638001c02b890009e0805aa90003648042055070028684d26c005c273d0c002a0833ba100063880f6044f0c005a080027704e8688070097444b00001880140807a9f00457084180854c610001e08032080012508001c90704cd00220807eb90002b8802c0802a2f0020e080280382500014,
  0x30d9d4000c0807a5f00bafc80f60800443008f708032080006d08005c902ff45000a3468180090185c5800180800907136f688024080076d043b00806c08008511e7b7880920800a3d00db5c80a6080151f02fb0881f40801003029a50818c02f73800280800c77001518800e08006073db53c80b2080316100ee68816e08368810000fc825a08021a110fdd88090080d6a5006f08800a0813b6d000ccc800608014cb007878806c75ffc000420a87ec00380cdb04008208001a5042c48802a1e801c0050130274004c08059210003b480140a447c00160805bc9000528800208015cd02c324810e3ea038001c08037f70069f08002080395b0011cc80460803d75001c8080204bafc0002477b02801ce05db4404540802a8900b874800c08424c100006c8002080bb1f003d88803c310220000a01d274007216bc480074080121f00164083a61000049a453ec80025331d0001808039cd0460408012,
  0x658f4004822a9b4000a1cb57000120801de100bf4c808c60781c00585fb20c000829eef400060301a8007c080085d020730800244929c00720827013000148805e0410940002082e5a30000c880d2080152500512c806408008c300af14806208077e900111880a0080faed000fd8808438d1500096080010f0204cc83240804d51005e8c8210283af402a0080008311ada4802601e170003a5619cc00021a979800240800a31004730803c020cc8000a08028490f17dc802c09019c013c097bd7700000c80200800683128504801e08001f37da0c8804e080074b092c548070080152b0017ac805008014e3066904800c73cff4005245f6c000b4080191b001038801440361000c60a7c6c011a08016c304fbd081080800281080028702af210298c5f910001408002e30052d880960800823008ac4802a08007cf0d74988006084081d0000dc800a058cc8002a,
  0x4bbc400380ec09c01003b0634020c0e58dc012608cecf900004083dc08014bd0412f8822e08008e1273f24800e080496d02ce1080244770b8005a8ff74c00420800277064d50800629575c000c080775d009e2c804e02b250000411f658000608006071f9c44808c081245b001b44800c107eac000a080003b08d228800628bb4c002a0806899000d98802a142be40008080108701516c80040824ecf0007a480240800955004d9480a20802ce3018120801ab38334011e439cb0000808014a133352080a80802d6100221080a278edac00160c51600042086f86b00003c801808001f36c8a3c804e08113bd000db08014088e547000098801c084cd110002d0804a0843f4010e080022d08004ff00fb81014872d1d0006e0806ae70019348376083e7670000a8800c2db8b0007808036f70010e0800e1b510402bc03414c0036082e16b0000608084045b280002,
  0x838614000c2ecbfc000c0a01c7100000c8036085c5cd0000a88090194fe8003e5e3ccc00f4088155300009c81bc080124100c45c81c808000c508000d3029f1d03c20368a8004008004cd0800623005089000808204eb000ad8803a3cfec4003671df78000e08004bd0800581003015005a08003597d60a880420bf23c9000004800a0800e090fea908042080015d2197ec8036080cb3b0006c08006081279f002ea4802a6f5be0000207a3fc00420800e4b772e28805808000a308000bf0baeb900920802333002ec4804208008e9003e8080ae07f12401360801525000dc88134085a5ab000070803c0802a8900645885582203580064080010d08005c900f1e100260806df700380c800c080051b005dd480c0080004918772c80281151dc0002080142f000f988028080199300b9588006080368b00765c8096080345706d92080680800fd322fd50801c043de800d801f968001e080588d00051c800608180550022e0803c41bb48001a08002e30ccd6c8070,
  0x80004f080006b177c810360644540018c063d580004100004f0cb460804246c74c007a0803fcd00b968802ada0b04000408000a7080035f0268ed00420800b8d01bb288014095fa870000208012021c44010608051230393908090c350d000380cdba0004e080928d00e174807028482c001408086ef002fa4808241f8f8000649b98400020606680082080024146a55c801e08a1b61000018806608009590da36483840812dd300063c819809464a100002481b6080044930b9e88012080a987000204805608001e70e42f8809c080008b053890802a08023ad0f2344802a08023a70106b88006025d3c007c03b52c00861a241800220800b6f20a534806e055c88000c0804f6d021b00801c08018b321d728801435f7e000420800c0b03197c806a0a8cd8000814fa08000c0981b8500002081980810f0d0010f080600806caf00c3d081620806db70104cc800cce1e8400060638f8000a,
  0x5a1700040217c5000143b8568004211f524009c08f0240150084d64003408024d90097d4804808005939b547c808a080303b0008a0803e08022bd00af84800602465800a00801c4b00d45880081eada8000408005cb0839408042080a43b001b0c800e08002e71085e0804c08009ad0041e880420800b9b010494812608112390023e8805a1698b401802850fc03c875452c0048080b3f900016c812a4eea300026130694004869c97c0028080068546d5d48050082e28b0007e48030083c9e500029c804608025f7000648804a08017f31f8b84800c0800443025474801008003a938340c805c445ef40010080016101152c800e08132970003c8813e4819e40004081678900081c8026484ac8003c131ed000100243f00078080392f00c9c0802008001cd00eb0081ae080179f04d184803608001eb08003f1024199006c087ef0b0000608042357804003c080095f003bf480f2,
  0x85ca950000fc803e0808c8f00093882c4080187f22e32080840801471010ce881b004e2d8003408008dda88f108006080223107fe54806e0802d1f0052a88304080b119007920811602939c001c02184c00540802735000f0c80480800a75010b0c800808000f11d5a2c802e0807e4300fc48807808018b917b9f8800698765400301831a4002008195a100021480760801ead004f50801201af04000e46f3f000581cb8a0006008435a900036080d808004cf1b129080ce080288100071c814208008e9004d7081380801e0100ace080360800b23019c5c8056086406d0002388018080d58b0006c880060c481b3000004804c0713040002705010001c0803229057fa8809608001d35843dc8002311a3800c46cef40002c081104d000ea8801e02b384012a0c3e88006c4aac00003808088cf00dc308012089c9a100002c8042924928018606a39402be083145d000320813601fa7c0062,
  0x3c2bfc0078080222501591480ca080026b02cd90800c0800301030b58806c080195100ccc080200801b91129700801e53c0fc005a08074e7001f30802e08000f101ea14809608005d1004e488116911ccc01aa0a89d1d00000880540f1fa002f412948800d0107da8002a080082933e22c800608082df00e9e88012080c371008874802404f7dc00560800035080011b06d2e100120807207004cc4800408021af01c71c81a0069f5c022208003fd02fbd080760a4d9c0026cf7d08003c0800bcb251c0080160806c5b00906c80a80800c11079a04804e08086d1000b5880060800859006a748008080023301550c801c08007f70bcebc8036080035f0113e880c608001cf080023900f48d000c03b3dc004e0801f7500082880420819ab100081c8020080008304a95c802a08006f70e2f70803a080055d0df764803e79cd6000c408b7b630000188036080eed5000c548008080062300cd64801e0800c0b17caa080d0080023301a700805a13e11400b4,
  0x92a531000040808e813e7c02fa080034708004a3005611024208004e108b09c832e08556fd000030804a0e63cc00180800ef90016c48016080370100402080083cf8b000280f5e800002083f14500016c80120804c0d01daf8809c0a792000460804859008004806ec26b4800780733b800069ea89c00180814243000de4800a089d18002a1cdd9c002014f59c003485ffbc0006084e01f0000f0808c0afb68001c522c6001760b378c001e08039fb000d58800c02e4200748080006708000951f869100480806bef0012c0800814a610001e3c6454004c051894003608004250161d081f42e2da80004046080000c08001bb0bf808800e08013430016dc80486879dc000a080491900d7288008080184d01da5880220800cf100a0a4800c08006fb027ffc8074080006d03163c80720807ed30004908024d9f8c800180807dfb0043d8804c080357b00096081d6,
  0xee58c021a070ad001b608004810208d481b070317c000c080e73d00018c8056080016f021b808018080329f0004d0803a0f40ec00aa084eb9f0000c8807008016250020e880380802ce3062d98809605467400060800139081d00801224565c005806cffc00620801d3f0369088082048a14001e0800095025f388006080891b0001ec8014a52b5400300807f6300023c8012129a300034bab47800b0134c38009c04cf70023408020270237b881800806751017668830008005ad1266c8800c080a7570009708064085640d0001f8800214218c000a0802e25000c90801aaa5a14000408015c500270c804a6040c000280802ce90010b0802a080233306f23480182224bc00d2080259d0add48803608017f300a38c810e13df40001e1d235c000201ae00007008005033aeae0800c028f6800180800eb9381a988020080010d08001fd011649003408004430868508038,
  0x8023dd02677882a00b6a780008038888001e082d41b0000648094080027700e964802a1097d004224a06ec00480684340130080031d080033b00bd0d00aa0e0d38001852878800a60d6bfc0008682e94005a01f268002e77feec000e0801933016b10801e0800a9700751480c408000c795b3a4802487e694000e083052d0000588028855fd800480800c07791f58804402c4e0011a022dbc003a080210d0028088392080016701ee14822c08004e1b42ed480aa0b2d8c3000008800a08020b900afec805401df940030115b84001e08000df46b270804a70988c01545c1eac019a0339e0004e08e722d00002c808a01cb1000540d8c08001c26355000081d2180004652b71400180ee71c00260800ec3346178802409a9f000c42ae358001a0873ac00b827563400063bc388025a,
  0x8000971fb42c808c08000835ffcbc800a08008ef0298b0805a0824d2b000474825a03b648008a07df3c0084069e2c00060805491007ca08024370e680040229428000c080993d0012c080140800cb301dd088040083f455000048804e0800d8514e44c827c0800a1f02c3ac823417a9fc000208007f7003fb8803601eaac000406210c003c5cba04008c3de43401fc080452b00819c80c02d900c02c601a2300012080007f0653ec801208013bb002098802a5c524c003c0a24cdd000014807801c37c00120804e79000e78803408003b902fd00800e05bab4008a4f68b0004c080169f229d28800c08009590e1960806e08004070043e4801c0803497001344801e09537000020800b65233ad480188ad19c0006396a70006408125e7000708808c0800049080059f0872310030080a46300d4b080060800d8b00bec4806006a3c4002808001010800859013ca500c6080051114db588138,
  0x807b3b000690801e08076db006edc80180df6a4004a0f2dd00028080028307b8a0805008004c7014a8080060a253c002e0800293008958805c051fa0012a080051518dd6480a2080009503f168812808001fd276ce8800a080019144b6ec8002082655b000aa0801e080075100215c804803007400e43f81440070569b7400d808025ab0f669c80d80453540018080061719e9b481dc0460c4000a0802b8d0007508038080038b05866080700801c810f8dc080e48d8ad800de0800377017c94817008007370037b480340804c01000aa480140800d5501c0048006029b40001802b910006c0277b8018604234c00669cb0e0000a0f92640048030c840008080013d06eaec80160800061080028702cb8100aa080aae90022fc80ba08014a107799881ec08000f1029d20824416c39800480741780042080841100d944802608018b3028a08804c0800425b9b3e080300802f110345008012,
  0x80001d11f6008006c3e81c003c080d103004e34803609082a700001080220a6a4c00020516f8006608004552c7adc80100807e790001d48038081122700136c801c0a1a6c007e081c97f000b58803203c43c02ee08055970003b88286080e05300026483aa080a88f000418801e08039cd017294801c0c6ffc008a0824e95000090801e080bf6b0001ec80540803037016e24800c45912c004a080290500068080220850ec001a0c92d80004054000000c293ec8001408001c10a0940800a069054001408483470000ec80420e510000a831b07000101161f0003013eab0004208007c369f9e480927b9c68019608001bb1a564480da083371f0000e8810e08046b10003bc807e0800c95001b7080c60f03f4039085d80401de080fc01002ec8800c01d490002c209648002808017d50bffe8803c3b2290001e04a7fc001809a53c008a,
  0x42f9840054420174004808051790003e480424316880008080045500d2588018074a8800943e12a000120801079001c8c801803c4bc002406eebc001808005032801c480a8adfa0c00185e4c9403960a34e802d808009c7002a58809616ba3400222ed8c80054080165507a2e0808c080078b12ec68800c074bd0000c080bab50001a88016080319906894c80180804b1300b91c8024080092b00429c80bc01e64c002e05bda00014201a88005e08062fb0052ec800608007cf04647080720801c2700c5f480780800101061c2c800210d48800360800db700223c8108080051500524c800658b850001008003f10282f0807408000bf37197880be099ad400862383c004d80800e3b007d1081f20800f2900a65c81ce083590f000150803c08001fd0091f8801a080080f90bb7c802a08026650cd8d0801c08008410b75e8801e08004fd080071f005c1d00020834867000068800c,
  0x80059f0b88fc803c36c9e401e60802ba3001ec082b20800337063e6484b20d7d98000a2764ec001406b0e4000a0650b80032080bc770047cc80180800dd5018eec800a08002d704b90080321cc5c400066c4b700018080477d0014e0809a02ff3400025ccb28002a0855a45000214800620bd48001807a888003a09d224008c02ed9c00640800b030596dc80840970bc00e4080048b01eb7c806c08004490aebc4801a7dc1f8001208028670020b480121671a0001808e02570000708030857a70000a080b311000f0c800c080061f0b193c800e8f2e680096080229f00313c807202d868032a0786bc030c2691140228080a7bf00596c802e46e4200054080adf5002748802c12ea20005227063c006e0452e0005a080340f04b1f4801660d140002602cc5400040800c2f13d66480120804efb011ce88042,
  0x8000ad080032903ca510008143900000a08004ff0110ac80421ea5d800a801a988018e08006fb003fac808a03d6d800a00803b03006be8800c0800b29012b1080a408003fd01ef08800a0800a9f1b49d4806808018d703be1c801008392b70001ec806008004cf0034bc80440801cb7003a4c8018080070901cc54802e0802ecd0625b0801a087297700019c8022170988000208074390163dc809a082d0610009c082d80801f4901f210811408007c30028d880ac6218d00026080a11b001ec4829a5caeb0019e01e34c001808071510066ec80a00800f070b6e74805c10dd5c0096839f8000222cb134000e273fe0000a080009d09be8c802a08002779ed318802c0801ead0043608010080b50d0027c08060544980001e0801d6906192c80265e62980028100003db530988020083775f000118800a09135c004e0801d7b00a278809208165f700249480041f2474000c01d9ac000cd8a86c012c,
  0x80150c003c0802921000c8c80cc08de08b00005c81204fd4a40276080028108003730214d100340800119019f68808a080341b082f8c80205f9c5c040c482544008608002ef0186d08088080007108000e9178bc1000c080045d080046900bec9000e05dab4003a080069d2a8f888030080b041004038804801cff80056080033503dbd4803408064030092f4803c087d57f00003c801e080ab110010e08018080001f0800025300631003c0e4828001e02e2cc0036923bb0005008069df003bf0802e56f574005008024dd016c1c801819630c00880353dc0006080645d001518800e0eb994001e0c8830002208005ab004c8c80360802f6f002460800208ca4c009a10000830280f880661dc9dc00780d8cfc00b4049a34005c121144002a362bd8004208002a50939a4801808301610009dc800a0801e6d0ae870824c081513300028880d408014e705821082fe01feb4000e082a7c3000bd880c4,
  0xed6d400840801ea106cc74807008000671c361480900577a400d408007c940fde4800c28b4c4002a080091d051730800a72317400e0080d4a50082cc868a75281800c0080230b001088806009f9e8000a080676f0010a4803218e390006c0228c8000a0808af10006fc80200806b890161d4805e08003590382388030c9115800023dbdfc008823f8d4001e0886f9b000078800c080e2fd0002a080060801b470b2a9480740815eb30000ec802e08004e11ac9d083ae0800e872fd6e4803e080217300393880065510cc00a218b188001008013c30392b8806801e77801de080091d01101c82889e001c0018299e5c005c030b84002e724098005a08004eb018bdc805002d62c00340803cbf001a34807408c9a40004195894000808005110161fc806c3480c4002808000a3080016701eabd0020038644001874722400124eb1b00042,
  0x33f2c40042081dc1b000180803693d98c0066098b64b000018800602df3c004e08003b3312de0801808000f108001c10b439100023d8f44000a37ae08006008006fb02ec98801e946efc00140abfa400180802c59033cf4805a0939a83000010805e08003e500503480660b425800268e7d5c008e08003ad08d720802c02cf180012023e9400120f8d40003608075fb0165f4801005d9e4002a597c6000122af42c00a802a80400c006983401b60e5f8001aa875a6c00140d760c000404a004004a081b005000098800a080035933dd64813e5e576800261151e400a601d64001e0d3ed8002400800293a983008008938ad00042039f3400405d1764001a122378001e08002593d519c8022345c4800320800d2160440c800a08001af232740801408380ff000058800408005772949f08062,
  0x80004908000950ef245001e080fe1d00058880a4081320b0004a080600429e000220806811000da480de080015b00aaa08012080f8c90035c4801808028c1000d74800c085c3f300020480da0803c43031e8080a60a80ffd00000c816e04e58801be0806845014014837c3e7e6401e208036e900296080248c0c080048cd09e800169120cc004a544fd8001e08079d9000a6c802e080002508e9508006089fd6d0000b48002080062f559fa080820dbdec000608009590c04b08068134900003a0800935320154804e080065b0d1d908032024ab40066236a40012016088004ce03322c001e08010e70081288034080004322f740801e08008050288fc801e08998c900007880300800139148128800608011f500144c81080419ac0002080036d07f8c88064025f8000360800b15003594806e08013370141c881483d9c68004408016d900f6e0800a6bbc8c0030a472040018960f9c003c,
  0x806ca9009cb080c6053084005408a2a400640801fe100072c80242c0c04002c036a0c001801e364003608001a50b8c4880340811ba50046b08038080011903d540805208002950a10948024080c1ff00015c805a071e20005ca5ad480120081408300191882dc03e3f0003406c7080282080a4ed00020482a601e9480006721c14005c8a5c3c010c08006fb0487d48078080520900132c8032080c98f0075e880600fe158001e0803b9b010d2c800490c72c00720e5aa0001a3688c4002a7967d8001839f8a8004c0803ee700843080b467b1c800aa21aafc01926ab3d000460816217002cac806c080026b0abedc827ec9d670003c07f6d80196080025108005cb0089f5004e56df300152030fd400464d5260006878bbf0000617d98c00d0d854e4000e08007c9003b988042110b040010,
  0xad539000788bbe60006caffb88001e0801c8b002cb48024082a2c0060081aebd0003ac802a080115f0198b0805ab7d6f400120890433000118803a0815a99000144802a081b59f000c30807a08f204048002639c00e403626c001601c6c8002c0800301008fb08040035af00030bcf07000500ee750002208000f1016f74802c6457ac021c065d5c0100080db31007f14802602c5300070080006d1f44f08036080040f25dc4c80ae08003e50049088002052b7400460810f6900316880364fd75400840220ec006c080cec9003474805008300c002e0ae69000120e0ba4007871796c047a08153b9000cd8800c01c4d0002c0616a8001208007c38cdaf4806613dd88006a0800ce5002db4804e01e3d800025fcecc00f0080015d4aaf7482320ec5b0011a2da91400181714ec000e,
  0x80100f00708c803e08002a101b7888076080432500159c800208001b700f848813805567800a608020c500450c809002c60403aa701098023e08007eb00215480360807db7000d8080020801ead0008fc80660805df102a470801e0808c5d000374801008001cf06ab3c80060800ad9002fb88018090c8f7000048803608010a50841748006026fa0001a0a66cc0060528a64008e2e91100042228414007a08063ef00d408804e08164e9001c2480a010899c0014080380504186c800a11be000038097b100006081b25300058c801c04fadc0096080008908ee6080e6082939f00074c853e08467b9000168801808000df056d48801a08e44ed000014809a08004e1031440801a1444ac003408018370159fc8024088c3e7000054800c6a0cd4003208009a96c566081240242b8005008034f107830880a60800fb3000e7c80360800269024fc0804e0c240c000c75eea40060327894003e,
  0x800edb0a9f4880d0da19d8010e0cec4c03bc08006ad0dc33c800624ca18005409307bf000040804c0801db70027a880ae095a74100000c808c80f2f400162d8d18007803cca8001208005030036e4805033289400241379fc003c046664001e0808cdd0006f8806a0800b110047f4805a0802185024f9082dc08000ad08001910fa879001a080261500182c80ac080040f03125480020cd6e8004281afdc00960259a800360ca4c770000048006168620005208027530959ac805a080033d2b75c8802603d894000c0800c310054c4800cabf7f4000c03517c005808cbaef00005481980809539001e3c800c080ba61005ae483442473240006091d3800360801f490c638c8006087a30004605306400c85a5edc00180800b230017b480405e58f4002ac522f00056080009d036164807c08020b101914c801e080007f127530800803cb20002e,
  0x3891c0020080077900687480d2080037301b238809a080006d080011b02316d0126082ee0d000888818608005ad69015c81b249dd0800460810e1f00036c81a608002656f1510800a0e355c0024125034007a080a6df009680806008000b3015d40809c08002c50f70288030b754c8000a153144000822e94400d27df1e001667f223400185db7840062082fa0003a0801843000aa4804809d92c008008056b100276483cc08012df004fc480640800167043fbc808a01a178004808008bd51f798804a72f544012c08003550094cc8216080028702428080040801d890eef68801a080037703a54c80820802be702cdc080540803ec5030948800611e1c400a216b13800480819afb0011288062080356f04e46c8054080010f02197480040a80cc005603b5e8002806af08002604b40c024a08020fb0052688086115ebc006a080035907e768800608012b90013a480aa,
  0x85428f0001d8813019eca802183d46f8000a0874755000054834a0ec270001c080bcab00019880a4096c73900001080a29cc4cc001208005db0099f8803a05aa8c000c75090c002408036110006fc803e080055767257881260aaa4c018a080143b001278800c38784000720800dd50200648006069e10003208003f501b6348016080083302c64080920ef3a402f8080d8ad00134480fe0802bf9018a7082ec080010700dea8802a023c7c003008085a90006cc80a40809a75004d0c800408000971b7b9c8018080194502118c80081403fc003c08009c7004394801e6fa72000120c4b919000004821434f04400cc085233100015c800e064e20001e0805213004364802a08454b7000050801c1345f800e01ce9980064054690003e080008b01f99480d808006cd00283c807003e8bc002001ac2c016c0806ef300bfdc800e21a870003a7d670c0030,
  0x341148002408001eb10620080562433bc000402240400560800611836260802a08018f505efdc8058080cb8700021c805408003550047ac801a080548f0008c080900d29e0001003f48000082131900004031908001a0805ced0011cc803608009d90acef88012038374002a081143d004cf08024085e98003c0f8fb000b83007200044256318031885ac6801c808011fb00203880de058ffc028e082c22b00010081320802f7501b9a4805a9d307800040284a0003608008bd003b7c800e080293f002f1880340801ebb0018f0804444447800640800ce30ddfa0803c08001fd11e728801a0802047000a94802e0c2118000608017c90884dc800e4af5f000220c8d3c000c27ca2c006608031450009188006176c1c00540805e8b00042c802a04a1c00090414c6000780881f2b000030800621c45c00c60ae2e80038,
  0x80078b1ee5d8807c0807c0700117080240812347000f7880a20551ac000208013ff043a60801c08000c706a1b8801a0809ba100662c801e0f6a78003608008bf019bc480de0b3db007a801b240002608ed12b00004481200f8b9c003c08012d100c40480520c4db8000c0800047270c00801a08003a9452d4c8022046db8000606d0ec003074fa84001808006417513bc80140f9dac00420802e3f003640801008011ef007aa080362c0ff400540de7d40006080009704d100802008007093cc4408012080043f010f24800a08003b309007880a20ef13c006210f8800022c5a63c00561679f0000c0800d21027e98801c0801ee30d80c0800608db12700002480900802ae3004aac805002502400342f0e2c00020802da9001228803408000ef02a9608012080064900bab480120800977029ce880805ebef8007c228ae00600080ccd100612082fa08006fb767c1c8012,
  0x80258d008e8c802c1ebabc00a6080002b0800035bc4d210038080203301adb08052080035b104d6c807a063d28001008037a90076988032193304007608007ed006dc883e0080d43b002a5883ca0800f17075684800e08dcd450000388006847a9c00461d02e000861d800400ba479960007c0eaa9800420800ceb14c724802a08124070002108032034d54000a3af33800021522340078082425f00007480300801da700281c804808059ed00614c8046068bf8006c1ea2f0000208152b7002e9c80185a2ec40042ace4e8001806629800180972280028080009505aaf8808c080211303c5908322080729b00168c84a40802ff9002ab4800c1ff524003c474114002cb61524002a08001f30b26d8800a08000b50d535480500800c610067ac805a3f93a0006c565e9800f408002f514766080240800fa1005b388060080d081001cf88030080e22b0004088008,
  0xbeff000b201ad6c005c080bcff000f64800c02e304002a1951d8000a0a2054000e080009708000bf0f53a900040806193019a70803caa5c38001a083dea100011c8060080022d05d6f48028083ae37000054801201b45000f6899b14000c080047f5050148032080064d04a588803415ad4000ba08011ab006f84830c080011908001b700fbad002c080271700362c860008032f90010ac80060251f0006a0954fc002a065c58001a08257db000e2c8010676a7c00300ced6c000808f2b4001e0800199098198800c080232901f910803c642dd800c60801e2f0347ec8018cdd6cc001207b578004208594b5000134802a080024101b9e080220800f4300462c800608139b50000f0800e080b9ad0001ac800608004a35528788022080dd35000edc801808323c30005f4800c081d9f500012c80180802ea3000594805408038a7000a2c807a702830006c4a5ac8011208006d900f0848048,
  0x3269f0002808008e900d3e0808a0825a650002f4801a0802f4d01d8e8804c08092ad0030c080180800425040b9080aa6f973c0010080a7c900b0048048172cec00080800151080015d01976d008e0803d330271e0801a3b263400046784bc00320800fb3031f40804c0805a13000df8800e08010c108006c80f6096b1450000208142080733d00030c83900800b6f4f221c806208012af00980880280800c731f5c48803e08cbfc0024080102b00145480360804b77004928802e0800053060c6c802cd4059c025008004270a5b4c823a08007131ff350801203b6c4007a0802d9d003358801cbfe62000080801aa7000910803408995fb000018801a0815c1f001724800c7db7fc00120800e7d03c06880240804879007af080d2290e9c000a0801279007db88032052b64001e91aa58000414e5900014080042507e54880640801c2d0d28a080e0080440b001c60803008009fd044c0080a2080703301a3d482fa0801ba7003128818c,
  0x8016d3000c9c807e08045ef003d68802c7eaf100024864db80016bb96a4006e10244000d811bf3000420809f890005ec80229c8688004808184eb0009d8840a0801dd7001214801c4abac400122601d8000e080f66100298c8010080055d073adc803e01bd90010c080146b0025f882d808006a300c95880283312180228080392f00a93880a80d62d8003c08019450d9c2080500801bc50020c0800a3d710c000e0801ec50b20f08060623e700006a7c0fc0012555c20000c313168000602b37c005802bf2c00060800923008c40800807f2d000ac939678003602e08c00720800c6d118368801e080150b0020048098081180d00020c8072082e5670000e8807e05fda404a40800f4700199c822e08005958b715881ba080020b02580c80428e3260005c3c71480004080035500a9e0800803fd10001c08000e9010f688014,
  0x8a7eab00009480b401e73c001e5383a80004086d9eb000030800816daa000340802a6b005ef880320cbefc007e080cca3000ff880604b16b8004610e3e4026a08005b3156708845e08014b1054fc48244080e8bd00111c800e08337db0000f880fa0875d9d00002480120800065037b00801aa9ba54001808040f90008a4804c080e761001b24800c080019901449c800e080061719e070801e083da5d00005c800a02b680001a0805b25004114801e4a0510002a06e49400a80800f290197e4803608000c101570080b208044510043d48084118fd40050080d6430004fc800418d9140002082983f000938803608009f7019274800a0805a29004e78803c20c670026aa4d11401aa08004a30423a882b401c8e00028132630001e080007f080061f04c89d007208001c108001e7023671002c08a94ad00006880160801a930032dc802a09be68007a0800da303ebc480420f7c600036678e9c0028,
  0x24f88800540361e00012312f9c000c66c1740012042a800044091fe97000028804828ab5801d40800ceb0553c082ec0812253000378800c080018d07c470805008533c3000050801801fd0000120818749000554806a08200470002b88002083909100017c800c3cc76c000a029b68006e08003971084dc803031b3d40052080185500bf58801e0804f91003744838608000d3350050800a080789500075c80360e55900014080bf930041a88034080015108007c900b2210032100000796a85cc01e080eab9003700801e12ed6400be0284880030080026b008238801a1d7b3c000a05b9e0001a0801cf900535c80660800c770014208322084b7b50001bc8014564044002e08000c76ea7088122081ee3500184c80ee081cde700127880420e90c40024074ff40048080c0ef003a44804447723c00300bbeec000408003cb029f348020083b41900016c808208000c10320b88086,
  0x46f8d4000c08117df000a24802a080ed4100017081b4080095536b11880e6047284004008001d301fee480bc0804cf1005c9c80ac0817a1f0013448030080016f02103c80120800b4701321880260f136c00dc2207dc00fc0bae6400e4280f4400600c765c0102080156b096600830808025f7002770803c080dcb5007088800407e1b0001407e628003c36feb0000c0816ebf001688803608008f9019bdc801e08003970844308066080067f5fa49c801808002870063dc81720818a87000270807405421800ca01c074010a080122900bb60824a080014b08006b9014875008c2935540010080008b022d94802a21f780005c01f2b80078080042500716880109ede28000e03b38c000a01d5c8000808023350010e88076080bf390019148018087ce1f0000e4804a03f1e8016e15028c024408000c12eb8c48038080a765001a548040080013708003f500b85d002c08013bb3496f480ca,
  0x87cadb000064808e2c24d000260803eb902a47c806c08001bb1d5ef481680803577015e44802a0801997151aa881a20b6c7c01d60801bf70da4688022080957500d914806c0803a87000b7c80800568dc000417520c006e08008210117f8801c0825ef10001e080440a6f8800340257100036080008303680480080e29340030469574007808004b1006c5c81b0037124021c0babfc00460800aab036e408006080022301358480420333f00068cd7ea0015a01d2ec009e080250700f2f08064501d080078153e58001207a3dc006208002590a9f30802409cdd4f000008805a080033d0859c4800a080118d3fa2c08038082439d00023080522c85fc003c0803497006474806c08b570b00003c8098572054007e081540900043080e208000610eb8cc80720802ec107153880f00838f4d0006d8845208001af073aec801208129b50002e080a00808bfd00216080d408019510d3f48807e,
  0x7fb6800422240b40046081e58003609c027100000c808404602c0008b8e4fc001608058ff0014b88026c1231c003c0813915001834803037f244001210bca000043fb7d800302a92e8003e0917ec001e05054000580802ccb007530800206c184004c0806ca1005574800c0802a830385a4808a0801fff0019988092082faa90002fc80d208cfea7000080809a08061e10007a481c446b16c00641486740140034364001c0803a27004374802c14b2a4008e0816c8b00015083e4d10da8009e0365540024c1ace4001e02edf8001e0800a8506176c80400aaa6c900000c8020081d8390003ac80180803cbf009d348012a70318002a0f3e74000a0804e9b03e3d080120805dfd000954808c0801d23000be480240c5207d000004809a01b5e800140a72bab00001080ee0809f53001eb480fc04056c02d6080019101ca108002,
  0x80016f2980bc80480800557018b7c80ce08039bf0005c880180380080144082e82b000310801044e1d00012381fcc00601530b4003e7e97300012a9f34c006608ab60005e3d623c003c0800295443ae48068099314010008007bb03300c806e08014bd05b480802e0800067070ddc804e06fa38000e0806e29004334803a080280d01042880d4030b3000340800313016c6882ae0801597001c84826e0809a750045f0800208001a501b604820830f054004e08003cb0054008092080040f03416c80780b807c00dc4005e40024104afc00249b50140062083c2590003a0803c2b0f8800d6081260500027c8030047694001408ce93900001480720937483000010803005c93000480803259002060809a618fe40014b10d040018080046306ea4480160800a612e4d78807e08069b30013ec8242080a8c10003b8801e468a3c0700081b7130005dc8002,
  0x81cb0d001374842c477e7c007ebe09c80056057814002a0800071036838800a6e162400aa0ef110008a0bdf74001e18ef2000ca12af44007a0804f0900365880360802ac00181276b400760800191065a90804e06d4c4002a08001759d63e0836e05d0bc0040080003508004c7102bf5003e08003a9004c88800a08000e9091c1480c6080263b05623880140812c010001008066080011532a3748090080909d00b7ec8286908fb801160809cd70001c480342be93c002c0824b1b0000a4809a080109d020fb8801a080021d17eedc803409f0240026080219500fd00802801e9f0008c26d0e8002a08099850029a480a008021af023334800201c600001c08022a308f1d88036080075105109c81a03db8b402c8d5a5540008081b0e300017c807612bcd0000c08013810047b8800e080154900d14480400811cbd00066c8086082d9001c80679c001c6,
  0x1bee00016080078d00207c80f81ee72c003008155fb00013c8028080042d5611ec805a862560000608009f7a3899c801a080570b0091a0803a0802267001ac4803e1024d00084add088001208061c9014564805808007b5012f2480060b854800e464e0c003a808013ed0062d080c806256000181b45700024060088002a08003370067fc803c0526ac04620800bf59851d8804e083397700017c800a08004630151088008085e88300006880540801ab1005650808208001a500d794800c6b480400247f24d40036530760006205533c009403a8540020c5c4dc00280ef8d4001208006bb424c80808a080020b17ec14801a36338801ea0802a8901230c8180080013317d474815008286c1000114801219bba00092080c6cd001a8c800c08067790010f48012c715c000401fa1c0000608027950181ec8042080f23b001b90803808005f304f4c0800a,
  0x48a9d4005c48b87c001e08001a50800617011649001cc66b70003e0cb49400522c5230005002dcb0002a08518c50000448004ba995400660800277045ee8805413f980003008000f18e2ae0806289c4d4000a08ac78002a080c3bf00108c817c10411c01c80805d5b000ae480b816877400c68ea2b001ee0e65e40388080311904797c807e0801e25009e2880060800ad90327e4800c08001b1032034801a094918300001080340800aab3ac2a8800204d9840060080078b4716148082080084106e700800c0a5168005a080110b0044ac8014091384001c080003b080038b19fd1d0002080010d021c50800c0800be90c356880120913e8b000014803c327cec000a029568000c9f2fd0002608029d5024d24805803ce3400a4080483d018e6c8294080082779b8a480c408001f308007f7009775006642b49000360803b8900135c8042080018508008a500b041003204360c001e,
  0x137888000a08017f5012bc4800201c7e0000a2626ec005a081108001a188984003408115e700047481ac323efc06280800805228744805608005cf711448807008000532e2a68807e082ca050000fc80200283840034080df3300039c80062e1ce800500803cd10008d880700800259032988803c082d8450005a080080800cfb0fdff080040802b13034638801407dfe00114046b38000c080c4bb001ae0800c08024f500a478804e0369d4002a08003d70097a88024080380b0006508006ba1c34002e076bd80030080007f04e3a8800c0806085000a50802a0805ced000d2c803e093ce0003c08ebe0d000038806c01df90000a08004fd5ef40480140803b71003a7c80480800f4f01fa8480060809a8b0005c8807608003970cf38482043278f4003c80b014024e49b71003b40803a5b001088801e08000c11b8c2c800608002f5598f408042080177b00263c801c3100d40024,
  0x803379001aac804253c3a00018277f5001920800aab0028bc817008017bf001f84815608005030250408058080340f023c10804e08000fbb5b7ec816208499af0001b080c601de8c0062583ea00084073148000c08121a5002d4080308d5260028008001cf14f8e0800c674fb800d2043794001226838000022e2dfc003621175000280a86c0002a4905840020080cb99000b9c80be08001614b0f90817a08007c90080ac8008d843dc0040080075500bb74815c0845fa900003c80860a27a7d00000880240800f43000fa080120804e9b001454800c080bbdb00a7e48022a8e6a0018e08005ab04f4e483a20800071036640810c080010f01a47880960dec9c000e1951a000b8080c0290024f0800e0804121002bcc804208007bb004f3080100804bf1007830803c04b91800300800047063528802a02d69c00561a7368005e0804307020b8c802608000fb062b90806c,
  0x8012c10061e08200084cffd0000e0802272e2a40038080f551000f4c802e0802027006db080080db58000400800b6f05d60080aa08002834c9e1c803409942bb00000c802c08002b300877c80040375cc01860800c0702c958807409ac0cb00001083120840a40058092f81500000c803e045ca000100800043080008b04218100b4463db8001807dec800380800337005708809407eb10008c15e72800a0080594b01a53880f208050ed00466480d608003e5009fa8807408137a10002808004085fa6d0000a8806210f684002a831fa004f2080143b01511c8046082bc750000f08008081ed030000e08034080002f3186488048080335f01c3c8800cbd6ab0002c07dc1800720806dcd00293c808a08001b747ab8080160890c4d00006c806e23a158005a0a0f4c001ed1a95800ac080510b000b708012425c1c0032080006b08001df353789000c037b70002e45d56c001e0814905000168802a,
  0x3f1760008a0e47ac0006086c80003c08007dbae0cf880f463e3a0002022cb2001aa08005ab011fe4803408008231d75dc8032080cd1f000a4080e41f7ea801d408005f371b130803466e568044c48b9300036090d9c007608006f7062988802408032090644d0809c536898005a02652c002c080abd70007fc80220801df5004e78804208000ad020a84806608009c70056b8800e08463c90000d480220800ce3008e988006b14674003008013ed005e1480d2080326f0202c880e44b01e00026080006708e2f4802e74bba8007408035a1000b90805e080041904353c805a08002ab0fb6a0801a08008bf003a34804e14cff000ca080d4e30003fc80aa080046971fae880040801feb001b608056111f5c0022080c7fd0010508380497b90000c1fac08002e0800551092c94807e7888800044080b609000298801c2709c000c60804c33000cfc8050080022d00721c827a,
  0x80005908001cf0eb2010036080ac6100af5c8006080028703c82880680810523000e688028084dc3b0000a8800c14ce5000ae08053f5005bec8018118bb4006c0843b4004e081b7000020831ac3000424805a0800137018128805408022bd0007108040080e2bb001410803c08002690cc8e880320808bfd0005a480060afaa5b000008801c08017d50317108170227630021668a53c01e60acfa80198cd3498004c08cc10009008000b35f1c908054080122b00259880a808027550018d881d00801a110048b8804c6b7ba0000e080a0ab00055480060211d80022080094d01f92c80120623d0000c080045d866f88806c04afa000120fb8ec001808011a121992480060800419004380802608c580100002c804297f790003a0800c25003234807408062950004e4825808271570001248178088f11900005480ea08108a70006608090234b40006608008290057b4804208001df0800347048991000e158a5c005a,
  0x8003a906920080180a1cf0004c08007cd03241880060803f5f002364803e113e700046080875b001494809c09dd3c700000c836cdca81401e63ba948005c316d50014213767c004208015910b380880c2080a355005bac8022022140001408037d500195880181e6ff800243d9ca0006a0db9e400ba0800a9300ead8815208051f70009d480ca080202909dda0802a2847240044080044f1462ac807808001a3526da480ae0affe6f00000881020800265081ecc81f6041aa802d808000892b6a08808801e7c80056c946c40012080580302aba8802a0801ad7000df48004080082105207480500a06e4003630659000f008010f3005830801c08033670712c8802c15b0e0003a2d2d240060080276d026cf48006d981200024080031301e9d880a4080018500aa308150081948f000af082261487dc01e8277e2c032209e2500086080038f0b4ca48022,
  0x80a9fd0007e88030d6fdf800287311a80192080015b0c6a4480606523d400680fe0e4001e7e4dd8005211895c0026078478006c021070001208003f501054480060df780005a0800bf50fa5bc80220800653004ff8801408000d3089ea0801608099c7000d5c80c8d861840046231b580026080189d0c4a2482860825c005f60800059080008b041f1500480800d791752ac802e0347b80018080009508001c105362900200800b93005378801e144bd400040804adb0008f4803805f374001228c0a000c6080109d003d7c80360800067080011510ce99001c63507000060801f8500125480140801511003b5c8006080abb9000e30803608001a5080031d008a4d004230b5c000045cb0680038080eb31000fe8806a0809037006c0c801e08007db170c2880a21baaf4003e080064d0094d881ea080023b513b3481700d2afc003ac65250000209e0bc006035bef40006,
  0x1c90bc001e0677280008080010108003ad02574900840d75a000640800fa309d87880da02a0c400600bcabb9000004808a0800e3b0b05f0801e0800e350ada94806a08007b5002880803608008510352ec80300279fc01340adf5401aa0803341002e8880420807a0f000c1c803c08001cd00b89c802809d65c005a0cc1c8000e08009a30198dc805a091e6800120ca5dc00282751e4003c02aa74004801e0cc00f60819c001da3e198401262cfac0015608003711120ec80a45b58b400c40800ffb19691480622246800004080060d00a87880aa0805beb0030a480e40810b6100332c807805daac0028030bc4002008061c70003bc806c0e6b04009a08001c139a95082167e498c001a14c15000040804451009b58800e08000c704d61480240800edb0570748064223e6c007a2e55180288081fa6b0000e880040805e2d00f270808c,
  0x800301080041b008dcd002a08007130073e080c8080158f006250839008271c90001d08004080141b31b2e8804808001f79be3f88078080229f018768804e08001eb2e7004810a08154ed0003c8808808bf90900007880204ded780070080be5d00019880300800469010b7880302152c800501de2c8002208659c900006c803608000953be8d8806032abe800563cab7c00400815bff00257480800881caf00001c80340281dc00c818f01c01ea08000a703a1408006089a8b500003c800c081202b0003cc8044063b8c000a08001cd2b5c008008082405b000e50800c0803b7b003278805e0c73140012085383d000228805a08030df0298448032039e200006083d47b00025480660826555000e3881f808005cb08e6b8829e0815cb90001bc822a08001375e5b98802e13f8fc00e408000fb06e1b48006074f2800140833cef0000d0805a08db0c002408000a303c82c80060802e3f002be8804e0800b230706948066081a9a10010408046,
  0x81653d00058c8046049f98005008020c5001888813e0800503027b448246ccec50001263b6ec00060800295080048100f581004604328400082f161c003a075030005c0804135004648803a05157c00bc08051df00632c8088061a340128afd9bc001e080166f1cd450804008e22cb0000308180083ed6500009081440800287018cd8800c2b9a10005a0804423000f2480621b91d800100803e05000558809808027c500561880ee08006830768b4837a08019db0009088010a87068001281371400261eb6a8007864e4e8000c08003d701e6a08076076854006c080004308000673bd5dd003c417e1c00c208002dd01ace08042669904003c08002cf06dad483e20800a85ad22608008080468b000eb080160818c0100057c804e04f99800080473f8005e08da519000024800c02c07c001a08029ed0a1450800c1f85a8007e278914001008612950002048024,
  0x47cdb4004208aec2300003080540800b11071388810e07bf3c00fccd2f84004a20f6e0003c080b9930029f88048080119b03171880486bb538008a08034810335a482740c324c0230397fac004008309f1000114800ca56354001a080011903cfa080123070ac005a0383a800164fe0fc002c0801d41002a2c80180c1d1eb000004809a0835603000060813208000b50800115078da5002c023cb400be0a5f18003e21b56c014a0806401011b2880d820d6b80130080a561009d38801225358400381b176c0004080f8b30012e4801a08017cb003398801e16e8e4002a060d88005808064930002e88068080aee50002c880125a3674001c08f1cc009008167ad001df4803c082147f00039c8348a0f8e40210020cc401bc08001330800517023ebd0008080135d12926c80060811ca50008f0803c08067ab0034d880040807f8d004d70800c2430a8001a,
  0xd5b4f000ba051c9c0120084934300011480c61367d002340420a800080809eb30086c880460800049616e5480020824445001228803a08084a90072cc80740bdacc000451f27c00840800ac1013eb4801a585e08007c080010d08001391b183102a80800f310036e08006037c94001c04434c001e1d1720006e0c689c008282a700002a08014d50e748c800207a5e8001608016cf03ca5c80aa63ce3800e40801dd7000ce080c4080092fb561288086242e6401320288b80234080008302ae00802a080048b01f42c800a06a5480006081be65000294801e28b450006e08011e705df3480ac03192c00060800b574bfab082a208002655f09b480120455d800ca08056e700932480060800955040b48802402cdc000128ebb04001e08002d79b4960810e0800593094b5480a80223bc00680804831004a548024080011b00cea48016dbbf10001e,
  0x7210b8002204614c003c08001af0097bc8006080089b302c1084da19c47c002c08abb5900001c80181a11e4002e0802ccf038a48804a22fbec00183dc04c000608009a9493f888022080ad3f00983480a208035650669c080a808046c700699080ec0803d7b01923880700827ad50001688054080166d0326d08054090d5bd00001882cc01e2b00006080305b02af94802a01b83000161acab400240803e8100675c8014a960640016071298007a080015b080046901748d00c64a65580064080590301c620809208099470005fc805405b71400300bbc24033c080646700055c803408071c900021c8012077d9000364dbadc0080080041901e2e4833c084449b0000ac80346d6e9c003208002e300b900800a08001bb02216480480800fa7052bcc80320a1ce6b00000880a2080ec1b00040480300800595008954803a01ffe0001ecf015c001e4ae9f8002c08013f90688f08040,
  0x891a6300002480a866ab6c000208010f100fa10804209094050000148004686d9c001208038cf001ec08012080438b001be480d4080014b15570480240bd7669000004801e08001190800185138bf1007824bb00000408000c108001eb0174790048080fe4b0031f880ae08051d30042e4803e080021d1bc6508082080011901188c801808003353cdbe4806803d9c40064080013d00df8c80180800d2d02ed1c80f2080276b00c65081cc21de18003208009070874f48090d999e40054080597b02776c832a0806caf0030f880e4188f30001603a0a400120c8280001203b214006e0802ff9080f80801608156c7002094804e08079f7002cb880ae01fa3400080800ec34cdac482da0800f4366f468802615116c0066080045d0d6d80801c35d1980014192e6000f4080704f01486880260802ccb0464ec802803861c004808002590888548002ca9468005408001bb08003a90174a1008807e0f0001219d2d4001a,
  0x24aa4003e4ee200004e08002ef0f24f480160800c89005e6880420581ac000e0801c3d123058800a0467340038080098508114c801e290e48016e08032b30032bc85e20800445080048b005a29000a088dbff0000b480660812f71001db88084080009d08001df1341310012080024b200a3c802616f120000c080020b109f5880521de7f4001a0800db7118550808e0808fb90039fc803c131694006e080005908000970711810042080025101da8c8004080001d09b78480060999013000018807895b9980072080069d01074c801a0800047080031303f621002e069da4000e2c28e800280804e1d00e8c8809c0800aab04f860805aa00f2c0012080509f0011b8802a08044ad000a2c80bc32818400eec8a1e0020008003fd08004bd0077e10328080016f137c7082c6b8b334000a06ad10002a0813f2b003dec8044046604006622db58000604859c000a08215230012d8803672465c004e026ca000ae,
  0xbdd6c000c08c6c1100004c80460d594800440801d230060408018080312701ae308006063ac4008208009550c6c008068080035f01285080e408d488003a08000ad08002e7034b0d001408001b1080032b01ce9500643197640066a90d280008080091d008048803a06990c000e02b9d80010144cd8001a0e147c00044f7a24001e9396000002c0b714004608001b78f07f0800c06d6080048081e31d0010f8801a17b1b4010808509e9000124802808006fb19f38c8236080064900b7e8809a080011900dd3483ce0832be70009688052035fac00787ac754000c080457f018d8c8026080010f043d00803608244d5000194801cb537dc002a08096d30008b8802c080107b002450808e082373700074480783416c4001e080011909616881940816df30002c08006041fb400040800dab29c2d480060802467016da080088b7570009a8cab1c002608000c5079310800a,
  0x95a40005e0816ae3000c2480961db038001408024d70698b080600813cdf0003108052032ab4001201e0a8007a0800761042e8c81900800095080010127bc1d003c080170f00eed481e008005cf00362483ba0816e410000d88096c91b54000e0603e0000408001f701c4b880d499f95000220805f3300041480180801aa711bbfc8026080eeab001130801e2c4a0c0016080051b0045a880a80801537013a8880147b8950009608020ef01d4ac8052716280002009004000180800655082ed08036080267b06c614800a0800af10ad730806ed01e04000a0800095039960802608007cfb54b5480480806e150008ec80064aa72802f2080259701c824833ea9671802ce080004308005110d8e6500140800e09005d5c800404c9ec00540a4309b00000c802a0ae150001808031c3000a2080723679d400420802fdb02da6880d808029d5000708801208016331231a4803e080098f025f58800c08002d70088108012,
  0x11d2c4003008025730038f4800c08008f50430a4809e080011b01ce8080c008001cd65bf008034080002b096a08807202676c00682e259c00840283dc042402ec14000eb35ca8004608070ab000f548098080fa430014148016080804700c090801e0c4e5400440804f9101264c800c08007bb002ccc80060804f7b00bc68803402f1c000bc0808465006da8802ad21234001c0917ac000c6c339c0008080194915c29c8046080030519e64880568855ec00a8b654e400060524800022a3fbe400e4080002905fdfc806c0805d0b002b1483ae0800259008340811c080411100d35880f40b316000427568ac0014080187f001ccc807e0803b210022d8804e08016db00201480460800b29019b30800e0800dc900ae7c801c0800f531ab29c810e0804a57030a20803008057af00048080ea0590f400b6bdab4001324247bc000a6916080020080094f1493688024,
  0x85abab0000e8801c864330004408002dd08007db00548900160733ec001e08042d300c9c080080804513028cd08082080230900632480488f676c006201b6e800a80803d2100119881720801139029cdc802a0babd000aa3f1f240082506658017601dadc04968c57a000860814def0002a48060080ced70013f48046c7b5e8002a04b38400660801feb1347a8800208044fb00356c800a0812be90020708030080061f0b1e70801a99c664007e0800685003440800469b628000e0e7c64000608008150208d08016184c14009008006ad00d6a481629cc30000380801d3500149080900800a13534c5080423a4554021a15f46800840800083080017b2372d101b608009fd023b7481be0457e800aeb0fd0401660b2020008c0800f4d003c28805ac673340018308404006a0a5a500134a4b778001608000e301f6bc807208016d301e1f88012,
  0x7b4c74008008025f900477481780801bd715e97c803c4be2ec0092080006d0800115045f3900e408038d7001690845c3fb2e800f608000c50fca94816c02a18c004e042918001408002f51d4fd0800a1dc28c00600803be3000ccc800c08001fd01098c800e0801b590044a8801e0800985005ca4801c32df9c001e1808b800080786b800045b8c00007e08019310249b4802025351c00a816aecc002a0800d8101dc20800a08480290002f480600a386c000608000f102de4080728234c4006832ebc4001c01cb9c003c44ae1c00360b11b00036cb0c0402660802b6d001c7882aa08016750900848032080002b080013338b281003604be5400a61458d800180801c27039d988060080007108001a546fa89047c272f60004c3a97b800020803055000b54801608190330003d8805c02282000060a59ec00280801f9700ed6c800c03b43c0002,
  0xfad1c00180807195003fe480060800fb500b5b0801e0801fd303ab6c802a6d8300006608001eb03489c8084c99ffc003c08025bd0c47c4801e08005cf00cc78804ad77b4402140801e4f01b15c804e08002650d51e0801e887184002a080059507431080502fe9f000125f6f44005408d2d0300002c8034080005308000f138d2ad001208001e7134298810a08755c03e208006f10adf40803234e4ac01fc6d2f540014080417b0478248034080050927a314801a0c0fe000641a1258001e0532a4002c08208c900031c80a6080124702b3c8800c080006d0b9460800ed4be04002e0b56f80020486cf800f0401b2801b405aba0000c089815f000078809e652f94000408005c900e3c4802403191400500ba58c000a21b418000e0ae4dc000a0924c99000018800c1efcc000a4048c5800340388b0008c2f2498000a,
  0x80adff00016c805e08000c781360080620801e9500213480220800d0f786258806e080325d01b5d4806408006f71050848024080349d00111c80184ee91c00540800c73003e64800e2be6c8015c0801093000fa081b0080122300bc00822e0800a610027ec81680778e400048b2c24000e0800a6f15f490805207ad3c00fe080064d968a1081fe2e26ac001808003d701ab4c8010080385f0014c4805ac7d43000301b41100066080bbc9001b248014104cb400582ca8ac004e5e7a9000300803e3300fb70803608060cd008acc810adc8770000a1cf88400480475a400d408000e523124484f801efbc0024325fb4005e08011a502e5f0805479363800180800d1f0d7fb88074080356f000590801e17524c00341634c40018ae15240014094654900002c806008000831f9e4c800a08002ef013ec080960802b4f000f3c804a67db00004c080009d080025f0b65f9004e,
  0x801d690d558880021c74940018082af6b0000c480a608059ed02b33880120f29c4007e0455e800f6075474004a15a7c80010121698000e0853e7300005c801e064f6000480801a2107891080e4058bb8040291520c00f0080050b113b9c8018037bd400a0080e97b0004a4801e080031d46e4088074080dfab006df080103c591000ae02ef74002c0806c9b00043483240ae38c003a08000253bfc40800c0803899001188801408045f7019b808010080078d00f060801a08028d900c89c802208000671bc6488054108e4000241049b8000c31d3a000020801d9905166480c017905c00462354700006140b2c005a01fef0012e0354a400880290ac01a60f548801480813919001578800202362c00365f0278006a0800e9b0102fc815808001b7020444841408019a317527c804002340c001e219510001a,
  0x8012cd074f108002080d8730006f480308ec44400547879b400a8080020b026a3480b208019ed03981081140800f312e76b88042052314003208016c3289f608004080156b0031f88026c74e3c00700800edb169e6c80a4084821100004480060807243007c288090111b0800540806ff500287080a00ddb5000e41597080534bbede0002603c0dc000a529e0000140e6f78000c830d40002e0d137c000e08002bd09f548800a07370400809c7e44014e08001bb024a0880445abd500058080be750010e0800814d3b0007809c2e000604b9520002426ccf800181451980022449fac0054080730d003fcc80980802e33000544832e041c70032cc8d868008e0808ba30002f4803c080130d28f044803e5b7f780012b07d64002808001bb00c744803e08199270004e88022326a9c003c7e73d40072,
  0x984243000014804025cdac00080800c0b022dd4800608000b308001c9033089002812f7380024080c205000cf080ae0800b2dc2bddc8042056fd0001a88fc84009a080205f14d07880740be96000ca08c1fa900006c800cc8108400140804a1d000cec801c0a3bcc0048adaf9c00902ca3cc01b208013ff00a58081ae1e6174029608014e7000b48802408007731a4050800adc008c003e080008902a6a080849dbab801da467d2c000408003a11d1e6480620917107000028801c0843ebf00036080360802e8500315c803008e224002a080003b9675c080a209b6ac00ce081689d003020801e080011b0800287058805002a080116301a6f0803c0806b27016cb880a80816b170005c8800c080529d004d90801c08000610800095073cf9000c080e447006f6080a80800269029c7080c810000d316544082f208002d701256481e60e5470019208004fd01a814803e03f0b00010080314b0564f0800808481f90000408028,
  0xaa3ca800480807ed3000de8801c0802291002700800c0853947000258804410bce00022116c7c000c0800cbb002d84801808004550eb734802a08000a7065b808036096084001a081507f0006e0801e08140fb00058c802a0800277008a10830468ab5802120778f4024a08005e7008bb0806808001a508003d100a6c100f60806863000974801208000e5010b50800a0800371079f8c803e080836f001360809a036b7c00c208050fb032d88808e0264e400c008006fb3b1b64801402e9c4000a08000c720f8b0801408033cb000838801c3176d001b208005ab04165c806a96e6280026080051502c914804c0819f43000a7480180821deb00114c824e038c7803fc088771b0000d08010080082301b2708056080b309001b4480280800ad92f439c807208293a500033080360805551007a64806814612c0016080259702dd08800608000a3019b548014d14b9c003c08002230169f480ea28bc5800f40800425017580803e,
  0x80003b0edb7c8048080176300c2c48014080269b01a66c807608adcd1000018805408001df0084008074080c2b30019d8800a0801567001a1c800c0bdccc0072110658001a17f87c005e080238f000a68801811ee18003e104924000cccaf5401000801d9f003d5c809208115f10002f0815a08011390a3c8c8078080163900738c822a08278b30003c882ee0800b29003914802e06090000020318c4008e3d2720004e0237fc00840801ad718fdec801808049df002874806009a5cc0006030fc0002007ed00001e01cb3401f208004ff1668e0802208021950299ac80600800427317874803c080008301dd6c810e01d9e8000e0800493004544808a0eec58006a3674c4005c08004eb07c27c800a0800ae50109c880140806493000550805e0800b7b19be7c80780534fc004a7eb4b002d431a65802f40802a6d0118808020080328d055dc08090080028704cbe082ac,
  0x42d2c000ba0800b47224d24817a080003b081828805c08006bb0583a08042080235300517c80520939c9f00001880c832af6800b408001b148e600806402ed2800085c6a9800f00810051000c588058cc7a88000c08001c9080037103e58100960231cc002006263c00a608007cf0031c880028b3bac001808007e105ed0c8006da7e3800167a393400027830f804c20269ec01b008001fd1bcc5c80224a91f000c220f434002802d684003e0803275013b208030054e80000a02c1fc001a0b4d02f000008805e13586400063b78700038080092f004a00801c0801e13005fe880120816b1f00021c803212cdc0005e080170f0b9bd4805aa2f93000ba08018e500099c80e02105240210081e1ed000274813c052aac02c62f309800f60800cb556f86c81bc2127640018080514700469c8016080ace70003a880300800259140b988006,
  0x99ea00006080119b0052a480561fc5b800100800017180858800c08a9801000030801e01bb4c006208004cd0ad39080460810b5b0001a4802018691c006a06339000240913080044bab740001c0800a99005c58801808008050101e88060080062b0129a8800c08086d100048080840907c8002607fdec001c080004730e184801e75e838001868cb98006c0344700060081d5a9000330803608009256d07348012080136903642080f201c93c00240499f40432081857b000310815c01f7980012080546b00d934800a466aa00078353970005a648d440002080003509008880280746580036c875ac00120fb4d80048080086908f808805002a71800a008105e30004f880fe080062b0870f481320a3ce7f0000088022075a2c00b6081342d00048880220800be90260f4801a08075eb01856081720810f0300218481fe228a800120,
  0xda0894003a0800751034680801e049614001e080160900154880383ea93804e4083ae6b0004b0801e080833f0004ec805a080035b87b9a0800c09d6d7700001880505dd138001e08059ed00403c81360801127000d8080c00800a3900930080e0080045d06a34081960800c41014f04802608001677aa1a880340801bd102aa2080f808ec4c50000108012c3242c001608033670022208026080bf710037b4805405bba4005a5d82b80004020c700050020950001809782000100818049000a8080180800c0b0df710800608046c70425dc80480396fc004e3e4498017c08007c300e0e082760823d9b000364802208028750109b0821805c3c004800800067888c40800c0843573000098800c080012501cab080400800773002010800c080065bbc5098803c08070c3001680802a08009a3013a64802403a38c002a080683b0006908002080003b08000f10468bd002808003d70088d480980802f5701e50c8028086b7a300015c804e,
  0x698a800360812c470012148016080092b0050a08048188310002606890c007807dcbc06c006440c0010436d4c005a0800257256a40801adbf6640066080107b00eb40801c3d5c48004408007eb278000802803b6d0003c08006fd0030188038080a27d00053880040801b9d0009c0807e0ab977700000c80060800119033a688036080133700dadc803c11ba64000e0804c550050088016199f74000205529800700809a7f000c7880960800c2f002b448024084f35700003c80780808893005e7481d6447b6802c80800083125268801a080cfb3000c1480100801391000ef480180801d090b838c801e08072ef00bfe880ba096afff00000c8012080013908001910170110092080cb09003ecc802e08009431517d080927e771401a85873dc0008081075d000274809408051250010a4801e0800c9d6bbea880200823b85000788802a0819cb500022c80302175c400423735b000e85feb000086,
  0x408d74000608007eb04120881262d552c007208ccb8000602f22c007208e75800660801d8901be7c8134558d0c000a09174e5000030803208020ef000d94807e08082150059908006082ea1500044c801608035b70022088060086566f000138803e0800c110012d480220801da70ac038801ac91a44003c39be6c0018080e0f3004264800608002697d96f0807c031e7800541a877000060c159c001408001cd00f304802808007b500dcd480900b24f4004208004630040f8801a0800d4f00a1a481da080035f00ac40808201d97c032005910400c408004b100515482d809850400720802e39053c20803a084574900003c80300806a2b009c3c803c080486d022194804208000c73d85708036080088300509480240956a01000024805008008ad3659b48076080073703ba90801a055bbc00eab9ea1800dc0800b5d2b5c308026ba61fc00a2180001d6c2f8080700800f6b0017a08014,
  0x80d4f900406080309ede8000340805623004308802a0ebfd400e6262498001208000d3011d14801ca73e8c001a084abab0003b8801c046a10001e24cf9c00123353100044080624b01d96880840800277025e4080b2da64cc0018080c917000534806c73b48c001208018130b47508018958c80001208006a1c149f48044080bc1d000d0480e20800abd2a8a3080da08018ad00092c84e40804c0d00048c80a403c65c02980fbed40024158f340066057738000e64b0d4001e0805563001010801cd10bf8005a08026b3002034805023d4040024080013d080021d0f491d0006080022d0e359080a80800f59009c80804670c11c0008082e20500008c803008255ef000b2480960399880028801ac80006080f79d003c9c80240802e93005d848002731570058801a960005e03108c00300801945072ccc802a08005b32923b0800ca1b308005a,
  0x8f0d8100002880160801615004914806c04653c006e1c6da80028080052fa0bc48800c080c14900015080660a8474000e045d1800240801a2d001e808024080813b0012e880b4080013308003fb015951004e04fb0400840804ccd03a64c82aa3adc2802dc390ea000da08003733cb11480520800d3f18022880081e3088001602fcac019e0800a490d8c30807808011a103e2e08038088e18f00007080285ee72000620800f0701091c80280775bc001e06f210004e01a61c004a080f42100056080127047dc002838aa8c000208000530c0218806003ced8001e08034130179e4809608020e7003980808e080310900f3b4854e09530800de080067f01058c803c08000ad08003a9049e050030081893d001f7c801808009ad0482fc801c0800107591abc806e644110001e08002dd024ea4800a2341e000203b7560000a08082c7000234803608000ad068be0809c959c580164,
  0x801c3d01d25480180265dc000608046c90025d080760800161051b34800e080163300e28880940800c310047408020b873800016080033d027b1c8006080dcd300025881861a0694001833cedc00140802ce1099184801c080452b01b87c802a080f00100019880261004d402e6080006108003f504aac10270056a600098080103f02b93080521ea404002a0803c0100766881ac08000890800095033ee100be08001fd0214748006080a4d50002e880140809c2f000d108040080991f00057080d808001513a620080900800b7b10c6e0804408001eb0132688048d43d68003001c868001208007450a9184800c150b4400303223540078080065302497c81ea0973980114080071f08007550038a100a80422d0024e05b6cc00a20812445001c908006bad8bc00161fc21800d209bbcbf00000c80080804b5900094c808493b824001c6c7f8c014a08006fd00555080bc080083f018f98802a0800b5100922c8096,
  0x8000c1061190800608042730240ac800408003012240f4800220ebf80030082347f001138800a08000a308002d7089f4d003e08030370004d88030080a603000728844402f9e001980800cb30411b080fc080003d080006741499900040ad6d0005a02f46c001408011ef000c7c813e03db2800820268ec018c082ede900006c80360800be10041d08084080d8ad0002b8802408005f327c180802c01bc68009408001c11d4900802a025ac4004a0814e87000ef8800c0801639000a00802a08142b10033448016178f80003206a604007c8dfd14002c080305b09b47c802a1b1fd800248923d000640801727023e3882e264e05400149532e400521a5d880018032f880210080006107fbd880f20800bf503b00c800416fe3c004a080976f0002988264080729500214082760800e571f03348006080a243009f8880a8080254f0680c880040882bb9000030801408e358003a08002cf1d42648014,
  0x812c2f000ab08090082d6830001b08032080e663000134803c06b20c001806d1840048080146b0f88e4801c0836aaf00060c8132a38198027208005b302bf94816c0800dd54b49a4800e0800bb904b800804e0d6d6c003a08008bd02efb0804213a0ac003808005290158ec809023e06c006c434ddc010e08134510002c881c808813bf000038800c28ec40005208a50a700009c80560801d3f00b510804001b87000123127d4006208003a114ecd8804008c8080080200dc8000458da00005a0a72cff00000c80240804d83000564801211aae000f228283c00700d1b2c017a6bcad801f20805efd0002dc80980800971008674806619fa38000602d994000a0800c73992fb8809808024dd000c088316020a6c004a08561e500015880ee38c67c002a080193302c8988042080289709225c8036084ed55000198806c08020ed0098408014097c180024,
  0x6415400969eda40029202e44c023a0838a7100004880020fc9f400721feec0007809370a100001080424d8a14000408002a1038f1c80120802ccb0436e0800c0a7d4800aa4badb4006408016131efabc80780996feb00000c81f2211428001458e290001e0804cf301e16c8006080175d003f688036080283f003b3c801c0804a7d011904802c080195b051c7c80600969bdd000014803c315e8400220f1ad0015006f09005725d7ae400bebcba700030080004308000df9ca9b100600800bb700e4908014044b28002e6d13c40012080321d000798809204927c002a08db30006c081889f000418800424549000e608dffdf00007c806070d644000a080363b078510807808023e3000d80800245e854006cde1d7400b80800bdd2fa62481a44c66bc000c08040eb00987c808c60e164002405e13c001623d4c8000c,
  0x1aade8000a080326f0006fc802c0808dd9009514805e0802e190008d0810205fc9401f20ec988003c048ed0005608369d10000ec80180262f400ca118e60002656497c002808010850053dc800c080033bbcd5f4800830a24c00a208181b10004d88054080028d90e8708072080e45300040c80fc08010b101b3dc80720804b310023b080ea0806c2b00a8048078c9b5b400d208080210040588024122800000a09d544700000c804e080184d0c8c70806c1be0b8005abe17fc015e080024b080027702c3f900c00800f17001448805807cb7800c80807597004178811a08002cf2da1ec815c0800f5b1cbb148082080e6c5000348801208013870d1d5480d80ae6cc00ea0808b13001350806008b079100003080ae080045d00b40c817408525430000b480f00db4d4000808014e313f3b4804806d2f4000c080be8b00889c8010081d8eb000dbc80a43f27dc002401a6fc00cc0800f0b010f948030,
  0x272c400184f24bc000e0818daf0009a0802a0805d1301436c816c080003508000df0cd585003e08038990018388004084af95000030805408005b37a4408801808005fb050f58800608000bf04ca9480320a0e7510000088046084c0970001bc80d808170bf000114803cc7b594001a080017b0d430081ce08070ed000214807608563d5000078801408397e1000050835a080fd6f0025cc814e14430001f4080178d18bb88816e500df4001e18aa00000408001154a5f68803e0800a63001894800a84ac68007408000f110fb80801c0533580084080001d388ec080180969f0003808002e3622fa0806408005e702ce98800c0801f7500bc4080080800abd073e1080902cb5d001000808bf70096f080ae1543bc003c080079f0d434c8012157ff8002608fb67d000014801c080c04003202e730004c081244f000828804e080031d35795480564b2c3002f208025130099b4810406370c0048080015d03c814801e,
  0x31284001a08096a7004958802e080055d019e248032c347180046412314004e4fe5a0000e05b724009c1415740006080e8eb00100080226d5bac0032080030508007db0071c900240800d4f001690803c08017bf006488807e0800577005bcc823e228a200600080006b08000a3077e21001802ac30001894fa4000380804c4b00f250800602312c001e08000c101ffb8800a0892a1900003c801e292368000c086823900006080f6080003b0915e48042041250001a080013908003f503299d002a08048590005d8802408011630c9ca080360a1d7c0024081558300196c800619e22000f608017b300986c800a08002773feee0804403f08800220800581010e6c808008900170000648124536a6c055a08009a90029a8820a08070790048a4801c0803469000e34800c08616490001148026080170f012b08806c08045110054b080a0084990001221e5a4001439e36c000408001c911bf2c8048,
  0x800fef2a963080aa7b463400a0acc95c000e08002770800355007b8100300529a0000c3e69c800045a6c000042080b4dd000e0480380800b9300148c826208067bd001338813e14b34400de42f9f000964a8a1c00440626fc043001d84400840800d8b001b84801408003a908004a300401d0006084892f0000408042080305500971c8024080038b6755fc8022090b700038200000b4a4ac0c01608022ed092db480500800bc31adee48006080082303048880ba0805855002a7c803639b0a8002208009050d57a4801e08457f300040880320810fa3000a24802e080434f006a0880b008008dd00402880064139e40066080062b00ff1080840809da9000478805e080015d0da40c844408017c90068c481ce0867f370001c88020cc8d880024080004372dc60806c8f0c38004008001bb080022300c889001a0802c5700c734801e13dd9800e8080c2800480800d8d0f9e8880446fbd5000280664e00012,
  0x49210006608000c505c65c80b2080026510fc8080327bab5c0004080396b01482c80480a14b0100000c801808002b303a1ac807208008db00e7f08078080006b02b080816401df1801c6083187f0003cc8050110aec001208043ed004e9880967bac6400400d71b4010a080016108002950242990144080841100fe2080940801bd10065e8817a024234004a085690000a300864002c0802a6d01183480e8083299900012c803c030f0c003c08c94c0050080254b0009c4802208026350876608038684bb0008214e3bc03e6087ebb900002081f008174fb0000c08168045d50002c62bd380018048628004e0801acf09bf3c805a080005903347880122110dc004cbf472c001408003fb0093a4805a08014b7011c00805ea6305c0014082b24700007c804612d47000420800cf7013cd4803208012af0ca688800a0802db502a3cc803803fd5400a00804f250069b4805a,
  0x800ae500621c80c06ba27c00c608003df11e8f080240801afb0191e8860e4fc59400464c5660000c153d08002a05c58c001a048100002845d890002c0c80d80010069f18009621921c004a89084800a819a168003a1e47ac001a0803daf0081808042080a4d10034e4803038cb840004080017f08001cd11ff4d000c080011b1dff348018080010d00f714801a08004d51c1cc8804e0ae0ac002891d3dc00e6080013920536080240899c530000b8800608ea50f00002c801c0800eed0020dc803c08009e302283c802a08253f300049881023b52e4029603e2b8001c0800f9521042080f808005d1002d50804008010c100ce10821201a204000445816c00d440dc74022008d2abb00006c8018088f1910000e480022f2358006606ef2c0184080093500d6ec800e08e1cc700003880422a7dbc000a06ac2002d2087abaf00016c8006,
  0x80ce470055848040593ab4009c02427c003808002930884d4801c3ff66c00066280f800fc0e3df0051e0800409034e0480d003cabc01ec029bbc003e0914ebf00002080340586c800500f5068000601fd740040080a2890004a4800e0806409006e908022c0140400380a64ec001e08001cd4c3000800c01f10800a20802fab00076480280a428c002a0800db7026a0080080800b9309bd108016080d99100015c8030086cc9500002480aa082c041000790805808001c99c0ea0828e75da4c03d40800347012fec818606a6f0001c0800dff0644588014081e84b0001d0803a0ec9dc006209c480300000880225ad794005a026d0000260828a110006a48004080011503704480620810499002c18806401f3e000020801b7f0394ac8046080ef1b000150800e080aa6b003d248018329da4005a080610f00335080460801a350402e4807e08bab110000188036,
  0x80058f1170b08244258f78041408000f103846080263cae04004808079390064cc801e0801ca30ce288801c0307b00012080060708c24480021b56380024080518f0035608034080010f1532b8800808000652191b8800c082f2df0007d0801608004bd24300c80020800e870085a080100800b6f0120c08020080040902e700804608069b30120b4808c08002bd40d414802a080978003622d05c00782a5f14000608c4639000020801212142c007022f8cc00ea080018d0179e8814c080390024c09e4b805320800f4d2dd074803808005e70375ec802208040b1001080801e1fe7140074080fbb100079c80100886bc001e375f00002a54318c006235b588001261e2a4003608004fd064a48805804f3f8003c082e66f0002d08122081abc300125c8054080a001004c4c804e080011b01152880420a3b1400161d5c68000c0859e0002a0800c5f025dac802c,
  0x801fb500266480140fd3640034080033d01f554800c0d02cc0042240408012c1cc9e0023c080087102e478803c0800c9101b8f0801e08002a10139ac80540e51cc003008818ed00002c8076080005908001bb1f0e010018080f2f9001b90801a0ba34c004e0803bb906b5008016080003d08001a3057abd002005fb4c00de080056501cbf8802e344cac01f20807a69000c7884980800c0b00f4c88006080465d0357b48032080013d055a78800c08028f700ede08024b67de8002e08141b9001344801e1000011080010d346801004408000970840c880420666dc00cc080052901ed64803405c484004a630760000c084ba3f0002a88016080032b04064480440800175080036d019d8500282b848c004a0528b00018080bb1f000e808028611190007a347aec0084c2523400e256bf5000ea08000bf04b87c803e0802af10309a0800602bcb4015612a238003008002e3080063d006ec9000a08163c70005648032,
  0x80014b020ef4801c0800d8b515154802009949fb0000148012021f0800184e0998003401bf0000260818233002114800610c9d8000a0800d5586f9dc8098098fd330000148066357908004201fbdc003c0800c770a924c80a28b98b800220287c402220800f6714cdf08032460a8c003a0810bbf00046880d4080013701117080642599c800504251f800720800c6d00f784814408027ef008b54821c080594d0002fc811e367128003808005ad05c0a8803608016cf01a4c4800a080560f003558807802002800180809ef9003bb8802a03af5c003e01aaf801861e07ac002a945a18005a080142127d13c80240800265049c64800a11992800300800a9f0074e880de08175e100245482ee08018850012c082c025f0400060080003b0a98808054730e08001c0800101031b60800c080074f06bb68800e080ecdd00043480400d791c00060883555000060801e,
  0xa252c007e44dcd0005ea06a34004208fd30003258e91c01fc0800257077fac836e6cb768005e501dbc004e080010738ce208056080073724988c801e080015b340b68801008070ed004fc8807839520800321cf40c00060804e0b00548880640800bcf0040b0806802bbe0011e080023323661c800e08035b700897880040800b9b0e01c080060ac6ec00380806e29000ba480840896bc00522a01080006080048b43b2dc8048731dfc001408000e9080035b08dee50066080c917001d18804cb3961001e00807991000e1081260800f4f2bcecc806823061400720801069008770805a0887140012080033d021f9880840802aeb003b50803c029998003408129c700063080860809d6100028483400800c5b1afd2481ac0910d8b00001c800c0800e5d00391c803c08026270067ac80347f7334001e0801e9505488880e408002dd080044f013bf1004814d18000083040d0001e,
  0x8004430073fc808e08180530002588008063de8001e219df40004080166d000c3c8038080490300a19c8006080f7ff001028802e08000c502987480121548a8001e080041ba2a94480e0bdcd04004e0d28c000a8080006d080017b485ed10048a8eda0001808803510000b080b802d9c0021208041150004048214416acc00d4080146f0653148226d6f8000078080541101c1d0800c0800e3517eb1880501563e8005a048644000608037a3003728800a10ae8c00c608004bd4fe348800e080085905e75c803c07a444001c08023a7000654802014f5e4005814006400140800eb912111480ca08001b102f880809e0803c1f002d148090352e140054080129700317c81d22c6808009c01e96000020800fb500572c80589d470c002c0568840024080033b062d048030,
]

theorem S0 : RSFrame.seg 52999728000000 52999728998246 0x410400000110500114000114100000414411055410104555454454511554515415155554555555555515555555554555554551555555555555555555555455115551555554555515555445551514555555554555455455554555555515555555555555555554554555555555555555555555555554555555555555555555515555514555555555515555555555555555555514551555555555555555455555555555555555515555555555555555555515555545515555554555555555555515555555555555555555555555555555555555555555554555554555555554555555555555555555555555555555555555515555555555555555555555555555554555555555555555555555555555555455555555555555555555515555555555555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555515555555555555555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999727991808 0x0 D0 7639 = true := by decide +kernel

theorem F : RSFrame.finOK 52999728000000 52999729000000 52999728998246 0x410400000110500114000114100000414411055410104555454454511554515415155554555555555515555555554555554551555555555555555555555455115551555554555515555445551514555555554555455455554555555515555555555555555554554555555555555555555555555554555555555555555555515555514555555555515555555555555555555514551555555555555555455555555555555555515555555555555555555515555545515555554555555555555515555555555555555555555555555555555555555555554555554555555554555555555555555555555555555555555555515555555555555555555555555555554555555555555555555555555555555455555555555555555555515555555555555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555515555555555555555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999728 * 1000000 ≤ n → n < 52999729 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999728000000 52999727991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999728 <= b) (hhi : b < 52999729) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999728 52999729 RSData.cov b hb hlo hhi
