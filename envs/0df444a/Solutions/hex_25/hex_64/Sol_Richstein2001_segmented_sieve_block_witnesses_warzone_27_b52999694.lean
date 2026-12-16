-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999694
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:38:49.686282+00:00
-- url     : https://prove2.me/submissions/c6dd72d5-b0e9-495a-98aa-7097e37eed6f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999694. Every even n in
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
  0x8eb0c007239c6c00036080011900d7ac800608006d9008b988452080064d00404c82d43d160400240819063001be48048180001d0981548032080144d132740803c724bc8002a0823bf70000c4808a05b4e0000cc9cf880010378a980066082d84500009c808c02da0400c618ab2800406b9328005408ec9dd00003080020802ba900422c802805d6240048083b8c005679dc00002e29e524000608049ab000e8880140800125151a30801602a2940020084125700014c80180800ffb03764c80360b1a7a7000008800a08a489f0000e4805c08051170011d4802208057d30003d8800e08e7da3000034802a08006c50026d880547494400036317eac00160803853058f38801a06a34c001c086f77b000174801e0801a51002700802a084917d000294805a084586f0000788050083295700011880488cb118000a08001f70800295016735008a0800257c28da080aa080470500100495aa,
  0x800e3501ed9080ee0800b6f0159fc801a08079cf000d60807c40ab380188080ea710006c88046081db0700024c8030080010d016a7c8006080056504ad60800cd506d80012080031306c03c80a408116a1000734804e0835d7f000280802808000e908001b70170710066dd94fc02120827fe30004c08102033af402520bf5e800181a72d800160802bcd0a7bd48036080032b64a8b0804208007c90025bc806608009a3004f808092081be17001ab48390155f2c0004080637d01e57c801226d7b0002094b6b000100e1870002c5dbae800dc08000830dc860803c08004e102b6f880060800c951536b4808a62e548000c08012290026708018080080f00c3c0807208007cd003384800e27034000a021bb8000120bc4e4005a0a63380044080038f8486608028080269b029850803e23bf7c0048080254f056594803c0ad63c0058080031d11b1c480180800dbd00624c801807f23c000c,
  0x800b8d063af8804a0817b5d0000c4800618dd98007831a4b8000608022e50006a480160803e6500abf0801a0831ff900005c801608014711058108050347290002a088263d000124803a08008a5011b98804408130af0001008018080358f009f508030080ab890077b08034080004708000f104d6590098159d78001c7249e000120800d012bfb24804812aa4c00440802cad000bcc82aa184ad0005c083805d00006880e40800277805630803009c95000d00911d0002c184f2800c016094800d80800db706d0d8821c08000ef0ee25080700805c29000ab0808418f82800b40800355965b8080080530f0002e0800c61004e6c8108be95b4000c0802519000c54801e04d790002c9e93d8000a0800c412a8b5c80065fe4280044371dd0004c08013af005b08803608007ed003bf4804884fb1c000e095f0000421403440010a4e2b402000801d3f0028048156,
  0x80269f003b708026b64a54001606de180006080098545b55c800608002bd7d4f00802c08039e50060e880368459fc0010080be7f0014ac802a08016d90cc0d8803c0800683015270803009e0100042ae7f140026022960005211f4b4001208016f90344e88030080085100dae8801e0362f4001e08000ef04b78080840800de71ac418801210ebf4002008104bd0006748156029d080634080038f022e00801e05d3fc006e0801877000d8880580280c8002a080023b0104948008080017b080061700f2bd00820801acf005550802008026d5021cd0803a080792b004efc800c061194025a01ead000180802897000b60800a08006f1029574802c31e074001c0800827a6a16c8002094a065000038800a879684007a727df00060032870004e0804c1b0005e480a067ee94000e08003f101455883460801ff3069f3c8018079e6c003c0813d0b001b5483c6080486b0022388270,
  0x8a9f180006081c05d000294800e082df130001a0815008013f9145780835e08015cd000b6480426045c001082623b000740811221002408807c08000613767d0806008006791535d0800c082fb810007f880a208016e103e6f48014080178d0032448016100000d7fd2e08018080986f003990802c89922800600565480016029d2400e60800bc30a8160802a140a4c001c08000ad6c72e48062379df000640659e8000208002b3008d0483f6080098903e528857608007cf43dc9c8042087521b000058800405e4a0001408041f9002c788016b756f40012086f1630000a880060830257000174807a8cd9f8002a0803cd100041c800c16118c00100808dcb0029f480180f4f44001238194800480807bf1000588801807114800021fac5c002a01dc5000ac6ab8e8003066d5a800248240d000360a99740014080bf4002a0d0538001c,
  0x80004f3e2b60801a3a220c002e08000c7108e7080180803749000f60803c08034e100481880420805c2f000744800808008e90528bc807e0ae2f9b000008804e0815607002824801c08000b3033c84808c0aee5c002208090e9000198803c0821c31000b1080260910e401380803dbb0004cc81ae08027af0cc978806e6f33340046080059f013b9080268e435c00d011ced4002a08003e52b1bb080bc02ea68000c6501e000482ea990001002e3b0006602cdb400060800a630216a88002080025901ab9480220be71003ba069eac01d6099571b00001080160800dd503a58480bc08009f5014be480cc0800a7f003d24805a082dd0d000200800caf88980022081045300051c8032080c9af002cc08016080526100030c80a2179070002a04838400260ba8f000fccd2ad8001c08000f168670080b00b2fa0011a090d891000014805250c59800a28cff04001e,
  0x10000f11072e081980829a07000150806c08e0f80002080227f000f74804e08005d5004d0880ae05df04003c03fe5c001808003d11a48ec802aac2a6000220745d40054470ea400180803d7b00059480440812667004664800c080166900b954803001bddc007c080013d08001c117b945000e01a0f00004081f4cb0003d880c02e73e800a401d360045c09438801000a89a80068094498001ea9078c004e0d6a00001e05e2dc001e059ff8001008012b3001c088078080201d004008800c081e4f90005a0800808027b90324d08010082846300027080080873f390000e0806608007d301f27c800a080008309e7c0805a0801da5172b2480060803f0d029b80810e7e606c020a581c7001aa0806fe3001a4c812c02a45c001a0f0c70001e12ea0400305c5424004e0ef8a8002808004cd00afc880200fa858004205489c0442,
  0x11c57400540801bd1019a7c8230080457f00151c80dc114c9c00060fa4880012080025700fe34802408004b100510c801a080076d4aa3f8801e0801a170352648012258ae80018080047f0038388006080438b0082348106066a800116085cf290001dc8228080051112cf14828208008db00520082a626a5fc0016021b58000608002332e4c04801e2f7e400002080026502b71481080bc0f01000004804008000d308003f101995d003c4950240018082543500087c806cc910bc00180801e2f07050c808a129588006c09d8f0000e08025f9001214800a0802e3903096080360374f400a4080026902f1a48046a6b720001267c35c001e5c01c0000e8eeb0c007808045610003c4801e0807fed012d28802279233c005447d924008a0801ec70017e880960806d270075e4810e081eadb0000f0821216777c001208401a700035880a69d83cc01400800be900874c829e,
  0x80037103a6e0807e080007106f7d481ec02b92c04260f5040012c3604c80038648bd8001e0809cbb0086ec80a0088914003e0807b9b000200801c0ea58800209f99e800060ec5e40028080107b001adc801416564c0082080006b080010f8f6401002008007f70067c0808a9b1ea4002a0800209025058808e0fdb6c001e082c30b00030080300803d03005820803c0802c3502cf88809808004430037588070080022d0222a8806e08150e300056c825205add8043c08004cd078f60825a0432340022080078b026208801e08000e9712f44800e518ad000160800061089124804407fbdc007608218ed0002d0803605b9bc001203ea6000020805afb0024c4805ec78ea0000ead946400460a4dd8000c02a7e0001808006b902dab08020080109145a1f080ea9c94ac009c08001014a4e44805276ef00000619e24c00ba080309501c08080f6,
  0x803bad040b28802a080467900ba14805a53b1300010080b131000150805008057e5000490804819a5a000302a8a800010080578900192080860921ac005e100004f59c4a880120806dcd0053ac804408000a70207d480640801edd18687c80c805086400460a1b68018815c3680036080206300859c803a0209e800020809527004f3c80040809017002214807a0801d750d5a4880bed4153400bc08038350087ec816808000fb09f0bc84b402a5040012235758000c080ed5b004530806e0801c3300092c805812b0c4000c080232f08060480320811a91002248800c0823b8d000fb0801e080353300c0a4803a08004a90066608014d2036800522102c4004e0802ba30027a8801a0d359401aa0800dc70015d08012080bd6b00098c80820806d310014b8804e0814b4b00030c801403ffac000408002f901c3d480183928a400180800c0700c57c8006080008b080009501f891006e01e25c006a,
  0x1c1ff4036c08001c101233c8008080fa0700482c80427fa8d0002a0b417c00180f23d40006081a8f7001220803608006a30914548060998fcc00cc08489a100005c80760800fbb02bcb080020802afb0007fc80100801a3f00300c80320800dd50b25e882b0cedb5802dc081539b002fd0800c08fec800027714840060082665900008c8072080320900b5d080280805d67000540803001e660000808039bf02e9f0805408012410212088028080023b05b5d8801a09f07c9000014806608dc679000038801e08000a305434c800c088059100001c801e0802209001bb880420988057000014801e0800ab59b29b8800408000670490808030080d9b500012080c6080b38700567c806e64f708003c0350c002dcc6c248001c0833bb30000f0802608037490590d4803608ea67700006880308d303800e820c2f805e20825bfd00006c802a08006232b395080120218dc00540800cfb46ebf4802408024fb004a1c8002,
  0x997ac004008001f31e420c801e0801fa5017490802a080276d0017c4801e08cad1500006080a814c8b00002063464008a2c35b800481358d8000408030fd04eae0801e1727f400720a1700000c0cf5880062080d51f000f7c8058080069d004b3c808c0800e090117c4804e08076f10005c0800a0736140024080291103ebbc80720800139407580801a0800e2f1cd83c80881c7d84056608009a92423f08046020d6c00840861a8900018c800e08009e30046408004a88ad8006c08170bd0010e0800208003770043b4805a08071150159988028db3e28006e086c5c005266f798005408005570972f080b4025e78010e09ee74007ab23928002802f148002612c22c006a151d88001a08019db01e9c4804808017c9013f0c80121d97a0002a081ca7b00029c800c1740d4003a1ecf00004447aec8003c08000710a780080b2,
  0x80350900774c804408018a7020edc801808002d701199c80a0466e6c00323374f0004e0ddc5c00348ca42c002008478cf0002a4805e08001c9020910800e080083f0071a4808a0286400046472aac0180061f2c000608128e1001ba880180808d0d000318800e01c1b40090080469d0006348214794ff4021680b66802fa080d6ed0043bc80c6080049d003df8803e085765900006480a81414fc001e1412e0001008000b30a83c0804e0807baf0007748002080ae490031a0801008000f1080056501d8810020046cc0000603142c000648336800900ae98800040810033000300805c0801a031b1348801e08000df029524804208008c300cd2880644383c00122080006d30041c8130080b4c10009cc80267be9b000661c94b4000a085a64100009080c80249e0014abdac2403fc0860fa700010c807201b910005e080125302076c8038987f8c012c,
  0x8001370bf99080100804cf1014af08036080057713aa6c80261de978004602973c0096031c8000129d146c001411c54c004608004930433c8805c08004a3009d7082460d56dc0310082cc8d00014481e2937d80024c850448009a19e6e4004808006550fb76c80809af8d4000a215a9000560817d2b000844804808030670033f4800a1ba440002c61ebc8001061456800302db2080024080044300666080063880ec00300804b3b0009fc802c6379040028086ac1900020480140800337012b44804e0815ddf001978803a01dacc003e087c080096080c893000ab482e8088b3f7000044856a0f2a5800780800829d6a768803c6230e0007c0808a4f004638803c08409000180800209037200801e1d691c00720233a000140300b8001c0804e4f013380801e06e604000e08024fb0046888028d441680006,
  0x2fc8fc00340800737011364803608001f30c2f2880500a77a990000088024080023902bfc08022080187d06aa34802c0807e9d0010ac80a02ad5e403ec0801cf9000a9c80a62e7f4001d608011ef000d4c80222df09001f208008cb033b948096c72cc000320800a63002bac80160801e2f00b4308014054748000a0dd5140012833b50007859eb60010208043070138548024087ef83000024800e5271880006048d24002408040f90206d480780286cc007002d9fc0002a88110005448d67800ae08018710187b482c207e258022a083b4b900004483be0800067080007f0897d9000808007510acc4880220807b35000e34800c0207b40102080caed0028388056d84d14001e1e06a0000408014330bf9b880628dc91c004e8d6398004608026cb00f2ac80320628a8000411b440001a0802ccb01a4c48010080253d004ddc802408000ef0229d4804a,
  0x804bd9003160803408003fba21d588048080296504cfc8810e0802fed0009cc815298aba80034027f000032029c14002e08000292817c083d40f11a8020868ab28000c08004b1005fd0805a08010f1001c14801a214b5800b4080101f0066e08004020538003c83556000200801bd700c160804c08002e30bd768800c0228f0006202ed7400a22940e80006081479100019c801008020ff000cfc800e08000bf08005a7012da100166777e4033608002dd00b148805c080546d003f50802803a2c0013410e3c80016080605301439480080c57679000004808a080dde9006248807204859c000a0800511c236d08014054338003016914800d0080004927f76880c8080062f19688881f60800313008dfc80ba080f8270022f881dc0801a8700be408046086be61000024802608004c11e6028800c6e7070001e08015670052f4801008004cf00da34803e60bbd800780806fe30009688006,
  0x800dfd08e260822e08079f700f33c82dc08062a5000bf4800edc15f000240800641005438805e080055100e5a48086080253d02b060808e24c96c00c248c5c0011e080c763000d5c8126080089b07e6488062084db5d00004480060849ab70003f88010381e8800800835555000328805808016cf0047b880203b3488000c08013ed03c2c0804008003e5686340804201ea2c001a137a680022080096b01ec9c801a08008713ca370800c082800d00008880c0028f1800d6080421f00093c80fe298d9000ee080008b080010712ea6d04ce0802b8d0143e8815c080010701d5e080020811eed00436c802808009d9005d8480684df29400820801369001a28806c08005171ecf608012c737c40008080050300fbd480cc080793f00afac800c0802a73099ab4807608001fd79809080080802c17061940804e969a6c0064397aac000e0800053080006103c741007e0801d3f0027f480064d43c8002e125afc006236cc8800fc,
  0x800b5702b9e88040067d580002b2db1c001cac7784000e08005150cc3b08286d84fec0338080a1e3001c54809606f5f803c008006f70140488034278220003008011d10d37408008080020b00acd080280800047080016f625f21009e03eaec000c0800c5f014bf4807003450c0006080045d6abae0803e08070190094fc801c09493590000248006080009708000bf03ac21003008017771ce180801e08005d521a164802a1c521000600800443191e50803c08000e3033e28802a080044501cdac80260800fe917b08880040ef490003808001a30208a08070082857f000540804808ec04700003080b043ba70007812c32000b2326244000e0804d1b002920808a0805a7701e1f48064080062307182c80ae0800ab500f2e880740ea4c0002231bffc000e08003550047608004080020b0070c8803075415800120827a6d00050480360800c11016ae8803c080390100213080563f5c2400220801edd0127808030,
  0x6e39b0001008002a5072c9080080800af10a94608036080059506d774801008069c5013be480140803b9b004b2c8016044700001408014450016a8802a03367c004808007ed00f94480040814d850007ec80060860eed00006080120271bc001402c714006a080119b0063c0802c0805d5b000c288078080015b1eb638803a0215ac00860806f1f0008a881c60804f2d019f7480f60f3180000807c2b0071e022374006e2bbbd8001c08105050002a080500801d870803808012127b04002808059f3001284805c08038ff00236c800c2e9fcc003a401418003c085f4d7000030803208029110274e4800a080189b018fa8800c08019cf0351c080364167540020080024b015c5c803c0800617014744801808010b12682bc803a3d2d0800381db798003608079690008a4800a08036050004c8803e080cd8100584c802e08000c101a8b080e0080102b005570800677c0cc008a0801cf3006d708024,
  0x203e04001e080003d16e7008078080013d08003cb0211d1001e08174c50024948012080009d08ea30809a24f0b40024085b43f0001a48054040c8c001e08003592648d080420320640008080543b014f5c802212aa8800088fa18801180804025037b18808a037b3c023601b8d804cc097f20016a022c0c001c052674000208097b70004f08004081be110002888042c242ac000808002ab5f8fcc801c081cc1b0001a4803e0801b25010c40801c05f11800302a5c58005401bd800056065624002e08012cd0045188086077474003c08024f7006ebc8016083f57d00007880120802c3500231c803e0821a630006b8806603478c0046080009733ef10802a0821bad000a7483da08000a70201e8850202fd0c002408000b30cb8d4805a2202d80020080005308000bf2d9bc90058080df690079f88038080013908006a3014a5900b4080dd9b00250080281a1c90002c08017b90052d88024,
  0x10faa0000608002b3008844801a0819edf0000e0808a08001e701432c8012080044301ca98803435b140001208002c56649148008685324008808001af00d8b4801a979e38001e698ffc006664f0c00684109f280022080033703264c804202ffd00030080759700189080324f225400420dfa68002218ae2400480785dc000e0814855000128804cd1826000aa55df84003a9745f8000c4f1dc00032080079d19468c8094081454500039c805008162a9001724806408016d9002d54803c08063b300440480a20269d0003003b9100098080157f002300807c080e4a90017b8801e080058102e5e480c8a2fdf401960800b7b37dd90811a080064d02193c82ea0801085001f7881265381fc000608001914f3510807808006411078c08100080358f0231c0808c1d50a8005e038afc002a0460c8002a040af4006252be8000a2,
  0x8007e101afd8801e375344007008289c00063491d00084033c1800600809bb1000228800c0800c7738a0908018080fa510004208078080031308006d30048f10320080083307997082220902bf90000148046080e0b7001c20809868a070000c04f9b8002e08001331f37f48098086a9f90001b480340801aff1ee76c808a0807e2f00b070801a090764006408004eb58aa9c80385582cc016c4a325c002a266ad8004408a5b000349b2a5800ae6e04fc000608021950140a080780649b0002c0e6c4800641116f00008082035d0004008012100017553a2b4800a0801de1000ac8808c08814e500005081ae0812c47000dd4800c0912cb700002480382e2e0c0064080a3e500a8248230199c9402f24113c0007e083f8dd0003b4802c0800a8501cfb48016080007f0e7fc08044291718002808005b309e11881040bc8a00034109bd8004208013c3049a34802a,
  0x80443f000408806269fe9c002a0fe26000820c315c004408003df01d77c804608083d700340880b60317bc00c008011fb00354481183fb76c0068080103d01a63c805a19f9a8001e2103bc00360801ad5010e4080162ab7fc0006be5bb80030153978002408004ff01182080380800aed0054b0802225176c001a080539502b31880dc08012b90012c080b4052ff8012e080103f00280c80100804273000b3481bc08002f50515348350c3d64c02023ce7c000780800f7f0018f080261247a400242fb33c001838c56c0006158c80001808006470431b0806c0529b8001e08003fb01807480120800283069e0880360459dc00be30b9d000120801e0b001be48044080749b00d2a480401f563c000c0303fc010a0801a6911c03881d4082b61b00079080480ceea0001e198f5c000a0800841064f5080180801ac91421a08044,
  0x8005fb00e154801a41de0800400814c800380809ef9001f18804808000bf012b78802e08004a913d2448054084fe0b00006c805c19a93c004611af90010a1d608c00281e3cb4001208097490005e8802c0c4550006a3c4a6401140abf6c0018082e77100069c80aa09704770000108016080031d0d956c8008085db4002208017e9008e508066284f6400180800083080010d02886d01580801dd7000ea480b2080041b60db008098080002b080002f5b9991000c0ea02800460800edb0c942c801404fd8c045c05c864006480f37c0008080078b256ccc811a082707d00014080220800eb1004cd480260838d0011408035e7012ec8808e0802065049c8c805a080353b045df880ae0804e8500a32c80260800bdd006010801209b74400160802a4f021e40808406f3a8001201d82c001e876468007a3b00e4003a1d0df001dc08011a103ebd883f604f964000a,
  0x41b8001040800bcf009de880e208006cd558d8c8290080131900281c80c408045bb003174806608001c90897c0806202e61c003003a5ec0036080b38700b650806408009a30102788038081dc41000328803c08072ef00440080100826047000ba0804408038cf003b7880302e2cc800040800115080018d019b3100e4080314b016ea88048335d78003c080020903b460837e6303fc04f2176340004eae0c6c003808000950800293033cf500060810e53001a48801210c61c00120801139016b20800a0802f83000f3c8048401e5c005c0b7d141000004801c900264001a03a89800181d3cf8008a0a47f4001e080585d000c088030cf9f9800040b8e30003808032cb0092c080061f889c001808059e300acfc804608001df125c588056030e5c00100809f2300047480260211a00006083143b0000948060080f67f00107c80780800be95a33a480c60800c2503a058824008057a90045588316,
  0x80038b2a15c080b408011d1002418800e08104e7000e8c804c0ea114008c0406b400820810ff700025886ec0800df300cd108060856ed0002408000fb0121a881207afbb800240801d3501922080ba2d1294003a78c4f8000c83166000a8671490005c08014e7000b0880302774a8001022fa58004208000a30b02ec801a07fee0001608000ef0800133012ded000c09b08a700000c802c08005cf01a4f4800a6882900042080efe1000114802412d20c0122080c6dd0006e082820dbd9c015c08000c50eb33483724a3b0001ba14a9e4005a0801459202e1880241000065221730803634a3ac00060ea768000e0802ec300a5bc801008003e5846bc480080b7fbc00160806d0f000d20800c0c8658000802267800e4080170f0065508006436cf4002e08004550da2c8802a035754003008005b3004a4c80800843a4008809cc540102,
  0x800581cb22d880129b754c0080033e8c00040ad604009201c68800300813ef1000ae8801008002c50099d8804211295c0036a045680062609f7c003a080fbc50000f080f20800de50019fc80a608004cd02b620807e16f914000610000b301a388804e08628c00020b2ef80018075b78000a0a5024000e445c5800a21b2fec0018080139f00236c80600808f5300071c801e0804423001c488004bff760000804313000c40800cb9001458803c172e3000420811221000444807e080020904be1080c00b79f004080800167025a4083e6a832b400126887b0000a049764000e0997d83000020801e1d2f1c006043261400040801b73002d9c800e96e900004c0bedb8001a080007f01d254802205f010003c080003bc0a728800659040c003e081ac990008b080121f430c001c222e34002a,
  0x80247d0289308004098c8110000188014054d40002404b63801fc1fd28000a203faec000e0808fb70002e080d20802b4f002c8c8034080028d0d52dc82100824ac02f4123eac0008049f3c00be08016cf00e280803208000d388a47c80060800053124ed080485ca080003c2f27680034080007f05a660800202c78c00580801b23002d5480086fb4a400b439f9f4001e91377802080802fed04486880720818c9d00138c805008011ab063014801c0aded4003e080438d0011b0805a0809cbf000c1480d208052430364588090047f38005e080025f01830c805a08001b7080022d0107b9004e08014710186b4822a85e9080046082e8cb00023480380e73ec0012080aa470003088054dd4dd001d207d724004a0400b805b203587c0016073368001e080025702b7ac800c084e59f000054801a46370000406a7b800018080195b0011708024,
  0x516e9800421d7634004c08006b97d067c802c080754d00027480600804bbb01246c8034080108700695480021bff38006c080230b0008308514080405d000be881d6076454004ccda2a400740800c7300388c8010080015108001cf11f7250002080013d080014b0f3789011a02a3ac0022080092b25c260800c050b680050ab074800280a7c8800320803a8705300c801608003df012828802408001df487980800e0fe974000c05608400c4080012508001b7069d5d00322670a00028082b9370000f080720800f3103eb44809275d4d802320800269080c4c85ca08000bf03e01080240802285000ac88036080032b039294801e046ce000247f7808003e0a440400160804789024030803602a4bc000ebb328800840800647003b2080420802d07001e1480c00803ee70028fc801e0800883001ee080120ab7840036080014b47a2b08012779d44004208053db0002d880840801c450a47e08018,
  0x800e8f31a5ec805a08001010101d080841ef318043e0257f4018208b37b5000038806c0dd230004c081008d000b8880200800a21007c8880de03892c005a0800125025b38807eb0cb3400a0360144005603c9a0005e0800f6700246c800207e5e000283b7f90005402da68001a08001075ab89c8036081c6450000e8804c0874bf70000f08018080015148ccc0802c080024b0230a8802e08077b900555c8006357780007808001eb008f70800c080279b02056880780803275000fd88006080026941a6fc827608003cb0097b085de07826c000409508c300000c800e0badd0000642326c0042a899e000120808aa3003d84805408006cd16557480a80800a970030d480160800e57057f4881282c18a8000c080095f0057d0805e081ab1300081c800608000e502e51880480800161080038f03643900500800a81b03c98800a080564b000414800c0812671001e9c8024c8fd0c0032082672b0000a0806c,
  0x800dff03d988823819afe8015e0862240016080011b01461080bc08002652cedc88136d4e6d4016e08004c705cf1080605205900024080042501c09880182b36c8001a08004fd065f54801208000ad08000c11d9781001e0b609c00540c716c00340f18cc00602aca7400200715f400480aa5cc0006081a5610012e88040080006d4a2ff880380b4a28003401ecc0002a07dcdc01680803ab7000f84817008e62eb0000448198a6525c019c316f5c00b6080dac3000608801210df5400489360c40010020f1c002c080010f080023901d31500040821ee10002648032033790014a12bfbc012c081051900037480c0021764007208026830e6080803c080038f1c0b08800a673dac00180800e5d592b848036080094300a00880f0ddcaa800c608001c101a8ec803e0801e89007eb0806008001fd0265f0804c1e50e800aa6920140010,
  0x8003357d37f48022080e3770001b08068080023917f6c08024080041b024578802a193afc002a0800935041d50806a08000a301bf3c811a7dbba8000e10fa6c001e0802b330084708022086b0fb0001ec80ba0800cf715fdf8803808000c101d0d8805408541330000e080065e7edc0054080422300410c805e083428500057080969ae03c01640809d31001e9483ba5784f802f43819a0002808006fb00a710800808014a1001a00804808018e506d670802808093e500966080727f12a40042321a3800a808000595e8f78801e06126c00060805723008ee08018080050994d490808a090f9c002a0b76780024084d51b0000c080240804b3b00b08880920621ec004e04a408000ab41a1c00920801ca5007100802e08000e9080010704833d003254de4000480ab850005808000e5080016f026701003c356bc800120813ddb0000fc800208056750006e0810808006170051d080b22fce8c01e2,
  0x8007cd041c28800608003d700d9bc80b4a7b5fc005008016ed002e5480040e169c0014080427303f11c8400045b9401dc047bf40036029b1000ea0b317c004608a58ad000030800c080003b03ddb8804e049134007e08001d3454740807208bc8c0012238f980018c84798001a080019908001e704130d005a1a5ae00030080281300b8c0809601a00c001e084ee0f00003881b0627848000c0800a614bee60801e7870dc0012080051507300080400823a5b0004808042080033500639c800808000bf08002390ebff50022140658005cbe4a500012117b7400100806f3d007e6c8200080003b080035f0464ed003608000830500c0803a4e80ac000c0800d3f038bd480d278aad0002c08078d900f6f88160083f48100016883ea08030cb0057cc81fa89d0b000901fb910002808045c7002f4080065e9884000e0800da300b318801c08003ad0efa60803c1cd298004a,
  0x80002f08930480600806d93015b64805a080377500a5908072060bac002c08012370a8434800c0802c69001a44803a053208005c080004f0957d0801c08023290333a880aa01cb14008207eba001d65283ec044807770c011a08331070002d080c0083c1000f60f6d8c000208000ef22de40801e0800cb9287314808e28ce780008080038f006c98804608bef8b00003c80840800d8770767c809e05b478000c080025100a5b0802442e278004c0801cb71245f0802404b3480068080299b000e48804c080f4550009608002b601c4005a03f518004208a6dd700001c809a080b609000150848e08099bf000494814408005ad00db5c8082080419300952880142dee60000c080122901725881d4080719500f3a0800a29361c002a0817b5d00046880425df264005408034af00b454805a0800db700a728803801d948002a080057701f7bc807e024398000a085370b0000548006,
  0x803d91001c34800a07cd5800120800b6f004c44805c02a8b4001691a1600002100013900e93c8058080da3f00110480080409fc0018080652f0005248064086a5df000084800802eae400060b3ac270000088018301fe800480d2188001c0e98b00014080269f0104d880060801c4500d7ec80780809c9d00be7c8006081c1750006a080060445ac005e028f9800c8231c68000a08005e707d28c82ae080a9b100b6a8840e0800a6304730c839c08006d3075e74801c080164f03e544802030b1f4002808017331eec4c80380e95dc000a06e5f800060800e1714f9f480320e15a800100800233010f68806607e86400240800b3f10e8f480560831bf1000358802e08219650000b48014087759d00006480280804a8f000474800e080bee70006e8800411e5f0001e154d0400364ae5a8002a08042e3002eec805434acf4001801ebac0026080059903f2508076,
  0x806c31002fc481a4080cce50002c4800601bc18007e224214000e2f392000540821a0f00012880840852e91000190808208000f102187c80809da1a4000a08053150002b8800208001cf007d3c802208003fd024c9080860801091001f64804811f42c002a0800fbb0011e0801c09d3c80062039a34000c020d8c005a0896461000028812a080011501182c81fa041f9001de17af6c02060803aa9000e3881c602e50c00120814f800f8086a3d90000c880280831d0f00007880366e7b1c000e080c8dd0002f0802e0803841037fbc806e080cf4d003fb8804e08018b3000d4c800608001850141508064082fa79000828803e080285b00058c801c080026900e79c80d8080ae6b002dfc8072080208907d52080180800c318f0a90800802d820004e0800c5f001834803601eae80024c2839005320815511002004834208003cb0ae82880841a346000141979c800420815163000e74803c,
  0x86ac3800060526ac00483d5854000c0818e630000f4806a048d5000180862d6b00006080320806859002d2c801208003d702283880e80801b6500334880cc080025f0d347081b80800905008f00811a08053f5004114850a03059800a20b8aeab000004804802f62c001008001d308001fd01b95500122947e0002c05301800160800c2503f8dc80ea08010511af2c8802a08109630058d480180b8dac006c0806857020a3c8002080ce15000158806c08061cd00077080420803217000a84804608005c9003300801808031c3050d90801408009490d968880120350fc007c0801aa722017c80364762e00020080048b01c8e08040080cdd3002e20801217de04003e080019101ccc080040803f0d00289880240c71d000541b9a08010a04a00c00b403185c00360800565002e6080224fe2ac004e08002e31cb600813e58506c00ae0806be100022883440803e8101cd60805208d7d40198,
  0x36e8e0009608389270002948014080103d02173c8046304800000801c970007808143d700010081601b33c0003008358510004e08002a18a24005202a528001a0800d0102345c810e03173803de4de3cc02b80800e1d2583dc800a022ed8004a0f2834000a080198101a10080720818c6b001344803e0800d3f088f60801008000ad74568080440e2138001e0c3b5a100000480a00bbe3c0002080325d000848800a0800269006234800c48e4cc009e0806f2f0011308046134c64001475817c001e08021e501efa08040080b8c700b0a080d808000d3015f9082280800a812f48a08396080010f080015b0f65f5022e14cbf8000604386c0078080109d001a1c8038080a10500139c80a80800e5708860c80660800655033d10802a42b7ac00060ae3b0009a08004073051cc80320800647095e2880665ef99c001c22f3d400020b9e30000a08001c9080033d01293d0032,
  0x80db8f0041b48156080008b08000df04c8810190038160001a089593f00004480360805437000c40805808005a710c6b080080800acf004c0080e801c2f0000c0803a1300622880060808ba900042c803e17cff00004080148d00bc28801a27d724004808001392c170c82f4a756e4006a15313801500800cf1206a4880480838e9900004880a2082e8eb00018c8006080020b145ed8804a080476f00802480041c6374004802628c003e080da5f003820801e08117df000e14802a866830001812ac600052080010708004190404ad03ec02bd24000a580a1000140809f61001e9880600834f2d0006b880580800a970939d8818c421e6002660800829001eac80fc02d9ec0034086e440032287a10001c0801e17006978800808004a3211d38800a081b47500126c8072080011901bb1080203e4af00024080283f08f9a8805a02290c0048dbefec001c01b86400808de6e40016,
  0x800265023d688022080c1090021b480427b9c30003054f090000c08500290001c880300807ca3004bd8804e082bdcb000b04804a080349700f06880582ea41801b809ca49100000880ca080015b080017f06d94503b4081cbf700018c800813487c000a8cb7e8005008004a90b42a880280800287057be8804a0805c8900de5c80a608003df03883880440a6e68700001080661929a4001e08018d101c59880180819aef0004a8801e0806869000b0c8042135628013e59a7c40054046a6c001608002b3010b18801a080009d220c54821c80b664000408069010009b480121bfa50004807a3400036227cdc002c01d5e400dc2f7b4c008407224c00a4040b74004608000e508e5d882c6088205100004c8016080023b00825080360800d0301fac48042080025f08002a100744100ae0801d7d00450c800e4a1838005208000b30eccac805c09d58c00700366cc003c08000b5110fac8074,
  0x800cfb13c47c80060f372000fc09e958002001c118001c08000ad22fdd0804808007514f33e08042080030500c444801a0800641450a28802e08000e508001010125ad007a03a5880012080008346c33c806677cdc8000c15ea70005e0801d1b003984801e2909e800060fa3bc000e080091dd142b08028047a60004207eb7c0012189558009c0802231009540803ca1b668026c08002f9008ff080a61ecaa4001208000a3080010107fe01002a0800bcb025be4807e08006c5008d90805c1ec278008835401800f6115e6c00ba029dd8005c0800d690030b0839a0802c35004adc800608000251b30f0801208004cf005afc802a0801ab10008e8800c0800fa72fb50080801eaa000030080052909c1a0802a090079b0000148030036cd4005205a7f800cc0804bd9006330801402d30800f60e8db400780804601038504812611f920018a080060d060c54801a,
  0x8003713e93408068080095900a1b080640803c350033d88014099a00007808314b3000070804608004c1069ccc80060db618004a08003f1006f1c8016080399b03c6188002d3fbac001c0801a35002184808c08004190042a480225ad9e00036087617d0001148024089d24d000084810a2373c802da08003a135e31482340899c0d000024817004bf7c023229e548002c06ae200022085e39700006c80060800f5b0016b0801a515c9c003a01f6980032031094003489b1dc0036080096b69c3308002043f1c0028080ba2900092480300835759000084805c080011b0109b48022081bcb30000c0801430a498002e08002cf007b84808408143c90007a48032205bb0004c080ea2f0010c880aa0800c4108e2ac8036092fa8015c08020e30035c08486024c2c023406e414000a4c77a800660800b11021e4c8014080195b001eec80c4a884b40008100ba40040,
  0x800b6f0e86e080020801f0f006b1480600800af3c4561c801608016390063f0806201d09c000a07f3c80018083182f00064880aa080038f00a18c80820869ae5000210806008063050004b082a80800e350039808262080072706840c80b494659c00480314dc003804ec04000a08000b5080043f02e441003808044090034f0801c0804e35000f1880140806b2700c07080160326340074080058f56c5ac809a13a3e8000608f46c00623fb468004c0827d4b0002408206080cf9b001bdc808e22b918001a080134504a5c4800a2040900014082d81d0000c88078081d37d0006b88030336dd8001609088d100003c80d4080003b0df6b4c08208001eb86a00081560542dc00d80d4f1c008a080006d09fb70801408018a7002cf8803c06c730017208001390236dc81dc0bd30c100000480e2080004f080018507d551003e0800d814007bc800608839dd000068818c0800cb3040cf08078080f0d9000700804c080a2890029b88054,
  0x8010030033e4804a0b17a8004e08001c14087c480040a488c000e080009d080039703a10900060805c3902129c806a07726800a49c5ab0000a08003d7006534800e93a700010833d190038a0833acf00047c80520800a3d016d2881881c8368030480346000381ad290001e438adc00460bb1e8002a0605c400240e7e4c009c2cbb84006808000a305132c8060082162f0004e4802ebd6258001208001d309c12c805a080016f5a4b30802a0802441069dd480d40801e49000bfc800a0824641000540805604c5dc00282faaa403e0039b0c0126c8a9c8003a01aa3c00260910d6d000028803a0817fad0002dc80c2080a8a9001d8082440958131000018800841ca580018525db80022319a94000c34515c000e0841a7f000040806a08006fb005e74803e086f7c10001f0801019deb000560824a8700075481780800a5700b70c802a,
  0x80016106625c830003396400b24ebdd80092c0956c00120802a55007a908010769dd00024083fccb000588800608271c00083440fc002403a6b4000416ee94003c02f994004a080010f046a30801008006fb21ebb0800c31576801160801b9100f52481421107d800c808005150031d8800a08013f903960c80625015000010562260021008000bf0800503045e41003e0802ee70041a484840800ce5207f9c801ed011000002080037753560480460817ae9000570803e11c2940010080fda900182480aa0800883033680805408024cb041db880f408bdb1b00003080141fa4580022080a529003cfc80020af180003c030dd8001c0887d0007408093b30009688072080314b00471480580804d0f00756c800819226c005208000950907e0803608021b310acf48074080c2110003d480361a396000068e950400522fea10003205e0f40010,
  0xb6bee8015a080014bbb2bc4801e6f55c80018080040f70bf7880a20800a9753567480e601ee3801da080116f0022f4807e0801e9500467880720fcd4c00042e58dc005408040df00b154803c0eb1c40008080012504b80c8070359b2c00060aad900042089f1d300002480380801e2f0017d481da08080210008f881da32b63400f60801aab08b68880040801979133ce0800e080011b0bf44480be08069f7002ef8801e76aa9c0012080cf070027d8803e08500810002a48178ae2364001e080028d0188408284082bed30001e8812003d478004e0800373016d0c80220800773085338801208008050b00f4805a08170710003c0805a081285d0008ac803012a83c001e081c43b001a70801808001b10248408012080008352227c805408d20e9000024808608013ed24c578823208003adaecd7480080ba95c009c080ebab00022c803008112b1000c7c834e081c361000bc0802e08060ad0002f4801e0806b950007c88026,
  0x80010d0113d4800608008ad001d98807804c2c8003608039af000494801003b16c00080802ce10a8e3c806c080397900a8d4804e0d64f800168bf7f400fedba3400042054e0c003c08003d1011d148022080018d48e5808012080006708001bb031c1500c60821d790002d080500806efb00023080480802acd000d60808a0af94c001e08007f701abd080de080099b007d748028080673700305480443636d4001208002810096b88018a2b768003c0800745138830803a080051508802c800808003b90122a481a8032a24001208000491c6d5880c208009ef03ba44812008ab78100002c82a608002b3367bf881540639c0004e835404007457203c001e08012b9015f80801c0801073051b288030080085f06c8b8802a0803b59004b0c801408036530058cc803a145b180404080b5790050308006a367b4005a0801625013f30803c2af3080006434054002208004eb0099a880546ad6400014,
  0x23bec002c3214e4001c080057721249c8048080109305bd6480080bd9d400460809aeb0001e08066080094d006294803c08130ff00159c8026080014b08001bb030d91005202ae1c00ec084804f00027483ae0800d2b6db848808e09506400060840d15000330801e0ac4c2500000c800c0a0b54001e08000711e564080020ea50c00349e249400062f5b48004e88c6d40020232b34000a1141f800080800c0b0fdcd8800a08370f3000054802a08005c9007620800e080064900a624802e0b9a78001e080015102754c80661157a001ca09255400220800419044028801a1eec2c002a08023270d3280805a8b02d400120800a610166e8804e03989c00a6815ac0016209069c000203efa800a808017f5009ea8807c08039bf0180f0806c08039dd003b8880cc0a3a40013ed87074020a0801fe7096ab082100907d6b000030801aab025400b4,
  0x9e300002a086476f00019480248bda44015c0800e9500167c8072090547f00003880b408003e500bc6080ac01d0b801ca1a26cc002e08060bb003e88802a08007e10023dc80080800257012f04801e313628002a080082708b4fc80300cd8313000004816c080091d4ae47c82ba0800815064c58829209be5c00240284dc000e08002090173b0800a03e214006608042830033908048050580009c0800b6f002bf880146b8de000340800d1f08be4880c2033274008201de50000e0433c40028150b4c00a40811eff000254801e02bdc0000c6020d800c408000b31bd320800208544850000c481d857d4ac002608000d3080025702ba6100a80803ec50176b081660802a5500900c82660920a8001608122d50001ec802408002cf31e78c802a178c50002a080119b006804815c0b3b2c0074081a8a500037c823412c034004e084d2800301985c800be,
  0x61e90c00500800617934e448012080003d0800119047631002211c55c00b048ac9c03180800407027c748210080075730adcc810e0c63e002a067bee0000c080a88f000458804008ef3800600803581024048808c0800be902bc90809606e87c0054081dd7700032c80107f545c00180801609012b6480060802e7f030540801e08001330800347016435003c160c2c000679518000120998be100000c80361721d0007e08064670120e4801e09df537000018802a08000c1014604802ad0ef90007e080069d28d43c803c0800623004464800e360580001e08345d3000164802e143ad8008c064070009c1c7338021a5a672c043a02f63000c4080028d070ff8805a08cb2c000c924a740008080a3db0001cc801e0802303000af0802201c1f40044081c19b00020c8076080195101e4388030084449d0002e8807808545ad000048805c08000bf021bb08016080490d035b8c8032,
  0x14eef000480800a3913d2e080722a093c01760e65100034051c18003008375c10002b8800219613c00240e62e400d602a450011c08000d308000ef0bd929000608008330020d4802808026cb001f148062144ce8017e08001251fc88484f2150e280066080b47700aa7c807808c64c0008080040900440c8016438ea0004408033d300ea88802a0800fd301e65c800608051cb003178808e08053ef0004748002083997100050880301443580076088b95d000084804a08017b3001aa8803a08066470007bc800e095e880010080068300ff78802a0801e2f047bec807a043fc00036080028d3fc10c803c22d66c009c52d13400ee0589c803080801145006ea88112082bff30000e4819aa953a0011a080112d2d851c81b48d999c0012084aa9d000120800c1cf27800c608adec0038080003d1f43548088080006d020b5c801808029bf0007d4800e06dcf0005e,
  0x80015b0800683017cf5000c080a279000fb4809008208e70001bc8012080c8ed00033080600c1bf00006080013700f7d4804ac375500258080004f9088c082f408025ab000b0880a61f43ac002a08001e704fbd880a20801c0906fda480262e5f58003ace9604005008017bf03f034803a424fe00006081a57f0008c480063ad0b8006803c6f8003a18534c0042080254f0186c080c2080f11500139480fc080403f00182c8006074a68000a01c05c000c08019790014ac800618b400003c54a7880006200d9c00560806c55000d7081020802c23000cc4801608003f100cc6080a2081e63d0001ec81ac538cac02c49ed94c01420800bc30016f880260c41b4001e030050004008009eb2b4910806208049d3003f5c80700800329010ecc804208021dd0108a880180899bcf000018800c715c80009c08000d306817880f20800cfb4c8af4806c08007c90039bc80780800d7900620c8016,
  0x3c2290000657811c0016080236b0669188012082f2450001d4802a0804c7303f660800e080003d0b72a4805e080040903bef8804a080f4550056fc80640803bb904a4b4807a1baf4800361d00fc00660850f8f000140802a0803ea1001a44801e05aa3000420917dff00001c807c083460300033c804808003291458548096080b2ff00127881dc0800c2f02ecc0808447ed68016810efe803cca6b5f0008a08003fb007d6c805808002810221dc80c0080095500183c805c35f0a4002ed4adc8001205abac001808000c101f9a4804240d520003e97859c004608002bd04675880860801b7f000c4c801008000e3018f9c802a2254c8003c080201d0033608012130164002a0c583800260800329008f5c81b008004cd19bcdc808243a44800241308f000380ac5400022080063d0444cc800608415c70004508062080364d00207480a80804f1900db748046d4b4d00012,
  0x804d1b001af8803c099896100001081cc0812f8f001848803602013c00ec080250700c5d4805e0800455048e88802408623a50001508026544d5c00060c5428005e28581c003e080076d062500806c08009350032f880068fe69c00fc08c56bd00001480d603bf5800a802638801fe0800dbd02525480c60801d410018608032100001f08000713fec9d004e0800557069ca0820e0808dc5009e7c81d4372bf4001a145e68001808070c3017cd880480803635004f28802408013270416e08016080325903abcc8006994ea8007487aa80000a08000c1080024b012dd5003c03522c005a08000df0903c0809e08010e72c2dcc807e081d5210014a8838a0807b350034dc804008000bf0d82c480ae08018c7073a58801408000b512ce90802a0a02a40076081ba87000090805a08013d9005fc48006039cf0002403ebf8002408241970001e080cc19d838003002a04803f0025c3800540803805000c608008,
  0x4f146c002408002390141248024080993d00120c801855be04006c0804a450275948020107ddc00a808024410b060c80f608070c70005608040081c0510013e08066080055107eb64801a080001f0c3820807008001cf23e8c0803008001b100b5e080080804f070047508004ad4a68001408017410b07e0802e9fff84005408045ef040554806008000650d635c807203da580260548be806600847e8001c204cc00002080375d007474801c0808785004a4c800e1b773800180800313044558802e68cd0c00080c85cc003a08005574e9a088012312bc400560808c810070e8800a867bdc00121bb67000561420ac007e071398007c080006d34989080144866b800460ba68400423613080108021d38000665a6240086063eb0005208384a30003fc833631f8c0006208006f113548480221748e8001a0c0c74028e,
  0x809a6100477c807a080727f01ab008208080032b00a4d080800802cad000730808e08023e3003f2480601a454c00320816d3f0015d0803c01f1680070080025100b748802c0802221062600804e139b7c000608144ad001f8880840802d6500ec9080304f4e700046083118d00048c806e0801f670ff1a8804ca46b500414a0b4f800ae08175f9001a64803c08001d30e73fc802005e694004694f6080080c6acb8003c0a32700012083d37500053c803a0802c09004fc8807e08112b700054c80300bd53400020c2078008808005270043f880080800ce585e9288084080228502a53081b0994ed000e408003fd0800409005e8900a20801085015b14805803f804005008009d91ad3448016080220f001188801a8af97402464d361802ca35d4240166083d0ab000048801262d5f4004e08028ed0257b880420860be30000fc80683ef99c00420802a6d0056f0801069a050004e,
  0xa206400822f8cc80156088146d00002480324c80e8001008006790f1ba8806c080018d0107108038080130d004ca082f8080112d001710800803a420001602417400cc7b0a74001e22c02002f408164a70026b88014850d5000782ce8a000300804f7b0005c08042ce5a24005e02448002ae0808a850003a4801608064430006188008049a68001879337800120a7c9c00900801a3f000e84801803009400220800c838eb000806608065ff00921c803008003e500fe7c800c0803f6702be84801808004ebd5dd7c8074720ea401180803dc900078c84160800bfb369638801208000e36b91748054b181ec001e0800ab513124080640808ca700aa888032080042d09269c806061926400164c7e080054932b80012c080aa570006a88006118d34000e0802fd108bd008058056490006008005b3008190812c2b6428000e0800905822d7c8094,
  0xa7c2840024c7a014006609c8b000300be450002202e3bc000c0800eb1473c6480060800067088f6880cc08000a308001a53065d1013e0802e25084ec480a20807d33006cf0809c042e280644080c17b0004708004080ceed000b28800252ac74003a08109d50002108024080089b006048806808000e5080017f01fa99004c0804c070238e080060800be1546924806c999b1c002c080050b039acc806c08016190017fc803c091c6c003408000d308001af05e22500560e3b000010082373d0002a08006091af7700003c803e0804417002b7880060800829001ec4800a080009d037bd8803808038410045c880c670c4a40346082c76b00069080ea21f14400da08004a9007cb8801c0593d000b60b1074004e0800151080016f0755a900220647dc00920800199080023900a281001808002e301d1708040080007f0efc70803c1464480002be989401f80814603000a6c802e080024b1a524880320808ba300044c8048084f47d000184803c,
  0x671ddc00040540fc016408122400a00e50bc00de28fcf80342080044300354c8152057230001208106eb00042480580804e8b00492c801408054370292cc80420ceb9000189f1b2001360804f7503a0448006080321502cb9881e8080a05b0074088048026dc8001808224710009f880520801639032f648044080cb2900061480f40612cc00b40a85c4008a081ccdb00106880500800c25007a088012080007f27a654800a08001d30a45508092350074002e96753000c8057b20001c0475f803fe080009d135664803008005b301ad2c801013b18c001a0800f5b004cb8801c080247f080d00801a080058f002b6c805ac1b2d8006008000953d5388834208afbc001c0802197077ea4800207d7e8001cd59960000208018eb26963c80402507f400680800ddb4b160480660823bb7000a4080d60802e5b0177fc8006080009703055880260bbf7cd000004803c,
  0x8b57c000a0800119065580801a4e65b4001c094562100000c80302aaf44004a0805c4b009be0800a04623c00180801aff17385c80060b6a90005609496c01745874ac003408052430003e480060801b911489f8802a08027b900105c802a0f28e000720807735000c3c81aada8e4800e0080336b06b9d883ae0895a5300008c80360801a690036a0804c520008006c7829100036080138b004914801e08003470227e880063b2a1c0014080080f46bd84802208001150141f080061e2514000e22641800b208015412100fc8068080031300920c802e080534501a1a8803c0802bbd02dd2080320ef7f40208081e20f00092481bc0802f45027e7c804a0800043080016f094e2100240344d8005aa555f400d002b35c0020b235440006027f88006c16b6e0000a12018c001e08023f301fb90803e08421cf0003ac80580800d870041f4801801b7440038,
  0x84d9c007805dd94033c080110504834480163e95f8000608008837058dc803e0814f21000110804208214cf000f3480049f488400060800617018108804204434c002608046df0219688064080322900270080240803a8706fdf8800c151da0003c043e1800800803611000db880360800dff00e05480c60451f0001865570000780805c2900f8b083c4081651f0000d88018080a42100ac9881920f14ac00ae080a0c90017b88048063588023a200000748498c802a053580002a0800ffd04ebac80260811213001060801e05197c003c0803aa500e4bc801208141d90002088022080144d011e5c801a081165100019080c60831fcf00004c80061d1238006a0800283080078d009c55015c080283f00894c801408004eb1d3414828cd8273c007acc0d8800a808005fb01d1c881200332c800de2f141c01ba0801d7d0294a8805c0866c0006079e5000160080017b08002870266410056,
  0x25573800cc12d4700468080003b125040801201b24c002608248f5000d908006cf8704000a0800e3b055b30805408047890009488020120b38000a1d04fc00c20807357000770803c0af3237000008803008002872461a88010080086954b92880145f9d70000cc4c1d8000c0821b5d0000e0800602dc8c005e08e0ca7000048802a052d04001a08000590800083034a31006614f3ec058e32fe7800b80804b6d01e108803c080095f04a6408060056d00001eb0454c001808046a901838480ea7d2740004e19995c01f4080a8fd00c56c803c053a5c0018b19a6c001c080187d07de5c80742f31ec000608443b70000b88102089a8eb0000348034266364003008028db00750c8030080027731725c805008e42c0004356ae400320800c9126fef081a231f02c00600a4154005a08e23c30000488098080044370bae8814a09b6cc0234,
  0x7fb6000d40f804800768f0d24000e2e1090002e080003b080008905bd05000207e590004807fc4001f20808af5002864806675e030002e080033d01d3c48042080121d0119d080180800e87009f00809808000bf20bed080940800c11001f3880fe0800cb30127cc80120803341006ab8810603bcdc008408000c701afdc800808085630001b480120801ca3115e4080400804c33003cc080060804417005154802a09a6e000420886ae30000848078305c7c00360800773003a80804e08002330202ec802008018c705a8ec81c80b209401a4080625f000c2c83181f5d9c017a0800ed50012b8806003f1b80012080007103625c806c08011450bbef480120876a05000038800c14a5f000287360e00012080183b00617480362b64d0000c599808004208003ad04b3fc803c1cc9ec00200faf0c008a08021b5007eb8803a08011a72fce14815012d67400120801565007d7082c4,
  0x8141af0000d080ac1ffcf80582080a6930046bc81b60800c31007de88044080006b080025903f161402a080742d00022c801c082d34001e0ac1e8000c0804bb500228080020800eef004a84801846b7c40016080015d08002a100b9a100263a943c003c05695c01500805a9500193480c40803059060b94805a08000c506f18080180802653058dd080080805f990004c080287e249000023a072400300804b59008884801e100003d0ed190807e1453f4008427ade4020a080302300708881721d574c00120807b550004b08084080421f0051a88062080697100148c801c0a344c02a20e3bb80172092f9401b608001a587ceb880a4080187d0b389080880800e75072240801229073c003c080035b7e0a44800e04250800060803a2700137c800c02308c006c09bf840042441818002e08001c1080023904dbd500620a15b0f00000880040800b510a87e0808008013810092e080a2080170f00241c811e,
  0x800d0f0072b48222080010d045498814a08000bf02ee3c802c0bd9c4001eace8f0003c081eb5100041880242604d0000c1e2608006a08012470fb40c8038100006738bd2c80222c69d0003cc606a8001e0866f3b00002481320802e03002958811c080a8c7004400811e08002e70bc85c82e20801393009c00801a31790c000c08003d1080045d009a4d006615d9d80046080438d0103a4800612fe10001a04271c002e0800509029040805001a720003c08103a3002cd8800c066af0015c5eecc802100800cf784ad488060068a9801c60800e6b04943480d808009c702040c80600803f3b0025bc80200d7f5c00060812f830013d0803403b718001408000e303f7a0801603be140006080022d2ebd08803e0e98f4000a855d68000e2cc7440006080004f13bcd0801c134d48000e6fd03c002a0804ed7007a18803602b25c00060805da30052708030,
  0x800cf10e8a3482a0080ae8b0002948096080095f0e36e8804a082b26b00045480be080074507b798825e04f524008a0801c8107bfd880c00e4e58002c068450001c08046e5008bf880023d933c0030080031d3da6d4802a0800277971c0080180647900018041660000648746c00540836ee10006c480a63af9e000480800a13131eb081440f5388028408001bb08003d1015881019679e96c007808023ad008e1480440b140c001e0802c69000b608010080017b01de80800e0f164c0288081d11d0011bc804e080029505d1e880541a18300028080156b003540800208135e500406c802eb34de000140800af103c57880180b94f800820804d41019f44805408120a90000e4803e080003b08007cf03d721001e22534400fc0bf36dd00000480ee0991b000320800ac100314c800403081c00180800175080017f00a52500b40801c9903099c800e08001a5009c10805810000073624008036023d9c003c,
  0xf0f6400160ddbe0003c089663d0000488042c8b38c0014080d50b002d3480a03a0ca400241ac61c000807ce04000a080074f0075f080e4080059f10dda880f80e5558000c080051b0b6a80801c08013490069a880022337dc005208000131349a080e6560e4c003408110870009e4806e09dcd0001203961c008408007cd3d47748012039dc0000a083d5bb0000e480300837fc011a1f8ca8051c4ea7a000505eb140021a16fd04001e08002a114d9f0802064ea100028080d6c30030c0804437131800460493bc002a080022d0086888026080009d080017f025a1500060800e2700ce008012042364007e08001af08001c90771e100340801bef17fa4880aa080e21900634c8028420b940020060d040024080019101586c800c48925c010e0803cf1000758804601c41c005408008210a5f548008095233900002c8058080009708001af14efed0288,
  0x8000c55ff8b48022028770004408f9f8006c080083323d79080160805029009e34802a08167b300033083264221bc00d80827e690001b483ee08004431b406881220ac33c00125e1ab0003401d448001408000950800175025e41002ac3f40c006a354a6800240802bfd023490801a080137b09b794801c0b22fc0006080ae13008448800e7847ec0070996024001408010c9002864801e080a8c1002b48809608002a500dc6480580808bbb00b31c816a8bcf18002838dee800205749b8034006b1a800a4080069d02b0d080ae0801147000ff4804608010f33087d8802008128a5001318808802d4380012080078d9d9bb4802cbaefbc00160c9750004e03993c004e82b9780122080044f00f33480c608000c508000df0404d901cc0f77700038080011508008ad00e50100244c40c8008a0bb9ac000a1fdf7001eca582c803aa080c4c90009bc800c,
  0x95b0e8002408ea1d3000050807608009c76e40cc8096080019906b8f8801a05ca140040080112d07df4c8032080052f0c4ba0803c080146f002888802e080467b00039c804489c14c0024467adc000a7015680054080015b08002770183c1004208002576a902c82463dfb30000808252000280800067080008939399100f20800de70761ec800408015b501aebc8032080224b04de008028080553900117080120800ae7003fb4806c628e3c04c8076fa401c2120c6000422c9bec00aa08000a702b7c8803606b9fc001ec8bfa0003612496c0046080076100952880560808d0d0008bc80180800125019ea4804208027af00a268804c0800139011fd08062b43f7c000c080020b545fec801c07e444000608b46eb00003080140800fa10201b8805403ea40006403547800380806e3b00a598801e0801e8f001814801e0a96300060083932900005080360800133b05ccc80120581c00006,
  0x800a7b00787080461a87940720083cc2f000264814019f15c001c0800af11d72ac8014080355101d1dc809056bff4004208000712173c0800402fbc8001e0800727ac905c803608002e7117e1080500257f0000a0801a23020d848002babc38000a5bf20c00448e8c7c000c0806d310058ac8064083235f00012c803208038b7002fa8803cac91800034027ca8005c0800e35007d20800453ed88009c08069e30025e080501d8280003608002dd335434804c088f4401a405874c0014080ab11006dcc80ae08003970056b08048080d9f10006e080cc08002a103134880120804c8d0129f4806c080004708001f703c88500285545ec000e01c5a000060224d4002208000e901c290800ea90e14000a0ffea000500800061080043f03650100ba0801ee3001124803c0801acf099ea4801802b93c004608002f501825880c211551402aa6e358001e81a70d0000c,
  0x807bc7014800800a0815eb700126c800e6ca5b0000c104308000405481000421b27fc0006080023b08003fb0079e1006e080aee300017c8040080037371259c800e04e328001601ef3c00200cc374001c08003d115615c8008b166d4005e0802ec100853880300800fad0133f8807a78dd0c013c161184019208057ef000528802abcbd7c08000800bf500157c803408266f900011480060811471000480801a07b0bc001208002330e5eb8801cafe150001808011a100ef408006080021dd0acdc80205c9d9400240800bcb0649e4800c3641ec001c881c1c000cdd2764002cdd5a24006008008cb29b33c802a0824f3d0005d88010b18ce8000e84cb0c007008000fb08001d30101ad000805cc2c001c02e55400960de64800180800455076878807808003b3065268806e08026b3003f2c80fa7460e8008c08004d5003dc08010080014b52dfa08008,
  0x8032170018b8805830cd38005c01b7a0010831def000160800eb101629c8054580c5c0078685e6c005407aa0c001e080023b080024100a369007a083e96b00017c80040829767000ad4802c080023308002bd00e1ad002a04b500006c3532a80022390b64003208314db000680802e03f72c007e080051500754880240848a0003ca36f38000c0e9d3000120800f59553674803c080345500909c81da08000e304b900857225d9b401240801c2d000c6c800e188db8003a0662dc005acf705000bc93c08800700800eed0042a8809c080031305c100802a08229630000b4802c0800337006db480300a41ac0024186aac004203d5c8004e085dd4004874d244000a268908001804bd08000c0803901016620803e08000c1013bd480468fe66803f208009711438fc80b2080129710fef0815c081fd6b0010f8843a8b888c0012,
  0x80051b0edf9480e852908c0002a934000088080055d1cf2f08014080006b08838880780a5e38000408006bb172dd0801a08076b501a5048022cfb1180042080035b107a0c828208b3b0029408003fb021ac8800201aa1400100800ceb01764c800e0acf79d00000880069e14ac001e0805b970006e0804083e6200054a1194801bc01a280020015b78000ae0802e2501a9e480482da244000a08000710800419072d810050080103f011120800430bd48000e14f1ac000a0803aa90201788032919ab400420254c0002808014bd00495080240806b59000258807a24e77400a808006bb004ccc809608004d505d778801c0811a3b00018080f299abec0354022fac03000808509000424807029d03c0008080073770f33c804e0803e650291c8803408036cd000f0080300bbe6000480805413003cf080480800683010f80800608008e1005acc8038085c89f00022c801e,
  0x8015f700a68c804a083bae900036880660801f99052c4c807008637bb0001bc8006d09bf0002a08007135eb30c804e08036ad02f22080e67748e400600fb63c00a092a4ec00600801d71000834806c09b28c053c391a2c00040802d71000a5c80660d55d00038080179b01acc0803608020a10006d480ae0248c801680800d850dfd9880c40810bb300126080c208005bf0ddcbc808209ab7c5000018801808151db0016c8801a01bc8c001e0800fb5005a08800c0800d3d055820800a080048112f3cc800c080889300a5848078056fdc0062080095f00d480800c08002a549d848803a080023b021174803c0800b2d0107348066080364d00597082300800d79002e7083280b6d00001808004cf108990803608b2a7100009c80e60da4e8007c0815c8b0007e081a60d1594014e08021b5002178800c043620002a01b84c000c24c9540050080045d1357b480220800d0302d990802c3dfe880012,
  0x80005908001671070e9001408083e90005008022081141f0002ac801853feec00020fcff8005e080150b000fcc80060802db5000b40802a080bd8f005e8c800c18fd74005a02142000262e5a24002a0800b29003e0080be08022e5000e348024123c0c002a5876e8001408074b900034080160bfe74001a0800b03017660804e08435370004f4804c080eaeb00384c801e080269b0435f0807e04e78c000e08023a7005b48805a2ba0ec02e20800ddb0059208132080038b03313c84f8082f9a50000dc809a0800c830479b880260801e2f007c0c801033339c00740817beb00082c80460adbf8001808002810800407009799000201f2ac003a0802e93001410801808001e70800515007b61002a0800bfb19c05c8060898b54005c03b1f4000c080c3ef005594801e080296f0010008004080d169001a28801e1b0cfc0014081bc5f00118c804cbdf5ac000608002ef151e90803c080080f134fe8800c0d4a6000a2,
  0xbbd94001a08000b3023968806c05c630002e0925d4006e434ae80024091ffcf000010807c08003a9030918805c0805903022420801c080524b000fd88014080222b0052c0800c0803f5f001018800c080d157000a10800a0806d7f000d2c8056080321d0024d082e004ef3000860800aabb239e480060801c4b0029f88042097c340070080232900644480620811933000190801c0800c316f48188018180000b82108880ec08e42a100001083f60801511004d9c80c415297c002416a7fc005a0800a130026a080ce599da4001608069a300040880300800011575058802a08113ef0001ec80020caba0001896c9b000465810340020200000793b264c07208008150037c080360913fbf00001c8060083062300068c80460800dff00109880120451bc001e2045e800c00802275023658803608007737271dc8056401e90021603b97406c4082459b000384802c9e4b540004082134002a,
  0xa46200288063f100028080015d02c880805c0806e770042e88012027e5c001c1446cc00b02df874001c087c68d0000e480440cd604007c035ea40054080013901149c801e08026ef00e9d0804899e3a00054080664d013b18805401e570005480f2f80122080058f1539a481fcad109c023c7a5a14013808053f5001bd4805e080ae6b00019880020854c4100006480220b28c00068080215b00a9d08036080d14100220480640f1164000841869c005888bb64001e080bd610051c0800c1550b80014080005308000c15c0a81000a08180950000b48018080031303ad94804e0690600026294e9c00fa0801d630041a08020080484700dae080a008380ad000060809e04c0cc00a808008dd0021948022650af000b0021a90010001e1500240085a9050000f08110080120d000df081a20805e8500765c83068bcd40006008011d70168008012,
  0x12a59c004a24b578003408000e908003f5031c51006008000b3141bd0823a080289f0c4c5c81ee08000b51428e080720803145001a6c80660812b3b0003708004080199900da8881bc08295910006f080b002e8d00076a6097400420806a000e608011ab3cf374801608074fb0129a88014080acaf0002808028031650003208021e5001874807c25316401826194f000782dcee0000c533c680024100001f27148080405b8300003e266774000a0800a9f4cafd0800e01e4f400ca0805a7f007bc080c208275c05283a12940046071b2000680800da32b7350802e210b7c0054080e03500045c8006054780000801df500010080023b03a23080a2080fdb7000f3c802a1dbae800c00800101a0d29880080814b870000f880340c03c0004408ab85d0000988034069e70001808001af00c06080683d1270000a08001a316c194801e0781800050,
  0x80002f080010f270961001a2935e4006a92d1c8007808005a73b19d8800204b784003a085766d0000f080980800b6f6815c0801e42130408221e664000ae8ddd74001608018fd027fd8802603c70c0006080cc9b000220801c081231f0008b8804e251c6400507e1e2c0022060af800360802b3d00213c80061fe6f000180802033001080800208000710ce464807c430ac4001a08018e500d9308096080002908ab2480820785a0004801df7000bc0800dbd023ac882c4148f30001608000ad0267b4803e38c84800586da448008cd749200034080465d0010c8804808002ef006ee8801208002517a892c802a090b83b000030805a08012c12414dc80385907f400ea07365802f4080ad0500041080040800acf156d38801805d4680032080028703346c800a906a200018080100336b49080300801e25005af081100729b000a60801a17074e2c803c,
  0x512930001e080052f90c6448052080bb910005d0800653e86c005a12d71001560803517027d44834a0800e27630d90813603da640096080082100f4f882f60f670c004608000df8154c08032080e0710020e4803a23b0f8005008678e30000588082080be07008f64802c0caf11f000004800c057154005e186408005004b6c8000a01a88c0032080411500778080064d19a4002801d0f4003008a1f2300006c802a075ff000261139cc0082084773b00006080c00810da7000de0869e08007450c373c800c080143b05d7b480185658dc003a082de530006a8808c080075707ec508030603470005eca35fc0026497768000aa576ec003208017a524f6b0800c6caa18006408006070632d08014a6874800220899d9900002480020208a000b4100002908000971c121900481924480010082494300031880601d8758003c0342900018,
  0x80100f01308c800608029ed0154f880600a36380054080021d29214080325e7e54001e8518a00010080815f009d80802008013f90050c0804c080016f046788804201ea440024080003b080013d1613f500440800c6101e56c804603ef88004a0803229008a4c801e08005811b48b8800a2f1a4400743d47ac002815c2ac00907bd8cc0042083fe8000c08006a307b75080021e87f40016dc7dc00030080094f0097208044080894d002cd8800c0784c0009403e32803e602ff8c05fa037a180006084722d00020c802e08052e5000c308020084a5a9000070802a16fb2c00421999e800162bdcdc005a470d18002a080013d068dcc803c080008b01f26c801e0800c110021308036080760300b034800208000250b3b00805408003e505e3e880280800175156318803c08018b30b9b50801e080181d03aaf480260800c950d5f8880160b06f4004e08004bd0113408008,
  0x82f531000270803808963a90000408028080012501cb90803808002ab052300801c44164800060b31cc006c0835fa500014480080800df33baac48090080b1b900244480182811f400467f4b6800027db48c008a020de000420806803001454807241b088007023467801e8104f3800887b1c3802c008002bd014ab88070080008b080018507e2e90050344b580082080335f0884dc8102073ad001ee328064010601d748001a4bea4c001c01d634003c020eec00360cb80800440800989350570803608014590021ec80a008007ed0d2774801a08000ad1a10d0803478dc9800140800761003280805a54cebc00460816d7700144080240804445001cf880a208000613f9d1480de080092519d8c880023e1f7c002408023bf00233c800a300c78003253bccc021caf3ebc05dc0801271001d9c80ea020bd000460801529011bec8018,
  0xc845280030080142100274881281233080066080292100184c8004080041b11ddbc801a0801ebb000a008030081a75b00016080160388ec0020080115f019acc8028055b3c016a08002cf3cee9082cab8f6940004080020b09690c80420875dcf0000308006080ce6500084c8018080002b4dcc3480aecb8e4800080800295009c68826e0801a69003744805c0802c9f007ad48072080560f008f50801601b15c00120802e37000a80800608009f5347424800808038e30076e4805a8d46f000945f1e2800723da1fc00080801777025c0c8010080742d01c9ec800608000ef080049d01e5e9001a081d9b70001cc801c01d064006e0fa4e000064fef6400a0082734f00006c804e631ff8035a080443b00c15c824e081605b00020881240801cf3006d20804808179450015f0800877990000940802197012a988030080060700edd88038b2dc0800f40800151010f20800e08008e93b278c801c080327b017cdc804e,
  0x81466b00079c80a008004c700789c8002083dccd00060880a6081c279000294814a91714801080800fd1048c4880680806ac100aa98804008006a314e09880c008009710101888008080014b08001fd01ee990010080293f004848805604edfc003609c790001e024c4c00060f5e4801305ca8b8045808002392737d880ca086334d0000848002bb7180010e080303b00ee4c807834153c000a01d0a0005a08053230009b4800e8a3bb00084080010d08001a306bbe9005a0802dd300053c805e080ebd5000888811cb1d060000c0803b5f00237880160801b0507e45c8030021ffc00e008009eb97a35480ee0800665119ca080ba06d314000608003e5010aa08006080006d02ab34802a0800ce304b0c081aa4f9a4c04ee0845a67000410800c084b8e90000e8804c020e20004a086139300002c8024080011958b3ac800a08092830015f0801e09b311b00000c800e0807f6d000ad8801e0800371334714801e080195b001ee08034,
  0x83c19700004c802a3fa1180054081a57f000a7080100256b00012080e1e50003b480020996f8005a0823bab00022c809c2107b4000c080064d06c76c82920360600014b7de2800484df608000655523c002e08002f5016500806c0a1c28003208019db00237480700819c37000354800e97ded80040080f48b000228801a08da0c0064080acd90006b4816e03ad10009008020b900bb508566080008b08000b504c52d0034080d01f000114801ec5a6600074156de8003c7358800070100003ba00e6081040546c800360242bc0006080035f1c17e08052024f2400120c5c8800080376280052180000b080006746a58d013a0801525000b3080d0337a10001a08029ed022f04805a0821b9b000e188028400698005c08001df3d342080a2080a7950001b480280800fe904755cc002584138003604594c01ae08000bf2427c08092032c0c0030,
  0x1a024c018c0800fa704ed3c82985025b4005405d1bc000c0806377007cbc812008332a10001d4802a826de8001a0804c0102b9e4802a080283d002780800a08000ad08001f3032f950020080165504b4f4802408042dd0004c48096b3b9d80016ac93bc005028de840492083299900005880460801d4b17601c803008a5b530000b4801e023fa0001408001b100e3a880764c0d7c001409bb3400280863397000054801e0825361000e28805c2b89a000300808675001ac080a208002330b61d4812608040a9007e1080420803d3302b174829e2c5bf0003e471a3c003a08005d5017e8080980818edb0000b0804208000c10847648052086178002a08049550005c4800208056f3006410800a080260507019480364dd51000180826533000120803c0805245005358801e1fd7e4048e08004c10089908016080009d8337cc8036db6948001a0a1404500001480660235e8000c0800b2d068860808a,
  0x314d000667eecdc00e6086b4800c608005ad31358c803c08023630007ac83d2080004308001070538910022996354007e08002b30843f080360451d4001a080030500faf081ce3e776c006c0bdc7c00de080012500e180808879dc70000c080045511eab8800c0800aab88df40801a0800e7104c3dc8022180138004208000ef1bcd2c802aae9ed00048080076d025b608030038400005010000133b0060809a067bcc0116092000004611f6c40060081f55300168c803811e72c003a046fb0012e080f6610002a483ac080008901d58c8038080bdbb000fdc80ac0803a2b0085ec8204081e1cd0000e4802c08049d300b6ec80b2080010f08008bf00e5b1001408243f50006b8802801dcb8001e08006cd0022ec800e0839e510000408022080120d01ab74805605cab000a07e7d700038081dc9b0000a0800abf214c002a0801c27151218807a2a2a140024080091d064834806c,
  0x2644ec005608484c90001a880f425467002ea0800b2900b92c80360a1ab0000c08005a70040d88066b799d4007608000df014fa083240929b6900001880c6c6a71c007a02ab38005a02f75c000a02b530004a0800611d99094802e0805f09000de0807808085db000bd080e40800cf1389dd88038045b9800160800d13004f74802aa7ac78001e0800f6b5e713c801e1074c0006e0dad34001e0801aff000e788012082bd4d00044c808a08077e1000470817408001fd06d358803a36992401b8080bdcd0004e4805e08006830c781881dc03577001da083475300040c80760c021000200802335004ff0801e08069f7006ba4802808010af008544802003b314001002b41c00c0c0f9fc0030080016f15b10c80de83677800aa237d94013608029c30006a8801258041c002c0800ed502f6a480400824d69000084806642c84000aa02bcdc008e,
  0x8001a518d5f084bec94bbc025008032cf00e4fc800c1599cc000808409510000648036080020901f960801e1a528c003c08003b9006b9c801221a988004204f06c00889e9bbc00062686080068d644c8003a15afbc003e0a6716100000880420800923029aa48076024b2800180802bfd011868805c08012d1022370801208002bd02ed5480880a74b4002a080cbb90028c8806c08003fd1414b0805a0876c8b000024806e1dd02000180806971004b70802815f2a000e608404630003dc84368808d8026c08016c318c13082320800db7118cd4807a33a868005a08025cf00154c80244c912c00162132d00014080049d0525e8803a0800b7b002904803061638c000c2eb7ec001e757380005408081310003a8804e08003dfa4d7d4801a0d3058000627625400304b584c0012080d591000578800408000a320cfd0800e2875040028,
  0x800223080026503006d002c10bc8c0006109f88010e082d0f700019480240dc834000c7b09040048080201104b5748136071a90003005601000480800377069a80800603be5c002a08f460d00006080122449ec00540875b9b00018c807e5bd9e80086080058102caac805408073e500038c80343a28ac01082cf85c001408093e500c884805a08025f704237080060801ef7005e4c801608030df00154885c40a7130006008013450a00b0806209051f100001c802ac4a4b80072080477d000c7480180800f29006ed4807e190d08007e061d840036049e40004c4011780036c2f03400de081a35d0007808080d09e800060080006704f6c080c6114c7c00106097a400c00809133007044802c0c849400101b81cc0036080006b21cab080d808000710800115040b01006c0748f800389247e800542008d000420800ab5086c7480be,
  0x1e5af0000c08010391e72a8807a080003d072eec8004080025700759c8036578fd0001a08018b9007d74807e08158e1000c4080b419235802ca15905c0064080008b08001d32c41d500064696b0001a080b5a30044fc80ae08c5345000020811447ba08005873f128002a02826c001270ee700018080824900072080243b6ef8004225ca1c0096080158f000fd880860890edd000044808e08000b503a5c084a6b617b4019208005d1004d90801e1bcc14001c09152e500003c800e080d2fb0020c0801008003cba966e0803e08002f9006d848064080009509a08c80600a2dd40020095a3b70000148034081eae500051c805a080a27900eac08044087bb6b000028805e35a75c0008029a4c004601fce00030081a4b3000f00801e080004308000a705c97d01ca088622d0000b080f40806415021df8808008006530ac058805a08018350018ec843608043bd02c47880320801ebb000a1c80fa02e6500042,
  0x8001070170ac803626364000140803541033a7880180b258800067abb9400721f0fd800600800fa301f1c8801e01f7ec00280809d3d0001bc801a080462703ad188064080511100a230803003cbd000680804d8d008a8080c68f70dc008a0300e000160800685136e9c800e084dc75000058805e0c76ec002a0242e8022a55a5340018080c7310010b4801e046198017408003a112a2a0861ccf14e8000e08006fb33846480280fb7cc000c0800bdd008afc800c080006d080008b030985003c0a6df4001e080ec290061988026080428900646480221c1598000e6d0fb4006a10b0180032088c64001c0800e5d000fe480784e281400021d6fa8006a5aae9c000e10000a713efb8801e0800985001d5c8060080c64f003c8c801e045920003008005fb0202408244080bacb0023b8815608000833068948032583c480054080156721e1808088,
  0x8008e10071c480e60ec2a00022080074f2710a4807a080abc10064d8800a0800de70bb644804a1111c000420804c33000554800a08cfc49000018804a389cd400ca0bec8004640fef18007c08028bb0006c0815e168ecc004c0882c550000cc802c6a14bc004608007db0320b8800201c214007608029d50006a8808c08002e7075680802e08636a3000024802608010a5001c18804208082f90130b4800caab43c004888f2c4000a080017f0263288006250704001e0a9e90003608c5f7700006c80263c94480004088fb000924bdda4002a08001a502c248802a523394009036ee04000415c864000632ee9000240800713003d38805408004c123f22081bcd2088803120802531006bc48498d046f400086673fc0042095440004201c3b4001c080e66f00066c802608f6e59000028801609932400080b0cfc0028,
  0x1e0eb00276080986b0001cc81483b0dcc00248099ac00060800047254b80805a080307901ca34800808770a50000a4800404f584001e0815af30032e880f6080b2fd0022d480381424240018080056500f124803c080326b005b0c803408004eb031d1c80501fb0bc00347a17d4004815189c003cad0e1400a80495e4000c085fd9100006c82a84e9eec00c60806c7300855880f0080a60d000a4883ac2dfd8001281278d0001608000b5435c24812c0801fb51265c4803e080004908000b50cf8b1000a253374000c1cd6c400240800335080044300aa65002a2089f8001a0610b40024080409100737c806a0804ecd005e38802c0293c00030b84e600042083ed110003a4802e837d80003008009a300f8a08066080955d0008c4806008000a30bb56c80022c495000242717380004058ec000e4080015d58e828808408000e508005bf016fb10012080014b3225e48030,
  0x8320710000fc80f00826e9d000c9c80240336e40054080bfd5008c7c800608008bd0100e0800e6bcbac003c67ad14001c24701402600804945002ef480040802ddf00570c802c0806fe30066ac80c071348c002808060bf0102fc80300802c2f015bc480de01ba08003c082a03d0000f08020ad563000120805afb004aec803a3fe598002406add0007208016ed023ebc8054080041b00fb1c81ce0805eb700d7888056080067f17ff0c80120813bbf0003f88036074294006c1e961400a80800f7f00187c80ae08000250800061157f7900c00800737019ef880ea09050fb00002c83420944e27000010800a0e61e4000c401ea4005a30c4500024080144d0df63880902c5e18003602490c003e080bae300a00080943835980050dd25b80004080004f2e1370803c080683b000288807a088cca500001c8004088a5bd000024801a0b5c28003a08056ff002a248042080151f0122108020,
  0x2c80800c20745fc004e2288f8002e021fe400060800f7f0e0760808a04a184000c7f3074001208663d3000090801e5b004400b40800f4f069b34801ea1c130002450b998002a51f14400bc0807d8d00ac3c808408014b11a48d480dc080243d006c0c802002c4bc05644f7f4400340762fc0014b7e80c000622fd08004603e904004e021510000c08008e1778878801e08000df03c294801408000fb08001610d0c6500400802d1d0014948030080080f0437ac804808000f108001151c4575009c08020e70a9d94802c08027550184dc80240aab7c004e0bc0900004080cc230046988032080c70d004784800607ac48001608200ef0003fc800e0541700096080012503101c801227c1a0004808009eb0044f0803c055da80136d995b40392080136d030f3880345186a0000e57b2cc003c1d45ec001e0800679004310800a,
  0x8004090f26708020040e50002a27ed8c000608021490068b0828808005e7041300802e5f6dcc005a0812c1d0010508008458de000c6835b1c0186313a0802d016ccb800f001ea2800ac08ac5d9000090801a0800b3f0645bc800408000ef681c24805008000971f32ac800a8f5680003e01ff3c001008111df000654801808001e7033f24801e257028006c08020690c9de08006622bb4000c87e484001e081d3050003c080b4a2262800020c326b500000480f01088fc007808036f700124481ea080d631000bd080920800287bfaa1c810605640000f80801835005a708312178bc4001050bdc4021c08000c10e75f480081f051400220809cf1000e40803e0806be10002a480780825a8700013c8076448db800425ab82c00060800e3b006a98800e0805dd30031e48028082ebd10001d4801a08137e10002d880543e72b00114987e680100,
  0x8012d10031d8803c0800a130043308066020b9c002801e6fc005012655c00120807e79000730819c02f2f802000a712470000088064130890002408023090072d880840882ef70000c080080800a990522b08018146c80016e080504702f0448156080010f080017f07c7a9008808009e301c96880544cf74000841003680074a5a2d000480a10c00010081a5610002a0801e08309190000e4800c0800025080003d09494500aa08025cf000cf8800c0b5ba0001cccc888001865c3e8006c080cee7000120802a08005bf930e64804211de8800320802c690026fc805e0a31b8004208061c90003fc80900801feb0431dc812016785c00020803259062ec08054383ff800660800355015cd4841209e26800120801f0f0007bc80960802ccf082ed8804e080072708008ad002d85010408006f123024c807c0801ad502cebc802a04234800082f01c8003c080085d001be0804e09ad9af000014800a,
  0x21aadc002008186830001cc803aa496b8005008010850030288016067674014c07c6ac0088080068301ebc4800c080082307b8f480542446ec00a43c96d400720450f8001c0d584000120803cdf00b124804a08000fb1e3698806c16b4d0009608018d704020481ea0801ac900ab9080de099aec0024025554001a2996f8005e2f10e40144345264000281863000c608006bb0086b4801005d03c00e02caaac0006b90cd80046080139f0032f4801a080229f0074788064706710000e4a694400f008003f1200be4802e10ad4800326028fc001e03d4a800360800623015904801e08bce1900007080180830acd00022080425b873c004c59a9e4008001af4400dc0800139028b84800208020e7002b58807e08004bd101c7480640800a49056d9c804413a9ec001008000b502972480189fdd040002,
  0x824fe3000184805a080ff65000b4880782bba58003c0806631001700802a0843ab10003a4802e5daa700062080023b0151f4819610001330404a0c0ccd033f800aa88bf140100080038f0c2ff480240b4294035a0802e1f05e78881c8080555100faf8802c08052270026f0800c758ca8001e0819f7f00143c802a08004bd0030c880120800bfb002e54808a375590002a08000c1035584801cd1d78c001852a07c00480801f850e186480443580c4003c08512e1000164809c3d8214011404f5bc00060812d2d0027888004080344505103080ae0800e6b0031a48056388af80040257e08000257641c00120800d3d47abc0800a0800035062604800208a1e090000c8802a080022d0ebd6c802ac3ec800024080092f00e7b8803a0eee0c0014082410f0000bc802a0826b3f000a78804008c418009e64b66403300c99340130080035f18c804c01a0489c80046,
  0x1bc340034080025704d6c4801e0807b01013da0801208373db00017481520c8668001608035b7011dcc801a085fc09000068801008036ad01af288026322dbc000a0812733001818803c0f5f40003c08008ef00bda880660801f91005d3c800608021b300c5d0805408515800260c6f0400287e0204001e080128f002c708060032c1000021bd744005e022e30013208028df00120c800e08938d1000070805802c34000447ab04801cc0800011080001d1753e100c00293a00294604c6800d808013f30017588032157c6c002a08251e7000910800c0b61f9700000880420802beb00340480360bee2800a614fcac030e0e56a000b808020630007b0802c20f9980046082afd1000084800215c5480018080010f780f98802e0ef2a40026080032900499080100801ae3000ed080560800b93204c5c80220800049417660802414e8a800180820d590005888026,
  0x2301c003e0800469008f30802e080020900bd24803e08037f700b228810c0802e2d068e208054082098f0003a880f00802b9702f808820c08002bd02ba008054055eb8001208002332074fc800c080085f01b98c803008000bf01c354c0160800e35001650806c07de380012080079d01452c808c57dc340052080d9d3000f78810e41fc94000e0390e0006a037a64004e08009596acb3082b80800b4701014080f809e1c27000010804272e42c0042182be8004607ae44011c089089300007482aa08004cf023190815208236570000f48016670f20001202bf74003c08009eb0020ac801a081a1310002b0801c08013c300dc98802408049730068708020053390001e086d87300006480b404ffc400121000071c03658802e0477e400bc1791a4001008038e30038ac802c08137d5000b5c80940801bd103b934802608003fb08c9a88162080236b00086c8402126500007e07ec140300,
  0x80f9370003e48036145a5800244df4c0001e0c9bac000201fb8000464e1a4c00c63557b80036938a24012c0680dc048608014bd000e8883b4081f7bf000090803c107628000c08000710913208002080474b000c14806604e190007ecbe88c00120804ed7000bb0801e0906740006080035906b39880180801bef0023388052122fdc005409deb8500000c803c081bc130005ac80a8d36374004854672c001458d3bc001e07f550004e080095933413c8034254c04001e159c90000807cca000460800053080015115bf3500480c003c0014086632900022c80126da90800ee3e6afc0080033164004c0ce82c002c09416c000608bbc0f00002083160803a03000cb481440ec514019402309c000608005290034d88018080155f003dd880600b01380048c9c1d8000a08000950be5b4800c,
  0x9297780006086997f00003c8032080383500a6b88012c049ac004c08110b100027c806c35646c000c080ae2300776480180801ce102223c8032026bb805ca08004ff0edfbc822e0801bd10045b8802233834c003c168fcc002472d11c00680c9fac00340ef214001219e0a8005a46a6ac001e080249b007c08806c184a700018080009508000c7046b01006e08055390011cc806006ca34002808001fd080025104e715008c3410fc001c080007f0d4d9c803c0853de900017480180800bf504e90c80020a211af000008800a084a1a90000e4801e08f838003875c538001c08000130f98a0804808042910197d0804a272e9c001c098045100000c805a0800dbd00a1d08030080221b0685b0805a04ff74003c49d5a4003c08057b501944c80480800cfb2af6b4807e080298300ee80800e08041bf01621c80d2037c40004e0804459000dac80120a42000010084db730000608036,
  0x1bea180072080015b1dd0fc801e15c7f8008a08a5c1d0000e4802a0800067080008b4cccb1000e63bbb40088051e3400540d9c5c0296187630037208024430d8e54809c0a6744009a084e9f70000c08060153c000006080018d00d7ac807e08004fd87e9e8807208111fb001efc805a0811791000ae0806c085c1c70000a8801e082501b0000848056261020000c08010fd00b1f8807c08000b5063570804a08002937239ac80f62f89d00046095ef8900000c800602221800140f36b0003a1c137c00661905f0000806be00000408000d3080015d01cff900120809bf9000e4c806e0824b650006688304088ed470000308110080030125ab10847808002870463e0801a0801c190cca3c801008001670175d48030db3bdc001a0801169000e78801c07cbc000120802665002c4c80aa0275d80078382048004e30b57c001608008ad06117080aa548864001213dc080010,
  0x804723036a98821c08b27a100003083800804ce1001bd0800a0816dc50008ac804a1b6008002428dc00001e080029308003b901681500ee503b98001a462e9c00360b14317000008801601c76400141c2884001e08013eb1944e8800c07d7a000280805c7500b910814008023f3002650807604e264002608000df047ca88004154e30003e081e8dd000fd4802401ce9400b208344ad0001f8800c0800347323bb080120800419080044900597d00b60835ac7000140803a080789701407c80140801b311cd4ec800a0800e755db8b08140789f5001ae084ef8b00024c820c03d1cc0012149fd80462235814000c08004c108b83480220803ca70101888048c83c28004e080050907d70c800608000e5d253a080500cc500001e7e36f40010213c84002c0805b190101d4802408001df0306ec805408018c1035734802e1f3b00006c080127900cc18800c0db510002a9475ec0012,
  0x800199080046901cb9d0048716bec00020818e6f001030802e18432c00a41635340046034560003c08046df003588800608001b708001bb0811150012080006d04117880363832ec005a08001df080046300bc29002631c7d400dc0a440c0012083ef410001508056d63bdc002e0820c8007a2dbbfc00100820fef000114801a0baf20002808047290003f080ba01abbc00fc0571ec0030060054000808005778754948018048ac40010085fec002a080040f0ba270826aa25c7c015e01a98003400cd50001cebd9c54002a0800eb92ae010805a0853740044080092f10928c807e067eb8005208001f700c7748008080380b0032cc802a6bb430001808000831b55a080284e99f0004208013d500279c8020080fe09001d6c801e080e0f300013080663147ac001208022b702d9a0804e080227f001964801608077d500cd088056080206501918480e2,
  0x4c5afc000a0802b33000a0883f8c7af08001e0dda5c004e0497b0004857fe20006001c160001e4e4e7c0004d324740050080587b016b7c80363890900040086f7001502da47002d2095344013601ffe00002081d965000184803a14179800360808ecf007e8480420800065072b288002080007105455c80060381b8004c0806f1f01a970816ec4028400de0277080008071a9800120802a6500dc4c80400800acf32b5e4803e8a5708004608003e5494c1c800808167cf0001b4800c08000c108001a305bab5002808005cf03b1fc8050082d0e900048480580ef0f400122764b0005c080217d013e58808e021d14003806859c00660832fed000580871a3ef8b4001e080316104565081f254799c003c05316400101c47fc002c0340f40028754494001e0801223016f5080180800869015780804e,
  0x219bac002a080bb9d000fd8800c080060701caa08054080201100082880aa080dea700037c805e0800eef4ce8b8800208227b1000a54803a1feb7000f2a290ec005e0f9450000e2259bc00ba08000bf02b400800608004e17c1f74809a08537c70000c0802402191800146f8570016220aa24000a195e58003208909df00003480345a7d640012080120d001f08801e087b75b000084808cb81c9c00520803c0d008070824808001cf694000812063c1c002f4080021d1edec881b0080384b059a8880400804751028ae880060817143000d5c802a0805e210006488080881ff80034081efdf0002108074093c80700003880340800e2108e26080c6382bb4006e079618001606642c00187362cc0036080e363002e50803608009430f03cc8062080393d002f80801c0fa18800020800dcd6fe7bc807c01f2e400540813d1d0001d4800608007cd005e0880540800137a61eb08032,
  0x163444005208019ab11482880360800b47001e9c8002a4657800ca23e44c0050080026b024dfc80160801085012fd880381d79c8009a55dacc001208083570004508026109bf4024403735c00120800ab500f04880480805563022998806e8afe4400fc0613f4047201c4d00134080010f0ad2e8800a09828c0006080038b00a878807e08009a91da4d480480cdd9400f80a067c001203f00800180800653003ec8800c0773e000460d2534000608004c106a428803e031ebc00160878a8500006080540b2ba8001403dbb0000422441800d8aaeea800ce16c814003608000c7552bb0803428480800080800e09255c5881f80b40b6700000880342ca54001aa08018d90b205c805c09d7aeb00001c81fc080179f2aaa9483aa08033eb0222e88016080395b0534e4800e0934e79000020801e081f4ad000134800a1596300042,
  0x8000c7080033d01f02100183c1bf0007e08005a700383480063368280044c4d9e00108080654d000fb082320800295080093500584500e407170c04a408030a300210c800208b6af1000068804e080092f00a99c801c0e459400060808353014da8800e1153040024080224b01636c801e0805c47004c58805e08000ad0281ac801e080127d0e80208048080003b0f825080200800281097570803008001250e2bd0800a080312100b52c803240382800180a68f800120802d1d09076c807e08007cd002db881362f6394002a0802afb01597880aa0956ee3000014803408001390abe0480d858ea14017408027af003cb480140291440040114eac000e3aaf5000541d4a880160022f68001a080926b00071c80360804dc9015e688004080df1f000180801e0802e010026dc802a1f77f0003e732b9c011e080051101954883981af078010e0ff8e40042081dd1300012880461e8e740008,
  0x8d8a000a837e6f0001e08020b10007bc801808040a90005f480720868875000180802c01d9680070067788011cbfb8d00718080015d0be0e0804e08660fb00005480200f14fc001e0827b6f000b088004080fabd0002408078595ad000247830d8002c06e3900046479814003604e7380008147e180016b13594003eaa6a8000d80800ce500ccb0805a080f4c3000244800a080009d0800259025f09000e0806d7f004a4480224d6e68002a02bf5c0014b1871c001c04d3c400aa0800c25022120804c19fd88008c7433b001f00804bdf0395d085f00800e35030e3080ee0800b7b30476480960db228000c1000043080006d04137100629fe8c4002a0801fd311a878800408be30000e5707e4000c08028ed00e20480180801ae30009ac8054888a3400062291a8001c536220005c08004b11e08388054080327b001c408010,
  0x162c240030080043f01799487be0b9ae8001208202390000dc8018081a8f7001594804614cfe8003808b71800040801183055fb08014080043f0edd48801805c518008e080028100b61c803002235c009248baf8006004c1a8001c0800191080092500b9410084080094f0074b88012080023b0593348060080ac57000abc8026479018001e6817dc00460801a7d0860408032080276d025834802e080e159000a80802a4783bc006e08096a9005690849e594fec000a0800f312a150085d04e912000264f8b54000a08006c5004500801e0803f0d0004a4800ecbbf18003c08526c90002b0802808071c30002a0801a0823101000094800c080371b0015f4800a08004690697808036043ca4002c0875ccd00019c8040ce09c400200802eeb0004cc80220800e17088f98801408337a9000130801e2352dc0034622cbc0002555328001208dadbf00006480180801e95000ac4803a,
  0x3a314800060818afd00070c8006708eb0000a0851acd0000b480660803daf051390804e0801369000d5c802a080166d0c6a80803008005810ccf6080aa202aec02e2087bc9500003880d69d647c004408014e300100480c008000f10800133019e95000c057524002408dd9c003679e218007c0840a1b000150802a08006c5007e54800e08007eb01cd20802e0801139004e0c805c089fd250000d480e20806a37001ed8827c0fd17000900801bd70064b080241ee98800da8316bc00480817fcb00075480580815295000144808c01a0b404cc080018500ac448050284ca4001606e7d800381066180016603894006208022db003e988016049e6c000c0800dab2e0e0c801a080302903ed20807008006a39a77c0803208047ed005d5c817e08000c503a9208060048d2000561582b4002e08016af01ba08806e0800c912d2b34800402fb2c000e0800577017558807008004cf004d58802a,
  0x54c15400520800029d16d00803c0908e800062c2be4006808041f9049184803c44812401800835ecf0001ac83101620fc012e02f49800060800b8d00814c80643b6064002a45189000140802e1f011a98800a089e9a70000e48012770790008a01b9b400ea080008308006b903d27900020803eb90052f4801c08016190160748044080189b001acc817a030c10000a08002576092048018032e2c004408bccc001c10a91c002a0800067080009d045b2900302a50280050029048009605ff7400420628e80004514f80000c06ce58001e08018eb00a79480360b4cc000060fa2e40032080024b29a3b0800a1e470400142e5e3c005808000670eefec80c8080027701e94480ca08029470099c0803203a034005408023f30079fc8076087eb802f4080416b0004e0801a08000ef00f04c804608072710152a0809c081fb7f0000788080,
  0x82f43d000138802081da08005a0828ae300017c805208001cf14595081700381d000160b3c640048080257305d894802c080021d01cc0481960851d030003308416080083f01831c80160ab9d8001208002cf30b484800e080191500abe8802e080000d0800287146965000c4cf68c0078144e6400080800527012d5480220801a2106cb408170099c547000020801c0800059080009516fff900aa08fc32f00001480a801ba54000659d11800180801ec70525888052080083301101c801eb00bf80014c8ec400070d0506000320804e1d006b84802a01c9d8002263b034008604b0b8012c0de380006a0802351006564801a0fbf9800fa4498a40218080253d0010f480902029cc043e080c780036085a5590000ac802e132630008a0c25d40024080078b0c6aec80600b589c000c0801b3b0035c48008286324004602bf20002c0824daf0005488012,
  0x23f0d8010c08001f308002bd017191006c08004a30f9b28803e0800b93001a0c83180808cad00043c8004085a040128080d23b003fbc8088046dac00e402714400145d344c004008039bf0005348014081ecaf0017e4801608008050f4aa0801a6ab544000c08a302700001c80340806fa301ad6c8038080167500b0cc81d455cf3c008e4e6b2802520a4987100000c80382a50bc000a060db0000e024ba4005408034d30005ec801608006530041a080480b0d9000960800083165324800808021410042f4803608012bf000c988010080029564e678800c4e9ff00084396648003208c07e1000094812c080011b01167481f80a1e0c03840806b2d0002148046100005316f758802cd130b00012080e74900026c803c08004c702ab848034080a8fd001ca4802402562c009802c4ac0066710f68003a2f010c0036080014b0baeb880240804aed001fe080182e4a300054,
  0x8006d33bbe1080224b0bac002411da8c001e48208800300801d210ad568803e033d4c033c080820700043481da08f4db1000020802e080017b0517a480142f0da40016080007f02e590805a0eb01400b41105bc0080aeec5c00288bf8cc001a397e50001008039a7012b10802a08002f911b914800c0317640042050280021c081260d002e688084080035500ffc0806608007c9001f5c8008c66e2c00fc080cd9f001ad4806c3cd7cc001c0cef04004408082df007fc4806001a3cc005808002d708008db005cad00b40ed504015c0802d4d00c06c81b60801faf023e68809808007bb753de880340802627002f4080140806a7b004fb8800c0852d39000100801e06be94002455157c007008003b946509c80f80800905679b5c801808029bf005324800408007e108cc6480a48bfce4000a03fb5800080b5978001e080221b0099d48058a6fcec001a,
  0x6fc4bc004408026c300ed0480de11d8c0003c6d6f28000408694000140815f8003c08009a300b5608024129a580184bf223000740800d3d00c5788226080102100fef481e60801241062430802a0b13cc0020716a94003a08178bb0010f8800861316800720832bc30000948004943014001a0b2ec8003c0c5de0006a7b02dc00140882d40030057b6c0034020cc40030bdd584003897df84003c07fb1c001e182bd8008abf0fb4024608001d308003e500d19900b204aacc016a0854b7b0000808010cc8ee0004a0b068403d833b08400ac080118d37d214803609e5f8003c0800b3f2226608008080090700deb08048db2b400004080038f0050e8802a0801ec701523480b61533e800340800be11089f080360806983020ab4800208001a508006230119e10048080ebb7000170801603a1dc001a,
  0x2127fc002c0bdb0c00b40c819e500000481c6c337b001020388ec0002080c0b5001e388010080009d08001f30ced79000e08008f5004b9480b48cad0400a0049044008a0801aa700267081b2030cf40018088b47700002c80de080166902c60080220da10c001808018490018fc800608089cf00108080144007c800540f0a900064080971500e148807208010fd011fc4803839790400284ae6bc024e0714c801680df80800060806a87000e2c809c2d0b5400be08000e5252948806608044bf001a64801a08004ff0253a8806008085d5000e48807208000f107882c80640c3f0c002cc10c0401c80bbff403102e4484000c09a8fc000e08037df005cb08088085112500006080129f329400060811b67003c30801a09f8b4000a0a3d88003c0807781001650802c3e00980100156798029a1f16ac00e408006df02fafc800c,
  0x809b5100f7848028080b5a30008048006080b609000258804e03d7c4003608033410009c080120800b5107775481e8217afc00d61e35a0008a0800b470894cc8018081bfa9000d2c80081a96440124080694301653c80f0080020b00aaac805a0807721001a1080065ebe4c002633a808002e08043ed00206480120801bef001ff88078412fc800800800fef03e0f8800c02d4f0002e18ae54001a08000a301be80801e485ffc001e08003350121b881e016196800a00800161b57bf882ac08001b71b3d50811c0816c87000d18804660a86c001401e484003c06676c001c081e79700120c80022405f0005208b6f89000054808c080acf70020ec80040805cbd01830c8002acdcf802a02dd538018c0806f650008f0800a080121d0019d4800601f290000627bab4003008013d9002d5480025b0d60002a080078d1a569c80101bf174006eac5070033a,
  0x8065c00e808e443100003c805a08007ed03d95080020804681000cec848407bb94018c10bb940072080e84f0066488032097d5cf00001c802a08001e708002ef048df1001e080bb1f004a9c8016817a58005608227110002cc8004025b3c001a12718000420b6f3c01267b053000160801615000bf480a405ecb4009c08000e9016db4803408032290010d48078036b7c0078100004733936c829608001b7d3e6d0804c08126d700016880780800f53004128803ed7b804004608004fd053d008020170440001c08004a300cc18805008602bf000058801212189400e409a1ec03ee080071f006a20801e0803e81000f54801e08001d30800397022a29002408aa200026080049d2a4f648016080010d68f538802c080074b031b708004d887a8000e08169df0002b4805a08026ef0126f8804e0930bc01746489d4005a0dfa80022604d55c017008014e7028c1c800c08036cd0004dc800c,
  0x8000c50189a0803c0801c450e42f88006038ddc004608001391c4a908182ccea7c00541d6594000c080020b080055d013aed00700803c0d04f98c80ec08087c50010c481380687a401e4083683300005480180d737c002c0809995000a0c803a080158f005be0803e0800bdd00364480c408009f73ec82c801a0802683086af8804c0802735046b90806c5fcec800140807243001a30801e183584005a08c0db50000208192080019112550c80c608009a941db9080400800647002a9080120800f7f42b2748090080156b000dbc820c080060d0042ac83c40800f0d01133480620838cdd0000c8801e0800b5d0023b48004080016708f0c48012123c6000b4093fcbb0000188006080385302829c8056084f72300020080120808425000404801e080179f00656080de0b7fd090000048036032b58000c083ba4d0000a0801c025f98001a08017f500590c80580801efd003e0480420800eed19e84080540801a9320899881140c3f30003203da74003c,
  0x802e9701dc688030603c38001e082fccb0000d4800c01a504000a26f1600066080380b04bf54801a04f22000640436f80038084e5ad0000b8816c08002dd129690823c0802f51006e7880b416d05000f408001af05e8488224080f38f00058080784309d0000c0800581031388807c08005170085808038081093d000bf0804c19a89800d22ddb24002a16de80005c081f99f000d8880040800119030e4080200800b6f6d3a808160080224f0159c0807a0802861000d54801c080028101d544808a080002908000c5416b8100c20800641b99b54804602f4f00006051d74002a02b3500038047da0011215762c02900812671003bfc802a731b580058bf9f5801860965ddf00000c809c03369c0060403314018e08002ef04e508816c0698a000264e36bc001e0800557003ae8802a08003df02896c806c085843300026c803a8588b80018080038b3547f88014,
  0x808ad700308080340805471000948809e046ff40148081518d00021c802a08002b30269b884760805441006364804299d838003c083b45b000050801608001671a2fbc801a080028101add080701a4c30001204929c00140bc9c47000004801e0803be10045c880b416b62000220801a6b0b6e74802605cd50002813a100012c08008ad002c88827004465800f0087db250000a88026808b34002e0207c00042085916d0000848032080170f002b5880100c39d8004a0808d7900109480ba080128f0066d0801e08ff0c00a80e394400820fbca0016a08116b900088481440852d590000a480183ee1a40016080001f080031d2895d9001808024cd074bc88006080036d6f480c801e0802ae30213908050080056500d0708078732da001980b9290007c080f50b001398834e5b8bf40066080201101905080126d224c012608cf0fb000060806e2a91b4003a080f7810008708014,
  0x2a1a402220e30580384080522703570083660968ac0050080003b04e05c801808005cf0c28fc80541b39dc0024181e5c002e080004f080035b17581900300802f0b002a78801a01db04001889e77400100807ea7000b94806208034c9008a5080068d38cc0018080059500509c80480816b950004e480900800119013bf4802808083d5000d148002080036d4fa2908016070fa4009e0800233ad68a88034080017f2b28a0800c0800683007338800e491b2400360801a2d00dcc08070080e101000420801409ff86b00000881e644ed8c04180e08d4000208004273c67e880360a52fc005e08022750959d080fc0800eb1205b488008074a28002a08004930094348084080e287000a34800608030710012e08006621034000a08005c9070e0080a8584550003802ac400006274bf4006a08002ab6a2de080b6251e9c00dc727b5400060b247001263c20c40032,
  0x23eb0000e04a89c0064be6e84009208004bd00bb5880180859d110000b8807c08006df0836a080023ca85c001e0801e250b2a20800c5ea84800940800c2509cea0801208087dd00024c804208045f50363d8809008053b9003678800c32a000003e082069500069480fc46c46c00280804aef00a56c8062809ba8002a1ca99c0438422bcc04b0080cd3d00158c804cc046bc00180800a1f0159fc801808001b7080037700ffcd000c031d1c001e0800955432c18802a084aa4f00027c80380c409f90000048046278c58003c080038f01bb4080ec17120800047088a0000e08002f504960480700e1e040006080006b08001d3049f99000808012fd0528f8800c0af2d000781084c00004021eb8001e080118d09873c80900a54e4300000c8042080d48d000a688018046098005c0dc3700016025ac4001a08002f907a6308052080049d080062b00387d00300445740060,
  0x35034001e08001512f2ce08098080002908001370868f1000c0b0c3af00000880120800c1100145c80c00804ee900078480060800e2700327880160aad3a300000c804e080038b004ce0803e2137dc00ba080048b0b3b10801008002f5037110803808026c30044208070080008308004ff03654100f6d1bc8c0048080013308003df00c33d023008015410099ac813e0845d4300036881b41c1a000080080b17f00a10080deb75e4c0298080092b0047648006080368f018228800e2093e400160800f592cf4c08002080035900f32c801608017230f2130807e0800a31009204801402632c0034080f599000114809c083ef4700006c8038080061f0073c480180418cc0006080a3f100652080f608298b70002bc80821068f00036469854006015c87c003c041064022e08001df01485084b6080011501fdac80562a72b8002a0804645010c9c802ad6271000420800f430098e480c601c8a000640800481004e78806e0239fc0016,
  0x83f77f0001508020d9aad000162d27b4005c0bdae4006a080008b094ae8802a15b2d4004808bc33300002480620800115858d90802a40550c001c080e1fd000174804e080034708006a3004999000e08057a100637c8136083b243000060823607b2b4055e9c2eb8004e0800985001b04800a0803a15000be88006030bac0036080002b623a308006447f8400200a02c39000014801608052ff0003a8800c0518400008088930002a05063c003008002830065bc802808003fd005ae48026080120d0042e0801c369af800787f92180096080023b0145d480ae08001990a26f08044045718001808004d5005908800a080226300150c80c644bc98003c0800b570028e0809ec5ab5c009008000e9080024101837500101eab54002008089db000a54802aa94e10002841e98003e608981c00e2626610038008aad00028080006b030360801a0800443007c4c8028,
  0x80690d01f21880601041d8007e0803cf10026c4801209df68001a0800443004d8c802a0800aa90271a0802a063634007633702002a808000c722763083040800a9708cd78801a03fe5400220800167b51af0802a0fbb7400380836fc7000154802a0de71800a208036e300628c804c087dadf0000b4819a08005950438288048d91fd8002a08007c9107cbc80040803bf5023c4c80780802ec3002bbc81100806d4f0032b4801c01eccc00500801d750026b480160801f01046848805a06d16400540805b87000c3c80f608000f1072ba0802a08009d902b4dc8006081cc1b0001808014057c680010206a18006202e924002a08001b7017aa081cc080d5c700379885000802c390028b880a8082b8370000e8803008006f100d688801c05d36000360800305005ed4800c080037308444480080800455007e4c800608001370155008078080199301c4908052089834d0000b480e0080134f004514803608018490584c08028,
  0x4c778004608053ef000ad48012031a88001808002831bfd9880800803707003bc8837c0801a6b0c612080240819f150001688026b9cd5c006001c59400362cad600250083f7430003c083500802d9d0090e080160807baf0014dc811a2ed04000080f49700012080501b008f8c800c08020691268e4800a08000c514da20801e06a89c0020080025108887c801609ec137000018801e6ea6b4004408002ef024934803a080006708001eb0a4101002a983fac00b441a69c004408001f30188bc80120802443039d888004330e100050747730000a816d740074a7db5c0084080052901e01481b623d280050a2702d4003c08001610332cc80f60a42c63000008811408021a1001220803401d1a8002a0800edb0107f480120804ce100990080060a3fd5900000c801a080486b0013c0800409739800600800dc700aba88078080bcff002c28803602ec44004201c57800a8,
  0x33b760004e0800977028f44802a08013490013b0800e9c841c0058b0e4f400920801afb04bd40823e080069d02eee48020087d9c002208008db00a5c0802a080013701fd4c808608003d140b9e0804c084de37000258801231184400a20801acf009ba0837e08223c004e0809fa3000d6880f008cc88d000018800231cd840042080480b00d52080480998977000010803008101bd0005f080220828c7900018c807498c16400840800c2f01c5c48024080b22d001b748054091f0c018c0b224c00b4080fe1d005e84805208263150009d88036027624007408001a508609c8070297a8c022208007570c62d0802c025fb8000c08002870ac2408072b3416c0046075c900056c8e93c000608019970011f880540c9530009001f6700088049ec0009ca0def8001408013ed008f20800a080002508001b70b9ab5003608009e3049560806003eb20005a2445b4007a,
  0x709e000f208025ab0079b4812405e5e400500d916c04500801aad03d3fc8036035698000a0c32f4011408024af005574804205c658012808012410039f8801c080451100054081e20801a170141f4803407ca7c00020800713002ef0804c0dafe8000277aadc003a01a400002605a02c001e09f598002e08589eb00006c8080080210d00077c80960811449000cb0801044adb00038044aa00046080179b0d0cec8042080001f08000e90986710044080033502c75880040811087000fc080b40800c25001e1880781fef48003c0800841032bb0844c0800eef284a088096092b9a500001c803a036a38001e08001913ca974800c08042b500467480209603bc005e04b49802c0080b7d300738880b40805f4701718080a8bcc230005a043e2c00460735f0002a7eb334001e08000a3108ea080ba95859c001e2ee51000147565080034,
  0x823383000500805e08001f3064c5c806802983400b4068abc0138080878f002b34810608000d301af10803e1434640004081319900018c80060d290000080aa110000c0800f6b002bb880240801c3d0016d08064080afbb00bb08803608045a300060c8078021e7c00360800a1300720080560a5b0c002892d0540030080bb970001bc805a043b9001ac080003b0800355144d59449c080010d08001bb152ca1007208005d100a584801e0800e1d0696c08026080496300104c80d80801543000bbc80280800f5b0028a4802a08000950493e0807a0810b9500572c808a08009350c965880280800593172758801808001eb1913e880680512a800b4656f20004c080130d015708802602ed44005204c3c80014050b30002e18f5c40026080179f000cc8800478e280000608105a10005048014081a80d000c64800a0bbe48002a08003fb7b0da4802024472c00240815f4300010c807c080003d61c3748102,
  0x92f92f000024800c1eb34c00660800095024ff080022f1b8c01da0803d75014ee882fa28a17c003c61c024003ac638e80006584acc00060800a211f5cc080120cdf5c001e03636000a4083480b00015880280805d470018a8801e0800e59001d64810e0bd9900122080147502629482a618e2a000166b19840038412d5400820801c8105a84080240209e8005608041bf00c97c803a057e58002ad2189c00500811ec900134c805e08031c70005b880860800b230061ac81000804d3300077480a4080127105de0c81720802ea3000c908074ad825800be080be1500260480180500ac005673187000288236e0005020e94000100800493041fa08062839a4c00169140100050075c1002f208da5c011659cf00004c080264b007f6880561aca1c00460286b000604e7f50004408040b101d4688174,
  0x6b9340042081773b000150803808098290008c0805a080006b35a1c4801608011ab2713e0800675729c001a37f720005e081f2cb000444807e02d13800800800d2b6aca1880240807bd30002208016080016f0c885c80fe0800e09001058820e08012790914c48102046d88000601bccc00120d4388002021ddf8002851dc38002c44fcc001ea0804b65005e8c81be081fa3300013080c60807e9b0019fc810e7e68f8013c02ce50006008038530047108044a11998001219dc3c005e08097c3000b28802c12235000360805c1d000a9c803a0802d43024bd0800808c985f000020802a0d906c0046217500002a0803b2d0067148062095cfe9000028806463e8e001340800d8d00212880fa0800959015a14809049709400202ab27c007e080fdc9000208800c080254f0428f08058080002f19b36080500800427016d00821c088326d0000c8800403c0c00036,
  0x803481016f6c80164661e800080300e8000c080032b00b5f0804e0800e5900512c80942db73c023a099d58b0000188074166c70001008038d50008708210021c300222cfb16c01f20800595005058801a050e9400d24c0eb000460803c53008754800c01b4a40032734c18003c08003f50066d0808a188144001e27b5c00006075c64002e0802755093cd88084c76cb0002604dddc002a080827b001250801231d86400ee080cc890016b0825a13ee44001841095400300804f3f0174ac819810000650bf5548070080018d01182c801208000ad0407b8800e080049d4202e480ae11114000ba381e3c005a0807c93000358827c59f7e00174080a6ab000478802a080160f001a748010080062f00468c8090080a10f0001748018086999b0000fc800e08057e5018c2880100897b77000018802408b110005a08000711b5ebc80ba1173a8008a,
  0x81c4470001a4802019fef4000a08001190a6da0801403f0b8002a08022db0ccd54803c11f80400400801d7d003f9c804207f1b800260800ef902ba54813e7b29600142092ab4000824b4f405281b8d3400228270e8001408003fd00e2d0805e05fc4c003e08028c1019e388034031f500044080094d17bfd8805208021e509f39c815608010212cfd48806c0800083080020901da01001a37d83400720800295005858802e14e9ec0056080b4c700016080240809bbd004df880222b991400540859def00018c801408fe38300004c803cadc5c40036350060002a42157c00460800eb706d2c080380385900072af449401261ca1e0020208029f3000bac80ce0fd580018601b764007e0800337005be880243b9a7000580800175044580806008006cd399b4080ba080121d0071ac8002207ba8002e08041bd001e5480a208006170e17f88032,
  0x198ccc001e080db73000198800293aabc00040805deb000aa4800802ba140010089309d0000fc8036cb2830001e1cc6bc001208018fd00807080182f57a0003608002950094ec80380802543001ab4802e29ac48004a0803be1033d1c82ac08385ab0000948034080c473001be480180802063038cdc800834988c00460802a89030e888008080007108001a3118709010818719800f608071cb0067fc80282afd8c00540800c6d029ea4804e08072a3001578805a01bedc021c0517ec01640801393015d6c8168041dec00640817371000444801e0801499003360804a0800bcb005584801ca936d4005c030724000608196f70001d080ba25e8b400ee0800125057540805a03d134002408001eb080040f00ce9500540803d3f0183cc807808102370019d4802608000170fe92080b8080d2f10004508152157e1400e25a9708012e654e740160080402b0089dc8024038a3c0138,
  0x88604007e080023b02b5b880de43ec5c004e51836001b4080dcb70003a8828ea3506c000208011d10051b880280805c4701c9f8802a06f86400627b6bf0001201d96c000c08001994f2e8c8084080f01f0001b481fc0801faf04ccd480020804aed000a90801e0c1c947000004800c0ae854001c08002bd00c0548008116b9c008e08d6a27000048805c097f0001020d7d74004e08b750f0000a080040806be1005ad880240800a31005730802a04730400de064e00001a2d6a0400d2080042d008f48801208059ed00b15c804202c680003635641400040a5c2400ce01c9f00046087bce5000024808c0ba50c003cd0bb2c007008099cb004074811643e68803f6080177700fa54804218cd48007008013c318517880480801a2f010c088038cd7908001823bbe80010a5b6b8001e0800347080055100a345008408008bfb8e53480a8,
  0x8011a100b2b8848c7cb3d000a20805381000c448016080d00000c919e780062069c04002880fa3c009201d21000d80a7b0001a240401c004e0808047006ae0807a080b5870057d48042bbb7e8001e139cac00166444c0008a37f6bc001e08001610800281023b51002a31aa9c004e080007f47730080740801849183f98809c042c2001f607134c0060080007108000df3730a500aa070a20038a0901d3d00001c801c081690f0000fc807e0800607006468800202047c003408009ad008c7c804e2efb300036082ab350005f480260804ed7000ab880288c7ca802c40801dd7008700805c61a0d800580872797000168807a0808927000364800c035dd4002e08017a500249080360802ce100246c801205d7200006080151731332c802c080074b00dff48006080041b1df6908022080263b004f2c80d408038e10009dc80100806901001554800c088308d0000cc808c,
  0x96970001e0801e8f043ce481b4080250100198c80083dc9c4000a0800827069af8803c080035f008a30803e039bfc0034abe9dc018846c31c007c227724003c080189b0afe54801407552400520800c0b0014a0805c097918006a086afcf00008480148430440006089398f000020807e028ab40022080094919e1208024080176313de6883360802a1306e1b483d20800277007a58800c081141f0004508030080025f01ea508020028270008402a868001208005a70af714800c0800dab16becc809a08180af0000a880ba08008ef006c6c8044080a79300034480240802f75016c6c80040d880400020814ced0001a880960800a99002fb4801e08000bf028f6080221fa8a4003608006f1064170805008004cf002fb08084082242d0004b8808232cf64002c0723f4001e0812f71003e908034ade2d8005439456000547fca5800140800b47075bf080f60bab0bb000004810e,
  0x800025080006735d6a9405c0801835001ff0802acaeaac001c08020e701d58c8012080061100bf40803009942000661afff4003001e594032c08002830a18c481300800b0300e244804e0800815559860802074c4a0001c0802a9700088880920800f470186bc80a208001c11010808364080032bd2a9f880060801f390040bc801808001c198f82c800e08064f700d460803c08031190799b88076a5f12c000c08a763500002480e607ca0800240ee99000700816e070002d080a41e53f800ae4f1174008e080394d007cb080f00802acd000e10826c024428008a0f6f74002408026dd0305b4800469b3640048384dd4000208003050290808082081d49b00009c801e08003350054c080480886b000600dd310005c0806e450008d88168182ac8037c080007f08002ef0450f1005a081863d000f84801e08003cb72618080b0080007108006850208a1005a20cbdc001608000c70f3240802008055e70133008078,
  0x81d9e900065c8012284a88001caf2e7000d808054d1007860804e7fff5c007e0804e370114a880021b538c0004324654001e080023b0fb34080440873615000068802e85e324049e3f60600086581b7c0022887550000c5d2d4800c608010fd001e0c801e0ab870005401f4b8008008669ad00002880160807d5300651c800601bed0002c17e4f8000c08005c9234ee0801e08019a9000c048024080177b02d8d48030a8f5140018080154301547c801c0800e1d020814800e20d818009612ac240030080317f0006ec80480807bfd0057ac82520800ce335b79880540bcc30009c0a5f42d0000088040080026b3c73f880c8af1b8802f842adb80012d8228c001e0801ec10007f880140831ddb000050802a10cb140066297310003608000ad08000b32e433d00c022045c010608c12c10000188020080cc8b00797880400800445503c888048,
  0x8003a108007eb005179000e13858400460800e590034508038853d200054080e8db0003588004080275f008d30808008001d30306b0803c398e8800281771680030081dc80068080926b00120880b40b5f300070b7d05006180800be904b18082941212a800da0c7a5c00060b22b80018118b98002e077db400140801b7f0047e4804004a16c00c602ccb800780800eb712fb88800e0800fd90953548012195b4800100808477006cd8800c0800737165210800203373c004e0807f6d000230805408366800123e8f0c000a080834d0018f080260800137080047f024465006408436270000b4808008002bd04601c802a129b480048729898009c08008e9009940846e21289400dc087a10b00005480387ce88c011a49cd9800cc08003df00e53080940804a4500c168819808002650680888050080e8750030e880183f2548002801afe80026,
  0x88f380194030bc00028cdf590001208020c503af5c80480825763000084808c080fdf3000164802e4219f800600800be1002388805a8404bc001e0545b800d808005777a2c68834a082ed9f000b14802a3aee00004c0800029066fa881c208000e504d6ac801408ef20f000014812c08007eb0060f4803c32c4a400ea08009ad01a758809a0ceebc001a08042910514d0808808028bd051ea0806c624078002008077e10002f88004047280000e0801583028ef4806a080e893005f7080ea01d2ec001a0213e8002e044a0c002c08019811f6cfc80642c95bc006889cf8400a2080e1bb0001b880de08001f31457b484cc0806ee90004ec801208003014dad808068088562d0001108024080011900e8e88088083b38006e08c9b4007e080025f1f0b80802803ce10000e060d0c005e08a0a27000018801802a61800c6078ce400080808945013184806a,
  0x8000fb0800175011131000808000c708004e101a801001c080191b0030488086080013d020e0c806008031a900e81c800a08001c9080028d008e0900023c226c00060200480024080033d021ef08030080078d005d1080289dfc2000260801091172564800a08000e308000ef28578100b607458400160d543800082a0098003a0e3f1c000c08027e3016eb480120f07080080085838d0000b8809608005e74e2c7480220800035082968805c08010f10467008058088b68b000090812c07231801ca0a1431b000014846809872c009c08606d90000bc816e08003352a3280808408054c50312c8804208005f308008bd002ccd000408000a708001f702541d002657bb60000a0850d40012081c54f0014b88018080d289000d38800c5389e0005a08004930b23d480060800dcd21336080080800f0b00a63080ea08146b900050c80a6080260f09b1f0804208016e50009e48042080465d00afc8806e04b49c00280800b930071ac801e080103904e0c0802c47f8180040,
  0x8001b7013498803a080016f04ecfc802c3c33bc003cbe2d6c004208012cd0494b0802a12648403f03c10c401b0aace7c0028280000535c904800c08003d107073480202ddb1c0004082121500009c80320805bc9015ed880840801b59001040800a080280302d6cc802c080079f02fc4480280823d37000ad4800e844e98002212faec004e080002f080014ba1b0f9006608021490c1ecc806008073ab000fe48060d5f054005abebdf80006080063d006c0c83ea080006d3e4408819a0801f390013dc8058080015d99717cc00e01a12801140801a7b002f80804802af1002fa167be4006408008bf0df0ec803805a85c001808047ed0037348060080010128765c803601e0b80076093642100000c80067f86300006087b0d100006c80427beee0003008029f300a9808014238c5800824de7c4001e0802e79006a3880962e21bc00865a9e60040613eabc0462,
  0x800e1d124b98805408142c9000c70803602eb340024020b6c000a0801c8b00dc68803c08010850017108090080259f009990805a08000ad01643480b608f4d0017408045f5000428810e11c15c0042080319901c7a8802a08006fb8d7d2c803405ca3c002a0867bbb000048807e3e664c0012080088306d638801e082a1850000e482a011baac01da0800af32e1028818008022210015d8803e23b14400360801e170052a080060808d01001b94815403d5cc004a0a067e30000088022080664701bc54806e0801db30084c8800469a530008a097cd4002a0e9ad800801bdf28002225a46c000e08015490125f880ac08004e106135080c80b7e80001e080018d1098d4800a0803dbb034cb080080800653008d208024042da8003603467c003c01a804005404b2ec03fa0829567000078800c0342c0000208010c100d0b48010080083f02d7bc8026129250000c,
  0x8000a301c1c480200800eef00505c804206ab38000c01cac0001c08d29b9000018802a08007ed002b5c82fa0800595288240800223362c004e5e6ae000060597bc0046713598007a02db2c04323aed9001fe081fbaf0001ac8010080033700e7cc808a08007db1cb480802c08001bb059c488010080763f00826880361ae2840044080556700599c801e0296f8000c626a40000a454a9400240a31dc0020056c0c002a084b1b1000110803a01b68400300806b93009414801e080202d0309c082de51f81400240adec400040808e7f00108c801208108f50020d0803607901400080801a2f011cfc805a080fe690013a080100246c0009c01d5c8004401bc800028080790100e250850a080009d02cc4c80e4554b8c0086953618000608006df0356248040080161b0186fc80380a01fc7000014800c02e3e4002a080177b06c8608024,
  0x81f8b90006b08022080013d029a848084080bd170003fc802a0817851001dd0805008208210000b080288867a003c80a0ff00162470d9404680801d5d18485c800a10ec7800083cac58001c08011f50cee208018194d900002197884004072ff54002a15286800080800fef0f43188010082d6f70003a8800803fb78000a0849ff100006c80243a4c1c0020025d3c000a0801e250151f880c00800b030067c8803c0800371098010800cb1877800bc0803437006a60802402dcc8002e197e4400540ba2f4005408008712f94248012217938000c021a50008c0801b651a4248804cbb42800074059d6801ea0cdd64015e080775f007658834c07d8b001b008029e30d917080980802c390010a0801c080139f029388801408006d300d480802a34f66c00d0080154903483c80180800617005ae480302e75ec00140279c4001c,
  0xdb3060000202c45c001c0804bf100d86c800e05c8880016083321700018c801a08003d104215880cc276a30007e18f6dc00160803b45002dd8800610326c002a08002ef021e58801208002a1cd6494803208c6c01000040800a03e0ac0018284e2c00745efb34000a9d6680001e0802b8d00261c801808001330226ec8006439578014a02a4440068080094f6d6b94812c0802add0071bc804e08035bf003430801608016a900246c806615c1c80018080001708000290d4bf90006083ee3700015c800605b590004ab88ac400465179b0003c039fd800c20800eed001e1c8034086b8bd0001a48512db989800480806839004538801e080017f0800223083d4d0022080163d0011e88050081badb0007b880180821e2d000aa8801e08ab99500001c80a60eaa200012080c0310005c4807aaa61e80024289100001603b9dc000603ac980084080684d01eb408068,
  0x802eeb00c66080020800151019aec800a0ac6680026081e3550009dc800a083a28500004880740801df900710080545b24b800a2cfd8a400a008007f7001ecc804eb757a800f80804739008e588022080074b01e42c80360828caf0001f8804a0806ebd01b08c854c08053870026b48078024c14011a08074b10013d880a008421a9000528803211c6140084080b2bd000a0c805a0e8a1800100351480006051b64006e092b60002e1617b4008408003b90748d480202b8ea40064080071300ebbc804e027c48006011f3e80054080264b000c90802a1aec7400502172f4000408002d7080062300b55d0038081e5350016ac831e085928057a080028103e574801ab77fa0001e08024bb0037dc801c2a7e3c00780d3adc0032406a08002808015970069d8801a08007e1001f1c800608956710000288034080029500ff60803c080285d01585880200803a6d0061788004,
  0x810601001fec802c2ce16c009608004c108005e7003fa1009608051e300049480647c961400480804945001a7c804414c704003c08001e703f11c80220801d3f0014b8800208008db4c8f64802ea158d8004e7d93ac007e29a1e00072268704004803d374006624966000301098c0001e43ba5c0054080166f002b448006080ebb1000e10803e080010d01109c801008cde4300008480d406d7a400300812b8700250c800608ba0af0000208072080029301501c8052bbbd6800081e8fd8012c0801ff30173f081a4026ab802f4083219d00010081500803be1000820801c0801e9502c89880b008003b30555b8804c083b7610000f080083d256000280819edf001d708024049a88001e059c3400540800fe9002cf48036262bd80080080172327ca18805ad7855c009aac119000240de828006c5b8cf000485b536000c602c46c01da,
  0x83aeef0001d880040803eef00102080c61d0844005033f02c001c0800bfb00a9a48006080071f377bb0808c0801459030418811e08033ad00317482783b45b400f0080230b03710c853e080023b11edd080382376200030045440003c08181f70000b8800a08032d100e2ec805c08004b12a5bfc8012080018005210babc003c0805a13006d74800808000ad023444805e0801231036750802408497fb0000488014080068529060080045deda800260825cf7000154807020625c004e08017ff00e3d080180800cb9015000801a080313900538480360803b89005ce0805808002d70f4b3082f0080252700107081c80807591000dc0800a080e17f0001a4859a0801f1b0094c880062d30fc003e080152933a190803a08002f51ecabc803e080431f027680804c082c0270001988006080179f002bbc8042263b08000808004e100c9e8800c9792d000d008d5d1b00003080240787c8002608210a10001dc80a606d1d00006,
  0x54c8c001808090e9000b0c803408211090001bc80500968cc000429193c004a08a9e800640819c87000090801a227b5400fc06232c006691d6a8007695e41c00f8080428900085481960800f310254d08164c9a478001c03f27000ccbef51800a206a4ac00ea394260005c735848001c354c3000b00802287011890809c080044f07f7d8801e4f1a8c007008041bf00066c80ce4d1c20004c0572e8003208046810003f48028dba29c00a4acdbe400240800737003704842428d4b40176020ed0000485c878006208072cd003afc803c157f34000408017e9001254801e0944e8006055174800360824b1b000bc4800e195c4000480800371051d10800a080188f0025bc8080177f1c00dc0b6d24002408002ab0bbac480240808acb002c4c8050082c1530006f48058111834006e,
  0x80c0d9000fa085500e40c0002001c10000880800925010fb0800208031030042f4801205ef18002e177ffc004a57b8a800460807e2900b37c805408036d10073d4803c081b6dd00009c8002301558004c080224f006db0800c08058c7002a48802607f27401c008006170482dc80c8081921300041c800408008dd00266480441eb0cc000c08004070d65148024,
]

theorem S0 : RSFrame.seg 52999694000000 52999694998004 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014141440000411454411514511514010555545001455451454514515555115551115514555555555415555455515555555455555515455514555555551554555555555555555551555555555555555555555555555555555555555555555555555555555555555555555551555555555551555555555555555555551555555555554555555555555555555555555555555555555555555555555555555555555555555555555551555555555555455555515555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999693991808 0x0 D0 7665 = true := by decide +kernel

theorem F : RSFrame.finOK 52999694000000 52999695000000 52999694998004 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014141440000411454411514511514010555545001455451454514515555115551115514555555555415555455515555555455555515455514555555551554555555555555555551555555555555555555555555555555555555555555555555555555555555555555555551555555555551555555555555555555551555555555554555555555555555555555555555555555555555555555555555555555555555555555555551555555555555455555515555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999694 * 1000000 ≤ n → n < 52999695 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999694000000 52999693991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999694 <= b) (hhi : b < 52999695) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999694 52999695 RSData.cov b hb hlo hhi
