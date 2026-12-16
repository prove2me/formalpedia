-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999591
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:24:35.78817+00:00
-- url     : https://prove2.me/submissions/36ffdc18-2553-409b-849a-38afef194626

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999591. Every even n in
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
  0x8bf5a50000308050080062b116ef0800c0804bbb03e068801c080023317574080e6080e9ef001bf4806008011a70d7c84802e08012d112043880440800427039370802408474530001e880040800acf00d38080500801d5d005620807e08016eb1482ac81aa04a9b004500950f000100800f0d04ca70801e08349970005c48086301778000a0fb064009631b4c8005485bd20004e01ea8c013a0f685001b6080100300325c80120800313336800803a08183bb0018cc8038080546d006014804008006d900555c80140805da30062b48078080cd3f00013c808e080035b0149888048080008b022bd8801208140530022ec805a08015f7004b00802a080195b000f9c801e10bf90000609ba0c005c080c383000adc800408025f90011c480180804e37001494800c664b6c008cd18b5c004e080607900230880dcad3eb00002080bd0d0001f48028080d957000ec4801e082f95f0001e080b60255ac00704ea7ac15ce,
  0x816d350014fc812a0805e2d0004b0808c0205a80018080136d0054f881ea080083302a7bc815c08012b335448c80603ff1a4001e16554000065178b40008080247904c334801e065fc8003a08002b316641c803e36bfa8073208021c10653e48024241d14001e1f0f90000a17514c005c08014590017b4800a0800a4978489080028b274c006a08004430034f88080080403f009b08807e080486d000404801e93bc20002e08020e7000f3c80620806e89002600801808001b104711080607009f0001608074b700021c800c080dbb90007d4806008000ad08001a306252d003c080017f6bd93c8042303930002c51bed80106080001d0800139593a6d008c08000a703ec9c810c03f99c028e0e95e0034e22ce24009295e9a000d6082899f0002f48002080cac90007d08040080972b000f9080261985440028045e1c001a0805507004d20801e08017f3001384804c32c1cc004e,
  0x3db4400225d2058000e081f6f90012f4802e0812ef5000360801208000df0130bc80063c7050002c0a3e1930000088034080144d003090808c08000bf014008805e0807721000c5480f60801433001350808a02e584004e080062b0452408030080421f00036080f0066c000222080151f00581480620f7f18000c0801ec70007608036405134003caf3d6c00de0831a1d000140805e0f429c012801b3dc008e6d72f800380839c890000e8820e081272100051c802c9a77ec007e0fdce8007691266c004460836c00722adee00024080f115002fa880a208002ab00bd6480523287d0003008b1bc30000308006080015d00ffcc8036080014b0800293022d29001e080b9f90029dc80c60801a350031b0838c08219a700008880a60800119144b3480ec080023300800c803cade7240036022270001011d69000020800139acba1c8028080017f0145448008047d740084,
  0x802fab004cc480240802a5f00f1f4801c292044002c0b657c0066027730001cd9246801700800815663398802a0acf4c007006e994001415c5ec004208286d50000c8800c080bbcf009680805a7fd734002e0805abb00045080420815eb7000d14826603d820045a08000bf154374806003f0e4000e74573000ca08030d100c4ec801802ff34003608025e1006de0801e3158ac0044080080500402480161b2e50000250355400580a34c400922293d80082085e22b00017480380d9f9c00120843fdb00040080100800c0b19e8a0806808006d3074ff0801008001330127b0800e080b0e1000a2480420804847001d90802808001f3080026b007e01000616b3b4007405cf6c054a080002f0b806880320803ea10093c481440800c070cdbc48036080463d018fe08082080031d0e1ad4807a08001bb12f9c8801c08017e10978308098080013354404080a801a690008a,
  0x803565020a28804c2b4790001a023e24001c0806f2f0002ac805403018c000602583000ae0273cc006c01a874000e0dc7e001f0080033501734080b608028c1002e9c80b20800fb32a8730816808035090005a080c8080055703fd9080220821547000da4803c4e4e6c001e0813847003768801a080064d124ea4801e0800f4708efa8804008005272157488036083457f00081c800e080be8d000160801605613c001e080038f0b2758819a234db401120800f7f0179a081d6080083f0243d4800c0f6e3c004008029a1000aec8012080aef50021a880380801b470653c8800c08470b100023081540801a1100e9e881f20835e8b000264822208005b3312d20806008017a50079e08026044b6c000414bf8c0002081f5cd000388801c88b9f00038082993b000520809c08003e50073b8805808006bb4b42a880c609062cd00003c8068080009708002830a6e5d004e080de0b002200802e080163d12342c8014080dcf9005b4c8024,
  0x801fff00d3f8800208034a502b5d48046083569f000258801e13905c002c0b7c013000004809420d2f40132049938009c084d7bb0002a0800e0801f0d05de0c8042080002f0800151057e01003cc6dbb8003a0800b9b39ad0480c00994aaf000024807409473c00e808002cf13f97480020801c73002c1880604f0e98001c03216000b608018c706386c8102777190001008006b9050970844c2201d800100800773003e58803e0803d19016b2c802e0820e790000c0807e080006b08000c526c5d500300801f3906f26480aa080016f0397f08106080a1ad00098480a8815cac0092157df002620b193c00380800665202d24800a8f5e7800180becc80050080099b1a6438801e077354001e44270000540800f6b021158800c0845d39000040801010000613c2b2080900812c010003008024b9ee480104080064100a69082dc0800d0f005a088078402ff802880800c25006a1880760b271c0032,
  0x80133703e25c80123179d000443e492802d0021e0802e208006792ca7ac818c080886100895c81aa0800529d8975880040456900032080253100223c8006025a8000943da7780054080143b000e70801e2142cc0032080325d01e950802e080097701317c8006080020b02173880268b1ca400100824de50001d4801e080003d11c70080600802e33012240800608e7f5300003c806c077dcc00364c18b0005001c310003c814f5801660800e9502ff1c801e888e700030081112b002310803208a4db50000c4802e08021a10043b0860e1589b4002808047170009b48012340b6001040217d80096084f3b10002748016080f400056032dd40034b6bb6c001e08002a505d990803008005e70078f080180801d21070aa0802408011ab002d7880121911cc000c080011502a0e48036412c50001e0ba60c003808010690394cc808e080103f0171788150,
  0x881a7f00006c806608001071287c0807819a37002601eb33002a0b1247000220800c8914688c803608002d763d7a0804818d53000d2080228501836c8026081c66900026080400800d87031320800c080149909bbf880320800b6f40b69480d2080a2af00ac0080460dcfec000e080e07b000238806646be3c00160dc3e000060801433001a64800e01b658004e0801d6300d034801e080042d0800905003ca1002a0801ac9000f5c847a064358005e05886c00245264dc000e133ee80042080524b000aac84661385e800120abfaa500000c80080e0efc003a0803235061b0080380800c0b0a47d08058080422f0004e0806e32f59400167523e8006008000e908000ef037a2900120800425031674805a0804c930006c080180d947000380aaba0000c0377080004239580004208000ad025d64809866a0cc00100e8b3c00020800dfd068588803c08027b9004510805e,
  0x8001a529d4e080965f5ecc0072133fb000600471f00044080015b0840c880a8198bd801ec0802d070183a080e408ec4b3000028803608003771ecf8c806a080385f000f78801e167e5c004e09900000060809cd90001748056678f68005e06713400061a5680007a0811f59000224801c080157f1dc694800c1ebae40078080176300420c801a083d6d9000248808e02b0d4000e03ec200298080d48300027080486b70600078080fb17000e108096068f4c0066080157d02bd28800616a244002c05455c00a00805b7900723c80bc08001bb0097f480540679640268080007175ad64805c08059890039f4802e0800623005c1080240800a3d00f018802617611c0060027f3400060801e4905ec10804c690258014c13e40000060bd3609000004800c080022d014bcc801608023f900c6f0806009ce100078031200004a024a2401f0,
  0x10166800fc080c4f10001c0822c080d1e3000168804e07a13c000c080741500021c801e656238002c4363a000d85f1950014e115f2c004a0476c000420f484c018a0800139021798802a08003370151bc808a097d400014030b98000a08059e301272c824e0206a800340805fe7000780801212eb74000e7334c00042080013303aea4807808088030008748016080472903cd20803606c414009201b2b0005e0810655001ac48008080227300118c808846eef4060e5087480024083356b0006708088081370b000b40804801eb1000d4127f58001253886400060804c07002ea8803497ee10002c08021b5001148802e08003df7766f480260800251006350806008005a7006b50801008028bd000690801812cea0003038aa8002420803aa90574048076cad6100068537f40001c080fee9000e8880020805cbf0057ec8052,
  0x7190f001ba07d94c008008248f50001fc81b003d694001808186530000c48054082c225000b4480281bd674005c02218c002808172b7000ce4800e0cc130005e080501b00492c80180c951c01340957a4000408028ed033204800e08aefa30000388114080060d00fc10802202994c007808008dd1455fc801808009a9003aec845608006c5010ec0843e93d56c000c080049d2aec3480200ed934000a0807321000558808a0802947005a3c8020080ab7100154c80520ff060001a08025430e77fc80120811e570037b880540802e9d001a20801e1065a4002a08019fd004390802250e6d4003806203c0012080152500227881660800c2f00378c8008d93b4c00181dcccc001c08018fd009f24800ed5c868004202173c01380813ddd000fa4806008065f3004b2c808e1d3c88000e3d69e40082330768005008015d715d5b8808857ab480020,
  0x88560d0000a8801a94762400a608001371c3548803261b1dc001e0800049050d88805a1ab9b400240800cc703e29c8082080004308001a30dcb1900b63d4b940084083d8eb00029c80ee1027f8000204f9cc00ae08003f1075038801e080074b03e54c801008016930241d480300801163075eac802a25696800180801e3d0a34288066080107b01ea148018db73bc0026080082901372080660802905086924802843be6400300805b87000804803070b5340138113f7c015c080760f00e0c4828e07fe0002b20800047081c0c801205182800420800779198e7c80743d3ae4004e037e7000060838da700011c80ea08059e9011330800c0805c51000dd88012115934000a08012b90069c08038086095b0000d0803c0972f8008e08e96b300003c801e2ca60000f24867240012489a18013009489f7000018817c0800f0704bce080b408026590617a880060801ec1002e04804e,
  0x8092b900054c848e0960435000010800a030684002c0800aed0018f4801e0800ad9071588807808079b70017688030abd268002a021cbc011e231fa8000e080b68700377c80780a064c00780803c43050464807608004810281408018080214f02ded080320803d2d00480480100801dd70bbc7480140839c130003ac8016083ee1900037880300800269d2d8188050080c3850007a880543c6af000b40800c95004b5880be08068c500defc84a601de60019006564002b2080170f1012bc8018080e6e3000c24800c08cecdd00003c80022932d0002a0800af1057934804c0793ec004a0800d8b011ff0801c080f0ad000df88012080004708001510a6a050002080085f001af0803a0800f07005514803e01e7c000702d43e000300802ed302a900800808092410048d0806608071f500075480120803a79014000804e38e82c002a08008ef242890801238134400900805345000704804608010f31eaec0844c086685d0000388118,
  0x80045d0e522881ae080015b0424d4801a080acd9000f2880168db8a400380805777007a5480660224c0001604005c00920213d000f408272990003a881500802527005e68802c05ce70001c8575c800487aee48001a08e62400060800dab0122d880ae8bf6f4000a33acc8004a105f1c0016080443b001008807809bd3c1000018809c080028101fef08062266e94009a1076280024316dd00140042bb000fa02024401ec0801a2f0233ac801e1d1bb8009808001b1056dc880486f61d8001e0693bc00640807bd300255c80e00804d59000494800a080e8eb000150809805e06000220801639008334806802e12c01360d2de001888929700126040ba400280808af10002c480080808c17004cdc80161e0d080006080051b01163480a40801b05000d04802e0866e39000168809633e76c0002b532880046,
  0x8029f300b7dc807e184c6000120801bd9001afc8030080037100a7bc8012080051714fd288046800964005608597670000408012207a64002808054910059ac800c1a0f64003653cd7800ba0db9b4004e08018b300127880200a1408002e08009711ca214815c081c67f0000e480320800fad00290085c21735d4006008052ab01a79c800608072cb0105f080b00809c7f007850801c0800ae5012558800c2a21000020080044500a040800c080279b086a0880580815091000288800216009c01080801b31002af48018080040f01594c801c2c057400620801c45000ce880040809e8f006750809849f58000880395d00048080010d64b420801a080277f005b3c80061ff4e0004c119bf8001418c220000cc9efa80066b2a224002212088800560801d8900f5848024080214901afa480400800059080017b1ffd05016408001cd08008db00841d007808011690017848136080006b06d9208374,
  0x30b754001e1827c000080800b6589b0d08018397a800028081dbbb000150804808036af0007208392319d24011203f34801ce0811bc70021cc83560808f650004d080340243d800080873280010084d6c300004880080803b2100fd18801208043cf00328c8022d4ac00009c080004315c7c8801408004eb0051e0800cc5bdf800343a78e0001a056b94000a0801a0301a658803c1000097037320804e032a0c00140daf8c00220fca98000c10000170b8140801a0f50b40070088ce13000114818c0856c9b00009c81dc080047f02341c801e08013c3003760801808000a708002cf01ce71002808000471e49e080360ee4dc00740800377099b84800c84d744002808001e774cebc80e0064dcc038a08007c307dc308246081a6b9000bec80581848cc000c0801ead00ba6c800c08006790243cc808a69a53000d206927c003281389800ee95e6ec0008,
  0x128aa00070080274d06384080a80801fd30007b0801e08008ef00fb1c805c70edf4001234f4780084b2f0d00186080164500e914805801a04c006e03ed5800de080074f0296b487020b1df41000008800a03015c00c850055400280800049039da48002082a90b00050080640800d3d0d0ea8800208012b3003b84802a96cfe0001c043578000677331c00360800e7139dcb0801e08ccbb700002480481c4c04001a08111d3002e90801608002c509c5c480127ab3e000181d223000440800209180b18808e08006a104fbcc80c2082445d0000e8808808626c50001f8809208445c900015480be08000e508001eb104a7900c808004c100eb7880dc080008308001b11f4cd1059055a8900024022588004e01a77c000608001eb10078080240805c0f0077d88046080035505823c808008407b100021480dc080002b1388348006081682b000648801819e108003e1831840034026d24006c,
  0x1020fc01800803119000e0485181f4c0c020a0800f290ef740805a080a0e5000e9c80822063b8001e080458f00cf6c8002a2b4b8000c01d230000a080357700b55c8086cd42f0006035a1d000302bcf30003a079284000c0811ff90017048048081675d00015c80a807689c008c082e01b0007f4801608458570002408042489234003c080009d0905c4813808fc4c045c5415240014080371b00bbdc800608019a300573880280864cb1000048805008001c90155a8803c08002a100d30080a81249d000127e285400f4025ee403c008004190364a480180819919000fcc800e57c028001c024ae000442e6498001e02af7c002a1a8a38001202338c0034080089f02e374800277f008001e08005b3005d6480062b3070001e1166bc00042b1cc4007a28c3e8002e0a26840014080035f0081c4802a,
  0x80827b004d1c803c134afc0096080001708000291a4d21000c08006f7002ec880480800067d5b6e88072c652d4005c882304003a235b48001a081e60d0000ac803a0800089080009d0efa0100080856231000050803c080015108002410283e9003c0800737111700803c2b33880094453660003808062650002f0812c2068d8014a080264b00809c80720801cb70cdca0818c0eaff8014ac2017c057c080006b08000c56d75b5007008145c0002141668001008001b775088880060831c7900006c80720895eb70000a880360800e9b04b444801e08022870007e08042081224d0001bc800603a1d0003608009c70378e480020800191026de0800c08101bd00081880460800fd105e854809608005db01689080a20800287015a148006080003d06f540800e0f6e74004ebe6fd80084080055100b80080040e2c680084080009701f3b080660801877008f04801208001a5113a008030080783d0064e0805c0804bf100b8d880960800a670c9ff480dc,
  0x848ce300010c824011d1dc0084080663b00035c8030081a0ad00034480160800139080016109b0290002155eac00be080064711ad088026080043f003a0c8034080565f002d6c800848eeb400460800049080011904cd8900a20ad25c0020080013700d43c804e176dc800760800e710ad03481743ae14401fa0800025080035b2a5f61008e0808d910058d4804e07e43803da4dbe64003a08009850690c08042041cf4000c08008511117148030085614d0002ac801a08001e700763080240822e650001b88030080204d003e9880462839d4002006b51c003608045d904967080dc08019ed0b28a8806c5d41a00026081cc79000ab480ae0800db70018e8816e0800abd05d7b480a0080017504c5548170080986b0028348004080285d010a1c808a080159b028aa08014080011508003ad0143990120165068009c0802443057d40825608002ab06a31481c8080022301b7a48014080092b44da3480660816637001c708004080062f1756f880303290580012,
  0x8343f7000168806c08074b1006660804a19379c00d253705800e808008a5008c888036618eac0158038704027c0803059002f7483660807a5f0003288036080de83001984804c0208d4002008006d90060f48018cb5bf4002e0800b2301678880a20801183003b6480121f51800030080f89f0003608038080051b741f1080120820365000134803ac11da800aa08dedbd000014801808030010055348064080138700f3e48032193e98004c08002091916d0800c07b7f8002ac94284001213e240001e08060d90020ac8042080279b008280802a02f1fc006c08004933424bc801a0aada0004c47b3c8008008132f700041880168ea544003e08008ef02732080dc38eab800425877fc0048080038f19a85c804a0800ddb004e8080280800fa12c20b0805a080122349a9f481f808004c701fa1c83d4080157d2ae1148066080c3010033b8802208024190cb90480ea0801b4f111f00804a,
  0x84a11d00006880362af64400940800de50138e48134088b36d0000948010025614001a08039bb000898803a1aa4d400860896623000038830c08009eb06cb508118080009521a2c080ce454a240046080026920a768800c080079f03de00801e751fd400960800757185f88800208014bd14c92480520801edd0f38108026080d951000544803c135b9c002405536c002a0804d2900037081c01166d002d208022670b3e8480160800859043d40801408001df2dfd88804e1303e4001c0f9fe400fc08000ef141504806608019a315fa8080560808f53007dbc830c0800c110cbc5c801803bfb40046080022d0192008020080001f2589408030080020902c020802a038ee40022080243d006b88802a191e8c00020800a130026f080100800fd9001bf0801e081411100336c8006c8e2a8009c080014b527b5080480821607000540801a06d1cc0006080774b000200801c08ecc7b00001880320886d4f00007c8076,
  0x3464b800c20867b4100014c80340803b2300b1e4802a0567d800aa61423c006660f7d801e4d13be000aa080005902a08c81bc0800e2717c34482fa0890661000020801ca3f3f8003c0800d3d0050d080240b9838002008080f5001b08800a0fa17c000e0317a80082080a231004a64819407edcc000c08019490010f4800a01ad6000080a9750001608027b900f924800208000b528efe080c09747200010080810500870080200800943005fc0811801ab50014a080ba6100075c804e0800e57032fa08504480408013e6e9514011402f0dc004a080332f0355a0804808059bd0086f0802e3184a40002082248700071080240802c69007a988090254de8001208050e30012ac80120b228000401101000014ca82d8004c040440007461c978000648fa1c00720801b9d01e9588042080007108001070373fd002a0800fd3001e10809c,
  0xc3da43000004802a30dec800364aa1f4002808002a52e5ffc807e026ac00102080195b00bb8c84c8059ea400140800dc94ca134802a23c770003a0800301020fc48044064bf4001e15303800400800ab50076f88036080141b04af64823005816c00400b6c1c005008008331a972c808e0800445004770809e0ff8cc00be0803d0300049880020bc314001208000ef32fab0802e080e16d000774801e080457700fb888038080074b04e218804608003df83d84c800e080374f0047208090b09e4000a60809241001b3c8048080003d05ee84806e08071c3000c088108ae695801ea080ed37000d8c816202b4a002480803d1b0247f0803c0804799014e48807e030ca4000c437164000c0829c2900005c803a49e468001e0800a496c5bec807208003b3017b08804e0800c0b005d3c80207e89140012051118004c080005324828080b008a6295000020801c0800be101426881b0,
  0x8013eb030b10806809246af000020800415670801e6080528100bc4c80145c2c34010e095348045c080079d0b21b080782d47e0002208000250ce8a480f6080099b10b2108026080118d00361480180292cc001c080009d022ca4805408cc16100002480180ceb740002080013900d6608028080fcfb0004b080a202838c00840adc94006801c45c00ca080004308000a31d1d210002080257307be5c8016080011b065070801433e1f80028080023301519880240802e3f04b2d080505bbad0000c08022e502eaf8801c080001108000b330c001016204c9d402ea08000430b24f8807652a0f402280801ac9000fb4801408002230ecdc4808e1c9fc800c608175e10001a4815c038fac002c08006411e9ecc80460231c00002080336b00989c805e08357bf0003008056080024b009f5c805a230c600030080848b000340800c0800f17019dd8800a0800287080059901335d000608010030524b88062426de4003c,
  0x800347021e64801a080ca8d000988808a19e44c00040b66040066caed20001808001fd0b3910800608003ad0508a4805008004eb0143e48054052f3400464ef3f0004819140000140802dc501853880940800419c4f170800201c37c0036080434f0007c0802847a4b0000e08018fd02c5dc81000800fd104a334807421e83c001e0849f79000050802a0869fc100002c808a0811e150011a8801e08010e70156948070080284908847c83e013a444046608002811b4fe0800208b4e890000bc80060834aab000490805408019b501a288800639b80c000c0820885000604801c03ca4400420800c6100b148804a27ac3c001e075b6800c408001df0800329048ab100180800de50010808014080031d080042d0069b90046164cdc00020801a2100552880400800abd002178801e338c9400240800449006234805c0835c8d00085480343e4d2c002608486670003f880580551b8000e08011c501be5c802e,
  0x800c5f04d368800a9d604400060489180008769088002408000c56d6a80801c08000f10b5a8880200805563020a88805a0810f19000ea480120805e1b002c3080060800d0125cd14802a0803c4302a490814a0804b59045254800a08001fd2180b8818017c1a8055e08020b100125480245a0cb4003801ad74001e026368007208128e100055480187d50940060332404001e5eb788003a080194510eaec802653e288000a0802e250af4c481b003ff9c0026082ce3f000c0880120800061156c94801e080c1db000338805e0800125038664803208004b10051f8802a08031b104fe4c801232e61000100d4cd0001a0800fa700c764803a54a5a8003c08001d301bbd080060811ae5000bdc80780a971c00500800dd5015fc4808208007b56386108284a6733802a4080018501d64083202369800010049aa00038080adf9000af0803a08000d30800617018d75003c080006b04d70c8024,
  0x806b9f00062c800a08059f30009d880c608011630209dc803c080015d00a8cc820c173764009404ac7c01f40239ec058015ea6c000e080044900c340801e0b24cc0006080087101b95880841cdef0000a04824c006e086198d000280802809e7f0004a027e440028050cc400540800841039c6c801a119c9000040801f39006c18803c055fb0001409cce35000008801622313400082011fc0024cd2b540004106eb400b008032c900082480420805e9f00c788805a024b6c0028080094900f4ec8068080010108002bd0a2add00faa7d9f000f008414af00021080448a0de8002ec6216c008608030ef01e1c08274114f18003e086bbdb00004483700800eed06e1b480fc06ad340072080102106e220801808014e30041d0805608078d3000214800c1db2bc001e0800209080045500b591005a0701d400b4080128f04b6a4806c08001c10452fc8042,
  0x3fe5400060801d9f003db88040080002b0a8738801a08001ebb9986c80a205c2f000e808012fd051de0839e0800f4d30fa0c81080ad924012c08008bf0022cc8180dc46e4002e080051515e5e0801894d5b000540803a870044588038082dddf0005488040390df800bc08002510065e0809433d158004a08006cd00f544802a2f5af000642c17c8002408001cf092b80806c1628e8004840dd78005a0801fff005b2c806c09fdfa700000c8096080042d003ea0802c080059541c75880301560f800820800107018eac80142d6f04026e0800e2700162083088dc0d00168080050b0147408204080abd7002a68805408f213b000010800c08002ef64b838805a0f080c00467784b8000c06246000300803bb7061bc0804a281b9c000402f5a400020279200054080a7d700155880580800241abc5b88078080008308001b716e259003004d7d8006c460ce00002,
  0x8005290494a080800c84a000ba58151c028608018370028e081521d210c014847d6b400fc08000e308001a301080d000603b898000608258170000cc801e080023305eda08024b8bac800260487cc008208009c7057768801a0800fa300331c80c4030e1c000e0dd7b00046080132d0f5004806e0a634f7000008808a0809127005e6480420800e170016f0800608052a5001eec8010693c3c001408000e30800151048f450106211ef0003c08014d500808880200805a3b0017d8805408011390021b0807c0801cb500091881500800097762678820c080616f001ac082facc09c4019e170510001608044d701fd4c80840800337174aa48056290750002a93db2c007c0801ecb00138c809c19367400780801a171c7c94807a04d4080016059b7400ae0808eab00024080181197900008080015d08003cb015e0100041ba12800a81bc1f800300206e80030080959b0014b8801a,
  0x800e9b0259c080300b2ea0003a080010708003a10133bd002c2f8034003c1ab154003a08011f52652a8800c0800c9d002010800e081a479001fdc80a2758690006659776c00280800089099aa480020208d0002402e838000a030cb4000802c7ec002e084e32500022880080bcdf8001e17228c00700800b57056e4481620800517002e0882001cbe9804c63502d400960808cb1000a20808c254bd80012080803f000e24800a02c010006e607f840040080023b17e2cc802408000b3080015b01c585000222f0780048080065531c5c88096081e7eb00061c808a080a3210014d8801213504c000408036e9047f1c80140b12bc00540295fc002e082dcef000a80809c7eaba8001e13932c005a178c98003c08000c508001151b04e1005a122c1c00261176200088053010000608b968900003c804e0f667800480801e2b0ffbb881bc,
  0xb118400ca0800397012a5080d211409c005604ea00007e086f74b00002c801208076550006a0801e0e69d4001003687c003e0943a0b000028802206ec6400381eb98c017a08086a5006ca08136080006b045564806001dba4003208853d30000d0804c2749f802a808000d33c098880280800313008778803e081d9b70002a4804605a930002608005a7134354805410885c02520b6db801aa08058d50056ec809608003736d1db880300a4f817000008800a0ed2ac003c080079d03324c8026087dc00034025f3800245af5d000600801d7d037c5080140805c8900144880120800025080015d0b08650076080029316bf48803e088510500002c80ac8b4cac00420de6c000020ebb9400583816fc0008d82464006008011d100da9c804c10abbc01bc813bc4025208581ff0001c884b0193398001a0243bc001e097168003c,
  0x705cdc009009a15400060566180058080175d0014588048080049d0044888018080148d0774d8804817f4a80036081351d001adc800845ee4c005256f1d8007208009550809dc807e08000c101951881340800b23782b3080520657cc022a080279d01a9a881c60800445144414809608002c5009ae080e40800ed50096788030080cf79000138801e080321d047934803c39a97401860c457800ae2247fc00320891680012085fddd0001548030020e24000608199f9000098804e117a9401fe0805f5d00be10805808eda0000e05c39c004c02bee400680803e41000a94807c08003cb09a2fc829a0b997000a4080ccd10007b88046277fec018c09bf1c0008039844002a09684c10000208042465b54000a6a1f5800c608273d300045c800c0c8d8401580a261c009a606540005a0932dc0048080258d007a94808c,
  0xaa067c00e008004bd019d7480100800727b3946c806c080049d00eb4480b6606f0800480806c5f001718806a0800b2920d6fc80a4053f4400be0800167020280821208001af00a90480c60801a51002530801e08008a5008aac808a0800f43002680805e2ad404004e08103db0017e880ae0805411018144804a0801241003ad880a00804a5d001b188006093f559000024809e0802b330136708078081842b00034081aa17777c021c01a24c00040803611001d34800236ffe800100803095000618805008004090639988018081903d001b38804c0806863009ba0800c0e2878008aac649400206ba3f4000a0802b8d004b60805a0803a130028a48084080bb6d0021b4813acde410025e0885d1500002c81c8080058f64ef4c80180801a1708e244802e0805d4101a0b8801e080a37b0066e4803608383f300015080060800be90abedc80128aef4000548c5098017c0800b290015a0820e46451400860800d3d0145b8802a,
  0x80033508dea080f2d51684006a08085a90031f88006080052705b97480060803ed7061530801215d2fc0006080003d1678e0802608029e302ccec808808002b3644a84803c0807f790027fc8078080e7df001ca4805a349b78000c0327300018080028108646080420803541031164800c08001fd080037101fddd00240801697004e3c803208004251ad518805e02ac0c001208004eb013d588054080015d080025706a7110036080028d08301c809208001a50d40008040438480009608001191253dc800608b638000e0802c2f000554801699660000189ee0b00056b3ebec00fa0801a050015908102c41dcc0450519abc00420e0a1800020800e9b178964806464959c0054080051742c30c801808061870002dc800e0358a800060806cf500179c800c17bc54001205fe00001ed26fc400600211fc001ebea408000669053c004603b5b0006208088cf001d148250,
  0x8000b508001af020ae1004e11bfac00160313980006cd9734000c08006fd009d448002029b1000240c4fa8004c0767d0004e0800089425e2c803c08037df00062480300254f4007a2ef688001c0c6b10006208e2999000034802a01a6a80022560de40014064534002e080018d03b79080c20c15427000004824adcdd1800480243a8011a02dabc00a451d24401961167c002ee08df3c005608beebb00002880340807b19001350808a206bec001e080013d117d80804a08041210032bc8006080156700cee0803636364c0018080009711d214802e091c0d7000018802c081133900161080280814bf3000240803e0218a40036084873f00018880d2080051102bc54828008011ab00c21c801803822c000c081c91900012c8014890abc001e0800b1b009088822e0dd134043e26fc30001039f03000260801e4f0017248052,
  0x54248c002804d6ac001e01e3c0000e083075b00005c8042872c60003c0801eef0571e8810c02a2d0003624515400600c8ff4006e0806b270005d88006080a457007ba4805a08111790001288012080011508d35c80ac943434001408484c1000044803c4cfe94001201cd08004208000830807448042023300000ac01b6c00b0b635b4005a0801f850020a882a60810993000f1c8226105e4000c8080095f01b110805a077b34002e678c600044b982680028087ee800b6084e82300031c8010133ecc005408000d308001cd0fd9ed003047c334003208000ad0d15f08052080009711f1b4809e0803eef03925080d008000e3063ab0800e08001eb080021d0716a50058080006d09c87c801e08012b500181880423af0140020080063d1bae7c801608018e5000dc881520818c65000d8484e00292dc0186081bd01000a5881080928c8d000038802849ca880014,
  0x81b5c3000178804e2e1fe40090098558b00001c803a0801a5105a79880380806251003a18802e0806475002334806808026590025648016080011910eff083420804541004fbc80f80800cfb0044ec805a01c7f8008a080013d0278bc8052087e03d000090801208a26bf0000b4802a08019a90066788038049ac8004808001672f08788016082c0ef00017483a81624ec01ce36bfa000148b7a68006c3adf6000160804d59000ce48032157d90000cda3558003008005154ea3b8808a08116c300029c80be277128008c100001d96013080240805117000448800a080240b000c24801207a31000321d13c401320801f99003a5880ea0fc31c00a8081fe4900076c808a387fd00028048de0001808011690041708062080005303cd0c805208023c90017b8802614e6dc002202bab8000e850aa40298080241907599c84f8080771d001fec80181739ac001e08000e57bd4d08002,
  0x2362e4001804ab1c05402392b4001218bcf8000408016db0f939080302a3f90001e08086a700039c8006084d08004207b744007e08006a307f4b880e474e1a0003e08001754197a4800c0801acf00925c800601c300000a0807039002fac802c4013bc004835685401e4080009d01d4cc8050080011b0358dc803408000b3078c6c80a40800ffb00b5fc809008064db000db4802a08035c3001ce880040802f6f006750801808b25dd0000c0802a01e4740158085c7c0270020bc402ca28faf8007008175a300013880240800dff046e60803606e8740024035dcc002608003ad7e77e080420818833000cc48024a19f3c00348698bc0066080033b01eba081140800061033e28808a0800115012ccc8054439014001e08000b519cc80801e080384701e624808a08005ab04e570801801a700000608023c5001914800e6f5f9800886142980020,
  0x800a7b002858813c437310023408026c3000f18815e0801183039d3480283b3ed40048080017500d3a480ae0800293021e7080425176740032080058f08006cd003869005808007cd4170188020087291f000028800a080658d000834801408c90b900001480120be108003401c890005c080094913e0c88006b986cc00c0c436640046081370500096080620801f3904f694800c1e490c00663303c800be04ef6c02ba0800eef008d68806416a1c0003270c39400525db05804a658e1b4000c27a3fc001c08011a10016d4802a08004eb00b688800808222bf0000988042080463300074c8028be7b7400240800b29029ae4800e06550000a601dbec0014080061700b1d480360813c910000e0805a0800dd3048ebc80160f4740003601a42400f008008cb06b7b480e005726c00fa0802a65001740802c035be800b20802ec3002724813823b1f400d4,
  0x518704005e08006fb005f1080060800191179ae480440c1326700000480a20a0258001cd94a0000c802767000ca082d35f0000b480e04d62ac0024080074f02b3cc80721ba27001980ad3c000f0080151f0039a0800c3d7708001c02ea70000604cb54001e0800e17009708825408016f7000da081f008001f70812408036038f9400260a6e0800160804bb50012b480068e413000e008009c7056dd0804e0f0cf4019608004ff61e6d881442d5940005c0886d80024301c4000160800989001adc80020800b1b0a0510801e080157d009d3c8028080085f01b9fc8072080061f54e76081040801d71111d4880240802683004cf0803a08000c71f78d480320806817001768801e856a540028080088300839480ce0804a450028108024080035b041a588046052e3c009c080933b002e2c80f20804d81040d6080120800397c38804801e08018e50cd78080160805dad0035948236,
  0x801b3100b17880306629e8003c035700003e025b74005808008230088a480202fcb8400c40803481013a94820a6a4f28001e48f6fc00080cad9430000048034080ecd7000384802c08016972037d480240806df700ff8c8004684564007408019ed001edc80220800c7301893082180800e350b89c080280800e2700d8908018772d40000ec65b1c00bad2793001300332d000f21a3f74031e1cdcf0003c08001af898ec88034080007f02a3f080140801fb506f0b8802a022d54006611f2a8004603edfc000e31aae000ac1b2268002a08072cb0045e4803c0801ebb0bd2c48006a95a50002a08011690520bc80a206bfb8021c01b7e0017a24ffcc00fe08008db029890801e08068990038748010080067f02682c806c020ff400985aba2c007c02b95c00800436b40010080a91b000ad4803ed8cef80096,
  0x74e314032a080006140980080e4080178d00ead8804e0819117000d748038080319f0032a4801813c21c002e08005d50070e08056080037707f06c81f608003b902ab288110080c50900015880243a4260003629807c024a08001618a76e0802a080229100161480140800c07020534801608069c50011e8801e0800d87044a24801208122530004c880c80801c550022b8801264b34c0030325e9400660804b3b00c41880540496d0006007279000d0d69d1000660a1d2400203834c4004c2ecaf40086080089b041900803408245800b0080480700a2f8827a0803e05001854813a01f0f0005e080832900051c843e080006b080025f027409001a0801e2f05a47c803a08018eb000930800272de3400103e7c540030080a7d10001bc803802a0ac004e075ce00048099530004c0831e8f000168800802c7e8002408002a1040b20805e0804c7f0036e4807433d8c400b2,
  0x311bd4003c0807879000ffc80aa8b2218027c04baf002d00800c417302d082701a3db0001e08eef6f000034807c11ea4c005a08043e70003d8803205d0640040058134000208000ef84b14080580803ff1000510801a07313c001042cec400da0802f0900503880700810409000108800e0e32940006083a55f000100804c08122e700340880183bb458006208d8fcd00005c805208003e50800737006871004252ce84017a1c17d8004a8b369c01480ad91c02a20807a9b004d508006080100f042a7c81c008b52b900006c82de0f5cc800ba231d6c005e1e8fb8000609db6df00000c812213ac3800061ca1dc001038313c007808005090032dc801803231c00147b9cf400d2180d100042086c883000104801e136c30009655597400040866491000054801406ecec000a051960000e0230bc00b8,
  0x8018d100f7b4806a081f1390000a881e00801a7d00e83881408aa8e8010803f6c8011a0831cf7000104807c08046c90036cc80606764ac000e0802f4d0170e0801c08025cd000948803c0801fe101f5f0800c080029500ea48803856ec580018081cc9d0001a8805a08439850002ec8024080020b0572248004080094902061c8060080003d77c3c4802a062fa0000c0800ffb0bcf2880127932840098080136900103c802423722401cc082ebdd0000b4853024cac4001630f04800680eeb68007808140fb0000e8803003ea98001c080281f001d108086363df4006c0bbd6c0256080013757d6e080540800283361518800808009ef2d70b880160806ae101496480183d85040060080116300501c8072080027722cf38801a080148d01b04c801208e33db000010800c1828b8000608097c300904c807808009714d63a48018629b7c002201c7e8000c0805363002df0807adcaaec0034,
  0x8015830436c880542e23f000504f39d000d2080a295005d7c8082080a693001b78800e060014000a09c1545000018801a01a80c005e03c4c800780800d0f006a08806c08027d106c48080500826b49000be0800408008bf006af880300ca308003e0800ef900c43c80247b23fc00d23bb690059a0849a6500004481a4080ee63000224803c069b140010a2c72c006247cb78000a080006b080013902784d00480583a4001e0cc3a800301aeae80024080245f030c30801ad904cc000402a114004a080393d02722080040804b850015a88012641acc00180802cb306d29c8018c9090c005a080e84f00066080180807151016410801208000290a4d6c80660800cb51e978080b0080887b003fe0801008012af17be00808c0804577001078800a22e90c00b00247ac00360806901022d7880d2103d9c002208002a10dd6a0837a0804789001fb480dc0808a5f0095f48014,
  0x1df8f000220b50d400de41499000120800cf75c502c803208001b700eab8801208006fd1921348076080005306afc8800205a244004035520c0006080032b053fe8804a083378700010c806408008c300222c802c030d9c000c080337f007634812408041cb01d70c81f21d41b000682ce9c00012081a501000e3c801c0214bc0030033b040060c4e75c00720801d7b00162080f0080009d08000df203d01049808003df004d7080ea08000bf61674c8038398224001202ace800060800be938bdcc800c0800139218a0480de083012b000088802a08016552dd4b4801803281c002e0800c5f014e68802c31573000180800f29002920801208002cf00f2bc804e08005a7a093a080240801471004208803608046df00244c801e36e5100022080120d001c2c80e408007b50844a4805c080a85f001abc800618b1200004165c480038391d9800dc05adb0012806a8e00064,
  0x818b530012d88024081ac69000b408044220648000408051a300ba308026080332b0007e4800a0ac8f000080801105000d40807808019ed03487080425b6fdc0040042b34000c085da1f00003c8020073e7c00242bd74c004c0206040024080015d02880c80908ac54c002c7c7df406be40e1c802600357380046646584003208005031adc58803408036f7007a40801a08009c701a2ac80a006d4340014019e74000c08cb88500001c80065166800016082425d0004ec803c08058bd00c60c804e17f4c00038088129900017080040809a25000288800e08043cf002344806a04bd38003c080004fd4f6a0800214f5b400480807063003cac8046080044f003cc080062996640038080078b11a8d48076047628002a080399500be2c848e7821e8035e080031d00bdfc80120aed080062080187d1181d480782e3f0400b4054b6c001e,
  0x806629018ec4802a0800859002dd880086e9c98002e0800067086d5480206389a400180801d7b000b3c805e4bfb7000180800e1d270a20805ca70ee8002e080bbf7001f2c808408008150209ac806e03a7a8000a7a4eac00d2080006d080010d03bcd1006c080067f07d3e881020803c290006b481764f895800a8080091d40df08825c163da0000e08019930112348022081726300030080a8080b60900087080320800083080055701eba50292080fe9b002bf8802c0bc41000960803cb5006e548012daea8000045b31880018080005908000ef8c8d59006e080060700556c800407653c00140205c400a066078c006008003ad04c4f4800e0805aa301cd208064113bc8006228dffc00540c602bb000004806a08022850038b8823403663004c42eef5800125155e4001c2f259c00c808001cd00805c8022141498002c0800b8d006be08034200e680012080037304029c8006,
  0x410d6c020c0daefc017801dc3400186271d4000e300e3800120800dc90012d4806408b22bb00003c802a080023b032748804461f1c0003c084b69700011881f8117bd8018ab91a5c000c08376030001a48044082305300013c801e084a1e900003880820803ed70124ec805c08001a337373c806404f43402e47908c4024410908c00480800557baf27c80080802683000604801808008bf0bbcb4802409aae17000014802243dbc8001208072670038c4805008016af000b74804c07233c000c080575f0084e4804408021970070f480829015a800a4058eb0003a080003508000c5060b1d03022918c800483032180012074f540018080253d078a54801e1e3b080036080e92d000e848004080045d0800a3d00351d0006083558d0002e8803c18cc600032080a3e10009a4809a08002bd198348807a0803a6d056fe481fe08008230d4ac88012080186700162480700981e4006c,
  0x64b07400220800251115ba880c8029d28008208001d347a54c800204169000827ce87c00020d3508001e04a99c0118081f2770005948074082782700005c80401480ec001e01cff8000608037f1001e6c8054334a7c0020060e8400d20907a17000040821684c5e40298092a81700000c802a5d0030006201a024000a5d2a1800bc0800d8b0026c080040801d990032b88006027b640090744e94000608002bd050280802003c2c0000a080392f01431c800807b8a4007c0800935005bec80420802e0d000d2080d2080041b0c8dfc803e08063ef00248081f608003c701865480268b203800840803f0b008540806c08008533902f880121005f40004080275303e7fc801208c268000c1a8e0000860800dcd322054815a0802ce901b9c0815e0475e4000a0813dc50008108024087d3f9000078804a3fc32c00d60805341000c788006,
  0x8000f1140d3c80d20803fe9038cd0802c03c68801082d669800a21344140018080356f00219480721f0850002e080d973000e7c80200a634c0022d0c1d0004e080026906decc80f80e8f9400400803df3000c248006080472f000ac880300803b2d00040880600b6988003c080017f08001df0181e1000649c4c4032a02d780049a08062db012194807808136c700016c8046081bc43000e70800eac318400120208f000162180ac003e1fad08003a094ca5b000024801a0800115080035b04924100701c0020004e081631f001974802c080135d01abc48006081bd79000160804208002830a0edc805e3511e000660dea440020d6d17c0028567c9c0092096471900002081260f54a40058054ccc049a1383100216080a26b002e3c800a0810747001110801408043af004b68800c08007c9004bd0802808010e7006de0801e080aefd00b6ac80180801faf0227948074,
  0x80a2910025a48042080134934a988800207786c000c08002f900524c802489ddcc002a23ccb000a0072ab000201ad070007808005296ebc0080100742e0001e02991c00546e81f400142e9504004208020770dba30813608005d10121d480b4b7cabc03fe080cb09000280808e080da0f00015c820624a4c8001608025f70014348032040738002a93ac3c003cc94004001e0800fef0052c08012076324001c080430700263480c8277b440082080007109afb08020080017b116e10801c1230180018024468000e09940c00640800883002f04802a08078bf0002d081200800d0303e1f0801807f3800056082c6ed00010c80280801b4f15bf04801a08002cf47099081720327b400308fc31c0020081434b0002a480ba0800b153e429880ac0800151080042d03bd0101dc0b859802b208005b31c6414802a05d6100034080247f0196c8802a,
  0x80d50b00241080100801241001e308044080a061001898802e0800515c3132c805408043a5002ebc805001c42c00285579c400267c53f8007c080c7bd00579080060b04b40032080072739bd40801808001330800209079ed100180957a001a808008cb07e15082d03f87f0007e0810fc048e0806e89005c68806c098600002a1e9a7c000601a36000762fd2c4000e08007bb5f1128802408010af001af08052080292102b32c802c083597d000044804c083083f000a14802acad4a800080801639001e288028080028d1ac2c8801414cda0003ab59374005c0802e0100067c8004a837ec00740c2a4c005a02c330003a080037700ed3c804a630328000c08023f90e4730805e08013912508cc805c100025101a41480dcb1b12402120804115000460800405e698012c0801a930b7240829a22185c00da080250709570880ae8b9cc4000c1fdbe4001c,
  0x4be6800f4080065b5110e0806601f65c00ba0805135018f6080020bc09fd0000048558c440b403ba0b6e2450000088030c7df38002a0803091002d7c8024080586d01dfec8064080010d129ef480121ed0b0005624053c004608079cf0021a88006065964002a080277f0324a88048080064d03d1e8800641de94001238d618007208000e9839a9c805a32e7a0003285608400b20800035292818803e17330c00160807d0900f81080060885f3100003c80201b597400100975fc007836d8e4003e0800ed1002ff880281d31480026ab2fbc052eabac6000046dbc78000c02ae4000960800ddb00120c802a41afc0003ec95a7400221abc80009c5d6918001e1c7c4c007e5680b001b201b7ac018a08085db000228803e0804b4300b98c80340803191003d44806e080351d011e8880100b54e80014,
  0xa67deb00000c801a1052980016080276d0073ec80600bcd24001e08b062f0000608018080072704359080120801e890a48448032080062b20c4e881180800083279408806e080180704798c81c623dbd001fa0806c9b00033480c0080c02f0078a4810e08021e5015200832808000c501761080e40816a810001c8806e3bc96c00043c260400064492980038043858000608023a700490c80169b5710005a0800209008b14801408000d308000df028cf5002e608868003c0800d1300f8a081a00800065080006b187ba1000608030a30294dc80301569ac0162022df0002aa9a3b40010082461d00021c805c080802100cdcc827408004d50295a4829c04dce402460fbc48002208001b70578f4800608a8cc7000078809008004c1082128800ec3259c007c08029d7001fd4801e08024dd04d0b88020113d08000608d13b3000014803a0259c8004a080052f00316480640fb5bc00144fecec0006,
  0x781c000066bb30c0042080263f00b05080a602001c00200c3e4b1000004800c09d302f00001c800405c9dc002a290c7000d40b418802462fa87402f2080a4ad00dcf8803206db7c00700813e0100012c80e0080a17d000ebc805abc432001440803f8b009bf880360922dc000698f92001da025f3c002e0808ecf00bdf0800c4c0ab8002609b0bc005e081ed6700027080080800d3f07de6080460cfc2400360801525135198808a0868e69000054807e45169800060800bc3001a1c8044080cdf1005e0480340e1c5400a40800b230139c481aa32a200012049ce400222080a58500983c80f414edac000c081bd7b001fd4801e0847b010000c08024084a7df00007880aa27afc40316080023b0070f880020801505002e3480340c026400d205701800180807eb900fa68802c143960000c080026b01aa98801008043bd00d5488036,
  0x2b5068030009a088009410deb001a008006650dab90810208f7d1100002c8076080b573002b20801484ab98003035eb38010004b04800121fb9fc005a0802363000840803e08001b742eb1c804e088a78002408012df0011e0801008005b3664bc0806c1d281800ba379c14003208002870e85708022b092140012084b6730001688018080e1bb00238880f6080089f003624800e080296f001ab080220c045c005415f8f4051608109930001988360081593b000228801e0dde7400020812f5b001a1880700fc138002006e3f80054235450000a0377dc00365227b0004ed1d4a4000805e8ec0040080283100e36480480800c1100555c808c0807a270005e480101c041c0044080061f00e974800c08001bb0800425008a5d002a0810363000428800c0829ed50001108028114240002614640400280802ea5006a448008530d7c002a,
  0x806f5300055c8442062220007e08022910573e4801a08009c7185510800408003772dd1288036d4d144000603ecd00030040770007808043b500036080502275c00010607e60005632a98c00646b850c000808005290fc214800a080069d008da880fc0800a6306dc5080ba08001a52ac72c806602cbb00056d92c1c000a0925b000560c1e44b000004801033b6ac002008016e50013dc80420810a8f00010080160800e0901881c806e0803707066d7882c408009550047f0809002461002c20a176c02120800ae7015ff8802e032994001a0802e85000f28801608008bd001c14801201add8011c0803325002f508036343b7400280e3694001e081171d00010880420800095019d04802408006d900864c808c0800527b227e4802808016eb0c885c805a0add90002a0804e3d0014c480320800aa9029768801c0fec400096080098f045d44813403994401da,
  0x8002e702172c803049e8f400380800493022e2c8052080d51f0008e88002080fb9300023c803009c60c30000148004350844003c0800097064b24801208001a505a090803c0684d8001e080010d025fec812802719c009a08002ab00a248802a0462240024af0f8c005a08015290107e880aa0371a4001883040406fa0800a4901dd30803008004094f8e70800e0f07f40034082d64001a0449a8000a08448eb00003c802a4e44d0005c14eeb8001c04fe6000620803ed7018074808a3835b80024b8c1c000540800cb500132880820a6256b00000c802010096400ac16b3e400a80800f2907cf74802608006f70500208034059ad800544434900012080006d3b57dc809c09ecac700000c802c4c85b40030083221b00015480043571d4001e0804f6d001b18806003a728007a081195f0005e4802a092ffc1000010807202938c0294,
  0x8012311b7bc8803c080d375001270801635762400606028d40024371ebc008008010791abeac82da080134501c5788014080044f0123208016088e7e90000fc805a08003fb18c24080d208070c70009548030236dfc0008080279d0030d480282baafc02d8083c6fb0003dc8270094a4bd000034819808006bbdade14800485ab44001edcb8e8006e0806fbb000c14801e082d2f50005c080220800595011ab4800208001af0800209012869003a080015100ab3c80380805c87002c2c8004028674008408000d3d8e9c48014039224003a080013d080020b03835900180805c89002688802408005cf002c7080780801c3d16e00080600800137080018501f141001a080009d08003cb01b1ad028e08005178dd090802e01a8ec04be7b4da8003a861984001e20f568002605a62c00300bfc74000a35b0f80072084c6cd00039c803008002bd124e548012140340004273983c00300800683004d64801208001b10421088036,
  0x80134306ea60805630fc2c002e0c9228004208098150001a480660863e210000d880480800595cee1e8803002cc2800120800af3074d24804a0800b994427e0801cd2bb3800060801e9500081c80d276c9c800140d9f70001e08002955aa6848040080063d0984fc803824ba3400280800c2f02661c816a4ee08001021dfbfc006a1d3178003c080004f1b86d0801e0800115089eec803c0805a17008ff4801813e7d4003203b54800ac0800137080017f0168f1001208000c71eab9c800c08051f70134ac8044234034012608000c1080028103058103520800d0f0056dc8038080787700304c800a0800971012dc8807e5b5ce4000689f2b000142b71680094023d00001e070efc00ec8193bc02524fec68004008293c50000d880d430d8a0013208441f5000064808408173a70005ec80288bbeac000808017b900e2cc8004080b48b00207c806c82c86c0026,
  0x5fc80008a10b35c0054084c1bf00028480420801337001fc08034219288000e08073f30004dc800408199af0009e4800608328910004f88060037fc80020051c08000c117fd0002408007f7050cf8810e318ddc00040a3ea2300000c80600805e8500e31c800808039bb0003ec804208003d711bf90801c080245f069e2880ce0801c55000fc4804208049550015c881781091b8015e6d987c00b209086c70000488450929838005c08064db008870802e083ff530000b4802c0809de700d6f4801e044fe0002e0801949008afc806c0803cdd0011ac801a080009d22e298801cda5c80006c097248006805b1480060ab263800dc0801d6917d7208050080be1500adc080181261d0002415ec0800365231fc00040800a7500315c801801aa0c001a08018d900cf50809a080b6ef0001bc819a041b8800300800c25930058802a0822a05000124849275ee900028,
  0x84b08b0004088030471c48007a027734003c0801fb504a2e4807608010af00aef0802a0800a67147da4803208001d3080070900c089000ac9e934002c01c6340028083962b00024c80200800a750015a480160808ff900ca50805a080fb2f0000e480560a2b49f000010802a0832c330004c480a207dd2802261a4ef40006029700028451f8f800fc080185505ba0081c808004cd006590804e080009508000ef1d3efd0004080024b09cce4803c081053d000324805a082e64b00006080e6118c9c00de56a458004e0243640034038a3c002408000b3080040f03e095002a02bed8002a08c389b000054808a97e630004426dc98004ec23fd400100586d40024080043f19c83c8002059680001c08001d3d066c880260b69fc004c080a5df000c84851c12e25c03a20808fe1003dc8800804c018005803181800660803cdf0330cc801e08310130005a08026080b609000b6c802a,
  0x80025100b7c0800c08009250816d88006080144d07e7a480b60e411000ea1ca4d4001808052e5008ccc80d608000d316998080420857ff700009c80200800f4d022d4480040801915013d3480540fec94005409d520100000c803e08117a90007288040097561900001880020a30840030544f3c01a80813c9900041486600b33ac010a08002ab00a0a08012387a9c00100815f91001b548072080025f035c88800211281c005a542e00004808000e50845f0815a4a0dcc000208001c9018bc8802208014a1001a4c80144124b400181c4fcc002807833c004808007b50236f4806e080035501d060804e88819c00be080269b001578805408198cb0021608014029df800166b03ac001401fdbc0090b9b0dc000453d60c00080801f0f00de94813639dc80064408003fb7269e880060801d9f00418c803a691cf8000608017cb003e3480380807a230037b4818a,
  0x3714c002602eb58003c0800be9029bd08076080116901f9d48002cdc760003c031a38000a080c5410004ec8018080092302cdfc800807fffc001e080e767003cf8804e085792f00008c84fe0844f7100044080b41f00480342080962f0007cc801e080acbd0089788064bc2a1000600dc350001eb08ee4000c08002ab08002f5005515001e08007cd5d1b0080480875f8b00003080020800c9d0e11b4803a0808353015be8806e1a920400283ac854001a026b48000a030ec4005c04cf7c00180800641ae73e48004080187f0013d480547394dc003008005f30a6cd480720fbf88001e0aa66400a408007cf0d5fdc80160808ac700b0b8802a932634004208000a75b3aa0800c084386d000078803c08038050465f080a408083dd000598826a88ac1403fc077bfc001c902cac00660800bcb002ef880ba0b55b40024583b240056cbe2100028,
  0xad90c0006349e28001674e8cc0026083070900073080ac0818451000b58823a08389ef0003b483840291cc01140d38e4002a08000ad024900800808002bd0101b08004023bf8003e68f8c40006080074f01d92080a2087a3150000a48016080062b00bd30803869b68000401122000038080d2e90019f0803026915000602b5290001e0468ec004e080004308000ad74f769000c08000c71ef880806cc29918006c0817281001db080480800aab007ac0801c081390d000258800e08010f3022a44800a080364f01741880500800b1b0539d881660bc07c01dc17fe54006a080bbdb001aa08006080052f0034bc800e7bcaa8006a08005270472d4855208002e702004081b00cfde000143a7f98000a080018d068dcc80440bb3e400120803bcb0004d8803409c1b0000621b88c000e019e2801380801eef0019e8802e1c5f0c0080080368f00a52c8004,
  0x1e7f000962bf66c001208028070083c08016097f27900000c803003936c000619966800380806df7003088804039e14800680271b8003c841fd0003c08103390057e88016424fd40006080059914c1c080780764d0003008003a1009210802008000df01649080580803b1b019380801808000bf080038b0876f1001eb01e9400120800ed51389908036080063d021fe4802408003f1456ec48030080ae9d003ce480a4adb9f40058023ba4002a6278d0000c080035f014b9881c208897403c008026c3002ab4830208002950213b0803c5040e8004201ba94003008042dd001ea4800a0806f85009300805a08356710000cc806806922c0028080119b000edc80840800c5b001ee480380816b7d0001cc8078084d33f00006480823f78c0000c080387d00091880081a2fe8000c080116f32fa80800a0819865001a9480c8975844002a080c3e30075b880420813919002d648018,
  0x65f0c000f60801079047044805212fcf00066a04fdc006c080036d0c63cc801e0800359cf99f0800808095170002c08004a3060800380230d8000c080abaf002990800a080254309c48c80080806b9500155c806a080045d00d7b88006083e42b00012c8096080000d08000254ef481004a081ed6d00009480d808017d501a11c80d6080042712b550801208019990018b4810a1c35f802c8073938022a0365fc001e08008dd0065088004023250004208004eb024ce4808c08024cd0fd9dc81084c8c4c007209a835b000020804c02125800aac1543c00183c0dc400100880cad0000248006080006705a918804e080a7ed002b44800808010030902a4801c43da5400360800655226e78802a080095500d4c480c60ab708000863bac8005a3306440004030144001e214ce0007813e0f00074329a380016087e037000084870414dd1c000c26bde40036,
  0x1557ac000c0802291002e4c800c04f6fc000a03d5d8000e0800eb1001454800c222874001c0807cdb00045c8038082a75d000a948012a3f0b801181265e8014c049300001812bcb000a20429dc061208002e3178208801008002f9086268802a33aac400480800e210379bc8006080051502cf8880685feec8002e227e14013408038cf004f94800a09065af00003080360802c35000594808008272c50001f4801c04efcc00503f43c400040813f69000114800895c39c005e0806467002f28804a080468b00fae4801808406db0000f4803c08007e1001ce480dc33b03400060803145005e68800c17c28000a8080061f10f2f080cc55f1e8003e080014b08002810b915d000a0803fd300055881642cf9c002bc76da1801e801d78800f4080321500147080ec035e180028080098500d398801e0801dd700078c807a093fc1b000028801e1edd2c00de,
  0x80099b00cc2c813e0804879000f50837e08ff20500002c807803ac34004e08137e3000268805808002c508002d700aa29003e08003b312f634802e080004908000ad135961001e06d44c00d4080605f0004c480780bbcc40022238b4800061217f4000e080042d46e0a08004795648000208009c7052db480520800295005a90801a8d88cc00040811e2b0007d4806e087c68001c0802b13005be0802ca7b748012a080009517ee2480240802cff000a2c8036c06f000048080366d0114f080120800a970018cc80782d45e4002412bbbc00fc080062302e89c844a0801f67008358825e01df94003608005275f7ea0805402a9d8002626a49400821ec6480002080277f002e6480280800067080009703ef05010e7c79e8003e080669b000a84800608003d7007d50803c06f518004e6b8c3400040805f5d00348c80807833f4003007dbfc00d8080035503b194806a0808fb7003cf08032,
  0x80143b00e2ac8006079270000c02de0800700811629001cc8806008007c9001d88812c080158f0088e081b2861c64003c0800e75013c4c8076080c93d0002288056080073702ddf4809a025d88002a082604b00008480920804ccd01bbc0809a0801583014c4c80549b2fa40182080a6e7000160804208370db00060481fecddf2001ae080c0d3005244803208011c5364660809a07f11c0056081fff7000140803c0806791009308800408792650000c0803008003350313e0801409d6039000008804c08421c700006080500802ba9000b008034083f86f000168806208176e3000ac4802e08030fb001ea8803808006853197c88030080835d0005688016080303b008bec804a08ef0ad000058800a08007cd00282c80088d2734001e08f378001c12273000801b7570007e080008b020fd4806c09f10c002a0801505035018809a9e4e64000e257a98003a3baaec004e08e7fd9000018805a0803eef009ce48374,
  0x80356f000600800c080003b080026b0a69c900201478a8034e084de03000034831c65d42c000669ebc8001e56d2f4000c045714000808040f700184c8066080393d00455880760a4a240050141e8c00940800a7f0049bc80f604912800d808000b3023c58802c0b549000ba08c187f000014803c08017e1034d8c8018083790900004c806a080018d009600804808007d31ec9f0800208013f9001c1c805408003b3714fac806408178210015e4806608145f90000f0828209a92c022e080001d09c9f080a21ed0a400208f9b04006008036e3059eac801c08272570000cc800e0257a8002817b66800aa19037c0006034e38004c116b50000e080018508001a3014df5009c080a603004b2c803c2aa0cc0024080009504df448066185d700150086b90003405f988002008012731302f88064b4c60000c60b39ac02c428c71c0014087482d00004c8024,
  0x49ef0002402f5f800183471a8002419aeb000480455a000a80d0890011008725c50000b0804692562c001a081412b000250800608008bd00cb6c8094058a94012c2b58c400c81a26cc0012bb3cd0004641d5ac008c33985c00a202831803d20e914c00726628c0000a0803f0d01c1348054080e027006954801e08005d5002778811c0807781002050801202fb84001203a56800040802089006840802a080028108002ab03344500242cd24c0044b4cb5400be08050c9012ba080420820a950000fc819405c93c002a0800089080010f042d61004008638ef00006080621a23c400841c936c00cc0810cd300023c8004024174004e080050903a9f8802a02c19c0042080d5b5000fc0800c08012b909d5a88012080025f145644804808003df55aba4804e01ed080024080017f080022300cb110042080181d0083f48008083df3700029c80be,
  0x9489000c60819a0b000144803625eeb800023002fc00123c4570009c08030fd00b22880100800823008298804a547dfc00480ecaf401ba115c2000b60823df500021482da080009d0414008038080067f1742b0800a080153d0062ac801e080062f5256c0802a0802f1100357c80b40800b8d01869c809c0bae34001a650cc801b4080007f08000fb02625100a828e720001408099bf005d0880e8205d28008c080016702fb70805206a97400784a1c9c0008080692f0002bc8028065ff40012081604b0000d880720801b310071f4801a0392e000043ff978001405d9b00060100004f8d8a50806a082f365000684801e08227b90001208014080c73100041880a008000e900f4688164080e80f0054108144d41928047e0804eb303021c80c80212e4004286e4f8000c4bcd40001c028a28002c0801693004670807c07c398000e08005d502ae0c8016,
  0x84fcd300003c80540804291002e5c800608005e71df08880020825fbd00055c801c08140590008348020080632f001e5c80460801499019110802a01dab4003008347cb00014480500892fc021005314c01b60813561002e108016080055124de84808408003a10049bc80120800be9003b8880e408000df0153f080d4080011504481880160800f4700294c801e080204d0058e08014ae5cc8002a0802fcf00fc7c800a08017ff002370812c046f9801342ea0f00186c21bbc00a208009250d7ec0804c4d0328003610e5f400180800bcf008a3c8006087a5f1000180800e3ea5a40040466ddc001208001af0800269017ac100a2080022d0095dc80020802ac5009ec880d824df88009a63546c022ab4cf4001ce080720700466480040801e8f01446c804ace5288004608010a3024a44800e8850a0001c0898669000078802a0be9d400d208000e39abb10800608006a3080071300365500360802c3902bcf882c4,
  0x910065000050805eb6189400329513500012080064700d6cc801e2393b00010080183526f310802c08001cf007b0880780555e801d20800ef922f3a4823c0aa1a40030080872f01382c80180800e7d002744802e937440002a084103300012c809808058030009a4800c08043570005cc8220083be1f00009c803c08012af070f2c800e090e9000ac0802f81046338801a44d34c003a0821deb001170801408810670000888010081d2cf0001f880c60805a7f0019bc8120081fef70000b48020026d5c010c08012d104b4ec8002aea4e0009ccd2f68002e43f0140006056040006e08019a905693c82ce08ddc8003e08005ab002e0480342a29c4000c10000df0881f4803007de2c00f005007c001a88c6b800cad823040050032974005a080586f01b8f081da03bd7c03605fa2540004080065502c52c808c08010690014d4805208000c1035b088006,
  0x1aba8800380801549001ac8811e080197913133482a8082ba05000a3c802208f328008610c064008845594c001208008150025388096080015d08001a506c41501560800239006c90802c08005991d95588052b59884018e080033b0086a880640800dd323e05080780253e0001a083e0ff00012480fa0800083025f6880e40802ae30018f08062080051b0078dc80040802ee7004284800808001d3008024801e08007c33e0278800c0803f5f0004c0809c080c1e100057881ccb0e410002008002bdad99508060d2b050041e0801afb01fadc80421ed95000021ad1640018064e0400222f4f480018080027700b328804808593800080800fa101af4880e276f2cc003c570f5400aa14d9c8002202b11c000879adec001c0801039070df4809c9d071c006c080112d04808480260809947002d50800408d8cb5000018800802aad8003c96fee000ac03679800ec,
  0x2255400014080010f0161d8802a08001f301a05480c00800119080019110bfc50006080358f0556e88028080332f0184688002d2e09c002201ba200036085b39100006c802c4180e4000c08007c9b8d23c80b41684640058080b20100165c80321f4e28005a02871400d2080658f0002f0808a08004b1004bdc80d608028c100561080a808001af03de6080503db4c0016803d970037808000890aa00080282be7b0000e2c5f840004d37b8c004a080b4e5002bb8808213bf6c0030080089f00657c80321035b0009a60cb0400060801cc9000e10800c43d328002615dd44000408000c52ea8d480aed0e31800e6080048b024ca483304f1624000a3aa748007412110000820800c411e1f2c802c085e16300002c805a080353b03013080060e3594002281b52000420abcfc002a0803ba50010c88006080df0100114c80480801b3b0fdb248012,
  0x806ca9001dbc806c79109c007008002ef080030501077d003c080060d00795c806203118003d60486540234080d31500150c800e259af000240a3d78000c3fd090000a09248d100003c80300890bcb000024804808031f702079c806845ee2400cc0a3bac02a4080023300f15c8042080134508752880140825361000cd0807222beb40006080163d0028a080120434440010c2f12400121294c800600800295cfbc88800e6931fc0030080027708007c300a0dd0046044f70003201c0fc000ad09d2800180ebe780044080d9b5005fc0809404198802e40842ded0000508018115d20003c08527c50000688010080010f0800151179509000e0800ed10012f4800628d0200030080877f004700819c08036ad04fd58822a27418400580803d3704647c8042080022d01ecc0802a080008b08000972f89ed004e0a30b001bc080023307081880b40a3f5000d4091a8830000388004,
  0x800e9b2211cc80180ef01c00440b99e400160800f6b003000801430a448003a0804c33003c9c8014080038f00be7c801c082b4390004748048080122301941c804e08000e301312880b4acfad00048027de0003008001a524f180801208032ed000abc80a4025ebc001235c9b0001207f084002e253b3000080806b2d006160800c08024f7057908804606356400aa4a9768007e0800be900544c8804030bb4001c0233ac0008080080f528dc4802e2fc64000440800a390024c8803c04a8c00016090ec4100005480ce0800377017818801c037a400054d297080002660484007c0801231016cd4807208014b7009a98802a5adc5c001e0804db10061c880360853a770001bc80200808a410006f4800cae3164000a2fe530006208005510f1c848030147d34000401ef6c001a080c989006a70802a0800a8b04bf148046080fa0d0000f0800e,
  0x8035bf001ed480c40801279001cec805a0801ce1045c3080203101f0003c0801f1b172f288030080076d008258843eaddae4002e22d940042825eb5001500806fd30046f0800a2950a400183d6e9c0032023c18000ac8151c0006080049d0062e880140800e951bb2a080780819b2300055080220800097080009d1bf325000602fee000126882fc00682d8ca40016080a6c1002a008018080166d294150801e0809505002244802a080033da52940803008007eb004aa0800c08001df00d728804e08020890d69748056039380002801c7d0002c0c7d380052080031d0140dc804e0c48780278080214f000898801c080124700897080202ee370000a08000a702ac9c802608018b30018d0800408485a100004881741228e0000608000e508002590b886d0096080008b09f0d88002a3d33c006c080002fb917fc802a0801e0b0045c880460e5a0400560802d6100394085820750c400ac,
  0x8001a3048620800a0802905013614802c089e16700007c808a0800359268ee0803a1c54440044080162507b9d4800c08011ab017da48054081ba1300185c818c02222c0220080634f00063c812c080078d0053c482a639a60800ba0a64ca900000c801e081e03b0000d8801a195c0400180802db50020fc80780617a4008208532000b0118880001c08005b33a5198803208000ef194a8c80580805fcf001eb48066080f4090001c8801a345a24008409feab7000014804804514c000c4670a4006c080188f001a14813e0289100018080011901a000814e40e144004a0e0bd0007002ddb003d2073e6c015608005d1012ea08120433920001e1902b4009e08019330087c8807033c528002408003fd00b340805c0386a80030870278001601cc14004a056f48003c08041330241108090581a500010020a90003608056e700033c802c,
  0x8003710224f4803c0233c400442866e4000a08007795fa7808108027690004e044c4c00140800287005c7480be01c95000268e49b4024c0800269d2c6bc800a08018e50013c88014797150001008001f708003b900969101261000013515a8483420881b9f000120800c3ec328000603375c0008080349d00382480040800e3501dcc4807e0800b115efab8801845f408003c08015f700a2c0803e080019900e51c8112065e2000e60d4aec0052d04670005c094c480028d1569800320803173019d74804c46eb34003e08001190ff3708036080095506725c800a08cf51b00003080322b3eec003608070390003a080b8080581500039081d41c6f3801e2080285d0bc59481c208000b503b500810c08000830246a8812008003b31ad7988006165c5400260812dd50001108046374b5c00120803e2f030a20800e082a4c100037480b2045ea0007808053470285308008,
  0x8014e301c84c8178749db40482080ada10015a08046085374000c022d7c00060c567000862185ac006410911c003208046f90003f88024080005908000df039851008e046464005a0800e750148e08032081057f0041ec802ec8b62000060a0f65100000c803803857c001208000477e154080342125c8000ec9fbb4006008003550279d4801807e4f4007208d9b0d000068800c0800151594110809604cd9c004e088f5ab000038802a88ab6c0004080b53f00057c809208007c9014f78803c080648d000af0801e080ced7000154803c1acb9c004e6d3b4001185ff8b0003801f3a0002e08068ff01c58480f808011c50100b4834007a36403560807c930001d8805a0802cdb065d2c806a39cba000205f4b6000a0080004918606080080c37d000766e21c4000e114db8007e019ef4000c0800e871326bc803a3d02000036,
  0x801421003c68801c041d0000260802ac500116c800c6aab04001c0c6ffc002a08023e30012f0801a0813fb70000ec80880801e7100237c803004682400bc0812ec50000dc803408011471454048006080096b00b880800e0804d8d00dd5c820e0806d39010c08800c0801f6700177080323b6f3c0028081b7d90004748054080254b002604801808068d10023f480061730e800b008002e7d85e288004080008b1664708030aa98b0006603786c004a0801a03006b5080100804dc90056d0807220115c032a08007db00355882d2080d8370002448004080012508001a3016dc5000812ce5400521080180090a50648001a085f8cd0000ac803609d68800e808308ab00007880a2c657cc003e08f978003a08037a907e65480020800eed01f330800601e67c0034c98d9c001e080002508004c70a4f410002082b0db00010c800a08000b50800397078829006e031c24003c0802e2500776c8064080027700bb1480bc,
  0xae7700096080fb1b0002ec804c08003f1003c3c8096726f000068080032b019bd0811208003fd00381c80500fc1c4040253f468001c080003b080046905955100120376a40044039464000c0803bf5010d9c801c080013902c5bc811008f9b4d000014817a0801159003ce08078313090000608157a900023c806a080023303c4b08014539a5801120875f400300802fd1064614800c2acb04003608009591c9b6080181ead1000080802bf302d32080788a2e1000dc220b780014049390016c080004f080017b04606900a40801a89016190808e080003b0800097b33815006e0a16a8003a0800071080010f02bbe5001e09af7a3000018800240d60c008a08009a30029f080240823ac50006e8805826e15800060207fc00544cb14400260801aab18e228804e0803bff018eec80be080562300a860805c08001375d78e880160808ba3012b34803e026ec0002408010e730702886660832f9300016480ba,
  0x9c13ac00360d733800060f736c00ca6b11380020084bca1000188803008008db0107488052080015d03399c80424ee220000c03f40800ae10f4f4001e083aea1000330800e081c1b300028c802a408f8000160af47c001e627fd8002408005d1013350819a080cff700021480640800d4f00219c801aaca1a0001e08046d50026b4803a080202d0009f083ea08001b100e874828808b415100006c8186080092521cc00801a9e3d7c0036080097107f1e0805a08120790019248024189fec000601b89800360800805047e4c802a0800083080017b02a969005e13b414002c0401cc000c080076d00355c801803474401120807183001ed8801a03e5b4001c1053e400060800f070078608098512390008a097ea2700001c8010089fac001e084aa9d000300805403cf48035408013d53cf2d080360800737002afc802614f5d8002405bc300060,
  0x1dbf400060800dd301fe888018080194919e988802e0813339001efc80060801345002a90800e39806c002a710d40004e85457c000a02967000c0620430000c07876801ec08009e30541e0801e080294700ac8c8072044280003204aedc007c0e8ac400240800d79002d24809001b2ac01c80373bc01dc0800409a0dec480063066280012080928d004264818a19605001e03ce2b0001a03bb0c001047e9a4001a0b8d08001808698710001888018080050b5442388004081718b000a808044ab1c8800b408012b9001db0802a0831315000094801e0800679017e008024080060d433fa8802a0800305009b1480a0080136902baac8066080007f080013304fff9007808007552fef08803e0801b7303f044809c043f1c00fa0800d850012c08036879b4c001aaedb2001c60801a2f0d040480261774e8008437b74004aa08003d7019d2c803c,
  0xee784001c73968c00540800a1f103c8c800608062d5005640804e073c74008608028db005638802e308a9c01ee1761e000acab35b8047c0822e130001f0800c21539800d606945c0096081c2170004208002080655f000d0c801e080299b0d9b2080160800cfb002ba48030080007f02925c805085aaac005408088a500b6ec801c08031b10020c48026039c8800520800ae501af1c806c0805cdd0005dc8018021b940054170fc400740800709026e248018281f6c0018080034703422c8012080cca3005ca8806486da800068080470f00959080c4c3e178006c02ecb000201f4a50004e0810c79000a7c80fa080006d3d038080ea080177b00141c832c22d7f4040603c1c8004208000ad57e784802a0810e8f000270808c08004c7016f78801201c714002208001d3074c1080aa0800d2b131e348028080020900af2c8012080568300c678802a08015f70021548080,
  0x8172450011f880f008057a1005258804e2d1204003c1fb59c00de285a78000a2aa7c4001e0900d8000e0d98440064030dec01f40424cc005808000c52cc124800c30af44000e0863d1900023880640802a8b08dc008002082e6190005b4800aa0039800a83fcf480054080550010a0adf3c00ca10b55800a4080028351910084f0162960001a22c3dc000a08002a500ec88804a0807a930157e4800a190dd0002c08006850d6b08806c0802629001900804608184310000b4804aac042000220d989c007e080052707e1208008080095f0037908096080121d00802c805a0800ad90036d0822e0290cc005a08003a10e25e0802a028fe400300d4594001c09db01b00000c800608002d7078a688026080199705d07c806c23c65c001c080043f0527ac802a0801445017b38802a86da2c0030080436900198c808072d1a400cc,
  0x80162502bba880500800b292ec8888004053fa000322a90dc003a081df8005a0bdd44000c080031d00701480200801a2d00cdf4802e0800abd00636080300800047080004f096e41000e08f39c001e080bb1f00032881c00800a81023a78808608393dd00005c813e0855e00424024258000c08007ed2110808026080124701bd9c800a08010bb0025e0807e16104c00600802d71019a7c810a08001b101bc108084080026900978880347183e000082d7b10002e0ddea4004207dd900042dc1acc001408010f30039bc812c080935500858480180805345014dec803010a65400248d3bfc008e0808483002b98802c0b24600018082b6df000070800a0d22ac004202671800420804c7300099c80e4080539f036c0c8540349434001a3fa9780024626450002e29d81c00200800e715a004480304a26e400706e9dfc0092132d90000c,
  0x8aab4006a090906f00001880120ebca40032080663b00133080a6080151f00105c803208023ad094d80818c08001b709254880421715ec005808002c506a404803c611e2c001808050c900f084816e080155f03f2d0801e080e58b00390c803890620c001802c044000c18fe0c00464cbf30012e0801871036a6c814a2e424004c00801f7b00abc08180a37ac0001a080684b000d7c80c4080c98f00072c806008002595dad048014080444b005bf4801808151a90002fc803c082174002e0802b4b000e8880180800c95017c88803c08000c1042750802608254290010248034080040700c3fc801a08005a7036e48806c29a9100078028c4000480802a970523f080280800dbd008520801e08029d50043bc80a208006070af6208006098d0bd00000c82f008d3b8b000014870208056d5000d30800a0801bc500231c802608003770800509011291002e9a1784005006029c000407e2f40014600524002e,
  0x100248000e080e70d00013480c4080003d08002810bb8b5006201a2400036080235900a5348012046550000a04effc005a035a48014c082cb31000070803c080335b038de8806c025300019862f0f000240802ed3002c98805e0c81e40024080020909c54c80d8080074b24219c80e6080064701e0c88004049b0000540802965005cb8802a08833cb0000b4808a10da30001a3af03c002e23fbe002480d61b00144180000b74355880d8080092f0253488022b601240020080ddcb000154800408002d701a01c80780802a6b004e6c8030437dcc0060b26eb400140eebbc0088040ee40012080831b00066080320df54c001c17febc00260801cf90186e880220803419040a7c8030080137b0c8064806e080025903a86882a002f1b8029408012bf0750b08154080043f072af8806c0800683002c10800e08045410023248010080013d01539c803632a948000e,
  0x4599dc015668d2a8010e02b0c400580830c830002dc801408026ef002c3c801016968c005a0800ef9031080803615486c00840300e4001e0800d8d3392108014b93848005aa38ea400420806d3f002cb084320800ce30028c481322295e8003a0800a5706249c8024a2423c000808000b30d1c3c806408012d101f4c4807808fe4d1000054801e080ecc9004cf8800c6f5790001e0801c550574ec80c2080009d080028d021551000a08652c007e0811a4d001200800608013490074f480020808bd900457080b20801c2b0363e480c80800fef00e3e4813608006fb0098d080440810dd1000278807802a0c80142766164020c081148900089c802202e488001e3f1c740032088e3bb0000988004036b10004e080037316ac4c803608121f7000678808c0550900078080913d002380800680fda4001c1dda14023a0800b8daa73a88110089657100002882564edddc002a,
  0xd75c8000e081800d0001b4807208012d10c7c8880180811fb3000ff880100800a9f07e048838a08001010159fc80aa0800b11002e60856e0801b91001ecc802608014bd0396f88060081929d0003c88052031b3c002002d34c000c026474003cacafec003608013af02f04880520ec964000c080c1cd0005c4803208001fd0e3d688010080c7cf001f088014080a17d000dd080400804b490016b080120813d8d000e4c800e25de3000540802b33012448800439180000ba0825037000c54803208014330075b880640310e0000209fb140046032eb0006e08039bf004e3482ce08052bb00af0880500803e09003de8808284ffcc006898093c0070080051501203c801808140db0000cc819e08361310000a88002080557900f64c802407817c00840ce9840120c0772c02d45003c400240809995001be48050081825100017c801614acd8000c04a9d00024b09a78007a,
  0x8002e71817d08030b780d0001e08025b100f114801a026ae00004502068001a08059d1004e44800602d4d80076271b9c00ea185b3802a008168c50021d88032080030505566c80d207723001f09811b000320800f2500c224801808004b104b0ac80540801db30672f4800a080152b0792608006080e5cf0044f4801ed3a5f8001a080006d064fdc80a8157aec004604ed08001e080271703a0ec80020801a51076688804861ffe800ee0800151080038f01a9dd015608072e301791083020900d4016e02515002160808411000efc804c33a6ec008408044c9004f748014080151f00170c80160b9d9000020484dc008830429c0156080490000c2c04780006080c72d00102c804a080146f02caf8804c082f2810001e0802c01a4e8001e08842b10000d48028b6a9b4001a0b71d8001608005990260dc80c60800511043710800e0838e4002e,
  0x800125170a90800cbb23a80084a6dc1000085152c000047e2aa800123f6fb4002608002ef10df3880700802c0f02b0688044080489700fbe0802208024cd00a91480320801a6b005c78801e029c2c00f4262a4c02e40813d2d0025cc819084fb04003e0800ce300145080ee01cca400f62e348800bcd04dd000283035a0000808693a900005080180814b87000da0807e1b423400280800049080033b03708d002c038fbc0022258c48003256555c00960fe6a80024080397902bee0800608000e9d5055c8052080002f058d7080260800ed532ff14805408011a5001f24815410db2c003087608403360800ddb00f3d882401dbc08000808802630001488036080be090004cc809c17d8b4001e0800641084fc8802a080109117f76480120804c730116608036080582b000d1c806c119734000407535400ce11a78801560801ae3002b4c80ee,
  0x67944003208021af00642880160804a8900080480080800f7f003b24801e0800259178a90802a10000537063dc804274bb28002a080077912fc8c800a08040f700c7b080300806d0f000f9080140586e8004208047dd002cbc80280801025022d648014080035f08003ad0128450022080563902e3c8801e08002d700f15c8002080ba5f006158800c08116ab0001f0810e12a1440060372d0400060800089024fe8810208125d100190481420878f3d00012081d00600800054082db89000a488354085e3550001d081d40bee5800462f10b4000618f210003c9b1678002008032cb02cb7880160800709046f2c806608008bd2c8d40803c080132d3d92d880320800655019f84807e0803c010021e8800a0800841006c0c805c06059c03cc0a7eb40012080151700196080343595380012028fec00480802fa5000cfc801e0801b7f01ca88801a2e741c001608036110090488026080067f04874c803c08007c3205ea4803a,
  0x68f0804ce0802ddf0192ec800a361b7800360800ed50a425c80120802a650081d8802a99270c006c0800bfb62012480320ccda8001c08341f300012080362769b40030080057713f0ec802c08549b90000bc811e13f38000e681f31c00d608071510055f880129c8eec001e08000a702c0e8800c28fa100006021e9400080802309002414802a080085f02de60800c08b39450000888064081ca530000c0800c080025109ae188170020f78033a1428fc016a08059f300820080cc0801127004eb88004080009d8ee12080360802e850012b4803008003d732d4448036d5f3d80008081ac950015c880460800065080006b81cdd50078082442100062481e20244d800060801583000dfc80340c188400507301b4003c2a96640012644fd8002a25a704006a08000c5021900801e08000ad045c9c803824e77c00580812839002e74822808010a30a00a485b208079a30006308012,
  0xb18d400120578d8003c0808f4b001cd0802403cef800040805ad3000ae080960801da70008dc8014080071f1030cc804e0800409008110804620baac00300801675173cdc801a0808023012e90804e08041bf0076c4801e0800265027cc8805852a9b8008c0802e9300ded083960806fe9012f7c80246df834008237a8c80018b77c3800a2199074002604d7b800f408091db002a908002174064008a2d828800480801607008fc880b2080023b058a7c80301edb240012080071300b58083ae0e354400180804625018dec802c98864c000408848d500002480b408c754003e080109327edb08012080246b0050cc80300841a290003ac805227784800de080aa95001d1c80680871fd1000074813017784c0066080004f080012563ae31003202fac4003c07e58c00a8080cd1f00069480a8150374000c0e20b400061525f0003c202af80168,
  0x8152050007f8800e08013df09b2dc80460800abd333cf080785332e0000607f224023a1435200008080047f024e30803c0807a9f000e1880068a5774003a10e4c8000608012710022448128080074b0022648244085d9e300018c80a8269a8400aa08001d30c20f0801ed773ac00600b8eec015a08003b902946080f60816f1f00029480c00800fe900b6c4804408035dd01331c802a3deda8007821c15800460818bcb00138c80bc03fe6c00d2080003d8c4880801c097f7d300001880020802c770026d480302ecef4000608054eb026a58803a0800de5011a8480e4a7fae4005c1079cc00ee0802dd300070883ae080017500999c8026080041b0bf0e080127e13c4000413e68400060808ce9001128807208006d95b533c80620800e4b001180801e080183b00607c80a808002690800529012525000c0801e95051734800c035464000636f6e80048089c99d000028805417f680005a,
  0x6c36400240800cc71947f48040083b91500035480603ac6a40044725b34009c08019fd001a0c811408003b3011224803690b0e0004008004eb073860806008444550000608024140c58001e080c109000384805c031864007e0b1bcfb000008819e1135f400104dea1c00f612d3e001d6213cec00a80803f8b00046c81aa01cc70004602a47400380835a1f00014c8004080284909cd2c800c0803995001af4800c021744006c16182c003001fe9c00f60800be10ce0e8800e08004271ed2ec805e045a20000c084062b0000a8809e6db48400340816237000ad4801899f4a4002408075bb005e8c800e080024b02f33080ea07e6740066080397d0319f082e249855c00d8080c8a100076480c0080051b0259f480be080004909240080660811a7300039c806c080406d0005dc803c0db54c003c08b994100003c800c08009590b4e7c801299a4d0003c,
  0x8010910425b8849457a6900028081125d000420803e07b44c00180815901000ea48040bc4744002a080281b0007e08038080690d001c70801e25bdcc004e0807e2f0003088004081b4a30001508042101a240066080003b08000a304830100307dc160018c080821f000fa8809602c8140014a01d8c003c0ccfdcb0000048012114778004e080166922b514805401e5840060328124001208010f30256d08036080fbb70014e4800a3000003c6c9f080200818e4b000310803c01d878004008003b9005bc8801e0802417006c9c801e0800161151140807208058c100762c80c61bec7002280800139078a8080c608003553a28ac806c08087bb00033c8068088304001e080546100079080162c346c007413969c00121bc15800840800b510ad6b0804e08007cf008e6481e40884c3100005481aa080016707cd88801a08153af0003dc8030080047f024d948066080049300b9488018085803f0000b88006,
  0x806efb000a48801c080061f025530801202b4f4001808055670016a4803808033fd01658c8034081cbd90000b4802613bf580004080127d000d50807e027b04003e3a07c8008a080486d001ef4806008c16c7000044803a080a4d50003f0800240bf1c00280802e9300357c8042082239f00124880080a4561100000880403a96c80002080a2d10005cc813e0838e990001a8801c08142430000f08002080167501d1f481720801c9900100880c6080006708a3548018b4dbb404fa080493700992881381e494800160800f0d50c61c8006080008b01c290801a0805bfd0005a4807e08011e70d26408064080cff7000168804ea2f2340050080259d0029d480063137f00088083774b0001e0800c9573180008185a3800ca09906c00a8086158b00003c80cc1b2d0c0026080d7db007e70805a03cd04002e599fa00086081160300384480f00802d4300061c806007237c006a08003cb015a208204,
  0x800a8100a52c8094080062f042eac801ea463b8000802064800960cecd4000a2d2aa8005c10984000ac08001eb0150a8803808003d1021278807c052680001a0800af3006dc480b8080013708005e702265d01b2080151120c6088072080211302b90c81b00802ccf0466fc809a080006d098a008072225f54001208000c50cfdc8800e0802a8906892480d00804aef000a5c80ce080038f047a20824033e360016854c65000040826eab0005e880360800bb90a6d34804e08005930846c080260f5bdc006a2023e00038179d50003a0803e8700260480320802a5501c5c88022481014005c5c954c006a1a49d8004a080615500056c80181c99ac00100a74ac300000c8060080038fc433bc80120800c310261c0880c10d54800040a7a6000120800233087dd4807a080033507f11880420813fcd0003dc80660800529080065b0048590040b438e8001a0806f9d0024f480660802ce30114f88078,
  0x8035770236b8806818e6780036080446500e7ac800406c9240012855fc000300806d2500daa0803c0800305075318800608011a1050a9c802c8520ec00b4afa0cc006a08002950656288026080e93b002a14803a0800287080042700b29902f608012af0023d4802e0800bdd0035408012086fcaf000054803c08005cf00f4448006b54358001e06b0f4000c1373c4000e080732b00095880040800df302f6a0801e08033eb001434807ac51c5003ca0802d610457a480720ef8c800540803dc1029cd080fe080038f036e7481e61c92e8004808445c1000488800c0801feb0eda60800a080026b12c8948014063454002a02507000060809d61000334804608001f3013f388090086c4ab0001f8811c78e260007e08034a5003d4c80ea0800bb700f6508010091e90004213ffec002a239c5800121425e4004e08cc8802a03fb538001408005cb004e7080523a9adc0110,
  0x85c9930001cc803c06d8bc00645405c4002a13d100000c0fefe800140800a6f0043c0802e0d992c00900804d330079148006039558000c049c2000021cf07c00f6080002b4369308052085b36d0000e4814682480005d408000ad061c38810407337000dc080009506ce588062153f1c00480a288c000a080014b0800397013dd100084acc6000461cc554003c080568f003684800608007130221108036081bb830008dc802c083f8c000c01e0ec00c69dfb6800342b13400006b2ce9c0098cdcde40034080017f28f38c805608003f1057e90805a06f4b400c0658b94033c0802f2901ea3c83fa25ef3000061e9e4c003c223adc00cc0a00e4300000c800c10d4fc00780802969029004802a0c7ae800260801183013e5c8030080026903319c808e312450002001e670008439a6580010,
  0x802bbd027bb48052023928001a02a1c40066577df8000c0802285002e10800a34ba1400ce02faa000820885beb00005483b008d2ca1000034801608000e534ecf0801801a2e0003c1f738802ea0805b2500eaac800a08001bb4eab00810a0efc540058088c9090000cc803e08002c50125c0801e0800b3f078c9480ae0800281008198800a086782900005480120801ea100ee50802408041590006d8801a08002f91f292c8010080033dd89d5c8008b89d8c002808a4ae500008480aa08001c10420a0800c0552080036080035b0a2fec808809aca400200c0ed7500000480420555680040145cc8001430f0e0002a08009e300313c80ee08014e701be1080d808008e1005340802a1f082400bc96aa9c00060821c310000b8803a08101f90032f4812c04aae402540800c9d02441c84b608039ef000518804608027c1004aac80149684a4002eac00f8000808132e9001318802a,
  0x80259705bbfc815e080abc1001d208102225b240070084b6c1000144806877d77c005e0801931003c308002080264b00679480540810be50009bc807e080158f002798806c14e4f000820302c400420801ead007218802a27324c0110c70dd400f6081917100134881d20800cb9026fc48054083464b00005480020800eb7001b0880369191ec00dc0801a110031bc80ea0800233197e8080deb2d964012298eb800012362854002a08c65630000288064080050900bf408084080395b02f598800607fe0c00b00908a4007c081fe8500054c805608010af004fb880b408011690176c0810007e54000840803b21004b48816a034afc0112080027700c8408140025cc001d808001cd0c50d0803608004c70a578c801e08003c7076968804e080090700e55c804403fc8c003608019cf020ae880400aea680002080785900ed9480786266b400ac12ae0c0024081231900066c805c,
  0x80149f00cf3080a86d87e000600806f7d0071a080560b02ac00300800fa101a1f481060806c55001d88817c0244f0005e0fd8fc006808718b500002c80280ee65c000c08002b304f0ec80aa0890131000028801c080028d008790810408114c50003388340b797380026080010f08002410d24ad0066080e80700055080542c1e18003a095075100000c8056080589700e648800a1cf22400aa080092504378080e801bf30000c08135fd001398800808004ff0583b8801861f078000403e730000ec08f840168037b4c004c0813a0300054c80600801777000b6481da080e311000108801e080340f07011c80180892d40056da7040001008000c10863a080d8080019100de30809e082bf4b0008a4800c4c6454005a09f8f801ae081ca0b0001a48116097e59b000020814e0803c97001f4480380803b5901e8bc80660800c890091788082080036d005fdc8026080079f006b68800c0804d950017208022,
  0x33b644001e080079d00ef3080040800905036fa880020804e3501c2a48030106784009c081ec310001ac8016080017f0800301013b01000208b3240010080002f1d9cf4807208000ef6c51a880500800761003e388016080016f080051101f3a500620802ae3002038803a03b7cc001e08002f503e8c8808003ad9800461315d40050171f0400729edff80030080033b19502880360592ac025612a05000c608016c300632483ae01ed380132026f94002a080033500e010800837088000de08001eb081bb4802a08000f1022490803404b1080032080006d073c0c80300836cc100009480420416c0000c5206e8001c08084f10003f0800c0254b8001e297f0c007a0801159000da8803c1218b00076d7588401e208749830001008172cacecc0044080044329ef3c80901b253c005437a50c0022c25278004408000e301450080cc9e2778013c,
  0x1fdf4027e4287c8003003e878012a0808a35008eec801408d168f0000448064080189b01ae2c8002080011b155540807027c5a00050080025f080031d0070c1001c0845823000078809edd2fdc003608057050093e0803479195803da0802653002954812a08001af01e150804208033c1020c1c803218a5e8000a080363b001c2c804a0806265006be0801e05f18c002e080030517ffb8803c3a233000682bb8000090649ee0004217902c00160415500026080a69300059c800c24953c002a32247800062c990c0034080001f3ce0c480540fbb74004208037f7000bb880e6080065b006fa481bc081d50f0000c4801e070f280054082030002e353e2c000608000970d3ba880fc0800d550f29d0806e02bc94000a466ce005061b266c000a025140004201f2b4001e080026500c18080d2082649100009c80301411d40038,
  0x810f5b00522880ea080280d000fd480780802573004bc4807e4c214802fa084b3a900026c801e07e068001602985c002002429c0046080023300c6608024049548001e07317c00300999cc0024053f4c00304c96bc000c18bb5c00620c3da803c6080763f010c94803408004251aaedc8014c2563c0016252ed0000c074d780050041d280088080f04f000f78804833cca8002a080202901776c801808007db05ad44802a100006b5184c0809827b590015cbebce801060800c950033fc80b60feb600028080003d080047f103051001408006fb05d1b880e220718c010425e5540372080413302454880dc188e80002a122454001a870a28005408021a10dfa50801e8bf004003a08ac8f1000060801ec3264c000c08396a90003e48060aa193c000e02e0700018082746d0005c0801617de640018,
  0x8164f50000d08034080af130003a8804e17e44c003c0f36cc005608001bb00ddc882860804ab103860481400e83e4003a0800649009108806602580c0036081a2450007508002080d1d50018ec800a220e48002a0e763c00c60801ca50017e880260800be104882c8048080026b00c10c80ee889f8000680807a1b0004f080fa23dd8c0002214ef800cc0800e9b0390a0801e03e614001e080018d015b188028083fb930002888020080125f001ce8836a030b9401280800e5906802480e40586cc0006080384700766080240ed7d80028080080f009c18801e11727c0026080023b0b6e00803410ccc800fc080010d014ee080d81ebd30000e0803571000c148024081a7d70006d48136212520017cbaafd801140802ecd002e008024c5a4b8003408030df03dc50803e08006c5005944808a0800ef932dbc0801c08020ab0bd1c8803008004691f1bf88024298e60002c,
  0xabf3800067d55f40040086f0bb0000548062080004f08001c905147900840803e33022fd081ce080da7b0001c48012b4fc1000ca081ddbb0002048080081c975000254809c07a2640004080bdcd003fe480962f48d00044080146f000ed8807c029f70020408000070800011240a6902f0945a58004e08075d101b364809446a3dc00060800e595eb858805a0809aeb0015248012933480000296f02c001008005093b54ac8008b69224007e08024a1000d30804008014990117f081c40802db500fde880c613b494000c0808d0d000bcc80ae080399b005cd8804608644a500006c8072033c1800848182b00008092b4000240829c7b00005880d6081690f0024fc80b602c420000408019b5000fd88038166598001c97b6f0001a0feee4004c080042d01979480120800c7712ce40807e0800cf703f59480261b13280096268d5c00a203b6080186080137b00157481b6,
  0x8040b70005a080020816bcd000c64801c080051713b56480080801c3d0008ec8084032f3c004e4471f000280801aff000ea0800c0d7a7800a40809f95004b8080820800ae70020c481620800cf10da2f8825e08350fb0002c48024080759100111c80020b8cf0002e0801337008b14800e82ecc800245491d0004c086e0cf0000d8814608004fd08007c3003855002808136c026608030d7084d3080cc3111e8002802d8b8005008038350003f8808208b44b7000084807e0802e3300058880740809bdd000dc081e408000e305545880a4080036d01f430811e0272c4008a03cde0006e08008ef01e224801c080afa3000294800e49a510004e0fbf44001633e86800442a022001b017d70001a8080446f031f5081a005bc10005a0e255c00120cb4e8000a426a140024080d8e9000e648024705c5400060371b800180328f8000608006b91ef99c8002,
  0x802a130093fc8060080092b0d73c480320a43b81000008800408139690001b0805006c3700024080036d00b4e8816c08006831ef8d083200deb5001d808016b52db2208008080059373cf9080040801c190456a8803008004cf015a68800eae8dbc00964ec7a0002e080023b60fa2c801e0800059046668800c080089f3d3ad080d410ab78005a0da7d4004c080f0cb000dd4800e0aefa000240801fff009f388034080a0330099f0806647ef4400143f23a4001e2c5640000a0800101041d9c801e0800287005bb0800e18d30c00b47ff0ac01f808009490c9a3c801003d0740054080a0d9003bdc800c0801f751401b4809c08012b3001a7c80c6089028022a0802bfd008e34817e62470801c8036948020608005ad09fddc800a08a16930000188038d75238003c08000e30274308006081770100062c8072080095f04cc00802202ecbc001e080009d04728081500d06e00060,
  0x255c8029808d8823000048800c881850006c139f0800241c9dd00008080042d131b6080120800fb5194984801608025ab001bf0802054cfd0008808000ad08ac008072085580b0001d48008087c64007813635400060460d0006608007cd006d24801c0808ee7001ac4805c09af819000014808e0801a87005c2880600cc4680144080249b0122d0810203870c0002023d580048694e68004e1205b4003c080244d03e024803aaf839000980800a570356e0861608203570016bc8032080068552d5f080480803b03004280801e0fe6e40016088c68009074cf58001a6dda340012248960000c0afa48001008003fd020c88800801c928002a08013d90aed6c80820276000012080016100d5e4810401b6f402a003181c0016081307f000b888012080010108001a509c39d0096317bf800081000013965558802e04fdc40018,
  0x1bdf4002408001fd08007c9007a9d0018080059fcc1a0c804e0800f5b001040804e080009709403c806008048e50038d480120801ecb0740c0801c080010fca807880121002e40002080045d21e8a080365c50040030a2daa4004e087b03d000028801608080ad0043a480e6d60780000a080009708850c80260801ec700ad20801e02545400582fe6ec004a372160028808003cb1c025080820800f4764e45c811c08dc17d000044838a0800aed16864080fc0813b950006c880069ae3bc0052080061f2d73c880b40800f9519fd7080020800ce32e07ec802a5572b80040080359b004c98802401c8f00026078cd400520803ad50017a0806c034ae800480a37580006080064904284c804e063b70000608046450416ac804408076df00121c800c080074b01f7e4809027c34400280800cc7001ee480b60807d8f01434881ae080018d1ec42c805405f1e4007208005090c11a080560804d270010fc82ee,
  0x5c888400200802c57000c2c804c219c54002a42c570002c9951e80042080013d0512d4801c081d951000444800c19602c0030168b4c00380caccc005a080116306e1a0800608071f501a5f4801c4a463c001a75bab80006c1b4ac00d00364a400245589b4004411ba2400ac9c38dc00564dc21800663052c4000c20d2540024300854000c98a3f4001202e7c0000408002e30219488014080467b0017b080548e1378004608004eb006eac80180800b5d02febc805c08030e500108480905a4e04007ea54f78007c0271e00144653298072c0802c87097f80800c72b6b800084c1d08010801ce9800240800397223700803401a748005a08abe1d0000b480263e5c1800040642f0003008000950800137086791006e08001cf1a45b48022096390003c045d380062,
  0x8013eb006b2c801208001d300b15880ac08003290083d080480322e000443fbd28014212312c02f603b9a800a60805e8b00113480aa0b32f8d000008804c0802273011130806e8ce35402bc080c5090001bc808002451400640360fc00241cd5d400fe080003d2cd050800a10c794001e0ee8c0003e1c9f3c0022080092f007680801a080cde5003964805e198f3000360807781014f7c8002839420001c0801fe100b5f8802a0800a6363dd9480380704cc00120801e130bb9008022080864d00b124801a7852d8000a0805cf901a0948014afda14000c9d1ad4000a0800b5102ac6080080def1000405d41d00048218d00000e08001bb08003a900fb75009a0801115002b5080420800f5b000ef4805a6f1f3800aa48cf1401fe08012410270988004145fe006aea57dc4004471cdac001c48adac006608041ef02abe8801e,
  0x35ab0052008000a7059d30800c08001df0d9308800c080058105ca6080304ef6000020080ca8d000440806cb7fbc8004e49753c0012717e98002e080043f712ddc800e080038f03913080100802a8901ebd08030080a463000cf0800297e20c0042031fd8005a080726700187481860800b2d06fe7881a40fc62000040f64980078203778005608007db08627c800a0809cfd00b8388026c15e3c0040080015b2cb7f4801a103708003c0803109002cf086a8080310306f3e080460800d01406dc4801e1409e800020b81440040080035f0069cc800608019310075188024092b80002a0800bb700b274801e0804be5001ad0800808c96000661e3ecc005808013bb007e54818e080011b080023300cfb900700698e8000c0802b3100081081020c2a24003e08003d700ab70802e08047dd001344803219e110000c1bfa58003608008e1010c6c800a080016701f0f88026,
  0x80001708002410ab11d00367a2210000652cb8c001e0800269009d5880040800ef9022aa0802c0804ecd001648800c1b5030001c4bc88800a21a83bc00980df40c004e0ac7d800300800d2b4b49788082082083100008480320803a79008ea0802a46d6ec002a08010c929598880c4078030020c4065980570080006d098fc8819e032e6c003c0803a3100140c805a0801e95000df08010081183d000570800e7ad664001608011ef000e88800c0747900030411f900018b71140000658cd34001808003fb00a7ac803808422db00008c805a1149a0000a08000e904a2a48062028f48001608002dd00eb8c8054080143317f85c8042080b1b900177080780800089a97f408030080055148e7608036080b5bb001cbc802a083b13b00012080080800233080036d0231b1016608007c3005d0c803c128f7c0012080150b005358801e21f38400b008b43c0022081b655001a28817c,
  0xc4a0c4004e0800185054d808014080079fbe02f880220847f69000114800808114dd0002a480a0a7cc4c00d81acab4000e080166f0d80c880580800e873d3a88804a610bec0030081d63300009480061696b8000c01aef0001208003d7d32314805e080678500093080d4080013908001b10225c90342080146b003bb4843c09b814003c0801ab10e637c80420e46900002197e7c000a0800907003e5880c20812c010001ac805808015110050c480420890a0002c0800c83023dc8802802638800326261f4001615b478002ca6093000820800d8d002bec803e0800209050230801c080189d0011e8805c08070c7000fa080120e15e40034080683f00774c8032048df00004077ec8003808823c70000288064080058f05a2d083720235740386080075127b0c081360800d850029ac80d80805fe700030c80660843181000048803008002390a9d58800806fad8004c2199f0001a,
  0x92ffe8001a080059503140c800a6f6b70002605c1f4000401b324000208148a3000548800408003e500aa7080ce0ad5e4002e02479802b2549f0c06c249b790002803da4000300e50e0002c0212f800060843efd00009480240842deb0002ec806a08000ad08000e303d861005a08004812b0ee4802a08176b90024a8800c0866e21000240803808002a5bdc6d08040080029523205080440624e8001e1e705400240956451000034800a0811b000320800b8902599c8024087085b0000a4800a080017b6c63908030ac6470004e082e93f0004ec806881631400d80800455038aa4801e082bcd3000118801c863e80005a0800abd21d8e4803210000470510f8807208005cf015d648012081ad110006e08166502f2c001ea4290800ba080013d0255cc84fa0800aa900743082d40800a61011c58802a04cf140032083b00f00035080060819dff0008fc801c01a88c0018,
  0x85479d00004082be085112500038c801c37cc5c006031beac000e03e6f0004c0800e7d0ebd2880b40800e7102b3b0800e0804cf30037ac802e1830d8002408000bf0160b0802c08015431fdf98802808553cd000138810828f99800300800b6f00c918806e07c72c008409020c0046081e4e5000138800c0a1f700014080018d01322880301798d800700da9e80060096528012608045e300c924808c0802db5011854804208005270233c0803c0c7d0800a05bdda8001802aee8005008056b1000ad88058082c38004808faa803b664f0cc041e08002411c00b08006080152928ba8c800e08aff0d0000588060027818007e0800ec304c39c80040800b5d002a54806817993c004008aff3900005480960952c950000188008080116f00d95880840847f4b0003d0807e080a231000184808408003df02ee8c800a08075eb000ac8800c0800265069420800203b0d40082,
  0x736f8003c4794f000c008001393af11080a8080049d15db60803e0800907090ed4814e0803b9f0185588086080258d03d3cc802466e854003a080074f0feac08050252be006a0122220003219045c002a04508800482ebb38000c080046903bf80807c11c958002008000970e3fa88012025324001608430e5000078802c08011811a31208088920e50006808002650244408004027b880006080038f004fd480722e3248000c0800e210015908066028eb400b4081a8d900039c804408031190119cc821608a668003a08040a9001d64809e580e0800040800c77982ad0806c05d1c800f201d41400ea0803c0100f980834eddb9ac001c08032b305a2f4800c080019906dee480240800d3d01cfd480320437380004084eac90000608012080197900252c80300813c430006cc8062080c69700015880160800b2d01485c80a8080909500062480b63609700138,
  0x1398fc007e08028670cb0a0804e08009e30bec8c8038083935300016c800a03540000e60800e8f0028c4808808100a3000f0c820408003fb00aa6480da0800d13001858800c05681000162830140026860768005a246224003c0801e0100c7c482b00802383001254823a0800287c78f18805404d31000140800e2f07f588801c0e385000ae080035f75f834804e080017f00c678802608043f100053c80540801e13006434806c080134909df9c8012080147502ee288004089d0c9000060803008000d301ea8080023472c400300caf54000c05273c005a08052a5014ed080120800bdd028dbc803408024d7005034805605d4580462cc0d640042080a153000e508006035f2c04c0080df870004ec803008030bf055c2c80360801e9514ede8805608029ab001354802e08009a90cbdf080180808963013a40802407cf98004a08027170009dc802a972a700036080010700da54802e1fd0880030,
  0x1b32000180804b85002a70804202c0bc0078106d54000a08001e700b088809208001070f814c80040a8ca7700000c80180802ce300408c803615366000620946da3000014804e08004fd080069d0046c1001e2869ac001826fe64004247551000280423000096029e5c010a08000c50f6dc0805e57e6ac004a0805d13005c50827c03a0a803a64a7e1c00085d076400040800191a0653c802c080094d0234ac807c19b3e400420800971042840800609c5dc100000c803c052b9c003208e93ad000038821a080269b0227c4820007c25c00182cc1ec00422110f000282beea00056080006708000e30b208500220803b8103f33080140804c4b00227884920b93475000004802809239df000024800e08005db088378805a0cdf04000a08034d30143108060080194510a250801808001e708f04080207e2480003a3f297c004a0affe8002808007d30046388006,
  0x80c6a100021c809e080038f007498804604d604005404763400980801b25079fc4802430ae44016c080044f01611c80c808022bd00908c802408004490800755004ed50016938e50016e8219040084216dbc0062a107680006647524003086839c006ab644f8005c6e17700070080258d074d9080840800cf7003888803c1a943000320d324c002208db995000048813808004d50057a8829c2efd20000c08000494b51b8801e82292c00a804f3dc005e10000490f2880802a0804253002c348072080b983001998803e080025f007e2c81720800bb70074b8829608008e108a014800a08956cb000018800c080002f080003b979e3100060800abd0206ac802c08069b3001b148064084fef100011480120800b9304404080509e0ba000d8091bd4d000010800408f6cad00004883180207780056080307d0008fc805808032f300287482dc08023ad076e6c805c07c1ec0064080021d01608c8002,
  0x5cd5400380800119029eb4801c081a579000204805a08b8711000030821e022d44029e1f4a780072080e6630000fc8006229908000e282ee4000a4cba6800e0080121f003308800c093ee00036080701f002cd4801e0381880012157c9c003a019e60017608003a902591c803a05ce8004860800107490a3480025033500024778348000408011c3002ca0807412b79800060800b990013ac800a08018e5009018800808008ad0933b88042085de8100002c8004080042508006cd003c0d000239da68001e080014b78da74800a080033501b1c88060990c78009e03d03401bc08066eb001114817e080127d0616c8806208007eb02d55480580842aa500003c8018082f37100006c80aa08007bb253040802433b19800300804fd90024388022080092b009804803208001eb1253b080ee0800bf500c5948030086d8401b8035554003408009f500d23c803e08025970024208076,
  0x3e4cc0014457c84002a8e1650001c0801d690014288030037c680068081898b00104880f07a3e58001608003010411b4801408013d501d05c804c0803079032dfc800c0800407087714804208120b300090080681a42b002bc080373f00cbb8801e37dd0c0024084b46d000054801a9cc8000004080ed410003a8802a021ad4000e17d6c80028080245f05767880a4570c70000a0804531026e8c800e0801253001e40802418bf38000c08076b7000aa0805202a7a40030084bfa300003c803208028d90005c884681f56e80060080004309da18803608002cfad66d4805e08008a5c2544080780801d950a5ab080020800f4300340c804004b9cc009c08029d5002ebc8008d0b82c00420801df9134600803481355800c03988f8033e080f503003cc480640800161351e948084080c88d00540c8032c8a518000a0801edd00843c80720804603003d50803c084d4a70003d88006,
  0x221e08021e08011ab01de24800608091270001908018149f80001208216890011cc80460805b97000450805c2674b8002e080158306a20c801edaa4800048080102503c7b080500800dfd00953080b40800373013388802422bfe0000a0991a2b00000c80c206e58800a80803a630070a8810214683400403447e40012080f743004470802a0bfb2c0182cd60d8000c323b60002208067cd0017c4801a080071f0147088022080210d0177cc8026080f8c9000128804608052c901518c80260800bfb05a8c0808218197400480b844c004e08000430800083044bb100080800da30cc58080460800b9952d454801808000d302468480c030284400e0080074b0674b480a2070e40002a0800529023cec8034283ca4052406b60c00286a7afc007a100062b006218809c0801fff0019c0800405f65800a8080059f0234d880b40800151b33d008036ca5654001e080cfef0029588006,
  0x80015d04f3948144051d0c0004080220f001494803c080422301616480c008018d7084bac80480804be9012594816a031be00006080057736563c80340809b5100114c8056080004327dc40800c081ed970006b8804e0c91b31000004805a1a86480064080074f2f859081a4021828000c300ed0002c080749b001a788010970158002c210320019008002a501a3408006080653f017a0c803e27b45800463ecc1c02a60f63600174080480701c21882a808008590691e880060a000c005408006b900e5848048080238305798c809c0807a0f00457480180801039009fdc80127959580028558eb8003e08011e703c20c801e08023c9003cb0802208009359d481480920a26e5500000880a00805ffb00058880e6224c6c009038582c00a604e0f0004208046250053ac80202807a4006401b354002a0800bf501a250804406e9c800a652b29400ba080098f0071588468,
  0x804a2300c3c48072331cc000720822ad7000a848010080214900480c8024051a74000659da08000e47233c0006080009501e8c0803c01c3b80072080018d08003fb0094b5001803c5bc0010080235301341c804a0f7280004c0805213000648802608002ab00b044808202be7802281d13a8003275b44c000a0800fa30012f080380627a00004080f689000288804a080120d029e24801002fff4005608000ad686de88144082946d000430827008006df01283080ba8abdf402080cec94006c0804c4b01b00c806008007376fda7c806652a5f800443ad660000401a3b80008080065b0269f8802a3d1344002e01c7e800142431300034080007f14fa78804a0800841004d8482100285bc002e0ebab80042081d80100042c807e2a2da8004a08000e90b64ac80185c98640004080060d0442ec80300804e1d000384829408052a5003804808c,
  0x1b49c0072d35058000c0f1ba0000449b5280038080f0cb000188801e7ecc94003608012b3032a4081002c61c000861072ac035808000a304094480747b55ac0048080144d017164800a080004916432881140803d1f0023d08236830884003008046e500c694810001d7840020080321d004b1480340802a97000984801a0803d1900189880660801e0701570c80165583f00026095016d0000148022cecd60001e05f184000e02e868004c085e393000030801a080b4e3005bf48048080c59f0004dc806c0bcffc000a035e80000e085c8c10000d480220856e0005a0800377263a24803e0ec3b0004608058f1008f34804e6f71b800c00801b2f0504d8808a6076a4001e0801b9d00cc78807808006c503f348804a08e67c00ca080002b05c2e0820608015250dd924801c080152901110c81ec13ed14007e080011b0bcda88426bde7b4002c,
  0x801c2d00218480120b2008002a080257300263480a81ddbf40024080006b08002651533fd00060800617d56d8081bc08203cf001008800e0800593016754806012ed1c00940800bcf027da4832c080041907d69c803a04153800b40800d0102523080443f5bd8001c0800101034d70800c4f1208005008021b50409e8803a4f206c000e02cd3800d248d6dc00d008158350006cc80021c9480000c2d71f8003a74856c001a2c1ec00048c1bb5000360810ab70015ec805404b5e40004ba9ffc00802be814005e08068c5008508814a0d5b1c031e080083f3c9c78833008005030b8c3880140806283002600816008323870003c080a80800d79018a50800c080003d080020b0d9a59000e8d14e4007e35e1c0003413a29800020808ca700533c806c080076d00be54800aca4f580020080cef5001d08805ac2ff54003a068a00005c2470580036,
  0x800481043bf4806c03235c00040800eb9012c848056080062f008f98802209a4fc500000c842203f91000300826c1d000190801e0801357002a1c8012080068304195080060786d40402235be000220816d2f00080480301f1e5c0006080326f026eb080146edb6800047d0e800044333a88012a0804c550279548066080d405001338804a08032290005e48010210bc40020080385f000cf4801e082aa2d00047880100ba438003c086a46b000090802408740210000d8803808046d5000f28809490fb10012c3516d803e00410c8009005bd7800900abc291000008808ecd5924001208004eb005a488032080080f01bb6c804c082b81f0009fc8062083b3e3000458801e0811c5d000c8c824003a0e4000c03468400fc08008292b342c80be0800ef9035eb0800808002a50098808004080051500bc28801e0816619000864804e08000c71b252080d208003e506b19c8008082573f0010f48028,
  0x80045d0056288042080105102ae1c801ed3bb88003c080009504b330845208316a30000dc815c3ebe0402640c54040076021c600020059ba00016080601100036c809208001b7080020902a7d10024062018004208005a702c434800a3d707000ae0ac59a900000c804291f410003e07459c0048182444005808000a7022bcc809610ae6800140802a4f009580801008066eb0002a0800c085805d000078803c08004077aa5d080f208007510071bc807040c0d401bc49f59c01c802cf64031a080139103fb90802808017a5006d8082460808f9f000a8c8008080249b0007b480180805c2f02ae6c802a08002770c962081000800c77041fa0806c0800337012b58806e08048010009bc80660803469000fa0801c171528001a0e84140028080305b0499a480380800463053e94801c166ddc00200820d25001234803408007570f150c8062032b9000280801c2700ce408012322c14002c,
  0x82add50000e480740802755018bd48018184a3c002a23bea0001e080247900062c803c0801b4703758c80466b03a000fe03ed3400641c6b6c000e080035908da00802a080063d00260c800ac57c180002026b1c0084080358d000f7c804023e4dc0092024968000a1fc20c001402a91c007e08004b10981708082100007f26e224801e01c6b000140636c800fcdd695001740809517010678821608044ab04eb8480181205a4006031c6f400100da25c001808016390028a48084b34264000e0800be1002df882580808f59001dc88040041ef800060800d7945282c801802663400ae091c44f0000308044080103f0155188034080fa25005d60801406b94800b4080a59d000470801c08004a3573d98800c0805639034d40803c0814011000cd880080599480076d4a03c000651da4000a80254100014083791b0001488010,
  0x80150500acd080180874cdb00004080120895f7b00001c801008007510b9c04805c05332c0096073f28003414c8b000320e31bc00343ef58c007808000bf15c9cc85ccae57ac006608009a3032410800c0278c8001c07bfc0005008005d10cfda0801e0800029098684801c7ce81c0036830c40001a02055400640800d8106c2048038080671300458c8342085a90000408a63ff00004880500499e8003c801490000a02147400420800b9b004f98800c080003506f900803c08006070347888018080d8cd001ed88006086ed4003c0800aed001464806806f23c002e4431a8002a02160c0044081c591000d84807c021e34003c0865e0d00009c8044082b55500009481666d3a58012e14d6ac00300637540016080024101bea0804e17730c00c60ccc7801460a61a403a60800293008e2080de3760a4006c,
  0x80079f005e60802209af3b700000c809c080036d14a12c803c0854e4500003c805008001cd080022d025905000a080040976f36880026e6fbc00580805b0f011d3c80e00803ad50054bc831c080793f00713481ca08034550014f88088088299300004880e0475e68002a3d921c0004080025f11fc7c801208003e50a501880020506b4002408001b715b224803a7d8668025469f04001c60802f110114fc800e13c3a8003c62cce00010030300000c0800151017868808a0800a8b016f2c800207dff00040080f91d001d708042080fb2d0003fc80500801c45018ca4817e08000fb080017b071df1047408003cb0763088002051f4c001808001c9282d04802a01f0400012080eccf0001348036042eb0001232b34c0016051d20002a0815bdb000624802408001af404afc80080ad474006a08007eb0985e0803c09529800d2080142111f064806808008ef9b0f0c822c0ac04cb00000c80300803b0300ca8c8026,
  0x80006b0800089070b99000a0802bbd00899480120800aed008730803c08012af30ad58809c080c18b0042c0800608007e1042d748008080f86300010c802e08009fd02470880780800295094668805a0760ec0404080049d01c6dc80123ffa4800820810cff0003848032080077902d9b0804608005950b0e8c80c208026c90a0b80802883e6b000380803d0d003d40800c01eb9800060801db702167c801608002a1582a50803c0be0c8003c080007f02f58080300205e0002a639e1c005416c104001468f08c021a080b46b005e088026080031d0049ac8022030168009008006b9898a5880b601c71400283a569c003e08001190529a080940800b030052088018258c7800680800f43001858802e0813c25000144837e080bb61002820802c08017d5129cf8800c167c5000ae141604009c094504014e0800ce302214080020804859012dcc80a008009359c10bc81e8080a7b900da2c800401c65c0062,
  0x90655b000010807e8931a4004e0805d1900d978821408049550004b080c60d5384010e8f041801ce088a04015c08026ef004b0c81c8080391d002874806202e240003a04554c002c1c633400060d572800780dc2f8000a2ecaac014aa3c9b0001808000892af96080267628ec000a08001f300c9c0803822a9b00034080013308001e703955900080d7b88003c080059371a6a080540800515002db8801e02547400e49ba7e40058080049d005c048032080065b0f89e0830c56e328007258f30c008a04ac9001da2fca44004e1c3840005a0808465000f94807008046d500144c80860802a7301fde08264090c6c7000028800c01a24000100802ecd052f208036065e74002a0804fd9002ca080065a102c000e045848004c07e36000ae12873c001e0807e79000468800641d9e40090a2924c001a,
  0x625b000c80820e330004c080220800cb5003ccc80200806c590002bc80483b37a4000c3a011400227905f0003808034d303f82082ca080576100475c836a080183b0954d8800c080c9df000360801802187000b60809a57008804803408000710fb10c80082e5194001c08001a30d5f6c8042082dddf0009908038087dd490000a0802216c11c00720852d8025e03086400680806ebf0017b480902140540012080b0050001b8802811a91800021ca4f40006080185500e31880ac080002b1012b0806c0801349272c88810a0809e2d00023c80e408001f30545cc83780806fb500dda480040418ec0030083028d0001bc804e08000613e27b8800e080016102f12c8010081d1c1001c5c80120801565024468804a08005a7016964806a08003b301ce00801808000a7080029505793100063d6fd4001e88b94800380800c5f06d4d880100820e61000f78808408006ad023b5080c6080642700120c802002e094002a,
  0x800a9f06d4b8807e22416c0060080068500407480f00803ec500378c805a080586f0163c880689bcfd80150080266f0049e881860813a57001d24801c241eb4037a1958e000f00806ff5000ac080220a9856700000c8002080105107128880409c7248000c080b7130001e08014080037701e3988028080006b06d998803c08000d308000e31745d100260802f27090e2c805e0801a0500df388032080958900018480945c0c4c002c1d4ca4004008008bd15dcec80840d965c00a20800ce501ad78800608007ed041b4480500727c4007c0800ad9004cbc802602c2b80058080bde30001c88056581bcc001e2c2430012a08007f70401c4854c082710900006c802a0802605000c3080025eb1340006091246f0000208024080395b0004a88042029644001c08010730010bc80424ad6a802420804b6d01054c808408009850024d48006080d535006a40802232dc24003809185c00160a65600048,
  0x2e72800240801ee3000e40802a080034700740480b6353a8000520800eef06f684803c0850c570002f4803081b7b40008076e94000c039e5c00120800a6114c738810c0802cef001da080f0080564d0006c08504029358001a361d54002a0801ea102e13080ca097f82b00000c8032086ae8001e3032bc00be0834e8f000180803e927efc00fa08006f13307508018080028d00efa08020080900d000460803614da540036d7ac68002e0802a7300063c8068544fc400064a7050007c0288a8022825a7d802c05f978800120801979001d2c802e0800f6b32c8f8802001a9c80078961c48001e1411e401069268b0000604f46400aa0247d000240801a51002c9880a808468dd0000b880120802eeb008b24806640f6b8001c2e0950012e08010a5009eec800608032cb0008c88036080811d00ff048016080114500117080cc,
  0x287964001a0800443009488803608000a308001330809cd001e0800493004de08046080043f08006110041f500200f4ba4000a08008590024c0809008008a5071be0816a67ea9400780a05f3900001481362c25900134105f8801440800049289400801c080008b0830b8800c0be6b00012105b94002c04c0dc004612c91800602bae08014095ce280048080d28004e08003c7a0f7bc82a60801a7b00373080280800529006120801a1ee1c4027002d4ac00223e5518001e08001511c5fb48002356338000a08027b30059f480120a38f000240807d630102a8804221014400420803fcd007080800c082788003e0802a8b002fb480540800cf7157f4c819008001f71287b4802a08000350800293070cb101ca0800bb7039304817e08093ef00ec40800e03079400e408075770010e481320808491001d98802e081116d00057c806c57e58c000208065a5010340800a0800de5003abc8012,
  0x80014b2c0804802208004e1004ed8800e02eb2c0048034fb4000a080010d08002230d8dc90018022f0800240800295b1ca508042080722500021c80180800e2f05fae480240800df33801e480907ecdec003c209bd40126080049d070770800c082b14d000ac8804a077404000a0800e5957b3d0808605ce9403fc4adc0401360934200074426de8013e787ec40114080233300fd54803c2376ec0024080059f00b8f4801c080a5c500d59c8048047b14005008002dd0790dc802803c3e40012084cfed0000a880120c2d6c0078080045d071cdc8030080022d00cd748014080004f40e8b480160801b9d000a508050080010f02783080d204efd404740800329029f2c80120822255000920809c0a113800c4080aa390001e0801e08015cd01dd6c803cae47dc0002080049d2912f8801c4c149000e4080031d005cb8803c0804229001b90805408253db0000a8803c08000c708001010954f1032a,
  0x27d26000260c60db9000004800c08f67400162469f000380e98600016a8249c0036080024b02c118802c0805345000fb080281d7f6000600801f4904dd6080129bb524000608247000987bb600013e62179400d203d1e0022808004bd0958d084ce0466f4005a0802d490229c0800a08000591c17cc802c08f036700001c803a0800fa310b5a0807e08003a100fc0c805c0c5b0c0018080d69d000554802808035bf069f848006785be00048c2b1d00002d8da4400460800059080008b03db01006e0804d6500169c8004041a84009c080146b0057b480180800265497fac8002080071fc8983080161b72e400a808017ff048f6c8030b4f05400b411390400980c00440318081076500325c8204031e2c004c080281f0ee9ec801e080f5830063908024080018534b4f8806c08266a700099081d6907e7c00060805a0100338880581a3568003e,
  0x80683900d2f08002080854b0027ac80100f237c000608c1c1b000060801407cf18005808101270011e8801e08046cf00057c80080611fc00160ee5f0005008006f10896b0808e0803bad01b3848042080191b1581f08002080832d0060c480520b611800060804c7f001c5c802a0800bcf8b144880120809841000924802a080025108002c5006c310078078ba000c0080010f05a6608038080013d0c9ef080fc0e3a6802320821d55000414803608015c100af38805018f0e8005e080025f299cf4819a0277a80238085367d00016880182c1d68016808017e9001b18802c0d73f000280800335021e40805c0800c6100cd2880307a934800040800137279720802a1eda4c0056080049d0060e0801640ee6400b606c33802c20274d400fe038ca8011e08043a50005dc80321000061274f48801e0d6b1400540214cc001808cbfc00280800269006804807a080045500b0908118,
  0x2fc04001e82b66000500cebc0019008006b9005ee0809e08010fd012d54814e5aad28001e0800f9500bb5c80261216c0001208022e11374648082080085903c70880b608003fb404e4c83b8080312d00810c82fc0804165001e34801008012792ef62c800e095f780028085d77b0000d88090080049308b188800c0800065126000806c06c6a8003c0800c0b297b708012137e14006e080017f01e190800c0805a0d0027988030051338001208002cf4cf514801edc6e98001624c69c000c0816f9f000144800c0802735000cfc80720800043135e28806811c758002a040fac009c2950cc00f008007456166c480ca08123eb003198802a01b5ac00120818e45000c90803c0801d410a34888074080929900545080de9e03a4017a080d60f0037c085d4080009508007f70208c9002c730f40001008037a300276080720802a5f00071480180801433005c4c801a2e395800900800b1b014ee88034,
  0x2ae5400220809413000f608044442498001c0807e670005a0815807d030003a810fe400200801a030eed14801008009ad009f9c801278346800740801d3f047d50801c0818d6d00199880bc080015101a3608078080078b00b9f0800c080a207000ec8802e0805395000eac805c67477400301b1dd401240804b31006414811606bb1000de35dc3400e80807a0f011b1480a2028b6003027e650c0058a4d75c001e1023f0004208016690016a4800e08017770afd90810202cd1c002a1e1be8002a0800ef90c877c80040cd32c003e080558500082080160bb1640006080006d08000ad0bef390066080006508000d3dab86d00860ae6d001860800407003dc483fcdd08dc00060800139011a80800417488800120806f7901e5948024a62edc0002080018d5d6c68800a080321505123480e408006bb00225c80200800251080025f0087dd00160812d5500174080aa09c0d40028,
  0x4f70d0000608002f50800503006f850006080031330ac988026073b64002e080a4ed0001b08038080c7c10013a080240287f8001208101bf00175480180806571000d6c8030080141b012124800c0e26cc0042080010f084718804c0800cb51ee850802c0800dd3210c68805eadc1b400120bca48005418eb50022208045530005dc803e08243e90000d0803a0800bdd82c1ac830208011d100980880660807991003a54802808255790002c484a608004d50035f080280846600002080af7f0058e480100803a87012534800c080008308002dd032d25000808001d315b56c8048080878f001ad48006106a1800220804369001e5480300800a8100d7dc804410cd9c00063763000018080008b0673d0800c05fe88000c08047cb003620804c0800089030e2880b4080062300d6e0814a080345700fb3481221542980054a30d2000ee080115902277c804408035c3002be480be0805323000cc084e60800bf563149480062424180002,
  0x803e87002adc8202,
]

theorem S0 : RSFrame.seg 52999591000000 52999591997486 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400011141141014455551451454551551515551555551455454554414415555554555554514515555514554515555555555555555555554515455555555555555555555554514555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555554555555555555555555555551555515555555555555554555515555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999590991808 0x0 D0 7597 = true := by decide +kernel

theorem F : RSFrame.finOK 52999591000000 52999592000000 52999591997486 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400011141141014455551451454551551515551555551455454554414415555554555554514515555514554515555555555555555555554515455555555555555555555554514555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555554555555555555555555555551555515555555555555554555515555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999591 * 1000000 ≤ n → n < 52999592 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999591000000 52999590991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999591 <= b) (hhi : b < 52999592) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999591 52999592 RSData.cov b hb hlo hhi
