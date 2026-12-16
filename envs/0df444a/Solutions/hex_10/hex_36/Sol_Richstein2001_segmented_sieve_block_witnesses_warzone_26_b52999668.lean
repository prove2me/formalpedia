-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999668
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:36:07.590253+00:00
-- url     : https://prove2.me/submissions/d8690b7e-c3de-4434-9ab9-1bf19dd53602

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999668. Every even n in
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
  0xaeb04000620a1e0003008014a10020408012918c3c006e080163319ec4080480800e7102f470802a08045130007fc80062f37d000403bd630001201b27c001a59bdd8085c0f51c0001e14e6d4017c2b963c0078081cf150001fc80480800bb90641cc8028080006d08000bf4b353500120311b8001808031ff00b4d8801206453c005c35ba14001c080179500ef4c8002080013900f2f0803008051df018d30807608cab650000248018080248500861c8062080021db8ac90808417b9180006080457f01bbb480241c1d4c001033dd940072088f9f5000030801a0800115091d84802a080041900a05880ca0c8f3400120802ac500057080200ec47000060964651000014802808008f9076c8c800c18122400240800ac1006f24802c0becdc0084080df1300340c800608001d300e4e8801c080099b0212108018080062f005760808c0800af100330880240801237006ac09624,
  0x80083f00c56c8004080306701fb5480aa51cf1000220ab0240252958c0806c008014b70f3b88800808002c50092488048081156f002b488030080509f00ff88802a1b736c000c0803ad5008834802402282c000c020f44001841c50c00067a440000940a7208005c08003f5005d20800c08008e1002ca88024080052f0fe6c080160814cdd0033cc80660801387012a08803c026790000208018fd178eac801c0804133037ca4806608015cd00b1788086d1ab74000a0861c190000d8802408096a7005220801a0801acf16790c807c074814004426af1c004e080512500e830801608015d700525c884e0800f2900e338802a080c031001e64805812be8c002c05a994003008477d3000064803c080095941b0f4805e0802b3d03a6f88006063ccc0002b86b88006008081a7000b48800430db00006e08003b900dacc801c08003771a6634808410487400500803aa9000844804c,
  0x8026b3027204800c77087400a208003f163c1c881d0613228003c0827ae1000b3080100809e170001b080540596e8003c0cd110002001f09000220b7abc00cc0802a25078c54801e0800233080033d010f39005002f2a800720819cb5002354814808003e502ce5c80500800e9500b5f481f241fea0005a080080f0230a4800408206f3000b1c806208028db0cc560850808006fd03ef7080180748e0004808004453a5bd0807e0800bfb01d5748008080962f000e3c80ba24f9b0001c08030c70079f8801e094074700000c800c514fbc00364e7728000e55a374004201af4800720b0f74026a08048cd01ea0080340a6b18002a0800da301dbec80560804ed100a61880e40807de9000a70806a0532ec0008080a4590004dc808e080184d07d1f080060804f3f000474800e0220b8002803a03800180800cbb172f08800c403350003e1000029361b4c80a001b03c0044,
  0x8006470079bc801a08002d703f2908048b073e0005e0809d3d00b6ac8012080002f05a900800c1973880014080083f0029c0804e081ec590011248058080f079001b6c80e00800241080028d01e45501cc025b6c00c621fc30032a08000a308001331c14e5002a32a58800ec0800287009d30804eb21474000a080005308003e50506a10056080830b0004e48040080dbc70001bc81b2058af0008e220bfc001a080002f16738080126d524400a2026b88001c0800977004f208050081aba9001c40802221d4ac001e0803dbb0039c080600800175250e00801e08399af000054819a2a137000600804613000650800a094b6c0072049218002c0821899000e80806a03af74009001f314009e0ae79000fc815ac8004e080f88d00152c810cac89e4010a0823ced00007080a8080016708004a30197c10006512a4400169555d8001408063770006e082d02e57c000a00803afd014a00801e,
  0x4489a400c00744fc004a395fd80144111fd001d4088499b00002881725c423403f20e7b8000340800581011838803c1cb2a0005006c800003413a98800780289c8000e03ea2c00060e3680003c045f5800040805689000600801a0802abb00470c80ee01b8700066082bf6d00009c803014bcec005a0e2a10000c07a0b8000e21f484003c0800a97004784802e08029d7004fc880140d2ca0001c0800101080017b0301f9000c080011500e070805a08000490800061072f3d05000557d402380f9354005c123184006c366cac00667dbdf000b80aae20007e3718a40032080042700fec08042080016702347480820800241448ab8803e8cc254004e2c3c60001608057770003b480062ad72800901c3218001a080215f00278c8010080206307c17c800e080044303b138802a100000db349948070,
  0x800137035fe88026059314002e08000351be5808056081d4e900044c80d01a4bac0182385030007c080277f02c778804208013bb009b048350081f33f0007348052439dd0002c05de18002a080010f08003d105709500301f225c009c31c10c00101792ec0008c77ac400040812ce50005948002080067f04abd0807c4c5678000208039a704dc9c8142080154103ed9080561067b4001691de08000836d49800340800827001c20804e08002810e4b648020080143331fd6c806c080fa5b002884821c0811e5700432483d008b561f00005482e20805345009ff08050080bdcd001150800c02eaf80040035e98000c17b3800012080056504758c803808011ef0afd3c80040807d4d0004a48002576b600028538ef0002653ea3c000c080025f37eac4804608003fd0140a0803c08cd643000078803c01c6b00104985e68000405322000448252480046,
  0x8d31f50000148012082db8900012884241d67c000420803ffd02c634807e08013690c60c0800c08237890001f8801a081278b0000ec8124109014012018d71c00780e01fc0138080028d00639c8104080c88d0015f4805a08001df0ca3f0808e08128ff00138c807e0806511000288805c0805527000500800c0b217cd0000088012080085929557c801c65b8fc003608001190404a0804808000f1102f90800e08151e50022ac80d2080758b000a1080840800065080015b1846d9002a0800e8f1b6fec806608000430a8c5880107cf998002a2ca00c00020801a4d0090d080362e9d2c02220804339002c80826208023f305c06480620a6ae2300000880840803d6f003c7080400800a61c82d7080e64f835c002a080007f2f8af0805a5b17740016135ed000b00800329bc981080360eea44000c08003970334e4802e9d26f002763b53bc003008657f100002480b00800e9b001594800408002a137f70480020512980028,
  0x80009508001670a2f31000808005a79f400080100800e270013e08062d6222c0034080028100be74804e080078b977058802426edd000200801dc50034d080400869493000030807e243eac00120842143000270800208080a5001bbc80a008392ff00047482f0100001d807acc8280080184300c2ac8012085606900007880662f6e5c005608077d5000430802a080336700571c80360800779009e50817208003771d6bbc81b214b7c8008e080013708001bb027c55003e06061000460804417025c2c802008020510ee9f48022491b80001a0447a40024080016700d96c80760815ea7001cf880840800a850031b080a8080221b0008408284136c28003a551d9c003c0242ac00a208000fb947088805c08004070ec2308096080022d07695480182419c40010141a8c001ecc9018006e0805f090158bc8024032564005808004a3131a6c80d801bbc400080ff6ac0012080026b06c8e08046080139103744c8014,
  0x80319f005acc80060801675111078800eba2f3c001003f63c002c10d044001e145088002a6ec8fc000a0800dcd019ad08026081143500038c803c0801db7001b0480d079fb6c00e408000ef01ddfc82120816bfb0000e083f4081053d000258803208065ad009d6c8012080085900b710803c0a238800160921e4001e5280f00054312fa80044080215b0738e081b40afe48000e01c99c0010304efc002408000b547fbec80080babbb10000048034080005303957c803c080157f0030b480d201c1a0006208003b300bb3c8006052730003c53de98000c08000adce0900800a080193103fcb4802a080e61500175880080e639800520800ddb06d2fc801e0282d800060800b6f004d7c803e08197330024e08064080470f01b82882ca424d6400ce0800e6b38e34880e4080015112b2a08052080033d00585c8062080346900146883ba04102c000608c8580034,
  0x5262000048a4949000c008272e1000b1080140828def0001e880240800be1382e8080660301e4006010000651a1bb4803c135a34021c080095928cc3c8624080306701de848034092c04001246d43000020852de900002c800a08053b903835880083eab480036080d96f000274803a08057c5000468800c0811fed00171080aa0800e950694648022031a580006a515240096080033b08fb808096080145900cb64800e0805507003c88802a166cb4005a081d8e5000cd08052080360701bbf480c806ce84001c08035bd02b3a4800c30d47c008a4db6380036080f4a300462c80782f0844000e08011ef004c608060081562500112080100804e1d00744081b80800dd34f0790833404de6800c04d76d800080275d8011208009f704853480860805c4701c258805208014bd18e46c80080806191003e9c8006038408002e0803cbf0077c4817c0809eb30033a481ea08010930576c08066,
  0x424f00022634434003074756400083c1c3404e6080421f002290843204bf5c00160800095033cc0806e0d8f7c009008007cd00e74480060801ad70032c8800c083ab850002208048080201b01583080040800985018078800cccb1900030080baaf0003308018cf5520002601fbbc00640800a5774cfac8012095058000c0801807016ad0804408001911f3108802a080eaad0033f4800a082b0730001e0801208005ad0099e48020080092b0387d4805e0abf000050080003d08000470c3da1015408005f3556ae88324081b6c700021084e208031c309337c8082679668001808a5bd7000018801e081181f00348c80560288d000040896773000018800c0800e092b90b0800e59caec0072067e5000a808186cb0000a080340d55280002080296f000944803c08002a500e2ac803608113ef000430800c0800ed500e2b8808e0813f3f00015c802608044650352f0801c087b880002081203700044c800a,
  0x5895c002121c03dc038815a4f400a2da8938003c0800d210015f0800608001df01557c809e241e9800de044174000a0800137016c388014080083f08449080160eedac002008025130bcddc801e22fa48002437cc60000a08015d70033cc807a3e00d8000c0e27800088475770004a04c354001e0800a136aa3e0802408147d10007a88036a6fd5c004c0850a0100012c802c0ba0ac00280800c410d9e3c8032080bfb90008d8818c08000ad2d109081da04288c02d6081602500235083842ae9c8001c08000890800125070e31000c05c148005a091b1b100003c803c08018b3001e3c804808441110001d4800624cb700068094d355000020801027864000c20806b2d01a51c804e050320000c08516cd0000888010174e58000c395fd0000808028f7008140802e090504000608b01b5000078803678cc0c00441a2f3c008a,
  0x800355005c88801e0817c03000d2c801a08009a3182f48800623029c00900bf9cc000a08003a101873881dc619ac000ae08023dd00a1e484660f26880018080004308000fb1cc519402a0804a81005a3c80aa08006a301b44080180805d6500a21080580806f9b0040208008080028304ef70801c122cb8002a080e071000fb4801402a8b4002808091ed001554802c0cae74015c18000119857bc815c080018d00f49c8022080020b0e4e408024080031300700880480849a80062239434000a0f13b0000e08047fb001034802207755001260801a050019a4818207e92000480800e27017110800c0805293005858807e16228400d608000c56599d08150081aaad000150817608011c500295c803408034690144fc806c2335a4005c080204d14104c804208007c9007c8880220841a610001bc800e2ad798000c0800599037910801208010f300ec248048036164000a080cf8900025881b62d55a4010e,
  0x977bc8006640ef8405785f67ac00a0080035904fefc822a08013ed045c08803a1bb4fc00ce19f448000c08032f3000460802a568ae40012035318003a0f66cc0006ddcb98000625dba40002bbd7e8001208003136f21ec8022094173100003080869763fc00040800be922224c8050030d3c0078080504500c1c48016080b66f003ae080860226c4001634f2d800361de1dc00aa085066500018880903a2aa801a4080086909950081900824e11000360813814307000020803eef004514812c08772e100004480700802ba50057cc81580783a400c425734c028a08002a5006458803057ccf8000c15f9d000180c28c000487101100054080c03b0084b88004080025f0ea900800cc82b480048080018501b4f8800c08007550b6c40801a0800c912730bc803c01dd1c001208e76c700001080ac07a7d80138,
  0x879e6d00003c80181294d4001a242368005a0800f0717573c800a080059f0c8280801e0804a23001914804e0802ff9009018805008004c7010c7880dc01e0900078380b2000541319e8003e78d934001e080138b004400802823fc10000ed56fa400f00cbd5730000048018080033d01c2bc80ac081b7c00080803b1b00f314802e08029ab00264080360a60d400600c573c003c026a6c006e092740004637148400600811a3d00134481fe080122b009ac881260803d0300159c808c080026b080058f012bfd021c080420702433480ae036d000028088d607000030801ad142740072080585d00c60880e429d970003c0802f1100093880782a20d8001c080b6a50005d0801808002f567860080307ad1e0004e08e8697000054802a08016ed1f9b90803e02837c00a011c2ec0066239e6800325da2c40012081bc770000e080b2080040f01d5ec8012,
  0x80080f0045b8803a54f81c0008372cf400060831b3b0000888022884664000e30d3e8002e08002f955ab8c80060804b310027008038081887500113080be5d29c4001e080004706b508802c3cd280000a034f8c0042428da80012764cf40042080064d002dc080c6c5685c024e08021d7006e0881c0c67398001404c09000a00801105068f10800c080552b00fbe8805c0694a0003a1212b400980800bfb03e384805a0809e530024c8814a1d3254005e08315730001f8811a035afc00a80802b5506894c80382b15f400180800acf0483ec802e0800095080076102db89001a36c7840012080263b011d2080221bac2c00060805f330006f0800c0833cd700034880bc080cac3006b0080707711e0000e860d7c00125c6fe0002e23430c0098078ab4000c0800b29497e84800a024dc800140800047080011b06d40101981469f00712,
  0xa9528001608da251000024802c0207d4004c04fc44005a023418000eaa144c000c4dc9fc004e050ff8002e01d58c000608007bb012930800c408f180008026c780048080337f0008f88118080751f0040f88044080849100280080de08002c015a08000c1018450800c0968e800780bbc38000c046290000808000c702756080c60805b670018dc805e163cc8051208005d50f8b2482620fb310004a0eeb2c001802cddc0036080010f089000800c0ae96800049c5be000420f90e40062571fb8001208002770d5ebc80760804c1b003d98805c11c290000a0db5c4000c080032b00aaf4805a0842d000740a02e800880802d1f001d2880501471b8000a50ab6400c6080107906082880bcbc714007bc67f598004e080014b6a4b6c804666bfa0003807cdb0006c,
  0x803f0b00182c808808005db003a2c8006081f03900067880c20800305080045d006255000c081830b0000dc802821339c000e0806ee300250080040800257031ab8803e02bbc4000a036858002008005931fd5e881201c5278003c08008150075d0802253bdac0024cf4194005a08093b3001d108090080236b06d2f0806001ae5006a408310df0002a880280806b0f015a6880260801afb00101c8046142fe0001e05d204001a03a3d000400886f8900003080201c4e9000ea080ca4b0025ac809a180828000c08096ef0022b0800c08005510100c8801e08001b1ce1144803802342c009608000a708002090f466100a60a9b6c009e0878e1d000158801008037d503dd288014086710007054a830000202e60c000c08003d70269ec80881f979400300805579025f8c80022dbfe000189d9d90002209efed700000c8078098183100000c8560d3fc7c01de4b2b800104,
  0x80065b31a74c8010098ac8500000c80b091fdfc00824e381002e23ffbac00ea0805c2f000a98846805fe38000808000c5166418c0660801ec700d0348016100006b0cd9e0801e0eca0c00320ce240000c08002d7019ce88054080009d08000e303cb81000a039da400a402d91400240805efd0005bc80b4081039f00046c8016081af03000ca8800e080085103b3fc808208007cf01198880140a51000030080411500b4e080160808fc9000a44803208002c508005b30058d1003c0804a810230488006143f84004808039cd00575c80120801c2b0419388066080025f68de748046d8678000207f9dc0003a76716c0062082040700039880c6080a53b000f34876c0800b9b2a654c800e02ea380030083e8bd0001b8803608459c001044d41400540200040018987e9400540800301040bfc803015ab6c005a9fc1080026080441701b2d4801630fcf0005aa53b4c005c,
  0x80023300b3f4800801ddf4000a10a7a800020d225c0012448390004e0800a2122c57c8022080042d01557080620800f95002ad4802a02408800cc1483c000660800ae701f52c803a91b48000ec02e5f80060080931f000938802806ad8800b6080241900a2348030080039703910c80183e2bac0018081f940022043d58001e069804004e08002e74a3670801408106eb001bf880180807b370011788010082e3a30008e88026abcb5c002a0801de100b6a8808a06d4b400e80c9b94022a442400030638005c02be1708b800221a42dc008c0801949002794802e02ea40002cadcf18001019453800207c1378002e10000439ecbbc800c08026c305ee848162080017b01a73080240802683009d08802a378edc002603243800365fc8f400180523ac00280810651000624800e0215e00006,
  0x45c60002a02bbfc00120800b9b0103c8809608043e1005a24806608001f301a5b080321027cc007e08001c102b570800cca96e8001c0808365005dc0801208000974ff0a4801a0800af103cf688036029e4c00b81e5afc00b60857ee30000e080280805dc1004110801e08001610b303480420d3d1000a4976a6800220b3454028a080059301a41080f60800e21003164837008cd24002608016cf001288800a083feff00015c80320da9e000100803b590006c08006080094d016f5c801a7cc40000160803551004c5c8066080465d000c78818004e85800e6085dfc10000ac801008009557602cc801e281ca0005601f414005a3bee80000a0804717000c6c806208257a50000688054080029300e90080420eef1c0024db7ae400760800257849078802608517eb000244805201d47801560800dc90084b480184c7c7c003e080ee09000500801c080015b0166088696,
  0x81604b00020c802a08008330055f0801c0240a8000218f1dc000c6445cc0078dae57c0016080006108001b1121681006031ac4000200832ecd000080801206af04004608002cf2b02f0800ed140bc00ae09635800f4081047b005970832009d43010000108172081752b00018c81b691f320019274634c002ac26538002c1b0c50000c08001a3011be88076080045d06830480420801d89048a38802c080dc9f0039108028abbe20004a0806f9d0077e48016a1f8e0002c7b4b3800883dbac8009208000c7032a6480b808820390001148038c6113c000c08083570109c48046081ae9d000450806e168fc4009608013c3002ed881560801f9100dd8c80c4080044f00a9ec80029fc2b0006a092de4900000c80860815b41002ef0800a019f2c0026385270004e31fdcc01380486ac0348082b60f0000dc800a0a7ee0007a093720d00002c8046,
  0x800175039c54803027e73c003e080cb59005740800c653dc8001008008590070f8832a0810f57000ce48002080405d01bf50847e0805bf30227948056632d6800100e1c7800cc080094d17d750804a08002e708005b300b78d00ac32eadc01dcbfe514000470d99400120803d19007e0080020804ac50193f480183b9d94003c08024d9003cac80402863140002080037714945080122fe2ec00281120bc001218f0d8004e7175ac003208049370012f88036080026b01633480a008170e10006b4803c083263f0002f48038684d9c002a15cc50003c081c8af0004d8868e0fdd640036080002f08002410b65b1003e8ec55c001c0a76c4003818feec000a0800269089a48800cb40f0000260350e40034bab814005a07a328000c0bcb800008080701f004ab0801608002bd00d71c814aa76190011402d97800c283f99c0060,
  0x80b4650031d480180d038c0012080265303748880a408014e700511080b807d8e000b60800fb307a134803408008bd00b6c4801e080008b11ab108186025c1400d408003b900743c802408003fb96b91481f2080ab001bc0800e8f0053c88070080066515e50880623424e4000c08021730022cc802e28000055e0da08054080092f18aa2880383b1d4800b202783400d239e940001ad8369400105d3b1c009e08008270a0850818c023c38018c08004eb00e60080700800e09005e20802411bf680140037288025e704b64013e5cb1e0000a085817500006c800c075a2c000ea81dd80070a666980008080179b00d8888010080279b001368805a0812a850002ac803608000a7080023b037099002c1d8eb0008e0800bc30dddfc80420834e7f0002d08032080160700baf4802208005b30036a8803c08000b3854e5080d2080230b00e7fc80186eb9ec007808051cb00168c8018,
  0x8002dd04359c804235533800325e52fc002e03b808000e4438dc000a022b480042292c8c004a4a3e0000ba080011902a3dc80120800e1d13e2f8802808008f50052c884741be070000c080c9410035e8800e0808065000704803608199f3000cb0804808001150fe600801808005811a1c708024347fd8000a08012b300288c80020ce9b0000c081394f0006288082080048b008bd481260800c0b00d6c8800c0838f050000f0803e080041903061480100a433e500000c80020851b59000230804608012fd41dffc80800820467000074803c0dc084002808029a700fa44800c081e6e3001194804408483470000c48006080116307f97080188b2b20005403b1e802b204454c0544d6158c000808007550225f480c0080002f08002810a832d0018081534300027480120800ed5002798800a037944000236877000060925807000014802208018550023408072074064002a081f5d9000078804e,
  0xab5d6900000c802070afa4035208167930004e08168080c1000080800b93b4d0008042080158301880c8036080048105aa708028c75840005008002810d5fa0804637424400060801051065b3880187d83f80026080079d008ffc8012080055d04f8e880823489fc023a100001f327ed081fa08054fd00c07480280802f5100059480c22527a800040801993000ba08026080013708001a5076da500780800acf0097548016080227f0255d8811019dd38030004ac780042080f6370011d4807c1d4f24005c080202700babc803c08021f100ca8480180a2dc40034080032b005ba4801e080024101d718801e080399b012714801408000834be9fc801c080027757a14c804802466c016a081ed1300056880b40836cd90001d082a4d8433800d40800b5d001cc0803a080319900b6f4807e08048cd007470805007b59001c0082cca5000930821208453ef00005c80580221640036811cb0006e080faed0018f48004,
  0x805f7b0005b4824c080184d00d48c80a60800b5d0541f88062080183b005b1c8058bfd3e400180805a850002f480420800971011d0080960858b8500021c80860800be17e10d88006080016f00b0548046080148d00b4f0806608003fd085cd480120800959c77040802c0808c270074a8805e4c242c01622bbac801be080246b0117ac80660802e2d0082a083b4080a187002c68808405a9b00018080042d00db808010076b60003e080152906d474804801bf64001e133388000a08003b303a1f48006147a08001202198401140800985137cdc8054ae4314005cd02dac00220288a8002483f040000e07633c00820800ae53d1a60802c0801bd10013b881140807b3b0073608186090221b0000348004080f3af0012b4801a0811339002ea8806a0885540066174018003c0812a4f0039c0808a0801bd7000bf4803012a8b4001e7216500042080103d01044c80da0807441001648800a,
  0x800c77015f3480962e3d9000d6080405d000ccc800c08000e90267b4803c08003b94fa1b48020250a14000a080a0790081c0802a08003d112a404800808001c10971a4801c0804a0f0016bc80f073062c00de17470805d2085da2d00004c80240800a3d00163c807269ba38000c0800493022fa0801c0bc7a80020080529d00a7c8807c0803b2104b810802408033350102d880260876fdb00010c801c08004d500837c801e080577d017b3880d2100004338a93c802c08010731b460c80d80804fbb03046c8040042a74000e0801f4b002860814a0ca67c0010080429100afd4801e080025100639080c6080435704b4bc804e5f24b8006c1732b000381e8380005e03ab54010e30bef800e60a65440186080006504fed080460800d132aaf8c80362756b8005602825c0046080253d018c6080fe080010701513c8010adb5e4007a080b893001c708046080141b020184802060f9ec015c,
  0x2c8c800ea6a473c0078080464501b9248014049c54015408364c300006c832a08000c708003010525f102463281dc010817a8940156080092b01a1a8802c08044bd040ed080184000002b5df3ec01e135eb400240b41ac006a333df8002a0800c5b00252c8014080f76300013c80c00805abb00a684803010652c00660414800018080da3f00013080240803feb0009f881020328240066080062f002978801e2836ac00760e04f0001e080089b033b4c800806ad9c000a081040b0002d0802a33972c015e080055d07bb20843e021d64000a08007e100d5908018080017515cd208098038f50001c08000e90f8ec88020080044300f8a8807c200c40001a2c3914001e048230003a0e2a4c004e5823c0001408037a9003fe881ec01ed40000a0af65c00020b3c380046081d479000ef480065dfed000300801cb51ca190801a,
  0x1d6ef403460800e5700244880320809fc70085f48132080775f0014e0816c0806e15009e58803001e16801746504c000420820a410000fc8020141a54002a04f4080028326628002a0b9274002415516c0050033cac00660800265270b30804201bfc400060804a570023c0803c8c3e88000408001a50ae0c0800c2bda18000cb71230002a0813bc100057c80ce09ea2000a2080017b00d90480dc0800e214ac3f485c618e18801e008013430433288012080059503e4d480520800293008f70800c1d6bc8000c08794950000608078c0fe1000180ea540001a080a09d0057d48036080ce8f000fe0801008003fb012600804209274ad00003c803c3684cc00120813447000660803208011830c768480b41678dc00103d338c001e0800139675a08802c08009050032208024080095f0f843880ae080018500fd1c80781e230c000408051d3001c8c8006,
  0x1fd06c000a09061800080812815000398801269fa240072080483d000e50801c16c308001e2a966c006c080c595000e1c800c080028d00a974801e08056ad01419080b4020b9800120a8c42d00000c804808007570147e4805403678c00bc08013bb05380c801c08000c5080031301ae8d0018cf2124001208ebce1000018818c050250008c085929d0002d880220a6c47700000c8032080f5cf000cb0805a779e4c00c401aebc01f408045f500839c846c096a1400bc0d7d94007c0802dc500057c80064069c80006096c9c00120800a21001d58802a08005990041ac80080803c65009ba4807e080037300b7f8800c08c4c91000050802a0800665002804801208009eb0436e88018ccd258001203836c001205d7000096080f835000a3c80040801e49000c5480740801e2b000c44807008006f1005124807a72d450002408184df000578805a083da1b00035c802808000e908003fb019e250248,
  0x4f15c0010581ae4000e0818cdf00009880340778b000600a52d0010e0810159001f2c80c601e288006e0819ee5000914802a01ed48001e080402b00222486700ec60400fe08004b10f6500804216b7e400881e96cc00324ff898003c0ad3500006c1cab4001e42afb800640804c93003480800e3b759c005a08002dd00a070800a080017b2aae0c80240816f69000294801407a6d4000439f6e400060d2e880084259830000208021850fb9748006020300014408c655d000038801e081d1c50000d4802867512c00180c5994002a0e75b80068044858006a080032900558c80480802b6f039924801e080063d005c8880ce080103d0028ac85a605a0b000d80801b5503476081f208e738b00001c80428458180010080020b008598801e080467f00a5b480a8151554001e357390000e076ff4003c,
  0xae91bc00740803e0f0005748028080120d000ccc803c07992c008608002f907429084bc08003370111f882c4080184d1c0690802a0802dd3067ae481de08001a3080024b027c01002a01a19c0032023db8002e09fa7400020802755010618800a08300650004bc806008006493d3764802008001d30831448048080123114f4d480520801c8b011e208096062934003c08005cbae4eb48006084ea7b0000f0800cd503d8001a080306703e66c80285ff274000c080149f003534802a2056c8001a03ffec00e2757770002c024ae800ae08000bf01a65483b20688c80150080016101ee288362093b5c004608008f9140b68800e080388f00250480240dda04005a08005cb006d1080640809241000348800e02da4c000a3a5ee800540813d0b0009f0800e1a834c0034081437b00045c80120800d0302b398806c0801b31001ef0801408012fd002968804e04f774000647d0e000c6,
  0x48f34003008001510dea34805803ac1400020c6850000a0808c3b0003b480d42415ec03b408003050e3c2c80d8c6e254000a0b2f080014a474c000520436d400b6193ff000422a370c0016b6b2000012391cd4001e080bf6b002e208002080015d02ecac80340800647008de48014084328f000044804687af8000d208009e3296c7c80120b0b0800146a8650006408000290d2348800c0804faf001dd0805c0800527747118805a0c568c02a401f734064a08017271baf58804604d90400e0d96b44003a164508000c0800b2301acd08012080e749000114801418712c004c0809ac3008dfc8018127fd4001a2d9788000615b09c0010a64ba4002a167508008a080013d0abcfc805008004cd21dfcc80840806c7d00052c801608003e5a895a0801408024dd046a388054080013308003a1057551000c08030c7001d388016,
  0x800b890edc58806c5e3880000c0800ae50046b8800408381890002a0806809a6700046471f0c00080801f0f02d8fc8030083a7b70002fc800c09eb4df000014802a08005f31b43788030531c6800b289a71401aa0800e9b006e108126080033b04adb4818c080118303b8748198c5ab4c00fc2c541c00080852399000164800c0c9918d000004800602675000780802ecd04baa0800a08010c9008afc80c20813d1d0000b88024080ab710002808078068290000c02c6f8001e080166902462c802a080afbb001828804c557490002c2f798800420c466c00c6080092b04b30880a00800a670089b88408080059928912880de096e34001e032b200002074254004008134b70001748032083a969000058801008d4a95000018804a4dc8cc005a08006470108d0803c081fee30001a880180800cbb00c02881ba082239f00009c81f20f273000442f2df8006608059170082f4800c,
  0x2d144001e08003a901a7308098660800006408003f5157728800c080503501896080320811ecd000e44807e08002f9013b40804c43ca58004e08158ad0010ec804866eae4009e2c7d40002a08001a541f9e48006080017f00dde0800c0800c950041d880060800e5d016874802a26b3a8007c6b7d5000560800301119234800c0c23b8d000004809c08001f701c2048034080044505c79c806e08000f11a9e108496080006b08000df029065013240056002a60822e91000f8480500902e8700004c805a0805a2f002980802808001c1012ab08020080246b001450802a0631fc0012094b8800160800779167b74804208001df0aed9880380800655008df880060803d33000ba4806c08013f9003d0c8004080003b06bfc4803208003f100654880520800257605ed4802469b694012e08007611885408070c8d7e0001804de50003204e5b4005a0a558ed00000882f8080008b07d38880b4080006dafecc0803e080341b0172dc8036,
  0x80838f0008dc801e080074b00262880c2080003d080004305c35d000a080172702a1e0803caaaf180236080a0db000634807e1b3ac00004080267b001e18800208060110191cc801e081b677000118805ebcad74000e08001df00e0208010b13180001408787e500009880be05739c006e126a0000c46fc6d802a20803c4f02423c82740ad57400380800d1f04523c802e0800f433c01808062035edc01420801c2b000f18800e08003b301e90480060893300058080043f0035a080260801d6316851480040801d95002d6c803c086952700005480380296440036081d9c300008880be08002b305567480a40231d400d20cfdd0000403fc1800240800347869d00806e08d99ff000044805208000d3029b80807a12610402bc0802aeb02223c836c080107b0341c480b6080047f0043d08004085a54d0001c88026080636d00a42c80105bbbc4000c08031ff02ac24802a044550002608128bf001d9c801c,
  0x800653004ab480e20809c010036d8801e01fd4c006c081058500492c806608c4f5100007880bc78aed0003434db6802ba05e9cc05200800c6d08253c800e08041f30003b88010019ed80008080da290005388018080dbcd00126880340841b0d00057080380805dd30053c080120897ea30000348004080044f003ce4805c092d00d00002c801e07aea0000a080076d1a2c7480c6097c80005a506bd40084080016f0209ac8012080028d011220809e08178190002e48030080bd0d000ed4804636cac8002a01e65401b029975400020800e21028040801204127c011e4967a00056021ae400060800955317e7880340800b292bcec0800211a9d4004208005d53036f880a8080078d3b09a880280a53a801d60802e250032ec8430682c5c005403c1bc00140801db70066dc8006081c1b3000550803c92a838007808a835300002880341ee9a000740a63280082,
  0x80064d010648800aad9f040038080a1e3001cb48012040c700006a7dc14009a8dabf0002a08008e11952f480da835768007e08000ad7559ec806412e844000c081fd990001a4809803c38c001008001150330b4801e22a64000183017d000320dd3bc0030086278b00017c809a497e680056080007f08001f72a20ed0022345ac80042184f5c00660803139010b48800c04014000300876b4d00012080667efc54006008007b504b30c805a080004308001b71004a100f80883c270000708336080135d170df481fc089c21d000054801e26ea10005408008dd00ad888012087475b0000b4803608058f10003a8800609ba3c002008062a500db14801008168430005348126080478900c3608002884944000a0eaa68003608001d300bcdc800c0802fab0a99d48014030304000c3bdcdc0006080325d0023f880540804681000ef0804c97f5480032091c96300002c8024,
  0x223d780018080d6c30001d880400a8528004a08000493021348282081c1cf0000808004042048003808006f110fbc8806a8906ac005a046c80034a12db3400c0da30d400967b2840002e08000250f387c8002081b30d0005e08070080400005408dbf6d000018802a1075d4001805502c00060800b3f035d18809833abe8001e081f75d00052c804602f8b00026d3c78c00280800eed0074048014040b14002a080229f000ae880a0022248002a080110b114ec48006080006b08002dd028579001e08002d700f744802c12b494002897fd7c001e0832a0700004880365c199c000c08004250d06748096080844f0066a8805c0802afb000d308028c261c0007e0802ec3005c0480920802d7101f0608054082f8bd000808801e02751402040801a2f0134ec854608997e50000588024084d78b000320801e08000650800115029f2d00040800593011424809c02943c0026,
  0x80162500ebb08026b2e31400400389f4001a080021d104e10801c069288008c08003ad01b680802219d4fc002612313000ae02b7ec0012080236b062ab0806614d1f4001c080f8a1000444801a0801ea10ac6d88052091b42300003c8090080008303764480120fe550007808029c3000ea0804808003130800551007a1100060800b9b2400cc81382c852400320800259009bb080960800b3f00ec2480420801e6d0e65c087a808010f100885080780800abd005100800209d454001808041930012bc80121724c800a2080179f08387c80040800b0384996c807808019450039b480240aa6c4000e02a688002e02177400240803335014c1c800808021d70056d4800c031c5400a2857ae8002a1177ac000a0cdd10003806f4a0003408000fbba33d88002080079f0084ec80400817d2900017480065fcb380024085d61d0001e080180801b550169b080240801e0105fb688050,
  0x8007db256110804a080b69b000934803c09be940004100006505241c804a0801697025598800a07fbe4002a0800043080041b079921001e02f3f4001e1acd78006c080072702fa908030995070013808956810000c081920801dd700948c832608001b700a87080520d80b40006c614a0005ac9da04008608018490198e0805a080d23b00097c80101444bc01584b1904006610099000d608000a708000c1069ccd00ea080c8b700153080620d7a14002a08001751da658801c536c40000e3f5f54000635eaa8004808046df0151b880a054a7e800021867b400040846d5d0004a4802421e61c00540cea6c003203b07800160822cfd000f3c801e05be00006e3d0acc0040078c0c034e08031db023988848234c634006011c59c00be82264800080f98c8001e4e26b400880801df9003fe4800e08012472962308040,
  0x85de5700016080ac0800511033108801408022db0073a0800a242ebc004e080052f00369080a408005ad42dc48810208170e7000a3c8406907ba803780800d550113e8803e080730d001c34800a080021d05935880981b4588004614f964000808009eb16baac8004906ef4000e26796800640805213000ae0800c18eef8000e084f34300007c806c049a2c00523d7f10001a01a46400460492f0000c080244100ff48802009a16800220801979071ab4803e0800067080006ddc9ee9003a08085a300390c824808024dd0018648354078344039604a540014a08016f70081d4801008062db0009e48042c3d9c8001a59f09c0016a4e1b8001e020f64002608002f9513e20800a0800b9300558c801e08003377d95b0801203a1ac002a0831a1d000078800208009e3005b9c80160800e27505638801a0800d2d08749c80280800ce3002bd4802a0859b0001208003051abb0c801e,
  0xbdc14c0070080017f0157d4806c08047ed00fe6484d00c324400180800295100294801c080055d00b67c80620800bf508a868803c08000c51561c0800408005bf0277c8809279282c00be120b8800c04cc5a800b008002bd0800305008d890006033764004e080043f0097d08034055a8800620807c810061dc804e083cbfb0001b880ee0803745042bc480240800241006bdc800808031c7001b34802a20914000be61c46400120801cb702c0a0801410002d70663888046080397d0022a4803e0804e8b0002f08024056608004e080819d00070484089de1e40058d7e4f40084021a5c005a0809e3b0011d0811a0a5ca7b00000c82ba080008b08001150a73c9003a287eec001e080020b1961b8803808045530043d8800a08005c911232c803208028d9001d30802e0801e6d0cfa44801259049000362bb834003208001c1108800809c08015410da258806a08015c5006ffc800e080107b003308802208000bf08002c502e7c5001a,
  0x3bf2c01726e5e4800ec30d3600022af3efc0006080010d05ca3080080807163002500801601af7c003c08011690050dc81041084ac01080800337005a2c813e080443f0005a882a40800107080018509d6810078080244301689080e00801db701193080a20801fbb0055e48012cd5358001619b96c0054080555b011c1c803c0803bb900621c80ae0814a130000c0807803ad10002602623c0012080050900c6a08028081177f000270816a6e632400840817dc100098c800a26dd20004e084868500003c804408001d30bf2dc847817a4ec001a080af7f00978880400801159003b58801220736c00080827d6d00005c80520800419333d80802a08004d51137fc80420800ffd008f288002080052977414c80c61a528800dc0f7c20003c39b7d800020807ca300292c80400804db3002c3480060802fb3014f2880ae1809b4002649bd90006664d1dc00420802cad001d608012,
  0x8001d3080092f008c41010a08000b50495ac804e0801421014510803608221d100028c802808071fb00203480320807b0000a022ecc006e081df1d000080805204ce9c0054c76254010a0306a0000a0801a170016ec80920227680052085ff3500009c821c0e760c00de080004308002f509bfd1001838e92000020864b2f00008c800c23987c003c0802659004ad48096080004f068c2081e035c920026a0962431000014800a0800abd0016f88012080ef930001ec80540a7eec002a080052f002d1880540801529050c10805085d7b0003c0802d1f03f1288016154f8c00660802d61007320801a08046250005248028080032900ba3c802002d514025602a9f002ca08478cf0002ac806e03f10000065d21d40016576a9800120801e4900fa5c807439d774000a8745a800380801367001fb8806ca54fa000242e0be8001002a64800bc89b1800132,
  0xaecfc004208215c90006788050080b4bf000ec885f408015cd0856908208080680900048080ba79a5bc0018082b871000c0c80260803707000eb08028080001f0800119d24741000208006fb0464d4802e08008151d93a08074080406100c2c8801208085eb00022c8012080257301117080760802a5501ddcc80200801b4f001edc800a080521b0002d080783a0980008c080059f84d7f8803a0401f400321b7bd0002208187c90001148012080009d080028d0f4d5900d202ee3c000e08003b956cca8802e0801a4d02c04c803c0802a8903a8cc800e0800119020fd8802202fd9c003608008ef00409880800802ea50011a8800a1a688c0032ccd3f0008e3a3c2c00442aea7c018a01e978058888c6380072085c58100017480083595dc00060248f800160801e4d03f174811c08005bf05aa6c807208001b114dbc0803485f18800140868fed000050803008021f5001430805a080505301879c801866a67c0016,
  0x73a9b8002408023c9077880802a10a46c00080800607a4d79c8054094823500001c800a08000d3080028d0307210012c7101c002610a810001c55f0980066083aea10001a4802a08003470e359880060746dc004a04b1e80034100001f6c81f0803008216490010b0803808007c3338fc080281615b0002008001cd3b69b0807c080b2c70042788024080517101fb30803288852400660805147000d40804807eb5000460812193000a448018080106900dfa480b0082467f000acc825e08000e3c93cb8835a3df6cc020e08000a7016ab88024056040001440e6380022074664007e084610500007881940800a6f00c6b08010282d500032080857b011224801c0802683017574804a0802b310bc6e0802e08027b300938480140800fbb02bec4800408002cf0dc7c4802408001cf049374800e0373d0001277a934000c5f9a1c008a0801003000fa080705dbac0001e39c7d400b4,
  0x2ddc8001a05e58c001002625c0056100d38004608008f5275b1480120803c0d024318802a080336700218480307de9ec002073d0d400045e002c00301bfa8c000808020a100debc800c0800c5b084d04801c08000b351363c800201e4a8000a447cb40060af160400b4082cfd700009c80682db9e4002e187aa001e60a1fc40056aa1ce8005404ac0001900800c9d0110a080bc0daf08000a080004f0b1d2c839e0320f800cc047c800048082a3430006108024080546b001e28805208484c00086a1f440064022f74002606a1e00046224e8c0018080002f065cdc806e08277b50005d881200807895001ce8800422f800001808214ff0005d0802c1800007d2ce4880b202d7bc047c134f3c02f4080020b00b764800408024bb10c6d4804208005db00562880420801a2f01011c8012080018d145e00809c,
  0x8051e300050c800a080002f271ad08012080146f005f34800c1f994400ae0801a890009a88054080e9a1003f9081b805c1e0001208001cd01a0cc801e0809145000500802a0804031001d4480347fedd4009c79640400440800cf1014954802808003b9a2acd4807208024f50122108020ae0cd00040080229100147080564d3854007c34a25c007208001cd060c18800208003d10097c482860461b8019472b330029a08003290eceb481202c2114004208024d90328b8801008026b309fa38801208000fb018d2c80860800c7712b2e8804c0821fe90005d080660800e9500d50c80303f56dc001e0ef2c8005a0a347c002008003b30f47cc8004aa3424000608001c900bb80804801d19000060718bc0086080048b25cfa8807808036e90061e882100c8848000a0601bc011031012c00dc07ab2c05f65fca50001e0803c5300464c800a036de00054,
  0x801307001610807c0bc7d8006c080033d005a00802008026cb0617c0801c080004fcc643880900800cbb572d1880060e496c0020080042505621c803c08043bd0032a4808202142000ec0800745025718806608004c139e1bc805eaa454003ce64162c027a0800371008490801408001af0812d88042080380500059c808e083d057000168801e4a903400120ac30800180800d0f2062f880240800565053eb08048042180004a08041110045a480060800a130047e080280de990004a194aac001e02d940008a080078d0774ec801c08000b3030804803c0800bcf006b94801e080ea710012c080980f80f0001608008050071f4807e0808d910002588002080019905750c80de0a73e8700000880040806209017b20802a080246b07a9f480c208009258daac8801851a25800f60800a7502107c816e4dbd90055c08000c108004d5015949001208047c3000dd4801e0291a8000e08434f30000ac802801b90c0014,
  0x800a610142c4803402b9bc00149ba24400720800f6b03ca1880b82675e8000c080011b0105908140604730000a080148d029d24808a080394d001fc880385b62980082039714001806d05c0018837dd400061e9108000231207c003a48eaf000aa0961b400cc08bb04007008a1d403da0800eb700cad080dc96700800300bb6c800500803b23000598800408030d100129080323dfaec00700806ccb0002f4803611202000320be0965000004804208055670015288004db525000ae1b174c00120826ac7000a508012080bc410004bc80420801fe7000828808c07e7d0006c1e8398003a0802669000ec480180800d0146bb64804a08001374734e0800a08001fd00a5cc80780804b6d0107c48278080092306aedc819e08055d9001ff0804cb0c688006e09cc71d000014825608208c70001508038473a20005408003a904109880b4,
  0x80595702d8a080560800175080022301e7f50054599e3c004c201654001a479180001e0372dc0036762e080010082d6fb000318800e0b857b7000004803c083fe410000a4802408043ed00d234803c03d454005e5480880074218b4001bc080b5e7001fa8864e02e45c005a08249a10000e8804c19602000021ea604005e2d07e000140ef1580060b1b2280046041ba40018080010108003730399fd005059051c006a08000fb1e2f588084069480004e08019450577748014084af09000104805a080036d016198801e080013d0326a4801c080175d03927c801a080091d09956080580959df3000030804e0e525400122f0250001e080c47300090c808c0812b69000124802a08000e502bfe8807c080030102091081b20ca21c01380801e01013b1480dc080025900f12c82d80801af30c5da4802a07f6c0000408000c501b5e880a408015970019d0804c3e99b80086,
  0x801085005c98802430d460009a7008e4000808016d900152c801618d23000740801b2301797880ac080087100e790807808000a303480080c8080181300799083ac4bc558000c08047830021008056080281f05509c80061822d8004e0800b9b0019848052080b3cb0014e880c20805117003e2c84080983ce3000014801647cdd8000c0810b9b0005d080f827a0c0001e1276c4002801fee4001208000e9019230801801a6a000260bee34005a08065c5000e20802e080311900330c80061cc818003608025f901c59c804808000c10180248054080dee300482480120dc2f00026080ff5b00026c80120818f35001fc080105faea00030084009f0000c082280808e1500057080b09b6590004059cb500042080011908005ab0160bd00680802db5000a0c80cc191ac402323c8ac002ac080d69d003bb88038080016f00d77880346dbdb0004209c49e700000c800c080094f891714802a,
  0x6c4e00204169cf8012c08710030000c0806206b8f4001009d4c4023c1273fc004808004cf0c13948084029ec40012053858003a080010f080015d0e3d3d00de056aa800560800b89326e1c8034080993b0005dc8008080d29d0062cc8066080264b03e2d8820a081b2c5000674800a08099cd001e6080202393e0003605c4340028080904100141c80a201d2e0007808009f7017250808608002a50299a4829208001cf6442808024080010d130608801e08028d5002574801a082c8730002688010080052924b418804883b2a800801ca8b8008a08017c9019bec805a085026f0002f08004080e3770022c8802a02df540012688fb0002a6a125c0266080064d037d9080a243eb6c00ee08003b900b1f08032481bbc02d60818af9001e808024080035b08f318805408029c30006d080be06f59400240801391276bf4801e0800af302f2b0806c27d2a8002a587424003e,
  0x5ce7ac0012080152b095f408050a8736000d208173210008bc800603ae70002e02de4c001808020ab008db4806c08020c500b3ac802408361db00027c800e0800239013d48802a03a9cc000608582df0000c8852c08009c70290d0805003a910004004a730001e07a22c000e17beb80006199a8c00525bed980242081b3ef00010c83342483f4003820ca3400101d3d3c00360800c8902442080a80669f0001e1968840044080051b007d3c800a081efc1001518801e08065ff0003fc800ead0ea000760800ceb0094ec801409179eb00002c802a3d4a0800062bba9c0018063364004c080068500666c80440804681001bf480282267dc02f004ed7c00460801a7d003de0802008135890000e08060100002f08000a7089d2100240800f7f049f188046080045d00450c808c080110501d92c806002e3c4001646522801ac08002330656308148,
  0x91b474017008360c028202c7e8001808007c90e5c8880880801517006048803802825800a2429e5c003a1527f0000c7fde98002408027ef09da70807208713bf0000548030b72fdc002a046a880026130cf400460800283049f20804808007db16bb70801e08058ff00aac4809250b03000160448a4008a45aad002a80873fc1000020801008000ad08000b504ad01005408000d308002b30133c902ea0d909c0030084be9300016480580811aef000b7c8156088a880060056c88000c08024bb03f57080660330fc00123615000002c3f5cc006608000490800053043b1100889ed360009808000c70190d0818c065d0801ce100cac003608042e3048b308036c31c040004080214900c5dc805a08039a7022788804e0812e270032dc806e08031ff016c108004080169701bd68807808007cf229ed880508c2fd8004208027530024f484b4069f240024,
  0x8008e96c0af080220286ec0044085ba4d00024480de0803c85017108804c08001d3009f30806608004c700fec480500de88c00041a9124013e103bc000200800115014c00804018ac80012c0800b99003888805c3c8e300078080023b08002ef00c581032e0d99bc006008195d10006cc80020804937000ee08006038024002a50000027ae400c08408004276937e88006b0e9f4002846a70c00aa0806a07002e888112080026503d08c83860559180010080033b0061f88068210e38004008001a51354088006080690b0032ac802c0800a1f326f9c802212ae0000085ba090000a92868c00f2056488017208eee400960496c80182082021b0014bc807e0803b1b000728800a080003513377c801a080097104696080eeaa816400061a3d18003045bcb800600800dfd002d48803e0802f83016724801208001f70dec088016097fa40014080018d19f58c80f4,
  0x800377005154800e0412e8000a98e1c400360800449008988802a03bc04000e08003d7507ea8803a0808c8100024c8042080015d015de0802408003ad043de8807809fb07d000018801a08013d5024f04817a0800e1d131e0080160939540086d44c68009a11697c00a2705f3000262393d40016444288001e08014bd11b494803ec802a0000c0803eef02a518808823d7c8003c081db6f00078080c607788c00062245c8000641e8e4004415e91400d20810073001ff0800628971400fa57555000c20806f0d00187c800a07165800ae0d322401b008191710009e480f00800a810109ec8068080421f000ddc81a41c6834005aa704b000e8080016156aea08002080474b0006d480a6b8d6d000683592400096042244005809aac4002a080337f001530800c08639470000a881460801541048814803a0800ad90025988014,
  0x800815002db480120800b9b01d520801808007ed130d10806c368e68001e0824b69000ec480360806b5f0015f080da0bba6f100000482f4413344028206a27000940275280290067798003008009050176a8801608277c0006080009701f3b0807816ff8000c80b5270001c3d2198003c080c691005f40800c0800025080002f2b6c690036082bb710008dc80124c4268001e0821475000d8c802405295c000c08007f72aafbc803e07ad80001629f75400860809b27000ef88036b22614001c082d9eb000384801ea3dce800a4080b8390003a0807208037f3008d14818a01c99802180812a370000e8800408002a500b91080020800449028d8c804608004a3037c20808a3f71dc00020800a7f00fb48801008001fd08002e300b0b900a808037a302cd788056080031d080062b0094250088080082100b3c4802008004450c1c0c804e0804a45017840803642916c02ca080a5c1000a4081f801d4b00076,
  0x81058300585c829601b0b80094080071f03b010800e0800bc30281148148b8305c00aa2b2ef00010066c9000140800b29060d28800a05649c005c0bf28400ea1a27d8009008035d50026388004067320001e08008290074648056080042d036778804c0801d75006060803008000350849c08042a0068c00e60801387006af08048080028d009e20805808008cb31e510809611594400145a958400660901f0003a044184002408006a107e8ac80bc0b27fc003a085831900007880367f0e8400260803cc7005b7086405db6700006080188500f0cc802a4625d00020089da1100007080e40e139800be14105400480813d1d0010bc808a085836f00007880141b0800007608057ef000324800208000290942508082080013d011ae480360805f350002a0808c080b37d00026880420817e310000dc801808003776e8f7c80181bb924005e0809ce90006788012,
  0x25381400960e0648001618000055b95b480360258c0001408004090f3998801c347220000208637bb00003480040224dc002a1725000012188334000608533a1000030801204aeec00429bb0980002080808d00071c802208002a5332220802426d978006e080382104f72c8016131a90010e0800c6d008f7c806c08015c114dffc81bc08004ff1de13482c4082171300008481b6063ab002d808000a73d358080184bed10001008018a70046b08032366394002408064f70196c4806c0800a49061eec805a505918000c0800233015620800a0820c1b000174801808004250cc8c4802002ec3400340411b4006008008ef005b44801a0a2100005804ca10000c0804e91000e5880442c41700088080115f1372e0805a074364002a9c097800980800067095e7880e21ca0dc00140caff400c462e3a40074d0375c0244,
  0x8115090001208006359874000e08011d100b818804603039c00680800d131f5a64801e08019b11094e08034080002908004cd0a91b9001a079c0c00520802f4d0202e080965db91c0014080127100245c803a08004ff2b90f880188a36d800300800623012828806c0b80b000321043840004081b60100180c80740807e790003d4800aa2c1c8001e0803b390005dc82ba16bc9801b409d4d003e602cbfc00280906fc006608000e9271608802c036890005e08043a903a89c808a208e60005008003b9a86380807008c6a000080800293080033700659100463b9e440026080247f026de8800402f1f000445fdae8000408164fb000ae0801a26ba2400540bb232d0000048028080296900b274801e56eab8001421b17000225dc6b4039e21dd30059406d3880114037040000c0808e1f008b88800415dda0000820b7b00006,
  0x9413d8007e08002230242b4803a1264f8024647970c0042140e3805b80800107080033b04fb190038080033d012ef8800a0800fa10e1a8c806208001e7012a9080220802f6f07068c800208004eb05bbe880060803259010b448048080d26100185c8010436fa4012209de980004080006503528080602ca6c000020804d1b00215c801e177c80008205f06400440d9244005a0371c000180800c07030310806c08008230020f880160a5a2c0026080009d623cc0809408006cdaba098801a05d3bc0078359d1c007608061b50006488008507a5800281c6038022408000650a59e08510082f2130001c0816c9623e8002a099b4c002c0802c0905d014807e02314000280800d85006270800203e63c000c291644005ad4446000360c9dfb100000480a236cd10002a0bc8f7d000004801c08017b9115314804e08003b90bb5d8803c01bff00078,
  0x800125029e0c81081a0ccc00ea08188cf0000d080d0080047f102390806c08004a900ef58800c149a60008a05826c003216e458011e02b56c0044080bd9d0002148076a71408001208002510ea054c07817682c00aa0cb9b00018043ca0031e0804f2d0017fc80c00e20dc00165a565800540805cbd009db080b00801633022a508046082303500078c80420940200002080039700766c802e3ec280004a08002e795af8c800a08006d3007b18803c0800101a6062080261c8a54001c08096a9007074805009d2bc00ca0800dd300fbb882e40802a001a20803a5b00116481b802a85400460818cc5000720800e3e67c4000a08003cb1cdfd0800208099c70010e4808808006fd00cd14802001cc540070c85e6c00720810b950020e8802408000473d13d0807e22c7ac016815569400140800269075e5480182f19dc00060800287ce95a0806c,
  0x801ac900c57c800e387d28001608ad54f00003c801208c990d0000188048080042d21c7f88446025204000608003770042e0807c0808b21000fa880620807b9b00b674809cbfd4940124116bec000e08003f10196d8819e0552a401625482a8003a1bfb340008041984001004d754006008001df080034702c22d001eb625d8001206441c0024080036d0070a4800802845c0016080001d080002920424100260800dd3002bc480e874c93400180800e274c2b7c80ba05a18000a808000b508000e90141f100262c068c0022080011b0b562086268408a4001e7ada58005e08001615efbe4802a0d3a58001e0800c95014ff480242e101c000c29e3bc000c080089f00b55c8080059dec0078080076d04ad7c801c2c6c940066082aa57000060805c5ba408001e289abc008a0807b5f000698805808000470800095062a49001e08002b3112d94801810c4f40014,
  0x12e988006008001e709fb288002020eac008e08047c3002b08803c30012002ea083f61300008c8160020e44000c079e0c0042080008b0d0e30802a08026ad06d02c803003887400185dbcac002c08007cfa177c4801808330230001ac80ca0800d012e22d08044080269b052588806c088d151000050807609c6bd300000c82e4089e29f00001c80180215bc00060249e000240800cfb0035a8801008005cf004d58805408005173885f0800825c700025e08000b5080011b098385001009662d900000c8030dddabc000802a97c001e085a4800700800377b19af88038083848b00026880540fbc80002a3e7ae40286306420009892d67000ca5fe02c00ae08000c508001610b8801023c180001f1429188004348a80003608183bb000414801424ebac002408199550014ec801012d28400020855535000080800c0805a110055188046080534b00078c808a05f8c8002a,
  0x222564011a08001254430b880960800c6d0608c48036237fc00044074348004e21b4ac003c080094f01f2ac80540800d2b521dbc807e131f00006602c58400060c5ab8000a052ee40086bf1928003c08e1b000f023fb30001e02b25c00940802e97003ad4806e5d9df004c8715ae001080800d8d117190800a237bf40020080144519639c801c441ce4003c01a0dc00242a582c006208018fd0482c0805a08003d702351c800a0800083080043f070ab90042080420703570c801808023a7000abc8024080146b002d9c804820e02c004e08898c9000090807407439800a61d1474002a08ecd6b00004880080803cb500165880340d965000120800ac1859ddc8036837cc0003608009e303c414803c080226700105c80180b7aec0012080018501e7f8806e083e1530001048022081309900175880141c67c000460801c8b0028ec801e,
  0x804b0d000b9c8078083fa690000ac8096074578001808029110625588010080275f0005e880180539b80020081593b001298812c57ffd0014801aee000de0fdc14033208025f906b600802a05b41400a819389400d26db8a800109c3a98001e08029ed009684802402018400367aa3d80014114c80006a0c0ef40008ca45b4000408007b50029dc80060800c61046008800208000fb07637c801e09c0b800849551c000ba860d4c000a9dced8009008016eb021d388020036728003c0d7720005801bf90028808014d5196fe082f02dd940000c0af875100000880060f5fb4000c0d3bd4002a080028d080037101057100125c5c3400240c421400660704180016080013727f99c801e070770001eacb2040114182064006008216af0000cc81980810979000264803e0810dff0002c0809a,
  0x838f4d00011480e40801073006c0c841008003d10394f480160800119246ea0808c08003710403e8800c08394e70001308054773d380006081bb8300199c8046080320903909080240801a6901d08880080813f25000278803c0826a000f408003a90261788008025be8006413aa60005c2d8fd800820800115835d9480060802d9d0011e88078168018028408000f10106a08460080802100216080140800d813a6af880a815b698003c08009f526fe30804004941000727da15c001a080d4c50003b880880802287007788802c5b00d0007cb8501800a20800335014604802c0847f6900004480229e6298000cbef500003050d1e00056080160f00430480280801e2b00c08480380802a6b05bf7c80660b2331500000880c402e620022808078d3003cf0804a487b4c003a03082801285df8f800160800a1f1a5f2c8036080973900a3e0802c02f588002e044c4c0104,
  0x803a67000430800c09d3a8000a02a18c0014037754009a1094e800720811c1700039c80f20802e250aeb60800a0802c35000f6c800e080020b018a30800401e28800020d4eac006c08acc4000a0289f800060f9c9c001a0801a2f038f98811408008270d1ab080fa08094450050dc8144245dcc001a080004304f7e080040c1f68002c080246b00ad00837008005f312cba0836008012710044a08014a3fd780024090ef0000a15fabc003616f1d0000c0800c5f261d98801a08004fd013a7480720888aa10000408024258ed8002a027f44003a2b4df001020262bc003208532f300005880244eb18000a80a574f5000010802a02a94400182c8a9c000c0800c77003dcc801e08003370213688066967ba400346a958401e008c992500008480120edfc000b608ace670000bc80b208edd000bc080227f00f0c88142,
  0x6ac254004e0806ceb002670809608045e3020b5c80020801e4f0007c080d2080091d0099448064080002fcc4b6c801a253160001808048cd031eb080521014e400f608008c300546080488e443002a60800be15e0524866c94ff440038080006b191fa480180b1cbc00120a544ad00000880243f3ca000102982000042369804000821728c00484064ec003428a6dc002008005ad2bec7c801c13a0040050113b4c001e08004430087208024036de8001608000c129a2ac806c0b970c000c15732c00209108040034040fd400187f2a140014a78aec0024a1a85c002408014590038cc8112084a7850000d881ac02b990026428104804cc080025700963080bc3c3ae800403cb7d800300fed7800060801877000a44802c1daa5400100c1d1c001a080008b08000bf0acdc1005408058c7006f388054,
  0x8023a7001684813c04941c008c6299a4003007721c008e080011908002bd00f87100d4080006708002cf037cb9005203de0c0032334040003c0802507008d98807208aeb5d00007c828208007b5018a60801c02d49800180823bcf0002b8803e08011393567ec802408209a7000dfc80760802d6500a3088086928eec000a05ea28009608010e702313c806609f09000a408004459ce87882beda88c4012a168b280014080e1c1000c10808208024c5015e1c801875a14c004e047220024e603f4c004608009d9517db88036080406100222c801e03b430003c075e5800500392c8004603bf9400300865da7000024801408156fb00054480285fe494001a45caa001e003286001c8083705d00053080124e0f140028286cbc005a080006b08000716723790026080417b00076c805e20b260002c6293a8000a66a89c0002080041b0256708052,
  0xa4e980003c08086410002588026165f5c002a0800463024bf8808404a26000760352140030097c81f00000c806608012b50026e8803008007453feb68801a2d10ac06a20efe30002e0806a870002dc8042081db070003f080060784ec002a2cae10003808043af004cc08018080045d0186108292414a74003266f058001609503400a20802bf3001a888044312650001e08e8c4004808000a701e4dc80303812cc00a00277ec002a4160100012080a28b000534804822a28c000e080017fb7aa80800c080044300476880720800bb9012be480280800a610e7d448018080009702568cc0740a6d0c005808248ff000084801a88ceb8021659641400ac0800137029f1c800801bd240142083463d000060805a080028305bb3c8018754e9c033608000ef08b290813e229614005c08021e502a314802808002950248c48030022bfc0038,
  0x800223588dbc802a090a38002c0800313675260801806a750002408006650309b8803a08014a114958c801a2823400022080235100105c80bc081685300157c803a0848d0014a15114c00de08005997b87c0829c0810d63001c7880de08140570001f48052080023b010b78800808039a7001f1880d60807f15001944801e54ced000240800a6702992880200507c8007e87a78c00280801c2719afc4801a08112cf001318802408001eb0272e0804e08040db01099c8028469ee4003e0875db70001b8801e0802d3b00b824811808124130016bc806c08080230093fc801402efb4007ebc173001a2080078d003ce4836208003294c2a88838815bcb80012080094d5a5e748014505d0c000c24a394002a080096b0128c0804e04323400282303dc007e0800ce5012ca8802c0800b7b03d000803a100000d5d681c80260818b590010c0800411c1d8003008040f70029b8800e080300d000e6c811e,
  0x6bbe0002c2d9658001c78fff00032080058f10471c804608001bb523320800209bd1e700001c801028e3b40032080007f17ffc880040203d00006081a9530000cc806010f9ec00544e557400027e6a58005401c0d000280ddee00008020870005808010fd034da0812e52aaec007e080b2130022e881f806f088052e08021fb0012148018080e18300172c802e080035500639080180802429035640806e09478b300001c804c08080ab005b74803e35d130002214e53c001808011d701544480420c09a800967c54bc0036705840001808000fb07c71080061586ac00380800c950020d480120e5f70004e0808639002fe4804e08016332b45e8817802f3e8007e21f87c001436a394007c08a33c001406b2f40006080120d1ba6488036080165506e9a48088022e84003c08010c900308482ee8e1688004e,
  0xa196d000540aa71802724726ac000a0801da50bb110805a01d2bc005017f614000408545450002dc80420800b6f001e30802c0a54b8003a08037f1000654836e0810967000968827c29fe1000d60e0d54004a080e357000cb0803a3aa64c009023937c003208000b504cb68803639c9c4003608001e77f2800c00a428184000c696bdc00cc08009ef0034a4801406920c007e047488004602966400084bad8c002428f19c0018070a1400280800a6327a14c8096081268f0009488024032c4000500286a0003c0800595008248806001c9e802ce026f6400260800e3b08368084f00c372000a40236a8000c0800047103c408066081fca30000bc801c08013d9131b2c805c08068d700029c8010080009d080074f02042500500801d89006fc4805416595c0046080191b0a8f30802417b338000e35227c00a6,
  0x30d58001c0801b6b04ba80802633a57c008e2800007c59b98822e08006df00c864822a2086a8004c379fb00036080039708e71c803c08a2c2f000054801a3ceee8003a37aacc01e2083902500028081801e4a8000120806b0f0006ec8024080044510e52c8016088473700007881200829b3100013880561b08ec00420812497000488800a0879dcf00003c802015f3bc007008001e72dcec4805408090530001d480140803379000a2480460d8ca800240917a0004a1a8ff4005e200010070a0efd140012084899b0003288016652794000e0851a5d00013080b8164e2000da12a8f4002201c068002608002810fe22480960802051003010801008001252393708068080008b0f2e0080307f53a00064157ea8005a080023956241c800c0800f430c783c80620800bcb01ede88034080fe7b0007e0800c227808007809308a9000018801a080671900044c803a,
  0x8190f3000144801412a6340012080006b1c79d8801e08d1e67000014801c080302300087c819a9b4dc000240510f8004c08023e3051ae080c0080008b082fe080260800bfb05551480ca2bcb0001b805daf000f60c2f1d3000004803445d29c004a0642e8013603dbcc0008082d413000214800a08013df02554880c60808a7700e22c804a080238302031880b2080606b00f1ec8008069d3400400a7f04004408002e701a584805a03ca580028080456100c4c88096080800f00069c81a608016e5018800815008069c50004608058c16d70007a08144410026d482be05ccc000780e38d0003a08048b900c8dc806e2fe40000580800dab01a7f080ba58b6cc00260cc730002808008e932c4c08056080002b09443c801001c0bc001238fd90004e0291e4001e0800ddb6fca988012080350900072c8066080016f069168800e08007cf407c9c802e08001853a5ed0802c,
  0x37e94800080801615010b68803c080017b080018d0097d100360b7ecc0030b4f9c4005a02701000161005fc00320801b2f00e3c080163afa640044b3147c004ec34e70004008065ff003d508006745464000c05511c0002026a08001c353c10003890f860025804573001682b23e0034e2a970400d0080642b000324803e01e718005808000df3a17a88042082b9a9000084800e021938008e081052f005c7c80180839ceb00024c803c08016d908f844801a087252f000020807c0802329038e388006068f640096158eb0001a2750240012080082100974880242dd210003a02784c015014883c02b89e6d840014081b14b001f0c805e08136c7001278807408019fd001280804233fa7c00281ce3b400f0080d96f00065482fa0800ad90119e88008080009708001193b48690048108ba800063f13ac007c,
  0x8071c90073fc802e081a1b9000090805408008bf08bed880240800f67016ce0801808001f30e4690803c024a08000606621c000612e6a0004a08019b503a874803408004ff058fd480020802d07000b6080a0080010f0412e0810a1876dc0100080210d0166bc82ea0800985004da8801c280000308000135dd801005a0d065c00180800b2d341e7480800800853858e3c808a080050900d19881d831d328004e0800a8b003ccc8024080756b018c0c803617e488001e26832c001401f8a4000c080ba17002abc80460800b29002d00803608031b10035dc80600800a313b2be4803e425f38001608050b701bbf4800e08002399e47f0800a03b3dc003e0800cb900cf8080a2750f7400c402d114030808089950016cc827401d8d400f8080019908004cf014d5d000a19d868005c08000e3080055d01dc01004c08038d500d128803e080930b002ecc804e0926f001e4080364f05c688818c08012412c13308006080d82b00372c8006,
  0x80074506770080281a847000500d9d500028080002f08001f70cb341000e081b8bf0001b4805a08237ef0001f081540a8dc8000e2f765c00340a41b40020030e240042080895100a90080781d6d10021c0264c8000c1eb2c00016021114004e0810d11001c98803c73668000360802d3b001c8c804a0806b11003f80816ca9948801e8080044f033e788112083bca500048c80860802e0d00da688144080452b02296080be08002a53beecc809650fe0800267182d400840840f8500019480de028178002e1000047730adc802a0800bcf00e3b8800615aca40006100004f8e296080084d4350004c0804d2702a3d880b00800be916c1a8801c02f460008a191cac02065cf8c000d80800c25001970836c046a7801b054126801b6260264000a080c2bd000618801e0800ae71dc0f4800c5228340026080006b0800095025c89002825b5e8003e,
  0x802861045c6c800e023858003608000b3030d34802a4c21a80060080016703d748803406ff30000608002690800359021bad00020800509002da0800a08064f9015a2c807208001f7107268801a01ab1c000404f35c003608001af3b784080240801bd900d0c88206080b3c50058c483be01a4f0003c081208b0002588014049430000408005ad036e5880180749e800028e59040022084e80b000390826c09da6d900000880cc30512000600806b4100076080040800e270ce268800c080032b007800801408d36a5000028801e0800425003aac81020a3eb80048d6e868000c06b150006c080169f004948800408032d1005c708024672f7800841f4ac000020802e9700083c80a05e06d400ae0802159004f208680088d7630000208052080387100338480300cf72c00322e706800342d94b000240800251010248802c08006c50aa8f0802e0a134c00860bfb780024,
  0x487f7800240800e71449570801808003b927a820802408000c50bf09880281d0658004e730ddc003c080011b022284807421853c000c0821fc10000dc802a0aeca00070080002506bc40800e080173302801c8010c2280c00540819dff00063c800608007eb088dd0809602832c00f019f95c007208002f90370e0808602b43c000a3f144001520807b77002134802208009ef001e48802c01a98000960e611c02a03566b40078080664100292c80ca0800d79616f5080320804c1b0024d4803433b6640024080134301da248096080015b010770802c086ab803d807f048000c1dc77000540800119080026901a04900100263b8002c0801c810024d08010056c7000a2080095500f3cc80480b2794010a3baf88000a0803481003804803c080df5b0009248054080cf07000bc48024ba390c002a080a5dd000ee8800608032f308ebb480720dc548002a,
  0x80010f01154482969ae35802040803af30004a080100805345003e40801a08006a10423748040ad142c00324f01180028ae37f80050080addb001408814a0800161085dec81c0248f7c02760803401002b68805c08011c5010300800a03e0ac004a0800b57013978800a0806a2b0007148024080f241000c54801a080023b00a6b8802801e8e80080081de4b00017880340800d8d6481b081021529f40032023998042a080855d00d83c8036079f38003620070c0020125644002203ac0800385cab78000408007f700df808002080aac000c0805053031084803a02eb3000328bae0c000aa45128001e081b6a90008ac80b650db900030122b90001c08001010800251024829000e0485cc005a08090af001808801e8568340076038f40002c0801e6d00eba883e236d02c009002c8a404880800f4700171480ee080079d1629488080,
  0x2e9c800120801b41000a2c802c0800b0300316480160800107014ee080069356340026ace638000c0208f0006c4e948800e808001df0216d8800e080e6c5002204805803491400380800b6519573c80fa08000950c51188032080005308001a52b4cbd009c058c0c020808027ef001ddc803cd4697c000e540928005a0801cb508ecdc8018085f9d700007480c401e06c007e0635d004d40821119000078800e289e0400880800c0b002a6c808408233b300057c80021f99d000421eebb4009608006d35ea7e080160d7ed4001e0800959037518806e08014bd0188fc80120801a9304ebd8802a0e033c000a0800053663c90803e0808d0b00d06c80586655ec007e0800fad06421880140807eeb000200800c055618003c268c70002a11f474002a6b9498001e0490c400183335a4003c03d04c006a0819cc300015080300819a47000750804e,
  0x8d91a400080800833005f0c801008000a704cf8c803608001af00e118802a0800d69005d84802c0800fef0586f482ce08003472970008008a0e01000280ac9e0000204843400589b148c000208091f100030880b40809cc100248080de05fe0c001e080009d10ba488046882d1402060807507001750806c0800eb70dcbb881ae0800a9994c884802c0802e79000784802208098e3007f20803e5aa67c00be080006d56c3b8806c16eed0007a08068390016e4805808118c7000594803816051400220800d8100fdc8800662c484003ca8fa2c000e6af0e80054082051f0000d08232080271901eedc81da1e03d80020080137b2a44c8801201d9a4007011196c0062188a50004047c130007a03b464002e08003b9d5f0c08050147da0007c41e48800c8839a68026a080c1ff0004f48016110bc8020427c45001682c8bc0003c,
  0x8013df017d00802a08002930272f4813804215c001e1a64000084080014b01e2e8802405f19000903541500044080359907f7688214080314b00612082ae080c119000a64802804f86c00a208000c1080011b019951001a08083cb0006d482aa080003b07e1f8800e080c7bd0091cc803c1c32ec001e0a191a3000008801208035330004648064084c7f3000324800c05b0bc0068080a3310017e48016471eb80048080043f14e1b88120080077907c308802a0d7cf4002608001d300a348802a1dc10400baaa65a000220804c0700084c801a09a2f800420a77f400040604a4002c21618400be2e9e1800d208480c700026482b20810229000180839001aca000380cf8f000120800647007cdc8016080001f0ec220803c083416f0003488044091821900002080845c352800460800a679ff5c4806e0800c833ab970800c0800cb3001228803008018430392d880660800de5004d2c8184,
  0x800aed03a8e4801a01b940000a0ca0bc006808f9a25000034802e1a9a00003c0800815003c78803e386084003a0807d45000348800c08123bf000180800c080110500b20880140801edd0014c08028080904100ae90857808358eb000700821601f804006a05d0000072080722f01044c80066e9c700008080263b000b0080821153bc002a0801ca3000eb8806e080065508006d9003f8d0004080007f07f95c80ae0800edb0875b8800608002ab1625f4801a08000a317a7a8801008000ef0ed64880daae1a74004608028d9001008803e0e0e34002a0a2ffc7000008806c09812000545dd348001e08024cb0a85cc804205ac580084084126f0000b08046669984060e2b703802220c1027f0000048024cb110c003c08085e1000f2c806a0800269080035500dc510032080028d08002f9006dc50012622598003c5d32b0002a08025bd000bcc8036080c0f1002bf0800a080cc61001404809e1cb0a00010,
  0x800c776f219c80620800751440e008010080006d0800557031621003603b61c0006495768001e287394005a080141b113c288078245b38013a08006530354a48118035a6c01ec07a88c002c0cbb84001221b210003c76ec58006c64fb40004608048310005dc80509da47c0082080130d1cdc70803c080060d06f97880bc086fc47000020807e080204d001774808a0303500228080029300f04080f60801a2f01d27c80520830d00038119d4000100310e0005a0801fe70b40cc80b008002957b33ec809a080fcb5004f6880060805c89003bc4804e08121430001508006080c8b7000204801a03fa7000d208003370265fc82c479ed0400b805b71c003e301928005a073dbc003a1de290001202be6c001e02643000120805c0b004f8c8006022620001a8b6ce4002221f858001207e2c4002408035b70737348024,
  0x9e7e230000088012086212b00002c801009af4e300000c800c0800269275d6c802c044b9400460800c5b3fc8b881146faa40052808000130d179081d452c8d800500803341002a888060021ed800420eead40058042da400020daa700018060d00004e08963af00002c80a2080004903a0a08094080d60300193880748c4f500028411240005408000c770c3c880300800a13a665a8800e5b7824004c04610400a804d2d4000c08631c001e080011500d7a0803008003fb1b7500801809ee500038080071f343ae080661fa284007c097fd5f00002480a42b1eb40174144754022e08002cf07c9f082f20806b5901227c80021a4e6800ee036c3c00501ad07c00120a2238002223901c001e0801949003be880680806d930003f8805e08008e1020cac80025455b800108bc33800ae0a9c08700000c800601b3f00096,
  0x8083b900096c817a01b990012008411970001b08408b8bb40000c080014b0d8318800208079cd0070cc801e0ee088005e080024b0094a480064315e0005a02d32400aa080013d045008800608c0c1d000014800c0800a3d02faf4801c08016a90114cc8002081b6230006e880240870d0007eb9dae4009c080399102185480540806f65000cd4800a08058a30040808014087b78004208004cf3da2fc804627cc480050080144500e2b8806c08008710201508226080c09b000534838608051490033b8807c0806ef9001f80803808456fd000230803c08044ab0121888112053f7c009235345000649b10180014081ca210000a080040800233048d08803208158ad0014ec801c29a924005c0862fe10000448024080293f038af48064080197911c22c8054080018d029334804a082f63500087880c466a5f000080801d99000ce080065eef4c0006081a951000088806463fe40008a027b1c0002,
  0x80a0d90034088014080005308000610659010034081b5690003a8803c08010e7014b20807426d3580022081844500162c8078123c3c006c1f827c0008080005308000710c667d000608068c500499081200800c9d04cb70803a7525740026623a50001e6b49d402d605fff803f0080060700faa8800a0800d4f0156248024080ab0b005a6c800c080085d008034803023a68400420206100012080008329a4a480020497a80024080431f001b80808208013810289ec812e080aac90018a080285dd530004e3799d40002080068503ed10804608ba040024cbaf6c004a080095f3678f8802e14324400680800b990b2aec801c0924d1d00003c803e080015b44d9e880660800935037b7480040f3ec400360800b23049e18801e0a26b400b008031ff01738c80360801709004ea080820811731000fcc800208867410000b88010080002f6a91b88044172df0006408004bd0094c882220ae0fc0030,
  0x8107290006cc803c0800a7b00bd248020080275300bbfc805887af8c001201e6f000180800593016b60805a080b44900825c80de0800a63003db08150080018d023af080c8080008b04d800800a2000007dcf08c801e0813f6d000c3081760800bcf08617c810e080ffd900033881000800d551d440881f4042a40018409202800a208063c500a17c800801d12c00c408000f16a8c0c804402996c0030a60144001808027770076e4806c0802f110020a4800a0800119080016102b0090042081f4d5000264801808209ff00017480020bd4600042100027701c4bc8040adc54400ea04d7a800c0076f98049a08005db01bf14801e268e3800100804a39023da8804a033064007c08015370268bc8002d4b168003c080705100029080420894a4003608000590290c0801c08022ed000c18807e080e77f002dfc822a0b25e35000008804e0803e8100ca94802a25a6a8007e0858423000074803c2e1b1c0016,
  0x8023d5054b7c8038067994002a0800e7d0031a8807e08466ab000134804ca48df4003c0334d4000608000dfbee24080362bc9bc00ce08008ef001a188034080e755003e1080f8170b60008a080186700430c807c047b1402fa080064903672080bc02eaf8003c080028332921081de0a376400480800209007434800c081bb090007a4802c07d77c002a01d7e0002a0970e400c608000a30af2808166084af0300005480f008006fdc469ec800206c9d0006407ee2800bc08000710800617021df1002440dc680006080b993001f548040c4d4cc001a0805f11000668804e08005930ca64c800433351c0042080d0ff0040e0803226f5b4027a57f798025a080092b0023cc800a08056b10051c0800e198e8c002a052d50009a08003e5007014813a036b1801da08095b900370c8084b632c400282975dc001a082d9050000c8803007da080016,
  0x59518002e08993a1000084806e080704f000bb0802801c8c0005602c4ac006408164a70005648026080003d0436008018c1ae700012080025f009e0c804802387c00ee1000025080003b0c15c101f408007090032c880e8080135d041d1884a408013bb00c6c080de0802c69003b7c807e080022d9bf9e880660807fc3007bfc80360800b0312591080320cadf230000048030029624002408064670004f4805a080540d006b5080960903c9700001c800608010e7005a08800a0366cc002606c3580066069124003601d6c0003408006537d7558802a3485f4001e080160728b9a8800208f334700001c80c408034e102225480bc02de5401081180e40366084b19900009883c07f77980064080919d011d608038080aed10008908040082bf0002a582c8400146aa594001801e1c400460800b8d38ce38803c080004f51480080726e4954008424e8ec0024312b940018,
  0x56068002a093bb8f00002c805201b4500018080011908005fb00e7c1403ec97da400220800883006d80807209c09c004a3f4f88002a08005930138c480121987d0002808002090123c0801a11e6f40022080009d019f98801a080006504d67483de3e4a48038a080020b041c8c80ba08027170009b080041872a8003601a76c00ba08015830408d880f80800d1f003c88801208005fb11a404803a08034bb0028e0806008008db0a85a0807405d27800167c6c140020030af4001803602c005e061e6000120bcc64000c080999b0060b4800868ad94002a08000f102e9c0804cc64bd8003e0ca6fc000a58117800120ae57c00540993d9b0000248236b80ca004ba1240ec001a69e7380010080003508001f72f82a900080b067800160801ba706039c80c6080914500c6f0803e0de83c0076080ca39000138802c08017f529b5708024,
  0xfe7a4001e2580c8002804c608001e6d1424000e82c7300088033ae000e008738550000e081fc43054802a80800c0b177968802e0800b11047f4c802408078d30008948006082a455000078806c02d570010465d05803d008013df002f88802408000e305d2a0802a08000fb01e95480142bfe8c000a0848100038080059f41c1e0802a080f5030021ac8012068398000a0800869007e248006080d3b10006488032080730d00074c800608658d5000028805e85158c001a03e55800220829d4d00006c812208010f30361608058c16c5000444111a8008e08a3b404b20803853000608806a2dd05c001e08143c30001688078082062700061880320800059080010d12a5ad00480c1963b000004808e08001910e61a88026100003d43f31c8046081417d000a8080740802dc70037e881420802ba50a170c805a22a2e00002023ffc007802de2c00d008005090665948032,
  0x1f1a68006a8452ec000c64bbf4003c0b7ef4001a08009f7002590804c3e55d80080083cb1100021880660804c0100194c807213b69800040800c7713cc8080022baa4c004602025000a8040f2001ca08000fb080078b01214d01800a9e9400fa09377f10000188072b64624002a080001f083d608054080045501edc8805a0806a7b00a23c808a0802a6d0016b08006080396b0003e4803c0803b2100b4fc80cc08004eb16d6dc80d201d490013e08000c702dfb4804e08025cd003a3880b6080040f00466480a8080041b04151c801e119560003c0805873003da880240800fd300b1e080720800eb100848c807e1dc30000249b0b18002a08009490245fc8340080072763b0ac8026080052f0800593007ee9003a24336c0044080e07b000784805e080223102d4208146d22534002a08003a90631008046173a5400440805f090028cc805414d88401183000003abaf5c80060805747005cb8807a,
  0x4a8484001c03c564000e0806d7f00845081da05c1dc00ba034168002408001376025c080760806a07001bfc80a212fed000840800151080016f034099001a12f8d4000a227940000c08018b3001518800e50b7a400280801feb00d5e480ea080024b00715882580dd2380362080732b00f23c807c080123110983c802008001e718f93480280389dc000c136e0c005a8f7a200084a8c2b8001e042a1400d8080098506c80480440801147055c8480780fd1cc000415ce34002a0800989080298806e02603c005a081f32500012880120c435e7000004801e02c1b800a0222ca8003e0f1244002ec3ab90006e03334c00940800257033cb480c20800815513c9882e009196800d4080465d04e7a084aa03e114001e080051768d95080404246b000060d66a40018073e0c002a23ba4000200800b0303d480800c,
  0x8000df01175080fa086afbb000114817408012710039e480200804db102d73c80600ad6fc003608041f3058a38801e080ef9b00668c805a08006f7b8ca48800c20740000c409da5801e00839c8900025881041307900264080026b2db2a881c82ff0380040091fb4f000018803c1246e00012059c7c000e08005f300ce20805a2c83f4002e630c900018080110b01c2608032083b31500009480760801d7b008e508012308ff401d001c18c006c866f2c0064d7d6fc00380761a4002e080147503ea6080620800ad94c6ccc801608006854d5c508062080474d00158c8046080100f00e4608012080013901890c80020444c800520bc00400680cb0ccd00000480c008008530074a481d80808bc009c5b694402460800fd9014cd0818801c880002408009550a2028800c0800b4702f9e08028080058f0a8390808a028bfc0050087197d000034806a0880080062,
  0x800aed1845008056080031308003fd01014500ea0800ec3022a8080d008002e30142e0800c083171700046880140813fb7001c6080280801d87000f308072080539f00035481aa04723801a40804c330005708056084fcf700026c801e0802fed051478803a080705101dd2481e60800de709b83880d808005930036d88372080c7cf0036fc80321bae100030080095920bed0806c0804d29000ff880060b97eb3000004806a080049307ef18800e9e44c400180d5254009c08000f101ecc4803a0801cf902b260807479c8580126179a64000c01b3c4002808009ad001fd4809608042d300298881260800aab90b27481a4082e9ab00015c8002080112d0044c08036289e9400060abce80046b3cc3400021326380016080092b005b448024080cd8100021c8020080950900f034801e3c35d80076185ed4003201dfd8009a084c6c700009c804407508c002e080037700a02080022bdb940054c24e0c0072,
  0x800101026d5480120295f8000608002090fb3f4803208187f7000bd880120800419012ff48066080052f5d0568800a08f7a750000548038b7cc94007601c158007412fc1002d4080004308001af309409033008000ef080037702824902940803b53003060807208043eb0213e4800e080028703d4e08012080038f643bc48070024684001a0800fa7002818800c08000ef02021080180800d1f0880a0809634df6c00781893940004081d37d000414803e0801bbf03f5c0802208030290036e480120800c9d4046b880260801e2b09f0ec806608074890023c0806a5ff70c01dab586d8021c0556800078742410003e08a109b0000ac800608008230022d8801e63a09c001e02f350001c5ac04800c208968c011812fdd4044055ab7c002a027b9000120800097033eb48012057ce800060803ee10003dc800425014c000c0281f4000e08909a1000040807c0d35480024,
  0x4ff5c006208004a9032260812a276b04055a602368015ccecc2000060ea36400760806a3d0049f880ba09c3c4900000c80721600b0004842b70000387ccbd0002a0807f4b004a8c800606a430000408000c1052218800c1908f00026c439540058080044f00a5b4800c0552cc0020080031d0113d480a60800011080001f16d73100547eef8800bc08000b502eaf08016080011b08002c50744cd005003fbbc008802c934002a2f2b60003890ad9001da080032901187c82a60800f5b011d5084fe370144002a0800133080022300f0a1005e07e5dc001e080642b005418801ebf6c7c00060800c890032a0803c217488000209dda400280806ccb00f06c803c15135c00422921e8004a1000047bcd92c802a0803b2104a21080100338100026031b040010080130d0012b481500801de10ec25c803608211df000588802408090fd004fb080d2,
  0x8091f300dd10801208003e50a044c803c7c8d140030080085902d9fc8042067a10000802680000fa080228500096c828a1fd57800f6543e84003c080090503c7048088080afbb004ddc8080dca00c002a0b54300004288b58007eb4087c00327a6a0800100800c770d3068801e196dc4005406d4c400080e0b04003a0800061992640817c080c42d000e3881ec12475000340806187002b38803008017ff02e36880ce245ccc00d2024458005a0582ec000625cf28002e6e3d540048057dd4002408717a900006c8024087ccc9000024800601cf20003cd6acb8003606d7dc00420808bff001c9880f00877f8000e3ca63400e21008d8003634d5bc002c080565d0040348034080119b052044800e373b50009c1d44a8000448f6f000f602934c008c54f1b40004,
  0x803379001d108086080669b00111480f40801f75020de4809808009f70f51a4800a22828800680801ecb004ac8800a0e48940006433578001e08c58c0020281c14004610f98000240801f970014e8800c0800f170010e0803608015051040f48026393e6800580801241006c4885540801ca5000d1081302c59b000963756fc0038b9d3d400d008000e5080011551fccd0030080092b02f9048020080276d01b7ac805a08002a50139608058080002f080005306ddd10012caf32c000602fc40001a14abcc005a0e7298000a080021d022344803019344c0024080008b11181c800e080095f021880800408004bd00b9e880de0652a400140816e9b00046c80240804297001784808a1463f8005a11f80c01ce2bd7980156082427b0000ac80c008038350066d480f608003cb3dbcb081fe08018c700268482a607e8c800408e6ed8001208019a3003b4c80120802cb30bab408018,
  0x47738c00422cbb08007805366805345a2f30024c25a998003c0818b350001008004065c28001e08f94c004e0800c83003de08018be8450006e081a705001334805e349ed8009209c6ac0028080326b0734dc803210378000229b10fc001a68711800b8023ec800566be72400300800fb32d02d4803a08001fd070968803608009351cfe0c8062032878001e08aaee100001c80640f0e94004e0814e8b000168801e0800bcf016bfc804e08ac1dd0000908006080269b06a4f4804e080417702383881220838bbd00007481de01d088002c080667300553080ee08044a504605c805a08004cd4537e08030080009d0f2580805c07b7b8008201eaec0302080007f082fc0817a9f95fc00f0080033dd4b1ec8166082595b000120802c0883be5000038801c080002508133080140800869003ae8803405070000320221a4006408004a900dc448012,
  0x80175d004b6c814008053630118fc8034080050bb2a55c802c0801d4b12679c801202bc4800420805d7900041c8006033a48001809c5d8002a09991c00900803c290006bc8022474db0002a04653c000e080009704e0e0800a10000831c0f14802616ad80000a0800ce5007fec804405a42400400806e0300054c800e0800d81028328808802ea28006c080109d004b60808408012df002e0880b46a6650001e0faeb4008c08016f701300c845a080217d06bef883560800b1b7874bc802a282a78000ab7317400780801d950017f480260800329735878801623f25c0006080337f001860802a0800527124194805c080023924904c809408007ed0064448002562d98007e1ad0ec00040823b250000cc80061b8028001408005d5064af0801808002570073c0803a129ffc00142a109c0006638c48009a081a75900009c80c8250a9c00580805077003264805c,
  0x800fa3003ce080100800061047280800808a623d000070807e0270a40072080d199001cf08256081bfd3000654802a033e1000440e562800040800b15116400809c2f47980008080238f056128801608008cb09a70481ce08023b1001410802601fc0c001808279d7000304808208010e7004ad080360806869006c2480140f7ed40106080016f03b790843a0804e0b003de4800c0837b1f00025c808a080062f00b750801208cdcab000064805e035910001208337df000084801a822dd8000401d91000080800737006d60800a0800f2900d50c80020800eef304a7880100802e07011988803e07b19c0154885324002608039bf00068880060556c4010c081140b00078c801a0805fcf0117a0807e080368f002a6481de08083a70028088044080064d32f3208040080013d2aa3e080241a4348006c0ba300002c08b797d000068802e16d1b4003c080005908004c7031b55000e08085f90078688046949dac0600,
  0xb0e33000246c8a88009a08110f5000234802a08231230010e0803c08003fd03ef58800cc1d970008a08181f70006cc80aa0804f75000de881da5a0ac4002228be10003c09ae78003c16c5c000960805053000f84806006f0b40540080319101bfcc805a0232e0011a15cf84003e080049d0ab1f08006225a6c0006a73ba8001c48fde0001a11c1bc003cc757ac005a02ccc0004c02f598000e72313c00181bbef4004e08004a32191c0802a0504f4002a4a5d6800ae08007791151448160905e5c004a080474b00107880720800f530025cc8034081234d00012c801e080002908000351c476100020800bf544caec80060801d1b001ed0802a0800287094bc4817e0802cef027a8081f408f0d80006080103d08905c809c21fa54000a0801e8f05bbc0809c080cc19000168808c08002094876f0804e042d0400480800751032e4c8012,
  0x2ace580042080b7130007a4805a080037720aa50800e2dfb8c006002336c00121d2d5003b4080815300219880fcb5247000f00800751575770803408002b302827881bc59dcf00228619fe0007208251d10000cc802c0813d1d0004dc80240abcec001808112910031cc8004085638900005480203e39fc001882838c00f49bd45c003c053b5c0030083676f0000b4850408006d90024e48044023a44001609fb0d100001880262a13240006020e600040a427a000140aa7b6d000008802408001b70090d0801808003e5048ec0807e07786400b8080074500428480da08b7e0028e189ff4001808a4d1900004c80720819eeb00085080281c7e2000142aa958004c08000e5080044903ca21001e0800949050274802a08dbd0008a0bcd24001807edd400240818067000a2c80480734c400320801fb5010c70801e02bcb40012,
  0x800e351677dc8082081a5a50000d880bc02a67000360806781008614804208057050012208004085b4800261757cc004e080018501117080180805eaf000ac0806408715b7000138804e0807cd500fe1c80080800dfd0105f4800a032e380032080143b0067ac802208029690e5110804a08011ab02dd94801e13bf400186a7dc7400660800581002fa880221d4c54001808010c100ee14803263f41000364af6e401f208732790001408016080023300680480bc954584010e081d7a300140081bc0800e170664a882585e5098001c0d1b2000240812b810007c8800c080004308003cb181141007a9339bc00280802db500168c80840805d6d0077dc801808007db066f2480660800679dcca58802608012b3000d4c805e1be85000b408019a3003528803809804800ca39687c000c311d240038080299b00266c8046080039713d130802a080eb850030fc8050179b84003401cf8c0006,
  0x5d63940084030344001c0800da3001374803c0758dc00362a98e803740804e35002240801e06529405b0080675b001cbc806c080551b00863480020800a75021e68805e080f78700339c8006080003b08003371140010038080070900221080300802e3301ebf08022080004308606480080800449011224805a6a56f8001e049444006c093a12f00001c805e15c5280020087fad1000038801c0801aad0022208006ab3edc002003532c000408005d5016b3c801ebe9ef0000e0849ef5000044802a080261503c46080580800779011070801a0b2574000a0db8e8006269628c001208149b100050080fa08001a352ed74803608002a508004bd0152a10068081019f001af0806a08014990058448288080166d00399c827c03684c01ec0802717000dd4803e3e07e0006c0f741800fa2b10c4000e512cd80036080169705080480d80800b9301c33480580a33ec003e080017f5546308012,
  0x80207d04b8fc801608003c7004a5880d4080279d01541082d0081564d002dd080fa080064d07b90c8104080510b000b84803a031860004808001bb03fe70803006e8b0002a6bfb2c027c08000a7080023308262d004a1f34f0000aafe0b4003005b88400627a0fa8004e08030df0062cc80a202fd28000aabe064004e951318000e080214f00142c80ac0805617000444802c0321ec005eb5a940001e51abcc0080080388f00c65c80724e27e0006c08008e980e6a8803008000b30354f880fa195c6c004e0814ecf0004c885e2082066500023481f208022b70d50908012080156b0010a4807a08000950341a8800602b54c001608028310c40e0803c080026b113e38800c080010d015b7080080850c000dc15619800201e35f800120800c25490e9480360fa8680006187c0c001c08003df00d3ec802a0800059904f20802608000137b3ea4805a0808995005560802a,
  0x40df801720804dd70003fc842844407c002808016b5000bac801a0b67b000ac08004e1bcb068806008001bb08004bd014a49002c332800001208302db0001cc802a465d88004686154c001408a443b0000ac803cd50cc4000a08013af021468802a6e97fc004408178070000c48034085a7c002c03bd1400040820e5500093c800206d120003602c9a4002a09ae2000a2a462fc001e0800c2f7d97a081b60826e5700049c813e080046901f8e880220803ee70019d4801a0804847005c0080164f7f04004a08009230b9d40824c08002ab02ac0880120800445519dfc8016080127101f638802a07485c00449c7594004c4677b4008c0803bc300e77480b8a881cc00243c2ff40024080014b02df848008076334002809430bd00000c80241bcd14002a0802159003930814c0530180114081c24f0006108028080144500504080020805047000c44803c,
  0x80aca90009608012080654b011dcc8084534a44001201f0b000500b6870002a080127100baa480120802e970012c88006080025721fefc803608012af04e880801e0804d8d00137c80160801b250641b8801e02afe400d401a1ec008e080083f030168807408015bb05c530800a971454027e5e2820005a28fbc4001093642c0026080021d1133008064863838000208c2251000044805e0801343040ed880420a2b61900000c809c2d8a840036040a70003008250010008d0830008006d909de90824c08023f904aef880fc080362301ffe0801202031c0084be350c0008080b49500020c800608002b39c3938804201ce9400360800dfd001ac8803a21603c00320800059080051b03edd1003408003fb043758800811be680094080010d0a8cf080147f69a8001e080769f006eb4805206f8e800140800e5d0c9f8081840806ffd009588828e0b2f7400083f89240012,
  0x806e7b007cdc80b41848dc017815b18400ea5710b0006817bc6000b801dcd0043409e1e8010808057b5006d2880700800089055c38800e08b7240066234a10000a100003b8337cc8012080253d01162880063c2b4400180801ead00ceac803c082c14002a0800d01011df0802005f9f0000602b0dc00a6029d48001e0800fa7005214803c167424010a08034e1009d30800a0800d8b00bd24801208002c508003b9006a99007a04bc94000408008bf00215480ba02c17800c06bce380006080103923dd74801e0800e271c6020801e10db74002a080011506c1b0803608001b7080031d0117b50018076794001a072d0000ba08000e3080016f0170850028080b9d10001a48068056efc007e080098901a0908034080078b00be6880120c3b04004e0834687000498819a0816b83001d8c816c0801edd002f0480b408004cf133914823a0814b7b00012081e2242e24011e,
  0x80001f080017f0753a9002c09802ab00001080240800fd9027f98802e080003d05d624c080a35db402b601cbc0006e47545c0046080a98b008e38803208000f1029fd4800a0800713359e2080144b162800f608043ed0377cc811a024a18010c095400006ea241d4005e02a4080056083f6c700036480103cc1ec0024087ce4001853769c001a0705d000460800419008a8480443a24fc0016080e66f0002d080ae02dbdc006225771003b208107cb001efc801e08229eb000210800208001cf10afa4805408ff24500001c802e080455500052880800807673000e68819e0ef47400a80b3d1c023e0802c2f0007e0803c08018c10fd39880560d08f40028d13094000220f8a800585c53c8002a99402c0092081a23f0020c0801608052bb00443480aa08000df443cc0801c0800edb002ef8806e029cec00223fead8004232aeac0164,
  0x83f27100003c8030080042dc014c4815801d93c01740802da9000934810808090af0012a481320801a3f15927884a4b2a990002e1c3bb4001801d82c001ec321a8006608009a9002f7c80060816033000e1080480b8140001e08006b907161c80c60801a7d003a98800e1f2364001c0b44140038080229106439c8022083f2ad000090802a10434c00260800061070b50804c0801ddb014aa8803c02a0c0002408004a9073a58804e48c68400320801ebb002e78800c11f7a00024a813a801060424d4001e0800d870cae308024b53518000608002650071f48024081196f0044ac80180801ecb0010d4804e08007cd0d5bb8806c08003d701bf3080260801ca303bda4806a2000007cab8d0802602f5c40286341808022208205550007d4808a0801e250e79c0800808e140f000050800a080139d02ac24803c08027c100d32c802c0801645034d6c8046d071c0030814cd500004,
  0x8001cd1004b0812408b8ad100004880a80998d3d000018803e067f1c007e0807e9100028080340800b7b03f348802608013f3030ee480720809deb00204880300af630f000008801e08072a3002674801c080020901a9648026083f0e500008880720cc88400c02a311c001e082e3030000588010084b1ff000078813a06d0b4004692b278015e0802ccb062f3c814808001af08004190159fd018c080163300971483620800529448b208042080010708d89c805a0809d5b000398803449c7400066080074b0750fc8012083bbdf0001b080260800bcb001aa480820fe10000264d81bc0034042dec004459ba9c02f808120e90007a4800c0800ab57cc7ac800e2af860002408002e3019028800a08016af001d4c802a03fd50008c2e44e80024289b70004c2a9408001408152b70031308010a6b3f0001208092c500123c802a8ed6b80026c655f4001e5a83b0003408000255c866880d2,
  0x62e0bc004e0e2d28001a3d51040046080de77002c288080059b88004e0801faf000dac806413ed2c00b4a2498c003008011270025ec83600800dd301e7a48152080012508004a30212c900460c53dc00a4080a8c1000e54802e0800f6b01b288807808c15fd00007880020804109008f2c8084080098f0160dc800a08000d3012bb8815e21e5ac00d031ae74011008052ff003424808a2594f800640802f6f0075908050080039796b8d080124df134000ab70f48002a25350c00600800ef9018e04801408000fb080028301f275000c082a23b00085c801e13b488000a020c4c003c049df4004e0800083b979008098080003d08001c91b4091007608032e9000bdc861e08000e508001672a20e9002c08000bf02f8708016a79c340044080392300658c801642f0900062080416b002944802a080bae3009628805a1f859c0166080143305cbf88056082c6b70002a4803009c7dc001c080163d0051cc8002,
  0x80122310207c81aa0801bd71b496080040800011aa0ef8806608000ef0178ec808a09aba8007a080759700e17c816608040910008b880320800e71001b7480520380d0000e0847dd1000074801609dff8007808001c9080027707a6e9006c08004e100bbe080b008002b3053f0080dc55630800bc028b50008408012b5074ff881725fb8fc01d6080fabd00072881000822ecd0008e88026080024115734c80042a249c0012080019902f1c0802607b7fc001808000df01526c802808000bf0b6004808408003cb00462c802c5e53ac00220800a7b004710805008000c101a410832a0800b3f004174812c05895400a20800a992636c0804258c334000a0800713014028800e25b524000a4a752800ea54e0f400600af32c001e0802417002dd8803801e0c802149df9b0002a01db2c000e08030950053e0801008001333d8c00800808029470c749080a6207ec4000608207610009188042,
  0x100001fdb768080440b2c73b000008843e0801505001ea4843e080042d49bb00801208022bd000aac8064080142f000f0c8074080120d2d1c64803a0802173066ca8801e082762b0004bc80bc071d04003a0800b8d0b3e508048292200008a133f74000208098b900cc3880280801a6b18e0e88012080015d08001fd070d7d002a032be000180800449036b708036054a4401820802e37039b80803c0803173006538805408163f7001460801e0810d81000124800489256c003c0800acf005814802a022f500008080229f00134080100800265009c608036a64d3c001a0803c29000f80812c08001330e73c880fa080014b08003b3016bcd0018082b87d0000cc80320800ceb0823a080520800527089124801e22fa4000140321080004464850014a080215904aae4803207c4f8000a0800d555169848018c64fa4009e081adef00011881a808493c900004882120801ec700ab4480d008000c516edd480300803a67000744805c727b5c003c,
  0x6981d0038e1756bc008c02da54001e031760000401b8e8003c1e1da0003e08010e7007d148016080050b027558804208010510024e4801408024cb01fda480100804b5900213c8026080055102132080120800c0b40df6c80780367040016080217d002a6080420800371009d5c80500811c3f002bf4802a08b538007208b2fe500001c802213680000c80b26d0000a08005ab002f0480ea0805a1100064880420805815001efc803c30bcdc00cc08009c76de0cc85f60800fe939dcb88072040fcc001c0862b3100003c80320801b47012278800401f980000e082ee2b0000a480180801a7b0050fc80300800f43001414800c089ca0f00007481200801a870b1cc481f2676e880016151a1c00ea080092500283880362f5e84001e08002c50debd08002607304004608000b301cf20801e080166d1415048008080e34d00595c80280800ad9003504802404c50c0062081dc51000368801c,
  0x3999fc0026082775b0001188366080020b0077ec808a5ef5e80036102784000c15d6c40076062d780012080035b0616d4800c080021d0c7f2c803015410400120803f8b004398802a08018350bfd9c800e132f28004608000f10b6214801a080684d0085e88058298758003c0801e89014250809208e5a4001c0d07940164080136d000ddc81e6080004f03f62085f808011fb029910808c08019b1013b88801e082df8b000184800a0800e0900280880142a7fa0001234448c000a08002c531c6088018080060d003dc88072894cb40002c84bf0003c2343080046081fe4f0000b4802a36d6c800f605cdfc0006081a6a1000300801855f3b00038029ce00012080f44b00029c807e08089cf005d40800a11acfc004208006830d654880ba0266c4007808000b508001a32abd5500440249c40124080ec1b000bf4821e08017d50b976880341118d00320,
  0x803e2f005cf4807808005c900f81c800e0801669008968801e0802b7b0005d4800a080821500eb08802c08003fb078740804c0329e8005c08aa567000050805a080254b000c1c801e04240000904e0be000409776a00096317d0c075208e9a470000108208075480002006ca40005e10016400740803aa50007ac801008014b700d584803208009eb012bd880360800c5b002e64801008000ef0627b48026033940005497a218002808017b90011b8800c05fc700014080d38001e01bed400280800c9500ba84805608009ad01c250800a0800fa30087b4804819a09400020837a1d000278801ca556100026132cd40090311e54002808011a7075f9c805408000e302b26c8006080009d01e18080500800f17005420800a030b3400620ac531300000883720800f0b00700481c07b3bc4002a0b679000240800a3d001ba8803e093c48d00003480160800dc7108ea0804e,
  0x800347381edc800608008a53ac8f0804e080049373fb6c81324853d000481e36600008042f500036080399b024ca4802a0ba8f00078080006b043be0804c80ea58003e187e04000ca68ff40012080103f0db070800c0809ce3000458801eba1f840042080008308000d30274e90030312bd80018c99838002a0800445005584803c46b88c004e151340002e0acc3d500000c802c05bdcc00120572d80030185458000ab460e40048080020b06faa480e612e8280012080008b2e47ac80b8080051100516c84fe080876b007788800eaa900c03000807163001f9c80300861c19000244802a0801139045148808a7b45bc00b2080285d000fc0806695eb9c000827124c002208013df003ba080260806cc700060480041c7d2400183fcd14002c0801a4d001bdc800a080b4670008d0801a073ccc00340457a400620a07629000010802e,
  0x80384100087c80240805c05000e1c801808002dd01ed74805463147c0074080009701a72c80de0698480364080122b0194a0803e335284002202f2e0001230d8840084c3d35c006e9fcc8800788e9d08002408029110046a080a008071fb0032a0803643e5ac004a0768200088080077367d9d0801208000b308000e92a32dd001a4f0198002208002410334d4800c146ba4006e08000e310aa80801e0805e750015448088080169f001a0481fe08178cd00052880fc08015830090c080329cf37c01ce68dc400100080082122efc0803c10f33800e408026c901d40082725503e4006a080726700034880622f5d6c0004ad5efc00020795980006025594001c0320c4005c51dd6c003608041ef00cc7080960803055000524800634bea800160803143004a7c801e080c2030001b08008039760002a9a3cdc00a00f1e9c0588,
  0x2623f000160802ec30007448002080013d027fa080e20800a7b003ccc80a4080033b08545480a808154d900049c801608018d70591a8804408103490005f080785136a00028cf50d000e0080030107c2108078080188f1b8da0819608041bd008fac801e080546100043880260800e71001064808e7a5530000c60d158009e4a9674003008001a37b7d9c8028080247d012984805001a01400cc0801ec100fe14807031808404a46d4e74015c020f1c007a0804c2100088080289c71d0005a0801b831db86c803e085100004203ae1c003a2c3a48000203ca640064311a3c003e08844ff000040805a332e0c00600803c17005374800c0267dc00700810b95002004800208002830297b0801008219f10000f0804e0800ce307b89480f203bbf0002808007bb008520805c6e8178008abdfbb4007227f4f00030260410035a22d8dc0058,
  0x85437d00002c807608014750120d8806e2ffbf4000a989118003002a378007201e69c0062038e7000127e717400520801fd3028bd880b046f088011e084496b0000e4802c083e4c000c1bb9bc00826378d800080805a0100a13880280309d8007205bd04016e1a4858033613158c0062080064d00314880b807003802b208003b3005bbc80020494b00036aaf96c0006080316d0137c8801e080aa170004e480a8580294001c080079d1643c480300801877011b8c800e080202d003748803016d7f8003c08000c11b7240802a0fd474003c0c1414012415432c001a022858003417b9b0003008073ab000e108422081878d0008bc8018080017b1e6efc804208008c302c618809a0aaf1c005cce20e4002e2eae50001208018fd0d9b2480aa08008ef00657880040e31f0007a3347540036,
  0xc136d400182f502c00868290180006081e4a300018480040800aed02f22c805c0de95c00102c1e4c005c08f61a900002c804208074e7003b208028080052909aef080541902d8003e03f4f4005408003f108638480160b68c8005a080325d0902f4802c0805a2900b51c808218d84800f60804a57001af48572286318005a05ecfc00220802f27049500802a08003d1033cfc80260fba200060080023b058ba080540800d8b27e078801808057a900468880d008003fb042018800ea3aa74003008024dd004064820a084a180012081c283000434801008005db11db34804207b15000560307b4001e0800bcf0072388016026fc40006028530003c4d6178002408e91df0000308018076740001808000c5949ef0803e055edc006a080010d08007c9013ec104580800527003b90831c080095500a9f8801408100f1000b30803608027190302a4803a0800cbb0a25d0800e,
  0x52ae740030086bbdb00012c804e03ada000b48bc2a8000c0804ad5000d208012081cc75000204801408b9e40024b48e040010080406d005f6480447d6c5400b403614c001602c9700068080e2ab001e408150080003b0402e0823808010c104ef9082be0801aad01098c803208020c50d61f080120810f5b002b6480040800d790c615c801413ea7c001c088c5c0026073aa8013001f00802a805ef7800520931a1f00000c80080924c9900002c806a19b9c0003808001f708fff080ee0800985ce0d54801a0822a1b00034080187e1ab0001207c48400403ff234007e081045d005370800c0802485000768801408091c9001370806a0804be5001e0c805008fd4c00600f3fdc001c08001750e8fa4829c0801d7b000a6482da080077301f42882ba4d55a4008208040bd0107a0810a01b974002201b94800148e41e00016080033b0081248018,
  0x67bd8000e08c279100004c804008006550a80b4811008134b7003b24808a080085d5c748880e254eba400440905e4005a449a68010e080ba7900019c801008008bd005964803c4bdf44004a162890003c1460d8008e01c83c00d808000890e4534802608007090fffe0804c1d13780042113334005c0a39c40012083c3f10001188066618e4400424479f8007008008050093a8803c4a100000260803419000b4480660800a49002af8828e0801ab10020ec800405862c015e5a1148019e47fca4005803591c0066080b3e1006570800c080071f07240880b0080094300b6088078957a1803640805219012ea0800c08001cd080034700ab19004e080026b009264800c080024b2a8e748026080094f0055d8800408012410288008066086020b00005480560488c802be08361b50001248006950f000010112e60003239d9f4002e248a6000a2,
  0x8089570001ec80660801c3d05d1c880180800301015c188054bdea00000808003f503737080040eef6800540800f29006b4080f2080172329b5bc81489fb0f4003e080050324cbb0812a064c8c001e0800a13010440807a39d2440028aafdfc01440808be100804c80620800b9904d930803a0f16bc0036071c70015c0e7258031401b0d0003608047cb0192d4804c262adc004408007eb005cd4801858e9ec001202bf700064080064d7ba098800e2b796c0004505464003c080010d08001cf0646d5004a0802a83002848802a1f696c0024166304000408000ad02b794801a08084000482fbd5000166aa754031e080283f0006d881ac0804159000730803a0802c39006c54805a21232800320801c19026e64800402250c002403c2ac002c0904cdb00002c804208ec9cf00005880720c586c000a080330700054083324afb64000a,
  0x106644005a080431f001620800808004b1004b508076084f211000084805c082ab03000d34800c0804357001a8c804808c7ae300002c801e080f7f10000e880422cf68c01c017d21c003218f020017208065e301b29480c807d2340022080b4f70008588102a3b45c02e20803d1f0017a08038080022d015d9080425291bc001673a7c000c60d938c0020080eac5003e5c802a0800649019ea0807e790e640034088224006c0be80c004a08002b300b8f08042080368f000b2c80fa0d9ff8003c323520019e0800ab501dfac800808058c700d59480300802861009754801e080062b05886880a8080076d016538816e0800a6f00594483c608123d90044c080c61e0094000a08005a701b660803c283de800d202901c000608006ad53c2c8803c080096b00a800802c1a06d80070080df2b00070880f20800b1b023cec802a08025810020f080040804a6b002718802ad564d40048,
  0x80022d032bb081320803871046a7c813a08008ad0044f880840265100058080035f09a080802a6ce31c0008080336b0004b480c00801aad00ac048012081f7d5000188802a08181f10014e4801208187b7001100804ea48fe400782f97340264080fb75004b348184080030503cdd4805a08004e1027e70800c08020630d5eb8801a0854d330001dc80903126dc00d21da82000648554680008030bd8001c733290001e080552700126c8036080024126d0488062080025f4826b480de0802ea500c5d881420847b4500027c80c20d4ce0005a0800a8100f69480700bfb4400d208007c349d1a8800808000c1177db880101177f8008a0528cc007e0de1c800f2a1548c009a080006b02bb9082b8103ce00026034c94000408002570208d4807e0864e43000030801e144144000c08003fb2d6aa480aa0800281220858801c0800e3b001470803c08126670009488056080064700a504801c,
  0x80832d005160802a01f0740030261bac00d20809947000828808a080069d008304823a08000671c32c0845e03e344036c1f50ec002208033a30055388002080052f0b3114805a081bfe30005f08012080020b08005bf00916d003c080fa25005df4800c28ab7c001e161d40000a080009d080022d03519d0014534c74001c7b3d14001a08020291035e8800a0802b330112148018066fcc0036080947b004548803ea2b5f400240811731000424809608002f51deb88807608000d3022bcc803c08006c5143f9480b601f3880030143698007c08001f7da22f08006020dcc0018143934001e080074500c1c8800808151a90002f88028080003d0800151045499003c0800043044e8080b6082405500013480300800515012584803c0800d2d03490480f41c1ea400b001bc4c019c0807a2d007b24801e0dc380006c0803ec30144d8830c071f70006c08009a3009b58804a082931b0000a480065982080004,
  0x8c85a800060882c550000b48096c90ae002061436fc020208073e500123080240800fd10d7778807e08003d120f934804a082b36f000128815a052b24000608000ef011e6880bc080006108000e324ac41029a080128f00217c806a437718000e08052c7002cb480904823ec000a244cc800680447380010495948000608009c70025d48014084947700023c802408003a91751ec80220800dfd0fee6880c808073f3000ba881120fe2140006080018d01555880120808d5b00a23c802a02c70000903080a0004a55162400c0c9327402f40800095080026b148f0d0078080023903f6c4801808cf33b00001c800a6acd10002424385800260807faf005bc4802808077030149f4801e08000b51c43d0804a08011a1027a34807603435000180881c9b0000608024080051701a0b8802a0805a5b002cf480020807e73000940804e09df0c0010080293f08c484800e0acd4730000088028080321d00b0e8803c,
  0x8033c1001cb4804806a57c002803dc5c000c03ebbc000c11e8840006089850000808002ab036bc08036025e5c008408845e700007c83c0024b0c01aa0938bb3000028800c0801835001420801c06c138008c940ed0000a8ab844002ab0050800d808049b50123a880185f45580030080281307a148800c5e0d10002ac990cc004208ba625000078802c080011900e620804c080038fb0e39880321e841c002208088a50061e080501a14c00058080ad3f002430801208f84f500003c804e027090001808000efc4e7e0802a02e8840038080448300094c80b22612e800141fc510000a0813ecb0009b48032080521b000868804c0234c0001e036294001e02ffe800560ffeec00549725a400540802077005704800a1e8dd8003c073440000209864630000148004136cd400d808000c10a9ca48036,
  0x800003080009d6000010042080040900bd548060080078d00c234805608007571f7cf08004691e4800300800c610f6558802a0800d1f5545148030082c4370007d4803216bbf00010055170003c26b188000e080518900f824800ac29508009c100003bbfc37080360ebf740012080792b001e00809e14ebd400ba0800329080035900e99100c60800d55389254802a081736f000130809a1398fc007408005a700589c800a08011c3001ec0804e0592ec007808047830260048026080742d01277880460800dc90052bc804e01d1c000b6081396f003d54814404492c032a0800841452758804c7b516000080802051017ef0804c0802eeb007e488006084e75700012c81620803e63001a28801a080018d00c4cc801c080ed95002b748084080438d00074480aa0800115080025701432100041b55c800cc080d393000180803c08662cf0000a8800e08000a302ca8c810c08002e3006edc8054080066573248c806c080a52b000e34804808008f5013a04802c,
  0xae09000060804339001974806263e600000c3518780096132d3c00c48ffcdc0018080099b1868c480060e986800087ed7480036029bc4001e080071343bf4080780804e4f026bf0802e08024d9061e9c800e9f07e8000a08cb3e3000054800c0895b4f0000cc804a0803b2d000548805408475cd0000b0803a080085f00300c80800800b653e03fc804008185170010bc805a08905170000d88024025680003c0811351000138854008000c1119cb8818623ea04007a1afe48001c08000f11119f080084da440000a080089b07074c801808083a70002c48008326ad4002a0c882800121aac8c003c02291c00062d3850005e039a14000c0804f25000c24806807719400164d4360012c08010c1025ff8825a08042730060c481025ea6500108ddb70001440a48aef000008839c2ec24000169d25f4007e08008bf001ba8800c,
  0x8058270007e8808a080281300bf8c80b2041910010830a2c000180800d01370470804808001c12571008018084b1eb000030803808203810000a080784d39b000789b8480003a082772500006c801a093ea80012067e74000a368a60003e0800dc9003c4c802808001cf11a45c806c08005fb25a754804403193400822683b0038c1236380240086d3790000e8819e080006b080016704de950022107448001e080079f0800a39001e0d00560572f000283b4f60001a05051c0004054d5c00540801fe1132c3c80b4145f5c0030049c1400320800f072f93b08016081fd03000a74801e080017f080091d00a60901ca1752dc00040800047080022d042ffd001e0905fd9000030801e08001bb01161c8018aa0184004a080328d0173b0801c033b58008c080017b017480801c71a8580104030640049e17cc440016b3434801884d7c980010a1dee8006c,
  0x4adfc008c61c0e402fa0803b81004298800a40311c004e0801147001008803c834930003c08003d702cb98800c47970000241c2d98001e088cb1f0000b480128683f8004874d858001e48db5400aec3cc90005a02c43c0006858bd0001e2ad71c002a0ab42000b60800a9f01d3a48172080063d0800a210024f10024080010f0eb0c8804404a3c0008e08058ff004e0c801e0800c6d0024188030080f8ab000fa8807a2538d401660808e7f000318801405f86000100800cf70c0600801a48f5bc00340800edb019b3c806e083e917000068801c08134c300087080d2c101c400140417bc004808072ef00868c804c08235b100006c80540801d89003c848008080023326032c801e033608004e080017b057fc4804602664006b00805f7b018ce0800a0801f4900b964800e0800e2f2777308018020680000a0aad9cd00000c8060080026b017d6c8032,
  0x8005f3003c98805a08005db00f7fc8040080069d014b14801408000970e72b480180809467001a4480660804115001a80802808009590c7350801808003a16fba008014144008000408043a90265508032081619f000f7c801e080521500679080340814c6500238881e8080008b070a48822c0802113003420815e08688730000ac830c080b5a300090480160803a79017ca0800e02ff0c003004a62c001c086b0f500012c800e28a2f000a004b990007408128a5000b18804051c2b801f21b36fc008c19e37c003a08006fb6ed318800c0800985218820804208003fb0068ac805a0388980006080499701431c809c083659b0001a4804a0238d000180839d5b0000e080c007526001f2799f0c028e162520005808000c1080033b044f7100480526e00050080434f00a900804608003a11e7cbc8012080006d08001af397a1100080800f590032c0800c0801c5501d678801e081962100132480660804553000760806c080045d006e788142,
  0x80098500272880100803571032e38808a7dfdb400b6080004f080017b06e669003c08014e703b51080160800a5700999c80022b2980002808a6f0001a08019ed00ec548066083569f00007080100800581005d9080320805e13000664801808004d500def480460800dfd020310801404f5080274081d8610001e082d837df90002208000e30514ec80660d79a000bc0baf88001c08014b101c110802c08021730b5d9880220996e40150021e04023a0801b7f002340802cd7f468001808006170e6698802a0800b0315977c8004095ee1300000c80500800119029954807208300230009e8804e0816eaf00049c801e01e280001c0805125014328801e84198c00f23be7c80072080230901e70480960800059471bc8809a0805585008c04830c0800b150031d48006a24ec000a408003cb567478801008001e7069cd8806002adc800500807169001388801208208d900032c8048080276d003944801e0800d8b00ac588018,
  0x242c80012180000b08000592940150028a85cdc00eabc493000907a52f000ae2054dc0060100004397538483240801565077eec8002080135d008cd880300d418800648cfd60000818b87000120800f430098848006080022d080032b0076a1005408016db001af8802e080017b03d95c802608052810076d08082141bf4003e1dbfd0007eba2c8c000c0807d4d00469c804201ffa8003c08000bf022540801e08174c500049480ae081012f0008d882760347a4017403b89c002e08002d70b8d588078081cab3000ac880540502200036026e140098197ef4001e04c018001eb0cf84007c0825caf00057c831e07a568013eaf06a400020800e570058288046080011b153cb480201246dc000a08410710000a880129c9684000c08006d3005cf4802c01d4640006b58d880010080013d01bcd8815c08844001f40803c0d00f09881c8,
  0x8d69f000540db978006008007d336a36880140801159015340803a9005dc0030080201b0bd18c81d401c38c02a8d0e32c00460347e80014094f40008208001910090b4822204960800e408d930004e7c0fec001404b94c008408131290000ec805a080063d004570801009d290003808004eb0081e080ee084424f00014480260821a910001188054080082902fef0807e08001f3080023b026ee5002837fa64005c02a6c4000a0801a2d000a08800221f2ec00280800293041a0c803214060000be13f4f4039605c2f8018e025d3c0034020d5400200803509003ae480106978b4001408001eb6ca28c803c085986f000104803a0801025002a60800e0801c330018bc80060800d7900242881ea138a740312080050b2f7540802c0282e8007201b0ec000c056a8c000a055ff8000808003a9009278800c0800821003d10806c,
  0xed9a0002a087763b0001048046080f40d001680800210005c908491c803c0b96c1d0000048016266478004a55d654007e0265a8000a1e860400080bfbde3000004803c1588dc00060801a21007520806a083a20d00062480120800ed100535880d80800e35002da88024339cf000ba024b9400441003e400460e28a80036408c0c0030080022d0087b480269012b0010806ac00015c0800c9d6d4bd8837e080137b008dbc8088081268f0014dc800c02a3fc001e08000890577f8803e08011830ecabc81980801c190009f481fe0800139081ac080600d2e80006408035d500c13880423b5d64002405b3ec005c0826e75000224802808003295cfe8c800c080051b012b948030096ebef00000c8006080152904b660800609049b100002480060800209080029300769900540804f07039ba0801208107f9004dc4807e0800277005e80803e080398b00f44c802a080867500d03080240800161036668804c,
  0x204bb800361a5b3c00a86c43140048227c040078081a5eb00051c81040440bc0232463320003222e17c001e080160f000b80801008006d909a920804e08005c900768c8032080121f007a608028080006b02fb508050240530000c0800065134d68801c1336e0009204aef4027c0fa4ec01a4080155f0c1cdc80040ab624006e08057e5000a1880640801c33060e10801a0800fef1bad3c800401e42c0012036bd0005c892a680202080047f059b4480aa08029ab000760806a0800e1d2d084c80180802a550008c48054080fabb003c9c805cd43824004608238e100009080240802b6d0036d88072089e7670000848036080096b0092288048085368000c0812e41001050801a258e5400400ef6c400c808000ad02b04c808e081ce1900171080aa182e7c00a62fa9900044c9c3e8038a084d1f5000164832e56ef98007808188ef0003788014,
  0x34464001e080023b025ba8800252550c0042080b105003f7080300806c650010f08006080994700041c801e20b358004208000d30d0c64801e0800e9b00d688807009ef48700001880320801c5500554c800c9c955400100383c4009808927c00524e74b800900800aed001c08801408001bb0228b0807e08013c3018cd4809c1657c400300243d400f404f734029a052b6000202bdc20003c0800481020e1880549b4ac000c417ee1800c0080101f0167b8814c08017f300dc60825603d794000c0596f4003c11cf1c018008008710021e480aac7057000ae080675100c344800a0802c69048ae0801a2e222c00520800095129468801408000f108005a701bee1001203e5b400189998fc00782ac1e40412105eb800360cce4c000e04fc3000487926a0006008032b7013f6080ca080061f0464dc80060800de7006840803c,
  0x801e0700c0b4801418a1d4002490ab1400b41e8444005808004d504334480360421b000080801dc50116c082fa080076101a674800cb02abc062a080595d0014e0801c0800dab00a66880680d67d8001008003f102ce9880180800bc3286a888062034b94001008032ed02334c8048080cbdd000b7c800c04d91c005c01a24c0024080010d080018d09c70d000a08005cf0547688002305194008208026270707a0800c080003d342a08808a081c80500009c805a080004706e700804208163db001ddc80140c68bc004008044c900207c8012080166d0872d0800c251f88002a083c3d30001d4802409feac00260809c9d000a30800a2ac1a4007e01b42000500abd00000608008e913a4d4803a0800cb36c8e80800c08002cf0621d8814c331d300052531ffc01860804aed023a6080c606932404b608006d34e47e8827c08008f50dfbf08038080ab11002e40800a5ca7ec000c,
  0x8bebf5000018800611160c00b408014cb0011ac800c0801b550f9aec8026222e20000408131dd0004988012352adc0032ad6a1000b8080983b0031e08006041b2c00544f89fc00420800281023028801208ab9010000848042ac2fc0001e080c3d1000e648054160e6c0050686a440018080067900b4ac8070080510d0009cc80120800859028a58806608008ef00d43480d808019b10301ec80960800a750acda080141d1e38008e08000b3256c448026a3949001bc0b6205700000882105ba00801ec0732e000100800b23039e40800c0808209002a4880420800773110bbc803c0800b1129b67481e60800d030710a0818e080056503f04c80420de74000520800907006aa4801e22b96000120802911036dd4800e211ca000280804eb3000450806c235cf80012080078b010a9480920800c95008690804209b452b000014800a0814d41000258801e021a5c0078039c9c0054,
  0x8000a302e2848026080a987000f9880a01920d800d40831bc1000500803c085d91d0000c88012059b1c00181c520c004608024a1000a088008080191b031cb8800c4b4780006c0f3e080022080285b000d8c802c1a134c0052080070969a4888014ade1c0000a392394001208002dd0a75988014080030519e5208052080034708008270049d5008408000a7017f4c802408010c108f9dc8048080089f8afbc4801842f09c00562ed380007208051c100935c801006dac4006801a7440162a28c98008e0796bc009818e2fc03f008000a308001b1017d2d03540801381063b0c803a0875a0003e0584b40058949134004e080135d0013c880320246ec00642e07f4003c08e50c001801ca640014a112cc0046082839f00033080080800dbd07c240803408d19ff000048802a9fd9ec003008011a100bf6480200801c99000d64805e0800e090073088018,
  0x236ef0012408069830162a8805608ba0c500002c805a19406801aa04054400ea092cae500004080400207c0015edc951c00420816769000100804808009e3356fb0801c0801a93003558801a080f4bd00014c80764e2f88002a08390d700006c80720803701008d60802ad9a90400083fc93400840800e5d08d5cc81060800083035c5880e4037aa0028e020cac000602f7d8003e080169f004e14805812ef9401eec13b7000d60994a4023402aad400302c417400300803347000fcc802c029fe400481aef0c002e40e04800140807b710016d08064029a18000c4e9ff00032047a44000c0801bf700487c80d2081d2ed00095080060800071080017f0bb9f50030080017b00e0b4802a0876a150000508048080597b027ca0800a08048ef03c1bc80e408000e908001bb0382d5005a2a201000e4080264b03142883d8352f9800500802da10a91488382,
  0x8003770cf12080300854dbb0001808084080098908c89880c0080038b0a5d68801a080db17000f94808e080642100d188804e0801ddb1656e480b60803f59001ea0800a080b5e7000bf480a201a8f800560801cf305ec4c80be08001d30128a080f266f1fc006410f91400180800e870017648056080161305b97881260a341401da08f3a800040800ec3001470801a08080ad0127c480340801ad500120c801e08011d10070f8811a7a8254003208000d38437608006b1e52400360b18d27000008803ac70fec007a080040f0055c0808a3c73dc00fc0800df30073f481ec08f38400640884c61000084812803929c002208007550bfd00803c1c02d80006247c8c003c10476c0026081b6a30005a8809a4ea794003092d20400d408debc00100800a750d8da4807e082922b000120813210000250800059102b4d02e2080657d006b2880380871021000088804c5d2370000e0800f67000ea48042,
  0x2ad24001608002bd0113b880723ef28c001a0a4f20001c02ee48000c08012cd00525081e60803fd300099c80080436c400d6851b08021203eedc024608001cf008de880ba565fcc000a080236300771082520355ec001208113570009a880080800773004da8801c08023d5000a80807208001bb1c116c801a08005d5008618805a0cb21c0066080b467001a68801807a24800120800d3d099194803c08bd5b100001c804c02e50c005c08b8d9f00008c800c04585c001003daac00660800871002e6880da0818c9d0005848004081eb3900011480380806401015514805235f2c8001e55959c0032080084100eee8801e0801cf90957f480e8080a8550053f482c60bd14001360803fdd0021b480080802a55058994801c6ac6bc0002a398c800c6049ae4003608004c7019e50827c032e48006608001b703049480122d7628011a091af31000014800a,
  0x1fdfc00784bbccc002804008c000602ba5800140800fd9002b4080460801db70461c480540a00ea300000c80b014782400100803c6500288c80120801c8b01192880ce4bf0d4001c22c1ac008a084300000218c1dc027c2e2a240144080980b008b3c8010bdc204000c0802b3f0a21d4805417577c000608000e5084b7080a4031f78002808006b91ed2188014029570004c129cd800a21c1db400440808f23001f7c834207f528004616d3c400300803ec90057fc80243627e4004a08001910291e080100d3200000e,
]

theorem S0 : RSFrame.seg 52999668000000 52999668997406 0x410400000110500114000114100000414410014551545114411555515454415555554555555155551454551454514555555515545515410555551555505555450555545555555551555555515551555555555455555555555455551551555551555555555555555455515550555515555555555555555455555551555555555555555555455455555555555551455555555555555555455555555555455555555545555555555555555555451555555555551555555555555555555555555555555555555555455555555555555555555555555555555511555555555555551545555555555555555515551555555555555555555551555555555555551555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999667991808 0x0 D0 7677 = true := by decide +kernel

theorem F : RSFrame.finOK 52999668000000 52999669000000 52999668997406 0x410400000110500114000114100000414410014551545114411555515454415555554555555155551454551454514555555515545515410555551555505555450555545555555551555555515551555555555455555555555455551551555551555555555555555455515550555515555555555555555455555551555555555555555555455455555555555551455555555555555555455555555555455555555545555555555555555555451555555555551555555555555555555555555555555555555555455555555555555555555555555555555511555555555555551545555555555555555515551555555555555555555551555555555555551555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999668 * 1000000 ≤ n → n < 52999669 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999668000000 52999667991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999668 <= b) (hhi : b < 52999669) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999668 52999669 RSData.cov b hb hlo hhi
