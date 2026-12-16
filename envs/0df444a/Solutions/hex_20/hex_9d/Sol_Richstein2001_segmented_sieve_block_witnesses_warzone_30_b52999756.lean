-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999756
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:49:42.570154+00:00
-- url     : https://prove2.me/submissions/dbc02ef1-dce7-42c1-8fef-a9223a80c85b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999756. Every even n in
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
  0x8a7cff000080806449366800240818721000150800e080079f041f2480420801979001c30810e0803a13002ac480ee0800aab137ad8802a0802b3d02b89c80366ff25800204cc6d8000a08018e50610bc80200800265015cc4801c0801d23004e0c80442035ac00101723ec001e080a5530003d8806c080061100309080bc0800295141428807801ddf8068e02ff34006e599830006408799c70001088024080035b037620803003474000b66855dc001e0804be50017d8803a080023904c50c804412154c00461a53b00002021794000a1617d8006eabd66c001e0264e0002408032d10020d8802e0813ceb0006b480240823a8b000a148008080112d027b6c800408171e500042c807803e5740012ba60a8003608002c5039a1480383bcaa40028080116905e524800e08008f5089c0080104309e0003e06cb84003a020fd000540735181628,
  0x8003fb00d78c802208007570425888032dd44940040bf1dbc003c0e736c00321d7598014402d4f000127e90dc001c080146f05c28c800223389000280802a4f01a9a080082a71300046080033700e6c481dc08048070038e4805807a6dc023c0208f4003c3f5ac4004c08022e50193d4814a078f00050002030000160827b59000324801410bb44002ea583700020bc6ab0000a08029d7003cb480180806b39000234804a023d580036dacf0c003007ee3c00cc251edc00060804fdb0002f880760241740014080af4300056c802a08030d10008208034080366b007158811607fc9c004610e3c00012082f4eb000054802a0f5e38002c080026b02b45082f408203810005c8852601db5c005008208c900055c8034080061700e4fc8050020d64002208188410005108036080032b112824802a0800985003ed08008,
  0x4923e80106072edc00080f7e04005a02d8980046080092f1c472480120945a8000e0805d650015c4800602087000962ea7bc008e080101f2aaff8810408004bdd237a08082080acbd009d44809e080173301d2a083c40800065080006b076249000209eeb400881cd25c000208191b90001008084080a00d0001a880220c5fdc003c080d21f000714803808024bb000f7c8004080b6db00465c82d20803e57003b60804e08282b30000d4801010c0ec003c049b84001808045ad00044480a408003e50050748046081321f0001388032081a94007031c92c00440d4564002e0804e17005340811008087cb0024e0802208014d53712a4808a072af8005c1be6f0003083cdd0007e035e3c02160f25d8020e0802911002b8c809c19406403c808013c3005464802808001a366162c80140801085001e74804602b86000380800a9f0b9d50802808007cd14b2608002,
  0x132cfc016a03f0e00010080038f025ec080380800641368a7080280812c13000a80800602970c00da0802fa5022e40814408013670074c8801c36c900008608006c5025834803a08002f50800427007c8100449de6f805eebcc2ac004203ac88003608056ad00029c808e08008a51c9350803c0a48080036080030100bb5c803008001c102c37c80060fc0c00048025530002008001f30086f080520803cf7000cfc8012080ee21000468806e08020c3000734801604cda000620804bcb0123c4806608007451adaf0806c1adc98000c08003ad124ba08012026e04007008076730041f4802620ec30008e07a8740072080041b00ce1081260800eb10029ac8042193f8001ee0800595002d2c816811c944004e03059800284993c8004808006bb00a428801a6e76bc007208011ab001c4081360800551002fdc803c72942c004808033a1013cbc80d208006ad1841588128,
  0x800c8302d21c80960801f670351d88066080161500b934807a44d808009607ab1c0010080526100038480b406831c00080802bbd05240c80180323cc003a08001c12384d0806e080bb4b002044814408010a5024184807279875800280802209027048807e57dd94001a0803d0d026138803c0803745000cd0801c1109e8000c4c96e000623b03ec0052080078d003e588050214418002a082906500031480ee14c5f8013a08032b300353c80a808014e7024344800c080138127e89c807618b6a00030080229103ed00802c2b1288000a5be9fc006c09e98c500000c86ce08023d503a2e080040802c2f0025c880d4056b30002808009f503a7a0800e066e9c004018d554000e0803afd003c58801208002570f8cb4800a93783000080804603004be0801008008510cab008024080eaf500106880201421c8001e080103f02417c8030059e34004008001fd1135ec8114,
  0xb4e580006bc9724000803931c0016802d70006608003732acf84801208007f7022ec0803023aea0017408006530711d880a4080159b09e3f0801e080003d4270dc804053c75400020804ea1001c7080220803bd1029b2c8024080062f5419ec803e080063d00d378802ebd3e6400ce03f7d000462b071c008a08004491a78d0813e100003d303cfc84fa08010913768a080ee08001755bae7480260800da3003fe8808e080011b078aec800809f5b95000014800c4e568c004c3e2ecc014a0800af3002538801401fd200018736870001c080088390373880864ae5c40088083744d000294804a080a3010084c8805814b9f8000806d268002a0800067dc237c80641444a400120800d01498978805a08017e103aee48018019f2c0026091318002a352b4401200cec2c02a403b49c000e08310e10000e0824405f7d8006001fc68002a,
  0x803c65002198803c08000297ee00080360800f67133744802e272658002c02db2000062953c40034080addb00168c8032080137b01971882741186e000f0080015115a2c0802a080906d000ad4803e530bd0012a08003b91c4e8c81460800d3d0114108114080dca900171881e608096a900024480a20bc7e8002e069f84003e0800c770a07808058082e28b000150800208004eb080050b0059ed0004c4a424003c0b48940030067b6c0060086cb7b0000fc82a20ab6919000008809408006111cd7c0804a72c2740022035f580014080d9f10003408064109158001408029ed002690803608018d1018eb480100d9ee4003608013191d58d880021ee05c002e0ac5a800661f0c2c041016e67c02ee0355f0000c080563900a108803c0c2860003c080f6df0048c880640802c81004020800612a23c00440800bcb483b84805e080016f030c90800804da800004,
  0x80074b8f5c1480080800f0b003b8c80466db798001e0803145006024801ecf01e000360800dfd004a7c801408005fb0035bc815c0800f5b001c8481243e468400260800e0913394080361cabac001e08003592cbec880103f26b8003c0800035080011b043801002a0800c9100522c805608002d700c5008018091dc97000010802e0a4bbc009003aaf400ce081474100338880662b6dbc027a02dd08003608840400200804d1b0404d4805e080f35f0016b0812038d39000744b4838009c1d12f00198034f000070080003519e9608054080179f28b49880c8085f7fb0000588130080023b1337e8802a080028108003a100b185000e08005ad0a2538800a0800d2d001cec802a02bc50000208029bf005cd48030022c04001c4c5c3c0050086cfc002e080157f067938819e080be8b00485480fe082312300062080700800d2b2db10080360310bc02d218ba50000a05c5bc0032,
  0x28aad00028081bfd3000300800e048b44000a0800071080007f024751003c080179500d128805c0801a89000e60803408001af00da58803208004eb0543648142080026b0800409006a51005a0800cb90389348054b3e1f4001a020540011e080080f84d104805c2ed234003408020c3000ccc80a8b9af2402420228d0003a169d94005008000e90473bc8010080069d18e9348078080dd17004f8c802c189014002850f8bc000c8963040176ba6d4002520589b4005208005fb01ba08826c080020b072920800c081187f00021880a608009e3b52fcc802018b8fc0046100001dbb35f0803e0339bc008429e28c00cc080b4f700025480420801d9901b1308018080014b00e360802213f32c003e076220005ea1c484002a0ded50002a080050b00b6dc802a67b6d8003602acfc00181ba35c011a080398302efc8806c0815a51000d80810420e0a801a2,
  0x755c4002608116a100012880e8662658034202efbc001a1faf20001eb3a37c00060801837001108808a6a9bac0016c451080054360450003203d06c00d60801619003960800e0802a6d001184821a08009231a7ed0804a01a7bc001208011694129d8800608005c9025144807204131800760800eb740133481100800287005e1c824a4662a8000e136afc00100ca0a400c802660c00040ea864004e666b880062357d2400a2927250003a08000834a598c80e01252c4013607c1700020081d3110014b0802e080327700911480120825900042080204d0035f4811408009891b4a0480de08602770000d880ce0800b65001ef480520800061080006d1ba87900440800a6f44c20080c008013430bba80801208048ef000544803408001150800373014ab5013a081391500218080f608061c70113b483401928f4009808041bf0064e4813008015b50194dc801a,
  0x215940032080bdeb0001a8803c0a49ffd00001080d6080c3ef001a6480ba08000b3038a30829495eb48000214b5f40046080089b01c1888014092db00016c0633c002a0800a130035d0801a08001b708006b900a0dd002808750bb0000b480aa327a58004808015f702d21880ba080172300140c8088080ac9d00101480f008168f1000b34811408009ad82c74c80681b97e4002412454401980803ae100127c8070082050f000b7c812208007cf0563b080120802add0048f48036450aa000783b23d0000a080026b00e5a480120819cd3000438804a080036d009f3481fe0806ca1018c58822c1eb310000c7eae1800060985d4300000c800e080cee70040308010115b3000aa081d9e90002fc80cc0800c074624dc8030080c2b300049c80dc08018d1002b5c80b608018b9010480802875cd50006e2c85ec0046581e3800fc081970f0001b080240800fbb0e8ff8804a18f65c001c0800a990030b48084,
  0x6a55ec00160c70b000022d26a400660800a930159408018132c50005408000df2bd618806ca19410005a084f84d0002e4805e08001b729e0e0802c5a1cb800ba2858140040080f55100144c812e0800751002a5880820804a6b002bd4803c080011b00d3a4801e03e1c0006c0801297019f98806e080179b141184803433b10c0096080014b14a3488036025b6c002c08075fb00a15c800a779fa0002c0d7c18001e080298f018c4c800c083b74d000134813e08090c1003ff8866a0800a751594a4801e01cb78007208057d101d7fc80020803023004880800a0802a830393b480b42385fc0020080098f54dc6c80e208005fb15420080328021e4000c068efc003008059170018148048080037100959c80a808005810404548082080a0610015c08048b51850003e0802ec300745c803002c95c001c036414004210bd080012080a9310044f48012080058f09f8d08012,
  0x1dac00002a92a5400180b9a33100000480460803c4f0021008008080153d00661080b208005772f30dc80fc43ffa4009e081244b003bd8800408001f7027f30809647073c02cc080102509f16481020a66125000008801e03955c010608000e50f30c0801817bf5000080800c9103a10083b808003d1022230800e01c5ec0018092efc0066080032b01ad2880220808bd900f8f4800e02b3a800280800097128148802608084cd001c0c80ac08000ef011784803e080580d00099880be05eddc0078038034007208012af2912e880660800d1f0d625480549a8ccc00060801345001ab8800808002595c63c880102bf068003805cfa80066c82294008a0339c800ca0814545000b64829ac5b0b0005a0c3fcc0098080654b00058c807c14f9f4001e0805db9005808803208015370c77b480361558a800540c5900015a0800a7f67a88c847a3e0fb8000e,
  0x3523803060801f0d053ed48032081ad070002d88012080031d03abec805408042050075d4800a0800da300352880184a578800064d93ac04701776f4001c080102b016a7c80540506dc001a13fb58001eadf7d4000a3d04b8000c080092f075a80800e0800607052cfc803608007452b83b8803ccd3a8002fa0907b990000148156091e807000020803a85df0400181d1e7c009c080078d5a281480480800b23017eec80120801aab089a3080140668c8006c3138d0003c0808af500ac7880460801bd70a39d4803c8708f4008c08069a3007b44851a080085d1e46688014041560005845efd0002a08031d5000984805408003350332048068080044f01abf48078026b6400a808008ef1902448070023de4001a536cf0004c0213780006080001f08005cf07911d00e4c1314c02520873ebb0001808008029f90000408002f90800359017f29003639fcfc001e,
  0x8008291f2938800a081304b0008648006395cb8001408000d3358dc0800608017b90029a4804e08001eb08006c500b189003c0834e0004c467cb8003078b988003c0849a3b0000908062083ab8500017c81ae08214e10000f081d40628c8003e04c4b400a0b1ab84005c08101c900133c809ca5610c01aa1455b80030572398009609119c00344b20dc002408002ef00fc6c8014080116f03cadc801cb36a6c001e087f09d00003081407ce8b0007c08092ad002d4880140802acd0466f0803408002a51f6f6881080462d8030808001f705e1f88196056964003c0834a41000474801208000e515c4e080060a2144001808044ab03987c806608008699bf4d880c808070bb001dd88012081e0a90001dc801808001df0432bc804654019800260428ec002808001f7010cd4803608011ab001f208050080448f00440080061bb174005204f590012288546c01d2,
  0x8231b50009f0803c08041110186d8802c08006fd007e80801008001cd0142e0806c0801cb50604f8803008001517ba188805408025b101a8808060080067905a3c0802ca7f498000a0803b89002d54801e08001850b13a880ae18120c001a0af361b0000088538338e9801ee08061b500032c8082080029300d998802c08002810662e0802802d990002a01c3a4001e02a300005a0696cc000e080c3e9000490801e08000e3080016101743500040801a21002fc4800e0800313019d30800a08077050002f48096a035f000241d25a800180802e3f0394c8801a08377570000ac800c1c78840004145e3c013e175cf80062080681701defc807891b2d40034080014b011dcc80601ef4a4007259b818008a080230b000a8c81b603d84801be080006508006bb0251cd04c0081012d0005dc8098088f84006a080f403005778805c08007c30488f0805a0818e29000244801c0800ad90032ac802a0805ffb012cf08044,
  0x47a7f8002c4ebe4000ca3f3f9c001408009a3267dcc809a0809c65000450803606669c004e0800b29151d28829c1a55700070a2f5d001380801e130009c08008080056500541084360801afb051c6c802c080749b00091480120800a210022d8809a0db48c00140860eb700002c80041ca49c002a03f930001408180110001b88054080b1b3000ec0806a08003550f8dcc800e08002a50058d080040814e4900079880420802c0900140480540803e2f004a7c802019df84008a319918001808004430042288006081cba900181c8048654d34007608000b5080020b04dbb100480802e0102760080aa080004904987c805808011a10a36bc804207e438002630619c002e08173e300039085ea0800191080025700cc2d01360804c0d000ab080980576e000242eff18004e0804a4501a4ac803401c5fc002604a908003c04e8b000240804717021d28809008011f5024ae8800408001397fa2208048,
  0x7a56800060800ef900159c81ca31338801020804be50006a480f418291c02a808081df00034c81fe01b5200058082bbe50003f0803e13cc9c0028080f2930001748038072fec002a08008593240e0808808009eb0050108072080010d08001152c9275001e1a0f10002608056f30303a480d048056400141e109400100863daf0002348012080042d003588802615b594001c082164900045c807a0813e3700172083460ed9fc002084fc4c004e4442f8003608f12c04ba8f893801700fc5a80028058368007a084d915000284800605e9d800360801639000df4801c080e54500021c80480820af500138c80064c5f78004a0803ec900307c800a0800281040200801a02e33c00100831e410001bc80440201ec003a081245b0004b0800808031b1003a6080b43e133800160806ae1001734802a0b9748002a08005f33cb94c804a0826b6d00011080dc,
  0x84af0900013880260801d5d15fc34802a09ff0df000008801c0806b5f01fe00806e78cc4c0058b408c4009008157b7000fcc800201e970001c404bc8002a01ed14001418d91c00040802c9f0310448018080ed6b001c7480a208c49bd00006080e427ece8042289c6140028db162c039279e560004c026ef8002c0805a3b000310801e2eaccc005408032b70336ac801008006490f689480180800841052df480200b921c004608000d3332bb0801802178000a40800cb502b168804c797be0006c08059d10067f8800202f80c0042a27c400022080c3070001d480087bfa04001e036e300046297cfc001a08017e10024708042192e8400280415ec004e08086c500648080660800ffb001314801e08002a13f94c880504e44d8000a5fbd1c00320801d6303b96080a608127bd0003848012080005308000df08da5100061a655c0036,
  0x800bf5170d908008080015d05984080100801543228ea08044076ac8000a0800b8d0eff34802607497800581b0798003e0b8c7c000c08008c3a6a6a480780801edd001ba4807e080b8c10005f880240800e1d010640806a29cf3405ca08017a500d578822801c6f8004a080025707094c80ca100001108000254e55210086080064797487c804c041ab4003001e444007e080014b080017503ca2100380cda50003a03219c000e0e0d2000300801613024680803c3a991800580645d8000c08006a1025440800803fc7000062e8c4400ae1d4c88000c080c39d000730805808000f1083a0081a008040a9005e4086ae080410b002384817a0800503008f308028088260001e100002b21af44800c0e96ac000e0666d0000c0829773000118800c082df0b00008080523d2e7c006c0800c7303077480660e3f8800060800527009eac800c30549c001a01d4e00004,
  0x8009850a1a0c803808059bd000bfc817e08000717146c082c6d228b4003c01f874002a02100800704e4638004a337c4c0234054ae40030080166f004f9c801c06045c00b4023f3400aa086a31300014880ac08013d90673e0805c08022bd000ea880340d7340000e08002a1038764800a08019810113108006080db25000e948030080649f00dbcc8002133de00040080010d014d60800e27579400e208016150543c0803208020e7121d248016080024101ae508032068f2400301aba5c007808200dd00061480fa08000890284588110083920900075883fa08293210008f4808c08035dd066eec8010280000722a7848026080c8d5001690803c065bb800520807fcf00770480b47dce44003208002570060f880540800679026260801608a084001208001d3080062b007c51000cca79e80068653788005e0805ad300db0c807e08041cb03603080123c06b400de0800335d629308060,
  0x84a9b900004c803c08040db01cec4801e843748002e0a930cf00000c8060080092500210c804808a1a4000c080003505a864802c08009eb02a6bc802408002dd11266c813e179b18007e08016091e448c805a08542230003388048a81948000a0800ac101395c8018081981700042c80ba13eb1000b61c93fc00464383a8001a1c4e1c000624c1e800a008006231a3ef8804e08006f701140c81280805bfd01298c834008008c3003174805c32771c001608000e90ab678803608018850253d480780812b5700020480540e37b4002a0247b00186080036d009f3c813412f15400485d7e1c0088080002b2dcc9c8096036c90000e28928c002403ef6c00840a6834003a081f6ab00069080180800065047280801e080122b427af4808c0802b9700056c809c08002a5031ccc800a080149902616080722f2fd400060d7cd000485163600020b277a0003a,
  0x8004c789514c802403aaac0008080d5b500055c802e0b1078001408003a11011b081680804555000ac080ee17e44c01ca0809023009d30808e0d1c1c002a081e10700156081f45206780012af1d5c001c181f1400020801b3b0a4a2880300801127002558803a1aecec01a660e348015406fdb0000c08032cf029b388006080070900399c80680801cc9000814801608006c5653730802c08001011656f880600e735800c4071430046208028ed011c64806e0c7ed000120800d87008c8c80220802a9700dc9880745b3ba000180c5c900036080118d0022b48034080025f1e4b3c803008007270a12a4801485769c0004088e6510000cc800212cbc800ea094304100001c802a0809ca300046080d008013c3042fc080680800c31122cf080a019ba50001208001b12647748012080009504402883b0cfe09801d208156c700078c81862282e8001e052ca40050,
  0x58110c000269a8a0004e090d66b00004c801201c66000ea0350b40006080050307df00803a0806c1900140480720801c4501c758803c0aa1300006058a1c0032080009709154081060809743005c1c800ca59abc000208096cb0067d8803a1c2f0c003e1efb9800220ad0b3300000c80540af6bc00380800ad93e7ff4807e479cb0022093c630000e0430dc00420802af1005db081900803199006ed081a6091244019e08012970d877881322fe05401b008000e301e32c800a25ff50000c09701910000188008bb9498003a2126f40012080261500c150800c080119b018588803606f6b400260200e0001c344388003c080001d0cb07080120802ff901ec0c80d209316801860826f4100009c80c22049e80042080130700322c80224bd5f00050760a50004605339400080391340030085b9090000d480c4,
  0x1dc1e4003221ca78003c0803d9100aaf0804008013f900c33080680812037000520803408005950072d8806e0800cb90418ac80d208029750c893880040340b0000e080088306a0fc800c080098f004f4c80340800ddb1596fc83de08001e700b688806e080386f001f1c82fe080011b170d00809c01bd6800540800a7b0d176080fe080177b001834805201de80007418f998003008033b9011d8880520800305006c8480200806b9f005a7480664d2478001008000c708000d3224d19002651a2dc000c043ea4000a080006d175890805c08001190122d880060801697001184801008044f900456c804409b73400ba14bdf00060080022d033af080060800481004d4480220802605005100800e083247f000184802408008bf002e9c801ca4c394001a027710002808021e50a5de0800608001190e3afc803201d570009c08012af0130d88582080b4130002448046100003b57fbe8823c08080c90003508034031a280012,
  0x8012410012bc80100859bc002a080038f0e9aa880b40856abf000120803001c5c00014085ad0d000208805808050b7001308800208004c162e0e48040023124001e08513df0000d88080760c88019c1d53b003b608002a1014714803a08f670001218a95c00140800c6d01561c8052080031d005160803e0815d1b0013dc8006080078b0c4478827422f41000f20829dcd0002bc80220801f01012738800880541800de08068bd0003148090080033d0b97dc802e0800a9f97ddc080381f1350000c0740a8001608013d9000e34803211eca800060802b7b00b02c803a08005fb008148800c09beb00012080103d007d4c810e74eb300086100002913968480960459c804202c22c802500811c1700142880180800a31003ca8801a085406b00008c800a8307c000c80800a850036b0805408078d3000968805e08003d7080074f0046a5003e080306701d8308034081d0770002888024080914f001320802a,
  0x80024b38ffd882460b165c000c080457f04b874801008034f10209dc80180800d79002e14804e70c038000e080210d00514c802e291120001e085f44f00012c802a023e50006032649000061b306c0036080276b0013c8800c05280000e00873d15000040803a0801c271f1d24808008016cf0ba7ac801c91938c0036080393d00b6e8812895e6e80016081490f0001a4802a08000c7066d38800ca596c0009008002ef00606080860803e2f00203c814a8d0880001e2e630c0186081fb010003c882a603febc0022042c7800560801af3018bb480400b85cc00240802f11049e6c8032080fb0f000af0829413bd48016220f4ec007c03180c000c0aa49c00540807db7016a3480328275480004080003b8ca9c0807e08034e100564c8006165a080066083c731000174801e0d63b00080080549d001c7080a82ce8a000de080027700b5cc8054,
  0x2d52803248a0810008a045b9400480800b7b1300a4800808008590d64cc800a0911311000048805608021f502db748036095c929000010802e080035521dac4800e7142a8008a08018b90fd53480ac149fac000c11625c00b408002a1034be480800800eb90074b4802e0801ac91282b0803e092c60d00001480a2043ff0000c99db8800240803a4b00767080540e04b80024080018d080020b0107c1000c080130700dfa8803a080d565001374800c04872c0042080d3750024a880d41c27d0042c0bc128016008036050007f880ae0359ac00f00601ec00a838bdc4005608018b30b4f20805e1021440188056fb40060081a54300010480c00805f9500cd7c800c08485090000bc8006bed2f00064122208000c1775100008076c00001c08036e30040c88108082ab8008c75d2e0001008000830727808002080909b000514815c080064d159ea482ee,
  0x705380002e3bd5dc0026080102100185880ca87867c01160800a67002798800a08075b900db0c8156b24ef800560802d890197e480286aeb04001809c1c6f00000c801e05f670005440294800380cc688001c0b5f2000920802cad037e3480cc082f12b0000c483b80806c290016a4809c083eeab000294809e067300005e080be930032f480c6083a505000078808c08001a5013ba0800a0abf54002008016f90086b480100801e4f00143480148703140024080044900b08480040ea69c009008067ab0006e480261d89b800f0091e6b5000028801cc06bd000323270a401ced42e7000160823101000444801a0800043073bb0801e0800b5d00311c809a080184302f6a08006083756100023480380801a9301dbcc800408000e50a48ec802c112ba4003c12e87c00100800bcf210dbc801408002b302db0c80ca08001fd16995080980800d81019d00802a08006070032a4833a,
  0x80062b08cc0080042cce9800263ee1bc00c0080d52300079c805808005cb6c5124801e08000c75e524082e8080392f006a50808c080227f06b3a881261d2f4c023e08000fb470b5081be03ab94007c0802e1901f53c80d808001eb08002bd04bded001806987c003e0800b2900be4080180801e2b028b70800605545c004e0230a8001208ffe95000014800a2be990004a0804a390009dc800a6fb958001408cae0006055a6e000183bf23001aa120f34004e2036000052c1dcac00440800a97001574802e0804a6b000888806c3a242000fc0806e810200e881b80218d8009c080124703c500823a3fbaec000c0800ceb064f04802e080a907005e98810a08003cb6b479481da08003297718f0804625179c001e01dd48001e0800c3130dbb480180800d2b5c7744801e080b599000ae080080801bd70027b0805808004cf33b5e0800c080069d009768803c01f1d00008,
  0x8000ef08001bb06ae0101d06733a00040080435702aea0805a0ca5240068081e35900034480c4080358103885c8054082d359000864825408049ab00e53480de09d148011205183400087c72cc001c6cff0c002601e0d00070080007f08003590654f10012186774005a297d08002c0800059682100801008001a54081e080380824f290004d0809604acbc00180b0bc400180800b1b0c4034805870e75c004a2676a00042051f2c0016080008908005b301d49100c60800b29017994806c0816da1001584800c080015b17b9d482c608144ad000b188118181a28032c080221b02fea0800c081a0b900012880b814b968000c08023b1014dc080264cdc7400220aedb0008a08009fd043cec800e0800293208d00805a29b1bc000408190090006e4800c080263f06930c80120851085000108803208016af001f4c804222ea6000040806065021fd8800608065a10004d4804e0800a130114308038,
  0x80016100a2a8806e405524005208012730484c8803808050fb00069880061405ac014e080107901ed508090cdfcb000ba226c2c022208002090ddbc8801236b7fc000203a9f0007208001f700f1e4808808aac7700005480061e4fb000140803cf1001388803a0800f0b02d4d480de0e26f804ce100005315093c802017db9c000c5ab45c00361c8b7800ba080159b00acb48018080023b02b48c80e80801567026e44806e080428501f74880708447b8001e0801a4d1758fc800208000bf095938803c3c2bd0002e08006df00c9cc80f00801f3900684c8002080366d0010f080944957c800de0800de5008694816e08017bf010f508038080109d003a60802404652800163a3134005610e800021401afb8004a08005bf03f62c80d02a66e40254784bd400043e007c001a08007370104c080d8080075701889080240802e25002cd8805e080007f02382c8006,
  0x802443004690803c0326f800060805f0900028c800a0814e750004f880180807aa5003e8882820800241080049d0189cd00560800e75381b9880300f666800cc084f397000220802a045b5400060409c0001c0805a3b0032b8800c75ea900090080151101f53080500307d0004608011e700168c82d8080546d00662c80940800acf00b34c800e0832be70002908058080570700b280809c08032b3075018802408033b901ad0080122fb7c400560839a1f0000d0803c11e6b8013814c5580030028d0800700804735001c98802c798f50009c0f4d080046994134008607f420007c082187d0000d8832a569e2c0006040428006208043a504852c81849ec604006e0806871013a60804613c11c0446080033700fbf88030027878000a080079d02172c80020810c9f0008b080780775a000062fe39c0004080017b6f8124801a049e08001e08009c700b7ac800a,
  0x8006f100fb04805a080056507b930803c660288001808426070003d88008080305900383880520802627001e54808a5677e002b2ca971c048803ca340078c546a4004e0815eef000460804808006d300f830801014adb0001401e7e8001805cfc800060801459005cfc80d60aae200186086671900005480060800dd5106f9880200800b650785c880300475d8000c080025918dfd080461a37cc008a3420f0004808000950619e0800c080043f011ce8801208006bb16fddc8152080009d02dac0800608049e503cf1c8010083cac00a808053db0005ac801a04847000c6080214f0133548190080021d080089b008c7d010208005ad08eda0800e08009f5001d2c821c207064023808000f1292e54803e08012af0034608028109590000801a440001008007d3049aa0804208003a111bd6480f88ba8ac0012080091d00de5880b20800679002cdc8020113d5c00040d002c0026,
  0x531c801ae080015b04d6dc808008009a901192c802216d328001e084937300006c804a080033508005fb00ca790048024b08003a774edc001808013d9001b548062086a9030000a08016080ce7b0013bc80600800097030384807a3f0ac0001c080018d0146888374080018516006080760575940050082cdf500015480046e787c00082a61ac000c08008f90021c48028098efe700000c80920834d330000508034b75c880020177538000443be4000180800373007110800c080167501b858800e0b46bc0084080139d03a2dc807c21ef7c013408002f900af0480a8080079d0242848432080011908002cf0946c1000a08036b90052ec8096080009d04b480801410833800ae1d15fc0016300750000808011e702dec080f6080c509001a5c802e080bd6b000258800e32b444001c080a6c1001e9c805a2e39b00042085d751000114805c01d164002208003b9575cd08014080302300059880e2,
  0x8097d900064880d85320f80068080035f73503880340803cbf025bc081b0080003d0800043272be102ee3772d400441d4e44000c7c3d74007e42abe8001692e01400080800af321d97c801e0803c65001c908018080160f28964080160811cff0000e4802408000b501656c80320802c39009538803a080074b03855c801408001ebc2ad84802a0892983000028803004a6f80006080262900111480ea1a7ad8002a08005ad00e86c80220800e71016b6081f21d1b64028a08013eb014a68806aab465c00060802593072fa88038023fc800cc0800a3d002140802e3285fc001808011ab11b3bc806208009ef0e0230802e030c240042080094f3296708062148dec00c631b640000c080041b1fcc5880062f226400240802a25034f5480540801e4d001d6c8010c8aa74001a0805e3100de08803c0800239015220805e4668e400ea0821b57000090809c0805d410007c88134082f4e30001108294,
  0x1aead8016c08008f500501080920867d1500004480ac080013d166aac8002098c1cf00001080120801bbf00ba04807c43fe0c002c9ef554002e1722c00006053a84004a0803e05001fa080100801c2b001e0080980807121001910813e036a9c0070438e34003c0850bfd0003248042080d217003fd8802c080006b07ca2080d0080051584fa80802c0802dc501be78802209e828b00000c803e08039a100101880580cd0f8006605706c004e07ee700480c3a5f0007808001e703822080020803f0b052bc4801208001cd008cc880b4b4b63000540340d800ee082821900009c80a808004cd85d70c81ca16d2e8017408000f108006bb01978100180d4b1000100801f0d060db080a41836b800600d75780004afe5a000080e0990000a3bd9e4003201c34800600805b2b00032880e8080170f09a4e880660800bfb005574813e0804541000b4081100a2920013c,
  0x4ccc000220824dcd000c3c80800849add000124804673293000f20b9609700000480c414157c00621672c00060030c8000609c9140001c02a10801380801541001158804a080008b0f0e5c805a0800a7f001f70844208000e903569480240802c810079a480b6080401b0061d88016c8bc8c00c6b7792000060ce664007a01e3200004080043f0231d88024c1287000260800bcf1772fc803c119944007e083d7f50005b0807208084650048d480360ccf80003008059e901432080de01b614011413fa44005e0808509000d80813808038ff0009308030630bd0002008260d500011080302a9a30001641564400180802a010111cc810e0800257047088800e5a388c00120d6948000a081458b001a7c8068080015b080032900ef5500460802ba50866b880900808fc90003a8800c086bb690000f0800c30fa08008c15a780000ca1a2f80540,
  0xc3ad640146080094d036698804c0d5ed000f057945000269c4394008e0800907007b4880080800647004e588096080637d000e44801806ce8c0066080018500f2f0801c08007cf030ca881aa4753a400d408008f906ca8480a808010af457fb48004744e0401b006186c0140032e8400ee0801feb000c7880e62b12c400280801517012c5481164205e000581926f000200810b55000410803c080bbf90070a8808236a7040008089cbc0010a88ebc001e08000c50800191152c59004a03fd9c00060800bb901b958807208004191972b48034081700b001fa480a8080f8b30003b481dc1a8e8c00c40806cc7017d54807808010250984cc80bc08077e1003ab4821429ad7402c404418400321b54d0002e143574000e0801bd90814588024996cd0002e0363e400aa2c65a000040833f65000798803208d32eb00001c807214ccf00048,
  0x446c7c001262e83000380e996000280800269129f90804201b9540018ccfb94000e7049c0005e080009708000f106db9d0020a817fc002e08000b5027fd880140800293186640804601d4fc007a027940001608059d100057c80500758e4008823b824003608003d10087d880060801a350180248134c686ec0046080094f004ff880860808215013cdc801e0805beb000350806408005d10344288002080094900227c80361745c8001608002770474b480080803865012de480460807c67000570802a08001af0f650481b208033fd001ac880540801e8f0015d0800a68e914002a6820680002d460140042080618700a720805a0800acf00208c802208015970ba048801e06924c005a2057b8006e56e0e4003a3ad29800c20800a97019d2c816e082924f000848816276eb240382080006502f880807e0800a8502e1dc805acff270001808001197a51a08006,
  0x76150003cd24d3800d808002ef0ebdc88006080023b015f2c80940d84d4003208001610bc510800a0a11540020080049d00eccc802a0916d8005a98621c00a0080067f00b2a48048080da09001b3c84a60804b0b020168801e08204890000d48088080ddcb00281480a2080661d014838814a0ebc740030d782b400de0802d1f02452880bc08006a10d08e08084818438007e0824ee9000404813008001190800269074e2d000802dbcc00222ab058001408077b3007c008018080030500f6508034080050b01eca88030080582b0002e88036080055d01862480140801b9d000ac4802a08d8f55000020817a0801ec500601c805a0dc108003c080141b01d200801618714c001e08001b708001cf00fb2901260e7bf4028a08034c9007b68818099cef80238080099b047ec8815813671800b808007f723c7488054031e00000660db0c002a080100f00e6a0800c9fb38800140b1b600076,
  0x8003b302407c804e042448002e06f08401021af8080066272dcc00b408011ef00107480081a66e400280800a130058148062080010d2054e0801e080b0bf002ef4804e099fc8000623888c003c0802f2906973c8012080d195000b60802e0804a5d000d8c807a0802267000af080340800a8b0712f8824e81fc1401b01b871402520296d800dc080480700d770802a0800b2d00b70c801408001c108002e3020595000c05e76c001c080109307a724804a05a5b0012008024d900f8f080282245e0005a17df2400560801e3d001e40800aad7264000c459444008408006cd0271748008d9cb8c0028080010f02646c803c08000c108001d3039fe5004e08467b90001c8802a080092b05f94c815e08007570040d884600800fb50789d8821c080085d05c67080480804e8b035a00803c0813e310010988032713f5c00240803a6d0007dc80b80802513000ad4800608517c900006080545668080074,
  0x5bdf4000837141400640819945000bf480f82eeea4007208053950038a8801c080032950b950801e08023f300dfd480782359ec00ea4bdb300258798a8004e85dd0900004072b5800544af4000086d6bee4002e3aef18003c0832e07000660801a080220f00173c8018704344003608e1b4d000010805a930a0c002a1b04e800220c8fc40002080028302a800800c080023b24dc48804c3a1670001e56b614000679db38003030628800240802987043b60805603ccc400300241ac0052324d5000560800c317cc964801e0363f8001808001f708004d501feb900a603537c00bc080025100cbbc81c618ade803c6a9359c01aa080164f0686e880260802e01042ee4803008010f104444480840da60c000601c8c8002a080540d0020e4800a08002a10ede4080360663fc008a1b14400026,
  0x801e49001cf080a608db48d00005480122f43c0000608038e1013cd4804217e6b00018080919d00048080660800683296f1c804a1627a0000a31638c00380807895000514804e080010d03e900809a58cf7400144dbb44002a02285000a608002693cfe4c807a13acf0004208019510535b484d4080373f00190c802208015170223e0805a0800cb5002d6c801e7e0e700066080112d006504803208009c7001b8080780811b67000eb0800c080033b0a01f8801c042cc0006e43e5cc003a2154f0005c08852c5000028805408054fd014d5081c008028d9019110800c0814b8700154880d80801bc50026e880cc08004e107a61080e04351d0016201ff1c013e05b8b002280354e000340803d1b021d3880140804291031f9080460359c4004292bbc000120ee824005a08003470881b8803208057d300298c80240812c71002704807805cd1c0004080069d0238ec8018,
  0x8003d16ee44080f808081050118f080ee080220902982c800c08001c91a3ed48026081d50d0003108034080210d00a578802008011ab012398804203d8f4016c08000ad01bd7481700a3e4400ac0c36fc000c1bcfb4001a080002508000ef0f2e19001c080170900a170805008160730001f0801877798000a01320c000440823e27000488826e080659300057c800801ba94028c40b51c005c08027c50057ec801c01a3dc0012080069d03af208078080051101e0f0801e0800761010284802c08152ef0005cc802e08008a5018240808608283e700007c805401dd7402d6294b2000e40800b23003608802e0853eaf0002c48006080017f01971080960814b3900045c801a08003fb3d40f08022080243d122f9480060800727291a8080020802615044b34802ac33d580024080010f08006550116210040080016708001b7068ca100061c8b94028a080063d039440807c4ddf480024080004308000a356a901020009130000d86b815002d0,
  0x80007108000b31f7e8104ee01aee4006008008dd0709ac8018080da5f00055c80120531b0000a080004908004bd0b52fd006208046010071f880f00804ab1001ac88046313eb4001a080010f00fae8802204e6840020043544000a0808ebd000780802003c040002a08015c102e8d4802e9e5890002c080189b00a748816e57996400402c82e400368c787000660803e8701e744803c08aa83300003c803201b2d8001e66a1840052080004f08000650865f900b6030064002241ca4800e602b3e40070081f1ab00012c848c081e6b90001448024080009d04617c8044731f240022080977f003f60807e3bbf74000e0800b29004e08801008719e3000138808c099810d000010833a08007c3319224800808bc64500002c80122220b800485a50a80030080017b2fbd688084083b4190003d0803c080076102a4288010080024105f628801e080035f00b67c8002080013d0800a7500b4c9001c08004550a30e08090,
  0x122ef000be0463a4000c04925400d208007ed002838801408053e9011270800a080066502049c80440bdcf2b00000482e008047e1000b348216080001d08000c11400b90096086b1cd000084826a3f3798002a08004e106b0648006080a74d0014b8805a080099b1fc3d4803201c730004808d220005a70682c00f008004090048bc813608002691afd60801e131154002c08023d501198480120807f190009b880120806367004e348018080249b0011cc807208036cd000590830408000350800175882229003e464a2c00240801993002f5c80060833aff00006880a0080042500aab880cc0800083104d00803e01dc2c0064080010f080015b0277a500501e4cf4001e08002f910f220807221e7ac003a08006f711ee4880024651340022083f701000240802c0801fff00a7d88076080050b004b3c806263d0e8009c0800527dbb80080820264cc00a84f4b8c003c081f42f0000fc8066080cd630001c8826a0803cd1002a9c808a,
  0x820cd100024081f4086019d0000b881c80809b770002d8800c0802273006310807608043c701203c81aa08000c1080013701deb1004e0805f09008544806208012c1000d7080de49ccc40024d13e9400340804aed00335480540800a610026dc8024088af4004808000ef022224802a0801d35052830800e0804a23000eb4808e02d618021e186f44024008004452ae8b48354b7cdac000a15a0e0002a08003f5005754802a0379f800060b7174000e080080f067eb0800402d4680024080050b0c9780808a2b5bdc001e041b500066399e7c005a1e5bb000e0080812f0001d082460252ec00400a29240078080fd0f00195c801405ea0c0028080016102b884809c34308c002c080aa3b0071a48004080187d002004802a0802e7f060090801e080100307245c80201026dc0034080580d000c8480a89f9aec0014081810100009480940800ac12df7bc80320395a8000c,
  0x3d388001c080031d230ca0803808004b101781080c40803b5300250881a608002c500791c80ee03f480003c0800d87008778814003a958001c080358f004d7080200806e33002030800a0801537007b0c800e024b20000a09777c00e405c19c00b4080006508001070788f500200801b59000f1c8036080020b0c6b50801e08aaf401149745cc029808018c107e09c801808028070006e482d837d7dc009012f364001c08001b14795d4801e03efe800a8080020b02d708803c02dd200008b11ab0001808008bd13f360802a2fbec400420aebc8031e0801d39007d5c807806c1ac000a0800617037e788036080024b1a268c804e04e0c00066080016f08001cf00bbed000683167800360859c390002f48030081784900030c8062257ab800160800053080011b0a599d007a64c16800ee080009d02529c802694079000186315e0001c080285b008ef8800202ccd40172,
  0x800e5d002f388094080041b16d5508036056304002441733c002a08035dd010d588032080bb970060dc82c208001eb0d1b2082360802cad031f6480249354f4004e3afff0004652ec3c010acfb5d000060376f400be390be8008a081a56900009c800c073f1401e008355b50007bc804a6b6cd800244c90a00070083219b0003008026080061f13de7c808e7661e8002001ccd800365dbadc002a1f236800160800b7b00ed548014080759d00070c816e080739300ff8880060803c1700142c801c02ec44000c09939c0026088f74f00004080287ea5f00026082ee6100060480281d90ac04a40800fe925b56480188989bc00323135980012080016f113ce48054080035b19a9e4801814be7c002a08002b301d0d880900844cb700012880180892c83000038801e0207f40054083190f0008cc801c0800871005c1c800c0822c7500024c8026,
  0x8025f70029848082865f680050081682b000c288036344d5c00a81ee9d4003a0800c07100698804293462c004e2a7e7800200800b112f888882ee0862dc0118080064103fa44801a08001a316bf9880940871a3d0000308006080062b0033e48104088f0c0004080073732532c800e080064705cca8808e0802f83014acc817675e1b00220080118107533080260475040084080431f02706480a0080f5db0040bc8050109954004c1c5d5c0018080283f01793480560802cb300128880367bd27c001c096564001e0805815029b08801e08032b705efec805a0800745029ce881d00282e80130abd578003217741c000602abf8002e080120d025a1c802609d2200016081136500092481880b7cbc00fa080125f0a1190801a08002dd080040701c835026423ea240054039a0c01183d1a3c009208054d10002f8801c08000c1bb4280800e03e6cc0096,
  0x8004a9a6e774803c655aac003808000a708002090cd8d5005e08321650001f8808c0800eb9008ce0807c06ead80068080bf39000478822c0270c0000c080161500151880bc0820a4d00065080180800a93002d80800a037be400301742c4000e08021f5000b50801002c3d0002608085eb0015c4800c0800371019064800485da0c000808070f90019c4800a0802653025ec0800c08010a3002868807e01cd7c00ea087d8e50000a8804208000710508d4805a067b60027e0805777000784818ad750b00228065ac0005603398c001204423002f8080002f30ba00805408023f3005b38801e0800e6b00168c802079a204000a080016f08001df0196090060080001d08006071243c900681e8f78001802e7380016747354003e0800551002ce0800c0810003001618801c08004634dc7f080020800359c66f34801e30db50016e08004cf00e3bc80460800595085ae882d031d41800440800d87004fc0805a,
  0x2a9394001208052a50031f0805208028bb008964801a56d998003418bbb00024080394d000648800c1adc90007209348c0126080edc50009c084164d9794001008037f700b52c800c419f9400020800509ad2568802204592400420803ca7007d70809008036350005108020080e2c1001c70801e0800b6f1118cc807c0a81a400300801e0b000774812c67cfec0014090604003a0299280008a2f60800280800fd13b9838801a080d29d006a2480c60806b110021c8804e75bf0c010e8e3eb001c21353bc00e408045490004fc80c40800aed0d3e9c80a408058f900056c818604fc28008208000130c395480aa01e590002e1e1e0c00d81ab5e4000c09332400667a90a0004a080392500847c8028080097700f3e4801a0801cb506f6988004080058102e740802c5770b800780800fb3061cb885ca50d4b4004c0ee0d40018,
  0x8001d301fbe4801e080092502b11080180fbe800014035d98008a06bfcc008e08efc51000048804a080625f00129480d2085a22d0000b08024028eb80006080020b03eddc82280804be5002654811e080d9a50016b08024081af690001388120080017b0528d881f408063eb022360808a080026510f8ec80305d356c000c08017e9014f14806408041ef00459c80a408047a50150bc8064080112706ca2c81760323b0010e080100f01daa4800a080050900a5608042096a8f900000c80300801273000cfc800c0800ef9035f4c802c0fc0dc00040817b7f000234807e080044f16fba8800e4062a40030038af400640800d8500882c8002247b80006a0801a7b01bb04812e080003b0800425046cd10342080904f00c5fc811e08002a51e89d08068958ac001f25c92f40034080030107fe84802605d248002e082eb11000054800608017a50045c08060080003d080017b1cf2010050081b03100046081c00800c9d0335a0800e08e0cb900001c8048,
  0xbc034002a08002e300567080740801b5900b228807e0808e7500019c801e6836300094027888000c0876ced00003080ea0805551012d8c8194080064900308c800c0803bd7000c8c807221abc8003c080048108fd20821c0805b870011c880ca05e614002008100c1003cc4803c0802b13009cac801e5f90e0001c080e2570001688008080051500a01880040ff1b00032080d4e70050bc811e06b730027026bc5000626c172c00ee0801105001530810a086277f00023c80102076b4000e0ba760001808004cd1e48b0803c08014e30016b8819008054410048d8802a069b7c01ee083233b00036881a22492ac006e0800cb5004d38804208ce4f100005c8034650964005c09c4b9100001c8064679dc4001e0422a000440808f990018388036097cd7d00001c824ab01378005408b1d0002408072b3010c988014085140300014080840800e4b091e28813c08002ef00f0c0802a,
  0x80467b0004a4803e4c34c001fe2aaef4019e400b08002208027d10017648042080014b08001c106bf4100540807bd30001f8801803a6c8007e033c9c002a1d4a9800147c92500028080009d03d860801e4ab1f4000803bec400340808f65008d54806208d59800460675240554080079d0355cc800657fc6800160800b657dc2ec800c26fa24005a080925700b43080120800551008e44806c2b2d740018062e5c00f011a35400d40c667c009408000430ad544800808032ed000eec80480bb91c002e0a1bc8007408024c50574f0801003039000481000097090c008026050384001803dbf4009a080049d133e3080fe07476400f6596678036a0802635000edc8020182584000408009710d9f8c800c081088b00099c808a08001150cf7e0819228a49c005a0802d490048a8806ed74e84002a5f4f58012a,
  0x806ee9006df48040084391b0000fc803c291444005c028f0400120804111001358801e0801f01001574803a5068380020203c4800ba7559440046087a6990000a88006080927100e07c803610a370001e088bcc001a0800f47111aa08028134fd0007208075250140f480e6b244a001e6080088300203c80d26e4d700036da98540022046800002a080015d042c548018150b4c00b0080f7910004b480ba028e38026e0817a010004a4814c0800371028024802e0818eb7000ca880480800761ab24d8801208000fb27702c800c093e1c00660800653009e40801a0a0a3c003a08092bf006fa880ae0806be100759c802a08041770004c8802408007795bb12080b4745f6800a215fad401f4080069d002c2c800608077ef002200801608003cb1266b480aecd42c80032080038f01199c808a080144d004900800608030910045f4801e032ea8001e2464ac00a0,
  0x800b4700187480f008110e3000b54800a08242e1000d2081400800065080011504ef2140e8081f1a7000090800833eb40002a0801da70042d480100804e85001d94800c5d5e44000e080958f00026880280242580012082d0400320800ac11a08c0804c2af7c800a2080091d040ac4800e0e6a98004c080037700a9b08012019fa4005417667c006c1efec400960802029054f6080e0ca0ae0010201fe4400c4646e9c00480804e3503e9f48252081e87d0003608036081e940056c73678001e080365300556c804642bb8001e8051d3000580800a99107700802c08002e70cbf6880060802fdd00256c809008004eb02d50c80060800bfb0ba1d081e4080025f0133c881ee0fd52c000a128fe80002080033d1a5694801608007090202c8800609695410000248002689098006c08028db02ce60808e0ccd44010422773400b294f3f80494220f100012,
  0x8000531a24d0801208d42c006608012fd005820800e336524008803627c007a08003130084408070080033d0079208140080e833004fa0807e7126540450d25e3c01c807e96400dc062304001e08000430800049317041001482b928006c080083f00c74080a63d599c0060086fe5700003c80269689c800040801c090061e08012020bd4002a08006df0033488168080017502ec38806c080016f020940804e05b9a400320806ebd0021408018080e6b7000790809c08010730395c8809a08002e300543c804e08001c10e82d88050081fea9000988800c08041590058d0803a0802b3103d98c800e0ab140004609804c001a080eaad002300800c080007f08001a51230c900a08e6a88001e080020b012dec802408005b32274fc809805065400900801bc50bf14c81200800dd5002614823ad40ae0042c0804d65003fe8800a080059f01442480180810b61003d448012080d289000660800608004696d6b248020,
  0x982b1c002a0b4208001c080444500054080540807e9d001ae8800c080080f35f2808012080061f9c399c8012080069d0074b88036682df40018521ff4000e08000c5080059302728100460725f4001e0915dcf00001880120802a73001a7c803c080575f001a048012080020b009f788048080010f08662880480800529004de8815c08000c1080011b234ba1019e3d84440054082197d00033c8066120570003e08001af58b3c48078080181300112c803c13c1a4001008029bf067cec80f608001d302028080262b6054002e08113db000f18801a65521c007c1f067404d045d634002a135698000a11d0540026080064900c5a880664ac09c0030080457f01e71c80ca08460cf000108809c0803a0010e08026f50007ec80320801d4b0036a0804208009ad03b314809614c1d00072080b62f0006648016080baaf0001e0807853f430006c08004e100ac38800e0800175276814806601beb00010,
  0x43248800040802b3300054080140802add019df8807c025860004ec037bc0002080588d000700805208184df0012e48008080066501264483ea0802fb3002db880b808265fd000cd882dcd56510003288d3e40030163ad400420b5362900000880180806f53001d6880644c5b10000c06fe2800086e0ff80052328fd400aa08011630d241080222d76a4001208003050128588008bb7ee80012081f75d000efc8060080d981001dbc80580800925001a4c809673ff080014080187d18403084bc65c15800f63d318c01b625d44001740801e2508e2388054045df0003a0822081000354804e08016af023460800e07d8e4000a349890006c84c82800301c4c88003c080006108004c7028141002a080569b00123c801208032a70126d880540806b4101f260801208000b5030dbc8024080024b1ef3cc80360804c670023b880de2424cc0014949f3400cc,
  0x800cf100195c806208098050005a8807e867214002205e0f8002408001af08003b902e1710072080224b000b9481ec080aceb000c248186090e985000018818c0801f0f002c10802c0800edb0112b8802232271c00380808d29001b5c80ea88003000460804c4b0012e480781a8e6c000c0807efb00b4b480620803ec9000568801e08c24c00103fe484004a02a2f8005410000490a52c08084175ad8031c097680006808012cd001df08042082736d000154801e080195115b2108028a97d600012043fd4007a080029501f5b88040080035509c7f8800e235b740078080060d06661c840008072fd0006b4815e0803f79023cc0803401ced80054950cd0000c0807a9f00acf8804a0800161080050b00ac0d004c08005b3003f84800808278270004b4800c052db40054080621d008704801c7c704c006208608f50000a0810c08000a308000ef01684900500802947005bd88016080366d0039e480b41a61fc0086,
  0x92bdc8000404c200002608028310740d4807e0801709001c2880100802d3b000a98803009bc127000018802a0800dd50065dc807808005d154404480321f565000400806f1101a7f0800224278c03360850a0006a080a44d005acc8054080015d036da480a238d12000387b65b00064084ce2500007880260be113f00000480161b3c300086080009505cf9c833001ed84000a08005290096f0801e08289af0000b4800c375abc001208078bf001e78808a51954c00020cfee00046080052f08008210030fd0002118cf000420cbb45b00000480340800511003e9480a2080013909cde08020080afa30007a08004ceed28000c08011a100a50080840828ead000318801408002398e0cf0806a080474d00114c80720800119080031d0112990006080025103a1dc80aa077ab8000a2653bc00200806db7002b34802808000d36957e4804e3266e8000c3d626000a2084cbe30001bc80660801db7002bb0814a,
  0x81268f000b2c803c37be3c001e080d84d0008488040041ad8004a083440f0008cc802825611c000e080024b042b488136097be1f000024800c10d154002661eae800481d5a1800c40800139093030812008175e5000d5080aeb1b22c00086307f40030080010f0800137021795001e0293f8001e04132c001e0ac2d0004c0805f110003d8803808033d30224488012080be250043b4800601c55800180640e8000a08003fd014a54814408001070539c480920ca04803e81bc978000e2b0d7400103c200400022b10d8002a01a7dc002e09abf93000018800c0825d930002d080500800a6704b550801c080cabb000dc8802a0854dc30001a4807a0414d0007827cc4003c008008830041c0806008000a703dc00800a08cb701000024800c0800f170e4e1c800c080150b06a10480600801bc5001ddc8036080107901c410800207aeac00100226140032,
  0x80155f012eac80e4080041b0060cc82be179c7001f208024170c0864803e0801e13001390807e5f7aac001e10a168002236c6b40002080183b001b50809049a810002808000c14a0dc0803e0ee0ac001608009590a2ca880805b1cd8006408000c50546f08002080009d08e2dc8006580f40006008033eb002b00800408001a34159c8808c080f0d90023e0803c30759800600e39080012082a5f900012480661c7af80024088b9c1000050800c0804b310440a880580803aeb000528801408000df19438080540853d0d0001d88166080a4ef003c5480120db49800081fc5880018c98a98003c08000c182eaf080060801ad5000cec80100e98bc01fe534e8804a404df400062337bec001e37b2c000180800ae5881a10805456f048001e02ff5c003c07e82c002461f5d400120898a8001013e588000608005290035dc8038,
  0x80007102262c803e5c27e0006c0800ab50037e8805e343dc403e03314fc0178080a1ad001284828207006800620802b8d00067c8022126870001e08008dd00543c8032540f700012080103900121480e2093804f000018801405b2e0002e239e44000e487d3800060801273005b9c80127b9568004c081638b002460802008017b30a69a0803c3332180030080010104ea288034180000d6356a081ec08001150f4548829005ac28053408001512b340080460800ab5175f5c8018080003508001072965a500548620ec000e081ebcb0000808010183ba00032080138700400c80240244e400960801e1700ab28800a08003b9bc6e2c800e08118ed00404880249397d00004080904f0005588006080e2d30001ec80680831ee90005bc802e08020ab00c2d08012aab14c00ba08016130bbe488066024edc000208012410082a8806a0800f530722ac80720803835026130807e08067e50002648270,
  0xa82e8000c0800ceb0026108006080032b02126480320802e3f02daa08250082ef550000c080c60858fe100003c801801a6c4003c08004550e9c7c80060801307384f0080360800b89001a348026081d06b0002488024080004351d00080181d9bf0010e0c8a7c00e208066c500ae308038080555b00958082b008d97db00006081ca0815767000a6480043949bc000e0801df504a43880540370c00052b8839c00600b598c004a369b08015a0800773003ffc8162080142f0251d0812008008690029d080600e39100048081e0cb000b40802c07a678005a08000e35eb8a480040800e9500123c8020080009705837c803c82585c001605d0a8008061c678007208065f3000e5c8096081e14900008880ee08008275247cc803008007c900a08c826a16e198000e096b1400420203380046081640f000d8c800c74250c00020803f7d00b7a0802408013f92b359880a2080003d08000ef053675001c,
  0x1af5c00461e9ac800240828885000510802605587c0078b9e4b40030080442304692480ac080013346ba74800c034e8400323f5ec0006008007550d9d008066081b0d7000d04805a064b8001e008100610037c0811e08045ef00d2cc810e4f73b8002408021730007e0803005a540006002880000140821475000088800426b410000c08002950080888032081294700449c804608000df112d288008084c09d00018880fa046d4c0308080618b0005ec81740800c5f017ee4802208000f10138d880180201d800c80800a4900299880160c419400a20716b8000c080008b7710c0802c08a55bf00008880424586740114300bec00ae080025f0508a0805a82efbc02b81db94c00163da97000660800509004fd480cc1c48ec0002080010f08001c908a4a9004608005ad01f11c802008528f100004480700801e1300cd2c8030080cc91007f5c80480caa040012,
  0x2e3390018c0801b3100536880102b47d8004409c9b0002808006f108cc4080725755ec004808021f1002fc48042081e50b0009d8801408056d50118a0807c1034b8008602f9fc02280a292c000a0807243012a98806e05b8ec00540808a6d00138480be08641690000d8801206fce4002a0800c250105c080500f09e0002808348650000908024080002908003a1087439001208016f900138c802c37c75c0076080064d1cd9a080a808002ef0234f0802a06bbd4000808008ef0cd19c80161d2a40009e040b5c021408070750040ec801e08015c13166e080b4080a43b0070f88048080017b034ab88042080051b139f44805021bb24004608007730429488024606150000808000350800209044aa1002a0c9dac5000004804c086b25d00003c8026076d9800100803bb904ced8801a080004708002ef04c52d417207a49000b408001011c6b7881b24d74640268034224000208046df0316d08006,
  0x801fb5000d5c801e21a7280054147870000e081056b0006bc80100802eeb00069c800608009ebaaa61880020800b5700b8f4807096de9c004208000fb014dc080a4035b28018460c99001700802a9709af1080120803eff023f74802e080010d61f5f0801803f060000601a8a4006c0804ecd017184801430260c000c0803079007ab480360251b0008e080238301ef3c81400806ccb0010f481980f037c01a433e704004008018370020ac8066049e9000540568080038080a0e5001ca8800a64e444000e733eb8000458c4a0000608062ff00b6f4804208008a59cbd30804e2c74ec00f009c6d4500000c80328ef450015a38330402cc0c9ffa900000480c419c9a40044024064001001c95c00420dd130000e0800ffb00b7dc800408021d70034ec80600470dc006c080065509bf7c803e08001cf080030102f79901d43d91f00240,
  0x8f1f44006408004c700a0bc8054080204d00081c800c0ebeb4003c28773c00120805093037458802638e94c00640b787c000808001b10084ec801602cbc8003609258c004407e36401240801aa70410c480302e71840014076834000a0802bbd0083d08008035de000b40800d870011088058230148003608047fb00098480d40803b5f000854836608014710012c881da080015d00fe3c801073d8d402c6080f5db006628802808afa800129c716400480800407013f8c807e08cbb07000078807a4cd884000c08002a502ce24807e30c8c0004602a684004a1dc6e00040026220003c038b98000ca98f300002080128f04afbc803408009a9036f8480c6080062b0180188060081fc090000d8803c08001b10800259033061011c2b094801d40800277026c00816808abb001268db3e4002208b0ef9000060805a0801dd700129c800c,
  0x51e14001208003010158188010053658000ebd9a9c002e080101f0038d08008a7740000341b84a8007808000b3318d388032080136d000b8c805a0496f00030080824300175080ac08000df080015d03f9d901a028cb98014801f668001a0804f2d00509c803007eb84000c08307c70007cc807c08367fd00072c80fc0800ffb001e3c805c0804f090003448348c7cb34006c9da8640238080055104647c80420807c19014c28802608062ad0004dc801c0f32dc002a0806da5000480802046ebc0000a866364000608003370203a0803c096e88006c080108502be908048080062302c4c0805a08008e15b07ac800e152a10004c0800acf7713488008080a7ab002308804c0800137033e10804e080229d0021e4800808009f5010c8480b401d984015c05d4240366080011b08da88809008005db080083f002669002e0800f0d06683480aebd954000300794a000440dc7d802ee,
  0x800955199d7080da080019156c8cc801e4e0520006401b0a800b4080151104a970802c08002dd0d6f2880068628c4003c080021d0c51d4810829099c00100802ddf00083484be08014cb061228803cb0267000580809f890024008008080848b002f3080046638b80018080e68007803448800381c1b48007c080bd9d005520820c08c1580136080042d008a3c800c3a59cc00904709ac0002080003b08005a704b461009408000656f9f48805408433bd000210803eb9b754001222205000060ba7c57000004803c080160f024de480961e53800160080009502f94080361e246c022e08acdcf00001880f60802a4f033654803e157250000a08007f70102fc80080355e4007e0801a51000d90801e091a2c001208159970008f0809408000fb00ef8882d01a524802880800593048ac880480ab10800200844d9b00008880240293e0001e0e16d4000c,
  0xa65600008c080050307b60880d8cad258053408040430066108078a9aa20004c0818b53000f48801a01c41400720802e93008bd0801608099fb00a5b4802c08009f718817480281ca88c0018080276b0403a4803e0806443014c3083060951fc700002c8012a9bb80002a0800da302d584800a02dd68000e132a340004080121d017c04801e189f78003e302ddc001c08083290004d4807e0dc6f8000604dff4004e5095200030080467b000f00801808017b90d1a3080241a4348003c08008ef00c5d0806e08003f500878c817e0803f3b00ac3884ca0804dc90009f480b808653930000248038086f3950000448016080014b0800167085099006808071fb000568800a678f3c000e081a0cb00158880400661c8001402a050006641ad1c0046576468000808001f308002cf008759003a0800e7500288c801408005514bcbd4803404ba740002186380000a0802a97001df4804e,
  0x80026b00b2ec80180867b8b00006c8014091306500002c8042080018d016dc0800a0838e1b00066c8050096e5c007c8f187c014c08006b95c58dc8046080006baf1c7080de2ace0400560800af35fff0880040f090000aa0452440058080030515f5f4802a08009ef1bc40880960392f400a8346d04004a08002f50f32a880e4a4b25000a8afe380013808057470006b081060ea23400c810360c0088080016f08003fb0156e500126297c0001a080025114548c8012080021d00cea8805805737802421c824401060fbb0801bc02aff000e00800773245990804008002f500c0f0802608029750018ec80720801c8b000ac0801c02a8e8007e035b1400ec0606a400ba14f3c00034080a4f300790880d46fd73000240201e80004080290309aaa080383c6ef00004080020b009cd8801a2cff9c001602aa68003008807290001688054,
  0x29f334001e08000b3145098802408035dd00804080180822b1300033080180ac4a000a8080017fb6d2d08008082fd890002008042080109357da9c808808006c5085944815c08183970000fc81284ea1e4003608000df0379a8807c08001eb11220080320c00c4015008bceeb00004c803c08005510d9dd4800a05fd90000c080138b1885f8802603982c00840801675151c4c8172080026b03ba60801208008e903fc6c8018081979b00015c80124a4c78001e080adcb005dfc81b201e92802c20801c331ce60c801404496c005e029460001208019810a172480b40800035198f24c0ce081510f0000f880be0fe9c4005c02498c00221e2a00006203f67c002a1694a8001836c308000a03a5b400180816b1d00018c806c080052f043b8480c80801b5900105482c40810271003c7c80ca1619d00008042560003c099f68007c080013d08001b1016ef100240809f730005888006,
  0x800233011a24804e100000d080015141e441001a034c6401aabb2fc8001008021f100124880144a69b0005a08019cf005e4c801e17c50000fa41eca401b208027b303dfd88130058e18003e0801d0900274c8004083e4dd0005ac8024080074500b0f4803251bc38036608002090bbae4817e0800175075690802a080020b080037302e0bd004e080002f08000ad0cb3a10002080080f1cd8ac80604ad65c00225af6d800420800dd50060cc800e080a6bb001a0880040815409001410804201a064009209df580022026a54000e0ce85800221303a40006714258017c6679a0007e08107a1000a348180080bcd1003eec800ab9a1b0001e090fcc00a447d874003a29f3880012074c7c005a080334103498080680807bd30128b084b0080416b0266908060ce75b00150080143300f0b0801c0803085001cf880662baae40018aedd4c000208010b1005b18803a,
  0x8023d50089e88006080152b24cc6c803210b8a800886f4ed8010201c0a4001e080028702f9e8802a080d375000b7c832a08001752dc6c080980800a7f0022308030080024102c0b080520800047264f54848087b2bc0060569dfc004ed1b4d0005004dbf0000c0805125011878806c4565200064c066a8005c0800239469e2080182603300018045f40003c080236b0008388040080031d080064d0087d90006080015b14394c805c080018d059ca4809a0800fbb001b908038081bf2f00046080522e0dac006008674d100006c800204fad8002202f07c00261857f800965349bc006c081b2c5000eec800a08001150651308020bd48700084afc568036a080526d00123c800e08005f3aedf48808402893001620d9b7c01e6077500004001a28001081577d000b4080085d1f1ce880b60801087002ac48076080028110bbd08012041fdc0018,
  0x815ae70022d8801e04e94403280338ac011c0806c2b001634806608037f10027b8803a08017b30065c48084080b81900681c80060800edb008ca08062080038f0256548042b99a080042081330f00355c8004ad4ccc001a080e537002788808e04020c0060081daf700054c805c080006550b0cc800a5ca21000084cece000400f07e0001e13049400c81f782400240801d7b0041cc821c2c5d24025208001cd007f90849808008db00ae40800a09adac00604808c4004a3caf180052080239500e754805a25cb0000180800d03002f1080260846cc30001c48064080017501731c806c080013d2c7dec801206f3c0001a15a46c001e080006d45bd10801008005f31c7190809008a7407000090803208011a10945c4802e08000250b847080140811fc90001b88040a6fae800140801d1b00998080e40804253000ce880060800151080017b04744d002848f21c004208007615e2f488018,
  0x7224a400f0080030517e09c809608089b9000ea88006087a50900002c80420800f950020a884ea08003a108004cd00a11d00fe1f65b8001063b2c800382fdfb80010081e0f1000078800e02d0c400940254dc0014091cac500002c802e0800ad903a0b08038080050b147ec0814a02fb94001e0801c130008f08024080008304ca18805408164e9001880800a080014b0f417c80060801f67094f2080800b88200016080cf5500648c800808074dd00fecc802a080448f0154f080520825fe5000084807e08011a10f0330801a0807dfb000b24806a081d66b00061880681a7ff802bc08000e301b2a0822e08ce891000054807a0801b37006af0813008001756674d080b4080336b00148881b001fba8007a08beba100003480060800fad00b2888034080000b080006d44e80100200343c0007601de5c00325eee3000482f04200028080737f0008d0803808004e1006020805a0d4b640084a357dc006403a9bc0032,
  0x45288005a0b70e4015e0800dab049118804c08003d7010b3080ae0800773004d4c8032080d523006cb080be0e7d8c010a0800779081ec080480802717000770800a4c97dc0030080fadf0015cc800c08946cf000054801e8de77800240481e000180413d0004e08000e91734b480b4080009d0dd9dc801244eb1800500804c6101d558804008024cd000948802408000df121e6080360a9884001208003a90581108002696e0c001e28ba7000a80805453000dc0801608028db0093fc81a601e54803300800d550a2a58805208129af0005ac808a5abe50002a887ed4001a0253a8004208003e508004c100568d00400801843000cfc80140805c330089a4804c871cbc00261ecfb800280dc0f800140806dcd000b208028080075100abf0805a0807d530008c480060805213002e50805a0cfa740042080226700088880c61c185c016e08000530c38d0801810ac400056,
  0x8352510001d4800812c95c001e08005cb7b0e48810201cd2c001c0de44404500803c8503099c802008043af000ebc802e08000e92a8910802c3d8d78002e08009eb02e4dc80185a70a4001e0801fd3140d308056080249b00427c801208216f700058080780800b23004670803c08006a10243988048081c6310000c880be08012d101539c80260a9040013c08000e3120fd883506b4a58001e080337301fabc8006089659300002080281e8b50000ec130c4002808d5a1900002480f608f8c801dc1f8500014409be1800169db714000c080cd4900077480ec0207bc0046a60b9000602c9c10000e42ea340028080026518945c803e0800869004858810809764800466b9244001e299670003001c7d000068aa08c000208000f117eb2080220801655003b34801405296c0024080754d00062c83180ce08c01aa08011d10013488088,
  0xaf5624002c08015cd014ef4800c085923300028c807c080963d000f24800c05049c000e206e00000489e128003e07671400300cd211100000480f60800f4300b290800a866cac00120802867003438801e03c17400080800107017aac807806836c00b208002a500b6888066231324006e08017e900343080280800abd0c04e0815e0f62d400161e0f18007a01d2b400101cdacc02ac080904004401b1f4004eb70cc801420800edb007614808a080481d00249082ba93643c002408007d300b78c8064a1d774001a150b08004e0834f4f0000448042080405d00cdd8801e03c9bc0004080083f013494804207c9500008042a60002a6c06ac0024080013d117d6c8022082076100024080423be5840014cefdc4005408129b50038d4803c08047fb001dfc81000a7bd4020a08008ef001e60815220e5a40004,
  0x6f377c0052cafa280006080015b04ba5c801a0a2848007c042420016244c66403de08007eb047ca080380800257022d5080482d9ce000040800eb1008808804e573594009e08013d903b600801e08017d50195648046080008b08000c13a5d690044084c7db000110806008b1eff000070800a1552bc00620865cef00008880100500880006082c61d000354805608001cd00eec080300800305a874e080600243a002c20800083080009d7a4ded01f40800b15001aa4802803530400cc080150b00243c80d2b8e28800800821cdd000088829208003b3011b5c80cc03219c0030084c2df00006c80620802a13029608800c080358f047c908006994a2c00060801bbf0057688010024f18001e08020ff003804800e0801fe1046f60800408053b90005b8800e91804c0012080059f02a2d88018a66078012a0800067350d6c8042803eb0015e08003ad003cf4851a0808fab0002a0810a14c65c0058,
  0x8005a700ce70802a08111fd00012c807a080be090081c8802e080448f00054c801a229f880018080118d00333883340804165005340808c59fa08000c08008530270b08064080035b1debd88014c990a001ea081cc7500012c81ee0814e2d000cb080ba082884900017c801c4aeb840018081bd2b0000fc800202605000823562d40018520a6400fc0807ebb00899480480551c400fc080038b00db6c8008080042727ea8c8024080649f015b2c800408021b5000bc4807a080862f001898816cb2c65002300826a3d0000d080a00801a1103b7f0806603cc6c000208002ef005840801008005031079a0808409be38006e08057c50134d4814a0805ba3022588805e099dec00fe0800053034eb0801009d890000e93073c00cc08000bf3444ec809c08107cb001634808e01d80801a6080b9cb000be48016080059f05cbb0800608008c30903e48018043bcc0068080098f02441c8036081c145000388804e,
  0x80248500136481360800047096a08802417b56000081bf010002e01c6a400140895b3900002c80580822df5001104809808398b300007c809a080016107ab6882540e18b000a008003550511b080540806221012468802a080061121530480140801271101a1c803c08023ef044df48022281df0001a02be940028080c119000384817408128050000e4818808049b5001ce48006085fd1d00002880040cb220000608540a700003c805a025260000208004490d7ad4802802aaec001a1e15580016081bb83001374807a08014330315f8800c08004270057e081b4080014b08001df00c649003208002f905619480300802a83039ac4800a083461f00036080a208000170b546480cc080fef300129c806c08003f504353c803c4678bc006e034f78000c7915c003941ca68800962823b4008608711bb00016081660513cc00d208016ed00189080080818c6b0000a0802802f0d000200800097adff308010,
  0x800a8b472e30801208d444001e095c75b000030801a091504001c08099af001704801e0873243000108825a0812fb300022c800a08059b3005160807207314c0020080221b00a604804e0800161080024b01172102c2080016108006cd00a14d03420807d1b008928806e0518b400be026f40002008000c108fc0080580841f6f000150806e0801849005c8480607ea894001004347c00c20802c87031cd0801008081a700b8b0803208a32c003608011c3002320807c8fcb980060345018001e08281f500011480240802e850062ac801e23c418003e4f94d400160806727000c00801a08ef1c01ae080148d00ab90806208018a70a4c14839c0259940012a5e470000a080094f0240cc805c08001bb6ae27480c41c66ec0006c8c73000321c0834001803b51c000a08008ef281f28802408000c77317008060029f40005a2e9f1401882fafa401f60801e6d010e30815e,
  0x80022366c60c803e2cf650009032cef0004c2d3c78000e082307b00019c807806508c05b20a7277d00000880460807381003ec48276080016f08004d50140d100bc08044510020a8801808006ad0147e8805a08035710477dc8028bfa21c00300ec81400121960e0000e0734d4000691368800280802ccf00cdc880182972e8005ad71bac002645a13800480822711000e9880100800223008a4880323de5b400d00804bcb005bd4800c08221db000a14803c01b60c0026080c9050018f8801e081298300028c80060c1460006014bd6000b808000fb467430817c0831c0d00005883a005914803f201ba54001616f848001a08004fddb2b6c80520845cf10002108020080122316c21080600808c6f003bb0802a080788300025c80060800dd3094b70804c01cf6800369de9fc00200800e9b6f7624801835632c0010a300d40044080075500812c8052,
  0x800b7b052e10802a042e3c00520fefb800383f4768009025de1800340edea0001408320390000b8804c2c466000023aa2940028028e84001e08004452ee9f08024080015b2373a8803805e0180028084274b000108801a14e7cc000a08040db0007808044036db800340429f000320806c9100bb94801841248c002281ece8002a0801d7d00198c8078080a2c500210c8002677ab0007e26a58c00523563d000800aae9001f006ff300026080075700556c808253c76004940888f01000038803c01e7000286080009508000e54604c50014a3375c001c0800281005ff480201f4794003c0970cc00545be374005401cdfc00045c4dbc0006080079d0df48880202feb58001208008dd00955c802e0801327055c3880a88661480044080380b00082080040350b8000e0953d40028,
  0x2800003533c34802c02f3bc005e0900bd100003080d213fb540002080094f7852588018667b58001e0e77b4007c080160f01413c8092086f20001c08419e30000d8801a0801ad7054e24802205bd70005c08000713b8c288040080052980bc088002103de4003434ef0c0014419c84004608000b308b3c8834441b1b000728d181c024c08002958df11c80360804d0f002f38833c1ee210000a08017ff02658c8002266648001208058d5013364801c080068517979c80181a0c940054210a440072080010708001cf0cdbc1009805ac5000120d40cc0088b66c0400020822067000c0880280800a7b017598800c085d94700009080120800ec301bfe4803e04cdf0000a08016a9024264804e080011912732080a40319a802d0080804100056880401979580006024cb400a808069b3000bdc80b408029a70bbe3c803002df3c058a08038c9005e008078,
  0x2850000048125490000c082fb1f0000d8802608c39c000a1a0778003e1059f4004008010850fe184806636baf0006605af0c00140800083027f8c802e081669f0002a0803cc03228002c031c700078aef820001e05084c001608073210049f88062030ed4010003278403d40809d150001dc83160802051000ea08104080094908eb888048080d567000d48800c289b70003008010af08f4d0802a89fdbc00580800d210031ec80ae01acd00054b07288001a080004708004cd053cd500040815cb900018c802a263298000208003c7006854801c11583c000e09e12000600800af3017660804608017b902efa4800c2a8454003c0806b950005c4803008003fd389334804a086e9000120800d850d016c802e1ce870002a061fbc00ae8fe02000b01219c00676080079d002d2480ae0800755003ca8800c1456e0001e,
  0x38e22800f06caf7800ae084e72b00004c820a023918000a08000e92de60480120805a290008a08014080082314c768801608003a90080c480060803fcd033540800c030af8001e4e29dc001e085bf390001b080840803835001668801e0e2fec00ae0800ae500c0908060080001708001611fafd10050100ed0014e080406704ea2c802a0800e1d004740801808010a3263d90800608036050034bc80080cd6b4016c02bdc400c8080109300be1c801206c368000408000a308001010b08e1005a0802ba304af1c802c1d5ff4002e025fc8001208aba93000024800c14ad2c00f60800c2f24d290805a0888e6100003c801808077a700039c80aa28995800ba08002ab00f6f481e00800eb700ec54810c0818f3b000d14851e1f8350005a055a2c005a080039700ba888022059034003e1f052800400800233026f588014080371b04c1c08052680ed4002c08079b100087480d208005810f69208010,
  0x80024105dbc4800e13ee48005ed113b400380800ddb0ff584801c080191b06cc9c80260801c13024748801e0800359006af480160850833000030806e18c56c00429d6e5000ac2a7a88002c05b9c00012084d8990003c4800ac66228001e033e7c00262a35000012ce40ac001807657c0358080227f003f9c83900873fc00262bf1f0009a08020690eb19482a8080395b0030bc81180d4a9c002a065268001a024fa4000c08005cf014fe4801c080010d08008e100fe4d001e08002870277688018080044344b548800e97d0e4004808008bd01f57c80280902f7300003c803e204f200076067e6c008606a0a800101e52f8001408002bd040e20807814389001e42020c800500855bb50001a88162080cd3d004f8482f208007bb092460805c080107925ac4880040800c4146cb6080a41a34b8000a0800a57002a3c80980801253005fec8036,
  0x8003df06450c800c080017b02c9ac8030081a54300011480840801039020d3c800208000e31a3120800c059be800fa080b5ab000a5c8024080be2500288c802c02dc340004083514d0001ec804a01f6e8001c05b0e0002008004c7080058f004b21001c080360701114880141c9580000a026a0c00a4032b84021cae3cf402fe12f7500104080004703fea88256443f4c0032228a7800340800e5d01275080304f0710000e04f8dc001608028df059208808049c268000a0801433035c1c8014081900900019480b2160f08000c0d1250003e48635c0076029c88003c57dc500012080082900576c802a2384b8006e0827b290003a4801208006650034a8802266cbc400620800599011b308030030070005e08000fb08004bd02a4450446024118001608006234d5b84803e08003f50108e0805208041b700752483f008012b5076adc8048dba62c0024,
  0x803325000c788036080035900b6dc805a08019b10121c88006080062b0058748068087621700002c8204090dc4012a080024b9fd5f0806e0800f4f06a5648094044b74042c02e5e401940ac36c003008055670008fc805e0800347021b708018081925f00072080020803ae10007e4803c08016bd000b2c800a08007090c0f30804808000d344ae4080440716380022988fa400360876e6500004880e06385b80012365eac00220386a00008b9e310002a5566b40004cadbbc00381b2584002e0800ed53668e8800c125010002ad614cc00747e20d4000c06a6dc001008dda3700006c804208047c30021a8801e0800593010c1480380801247012a0c844a828da80042028e44033060e4ec0102c563500028168ea0004808002576c7d7080300800751853e3080783857400006c8f4cc001e080130714e1e88090d4aac8005a,
  0x800a61360eb4815c08029a70033a4807c080064101f8fc80380835cc500008c800a02e1d000120801e13001d348036086099d000060801e0801a9306198c80200813f490004648006390f5800120803d7b002974802a0800d2100532080220806b5f00090c8014080fbc3001ab480280833bdb0001d4801208acc0000208072670009348010080033b61182c8048082ee25000264803c2a9aec00062089980066321a2c0026027b3000d2081a4c10000948522592c1801501a2ac80004080344501fda0811a08001eb01142480120804ac501e4688012080022300954c801808331c005a080007f08006a1033781003c080023300e868801808007db002088801a0952ac014801f7c40006080128f003f7880380b11d800ae24b47400400800d8b037fec801e08006ad817c8080260802923000eec803a1e08400006043eb4001a327f80001c021d98005408023d50078608002080086900dd8c800a,
  0x801e71002978800658e8740112081195f0000d880544ce570003c2193d8011a0485dc00140802665027fdc802414655400160800f59006fa8805c08008a52c5490804c0eeae801ce02bf4400140803745057644801c04ceb4011026558c00660842d9d000070803c080d73f000a18836c080059f0060e08166d69224002006322c002a08007c3003580800a0963240024b90b140054080869900660c8002517bb8004e0803979065ad4804c080011920e0ec80720803637000420809c0801bc5001f988042080354100045c800801fdbc0114080061106f2bc80c05c7f7400dc27d22400480800139080015b06294d003c140b440008511a6c006624d0d0000a080bf7b00068480480800655005ae4845c08002f509b94c83b0083e340010080013d0107ac800272b150008a080696b0015a4804e22d3c0001008000710800337022f21002c08003b30043788072,
  0x800e2700348c803852768c00460805dd3006180806c08005f308007090041b90060080033b2ba89880380801d89169b08803608005cf6cac548004086ea17000174800e0809bb100a9b880dc08003c70bd8108380080141b2f2d5080a0081c1db000090805c8d3bc800280800dfd11d168805a0374c4015c0809409000a2c8192080015108006d300afc9004e08003ad0159fc800208027d1052a0880be080004304fac480620800e9b0231f8807c080cbd700378081740800c25004de8801a08017cb130484801803cd54003608077b3015778807874d938000689845400ae080b8930053b081da12efa400e2706ba8007a07b7dc003c08006c500332c804e4b8db000d608138950014c4806c080099b0032648012080028112eef88032082af0100097c80220800c831039e08020d2cb60019e05c324020208649fd000060802004b160004608313ed00005480ea1a7a8000fc0800d3d1988b8806c9a80f0000c3522a80008,
  0x851d0004a0800e8f0a064c807c080028301c2cc800208001bb00ae40805e080146f0056c4800c041ba400180803c1f00876c80320dc358010201dec4000a26d9c000206d958000e233b18400080880051000044827008021490009bc8370748bfc010e1f029000260a823c003006f22c00400f138c0062080364d0012208066080c24b0005bc800c080421900124480040b94fc000c924ec40054201b94006e0801ba70028e8800601f66c00760e6ee000ba04e3b400320800cf1007078802e08000c508007e1016405000c0839c530004a4801e377b38000242a78c002808041cb01c7c4803c08000711ae41c80323a0a0801c00800a63001c6881b8080750700ff088156394b640360b3fabc01d208030cb00b53880240800925495660801e065a54000c080215f013af48026080006d03a840800a04effc000e0462b0000a,
  0x80568f00059c82a6081885f00098880525914a4000208129d300418080280800b8d0117f080080800b7b1605e08058080005308000c13ed4b10012195bac0014346fcc001608000ef080011b02c719004809b268002a080b21f0006b480320208300004080815301096881501b83280006080025943ed7480ae08009550076e0803262b864005801cbb400e60ad5400034081aff5000108801814776800384d6b4800287aae8800380813d8d0001b880780800823001dd8803a63cf84008c08004cf2317c48174844a5402a0080154300151c847a0815ffb000160802e093dd6700000c801a080064100b9f080ee080007f080030506bba500180994d7900000c804858d42400385a4fc40016025f68007e080e3ff00015c80361b45f0002408014cb150318802c06bc30001c0800293080041b00d5490030080281b0555d8802404ed5000623c2854003c080181d003404803403a434001e,
  0x805f4701d184803e386eb80012066574000415bcf400140807f4b0001fc8010abd2840066080085d02a918804808000290e6dd880260f49fc006408006790ba6e4804a08a272b00002080780800757680c5080221081a4001808cb5c002601e41000160800c414b207c80840802c4100a9bc80061bc510001e3925ec006608001b722f6f8819a08ab4990000c481cc085dc3d00018c82d2080fadf00086880e443ded0003c2287e8005a18181401c809d1d4f00001c8034080022304511480500802351010c34804008001c10977dc806008007cfb70444802008077710024748028171684003c080118d1845cc80080801aa700887c801c042744003e0434e0003a083931f00009c802a13279800120806f65015ce4805ca15f04009608068bd000230805a059bb4000408008a50061a480fe08289cf00006880520803a150003fc8050081f5410000dc82ec082bb1d0006b48284,
  0x80a22f0010188040080854b0024a8808c02e0d0001808005ad3bffc0802e080363b00093c801e080094f273c48808614d68c0054080544102aa9c802e0af6380024080c88d006b108032080605f01592c8042080132d001568801808005ab022e58807608d87c002608005d502f080802a088768900001c80640800da315a62c804408002d700701c8160081f697000174823c0800481007a9c80549de6ec005408067370022e4804208001010294b080d808000ef0ba460808a08019cf0018d4803a08006cda537c8807208184510000e4802c08001f33fb6d48006088691d0000d0804008003a100eeb0802a080085300efc4802a0805db900046880200afbf6f00000880060800aed3979fc8016327e10002036511000c4080022d018d08811c06b9f0013619d3dc00f868e12c000c08092b900326c8526080146b230a30804408279a100011880341e1500002002194000120d700c003010106c00120804261005ba88082,
  0x59c18402fc019f4c000c08045af003fbc803c080074b43fbf48054080060701ccfc80182f62cc006654404000360f658c00041f1ba403f003d55400a403c73400762b2798004e080005316d8d4800237ebd8001008008830d47488002c34d6c009a4f74c000080535f00046100003d3cb79cc0260801163007d78816004a2f8002402c07000660800a610023dc80207776ac00f08eac3c00241091ec0046a1faf0002a32e3bc00080801105002f0c803449a1240134bc05dc001e08031990225a080640bb5d8009c08004cf0065a0800e080118101a03c803c080bf890002cc801e4f75700048080007f922fc0802a081a797001474805a0800dfd006b18802e0800061080011b03141d050a2c7438003e08002411a665c807608285bf000c6082342b0878008a0a32b4000208000a708000e51443e1003c082d0bf0006988030,
  0x802cdb00a49481dc693fd4003008017e10151fc808e080058f0052088002b904a4000a08004ff1d6250801e0800f074d45ac803c5f31e40044080198101bcc480400c9ec4000e01b0c80010080201b0035b8802c08001a506f2e0804601cefc00a42005b400160802e970034208050080001d1f480081b608008c309ba34811a080addb000220818c08006a30de0088070080378d0007c8805c087d8f10000b08006089b14300010480040800397006d4480060800a7581e7f0802602689c003442e58c003e081027d0002608010080042d0066c0806e080316d00400c805e2761f800380801f970011488070080006508001df2314c9005a08019ed0130ec804e12b89806ba257c04000201d770000a080c8e30005c4800c4cccd4000e0f2728002a0801bbf08ffd4802208023f30275d0801e9b2d34002478ce04001e08002cf36add080140bb378001c0801ba7087030809818000170b8a60803a,
  0x844d1f00043880020808021000394805233474000120448ec00e40801cb507a3dc8102080018dcb10f0800e080abd7000724801e04e478043625ddfc022a026e8800460800607be587c800e080f25f000f70800a403344000e4a16a00070037b00005008008ef010160c07c16783800aa080793f000b8480ba3afa60009a39f7140036080b1b9001500802a08001a50ac344801a080044fb668b8803c080002908000499088010040080118d00198080e608916f700003480c621b2a800be08053f3006bac836604176001fa845264001002bcbc00180800cb50075cc802a59cfb8001e0ff7bc0012026fb8001a08022e1013fac8028080eae5000da48024080a09d00021c8020080166d05b9f48066578d50000a69f86400ba0801345000e8880148c8de0005a080de9700222480720802c09015a28806c08036f70011f080820969db3000024859c061ffc013c,
  0x80035b0395f88052080568900f32485c00811359000fac83820801edd012060801e0801e170109448026080016f080032900da49002ad02bb40016080023314d3a880140800c5f0012b0806a0801dc501ea1480082e892c001046149c000608022ed04ea2080025790bc005a080095f00428880a0080be07000a38801e04cadc00120804bcb0032288036020bec001a120ae800344179c00026080f107000884801202845000483a5340009408000290846a8816a82150400340300cc005008015d700c6ec828008000d30b7c0c85780a48cc0012021ef800580801fbb00f76880500808a4f0072b8804651db8400020800f2900705880041cd4c0001802cc7000143c7c28001008006f100b898801a080013900e43480dc080a6df0008348002029678000c01f640009a090f0e700005481100607fc002208001df00cb8880320802ff5005eb48012893b60001c,
  0x9519e4013e080c07f000258806c0800935064890815808004e10043c080a20800b47034fc480300800199024fc4801207f9180040081656b000a388078080664700316880c208757400b808006f100dd1c803eaf88f8041403b4b0006008034f1010490800a3f6da4002408010910ff384802a080007f056a008006080020b029de4807e080026b0121c88030084278b0000488038082af430000888024080060d0089e080d295039c0076026a9000086868c000660803b110059a481e008007cd0086a48168146084000a08c8fe7000030803e02758c00060815c310001b880521ff2e40042029e20000208028750045748082080a83b0052f8805a0801bd700b8ec807808002cf00a2e4801808006adb277cc808c01b9c400580804b0b0011ac800c02142c00540809c5f00180c807408033830073048006060bf801240801471326580806c082de80030080fe03001398801a026bfc0006,
  0x122860013808009e304c49080040800d6900d8a880320802c410c734c801e080974300b6d88040080295d017118804e0800f5900945c80260808dd30111e0801e080ca5500043480100800593028a3480541505c40018518124000c399da4000e08092ad0032a88010081ce050005e8800608518e100030c800cbf916c00961a05980006505af400de080069d12480080180360f000122cebb4001e0816811000cf0807e71d42c005c44375c019c0800d2d0017c481aa08112eb0007b0810406891800600cfbd800241118e0001208024bb0aeee48040cfdaac00a82691840008080033500ec9c800a0c6258006003aed800140ff1a0004208015bb09106481840800d01674eec82a80800cfb00a504816008072a30019148032080a7d7000460801833c790009017759000280800f31113880801a02cadc001c08c814005a0800cf70a8c60810e,
  0x989e090000288054057e5000280800b5111aae08036062db400020800dfd003f70809609329c00160802a5f0b7fd880481fefa8000808000e308001990c73d9005a3b37bc001645ef28002c080024b06c44080240c23d8000a0a44eeb00000c8012080df5b003e408012080062f322fbc8054088bb2f00005482065a288800fc0800469035ad080460be4ac010e0380e8043e08036f7000a1481b008156f10002c4807806519c003e080c49d00080080240800f47001c48800cd64260001e16dfa40096080040f7615b880060802c230005848060080028708531c8022080ecb9001e48803c08000ef080029501a551000208000c508004270207ed001608006df17a78080060cf66c003c08012cd0029c4800654117002a82cb52004b008011fb0014c0804008005775ccf408032080095f06853c80400801b23000f8480380e401400520800b3f00d81880864027240018086830500016c800408001c10d1fdc8032,
  0x80010702139080267f66cc004c081f0c00264cd0e0002808932f90000308032050b0c00420c5df8003c08294bf000a708016d805f4008c2f2b14003adc4838020a367fa40266208fb8032a0803923020494807e080d9b500011880040349800050030d60002e03b8bc0026556538006606c9bc019c08003590052a480800800371030a0c80280801591003d2c8014405934003a01d118000e0c7504000601c3600004087a7070000a8807e08145bd001fd480d2082166b0000a8800c07eea0000208746c00600802c39000e1480840ce39c00400800a85123cb48054080188f00126c80560800c950fddc0806008005e74df80080160837e3100009c803c05451c0222080107b558dc880e00800a390040e8830405cf70006209a4140010080082901620c806e0800209a98a708028372b40028e02193c0026,
  0x29bc940060033b2c007821152c0136081b9650002a080c842073000a80810be5000100801608003a10120cc80120803e09018c30809c0810345000318800e080ac0900569c801e080132d022fa083400800101080029502d2a101aa08003df0a20e4802c1181e40004080078d00339c80660800053280aa080201fcba0000a0801ac9033204803008005a701737c80680d31cc00360a5978300001080be38187c0038d4e394005e0815eb30000a880d20a7c64006887b6fc007e06fae800ae0800083027bfc807e080582b0014c080102222a0009602a114001219e81001ec08004bda4d798800e04d4bc048c048f04001e0a41e8001645b12400140800313032b1c801c0800b990213fc80060ec7300090080050b39def08066081509b00041480441a573c000a96fb28008a0801e131075d480a80a8838900000c80a2083dc790003c0800c1a5b78006c,
  0x804b1f000ad480f8080a723005ce48004080055d1e753c8092096c6a900002880280804cf10006188008082b6db0000988016080035507c25480120802d89028d58804233a8fc0044074e9400300800067052ef480540c6e13300000481540803f410275ac803c0804ea1003b7c8008774ddc00601aeb440034080ea19001374821e07e44000c6095478d00001480520df3b00044080f66700011881cc0801c4f009c90806e064c1c02e80806b0501270480100803347025d648048080c9890002ac80025f407000400800e7d698310807e082705f00009c80360800a9f001a8880060800c0700c354800e39da80000c080004308001750369e9006cb16c1000160661d40030128db4004808923b700003c80b6080221b064dc8802e1b3bc4001e264ed000d408002f50287f881ea0800665003da48206080db310018e880820802b270024e4802008013d52fa094800a8ea2b000d21f0af40018080010f081f6c80e0,
  0x80151f00fb9480b608004a307b16080169591b4006e08033d3063818834808001bb554378801c024f90006e092bed5000014808a08001f300ed2081e61190d400e40a04bc0060080085f3b3f3c802208000bf0505f8802408000c7ce3dc0803c4fad78001808002a5012828800c10000832c0580805603334c0004309dec006016487401bc08043c700132c818c08004c1111ad4802c026bac001045da9400440800e2f715fe480be0800aed03030080a20803a6300a1f482a00895c3f0000848132ab3fa800a40800df30048b0801201da4c008a01aa5800042cc49000c608005db2284a4800e401e18003c0802e850019708018080030500a540803c2ff488004204ff34000a036570004a03a01c0130080042d18498c8182080448f000e1880480804b0b011008804604293c00140801d75000c4480fc080141b002fec83b201b40800065a2f64006c,
  0x14ead80016080014b080026b02d415014a04315800600554b800561989a40006029360009a45f1bc00060801bbf001860802a081258d000b64801a0803109000ab8807c1680600008066170000a080545300f30c80e06eba0c002e08007eb18bbe0803e02c60c001c15912c025a27b9c800580800683262a28800e080060d0115ac8040080c8db000dec80b00800fa1000e4481800331fc01fe0803ebd001390835e0a896c005c93971c000a08000ad0301c8801e08019b100306c8032462d880058080002f061698804409be3c3000010800c269dc8000a11900400140818f2f00161c801c03a1f4000c08027d1002b5c8012080052f2fde28800208006c500242c81260802c770021b8803a0801181011514816e080d94f0002b8805c08008a506e9b080040800cf7785b3880300800335aef228801e080009d08003710435fd0056083398b0001c08004990468000c08002b300882080ea,
  0x4ad70018a2a53c4015821a51c00be25b6900150080028d00f93080180800053080008bc7fe010002a6fdd4004608002390240f0800803a2e0001601ed7400246ad2a400120800cf10043388036819c54018c08059e3001ecc801408018c7043e9480962117f0006a080130d005cdc8080080170f002324800c1905c4004608000114957f88014081c50002808080cb00b1008254c0c8f803484a87d8005808027370607c8801a0800f2500e24c804232a6e00054277048000a06387c0014022cc4001c080c7670083c4804e08000b35983c8802a78bdfc003208017cb00317081a2080040f173e14806801b0a40040063ad4001e080061f1213e0800e080003508000670aa04500ba088f6c30000d0801646959c00a80803127009fb4802a0f4ec000121d451c0036080103d04b390801208005990124bc80c008003fb1a1f84800211cf780498,
  0x1a382c00aa5c2258008e08000b3cb0c94801208003ad07d9b8811408011f50764a080360805afb00291c801e0802419000738801a319f0400102b79ac001e1889e8000e08165470022fc800c466dec003a19f200001e1e47dc001a01cff000fa080025705e11c80686c4d9c011808006a11a41d4828a0717580072029ecc0156d06b08013219553c01f20c61f0022804b6e0005e4fa01c00120800d0312618080300802fed0005a0800e2a4bac0010080258d001c5c800e101df800040800c6d038940801808002ab0f1c50802a40730400300250740008490354001c6a506c002002902c001607e678009e0800137461f2c8154b0502c00f80801d35000d3c8052a26930003601fc14003c952a34001a080038f0cf1e880be02385c001805360400600284c4000e,
  0x87716d000034803401de5c000802f2cc002a33e6e000f06fc20000a8080016700ca1080402c69700030080017b01a6d0804a0b8dc190000048054353e4c005e1b3318003c08016e10013e0800603b94c003849edac016608000a71915c880781609c8002a080009708000ad0833ad003008011a5007dc4803008003c705a12c801e08031c30009d880e608007c300850c823a06fc9800940ca47001aa08009a33f929481160800959006890801008005db0aa3d0802c0803ab7002908804608005030b8d348014020e0c008208003472279408038080bea900421081000800ac18bd9d0811408001510ba6a8802c080026908002a101ebf1000408074b9000df8801408003551cd920808e080bb690001a480d202d1e00030080010f08002f9030a81001a081fbc025204a9a800c00800fa308f0988090456ff8007808006f1029e18832e089e38f0000248060080d8cd00011480080513a4001e0800e2f007e70800a,
  0x800dd5008abc808208016bd264f4880a44874000028084840d0001b080420832ef7000054802c0dd3cc003c0846b4300007c8016080477d00f2d0801816fe00004e04abec002608000612f2358802a6595fc00105392a400b6035ea800e409e074b000010827c0804a3903294880a00800aed022b18803078ec2800620805f330008848022080099b64be708038862720000c08014b70915f880643ee980001a080239500cca4810608003ad01cd40839808258f1000b90802208016eb1951448024080015d29b224804a0802275004190803a0825c43000c54803e080022d7ae700803a080ffd9001bb480e6034cc000ac0808015000fa8805603cf6400fa08001bb07fe18819a0228940036080684b0063688042080032b012d54810802572c009402c19c000608003cb0800445007921001e11013c009c3386c4017c080bd67000164824c080188f0b03b4802808acf7f0000248062029018004e,
  0x80037101c4ec818a36ced0001a04e9ec004c08004193e778c804a0804633018bb0804c0802a6b01d0b8838c024b2000486feb10001e080bf0b00474480060809faf000208804e5b370c00160800371088e00806810c330005a43fc6400042160b4000c0c185400c80823bc100017c800408062950057b480120801df500d0e08012080af4f0001a480020931a8001c2b14c000aa0801b41000e9c804008004a9110964802c083854900016c815a080421f033f6080f86661d000a008008a5036ff081d471f2c801da08005d174436c82f4038bbc003608045ad00dc80801a2d08840036080346900b920802402b9580018080009d59eec880182b22380010763a28000808232010001e8802e50cf7c002008000fb02ecac805801b27c003e6a1bc0010c0800c9121304881260800c6d06aadc80380843333000194805a08007cf010e5881ba082252b0007bc82fc,
  0x802ff50386ac80b608000355889c880ca0baa5c014a0805deb01ed80805002a1a0000605edd4002808003350800565004a7d000e0818bd50008188028080141b016f38806e1801f401060801b730014708036082bdcb0003b4806e080098504e698802808015830069a8803e32f8840030045004017e19e240027e3eb6fc00180800eb1001154838e08075a1000468801a08019ed0235f4804808194a70001cc803408a8d870000cc808c08009ad00737c8088b860ec003608058f101db98804e01ca34006e0feec0005205fea400260237d0002a08010b10487fc80660a14d0001e0800821010f6480240c7b14001e08043a9000370809a08002dd00caa4803c3731f40062080074f061c00803a937e84006e08006f10068b080640804a81000bb88018080bee7003528804a03d4740042080f50b0010a08004080004316da48805008007cd012da88196050694005001af5c0234,
  0x80033d02532080080800a490030d0807e085408f00034c8036864248019c08a870004a08000e901b964800a08000ad0d2e28801a0800fbb4573e48022969cf0005c0932d80034080f0e90002108012397ac4001808004d50170648006100003b109f50802a0aef0c007404517c026409fb49900001481cc0808a0b00819c80bc2cf92c0130305eec0042080a7ed0003d880140804109011ab08034080009508001b11b84d9000e48068c001808000e304238c801e1a9d4000060804f1900526480240803071003b7480cc05ef3400d608068030004f8807e080d481000114820c08034630005a48072081272100013080240812f0100015880520801de102450480080d2e0c001608000c708f958805a0801c2d0cf7ec82e408089f500049c80b80800281098004c0180800a49008acc805410e504005a080668900411082d80801ddb10e820805408027a7000d8880d69b796c000608024d70484808018067b90001e,
  0x800d3d0b9928806808020ab001fd8803050c008004808bc880060081000f000148801008ab4e50000188072888c6c000ed95d48003008074fb001568804810ef68001c08000131cc320802a01f3bc00440800e5d00157c818a0807a0f0003f082940830580302243c4c002e0801597008b3880140808cab000a0080a2029f24007603453000448b0cd80034080199306f3608120075f60003e08000c10493548034079efc00082dc65c006402fd3c000c2740440050080a301005e1c80060592a00036080477101027c80f602a30800486e3188000c0800097057b608084057b180006b63834004815b6a400e808a9b2f00002480360810cff0002408038084d8d300011080960f4bec00d613f6f8024e0be5a9b0000048036095090002a28c25c001c0b75040008080011b06dd44808a2952400010,
  0x4c1b3c002e0800101010b308026080099b00e57c8024091404100004483060803c5b0014908180026a50003007acb000540809d9f000328807c046170006808002410ff620800abd0c84000c080ab070002048012080a97f004d7080b40a40280060080254f029d188024080017f014520802408003b37c26a883cc08036610024008042085d973000054807a68189800160fbd3c0024080010f0148448048080346900c33c802c4b55f4003c080e2cd000734804e08001910149a8803c08034e10008e0800a086034100005480800812cc001e0802b3f0095b0804e08099fb0069f4800c0b410400220757f8001a089a02b00008c805815a95c048812ac0c00700800cb502871c8036c3bfe8007e080035f00e0c48066080006103a1d0803208004692f896c800c080a5c500041c8018080f37300511480243e3ddc00b8085ac4015e33f83000044af5980032d370b4002e,
  0x80df690002a8805a08045ad03389c80de0830ea50001a880c477a990001808057af0093c080de7cad8400780d1e1400086b6c74002a0d811000240801a2d06fe7880723ad27c0036080c06d001148810e022b94002408000c1019fcc809c08314400a0211164004acd32f8001808054a902eac880880801f4900154880180800871010758802c080035b087220808a080055107e194804eb5a3f000360e7854001ca9806c003e15d9300138d161a001e60804bf700053c8094081d30b00009c81a6080015b06cb608028085812d0000f0802a0800a9301209c80080802e85002d14802a03962800120838147000104800a08000e5110760804e7aab04000e0801f750062f8801c08002390ce6d083aa12937c00ea0387b8005208021dd004b248018080097101deec800e1638c8008208016090875f4805a0a566000066a950c004805b5cc002c,
  0x69f20c02ec01b8dc018808024bb0040848058af062c002a0801f0d0b5f808066080033b0d017c803808007510a19148022080011900d5008038d2bf900028080006508001b1030841000c08010a5018b88801e4f3fec003808016eb002cfc804c0811ed90004d480720800269175800804a0faa540010080109d007d4c805c08112ed00256c80220804879005850800e93aa0c002204aa9000560804fd9007e4c805a0803b890031f080fc023a28005e08538d900005481aa08000a301f4288176080856d005044807e088d8f50000a08270247640004205611c004e70aaa00084080078d004f88808a080317f000664806022a93c002408029c300058c800a0804bbb0008e8803c08003776742b08030080033d638f1080241c22e8004e08022a3060f3c803e0801dd707b790812a08017b9160f5c820437d064009c08000a3314424813e08000e90e982081b6080015d080040f03152500660800c0b002448806e02d31c0012,
  0x201c9000483ab78000180804ecd0008d0800c080010f00dbd8801e080fb0f00459c803c08004e102178c807823f8d40066023688005a080b46b003564803802aa3c007e06ef48004c302190001e080009d0800223079a7d00140800905002ef48040080dff30004d4800609f7e000c008024410eb86080060801c81020604800c3c2ea40054081b35300045c800615d6c8000c08006c52f3c1080aa01b46400e439df3c01540800b57009b6482f65cb3000004025218003c0800c9d3652808078080d8290001508030c00210006e083493700017c812020c55400f60314d8002e1136f400840800a491ab76481fa04513000061bac340024b81564003a0834c2b000138801808001b701642880322535ac001c08000c719c40480140800407082fdc80340800043174ffc800608e4389000060804297bc6c00440800035080011517266d00c60800abd04bf2881ce,
  0x80097700f570800e180adc00726bef70002808000ef016a4085843260a800221e573c004208012973c2f7080500c1a90006a0800d13008afc807a09cb1800ee0806c35006aa480204f282c004e13d710002808003fb250f80812e5097dc0024215f7400168177700012081809b0000cc804208009eb09e238800e41b10c004208001eb01dc7880580800869c49bd88032099d60300001c80121832b00096066814001c05ef8c005a080238f003828803808233dd000238873836de8800fc08fd9eb00004080220267cc006608376010000f0806e080446f0054c4803a0801f9d00522080480801079001950802a1aad8c0014180001332c9d4801e080092f04a6088052a0917c006820fca4000c0e923c005808004fd092a0c802a0801979000bb8806e08077b3005a6480340898d4d00009c800c086c34000e0867b6b0000d0800a05622c0036,
  0x8017cb010ac480b405775c001e082980001a2d833c006077ec3c0022080074f003738801808179b900010880060841071000144801a08001d308002ef008279000a080059900c2c4803c08131dd000a148012dc8978007a080001d126ed480160276180026080166f0b9fb480460804f0702a990806c0feb380066080954b003bc4800e0800b3fba953080220806b89009f8480b608000ad0a7bc0802202379c001402bae4004c0d6efc01b6d16df0041a02c6ac017408001cd021bc4800e08111d300026880280801bbf002ad880320800fa7076ea480240801741005c6c801e08001b7ab8420803c08647b10000c8802802b09800500808a490039f880b8080017500c4088038046d48005e49e00c001a080019100db38803c0804bad0043d080b80bf9400032080075700d39480300cd96ff0000048028080016f142d048012084c7f5000168801e020cc4006802a3ec00280802dc7016d04810e,
  0xae3cc001401c1bc002e2415d8000e0383fc00a208007d300c748801ea48a24005ec92d60001408b34ad00006880be05e224013808013eb001194800c0800047080011516c32d022e08055670007f880846d03500032080448f00faf4807e05c09000220807c6700e7b480f85e496c0264082844017e082ec090000a8803034d95800260800de50094ac80a80801ad51de49c80b808001390360b4803e0802225001010801808001e70835a080360df5f4007e01cd4800520814b7b0008ac8008d21d2c000a3a45b000384ebbc0011201ec840020d073fc002a0804b130026d8802a092764001ca0ed8c0092526148008203c5ac000c08011d7042054802a08000530362888006080bd5f0025ec819405607401c203db5004440801d7b0045b881201df098004601d064003e080026b080050b00bf2100460801cc90368c48018,
  0x140c0804a408002f5020320800a0d8f3c006e080293f02cf9081180823f35000240810a026ef400900ede84000408005a7900fe480302179ec000e2943c800780807af9000ba8804c080005902850080780800905029a9080c20815b570001b480101cdd9c0014379f9c0012aac2a00036067d14004807531c0018080460100d89480460800b3f00f978800230136c003a080090700afb080600aadf000300801a3f1b55508012080539502d8ac8120080ab0d00048c8018087908700005481ec87fe1c001a6cbbf0000a6185dc009e1039a001ea02ae1c02c001eecc001e270e9000580ebaa0002a080142106b60480300801223038004805006b404014e080708d00e250801e0800269a7892c802c08089270033bc806608fb47f000050800a05fab4000e080074b1962a0804608001190461dc802c0801433076f4c803c080188f00419c8004,
  0x80157d01cca4803201bea801f20804679007aa480342c4bac001e0824f7f00027080187ca9400032080df990001c4802e0801cb70b88008012080259f001a9480e408000df080050b03a41d0194519e6c0004074f34001827723c000240c2d00024aecce800a2c32c0c0012080092f0037008058024ff0001808002950a93e080420803e0502ba1c8212cab3f8026e080009d08001153c1555019208006794c225881740800b1b058830802c0809043000328801e058c3400421ea1f8004608010e7007fa481220803a87000638801008006a100e0888098080066506654880120800049080006d8d421d0034080044301b90c802a41cc58000608007cda8b31c80860586a0007e0d9184000408008c301206c8054d59c54003e08003a92114488106080077918a6ec802a08016d301a868800e08000e9148fc480540294ac00340810d8900546c80080689e4001c08000ef0113648096061b4800c8,
  0x8013d501540880143af6c0004603d88400560ca80800541b1fa0000c107f9800761ada5c00020802753032078801608bca370000248020080772d00073c808a080135d068fc8803006e258000a3e82e4001208004250da7c0801a08225c50003bc80540aef7c000c3002b40036067f6000041140a8000c0801343264e4080020825e730000748030036f4c002abb7cc801d404d4e0021c080050306b2d8860c2316b00010080179f001e90801201a9c4001e080279b0498308024084b6d7000048801a6295c4004c024fcc000e080187d001fa0800408000fb080035903e4d9002c0dec80006a080002f08001d35663ad002008003d155085c8034081e3550009e48066080038b015dc880140296f0006c0800fa7001e38834601c9bc000e09d4f0003c08000e3050018801c06c8a00002019e8c00120833ca30001d8826a08278590000dc8004,
  0xe3af000140ff1280252ac7b4c03a208064db00034080162ec17c003608000e90382f8804201ddcc00140802a5f082b8c80280a93a400ba26e8780084158c1000a2081a2450007148036080119b07e300805a080356f0096fc803e08006df06fef08028993180000ec3af9c0004267d2c00187904940038080092300d13c8022021888003e082293700097c806008002570169cc80580800a8132e23c800608360e300018080e4080016f01d8c880740813ddb0031708046081dd5900024c80060800e7d001038801408031f701a6908010d847d000a808219e30007e080b41c5768002a0801105000f3c80320800025080010d0f938100522c742c005c45c6a400280801433000bac80920801a2f0612108036809b4c003a08015c50045f080085d7dc0007008007cf02c3a080081a94b00136173964018626a9a8048c080aa710018c082a6080503f030a8c8006,
  0x80458f01f0ac82260803f3b0003a8816408012b3000c808480080003515818080842eba28003624590c005208004a903f40880021862b400240803cf100b3a48010098994000e5097a0007008005db041a00808408001fd007f6880081a79f80046082e95b0001a48018083b099000084805409a002f00000c80780dddcc001e080010d052c988024039810004274daec001e0800d550a2990816a0800fef00e9748378037c94024612eb000046c9f864007e080307d09f28880b0080c385002ab8802803910800240800b8d067980801802127000140a961c1000008806a4dd474001802ad5c00a4080b5bb00802c804c01db5c00c2494740000c6622180052839bbc003c08001a50486e4806c080004f09c39c800e080051508b6b8800408047e1005df0800c0801c73135df8803c0800eb10d5c00803030b5200072080057709a584803c0802a4f00162c80ba,
  0x85e45100014480020818e1d000398804808556d30001e8800a03185400ce08200b1000cb8801008030b900199880368b68cc002408000b508c04c8014080010d08001990961b5000408014bd0edad4800c36f7a4012608001b708002a5014971013e3d93a4041607a518013c0801a11000930807405462800302fe2c80016a18a4c002c0808f83008294800a0800067027c308060095b5000621a7074003c08003f108004cf01003d00840804c33000f8c807802876c004e2da10000640831a750001f8802c299560002e08053e9000774802008026ad00175c802a080042d0035f0804e6aaaf400460ff078000c08004d5341970803202a62c001208002810700a8802a08000490442948030bf9b7c00040801b230334d4803c0ac1f4005008001f701440480880863b7100012c800808003f50139948028080079f002ff4803c09c5ac002c08003b91e1d2c80460e5ff800020800dff09c1848078,
  0x8093a7001610802e0801d5d1a589c80ae0800283081f78808c1af3c000a008000d3c67080c0800800199049b8082f802883000483df80001c808003ad789c9083f008010030a2810807202d53400020803d3301dbd8801e080091d07d7148030080131902517480841b749c001e90192800120243ac00ba17cfb00028060d20002a081963900012c800808013eb0f8ccc800a1dea5800420e44740012080007f06bdc08008087821500005080a0022bf0004408013872ab398800a0809fc70004bc81260800b650194b8801e08002a516eb64805c080c8e3000124801202987000840800af155b668809a08167b300027c80b6080085f01317880f001e3e80540080919900eed880460804f2d00081c80380ad084003608011ef034000804e444c64008e01d56800600800a3d039af88008081f51f00035880e802d61800a2080098583b62c807e08022391011a8808608006f140f6948010,
  0x8034370007108016096834002a12a0b00008441a60000c88e65800580801a69133c3880500d14e8001e08022db006644800a08005b36a4c58800e185cfc009a0bd4f8001808016150c6f18803e0803ec50203cc8004080bcb900485480662bad18000c08005cf00c4808006088c8c00d845d80c0042044ac000fca52718016a0be0b0f000004811e06da8800326a18b400a20801c4505d490867c0800a21002118801a0801517041a04812608035dd000e18802e08015c10032348084080003b08000652a6e1d00120804a6b00057080020bfcd4001e4fae70003a087c7d50000848020034364000c08006b920f4d480100ea48c001a56fe90001ec259cc00940800599abc50480306cee2c00200821b45000fd48010080015b00ab3c8078080037308007d3004f2d0096081123f000db0801a0805d3100dd0c804208000ad080039701ede9001c080040955ec00801e08000c1080015103b37d001a,
  0x8016d900e900804040e180005a0802e5b008844803805290c000c080085d01b4f48004080040704d5a4808c33e254003608029d70b3468800c0800a210030208070080d7fb000540838c58dd38047e0801a05082bcc80020315280042105ca4003c08026270027bc80100800617012ccc80060803217002580801e0b5e3c0030080024b04029c80cc0815a910001d4801e0800493035130819a085fc4b000164806a0812f490031f8800205d584001208064f900e020801e08000df01012c8024080099b392e6c80280819a8900237c80360802ba90617a0806808001df1d35f0806cc49988005401e170009031c030004008000431d4b70803c2e4358004836a1e800321e888400dc08414890003248008023efc0012470f180558143b58022c08afd99000090802608df94001c01b24c00c008084e3009ffc8020080265900239c804c08005ab72ab3c803c089f940026,
  0x18d4d4001008000a703daac800e036208003408103a3000870800e02ab54001c0226740020080052700370480420804f8500dd1880a80805b79022b38802a080076100c9a480a208018d900167080f008000bf08000df0c2ad1025e087c8a900003480f60803173055c8880061157ec009408129c7000354802a0848a0002c072908000a080dc310002ac80ba1bc240005a0800727156e04801405457401b0080a4b900328480fa7fdf10006c080033b01876880686eada8006408936470000608078af2e1000b00802f7d0081b080f4080098f022908833805baa8001e01d0a400820800dfd0b4be88096080189b00147c801e080062b032c70800c0800935196d8880142b331000961c7a6400aed315d8022c081f3e50002d080a4785a08003a03021c000609d962100001880060d7724004a27e698000401b9c000421c7874010e0800ae70164a08050,
  0x1c9d340006040698004e04002c003e0367600018080690d00059081600802659007cb08098080063d0089c0802e15341400600803bb905199c803006d28400da08000f10800709011e91022e08011a501ab6481960835380074080099b008b60803643b454001c0800685005994802602765000460801d2100c15c80a871321400200cffbc00b4080279d00067c802a39d0b8006408013f91049d0811408005cf21a5a8815eb8f52c005a1dd8d800d6080f50b0006b480440803079001a54803a08005a71d85f0801a0803a1304258480100810691001a048008080004308000611c7c25008e0801afb000ff0804e08028f700b2ec85040356dc00d80888aa100002480720815ae10000a8803e01aa94004c100002f08000352509a5004a08019a302b19080180811fb3000f40800608048b9000c7480100801253027a7480500800fb30767b4800a21be20000208000493ace7c812c0822e3700013c80d00802875000bf48008,
  0x800c5b2824208012044fac008c0801d1b00853480041f533c02b8080187f1a5a7c803601b90000a808002392c42d0800266db1400540801fb500455c809a0800be90071d0828822434002a6095531100000c802c0521ec001e0800251008c20804e08006070107d480480ec804002a080214110e620804e0808ff90006c4803c0d529c002412b11c0016081412b00151880124cfb54004a0804a45006b20804ec5af44000408000a74f8a8c800e080125329e120806011056000280800071080015d03a531006258ac740030ba589c000c080a213000d94809c0801087004a84806a080e7530020288054079920001e080699700093c80660807f150078788068103058004c08000fb2ce4d080e6259d74028e604a08022c1bbf70000c08176cb0005e8808c0800a6302098081ce08012fd0f6f6480a6080006b057828800e080013303eb24802211b878001a01f12c0040,
  0x7d9a0002608153a700152c801210d9b0005e241dac00c8bb436c030008063f500060480ae09e998004c080031d016cb080847a3b98017c3301700052084da4000601ab8000260872c0500004c80220802b4b003d508006080215b015f8480480800fbb003174800e05d8980058080018dd1902880802e5428001ec8bc34006601cd80008808000290dd3d08006080028d1408a48008d3ab540052095e921000030804e0800dfd0aec3c80301e3f0c005aac080002b41a2d08034e7d2d540342080149f0034188042080d9a500592c80520801231007530800208068e101528c80280821d01000864800c7fe99c0042080002b081ba0c00c080092f0092e8802a083098900006c8006080da3f000528808c023ff00016097553d00000c80560443d8007e1119d4002e0801aab000960804a0913d7d000044806a064b18000208053f500a414800a,
  0x3cd7c00580c0684002c6071e4000a0812e47000498826608003c019e08014750028d0821c3b4b48003a0c849c004841b59c00bc0800ed10096dc80640828b530006cc800c114e4c007408033a1018694808e08513b9000078807208534b300006c81a0080037104b3ac803a0edae0003c42d878007a0810c1f000424803c08006472de5c4803608065ad0002b080d0bc4cf001320804b3103894c81220304480016080038f080047f00576d0002321278002408021dd002a70802e0a0553d00000c80e0087e5c014492774c008a32999801ba2b0e5402460805f2700046880426e1324000208010bb04dd10800a2511b4001a354bf8001e080139f1d43dc8108091623100002c80160800683015c908006063b6400d216026000c80800fe904ae70804099111000ba0b80ec009606513001c4237ce8005a0a20ec000a,
  0x800dab1e546080480800059d9e870803004f0b00090082276500111080360ca77c0236080092f001b98813e6b70dc012c0800dcd0015d4804601ddd80084092070016e253a6401106efe0c000c1e27d400101644b400120800f31004d288042061e6c00121286700030185790006e01b1ac003008048a10034fc80060a0993f000008800408231670001208078020f7000380800a3901c3c0804c080a463000438805408025bd039d8081ee59a514005e02c6e8023c5c4c1001b62f531c001c096dd4039808065e3007c248058080135701995c80380812077003394801e08001c908002f900df41000a080a4c500017480440358840010040dac003c33119400200801c4502b96c80660800595072a0080100827a000181fd190002a0800b470c7e9c8054080017b01b7bc8014263a5c000a0848c730000a8804208002650068648080,
  0x1cd97c001208000f10444a8807208003590192cc803608008c300e5088188080153d06afb881600804b4300436880240df14000382dd15000182c4be000ba01f334002e08000a32487908162238e54006c08012d101f854811a081bf7300060080181af190000204d59400a008001bb113fdc80360808eff000ae0801a08003fd005e4c80182b4324002e080003b077e208008080261500b1b0800608072d90002fc80040805d9500077480500800139045734805404331c0534cac5640040052914001a7cdc1800120275e400c039d174001204711000340c4458008008008e101a3a8803a10a16c004802c37c000c0807a1500078c8014032fbc025201a0c000ba75ed44001008014990bef148036080050b02d6c08036188b44001e1048380066080023b41d174801201f2d80066080030100fb0480026c33f8001c,
  0x5c94000080bb5b000be0806ee900ab9c80026841100012080240510ea9c801808007d300ad7480b25672280020080265900fdd880a608001c90f6a5c82dc21258c00d408025e100310c8078080a931007a9c801c080036d00747c812c08001a50221dc800801e07c002a080057758df18803408000df0408c0802603927400ee262188008c080037388b500806008022f701eac08130080147125d3a081fa0805b4b0028f480280804f4900660c801a078f28001c0955213000030802a04601400360f24300008c017200006080181d003b8480e83bad440036656628002c29e4c0025811c690023a2df19c004608003df16d8508002080085f03028c802208009590046088024044e80008a09e173f00000c801aba9db8004208020110c5fbc800a08101f90023a080202a02200076c0e70c0032081dd000280288c002d8d72d900022,
  0x2037ac0004080283f03920480921217d800e81b07380066069b94000808005a700bc84804008012b500af5c805608002f505e100840008a90001bc080084100baa88054081295b000a20803008006fb0052808008205ab000843b89b800cc05051000301d19d0001c170b38003008083ed002bc880f208000ef127474800a08000b30bd4208048141e100056030db400360463180028080319101f3f8803808008cb01fc78804608002337bd8b4815ea00ed0001e082a34d00031480400800fa100995480c00818653000144808c080025900655c801803b354000c080172714e9ac801c8189dc003e16d5a000520800acf25ceb4810ab394b8020451c62000120261a4002a08004eb00314880720801a23007c6481680c1ce4028e0800251014e28801c0800e710884a08048080177b0032d0800688383c00420800dd567518080300cab600030,
  0x36ef4c000c08026dd00120c804a0d36a000940a6d28004e08000c7015aa4801815a584017a82297800b0080059f1dac588006080316100059c80960812a2d0001608030082c023000880804201d20c004c09c165300000c8038041dac00165651e8007a080a3e10011ec803c082523b000e8c804c080044f0168b4815e50c288037c080042d06cf308060081b6e9000150801a01c4a400460800fef0012f0838c03e60800700800a850684788032081aa730000a4800a3742200018080bc230001b080380800337018280805e3fe30400140ae5b400160b51d0000e05318c0022080006d08005ad0233d1005ac3147c000e08171e5002240800c0801039002888810e0b39240090067e7c019c0800185080024101098d0050080266f003fd4801e080038b0869988018277b38009605895400d008041f304a6f48006737610001e08030c70155dc80601a75f40068,
  0x80405d0005f48002080738d001148808803c9d8003c211830005008219f100019081a408d280b00002882d408029a10036c0801808025e11048b080e008000290d31b080100800e5d09b6708006088348b000084800811b864001cb602ec01b21f0678011e089fdbb00003c821608149b70007b0803203f65c000608000e306676080225afe7c006c791064000206d480004057f600000e0800ac11d8a24804e0802b4b0b5298801c121ad00002080bcb700a2bc802a3a50c80024080234500bc90811408002cf0cdfb88012647bcc001008023dd00150c8002080009d02da008016082650d00009c801e080052f005358801204824c00aa08387c70000a081ce032eb401f208003d700d6608058080032b08004c100c45100fe080098f865f9480fa081122500480080320801e71000c64821420742c001a08005ab00e9c0807603a01400740cbc9c00587198a400bc60c584001c,
  0x145abc009ad631a0003e088962100004c807c058b6c00f0153ce403bc063f0402d401aebc002a156cd8000c0366c000a82258d00036080bef900108c80c84256ec000608003a1b43688803a08004cfd9a49c807208003e57b0f3080121149b4016208018c11de3f880380800859008e5880040800a3d5633108038793c40000a080577700146480120806c910050b8801e0fd47c005c10430c0012080010d6a1950800c0802507009ad8800c080022302ec40804208645670000f4801608001b1080033d00fff1001434055801205066d8025008004eb080ef881b0022db800740800dfd00b140803c0b432800ae085b04300022c81c208011d10044a8803008003fb1f3358819e13d4140018080819b0174348090080017f00e1d4803414010c000e020408004620cbbc000608ba57d000060803c113f880096081102d0009b4801208247c10004c8801e,
  0x18e874014011154400fa080025900cae082e207f86c001a080247f00d2b88054080134900bc0080d80e4730005408007ed01f2588012b4d9e4007005f22c00561a5858000427549000a80801a4d0023a08168080e3d10004b080aa08017b307f724800c772ccc001c08001f3021ad480da0854bfb0001588010080188f0009a880380837e8015c999f10000450b9f8000c032b500006080570b0007bc80260800dc9001bc88004915930001a0807d09018c8c80f608001f70800607009c51066c084e38500005880160800c0b0074048032080003b0800151163b69004008175f90028988030081f787000af8800c08000e5036db08042080289702d834801e414ab0018e083eec300028c80a208636df000230805e080050b0090e480a810a91c00120800a81012de0800e25edfc00a0081215d00117c803838fcd4002a09e140006008047cb002e0080480612b0003c08084af000fc88012,
  0x186ee8000c3376200008080043f60ad90801c0806c650115f8809e0801bc502149c80640828c7900009c802a08001cf0de3008002127eac00960913027000010802408528c70000e8802e080163900381c80260270a0002ab66bfc001c0800137011f4c80200800c4100816480066dd87800940811e0004a2774a40030087dac002202e008006208003b300412c80a2080520900cca081020808ab5001a748052080026505083880500a6e88002e05e3bc021206033802ee080006502b2148310080031dbdd28480180806ca901cb3c802a08001c104d5f8800c0dadc0001202ab34002c967034001c025d3400660800b7b1bec40804252b87c00321fde48001c080093501a1608144184a2800780816eaf00019880380807bf100cd18802a08007db00aba480660223880030082069b000758800c0802e7f0328a0809408000c50800175027589003e86312c0034,
  0x46e33c001e05fe5000141aa968000c39a7500072080095f199e64802808026f500185480c20806b9f0092f88118080a39f004d28800c08482050003f0800608004b1003f0c804a080033509a2108018080254f0125808004081068d0037f880500392c8001cc7d760004e01a3ac016208002690800355017c4102c65a1174007e4deb98001804d218001c08008dd685290807a0805107005c7480a608f5f150000308230080179b04a3f08034080011500dbd88018080040f008dd8808608008db52b38c801e081533b0000d0807008049e7007350806201a69c0022cefb680008a7ab980004081ffc10001b0801e0800fa7001ca480540e63c4012e0d6e70005a417a6c00ee08002d7051f008104080276b007208819008121c10011b8815e04feec0072449ae800120540ec004608527cb000078805c080044f009d10800a089a55300009c852a043d98002e21f804002a,
  0x803dbb00c4dc8066c549e80042080014b08003fd010f7d000c0808b570011ec803a084743b00007880f2851cb4000a080276d01740080261feba4006408046c900774c80a8050e14003618933000b008058a3000650817e084074d0001a4800e080585b00ec08804c0295e00018080169307cb30805608025ab04ac2c81a408052ff02cb64846c08772b700006c8044080830b012d5480a0087d44d00003c804e0800ceb01e840803c0800e9500448880140806f790027a0800aab0ccc0050180bfc0042080a74d002d6880360bd784011a36b848004608015290062ac8156046e3000380305e00010080f51700018080060802a55008bec805cd5b23c003408000a3284c1c801208013d9054c30803211aba4002a08099c70010d880ea0873a2f00007c812c95f7ec02144de89c009629ba5800c20806305000cc483c098d6c400220802f750826b0801408002090b1068805212c564000c,
  0x8005770b5e30801e02afcc002c1d008c00529ac248006c4d2680007408002e70800427016dd900360825dcb0000f481da0801a2100e57880f00806b87003e48803a08625c100003c804e61ed08000c1842f0003c01a0b800123be4dc0006224748006c067bf00030080184d07cbf0842e0816dc01e40805171015864806008037f103843c80620811cb300012880720803d7b0023e480460825f070004c880484fd1a8001405be40002211463c00b6082190b0004108012ae82e400040f0dbc001a122d500034b96dd8002a43db44001224e190002ab001b400f00328a4004e080000d7b0c008050268220002202d204002609c2b00070086f403000030810a3b70a4020827d47c025204ed3801b8082950300005880061775b401303800003c03e7c8044080243d00109c807027204c0008,
  0x80144d30f12c83f202348000100800b8d00d62080123246cc0062080a4ed002918805a08001253541fc801e080a309000208805a0801933001e8c8022,
]

theorem S0 : RSFrame.seg 52999756000000 52999756997686 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010504510410554554455114545154514515114515514555555555504155155404115545115545555155515155154505555515555555555555514555554555555515545555555155554555555555555555555554555555555555555555555555555555555555555555555555555555555555555155555555554555155455555555555555555555555555555555555555555555515555555545515555155554555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555554555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999755991808 0x0 D0 7604 = true := by decide +kernel

theorem F : RSFrame.finOK 52999756000000 52999757000000 52999756997686 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010504510410554554455114545154514515114515514555555555504155155404115545115545555155515155154505555515555555555555514555554555555515545555555155554555555555555555555554555555555555555555555555555555555555555555555555555555555555555155555555554555155455555555555555555555555555555555555555555555515555555545515555155554555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555554555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999756 * 1000000 ≤ n → n < 52999757 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999756000000 52999755991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999756 <= b) (hhi : b < 52999757) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999756 52999757 RSData.cov b hb hlo hhi
