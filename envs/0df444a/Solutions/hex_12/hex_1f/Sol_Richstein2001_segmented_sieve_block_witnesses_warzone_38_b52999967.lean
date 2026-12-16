-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999967
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:20:55.943135+00:00
-- url     : https://prove2.me/submissions/c8535578-80f9-435d-9d0c-95839173cd86

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999967. Every even n in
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
  0x477890000a0800043080006b6960cd000e100600001e080023917bf5480040831e4100066c80201613cc00640804789003e94800e0803b7b0097d880120402dc004808f454900002c801e08381bb0000b88022237744002c1603c400a6080033d0053408054242ad80038406ec800060800de716294c801808058ff000284803633940001c00802e9d005280812c080398302041882d0025e1803369a3aac0008080149f004c04801c08049d3005c34800e0800a13082b088048080206505685880100227b8000e1459fc001c15d284002a5dbfa000140db7e80030080c8e3003ab8808a7d4e0c0102084a9b900044080040acfc800140800fad00d310808806c7800014064538002802c988007268090400509dd41c003c08019150f0a94804e07e8b000127dc95c00886f4efc006208198910004a8802a1100fc1556,
  0x834cc7000118800c0875dd50000b0803a3f7dac00020800b65001d48806c081e9ef00014081b0083d47100026081840804bb300598880e41803900042093499b00000c81700800d217df1dc81200812c77002d1480340282cc007e080094f014cb881bc10521000da0ef81c001e1a3420001602562c00740c501d9000004800a0262f8000208004cd015d24800c08002f51a41dc808850961c000e080a58b004930808e160d4c001a0827bbd0000a0801ca67178002008153550026488028152b38003e02e67c001e09e96000520802717007434807e08014bd005640809608009f5dc66bc81fe25d20804820803e4103658c81780800c4169d9bc800e8c8f8800d208029ab001124801e0802467001dc880105b52e800ae36099c0026bd2f20001008002ab739d4080500801607027fa0800a08038d70025ec807e053790004e02418c00420800a6300eaf08020,
  0x800cb5038c2881c4479e30007e080ef4d000cbc830c092a89b000014805412733c00cc08005c904ace4802206dc380006081972f00015c802c0804a57012344806c36e7dc001608006cd294510804ebf3d6c005c05869400883133d4006006c8c4003608000e904f4a0802a087c8f70000b48030c1d84401881b60d400ae08008cb00cc8080d608001cd08008f900a07500ba0adb200126075b7c00c006d68c0264080016108002dd01a97d003208015050054b88010bb5048001407e1a0000625e83c000a07e000006ea6a76400060800c83033e78821411667000020803b21026044802e080402b000c30804a08006cd62220480b80291b4006e3381d0024a080029507ce548032b8eb98000a0800685016f74801213ea80001a060a8400520801a690055c880960817cdd0006cc8002231ae8002e2261940056098394d0000108024,
  0x80002b08002650f9e1d000608162490006d8801408002c529c21080a010a7f0000e028cac002401a68c00100808b570082a4801408004fd0204d4804210000075747c08018081f5af000ef0803a921e34005608016d30199f0811408241e10008c88006080033d0106e480280800d695b1cc4800c080660100be74800208001fd080032b034331001c08017e903b0588030080010f03acc8847645f874015c080157f164b94801e08008f52f92e8800a0801471000d5c80020800059080007f1510c1001008016eb2054a080b6025f94001c0801ce110f95c82300750d400340d767c0026474b38009a0803fe9001f8c805008018710009d48064080178d0c4df4801edd2710000802f080003603e5b400043d5d2c0042030d380008080018d031c4880300829ffb000398801e080e22b0019b48034091770d000024804e08019b520f328806c08b200011408c2b7900001880320800373019a84809c0800449029324812058db0c0022,
  0x8df800004080b4dd0021a8806c080074528a820805408001a32feb488038080019908001d300d779001250d82400c001ab1c003a08006f754e1f0800208023a70123a48016081ca3b0000c0800c0802969001ea88068082b357000058806a07419c0092080d0330042e0800c080006108001255cd689007608002f942a554804e080002b293340808c06996805be0f9884002e08025310a48b080060801d69003ad4804830a3bc00080800c61469a7480220806e7500396082180835fe7000370807203187c0094080cd25000504803008087cb0003848008079184007208025d9001570803004c310000c0814425000448805208122470002348012bfbdd0003e08006f70d6c64800408089fb003ec4807e30885000240801c8d003d68801e117ccc002003e4ec003c08129e30008ec80e40b098c01180914b4500003c803c04430400a80800eed001a948128080011551d99c85ec0801edd05c9f480080804c0f001bac807c,
  0xaf910003ac00414000e0817bd90003808070225720003614ecec002a27eca0001208d667500006c800c2a6b4c00120800dab019f80801e0800f5b5ed3c48042340ec0001891d2b0004a080413f019544804808005fb0051748022080f73100193880022ded1c003a080733d000930803c6f63a804ee08001e7017b9c8034378b0400440df28c0036080017b080020900e501005a0800b93043ebc80060819c55000dc0801c080616f025a8880f608008e9227bd480720800a1f006b88807a0d3fcc0046080625f00a578803208f9aa500001480167b4428003244fa94008e18e8c8003608004d5046254800e082293d001160803a080457f00e754800e08b46cd0000708004080007f08004c102e09900560201a400180802fcf0066d480160801357134e808374080152500ba8880e202d38401e289c4d000fc026b2800060a544c00760a90200048080050b03a4d08008,
  0x4fb9c400463db198000e0802a8b001744807667cb3000322ef394000a0809ebd000198801e08000e5080057701c0ed00260f8b10003008001af0c3e50805a12187c0024080269f001a44805806e7cc001408008ad601ccc806405b16400bc08034d30009c4807201e5f80472080011558b0b48044233b9c003c089314007208052c701b65081080805d65000f8082200404400026024dc4004e080ae71002618803408000b304263080180800977012cc080240803853020508805a0e6ba4000ec0be88001e08cc08500001c80a00e7174003c080020900ab0c800e7437980016080059500693c806c0803653000c24804a080179504ea00801c076ea8011a080655f00051c805c08024af005f0c826808007bb04dd3c813a0800a61011458803008a30ab00009880f012a9b8011408029d7001e70806a08000fb010c4481160800c2f0c949081ce080a6e7009f148028080088304b7d4801a,
  0x808af1001a38801e5a4aa400a6080015d014640802c080246b040388801e080a35500055c802865081400d208078070034988044080051b19e4f0803c085f8801ec080b5bb0005208508081a8d9000090807a0c2130d0000048046080b7050068d080684a99000022081426300032480421323a8006e08002e71cb94c806423bd04002491c0140026080156710fa00808408001f30a84e8803602e4240022080247d02536880660394ec006c08015b5001bcc8032025f4000127fd974001e0853099000320801c082727500022880900800943033528801e7c5c6c000c080374902886c805a080135d17da8080080ece90001e86a6440010066edc0108080062f00dfa4816adcdfb000d6036294011a667fb003c213330400a60800b03112c8080c008000111d4c00805c0f55e8002e08184a900159c802a080040f013d5880260800059080006711f91500543670ac0030,
  0x807b19002eb48286080c3d30004b080d201f554000ea51cf00036021ae4000609b69800360824019000a34806402997c0054025d94000808001b7080052f013dbd0072080038f0274b8803a08011ef00476480800803217002e0480280804ce700d494808622721800220e844c000c0809881010c5c805c0800a6126ea2c801608548d1000048809233b65c002a4541800048082326d0004308058736ec000800800481028dc08142317b8c039e08006a31e9280802a08002cf01502c800c022fb401860a23a89000008828808047ed000f28800a0801d5d1b4f2c803c08002d7032064801408072fd0106948082126240000e0539cc00580800af32a884480660a4208001eca7ff400680824ec5000a24800a07e9d80042080175d0deffc80920801073031f608016083555b0002ac802492f73c000601a0a0003208038990692ec801808007550031fc802a08000c157f5088018,
  0x80020911ef98806606b07c011c20a664001e4e552800160806bbd003ffc80141e418c001c08953e1000114800c048e04000e4e4c58001c5b5cf000260800089080008b32f385005e0803bb704ba38801e08012292268b480060767a00054084acd50002e880360809d2700144c807402527c006a080005306b0d080300800b3f012450804222c62c00900fe8d4015008047b100768c844c080060d004a4480ae0802be70045f8805e3d99d400200297c4000a08014a1010698809e072ddc000602a860000408ece49000018800c734640001a0806db700323c806408002235599d48050283c3c00480801d35000df48012080074f305890802a0802f05000e2c804e08007eb091a00808e20a8340024108ef4018c0801f51070c2c808c0c2309b000004804210bb9800663590b4001608001f3015c9080080800a7f0075e08136080205f004f14815c086f6af00003c81d0,
  0x8016eb003a908042b589dc009c4e4f2401200752d400102a06e400385dbfd4000a4d5290002c0690b801f6225f24019e0800241302c708038bc67400052048cfc01e608003fb00579081c404dc38000c08247f90007708010100006d282570800e076924000a0800a210256e08002030e24001c08019b101aa3c8102b46720003e4bc80c0006020d0800540813b610038f08156c4303400f60827f250000c8800a0827b110004ec8036046a58010e01ac7c001a08000a7021b38803a47369400ce082bb070009b8814a0a285401f80801b470397fc8004080366b010e84803c03576c005a080003d08001335bc8c1000605ff94000e0800d8700c028809408026ad00f0f080320800b5d2f114c803a32bf08001a08018d100667c824008002e30d927482be2341a8000c4218700028080220300888080122ad50c005a,
  0x2961c000865a9a4001047b82400080a3a14001c08006850a628480b60efe60003c1db9480024080040f07f2a0800c08006a35e440880280b85d800442b1810007e08956c50000a4801207d8f000240238a800162b62cc002c0800b9b0027ac8024080013920678c801e022d8000780813d000541971c800b808002dd007ed880020853bcd00008c80a8604f6c0034413e4400860ab2f000363ba7dc0028110fac00c2080a693008510804e05198c01060800ce505d73886480800011d472b880021c4834001c2916fc00025a888800780298e8000608046090020d48006071950003c0801ae3014008800a26ed1c0014075644000a30a938002c263a70007205d934002a081e4750000b88028080543b0005e88036cf648c005408021fb011c1c801a08025f906b2008018,
  0x8006550c5054801c080470501002c80b60800493103e28806c27cf4000f40c4ae804b0080037100c43880e4072f900002a1ee44008808003c7007ddc808608fc72d000010808208018d700101480620800119158a0880120801afb00d87c801e0800cf714228880361e1574007e08000530cf80080460802a2f0006cc80142275f400a20802c87003998800a0f9a44002a4f1160003c08002cf0057788006080074f00218480c608001e71ed5308006020bbc00240b8524001e0800061080007106f901003c0e5c68003ed441ac001e080024108a73080120801e2b000e9c8048059854007808017a50b128c808a88e398001e08003a10089bc800c08027d1003e848094051cfc0086080230300097080220dabbc000c0459840008082ae2100029c8078024eec02aa08000e5080024b04aa6105ca040194002408006f15c190c80240800fbb05ecec803c08005d18f5ca480325b2560002e,
  0x80b9890014b080de02194402ec0a2bc40194032ddc0058b076240008084703500003480060afde390000088078080cf800d003bef80078038bc8000c36a9500026080055700934c80a2080d4890004c080420800dcd00baf480647987a4003008485f5000264800608bb69f00001880600800de50aad4880b62789e400ee01d880001208431b700033c806008b806d0000848018251e14003e08067c1000b9080300824b1d00017082b808006ad00aa2081fc0800133887aa88030049278001208014e30f7adc803208010b10032c0809aab816c001e0d3a70002408018070012788068037048001e02837c00100cdb2400ba080279d000a6880140804d290146c0814a0bab48d00000480d6080001f08002693697810060080016108002f905acc10068080116f005210801e0801319001904805e080fa9d000378808c0369e0006a08017e1000bac800603ae00003208027550466dc8030,
  0x396a400300da8fc000606a4c0003652ec6400642a2ae4000202d368002208018670110c480540cb58c0012aa73780002080030108005d5005fe5005a0800641004040803a08001b7104eec801401b0bc00480d630c003a0800aab040560800204e904001e022be000241d93980034072ab000020800c770043ac810e1e7e70001c33fa6800540897e4d000090806220f6b4001608026830015c080083c275000966e01c40088047a3c01380800175c1de8c806c0801583001fbc81e6080025719446081c8080040901833080140804459009718802201f80c000e08044fb008a888024098680001290791c0024c4c9040006b0dce8000a1d1ccc00064aa7680080082a64f000508811408000b528db40818408e294f000018800808417cd00011880762176d4001479e2ec00be020e080014,
  0x8020fb0119b08052080018d023ebc802c08b2ded000044808808000f1028ca4803c242cf400143f2a0400ba081244b0002308028080002f08000497f602100a8080564b000570801a080061f0bc33c805e080238f001e608018080ba5500045080440256480034b08500002408788d1000048801808006650261a8804219155c007e02d8b80090081b1c30005e8803e03e86400e8b0a5dc02fa0801bd900934882c408013070bf760800608027b30f033c800c0800340050043d8c006441fc94004a080014b010c00808ad55dd4001c0cf9cc001807d484006e084d5b50000b880120bb603b0000048060088078f0001348018a3a11c001e090dd800fc0808bd900dfa0804e0800f7f02095c80420864c870000408016080881b00030c80966f3948012208ef851000064801201d080007c282bb800440800083b2c000818405c0e803f8080609d01afd882d4327a20001a,
  0x962a8005a1e274c001808016e1000b44804208007cd004ab080300800841005350807e080014b12310c801808005171fa4f480d60802fc300076880380805e0d00e3d8807c3a34d0003858ac20020ad49504054a02b6f8007e08031990053ac801e1f0e0000480ea7b0001e0296dc00240800fd91b978c8020038e3c00360800eb910c54080100853e0005001fb80000a080dbaf00210c800e0d40900094080649f00e028801a0804f85000df4809a01fec0000208003df09f0dc806c06aa5c001e14feb8000c080011508003470251b100100801d1b001d1080a4138bc800d217c13401ea080610f00033080aa1ce2bc0576081c19b0017b0801e080003b08003b3126d3d0042ce7410004c08000e901f0f88042080074b06fb94803ecbe3a8001608012af238e0c801a080006d08002a502c859000a0800359087c6c802a080055700eeb08096080059900eafc809e1ce4b8000c,
  0x5ebbc005e0801d23021ba080b00a394000460837cbb000114819a08008a53fdf00820e0800d550040bc8014080044f004234806403c954004a08011f511c4e080825fd0b4008c08004254f8d1c80340c9aa400020806ef90019e88034be17900060080095903b01080b64fe38c01c80ccfc31000004806a5a53a0004208003352e098c80a2082b3930003788038080841100ae0880240800d0127b2a080725f218c000a07a178004abb7774003c10a7ec001e06b020004e0fc01c003a080009d57267080fc080e48f0017e881a408000b501563080180839a87000060802c080113902786880541a7fe0005a080074b06e1bc808208006f10037f880740e2300005e0373740102080077901734080205800002cfaafcc00c08001b70124888024080109301f9a0805214cba4003c0ef2ec00920808209001be0802e0800e8700c08480124842600042080022d01545c8002,
  0x1e30400344f7ed4000e0807dad01312080460813c1500216c8054080146f08a5f480329ab6880058080078d92c598803e37b88400b208004eb165af8800208003f5008954802801f224001e08000e305f298809208b4281000034800a2dd650003c0581b8005c080003d076840800c04e038002a0801e89000aac8058080220302b3ec82b4081d6b7000634807e080fd510017c08022164f1c006008004070050dc806e08015910317e0802a0800ed100927480123e8528000a0800329019884806c08002e30484ec81140802b4b020e44804408006d90021f482ec0807d53000564803e08042910036f880461df274005c0801d5d06efcc803c45f1e400d60414f0000608170ab0000e48096080028708002f500f3d900320800f316210f4801e054158013e084ae0f00020c8102080e63f0001b8817408002ab381610802e083bab300008480180c7dac00120806fcd008ca0802c083d7e700006880180800373013b38801e,
  0x800a9902b66080ac026fb800500d503800060311e400406222840008080d95700490c8040088d9290000fc80300805e310004d4804e08079b1003b10801808008c3283ce0805a080078b02c1548042135a38002a08013ed186c3c800836770c007c08007270076bc8018033dd40036080022311a8d0809c08021af001c3880660761c400a4586c940088040a4c052a63a540024608001af01562c803008065530027dc802e11d6a8000c0b32e0000eb6168c001c0800fd300e5a4801403544c003a084b87b0000f0806804e6e00006ab011c00160804ed1000468804208004cd02fa3c80062c5fc8004e1b59dc007a08036af013a7880221eb66400c208008ef00f88080100802ce1026b20802011e5e0007608010bb008814800c03f4bc01040337fc00340804fa500e01c835a08016e107b9a8823c02e4800024b6e61800ea,
  0x80051102681480ea08000a708003290169f903547a3af00018080017507a040800e55b224000c081b5690000dc809a4618c800680806ffd0011d8800607f8ac000a09c1b0900001880726c6f0c001ec75978001a4ea9cc0012080025900adf0800a3c996c003806a8d4001e0802d65000b508040084f72d00033080da08025730c538c81a2082021b0000d8800e080cf9d00019c85b0ddf13c002a080159b2050f8806e0802351000dac8012080545302592880185d5b180034080358d037bf0802c01e1580072080628d000b0c801c08207d1000b7c800c0801b2f00cccc8020032144002802d2dc002c23177c003c080766f01964c80280800be9125ae48092080156b00d4b082fe080775f0061bc80da081186d0047c0801808094130001f0801c0233e8001e0800a9f00a35c800c0801669002694809272f5e0002e080017b0185ac800e08000e3a17c68803408001074b0780800c0802ec30512b88044,
  0x801a51001314800e0809a61000ce08024084a99b000068803c08001cd10fa60809a40758c000e3d877000d008011450b0c708066025c5c00f008049550034a480960802fa50029e8803812b8e8001e96a9fc000c08056f300bd4c800c080006111ddf4800c1c72dc007c11607c0038029d64009c04a81c00220804c1b0003008120181d40018808001e70509908036080efad002644806a080040fbfa4b080260803a790007fc80a80800c3100143c8102080076d0071b080cc08000c5506eb880ac0cc36000422330ac009e0800269007ba0802a0800cb55bdaec8046035ac00080065e4000706d32600066030c2400660800139012d38804408005a7019c408010080588d0031e0802c0242780010080131900109880de08007c9003f848086033260039605a34c000602f408004c0805aa90010b0801a0806601001e14807608034010027908014080181d003ed8802e,
  0x800347005ba4802608030ef0008f8805408019490491e0803008000430cddc080585e01d0003e08001cf04fa9c8190080cd3100558c8320080489b04504c80b408395cf00015480180800b1b22c4bc80b208289ff0000d8802a089afc009008004eb3404ac80361684980030080144d1aa018801e0804031010554807808007f7008a0c80120916915000018807a1258cc0012083308f00029080062b7b0c003c0801cc900111480ba08ee6800040daf10004a2bb4240016080005908000890b8831003c080016f0800185079e7900ea08097c0014b372e400f4080bdbb000c548006080003d0800119060a99009c08004c1040bf0800c092b380042080135d096ef48072080017500abf0800609fe940006129ee8001457fa70001c0800511012978808a081040900030c8080083a8bf00004c804868117c036a425dc00108a9e33001ecbf8a88002c2556800030083456d000220804220b8c40010,
  0x1f086c00260206f8001208004e10c41e4801203aa00000a3bd78c008c06a9fc00c408004ff290dfc805a08027e302d0a8807e45e82c0032ce3b78039c0818bd5002200818c181e3800460821adb0001a4801408231cd00049c80c00f17a4022224d9f0007e3f02d4003a038d0000060800e35008d3c80322abbd000340800e3b02f5f8805408001df071880801804f23000480f99c000cc2ab2f80006bb0d64000e02c900001205d844000a0800ffb0012d8804e080268f05fe74803008020c516a07c80208af6ec008208003b3007d2884c8042f48001202622c00021bc710001e02d28c001c0800dcd0065c480200804f2501a2e480e40803e09001b0480ca020c400120b96e80007e080a2890008dc806892734c0006979ee8001e082467f0000c480660829299000820800c01bc68003a,
  0x80071f7b7338802a17e134002c080163d01cbdc802411d6f4008a08023450916d080e8080008b182400804a08000e50343248130933d7400ce8617f0004e0800c91097354808e091841100004880383f44680030080108500240880c00800e5d08a4a8808408b8e001862fcb840274151b0c00320800fa301a8d8805408007510221e0804c08003f50136c88072080020b0155ac801a115b70004008080a50003308024067bd8000e08003cb00945480280803bd7059e44806c08002ef0136d4801e3335e8015e5c992c01c03c1b6c008c0804a81007c24805e052b18004a0800f0700b5e4809a0800fe919daf082f4112068000e085754003c0801a230157e4805201ddf000380800af3526c0080160800139099ccc800608174bb0004088024080091d007c80807e17e0bc008408003d708005f300816d00560816b490000d0800c02fa08001e08000a308000e507e89d00c607def0002e,
  0x835f9b0001c4802e0820381000078808408029690d7100802a0bb32c00120b1078003888b9280018386f9800940808bd500294080481825b00098021500049c089b4130000a880960800283034c2c800e0801ef7003880802202d35400781a396400fc0932f1100000c8030080044900914481d62cb59800420667e40022201780001a20fe1c002e0801475008f10800e090ebdd00001c800a0802527075b4080681cd5d0000c09320d70000388060092fce90000288030124a38001009d7e8001a04decc0046080012505647880447372d0004008002cf01c170804208001cd021c0c819a424798006408001dfa2453085881038c0000e04a7dc0004081942f000b34805cbb80440022080363b007c20800c095bc8001e08004eb03375c805c081fcd300045480123ecdd00016020de400022e6f40003008037f700f9a080c4,
  0x80c9eb00273480160d1010005408bc3c5000018803c0800a8500c9f080960209c40008042344005838ba9400aa35a9d000220800515817d1c80240a10f4001e08078ad000348803638df8402840800a1f14bcb48282080089f8d3bf08102080033d00fc5c810808015cd05cda481b60840a5300005080700802383027270800808000b3080017b05eba1007c032c88003c032c70000608077c50003fc804e08002390240d8808408000a74e96c08012080086903ac2c800e03a580002e0800337033a8c801a1e98f000a008003350d5270806263f4b40028081a9d5000f24801e08ca727000060800c0806a07000a688012d89b64003e3bbbc800c6982f0c013839e0fc00a008135070001ec82e208000e93868f880980803e7700717881ea0803c890006848092080107913da80812a0400bc00b6080b40b002bc0803c08e416d000028801e036164002a07bb980006080164f0e09548024,
  0xa564403b80800821086574812212f2f002260800c11038f04803c12e634000208092c5000418803c055010003444a01800180815edd002118805c080025908480080540de9f8000a0800907005afc8012080812f000a208078080007f98bcb0803e0e9cd40028085b61300009c804e08009eb0114a880020800cb505ffbc807e07749800182fc348004017953800680478a8014801d808026a0772740006173aa80008081eee30009f8804c0801e490b8f50804a085373500016c8006080012509dbb0802a0801d41002f4480520801b37001728800204684400300ac1440024049bac006008633c001801dbac00a061178403ae08013c302ca60800e0800e1d0041fc805e776e68006e100003508000a70e6d2d00f40389ac0188080cdf100091c80060c14f8002a02f644002a0819c1f000100802408002ef023ac8804008003ad1f9248800e,
  0x800407038ba0800c876478003a973d64004208001f30139b080140804609000c2880420f37b4000c0807ead0001dc80a80806fe3006cd48022080307102c4788092080653f000d3480580802fdd009fe48050080089f0286e480641850340002b46fb800280203280126080016105999480a80800053059a3c81c201d7a8001a080130d167d2c807e08002bd005a5880040eac30001e0a073400fc1c1c04005c088b0e500001c82b20837bcb00040080280f83d000480aa160003609bd24011a11b98000c201b5fc0114083898d00017c807808042c50006f4814208a12000121bcbdc003e080402500fec0808a040d6c0090080017f08002e701b0ed001008021af011d3c80de080b165001230802654851c00120801ebb00b5c080342597e8001ed16c1c000e044c80002808002f9982c50806816d920002e0800b2d00401480a80bd9240038,
  0x804f6d0003a4800a08002650258a8800e080b8cd000fbc80246aa5b40006188d8800420803941000794807c4faa84003c82f82400300ab164500000c8038080122b0040e4802208002810b8980802008003a10154c08040044f40000208009712cc55480720803f790003b880b4081eb29001250800401a5c800562810bc004cd78aac0018080184d002e1480d20800c8300e0d0836051d6b0006002289000a80801849005e80810208001bb315b64808408002930800295006ccd01d4089c9d300003c806e6498d000b403d97800300800e8f000f9880180545f8002e5896a40032278a38001e080402101c1bc807208021e90f0ef8801c080006d08004bd025da100020727ac00e408057e5009b3c809a0800c890034e080500809cf10065c0803656ae6c004208003b9065410801e04a2b4009c4415ec011a18c4b801840800853085020806608005fb012eac80142168d40006,
  0x8000950697908024083097f000338802408000472004208076021564004e080191b097248802a21192c0048946fbc001208002570800449018e1100141f13f8001608013ff00315c801408010215e2fec809c062ad400040800151080024103b55d00061d7c4800680b7ec80010080595d000708802a0802ba30005f4802408001191f6344802c01b67c002a05eb1000220800377030edc807808000670f612c8132656c5800ec080004308003e5036ce106840840571000068801698bb9c003c6eb7ac000804a4f400240800755004bd4801c287acc00080802f450051048052140850004e0801cb70710348090080077903dd3480560f99e80018055d18005e02c61c0018080229107421480260800bc309a42080520c582c002a080052f52bdc88006080003b0ecd9c80682153bc002eab0450008a080228700b0dc868008a0273000044813c4b02640060240714002c,
  0x802903005d248038080cca30001f4800a7b5ac000180800fbb00e430807e0878d6f00003c804e0838ef1000378800e025054004203deb8016e0847525000044813208001af00f1b8803c084d89700032080340802149017d4880380800d2b14162880c4080246700444080360b9bbc0048080010d01af7c803c080049d01f824802c080033da2020c80220a7af0000614442c0036035dd8007208002393d1dcc801e08011ef017628800c0800ac100cd80802c0614780066d5dcfc00763c5d90005c3ab088001608024f5114c54801e27b07001383a3f20004a0800607009824800a089c4e5000048805a08000590c1e0c8036096fa800840800d79024b7081400868801000110801c081ae51000858808a0609b4000c358d640006080263b000ae080140806b2d00c628801e0807019000d3c800a03a998003c0800161ae8eb08096080078ba4fb5c805008009e30025dc827608278b10002188324,
  0x1c9a80018087ac3f000068803c08009350659b0819e080326b0023e481a424f184047a72c698000ada69940036d42188002c080089b004b20805808007f700b6d08048080510b005d608008a327d0002208005e701c4348026741680003a03d89c000e0803ebd001550803a118d940008080d03d006d24805295cd7800a80802395018df8801e08008bf113fdc800e08057ef031fa0803a0802c810115ec802a0813db30011b8801e0801c2d00243c801a188dc80028476328000cb09b80002a4dde340030080658f000774806001a1b4005a04f458001808002e32473f8800c0800ec301a2b080e00800293080038f015a11001808246f70001a08118080065b0054908020080115f05f9f08108040de004f808007139dfd5080c61aa164009a0800c070117f080241948c8000c08000290964b0801e08054f7000564807a080a74d000260800a0802e1902dccc802008012b3003bb48064,
  0x81304b00045880b44ea0100048aa14a0004e080894d0002b4802402219c0036665e300064081c579000b88804208007bb01c284805006991c006a2dd2f0000208194e30006ec8024080086914ed84809c0800c0b002efc802401b6ac00220800761057fc0804e080594b000c8480305835cc004408012d101ca9cc048457fcc006408000df372a4480b608009a354854880240e0710000c0800115080059902cee901201496a8037c080028d0634208230085700001c0a73880014081a50f000220803c08206fb00009880d6397eb4004404469c003a080031345d980801803ecd0005a027384008a08000b3080022d043789001408010850829608012144dac004214d968001c68c5800008080003508003cb08737100040a8f78003008000611c50a88006082255f0000cc80aa03cfe8004c08874f900009080ce0800fc00760b7be8007801b4980020,
  0x2047200002080274d0428bc80060800107b707308052080f079000a8c806c056ab4003c24ef1c00c8160a5400520800175572628830e0821eab0000a481744dfd7c045005485c0024081f83b0014ec800408001370f261c80060869c6d0000d88006080420700cfe4800e121000002860687000060880a4001e080187d0161e8805c052ff00030080121d03dbd080940800cb31708c880021e887c003ab2d3d00098080169303c280801c08001fd007d5880023c8f0c0078083108b00006480700804613018924805aceab40006205f62c001c040e540048080f5fb00407480323b9cf00076072b4c00423e946000441138d80046083cc4010257334800480955a4700001881680826b2b0002b882647192e0037e080012509b40c804a0800c95004750801cb039e8004a11eccc00100800b6f00a104800c08148a3000ffc801a,
  0x8276b50000f0803232362400162b7220000c080015112df088032080689900379c804c084926100021c80b6726a60005804fa100078080446f020940805c84444800a60806b7500dca4836603ad70021c08000b5058c68812808008ad02c1e8803a0aca4c01c2042570007e0800c2500e994803210ce70001608006490068c48068142b4c00727589f000487a936000160a92fc00320949e6300001080060803cc7029a5c80040800c91767ed480024a1ae8009c12c140000a17523c000c13605c004852734c006208258f10001c0802a088544009609c8c0001881be300108026500009c08102130007e883700800b0300ae4881bc08000c7b50c50806c0802ea300e538800211b72400d8061f5400068a0da8001e08005ab0527b4801c0801145003bac809e0804bad00ce6880120283f4004c080152907f98c8006,
  0x80721700166880ae0801933061824801e080098f00a560801a08647a50000948054080166f002f3c8094080f02f003c3c801229b068002001a2e8003602427400600cf224009a1f85580054080410901cd7082b80d8f00038c16472802563d638c002605e430001643dba4000c0b9994001243b408001808035090057d8802c01ba0000223889a4001e080d91b0076808008454930003c01be180048a781f8000c02ecf0004c0e62f8000e080021d3419d480600cafe400a808019db001634807e080013d080015b017c31009a08000a34cf05c807408041e7000afc81c07fb47400d2085a265000090807e08012cd3c68ac836c082367d00009c80740811135001fcc801202af100090080076124b4b0803c08000b508000bf249479006c08081af006e0080828e5b3401342000007aed664c004081864000203a0580018080079d056de88034,
  0x26ed70009210069402280808491002b0482e008000e5080031d0164c500920803e6302a60880b40801edd0396d08004080788500193880181fbd68000c08001010150008012195054004429543c0066d44ad801ce58ebbc002808c05bf00009c80300856140042019e48002008064db000b18805e0813d33000264809608005cb0126f08054088beb50000488018080eedf003a088038132e38000c08010bb1dbe108070093597d00003080c80809b2700284081e00f20000408305870001c080059986ddf88044055eb000520c9b4c001e0800e9b0071108048080529d01e840801231989c000cde102c003c12612c003c0f7a3400ae0800869006df8800c040ce0002a080033b080058f0086dd000c0e1d740012080a24d0007b0800c080336b01eb88800e02363c002808005811ab584801a19cc5800a80224f80066080023b011074801c080bbf7001d348006,
  0x80032b12fe8080ae080151f25d4f4819804f34c00583a4db400501fbd64000408010fd000f54800602157000480800a7b874200804208043cf0480b480e008000830be82c810c080bb3d000474802a0800cc7043ef0800802fbc000160800fa1004a34801e0801b911fdd18800c0800af32274c0804232922c01220800241c5c8588048080f21d000d18808408002e300f2208630080e621001000802402a658001c0803c97022c80803003cd20005a080002508002f50662c5000208003fb3c38d8803013cf180028080139112cac88078070d2800bc080006b08002dd031b71007c0862b63000048800c0800bc3029ac080300856ab500006080240800b292941088006347b440008080fb1b0020b48088082162f0004bc81760d0b80002858905000300800277011850807a32be34000c080448f004c0c805408037df019afc81c80801565000ea480040805f2700347480480bedac001e10000a724baa8803c08000e35a65408018,
  0x801d2301d40c81fe0800269a98d508008160100004008081bb0004808014080a1c3000da8800647b7fc0016080fdeb001860802c08010a31b11f8802436cb800030088cb7b0000208066080280d0602848018080038b0e5c3c805a242a10004647aa8c026a08049df0014d081dc26a15800dc5c1ea001ee081cb430003a480d0080061f60e8d481921a9400000208205ed000bfc8012c47708006a0802a130006e480387e886400280800463033474801a0c931000040800241933fa880060f7c74003e06f280002e089051b00009c80385fe2bc004008026590e1ad4800208009eb0016d080400800d0100c750801a4a3fe4000c03b8b4000a0814cc900027080d408013ff03d898803c0add500088080006108000c13b3761031a72c9ec01840803d9700588c8006080011b0799f880060800e1d0073a48042125778002c08010910eda10805408053db002cc880eac5ebac017a,
  0x8008f901aac0812c8d73f800080806e7b0013b8803c0801633111620800c0801acf026b18801c6c1e90008049bbf0003a0800101c22d94823c03de6400480a489c008e3cbd1800260805219000c5c800c215cec001c0800f674e7a4c803c08001bb92f154801e08093010002b880028090b40012029f00004802c57000ee795e1c028a0800dd5022e8080a80802605001db080700801aa70039908060080018d035310803c06fbb8003e0800265012fac8084080b807004a5480be0808461000228804e06cf0c023a080183b0ac1e8808c08a8b5d000050801e0d21cc0018032f9c0028024b4c00740801459000c1c800c080bd61002974800c082cce3000904805a063b9800460801a1716901485ee2202000012080d979001be4800c0a4b5c003e0216b800360cb1baf000004802808035b70110ac800e080042d0070708042080100f001f84803c080c7c10007548034,
  0x801459063030802001a0b0002408001510800557014c090022080006d066f248026360ec800580802ab90ab798802608065e300028480220804423035358808a0803c0d00369c803608001a5009ac8806e080022d009b6c8042587f78006c08014e70027e084e40304080120044418001808d58b100001880960806a8700159c800255263800280802d43021fa88080073e58000c37fb500006106d8c00340800fa7005b8c801a090252d00005880a0110a48005c08e7115000050805408002091844c8802e101814002608013f303e86080241dfcd800c46524d00090c6e7f0011c668108000678f3a400d20704480036087fce5000034804c03273c0518081454500014c802a08002f90cff808028080a80b001770805408030850093d88006a71f84002c289d2c0028d5c15c007e080e351000258800e08004272a13e4804011f5d4001808000c5080025f05f3650066,
  0x7e7ee40036080068500c78080c8081410700059080221eb184000205a6680064539ee00062084364b0000c4804208006410997a880220802849000a74822a7b9a0004fe0e6adc0046080003b2a91088090080762d001758803008023ad047f8880d2583d7c009c84237c001401d444000a08009eb9592e0800c2bf54800080818a49001028800617542c00a801b69400063cdf100084080234500183880460800d01002ae48026ddc9b0000c01e1b8000a08001a308001d3009f250084080da2900420c803008006a3c94f1480440800871032c2c80340803a3100d94480b47d5b54005a0570300020080ae8b0019d08030057850010e08055d902272c817267b330020605f98c015a1b627000e6080bbc90002cc832e12bb980020c9df8800041e0600003001b060000c0810ec100103880140c8ba0002e080496d0004ec802a,
  0x815e210025c48018080157d017c54808a0807a69000640801608006fd01bad480060800955063738804808000b510df88804e083f2150000548006084560d0000908012087c4d1000024803e030ad0013c0800d0f030f48803c759cc0006c08004e19c2748802409b6a0004e0808d010001bc80e68eb8c8036c08c29810000208028080a86d009270801e08038e30022bc80200779fc004608010a50ce92880323c93440058baee14001a133dc0012c02a30800400807163000318804808005652d7d2880260248e40294171c7400de0807dcb001a18803c0ad390003a05cc3400360743d0001e080048b01d004801e08044bd004458801e0800ffb011f34803008001851b10d480020841580082531084026a0801f0f01bc60811602962c002ad1cea0002808001e70fda70804448aa48000408008295d180080260809d5b0003d48004080045d0800481003ef500060736e0005a,
  0x3a37000423e987c007208009070061b880223676d400b012fd3c022808275c5000ab48172365970018e58a18c00ea080022300e80081c0798d80001e02a594002c080078d0d81cc806a080031d81bb68808c080285b013600802211ce8c01da080004f02e63880060808ad7005d6c804e0801aff0012608014080421f00f358804c08314bf0001208002080033b015c5c805e4ff020001404304800583de858001a0683ec000607ee08005408001d304b220804608084ef00321c81a00805aef00089c834206a49001360ab6fc000e08068d1000698805808002771fe8e88030081fdd10002288014275cb000162ced04003008001bb080039703e425000e112dc80088c83c5800d40844a4700005080360ac7a401da08011591261d0801619977c009608000433e6fe8800c0800ce5001ce0808a8a7adc000e0fa030002e02f3640008,
  0x800d790ad5ac802a09b470000a0815335000e048102080033b21685880362e19c400780827cb50002dc80560da4d0001e0dcb2c002808010250dec248044081742900010c804208440350004a8803c080346d0036a08058081772b0001508042102b7c00067dc9a0004e08021130014f48050127d2c0042a0e460006a08012b5092ed48062080417b00a5f880c60802659020b8480e8d857b400a208036e30004988126080006d080010f046c5d034e0816bb9000300801a08002ef1f5e3c80300802c3900335c807e0805a29026710804c08001190196688282020dfc001a08004fd006460803602e1d4001c0812a73002724802a0803edb001878803e0373b4001e082b53b000110804c080156b129468802005c228000a0807b01000e948026080da5f003fe88028080003d0800185246469014401bea0004e06872400660803b2d00055880060840ec1000564802a0855ca90001988050049df8000c08001752c51208018,
  0x75c480024080125300d980803608072fd0029dc804208004c705ca308084280f980012083cc0700003c80780abb1c00122a01500006080502900870c8036091066f000018802a05571c000c080004f08004070b89ed0038054b5400a6080070901497080a80800a970046e08074a14d18001e080138b01b4648556031770008a0801231034284802a894ee8001a04ad44004e039838002804048800240804b07004140802604adf4000c0c9033900000480060800c25054010805803b8e0001e028ddc003c08001a500d86c803c083555d0000cc807a3d6580007808193e1000230801808004d500b62080587cd8b00042118764002a9df1e80012080018d08001df00ae3d006e618e68009a0801df500ae54831208001b700b280800e080089f1b8dec82f402c9e4007008653710001a480201a202400300819f4f000794809a01dc58003c080e8e5001e308056,
  0x1e21c004a06356800ea080116309b78c806a181da00060421da00026080bdef00052480d8193054007c08130b700057c80d808005f302da44804e0cfba0008c0800347032e48806c064c30003c0806917017f98807c088348f0000c0846a0807db700aff4807c080170f00192c800e080008908001010222e9006655b334003a0d852800200801f01003b6880ea091b74001808002a11fbd348030128aa4005e0813e1f001848801802173800420800eb9023394801407f15400120e47a8008e08039b300678c80540803c5301a54480182ece24007a0bd350005e7297bc01c40839c1d0001cc82108b562c030630ad600024080ba55003b088010080a5770003188008080b53f0003b88066080139d0285bc801c81284400a20d0ce00008081e5b70000b0801c25fff800142d6310002209691e300000c80320dae7800580803af30531488048,
  0x80e801004a148076080909d006a8080244d8ea8000608024f7008b5c8038114b440012081b433000d8880182d57c800b4080655f00070082640805cd1000ba8811808022ed1039c88024080076d37dac0800e6c35d40036080afbb0038f881301c98d8008008009a9030548801808001cf080029501ef69009c0800209080033b00d1b101600801c3309315080d44b42f8009a08019a9005d6c800e0a263800700802b27002bc8807e0801d09000a14801e08109330001e08098080cc9b006cd08034107238004a026614006008024a1001cc4803a08306e90000c080020810e8b0050bc800696b3b0001c2db3e8002a02e64400960800133195438807a3f7a440382080aac9000780800c09b2f6900001880660801b3105214c80600816ebf001644802c0383cc006c08004450dc00c80827cda18006e0800cb90026cc801c034e54006e082457d00066880d025c9c8007a01a98c001e31e9f80046,
  0x3b98400b20800e8700199881b042a608004a03cdf40018082aaaf0002cc809004034c00280af32c008c5beb44006402e4ac00080e5f9c00120be4900006028e8c000609f5d8000c0dd1e00082082cf5d0000fc80aa0800a3d028598803c081479100061081d40800b03b1b098807216ab54026a6e10700060d1b8b000222ff7b4000608002418f5ce0802a0c65ac00ae08005090800649003691007e0800101125124800c08080ad00a20c803c7ac5d40012080015b080023b0b8381004808005290037b080740810e4900012880e80d612800dab42e3c00e23ebec0002408018c11208b8803e08009c703eefc80fa080440900694880080800a8100e3a8802203138c006e08008330107c8803608002c501f03c800c06151c001644fcb8007408001f7030a4080d6080006708002591f247502b8080385300513c807a08123fb00091080dc080160701a9288086,
  0x8033fd00365c808808005d50030548020080095f0d1c2c805809d14c002a073578006e08218390011e4803608000ef0599b080c47b43c8001208005f3098bbc800e08008db0a6cd88034080067f3402008116823e64015c0a498402dc080026b17eff481380800e9b01d44c8022080035900a290807279c914001e080000d309690c04808000ad025b00801e0801139352c8c801e0826f80024cc5c4000c20803aeb0705ac80900e19ac007e08003c70066e0800a08006f108008e9002c35000613c6800030080332500552080064446b4001e0e7ac8001e5f8a040044080025100a2ac803a08b56000444e26f8000a5270ac002a0801fd30013b0806808000c1080017b046361004c080202905f2f883960800cb301dd2480682112740048026f5400e2a0d688003c080346300078080c0080012503ea0080087a52b000ca080063d1e6d14801a08022031375288004080040f00b8208062,
  0x17f79400280e9db4001e083fd8500010880624ab2740016080076101a11881d4080040700b7f0805a17b1940008080058f12ee5480480861c390000c4800caf2bbc006a080002f0a2990807a94db7c006608088030030d0804c58a688010421df9000820942c2500003c821608005650273c080bc0800c6d0970e880460c438c0122060898006c0800a7f001d608118ce883001ca0e3ad40078080016106e87c801008025310174cc803c08002cf04916480500bbdc91000004800a080021d0800355026a61009c080007108001af02a739006e081509b00067c801c08032a700483c800c053ebc00ae0bc5e0006e1066240012b9722000a8080128f1a67b080fa2346b4003c08881ef00003c8030080348b01fcbc812608004fd6d0758801ab5d1ac01b408005dbce090481c810bb34002096ec6c0006082910500008080280800053100005912c7b100740805ffb0027f88036043a140108,
  0x4305c00c21eb2f003523975fc00f808048a1027cf480dc080100300371481100821b17000124801e899078011409b2a001144f4e48002ea0887c000c2c17d4000c08084950003e480141321dc00a60cf288000c0804eb5008b20806608010bb0032048068046abc0154080a993004dc48074081943b00244c8096080055709e018807c088b8290000308002080033d58189480760362a000240691f8007e0800b5123ad5c801e080a28b00a3208072094ec3300000c8018866b740176081467b00022081b608027d1006bbc823a02b4800048081c1350000d080103ffab0000c08005d50039a8801e08020ab018b64806e0800e09026a208004080011b11cbf881043e9ed0019808018d702872080f6ad5b2c000408000d317072480f201ded80004119e80003621dddc0026048d78009401b5a0008c0809e0b001178819c5f77b0000e,
  0x2980c057c08001eb08005fb01580d001008006d34ab7dc805c6c118c0090080115f00316c80821dab70003608dd7d100006c806009bf4c007408086e90002bc800a67eeb8003206f824001c04731c00480765fc00200802ddf00cf8c800634fc90002416fe08001e2481ac002e5068b00072080031301d0dc802608011f50269c0800607fe5c0052080220f0249f080780800fef0a2c6080de10946401ca080064901d3308016080008311d09c80d20804f3f00b280807e0236ac028e08103bb000678820a0800139035964801a0802a250640a080460800cbb005dfc8014080410b005d5c80182a9d64002e080062b04d76080bc080018508001c101eab90042080dbaf0001b4803c16363c0042264f0800120803599001684805a31efb0002408020c3002bb880460803e410007ec8068080a31f0010dc8036080017b080058f01d501003a3ae594000e0800de5011dd0801c080061f004ea88042,
  0x15771c002608000890411b8805e17b71c004408003ad0085e4802404a8c400540812b99001c4c8012077f60000c118b2800580801fa50046c880729c3d8c0018080025700cb9480329344200006085de6300011c80240805197000d84805a0803e29003818806688c6340166122640001e080085f34740c83b60855e80282024ba40060080059300b72c802e080033d0438d8800e0800d87149134802e0802419008a0080723f030c000e0806ae700bb008042080183b012e5480168c77b0006c080075709eb98802a03fffc0008beaa0400100b8b84001e09a4e810000188054080983b0010b0801408009850808a8802e08048130010bc800e0800dd501b970806608483dd000064817296dd40013825e75000060800fa1001704803e02e56800120b2954004201c7600010080000b1482008036043e240038080a63d00ab0480660802fdb0191c880ba,
  0x80041908004a9006c8500d2080001f541c8080720b7e64002c66c52c004208027c50011c0804615869406320801df9041c30802208000c708002650282fd002608001f326834080241855a800180802665109ec8802a02cf84006c0801e010008e480160800d2112297080260d3654001615a0c8006806e2b8000413d8e00030080036d046140802a0597e4009c080020903092480060801afb01e55880180806e810012d880420e814c000e082595b0008088028080026900cd68803601b834000608033f1000f3080d40800d4f010888805a08deb400120994f0002e0807f13006fb4800e804ab800282169d80078080015d074118805a33bd0c001808012d1000e1c803e0806011000f58800acb546400a8082480f00071481140803bb90072e480ae08034970190b0855a08035a102bd1480b2033888000c08017e1044760804e27ae8400500801db30a033480660806dcd000778800a,
  0x411f00003811ea90001e676aec0018087d05d00004c809a0864913000270800c0e08f8005a08003d70063248032030ac00004080021d5b64588006080188f023154804e0daaf000de081116700119480e008495cb00016483c003ec5c026a0801319000bc080240801723000a5880040802f57057450802a63c90c000608022910110d0800e0805aa30004ac801cbbce54001e0800f950ac20080ce0801741000b0c801e0801ff3004a688016080045d006d74803021a0a400240805ad302f784802c1b563c002a092784700002880a0083270100025880260b82ac0034716f4c003c46d91c007254ed48001815e17800240878047000060803608017d500e7b4802a08000ef0f23a0801808040a902d330802c3f07b8001601a52c00540da8bc004e862848004808022390af60880421dfb1400081d36a40024080458f02c294800a03f4980042,
  0x80003d24306080080245b000d8072260000a0afc5c06f00800a31001644800c73f40400d40a082c000402c79c000c08359dd0004ec806e237df0001608004fd0c81b48014080d103008c2c8010080025903caec8018080161301ebac803201ad280070b90ad800080800923b4e158806418e190004223ca840006080120d05fee0804a08260ad0001e4800408da54f00006c8012080011b01b120806c080974300c888805c08004070587f080302b7dd00106080315d00b25c803e3395d8004c0807a1b00075080500ac130007c08057c50002e8801e0800a5704d94c801a08034ff044e28802ea8dc440012611bf8012204a6cc020808002cf140afc830c7d38d4001a080134917393881b402e440006803af300018632bc00070c98ca000240803b21036768803206c05c000a0800599021a208050080ee630002808012080101f074f84802e,
  0x25e9bc004601c0500060081a7050000f083ba52f7f4000e0801e6d045d4081120802c9f000a2c80d2021978008a080052905ae4c80ae642e2800140800419034a6080066996dc000c0800e871e298c800c04c754002208115f10015608024084494d0000d88014080170901525080065db54c0030020bc4002a080008b08007c30210710004cb704800740803d6f00ba40804001ac40005002362002085e6590009c025a58003008005f3a67bf8817608025730052b480a2081f7db000268810e08012cd00649c800a080139303a488802c0806fd7011240820acb86e40102025f180010082b3730000a8800608001a520fae480305b290c000e0807af500160080fa08a2340032201de8003a0800b5d06a644804e080003d04363880061afe5c004e05acf00110064d9000180947f5f00002080100c108000620851f350000a4802837515c00c6,
  0x801237002a50800a08001f782464c800e080003d03b800806c088775100002880347e45c001aa084f9a9000084809c107574021228f630003608202370011cc8048081136b00076c801c0d1e7400680661dc00960800ab5603f20800a08a872b0000248030080018d009c5480480241a401100805675000344806a25f008015208528d90000ac8108971fd4011e08016690031c8805c081557d002e40801825a6900046080226304da9c803c080058fc2877c82ac08000d32b905c803216ef7000c4909f1800240800259033180806c02b068011c04ced000345fa948003c153990002604b8ec00420f8e4000c0080281b001040800408033a1000a68811408004258fa390801808002a5777f6080540800b2d00eef8802008008230953f88016040404000608000473345c0806e02dc5c0046a1311800cc0803eff022bc0816408844c10001288060419258010e,
  0x80061f2f681480560830acd0002b08022083a840020082de6b00031c808a0800b9342d6d880dc0801ae300108081a008061c700d6c0827a01d3340048248afc009e080029300868081ce12778c0186ae5de800100805a29005c58800808014bd000ec8800a2532cc003e8ad3d80064080026b47a630806c08029e3033138801e08097a500071480b69819d000782ed1a0003680d9ac000a01faa000060e3ae4001406a3c4001667fb00003207f47400100817711000c3c800c080002f0b250c80140800101145f3c809a0801d1b0015788006731bbc011008040eb0004fc82a608b02fd0000508022205a04001e6d7df0001808028bb002ca0801a0a54fc00549f519400a6026658015e08202af00007481fc080302905f18480f20827e990001a0806a080040900cd8c80300800be109392480a2036858004413cba0006408019ed0097388014,
  0x80c0b5004034801e0800ad9003268803608065c50074ec805a0284c8034002df7803543017a0010e0802351001ddc800c0803c17006d8c800e1f0b10000c02aaa8003c08000b308001c9132401000c33daf8000c08002b315b9b080761ba7940048080048b0066fc80508de38c00421c2f500030080055100cd70802e6f1aac006208001df00b39080522a711c0008080396b006a4c803a08007133eff58805008003cb007058802a33986c002a0801159003dc0803c080138b001768805e080ce2f00159c8048080176307ca4c80bc0808f1d0070f4817808004bd0034a4814a157f8001ee08019fd00533c81ec0801b4f0072c481360803b710005a0806c08004250054a880180800acf9206b88020086b58004608012790fad4c813a0800bfb0bba98803628bb84006c08057070102ac803607a04800100830e6500034880140800a9755e1a0802a0807a230002ec8016080202d0056a08006080044300dfd4800c,
  0x2447c001e0800cf111ba0080b80800c255c8530800608009f72c7f3c800e081604b0000e8801c0804f2d013fb08072080018d02e14c801208000e92ae9e880964cbbdc000c0807b5f00311480546201fc003e80da40001e087d340054080e44700387481ea101b080054083d0ab000060802a1396ec010e0800281080061f009c9102a60800a5701374c803c080143b0025a480140819fd50002d4806a1341900014563ba80012080606500025c80c47b33fc004208000c102cdd881e080aa08004408005cf79d170801e02a304004608007c9003558806e8b6b9400300800ae7015a5480780801723003ee480901161ac00604e140c008a05cae800040820c09000120801e08114c500294c802408081190083948002080124104035880342b18b000020803eb90045ac801888cbdc007ea2f68000040803335046968801419be90002a06ff2c009a08006df0031988032,
  0x8085b70065a0832a080d6030005948074533dec00340e450400800283340036080ba250015708042b589ac009408014b109f324801447bcfc004608000290860d08014080666100d288803401d2e00002080bc3b000bb480061fc2b0002202ca0c0060a630bc00180801dc5012dec809e0800a61025120804e4abc24005e710d48002a080428300039c80740801a890057448072080cb0300060880900849457000058801e1b188c026e1c24b0050408001f304507880800aca1800e2a499c400020815f9b000e60805a080024b31c2d48058082580b0002c480205c3a8c000a0801a110282a880c00800ddb7c0398802a03b094005409db6af00000c802405b1c40036197628000e080041b0b5c3c802a1218680024a6fb80000c080037300a538804208001671d2b3480ea080157f0127108408d68b0000c60801d1b00e0fc808a08031b100a8208012,
  0x803d7b0252ec800a0803103004ec08030084ca6900006080240800049099d98801a08023ef0df0ac802a080529d00a150801604af94001ad6bb90001608b9f5900009c803008000c7104334802608057d301d45880220800bf5064df4808a08004630ed30080503a6e20001e36f8440028080083f1c16dc800265bed00058080095904fce08032080119b13d6d48328080d9ff002e748042080889300a8d8813a081b38500011c805a2259400246135d1c00220800cc70093f0802605c6a400100800419004af4802cb0e6ac003a024888006e08008f96a9384808a083fa150000888004082f7df0000c0805a196b9c0006187800002a04ead4000214ba0800461b9e040050043fcc00940b40b40032080010108003df0176b100b4080189d0136288052798fb40012080021d159b40800c080141b0966a8802004d2180022712d94002008066f50007948040080582b00801c83a2,
  0x35ec4c003a0800ef915165080140b331c10000088004081314d0000c0803e0800da30680fc803a08003ad010e90801e08071d100086480420809e6f0033f081da084559b00005481b801bacc002406ac1c000c0800d850024f4801c0800ec3001ee4800c03d4dc001802235c00440800acf00a3cc801c0806fd3017fac805402ad5c001ec2d52800300945b5b0000188012080005907d51480d208015252682c0803608ba215000054806e0812e270016e881d241cd3c02d2081f9bd000250800a10cf44000620f13000980804e85006220801601e59400260daf48007203416c001e0809ba1000388803a080931f0008c48006651e28002c0361d0000c03882800461bb04c001408002810cdb14804008048a100144c80140800065080013d029e0d00880800773005f7c80ec01d2cc02fa073de0058214fb84004c080224f02e77c801808015431166ac807e04e3a80002,
  0x801253100574801c24cf6c00380a6a7400042a8664004411399c006c080170f00202480060804789000d4080c633182c002a0693a000240802c2f0adf988154c043b00086080031350bb4c819e08000bf0d2478845a33a71c009c093228f00000c8042080741b002388806e080ee0f0027348046062370000e07831400420375d0007e08023bf03ba74800a080f1ed001860802a10e36c0024a75efc002a404250001208007e101341c8072080030108004a3017119000808000ef1686b8805a080122b009d1c80160822b830000d8800206a55c00b4081170d000ecc802e0804fb7006f9082c00aacb00028080012508002c507afa100500ec48000120889de900005c8012080266f004768809a0a265402de07778801560e2c0c0048915b6c004e0800067080006b4213f10052080038f06f90c800608072430018c0800605fcdc00d2080018500f5d0805408000f10102a88002,
  0x7a3f4400a811cb3c000c08001f300e3cc807603e9b800081d4f6800c408002dd027a808012080001d1fd79c800c08000b3080013d020c7d404e02a588006c0806f3d00195080fc067b18005002fee801b4080380b005fd081b808006b90870e08180080046301372080ba260a040046080622700dc2080187dda5000249159a8001a08002770210bc807208005fb00f83080341f90c80104080006502c7e080c01cf8a00028081690001e080332b006d5c801a08e7a3d000020809c0803841003e488090054938002e080044307da6c801a08010790da36880281f7b38005c0800397051cd0803a08008f505b644804e08001b1080035900ba61025e15788402c4917ba401a41c87ec00020800577121ed0827ac2673c000c08002bd10af7c800e77af28001e08290c006408052b100077480bc04adac00160804ce70036c080080809085000770801e02b3c4000c,
  0x4d8f44002a08026ad0115c8801e760eb4001208031d5001fc8800808000956dd46880040263a0001808007cf07d31080e09487d000301603f00004038b6800060800b47008034800831faa40088080276b002bec8096080018d00a830801208038cf05991c800272b638000a44fdfc00920800a9336df308012193b1400a2080296500156880220801bd70018fc8024c11c7c00327f8b680004290bb0003c080112d005d1880060800283cf26dc824e080003b080009d4a96b101984adf200010049bc000360807af500087c801e08c702d0000188006080044f1a943c8096080d71100036080189fb4f0006e0800dfd003fc480ae077b18008a08001cf08007c30091b501982ad1fc0022080078d010b908012080e34d0024cc801e4a03d0001e0823a31000474804e0802b3100a368802a0801cf30ae9fc80680802ce1049dfc807c080947b011c3480029b322800b2385e8400a4,
  0x8020ff008730807e0a4e7400180e6184002a080263b0856b0800e08016bd0e305c801c08017f308d8dc80020801307000e188030080028108f9d8801c5058c000780826777000ff0801e10703400020819fbb0018d0800c8897d800a0080d5c1005e08809e3976e400c608000d34dc6508070298770007808000fb024060804e958224000c080033b00d2e48044ad9abc0034080007f954c9c80086c091c00480804903009ff4803c04d3a4005a08009d90c16f0822826aaa0005e086c28300005480d208003fd00a800805408055fd001998808a08000c501dc7c814a0801afb002490813a0db4cc02ee08d168f000020803c0800e5900102880060806f79013b148012367088002809239c7000048805a080026502031c80149f24a40004080d6ed0003248012083138b0001e08078080002b1936b08002080d48100014c8118157f2c0006083f43300009080140816abd0000e884e408006470d9bc0802a,
  0x2ac4d40018c82e3c001e08001af1c5e40801a084b84005408c085300001c80720805fa10005808052080183b096a148014025814005405be04004e0a82300010080042d055950800e4e0134029e084e4af0000a880620800ed102c204802a123fa0002e095e60300000c805408059e3001aac808a171948000c0331b001ec080008909622883e608000ef1cb37480161000029080006d141ba1001a043fe4001e080011b05cd5080640800a310030488086080655301786c80780800377a4b54c804c024edc001e100428000207499c00880af50c0048080007f0800463073cbd00440800ad900da1480042d86040026dac16800160800581124bb4803e0260f000040804dcf0011b88050cfde58003c08289990004d080460800f6b02e5e4800c07164c015208000c507d5b8801e08000e30d854482b20598d80006047dd405fe6880e0005408021e50928988024,
  0x8359d7000540803c080133700b058803e08025bd007c84801e6a3210003a094ddc00060804e350007b0803e08016db001144802208000c5012870807e08105190038f48002080037324be308094c02bc8008c08006a1020f308226080240500515480c646b0d800240800233065f7080aa080086900823480784f9de4006c0800821003de480fa080253d036de0805c080020b0816988006b508740018080012500ed0480b294093800020807dfb0121dc804c088989d00003c81100b1c04009608015b50057a08046080095f02e1dc80a2032f10004a0803c1f012e9c80f4daf5a4026008011e7037384800a080025106f180801e0800f0d0025bc801417a82c0012081342d001238848a14d1ec007a0803bcb0086f0802e24d80c0056080122b000c88801e02ccbc00302c77b4001c081eb290003fc800e0800133080021d07e939001c080015108006a3010ec100080617b0002a080ace1006adc8052056a480006,
  0x2d6a580006081a7c00420802ec10200a8801808096fd00df18816e08005bf0027ec81da02cde802406e2828001c08038d70003f0800608008dd001ac4803608001372d4518801e08002c5154b0c807a0800eef361f78830c0806d2501a95080480800779c942a0801ca905d8000c04167000305cb110001e0214bc0018089521500002480420800b5d0a2300801e08003471741d4800c29bfec00322021480016080010d7d84f48006050370003208002230082b480700806cc70036cc804208002597103e8807208003d738b26c802a183690000804a500000a080092f2fc5d4801a08b708000a08000b3269ba4800201ebe0006408001c9080020b02d5290054031f50002608004550042dc81ec08165e50002cc8078080071f022784800a47a168006006097801161e22e402501f3d1c001804098c00240a934400200803daf00050c801c9d6b9c0066,
  0x80bd6b000150800e093bb40066080aa170015b8805e08002a107bd8c800e0800137088330803c0802141008ab88022080214900825c80300801639015c84802a0800115080022d0b11e1001e08459bf00009c808c08c73db00007c800a0d20a8000208002bd007aa48058080e76100161480123aff20005c080038f3ae998803a080013708433c818e5b1a68002e08001e7080049d0156fd006e0800161029f208082080002f10000df0677ad03c00a6d27700000c80a8080116f15b67c81985e5aec0048078fcc001a0fc3b8000a12a7f400920802e0d02f420803a080098fd9a4e4808c0803637000584801ecc3d88002a068df4001808003a901708c800cd0a05c002a080e09f000f888066058834009c083716500026c801830a48400580821be10009cc8078080382105a2c4807a0804bad007a608030807100001608009f70185f48024c0b124000810883c000c0800b1b08edb480a208016d300dee08076566184009e,
  0x81d3690012d880b008043e7002d98800c08045bb034300800408005039a48f8800e08009a33c884c80d878fd3c068a08036af0019a8800a08011050169d48078081576d001494801e0806fcd019068807e08021dd02864480b402613c004e8b0188002a1efc3c004e0256680044088f71f0000a0806c080079d289e5880160800329059b8c8002084aee7000088801c0801bd10cfc6080080801ad719d7b0802a0801a11003d04801829e7cc004e080186700103080581c5fc0001e08024af00740480146111ec0046080011b163410804e08028030027fc80360966631000018805c195470000402be1800547ca160007808004490e5f50806c455f8800e608004450648ac833c0808fef00052480f409f6fc000c382e24003201ce10006461774800a40486a0000a1cd22c00840801069007fbc806601d8c8005c027f40004206c7dc00760bb3b00240,
  0x7d18c043846594401200800199080037104c52d003426aaa4003c6eb71c00de046800002408018a700ccd88036a4bca4002608000bf08001014c1901004c08009f70058c8803201fa14000cd1e3f4005aaed3780094223a70004808002772ef680801e4b684c00260410d80004556bf0001e138f3c001414a914000a080c6b3000198800638c72400480810d2d002c4c80de0805219000420808c08017e1002ed880ba4ca00c002802f5a4001808003a10bee3c8062080992900f19080701e8e50006612c17401aa080139d258a50832a080048105616c8336c6a230006608041bf0046ec80060815d13000618802c16ee20001008008dd22c2c0803e0849f7900014c804e08010390139e880122ce09c000c09b4c400780800d2b51c7dc801285f29800280800b6564cc08803e080042d08005150080d5001801abfc00220800059080010d0729790090,
  0x8006f73fda048108080a12f0052d480260802897000b4880c405004001b24e0964055202fa88003a03248401a00803f3d004ff4806013fe74002803c1d4000608003470088688008089ea6500006880220ac597300000c801a4e0e600070080006d31380080721fbb9400540808aa30078cc809c2498640062386ea800100413280038080037100e488800a08040db000dbc808a080043f02afc08014382c88001c080154128abe0823c084a24b0002c885ca08016f701b40c8042080018d0800283095bf100300a3b783000010805a0c4e32b00000480460fe7300032080094f00cc7c800a080359902b1b8807408032e9088c30801c2c1cd800480801693070158800e08004b1043a7480fa08021350011888002080bb4f00053c802868fed400140b67ec0058088dd85000054805a663f480018080011bbbd628807875a8a8005c080002b080058f0e20c100be845acc0024090467b00003c8098,
  0x8051f50003a0802a080312105441c804e080397d000b308016080469d0036e48036876318010a080430f0022fc833a08015d7000ff081a608104e70000f4805a063a300124152f580012080011503b4cc8014801ff400460803ec900bd9080448097380012082e66300036480640800e9b04d7b4801e1d9a00000e2542940034116ae40068176a2c01182795040018081c3df00009c801e080179b001cb0808008022b70370f080281a9dc000da15257c034208000e508002ef04a3c9002408000a71d89c0804c3972480012050ebc002a08003b3005f70801e0800ef90fefac8014085ff170000ac80d208096d1001208800a08004810f930c80c83b4c9403f60804f070007888016080872f00fdd4804808e764002614f41000287c614000443a319800225a9924001a08001cf298fc08016080455501d2a480120800b99024570803808002bd47a080801e60698c0010,
  0x2f1640002e08743cb00005480060803b81002358801a0800815012fac808e08054eb001b48803008008f51db5788014080036d1f2200802208256bd00075c800ea2cb200040080001d0a01a0802426cce800361099d40006033a2000b009af0000a801fed0004c08063b30006d8804260e55c001e084140d0001f8809e92f42c00be083013700006080c869923000d0100000d08000533010b1000208058a90008cc801e08028db00ad908088868aa0001e080006147bbcc81040ca4ec002408044d700406485ce0d54f8005a0801d3504cc5c800808029e308b3cc804610d02800240800d1f00222080801040200052027edc00180800a3111859c801e080230b048bd0803603b0dc005c060cbc0054029ce400180850801000134801c08003fb17e92c8002080026b00cae880c60914ec0040630324005477dda4001408044bf0054bc804c0388bc0062,
  0x800a3d64536c805608bd78049808007510046b8814a0609d4006a082cbdf0005a08030080018d08001e7020b8100200804e3d00d340801e080473500dffc80163022c8003c5848e000080d45d000ac0881eb90000a8800c080015b62706080ba34e48c028403a684000a08001af08006df008af1003620f2d4001e080051508008690037990036217344003808000d308003fb012ba50042080128f01a618801808023d500dbb8800408030fb0044108060080040914e7d08050080586f0004d0800a080215b06356480204ae714003465ba7c00d4080632f012a94846608009493cf7808032064ab4002adba13800100800493010b18803e0213a4004e080623b0109908252082b3cd0001b4803c9b7a0c001c0802dc7010d4c801208081b300fdf88014080069d2dce30806a8864c4010a08000e30114b8800a09d29c00a813b7a400480801bf702c0c4801235f010004248495c00da089a4f50000b8803c,
  0xca256b0000048036082c9fb000100800c08000a308000b505282900fc2646b004e408007cf06f498808a038cf4002608000ef06f7e8801c05c9d000180802f6f0008a08038143bf0009a0442bc005c082adb7000cf480280800989007854802c05534c000a08c3b8001a02737400120800101037db08024ae2858001808016e10091d8800608b0a5f00005c800655dae0000a08006f704b33c80aa0724d8007808046250029d88010080006b0481988110080139f0240f880a008012fd004ae8821e08070a500fff4802408000b304c1e4803c0801d5300085c804638f40000300851fbf000060809608032e900d8248086032a0800a60e697c0072080035f03b2f88038080c06500026880340800125cdd1608020bb01e0002a8778f4022e081ef1300025080b40323d8006601cd3c0028080026508007610065ad001a08010e7004c188004080008308000e3220ef1000611ccf4006c081223900138c8054,
  0x8029f3001b18801808100a3001de8801a08022db0ccebc805a01e5c000ac08005d50046c8810e081774f0008348090081df990010d481be053c50030c03c2f8008a021e540022080049d05c040800c080019100ee3880126e66ac0002080029300fe00802807ae50006808002dd00e660806608007ed04e4e4800c080094306a4cc802e1c6b600018084d68f000030803e097eec0094a9332c00a20ad058000e0c3b24005a10c20800400812adb001a8880e6080027700f2cc83820800065497b6880e4080e68d000420823a08000b303be7480de08020c507c6508036080004904b894802c021e2400640826b7f00039c800208003a10307a08018049d30000408019b513a838803812add8003c08035090022c080120867e3d0000748006083f22f000470800c02915800dc0802ddf0021c081563604ec001a081de1f0009a0802e72218400382e0d9c001c08111a30007d48038,
  0x8053ff001c74805a18ca500002050e3c005e0801b550027f0807808027c50091e0820c08033cb015988808e020c9400443c050c00a00821bff0000e4802a82fad0005008000610cc670802e1ec9cc00263cb1c8000c088cc930000508048082d6000d0452b80005a08003731f1ae4806c0e952c0098087fa870000dc801e080016f9a8b98803a37002c006607c5d800840801fd3034a408062080384700067c805a0800cf1002b4880400804fa90004f8800802457800a8080155f038ba8801611ea1c010202c9e80072080067900be44806e2293e80076080a63d00015c806208361d50002f88046081428b0026ac806c06e544007e08007bb02467883e61da5d4006a094a4bd000018816a0818ba10009c480180800be105766480120803fbf025be0802a3b867c00880800827093684800e080204d0036e0805801d0d000fc0566880044080031d004910804c,
  0x31baf000761c71fc00aa08000c508000e98c635100640800cc7020a48802a08000e30203dc80180802231003924808a31d8b0002408053950010c8803808054df036ab88028178578003c0237900024080010108a6d88012543a2c000c08020c30006cc8072062f2800320bcba7d000004803a045270001a3b480c00040800c6100d17c803c04f29c003006ec1c000e42ec60003c0819061000308827a08005030087248054081f3b10004bc803808077f900a5d4811208024cb00f228838059fa2801fe080307d02a6648018080b7c100013c8010080c197000174802a080010d049f98800e375274000608001d3012c50803a0800377055314803e0800e4b15b800809605dc1400522c6df000804b68b0002a08001eb080040900f6dd001c080402b03b2a480720803f790015c0806003b100003623039400b0080094927fa2480c0080177b013f0482c802340c001e080a2430006488012,
  0x8b42fb000014801e0800af1002e9080180801d1b0046c080600802c9f007a80804608002230d1b14811604c9b8000c4ec55000229d616400540828ad50005f4805408007130053f4808002a1ac02980823ccf00026480380802e0d0021ac80ee0964e000740800233029d288064082202d00033080380a7f8000dc422b38003c080f8710002d082b2080279b0083f481340359a4004c080026b02d48c80140811f6f000c04801c033b6400060bfe80002485a7d800181d0fe80014030e60000613711400900800e8f35921c8082368b5000a40801f8513ec68802e0816e05001a3480ce095abdd00001080d07487d000ce02de5400720800d8b0063d081020803923006e3c80f015c32c00ea080110b024a48815c0801093016ea081fe08081190002fc80341d1c3c0042080045d080049d00c649003608001070255cc801e085211d000030805408c1a8004a08001af080026900a8dd0012,
  0x800f07113760814008d59130000208238080010d022a10805008a072d0000508066080029501013c80120af820002a277744006409293400309f8db4002a0265b0004808002a54d70c080440808bd9000248806c0d58e0001208335d700009480840819e2f000104804e0802fa505112883ac15e7c000060800a93d29c0c8014082123300030480360784a0008242ce7c005c08001d3087cbc803a316d10002002aad00076080110b00d04480780b57dc002001a9b400a008e5f9d00003c8090086978100008482a817ade4001e045608000a08005cf0171e480061f8588006204cebc001608058c100ebc8812c08028310021c080e00800f0d006e80800a080b8f9001e8480360800f59001200805c080b98d000a28804e08002dd2b651c816c08006d30ab6cc807a08003710447e080f008004cd003b0080580800233032e508008029cc000a22253ec00a60598500002,
  0xd823b8006c0be4d0003808006850087408012047fd4002e01e2400048080fe9b0000f0806202816c00220800ed1008c58803208002b3105a3c80a008038d700c3848078080035900471c807a0807e7d0008e083e42ecef8034226003c0010080068312a7dc80180807a590001d4806208072c7003a40804208056230002fc803c0800a210d6ae4802246f980000206d10c001c08007cf01b3cc802a06a83000420800d87138d8c8026080720700eea080900800d3f0e8c00804c9d0c9800c208000710800133043175005a0bf8d00046083406300018c8006080096b007b18801801acb80006080082900fe6480f604bf3000d80b0f40002c0800e750344d8801c0800dc703cab0803c112e780008081723d0001b88094584880001e0801ddb003b6480c80803e0f001ad4815a08007ed002a00824c080058fad73d8800608004553057cc800c08e31400a2db9000003e031db400b2,
  0x9fd08004e08198cb0004148002080406d033658800c08066c501ace0805808052b10096f08002082c99f00056c8028080060d003a1480380804bf10144f4800a08021f1000cd880145da670003608085db01196c8030082889b0001cc805a08786df00019080361e190400a0563e740026081bb1d001438804e023f14006608005570a16f08106097146f00002480320819ec5000b6080060800ed5001edc809a0bb4a0000e0808b2100022c8066080254b00093880d21dc98c037c0800883043e8480a208642f70000a8802c08001eb080024102fc01000408017bf0013f88008080025f21d798805e08068630006b4801224fe58001a08003cb03862c8010080b9cb0006e480260893b7b0000b880583b2d8800ae2c811c004413603400600844acb0004dc80460865a8300010882c0629518001c080010700e790814008a38a3000050814a0800295400114819e0b8a8000280807c6900e7f080a80802a2f00426080382469b00034,
  0x60a6f000120800a8100cfbc802a0231e8002e083187f0003248006080026500fdb080b40800c5f13243880060802531001d4c804e080c775001ce08060080018500ac208008080df2b0003b08510080013d040c70802e0873cc001a0805ddd00d16080040802a9d00310880240800e75007cb080300603f000060801e130017948144088529500005480384e881c0012054898003420000072c5b6080600803b45003de0805c024d28003c1b87700034587e98007e0800029187b6c817413ee04009808779c00360801145086708809c0800c07410170801e08c6e4007cbad3ec002a03c348000869d47801421cefe401b005b1f40336080014b207618801e08011151f1d84803209fa9c9000008802201e90c007a08171bb00037080120800df300169c800c0800c0b1f8a9c803a0804e79006f60809808005cb03719080480266e000420ab4fc002208059f30081188300,
  0xb7a314003209147800a61f1304003834be4400b81397340060040d940098080045d027644814a08c1d6500005880c0082cf11000088806c0368c0051a0cd92c0074080b2010055cc80100800dc700ff3c80083e42a40016080110b087258800e08021d707e674804c0299640008829f54000408011a701b1a480562f59100042362b3400280801afb1174148030080a56d0065dc806c08008bd1f5b1c80a208b980003e0800b9901b674801c01f6d4004203331802549e6960009a08011470894fc803e0c73d000400800bcf06b4308032080281b00223c8184080036d007f5c82ae0812e390001d880d821eee801c20806cb30053148088080534b002274801e0800065026fe880180800aed006bb8800808051f7016d088034341280001a12361c00040802a6b00096c80360802bbd035aa8805c083145100032080961d1fdc0054028cb4013e,
  0x24a0fc002a6b6188000c081dc6f0007a080120800e1d00238c812a183c4801220800269b0842c80540c2374000608039eb00043080060801ec702e094804c0800503d7760c8048084a5d50001d480120800d2d5501b882e802ed58026a0805db900231c801e08010bb0da808809e83f414001605f130000c080085f00b3b8801408196d30003b08036080160f0106048042080045513a8a080d00801feb0027008038057b5000c408080c9000468801818403800a20815a4b001f2c801e25f788004a103d2c000608022db00e0d8801e080b6ef0006048048339fec00f60556000004053238001a03d76c070c1faf64000208112eb000928802e0805b2502010c8002027818000608002410309a4803c08000350a6b8c802e12c6d80050031ce8002e080cf9d000384803601a7000050909860001e0800dcd017b6c80100800059029b44801e080674501ab08804e,
  0x3d2790007808010032971c0800608fddcf00004480540821097000b84803408001a301ca348116321d18000a0800dab0073d4802a080035f01df108026476854004006906c0030080023928ce5480780809a7500684c8018083339d0000fc801a0f8890000c04f3d80016029f6400380802bfd08f084802a20996800480ff26800180821073000358801608003df139d7c8050080102b0d4a9480e80efebc01565c4c00018c09c4c803f008007570e16a8807208362f500018c803208005bf0073c0802a080abfb0031348028089507100008480180c04d40002184a48000c394970002a421bec0072075b780028080235902d7c8801a22c2f4006008e82a9000014807243dab000c60801ecb05e73c80060804109000e488036080235100cfdc801c080009d080030102475d003e0801cf9001c788100080074b3378d88114146f100032b7d4a400ee0585f00182,
  0x13de9c003c10d65c006408012df012b34800c0800c3105a21c803c01b24c001806a35c004408011d70041a480de16bf80063608001b73b1824816808841c900001c800408024cb0f6d5c8018212ae400148728940046054d38003c0801a89001560803c1b5c28008a02079c00484dfa240006080159702a01880189c85c8001a01f81c00360800ae52a26388046080010f08003550101c5006076ee1c000208021e504a3f8801c080003b0997e08020093b200046035fac0032121f1000040984a80014086a91b00010080240a62e8004608006470b877c803e0804031002050805226ced40024318abc00480f0d2c00440800d1f38e924809a080bfa1006df8817008045e3004e588088178818059608ee0eb00001c8010c109d4003201af78000601dccc001c025a04000c08002a10fbbbc801e9c6e400008,
  0x26670000e038b5400368bc148021008155f3000208801c08028490c6f30801e08003e504d8a48042027b7000a80426600020778ea0001008000df21b100801e08016b50331bc80180800a57003f5480260801e8f003ff880300802ce3020878800c0637300064072a6800800e60c8007208043af02b15480540ca1511000004802a081afed00197880160804d8d019494800c080a28b000dbc80a80cb2d400bc0817275001c3481a407b85404da081285d0000e0800a324f54003008037a30055148066080089f060960800cc6d2d80024080f79f000780800e081895b000f1c8022033d20002a08058f100ffb4804802d3b4002008359b90000448004080363b000a2c804208075b9000750807219ba1400de080008b02da50803e18000172f75cc803406e61c003604de80000636a35c007408001af00e45c802890f09c0014272374002a0808dd3000340807e,
  0x574c0000540800fb3035d58803c203c20008a0fa24401a80806c91013f14800e080481d0012a080527198140026043d30000408008c3004f688012510d7400a40800b15005d4c806001d59c010216f6b8008e080148d031e8482fa4c5af800a20ad60400b478171c013a0801aff002e788004080006b080037706cf01003e26459c00240843bb300008c803c1617dc0070020ebc004805f19c00ea0801511014b8081bc08000ef4b6048801a1face400780812fe5000a0c8060080178d00217c803608009230023a8802808001fd01da18805649afcc00420443680084122c50005256f994003608083a7006d2080380800c9d00161080404de7d000d202cc64003eb43d900028080005908002f503bc41002a9bca24004808035b7031b9c802c079bdc02fe10fae8008c08002d70178f080400800bdd003a5080cc080010701d0588084,
  0x80014b013998804447710000160800097076854806251c85000220c4ca400380800709027dac80520802141000ca8800e08013f90b6704800488bb1c007a0213e0000c2e67a800460809373003abc80061042b0007e3701dc001a08030fb0148c0811a0803701000be4813e08004190d507081e42e33c8004a080022d042d94812c081411100064c80f44ca5ec004808002e320d63c804208004e100672080a843e21002b208004190bcd0c801a083aed3000568803c08016af001a00801e0802135003d3c804602bc68000808119e7000238804c0810b9b0001b080680d1840005808043a50048308026081ea0d00019c804c9e24f403120801079009498805c156f5000163b00f4000808000bf080036d06420500340800dd300294c80f62fdb4000e00800c610119008022159eac00562e48900004080394d000408802008028510a63d880160800b9396ab6c80bc080027706f9148012,
  0x408a70009a08014cb00180c8038032a440024ca4b94002208000bf07b1e080900da8800368081d51b0016d0810c0800c410015d8802008000ad01781880044f5c3000301020300012080044900891c802a08002bd031b488084024e70027e2e3604001c0801ecb0f12848008037cdc00223e39b800500800527020048803c341db00066042b2c005831a1840008080340f000f14801c08df2400848c87dc003e1e1228004608103ed000d14801e0801afb0008408104080ada1003c58801608032b7000e1c800e08279d70000708028082522f000660802aa576d4003c691a7c002a96bd0000247e89b8001e08001e701afdc803607a19000020800a6f180bcc8054204494007c0456fc00307009a40372a49208021e08018d711f6cc80580804e9b00050482f6847790003608024bb000ca480185958a40016,
  0x60bac000e08014d52f786080100844a410000c08084080056533682880c808000171945888186a68cf4000c0b1d5400c608010c9073c5880460431ac003e044ff0002a03a34c001c03aa4c00064d8968000e03e35c00460299d000c0080024b008790801a08008db00706c80340234b4002a08012cd0a3bc0810e08004c1024e04801e77eb7801b8ca66b801c008002930284b882007304f80076081666d0001bc8060516e64001e080095f0af7108048080050304b780801e08025cd000f3c802c0403c4000a0804061002bf88030080406700364880da080040901f694803009007c0090946654005a021790001c0350e800fc08002090fa9e08042087f54000e0807133000340802e080046904169480360800e09031ab88044083372b00037080660803347000cac804e8a31a8031808307ed000338803a0801a3500b694804401cf7c0006,
  0x80072704644c804a080071f01c52880428b306c00b82e97ac00380800e8f1791ac806c0223f40084093624700001480521ccb00001a6517f4002208defaf00001880240803d21005ac08006978dec0050103c24008acf56800208d211100110c1e430020e08000bf013fec813a0801127023740810e080a3010002cc80040800281329ff4800e0828f8100038080ac0800c0702d558801e08003fd04260c80060809f730005a080a222edec0008083285500008c803c0808f8300a99c801e060f6800940802e57000930800e0903c5d00001c8010330384007a080524b004d80803a91845c00ce65e8b0004c68ecc8002a0800d5500c69c80c0080689f00d82480ec080521500454c804001e75c00180800d1307afc48066020fd0060207e2a4000c085d65900008c802208003772d0b1080860983b7b00001c800408005d500903c800808002ab00f424802208001250564d88036,
  0x800823027cb88064080003551bd0080800800397005c008022467a54005606ba70000c04e9f8008e080002f1b2bec8042032bf800480800653002e68801e38b5e4004a080c25d000698800a04e86400300f2d0c005a0d78b0008c180000dda433883a808046cf00bc188172100584000c08036cd00189c800c02cff4001eb548080002080013315e2c480580806c7d004c8c80200426f400ae044648000c080038b05da708034239508000808001a31596688070138b28007e08031db0046bc80c00614f4005a080098f011148825a0800b2d2b471c80060817a3500087880100800397062f8880180801b250098888056208de400e203bad8019477168003a00800cb5005c408024080018d0a537880180800b230015488008080125f002878801e08008150090c4801c03c954008c08002cf0ed68c800a01a148001a0836d63000044809c02e5a40118,
  0x155ea4008608007eb05310880240814bb70023308018080ae9b0002c080041d9e68003c0294c0017408002c500fa38802c1db88000ba0e837c01265f15c001004e27c000560800e3b2b5854804e1980c8006402b050001478b9d8000c08001eb0461908034862c38003e02a1e4010c05079c003e0815625001a9881183e2d8800e40800373044100810a084658900043c801601b6c0008c0828e800ac080006104bb70810a08003a9004ab481ae08015b509762080180800f59136cb080669decb4009608638bd0001c8802608030290055cc806c0805beb02da3c80f408002dd444f2480aa0b63bb7000008808a08031b1000664800a080082702c610808a08019b501c8cc815208005170052e882a00801b9d0321b88106080060700516c80420832b370006d880e00859f3f0000688034080046308006fb003a81007201cdc40092080260b0c47f88022080508303921c801a0800f25014900809c,
  0x8008410020e4803c08cc23900008c800a061cb0002c081556f0000f880301ca248011a080022d02d4f48096081b20f00056882ac080325d01a78080fc0800727050528801208010c9526b5c800a69a950003c28a538006e32a34400240846f2100013c80f0080b48b00189481aa08036af03458080281001d0009e0e1c2c004008a821d000054801e0801c3d00496880f60cf4740006bda440002408262a9000168801408000350800133425091003a0800c5b003144801808001995f4684800608034ff014520800c035c28000c5dba300026080074b25f7ec818a0a2570007e02a59402c044f29400d208004c700a070804c644da8003e3ce30c008208004fd031f0880da3f20b4000a080009dd0cd70802c080f76900578880123b291c002402f1dc002e08036b9001110803c080335f000798801a0b359c0052160e600156080c7f9001b248008061e940250,
  0x9016f900002c804c36267c0006080676f021c78804a096e38900001c80880801afb02e374808c0802ecd000c4480120807dfb00065880d6084d68700006c80620800fa312f548806409e610006214782c00b406259c001e08006110c42288100acc8180008046808008a096ca210000148064082ee610007bc80a2bbdfb800120834d1b00021c80720807051001230802c2a795801da01e3f402d66efdf8000a08009550334d4803e080654d0005c8809608055f3021764805e6ba84000ea08000f10800119013e3d002a08007db0134e88012080230900dcbc804a08001b701c460803a01dde4007a0208580118029418005c080b15b0017b0802880844000623b45240016080ab050048908012327b04007e08096d100171080b63b491c003c203a6400401db83c016e097d100270052a70006c4761a8003c4b84c0001208007d30143348050,
  0x8008410a12b88060080032b1756b880040801ecb0096c0802a77f994001e063090001208022030028a4804208087b3013c388050121238006a03d83c004e8f692801741000259008670854008004fd008b50819ea0c164003808008053944a4802801e1ec005c040ccc00d6082e87f000090801e0800e8f009aa4802608043270006c8801001e228001a08000531df8c480360807af90006e8803608024a10017cc8012080023b006a18800c0800c913970c08006080730d0019ac802a08854d10000a080f008058c7002f80800cd6112800462a5c64003209bdf07000008802a0844707000034802e9b1978002c4e88300076080035900fe1c80021f9580003c0670780040070728004a351eb40208a6706401e691d7a8041c3deaa000042187a800080801655003fb8804c08005f33b64908002023f3c000430eafc000808037f103b1948024,
  0x2662d80084941d10004c08009710199388050080020900a34880360c1a2c002408011c300b324800408001f3054d1480541dcf1c004804f074005037ab04001e08f8b8006c08001190c1f90807224fc7c003c18c05c0006081518007e080033d0057ec80304583fc000c081bacd000524801e4e47f8005408017ff0a1570802a08013af003d04800a080076d158178809809ddbcb000008803c607720003088e500004e21892c0066114d88004609f6b4000e0805261003b508022080013d00bdb4804a17c3380030727ce80124461070053a036bdc003e08000ef03c380804e2092ac0012083de35000040801608007570052bc804a080009708000fb0ff101001e03422c001eb3511800720b8777f000004810808077cf00122c806a08991f70000c080200801bd90d1d8080280800175055b90800e08027c1019a0c801e080011b09ce6880a8,
  0x8000b508002091fb431001668cacc0066080006b0535f8803c1376400044362a68004011ecc800b0081966100011880ca0d43040006080b6ef000ee8803c0284400018080019118189081f20800e2f003ad4804e0804e3d00c63082b242981c003e0800fbb0048d0801e04a59c00120801ca30008f080660822e1700017c80129e596000968a90ac000a8dcae0006e01ba340066666d18003a08006d30131c480920802443008720801091e9c0006208169e70025f4805a0832605000098802a0802287021d0480960800c5f00aca8800a0805aef0016bc801408003d11ce814802804bbf4002c084ce8500007482081934dc018c080460900308480e0080625301699c8004080015d01cefc803e223468004e08007f766a8bc8022099c7bd0000188066a0275c03f0027a14002440ded4002a080055d13461080027920140016080095506b220801e0800a6f0391bc8026,
  0x7841bc007e0802ac50020808082087c6c00500802db300f53c815cd65994025e08000c766228881a20812dd30013bc80241160040050037b6400360800af107eaf08058080283d000960802c01fbe800c40800823176c408012054084005a0801da5000c1880ba0669b4001a84f440004e0bc98450000048010034d9400600800eb900477c828a99697000300467b000880881b030000c080500d4de0006a277a04005c08001cd0507dc80a2a21af0018c080064d1a7ea88462be4594000a05d060003008000b55d7500800e1956dc00460800653007728800e080235901b6f4800408001259e400c804840bedc0006040a8800620835bed0002cc81600801acf01f5cc803e8988280010080006527037880386ce7e800b20207e4011a08004a36f96f0805a1170840030031764003008052730012fc800e08019c701c8a08018,
  0x808ed300020c803a036cf0005a08011c3006c24800831c61c000a0801619007ff8806c02c040002c0801d7b007028802433f020000c041848001e080011b03f034809008002bd080071f00980d00420802a6d00435880be0b7084002c1f74a4002e466248009004ee88000e08164c3000a54800608018b90012b080b80802dd3001140807e01c98c014a080a1110008d085282b1460002608006f11f772c80240c2ce40042080b9890029488018080037100d3788048080078d00264880480bf19800280800e8f00b088801e08000e9019374804208002f930c048803e7578bc0076023d00002c0800aa9001e588084080029321c520816c1881a8004208002810be74c802c07115c002a080035987c4b8805408007f70b42f0802e080014b0ed774807a08008f9011ea08010080040f01ea80800c3584280086080927500083c800408a09c00540812d0d0008dc808008419630004248018,
  0x3039c0078aeddc400021832600070d92b40001206a7ac000c081110b002d848024086c94001e080017b012600818c164ef800e008000c5053348822c080009d13d8b0828aab18ec00780803c3501b484804c0eec8c00263be1a80010329c8800080332f800c63ef2c4001c0816c37000444802c0a180c004e08000ad21bb00808e08007dbb898fc80120800241006cc080360665ac001e08000fb08001990bdf79004ebad0a400060800fa72a9570804a2f65040060322b44000a166068008408001cf5352008086080195b001a2480c6080096b03a8288670080033700c37880125705f4001e080063d015e58802a1dc3c4005008011a100a38480040800a9701644c80680b4214000408000b301491c802a080007f7230008072081f25b000084801e10005b3003060805a080035f08003d1004d3500ae052b3000020732c4004032c82c0074,
  0x9905c700000c801e1da7980060080013d0800259068689010e7fe53405a0080099b24a134803001e63c00501e42bc0066053c60001008010c127f60080aa0800d3f013a74803ad2307800020800869001c0c800c0804159050a44801201a248000c0800a310039e080240803bd70007e8800601cce40024057d6400940801915076194807e08010a300156080320808587001084803a080202d087678806c3bff10001438c188008a080006d09f0bc80160763680008080340f000998810801ca18028208000b501dfd484a40801f5100078480125be1b8001c2a1ec0005c08075910069c88004080024b0280808012165144005a080a0e50002b8800208056f3000be4804c3755dc00ae08026150678f080300800425056910803c06e628003e2aaba4003001dfbc002855f5fc0074114e24000408016f9001a1c8032080de4100032880d20802cef001d2c8010,
  0x8236470002c0802808dff00012116d54000e080dd53000110811e0800a3d006f54804a08026d5001960804c080172302aa08805458a2e00068226450002428bd7800183d1a380018080011526df8880c6080074f017f5c839c01a87c00ea03d750005e89c244003e08040a900c7a8801008000f107e1f88018a41c1800082cfb58002a080c4b70009a48046b8c4e8002406d290003039ecd0002a0800685227d24805a08001f300fbb8807a08001c103a21c80a8080476f00940c813e08043ed00b378801808ead5700005880100800b23002d4880721d8d4c00081bc2cc006416c8e4000e1b9c8000100800301007620803601dd2400360803e2f00f3d8804208001a5013674800808327eb0000c4806613d458001c080017508004e100a8f1008a3ab6b4004a48a958008208161030003248102080010d04d6408024cf6d08001808018070481688042,
  0x805eaf00042c800e081efcb000bc88084039e8000580800409019cb081680800d8d319e008300034800020a096ba2100000c801a0820f0b000ef8800c0807e5500046080640800dff0042188002080df4b006494801e08000ef0153e8802a08014e3001a148042082d41300014080780aed30002a9f4e2c00be0f3300007a0801ad501dc8c81020800e5d01b7a88012080f51700053c8040080378d01164c800ed9ddb8001008ca83d000018803c1200900006080031d00495c802617cba800ac08000e545150080020803d85028f34804e081aa530000a080f00800065047180802a081082f00036480a0082830d000e34802a0800871002388802605a1dc003a0800c89819a988018a74258006815f7b8000c0801f0d1778c081120800c910623948320040b04001e0800fa30133a0806a03cbf40054c2067c00cc080a3a5001b8480420800cb37ad04880e408000e9080036d0258c100d80c00f0001e06bb44004a,
  0x1bd2f0001817286000662306ac00aa08002f980aa008054080bcb700030881c80806179006aa880960d17bc0130080480b000d44806e08001910fffe0847808008ad007e3080960803401018fb48008080004708002a505196500705db0f4003c080094318b04c804e025440004408008e9003ce880340cc330008c080371b00179880043ef5b000120807fc3002cf4800608009d9005100800e0802e33003874803409384c00560805035000d7080960801dd7000a6480040b217c0042bedd1800680b8ef8012608087c70080b480820df7880126097c44003c333e1c002008018d9000f1c8096080330700a288805e08653a500018c805a0e263801a4202d1004ce027a44000c08003d100a08c800e08005b32e3f40802e08002a100666c80262c7208001eac5d0c0004271ecc00260801949006158802a2ed08c000c080091d446b1c804e0800053080046308a101002e,
  0x23918003c0804e1d002c30822c0bbae800920a72dc019808005ad02044c83580cf39c00e00fce44004208002e7186350803c0802f4500dbe8808808002e300724880867ad01c000415d83c0002080aaab0001d0801008000611806f0803e069ae40016080521b001a88801808001330277f880363b7abc00026152180064080fa0001a0b9a140154085bf510000b480a85a078c0068121b9400340948b4011c080296f0007f480ca084df510002d081da0800841027264803ca6f47c00d81fbbac021e082288003c0800b470084e08058080004f1e11d0804a0680140042080d8d700408880182281d800064588dc001803835c00720af738008e0800f29004f74800e0800a8b004810807830046000b808025bd001fb080380761c0001e09a88c700001c8022045cc0002a08097b10005dc803e01ed900010,
  0x8012bf030054806602dcc00012082d1c004440e28c005812bf64002a080043f692a308044080031d1c14c8802224aa4c003008005cb086b8c802c08006fb00326c80220803bff00271880f20ad44400be29ede8002a0821ee10006b4800206857000220813d0b003a74801a080263b0092388030236f38001c080012554768080e0c00c40000a080058165c694803628000036b43c0c0500d03a00046080df13001f8c82eaab6a4003d80b2a30000408003df7b433880323878e4003c0800185082fac801e08024cb0020908016080052701fb0c80240b787c006208181f7001a988004080894d003630807a1e978400360d04f00028026580006e085817700032c80d808532e50000bc8028080032b01143c805a663e70007201cd1c0002342bc80004288300002647debc001c081dacb00189c801808002831a6cdc8050a8de4c0012,
  0x1850a80010080003d07de988008080362300c60880a0055ea80032499f54000c0800d13248e9c8096080026b0811108024d739a80018080035501e1288076080032b080048100e515001e2d61b00048036ae00014480bf805d0081da8f000718801c5f29e00090080016f01074080062cb974010805c85c010e0800151023ce8804408007090f38008076082c34500012c8050080161506232c8018080be7f000dc480540ab55c000416c2840048081093300045c806c08274c7000b1c80065e8060008c734a5800400274c8005c02419001261f669400b4b2f5f4004601ff50002a08002571d50ec80300ca9d400b0023f74000a080184918e38880900808923000468802c091f441000010808a081941b000f8c82bc08000d3321d7480a80814c1100306c8018081ec07000ad48060080169700c9e4803208009890097c080040801e6d001728806c0802d1d001fe0802a,
  0x1aa18006e080041b08de14802208021dd0030a880365388fc0096054930003c6fcfd801040809ded009050801e0d963c0042080084105e0f08006cddc1400580401f4000c0878a0d00003c812c080673100297c833c08e9ec000e081d93f000290804695c9f400607cb0e403060800cfb0440b8801e0261cc0008424474001208000490ef45880061eaf0400360803e1d0028308006080074b00dde4801208008dd014120802a080045d09f25c800a02179800a828e19800620800b93006b44803a0802e33000f9080b608003470177dc81620803af300d8808010080673f0014a080260801ea10092e4801008001cf033b7c804e05ce08002467605000fe61f81c028c0800f43025b6c804208000e30c2cb8830c0800097064320813e0222240002157ca0000a08003714b6fcc800c9125c400080800bb700a21c806c049814004208028f702f8a88090,
  0x80d321006960830822ae90043c1562b80032080044900efcc80405643540008080591b01741c80520800083080011b2201410002b341f400062c24f000300260300010080006508004250a8ff100120800d810013d4801e76c650001408016ed01c5c8804608113bd000114801408f734005808009e30056f4800c02d66c00020805dad0006c880d076b4c8003c064ad0001e1643f400080800dff00cbd480040802add0739d4806c095328700000c800c08004d5021384800808149cf0020cc803418f8dc006c08853d5000084805c081e87d0015ac81c29f3dc0010206814401c80e8a5402bc0341dc002a080052906ac208020aad2e0003c08001c10c82b880289306d8005c08013bb027ca080240802d07057058800c08002a1080033b0272c1005a5d3e5c0016080019123ef20802402d438001803634800420801ad700459c806608077c5002da88080080f88d0014788028,
  0x2595700022083ca7900011480300806673000474802a46fdb8002a13e59400c60800923555c4880f209a2ac00f60d793801c60872af900017480f808019b102b9fc802e081f7f3000b708032080062f763e94809a036d38003808014450035c88006211c64000408014e30772148006100578000608022e5009dbc801e0a4e20000c837f780020086812f0001a8817840e4f801703f998801a408542690001108118080353b00468080063a6134003c3abef4005441a05400680acccc002a0801a2d000e50804c080155f1266788012cf5ebc018808004cf1332ec8154086574006808134bf000404801c0800ab50095ac801a08046a900da8080640800ae7001698800c277c20009e0a71040052080015d08002e3031741005c03420800a60ad244001a0802923026858800a603474005608008a500d9a880705c710801380800337007b7880cc,
  0x1802c000100801fe70098a0801a9fb7940028080018501e744808c2f065c001808092e700165480ba08007bb21b7e0801c0800025080060d06e5f90048030138002656e8ec027608008bf142e2082040868749000238801013cc98001e27c41400501f246c003008a2023000034804011deac004808132e900014480540c8c7c007822cadc00060800943071628801a02cfec00160800329074e688098081068b0004788184062130010a0800fef00172480640800269080046901fb9d0020080b25b0005b48076080044991d298807a06188c00042c82fc00d850de1c01200800119b488d48002080092f4cb058801e080014b08002e302e61d00d208016330d90a8802a0f793c008808007bb004104804852a634013a08005e787097080e20800ae50058d480b608061f1000ac0804201c93400360804205002ed080a80800fd903020081060b03ac02241f41040028a24be40026,
  0xe0968001008e8589000018804831e04800441d0fe00016b1c6b4003c0800047080009d0a97f500540800e71023f34804208011fb004470807808000c5016da0802c040b3800541aea200066083729500053c80226ab0f0007e66d1f40012092e90f00003082f0080b33f004ab080900800419dbac1080280809bb70013e08060080101f006ae080360278f400560bb058000a0800c5b00cd8c801e080038b05ce6880800dc228000a2e60a4005c60b6fc03be0800251c2d690800601cf2c006e15366800100b5428000e0813199003614804e08002230b0e70803ab206ec001e08013270861008018049fb0000608000250bbddc80480802b3d0054848008080253102a7c4801808000b50540dc8004c6729c00a40801349002fb4800abc58300012025ddc006807b7f4007808009f515c89c80041de62c009012f0cc032c020b7c0036,
  0x80019100e45c8084080016f57dd2c801604968000d8080065b013830820a08007c39b9cac805a08005992a0df88006080158f001e24800e08003973d132080240831c85000998802208045e30013d48066d28268025802f9e8037e20e83c00383ba424001e3b37d000540800167018988800a083589d0000cc80140803b210687ec801e08003014507d0801608005ab6033e4803e08011391d48d88006087645f00004c80244b3a7c006a3ac8c000200ddb0000483bfa50006a03b31c0014020594027608079cd000cf8803a0319a4001471adfc004c3bbf74001e0800949004ae8805019c8e800645ee4500158080002b08fb008112061af4003008024b5000b0480081c625c00a00fbe44000208003b9086768828ec6183400ee093df4d0000308020030eb0009a051f840036320bb0008408011a72a45a880ce0804d9b02c434802a,
  0x80718700123480ca19fa4000120eee6c00b608059db019cf0801c0800119080064101bcd9030c080e8ed001860808405bcf8037a09c09400120820e15001040805218990c001a0800511009ba8801e2766ac001e080531500b650802a3aae6c003a43cb48008c08001cf0ef530804808010e700370080180802af1001f70804e256144002e01f3680036046dc4003002781c008027961c002e08009d91e3990800e03e0b400480800d13006dc4802251e1c0008a080042d51de9c8132080010d012d3881da08111830008648056192ec8056a2b33ac001c08007e14849ec8006083dc09000090802095dfd0002a0aa734002e0908a00060080708d01e720801408016cf008468801c080068501d7c0805c63d52800107e0888002016b0880034080099b01b3c08038247ed000820418d40018379134001408874070000348060,
  0x80173300719880705cc05800140800aed015e9081240800107080015b010b190122ab9f5c023a41ae50004e08057d1000d04804608045f70014588282255e64006008ce16b00003c800215274000520801d4b0050c4809008000b508002bd07a34d00202dd0fc006c1838cc0106090b280020085463b000188800c07b6800006081684d000104803a2214000054c082c800241903b0005008039ef00db5080a2022114001c1e813c0042aa6790003692fdfc0086080058100bc1885a0083931300069880605c2d6801182ab4d8000c080028d0089d080128179bc001e08005e7022530802a30eb5c002601f5b0000408006b90078d8801a56fe340036029a28008ad426b40058abf53400d40800257246904809608050470027b08004090cb2f00001880420f297c00440800ed1001ebc800c08001cf046154804808011c3001d6c8030,
  0x8c7f5500002c802e0a8930002605cb9c000a080118101edb0802a08029ed00a53c80624ba678001608023a7002f94801205aa9800240800c2f00f72080300800c6d0081008044066d28003a0801bd70767f48072080e545000ba0804e1aaaa4004403ef0c010e080c137008320803c0804e670006f8806a080015d00aa4c801e5ee528004a0800a93087484806a080684500387080ba0810d5300021c81080a742405f402c124005a08004550058b080064089b4009e0810ccd0018c8800c0800355006eb0806c0825a47000298805a08047870424fc802eacfe4800500825763000e0880520801b83002904802c8cb55c006007194400221f43280032080dc610028cc8012080b0bf0035e08016080413b0063cc800e121a98000408003df110d3080c87ed7800060080020b05d2c0800c2345d8000c0f4cf0002a06661c0022080ae6b000198800e080fef30001b48012,
  0x1b29bc00720a03f000a6045b4c001a0800bdd3fc230803c095b75300002880160804453003ce48006080183b006240800208009e304009c801e08162c5002a80805e0805a0100f69c81ee0800d1300369881420821eab00029480980802f45002924813e08002091d40e8806c305d2004024b8fbc002209ee81f00001880423cf6e40012080224f0342908038670180005e01d7fc001e0812f05001578804e08000d308001bb0912e5003e0e47d000280800af103696080964706c40032067810004e0c3adc0018080013703da14c04e075ae8001c080025f3dd1f0806c080058f06193880140407f000160800059080006d035035005002c61400a00802ac5011ea480cc08a60910000248734022ec4001608001b7018d088014082f38f000050801c3ba018000e7d37ac0030080139f03be34801e1be860005408003d706aa78802e312dec001408005f306a694803c08003d1080049300d91d0018,
  0x8013f3106b4c80300b155402100807c3100049c803a492570001859b9e000149e016800341ab3b000360508ec0018d5963c007e08049b5000af880ea13a184004e211c68008c2a8410003c080032b08003a1020be900527f5bc4005a0800463022aa080600800c77009720819a2af41c02520448d80060080670300029880be5a5634002a02758800b408003d102a990800c080013708004c701ee2900382114780022080668b0005c48066bf1018001408007c900ea70801808000ad08001bb0ca52140a008002950218a0801e08022bd000b94802a08000b3612c90805a02b1c4002a02f8f800200713a8013002146801740800851001e008008080a76b00aa30803651212c01360800f4700574880b408000970245d080380800a9f0826c084120d5084004e30438000066af4f4001e0802159156f48800844e1a8001226c1040018,
  0x2adb4000a0800a1f09d008800c080232f009d2080620868e400460801f6701d970805c082e2c70002788096080183b02f17c80120800e9b004c1880181686e80046080025100843c80c608000251eabc0800c081598f0005e8805608015250045ec80340802363002334802a0a2b40006801ff1004240816343000738801a285afc00940800d2d05255480960805e0d012f6082be08018eb000c0c8078dda74400060800823027858800808001c908007ed009e69002408018d7004df08040080012501e6f0805424a7b80006086874006001e6fc0014777c440012444a100034090d5cd000048801408373870000808060080044901acc080303240a000180a05b0003a0510cc015e08000a7080015d07e4010244082fda3000078829c01ea4000065e83a400120cd330001c080002b08cd4880500e99f8003a08018d102634c802a0801319002df0805a027d44005008007c300957480cc,
  0x8024d70aa064804e0805975000468807808007bb01c2d880140920e23000020802273881c0008080013d080015d00d7b5001cacde44000c59ef5c003e28790000ac08000bf4fb4c88072080392f0017c480380856749000044804e0813fbd001268802e0818ae10008dc8036110d90003001ea5000300802cff00057080180f4800008a080035b10de5c82c408269f900015c822a0802e19001b7082380816073002760801408033a1003db8801208001eb00a90480ba9d74a0009c02b6d800040801475075060800e08820330000bc80040806a4b000b3480060f6f30003808070ed009d0080540800f5b167ff8806a27e3ac00d858f50c0008080259d00343c8054080042500a3c4802e080161504bcc080549a24f8006006451804200800b29006678805a0295bc00380800b8d008df4800a7ad5a000260dd41c00963d0d68008480fde0015c080612d00263881a40802a4f00dfa0802a,
  0x80033b280f00808e100002fd1bd4c8002084175b000160801008097d3000b4080080802d1d00b83080960dc51c01740539e4008e080029300a98082a00800bdd2499c0801808bc20d000090800227d7ec0052080043f00a5d880440b0ea000ea23b36c00240355fc00b2663de0032408028df016b18801a6ce95c0046023cb8008408673d30000f08068080021d13c580804ed855240006039778001808012df0071a8800c0c28f0004c08001854fdf58801808096e50006d88006080010d1a142c802608139f1002fb08054142888001c080013d14e47082f628397c0066080151f001d3880ae080c7fd0001c480220806db7003588800c081f8490014a0801802f3d000f6a8f96c0054080696500134480600800dff00279c8068080012509d75c81f80bb41401380800679040c54817a4def88000c080a5c10006e08016080033530315c800602e69800240200a00006,
  0x41cd0002c10000293f3b1880724fac0c001602dbb800bc08095b900b8d0816808391c3000040819615096c003c08001e7053a5480303ed9fc0056080109d0202f08070877ad0001427a1c8010208009e3868214819c08a8f40134080092502f21c8052080539f0003c0809635343c002a0803eb90009c0801e08012b5025584803c083012500008480081b623c0052080033b08005c9005e69003c0f3f60006c4503a8000e370c4c003cb0f314004208039a1016df0804e080646700396480180800b5d14acc48006da598800280805c8019412f5e00250080467b00288082120fdea4003009bdc400640800db70190d480b0080dd890008ec805e0800c9d09b6e881b6080066500e8bc800808009f50229c4802201c8d8008c08480f1000040807840bdd000060800cb516d7ac800408155d50000cc80241ae0bc0006080268f01a9b88072083bdb50002ac8002,
  0x2737900222568dd4000408009f50347f4809e0882cbd000118803c3163700016080710500275480066c12a80018082757d0005e881680807a9b010e4880660802d71091ca480800370ac001c730f8c000c023bec002ac13a280062081ff0100028480309e706402b6138a9802660ca6995000004802a03fdb800040e1b70007e08012d1025e548018022d4c0006ad4378003223ad34006608000e50841b880240828fed0000808010080d1410004e0803c08006df043068801e0800f4d021ccc800e08091bb010cf080b414ab08000a01d2bc001e080469d026d78803e08108d90014148004161184002609c532f00000880ac080016100e730801208189d7001e8481fe08055c9000390806e080059501621480881475dc000c08a939d00003c800e051c50000608026c3011fbc800a5f6310002a0a3ac4008008005c900995c801e080017f0184c08028,
  0x1d058001e0800a994283f480500801837131dc48156737170046eb8515400360ae508000a080059f00993c805a08001b716c860803c0800bb914ce98809c01dc1000c6034074001445037c00d2b40658001c080033704b96080662f19fc003c038c94001e080028300ab60801a3a0b94002e3f9570004208007eb025a1c801e2751f0005022957000120b5ebc005405d17c00100801e170077ac802a08068990004b08014896d6800542498600090080046917d640842416d6e8004208013931e69cc80240311dc005008c0e4d000014803a17f8c8003c645120003208024df0006bc82b608000a342b07080080801b2f02d8c0801201a70400660801ce1009f1080400805125028c5080560815bed000d3480721f294000100800acf001860803c08029d5022e488048080195b06a5d8809808025b101436880220803fd300048c804a,
  0xa68600000c082a4550004f8801e2c11ec00060d5ea00024080149f00d938800e080043f031e8c802a81b0c8000408be00100006080b4080062f00e5f880320800ae700232480be081a9d50000d8801a08018d70009c4803415306c00f2081ce7f001ad881ae080044f00a37480ae75b22000142300180006080079f486c4c804e1bea1000660805abb00d7cc800a08016af0012f080183afc8000ce080d085005b348468082c34003a0f9420004e787efc003c08005110246b4803201a1b8001e08023530025fc80360d1f80000608000c5080013901259d000410f17c0060333da4001a0800be901850882260723fc01220800d87059cc880ea083e1010003bc8034080076ddcf014801e724890002ac3b064000c0801ec101de2c804208002ef007f808014025328003408000ad080038b01eed1000c0802b55026a78800e080015b038fd48022080faab0002e8802a0802351001bb48036,
  0x3fa8e0001808005cb007a9080540258380004080568f00444080060803f0d0340a4800c08006cd0371f48032850868002808001f708002b301fab9002608aac4d00002c802808029f300bc94803802673400ae045e00002a19722400ca080251305f8c8858e04730400060757b0001208006f10187d4800c08d69d500003c8044238664001810708c00163b2ad0001a16ecac000a0809b8d000348805008003fd02ca8880480457a800064b163c00163bc2200044026d38001e08006d300272c80d208042d30006e880ac08003472374e080722252940008080534700bbdc8028080e15900015c806201ab58001e41d55c00be8062e000863759a4009008b33f50000948126085ea4b00008883ac9bdf3003860802ec3001ec48006795e78005208001e7041d6c8008080062b027c2c801608d134500001880062267c4001e703cb00048,
  0x74d4700064080001f0a0938806e0ecb9402ac0626bc00100800aabc57b64802a084d51b000180801231842c00020416c8005208000950e9de480360802e37000dc8801e080035b0128348036080037301b660806e0813e7d00058481744c163c00be0800065080012526ca6101a0081892900082080340800b5105c1788006396a1400240800e590279b48054497634002408008334d97b4802c080010103661c8004038c640006090a2db000048801a080f7f10063448004080e70500024c801e0801345002a90801aca83a40132373a98003a03f8dc000c0803c5b00137480300801d7b00917480fe0800e9b05c950808803450002f4081ba09000af880720808e250045cc8018080006b08000fb2a525d009e08001331f4348804e0987f400060800aed01886080360801b310686bc802a08265cd0000a0808ea14b1c00aa3331d003a00801fa5003cf0801838d780008602ce7c0018511f4c0012,
  0xd557800061251dc01120ac3f80012080dea7002c4c817608107530007d88006082a33b00015480183ba5a4002e1ee79000082e86200006080609d00a1bc801c03e58c00122994d800080800161080025700cf99008418196003be080208901d6c481261096f8000208002090380fc8036080e525005d588010055d8800266b24b40016081f741000090803204a014005814694c0024d2a2fc0020080d3150002bc8090285284003a08006d98d516080380c11900042d7dab4003a0804b3b0020888056080014b09c0d482d4083d1e70002dc802a7c203000440800d4f0c19b880b208002abd331dc80300801223010a4c800208020c5014000802a080ac45007f2480ca080025f1cc2d8803c94482002cc04f268021408005090f4020805c0811d830022b880241a5220001808ce700036315284001004fcbc0012080003b3f12008008,
  0x673ce40024069e440006067b080076080015d2ddfa480084090fc003a05fda80018080014b0800427015e59002008008410750b880102ce5480044081a4530000e0800c080048b02faf880700801b73000eb8804e7c0b3c002a274f0800f20813c2100025480d6080d9450004988072080f0bf00057c800202e24000240809c67001bf88058080345700d608801808052ab000cd88228180000d51898883c80800c7304596880300800ce50033b8801c0487e000560805449004d8c803a08033a101bd8080aa14a07400de08073e700101080360fd90c00220bb8c0005c0d8b6800283210d8007201ee7c00022a2470010e08000f10247ac800a0803aa90005a08086519b8c001c08026ad01bad4805a08018b9018618803c0803ee1028dd080200800bc300a610803a156d74000648ac5000f00590d000a401b458008e41441402c402da74006e,
  0x817add000b7c800e0801c09000cb080104db890000c0801af30015a880420800bdd2d2cf48042690cf000240800dbd41b06880480800b930058c8807a080287500347c803a080006b05e17080300801d99000e10800eaa019400423704b0005e0800295098f34801a36dee0001620adbc00320806c670040f0806a080d489000264800620ecb00036080052f021c0c81bc0807e2900045c801401b3c4002802a9fc0156080146b016548815c0800df300d5f081280800ceb00b9e081d808006d3011df080cc47023800d839a87800da08040df00424c800c08056d5001edc804ea83ec000068e6c9c004668f148006c731850003e1d0264001208085a500049080120392ec00120848d800420805c4d0009148058aed20c009c08008bf01eabc8038020e640202731b38011a097eb4036008003b3006f3c80e00801c55001d6c81a80932e750000248104,
  0xb2d64001808003733096b480121790d000320807edf002a94803c50878c000a080eaad00078080aa2cd47c02920c78480006082823d000da485d23112780082080069db4e7e4800608bf3800200808c39003698803a080307903daf48002080d0bd001570801008000f100f9f0800e0802c93002dc480240800a394fa7d4800408016a900a11c80621893400034212958001e080378d01adb480300558fc001e0800049080023b096001005a08047350251ac803e0f5b70004c5840e800020b8754000c555d1c002a0803ec300fdb88010ccbd4801020819927000714806e02b65800164e0cb400a818c12c00140ba937900000482260800815008ce881d60809deb0007fc82ac08294c70000bc820a41f6c0006a080db8500021c801e08001a540e39080a8080003508004a30595e1003e04c23400220275a000120818595000f6c806c0805a3b0139d48014080004928a8348028,
  0x816ebf000150801408306cb000148807008005d50185888012080c2d500033c80240802ea3000774800e08472810004c0804010000491158c080740ea898002e0800e8f0b3d848024080170f040b3c804803849c001208265c70007808012081ca4700048c80561ce9b000640fe2c8005a08713650000e4801806e73c00cc0801807000b948008080073701552c800a08004cf010338801e06be2c00660800dd3002c40803e0802287002a34818c080164500e90c801208009230287388504122680003c08015d704b458804c3ae39000060ad9dc00420802a89007620800c035dd800ba08006d300eab480420800167120e70802c0801ee306bb1880700801acf1e9858802a0adc34000c782304002c08b4bc002208003ad0060f08006080353300411c806e0cac58003c08003cb0e4e50805a080236b01673c800c29039c000a08284e1000690800c0811ed9000a988044110d50003408023950537a88042,
  0x1df1c0042080dcbd0017d0800e092d07b0000348064088df400246791dc00022000005a9cc408018395270009408000b52435e8803016ed3800b67cc00c06160bc4300138077580003e033484001e080028708002a500740900540964b9f000020801e08070bb00067480461cbbe80014080172701579080700800655098c10808a0376bc00ae0803a870053a0800235b954002440a164004e4671f800060287b40024080007f0771dc805e082d1fd0002e88030308718006e192a4c00b2080008b0ec838802c03a130001c080b131000ee880d408000350800053064df10150d68530012c08000471299b880ea15ecb4007e08001a3022da8836608fb4c001c0911d15000024803808005512817f4802206be5000248c42e800360805ebb0062048018031c44003008003130420cc801e0802d4d000ff080f803b620001608054530021848012,
  0x8036b90040bc80e40300fc002a08191b900037880b03507e8005e6e439c005a052e7800f60809e5f000e1c80480804fa901200c86020893b5d000038801eb79a6400100804643001fbc8042080aaab00bb0880126aeccc00386afd5400100244140020082b31b000aac803c7594c4002a08002f50857a8803a08025190089dc800208006b902d310803008017d50084b08034080006d1e0048803808a86800042032b00012080330704758c8006080094d53b08080d8080002908003370f279100c80801b730181c0804008016450aaac0809220a7840072060fe800b87b23b800fc0bc4f0008c04e7b801d20802a250012fc81ac02dd9c0336088db000dc08443ff000528801e0800a7b7fa3dc800c08096a9000804801e1382e800a208001b703e1b48024044304000e0804bb300922080180717b0001e1e212c000c223db40030080448f00034c8004,
  0x8000e30a69688014080033500554081f2080b983002cec808a080582702b7088040082cd9d0005588074080184902426080482e469000540804807045b98803a0802bfd03570c80420804bdf005a90809803e8000426080159100115c804808029a7004274802201e7e0001e0925ca1000024801401bbb4001608559ff0000f08014080da050001b8813609fdbc0030080023b00c4d4800c0863b950000b480320800167698a2080280804513002fd08048080481d001200803c080017508b518800c5919f00006080016f02ae7c8062080080f005c6080e808008159cc1b0803c08532d5000168805401e5d0005008025730082d0806c080692900024882dc081fae30003808310080085101abe0801410e51800840801b3b1a8b5080220801c8b07b89480680f7e94002298d8280032944a5c00700800c9100312c80c808000df12800c801c1b22bc00300ac47c002608027d1002860801808007cd05f8d08030100003bd8d1f0808e,
  0x802cb70218c0800a080013d083e2c80960803cd1004c80808c1f6f78004c08066730025b08060080bcb7000150802c15eb7800663db1fc00160803dcf0453c080020805bd500472480240800e2100611c803c080001f19e4ac805a91d9a800a20800c9500fa948046080010d080010f024ca90050082545f00068881ce1da83c014808011ef09d734801a0809037001228802a08004b10a08ac8052027480003005262000680800d2b04a27080240800edb15e75880520800b9ba406f480a201a52000320e08fc024c2eee54000c0803f4100b2e4803c080103900244c80120800fd10016108016080142100b55c802616c0a800640800a13a845f0800c0800293009cd8806008001c9227838802c118700007c080259d00076880a20801b31008a0c8356086316100014880583e38f80006080ee7b00033c802a0800cb5001608811608af63300001c802e0803e87063a80812c08001b700e1d8803c080010106843080bc1ca4380028,
  0x3ced1c01d45e129c002821f4740104080b9f900839c800a08000950f49e0800225162400700442740012080055d0800935003229005c08009ad003aa0800c07d7380040080232f060dc88036083381100015c8030080018d00dfd4803c080028d1f4b2c808c081aaf10002bc802202c8980086157a2c0004081c003000f0c807a0821f0d0000e0812a080457f0004d4801e1599f00078080036d6db4e0807ab835f40492080158f00d7a8807216a71c003c08187f7000ae4802208005cf391848804e08013bb000dd480200800595006c64802e02ab1000480801ec5003a20802a08012230318b4800808014d500724c800a7a0508003c080474d0006908080126610002e06a17c0060084ad5500003c81e201f6f000961279cc00b208001cf043bc082481a64b001360800059080018d118bb500360d9a2800540461d0005608005d16008fc80520745e00030080023306a38080e0,
  0x82190b0006b48018080524b03183c800c083bf530002dc8006081ccb10004b080080800883005680803c08d848002ad67f2c00361f1678002203c774005a0803aa504f890812608001250101c484bc3739d4001411ac2c003a0801f0102cbb08008d1e520003408000c7019c98802001d338004003d3c8003808003e51c3c288010097518008a1d6b74008c08018df15a1fc812608008c3130cd0803a08d504015c355ecc002a100001308000434be791002602c37400060804c3300135880420fadfc003c08012c121172c8066080337f000530802a080044302564c802806045c00f09cec340014a1d5b40078082452d0003bc802408006cd002d648192080605f000e1883480800dab67f2988048080164500357880040802fcf0824a0804808004931828b0801e083bbc0026080142100c398800a01e26400d2080022d063630803e02e0f40040080363700153c80b0,
  0x802e190632dc8050108914005a080284901ee50805204f14c00367fdb2000500808fb700d400802a07bb9c00040802c3500ab9c806c272ba40056080f5210007a0808208039ef004f44801a146e18004c08119ad0002d080c8af92400034084f62b000048804401af9000460800377a1627482ba0eca70030401a658021608459fb00006c80865d457000dc080517900be988068080080f009e6880340839a15000060801a0d2f14000a080003d0c34388086066f14000403e7fc000602deb8000eabbe0c00c0082ccd7000064801c085f50d0000e480740804a1d0120f480820869f2f0001f8801416a690005e0bd51c005c08012d1002bfc849e08062ad0211a08010612780000c05a348003208ab9c001c080556700261c8006080012508002cf01f441001a080166d07ced48046080441703480080800801bf7000d00822c080071f70c7888032080856d00025c8130,
  0x8b7a9100006080ae08002a112b97c800852c13c000a080004708000890529e1008409615d300001880621a47e40040080112707b33c800e082c00f000088804c041b20006e01a9e4005a0803c4f000fb0807205e28c01a408003f100df9482da08a351f0000308074063098007e080038b01c30480300a9594002a08004070b7db88052657f3c00c0b34ce4001408005cf020c448088caeb94001e31efc0005a08b6d0700003c806e038db0001e021b9c001208006c50058f080041ee5c8011408030a3002e2080b00800d01049dc08076080011503e6c48026323458013862226800ac51f84000720800a9fae999c814c080599f0043e48048081d35100016c80b2084cb2f0002d080e608005ad00616c814208004a300378082060812cc000a06bee000300806c2b0006008038080a8050003d080101f5f90001808000971812c0808c3a9b88014408071db0002e0814e,
  0x8147dd000f78802c0358a0001c08000bf0fb238805a080082300498c80143031ac00ee320eb000bc08518cf000368844408067ab00f5f080540e6998001cc49170001e0afc2c00a208013070e9df081fa6438f400540803a030168f4803c080029509b5f4801808007db49ba348004080033700d35c800c6e0394001e080ba7d000270804e08005fb659784805a47d5a0000804b9b0001c080161b009258800c03c0000036080af8b00cad48012050250006219d9bc000a0395580018175f680078080017f1aa7088036080319100b8d4802a080046900787880200806fcd002bd8802e01a13c00420862227000138808c026c80004e36b8f4024c081b15b000104810603edc000120643d400020802345000778804808009fd011e58801008003f101e528806c08e110007205999400420800a6191bca880b031cd1800c402a6c00030,
  0x801b31097e90812808011fb0049c08048081a70020e0df104006e0862eff0001d880cc0803f8b0005e080c40802a2f005fe88024027210003c082db35000a088008021ed8000c08e6f170000108094d95d380002080bd190002b4802208009f7032940803e080d76b000dfc800a080001f08003c70768910002080e07b002b24803c02d13c004e08009ef004fd88018081f94300015881a875c228010a67000400a008000bf08002cf01497d00600800ab5003264802a51cdb0007e080119b005934802c0802dc500a6e48052080305900310885f4052e3000ea0800043051d44803208002a100a238800c080046903e0008042c13504004608009890ba9f0803e5083ac0024080075704ddac801e067ff00024080fc9b000518801c302a9000e408001c108003970086890002136d14001e2f045800240520a000d20c3d04003c08002dd006704801608f958004e0800b9900c39c807803f09c002a,
  0x80045502c2408022085344002c3c01b401f0d98504026a08003b920c4308014024b3800880809c2b0005b880660803067000a8c8032030e08001e0800665005744801e08032630048d0801c3408a800500332c800c0040ad8001c08000c701bf008050080151700a7608084080a1ad0016a880d028d748001e0808a5b0002c4800c080410903483c8008233c2c0036090668002a080085934460c8040078804014404029c000608006fd03d38080140800ab500d298807208000ad043f54808e08050b70011b8825216ac9400500811851001d3c80360802a8302d9f8800c10ff700022ba45840014081034900211c80100383dc000e080033b00632880540bbc4000deccb49400222429400024080650b008b98801403e750001208aebe900007480120a0bb800a204859c00700804e850390cc820408046c9000dd480480f3f2400de,
  0x19e3c00240e39f4005c0803d3704dedc80060315d0004c080011b00e0b88050080089f05aa8880422d0ba4000a0800083023a0080180258300042080128f022a4c803002c5a4005406d89c002403873c001a7dd1a80040080038b0176e88032080064d09640480407c7cf4003c0800b7b72a1048944080eb3f004ae4803c08dee4004005703c004809900c0044080dc51004504802a0800dd5043d008028052e90000c2d5b3800200800a7f9ac828801c0800a8b11f460801e027a2c0008070724000a2f7240000804c190002a11f7c40004080015d1668b480500805873005dbc801808000d321466c8046080016702551880020801ad504b2bc8012038870002e0804b6d009e4c8024b19dec00e65687e0005e081165f00015c806008285bf0004ec807a0d30f0011887b4c0007408433fd000038800a08006f10025748002,
  0x840ae300020080823ce7fc003008007e10033cc80b4080024b0191f48054080047f38e9bc800608002f55bba80806e08005cb4915c480a80808eeb00029c80160800de503b8088014080235101b8008048080116f00119080be60d23c027c092394049480d61c0046080003d04a4488026ab835c008209d7b4d000018801a080004f06c3148046080abc50026b880500800377ceb888802e066a44003e081d7bf0005c080e802e830004a4357ac003408000adca3d34801e08065e3009768801e0801f4b003da4801e08004637f38c08050080038b0040608066100001d6b606c80424241f0004208088370009d480040802eb700195c801a08028c1004f3080280804a7d002340808c14cf18003c08ec9ab00001085ce0800cb900c2c480b45d49a4000c025ac400740801c990022fc807ca142dc00480821ed700126c804208001670268e0806208035dd01f18c801887803c004279c34800840300200022,
  0x800269080028301032d002608001af7c51008028180000b5c58f08020080629b000a10803c0d3648002a080061f3c0ac48006c6ad1800180802149001cd8804e137d5c0010080089b0e52e4802c329b54002408021f50038d480fc1d886400660804453000c28801208013af005654807cba16a400086b134c0012080033b0298d8800c08004c7030d608066141404015a0cf8a001160be87a5000004800c02321c0012080052915e428801008005770061688026082f0290001ac807e083c4310001d0802455031800301be6180466080c3d100161480b418c894003ca48014007e0275400134080c1e7000178808a080220f0953bc801e08020e7004588809a0800d010039fc810808b20d500006c800e0802135008de880300bcdb80004080009502d9c0804208001a300f03c803c0800593088af481080801ac9002ab4801a08d680001808003d70224908006080a5a70090c480900811aef00052c8012,
  0x80346302af6080560804111020d1c803408008bd3818dc808608009ef009c80804008055e700ae00802c168d7800120802195093f1c809a0802d430006f080382a652000b4080069d006d8882202d8118032408010f3012b7080680801f7500fda0804c171b5800d45f9ba00066864904001c10647c000e0800985ad9b40805408009c70bb34880641bec10004a0802ec10017e480280800167015b7c806e080359b0240b08028080002b0800047223d4100080800779016210804822de6000240803ca7002c68801815e79800160808233001b54801e0801e170072c0809004a9a00054081b1210009a880ce080016f00b5dc808427bdac000cbd817c003a01a29801b00adfb805ee034e54002608015bb002cc0802404f228002808003a11ad198804208004cd014d0c8080c57674008808592210000e480125c3c70000808006d94d62a080040f8ec8002c0845649000080809a,
  0x4641c012008b786500009c801e44265000fc08021fb05ec08804e0d653c009e0808c6f0006e08046083e78f00012c803e0800cc70434f8804c07be40007404eba8012c0801003011980804e080e33b00731c801208003fb4f45c080220814a350025748024d4ad8c00b60a4318100000880580cdb18006808003d101a6c885580b1c58004608091f30001d4801a037a1800340803a67000c30804e026cf4002408000a395f0ac8024080b9b7000dd48084092b74003008002ab045894805a0801ec10354a880b601c9c400666aa0f00012080243d03d55c80340806dcf005304801e7aef08005008000610a2d48807c040b300164038a38019e080075536f5a4831250ff9800f406048000c0080010f080017504ec01001208005f336825c80020918ba3000028802a080139d050b4c8034405a8c00cc04ece40002080614b00028080040801025021fa8804a149ddc0022,
  0x804483001ebc81a4a76504019808035d508212c82f20800c318da278800e0904cc900001c80361be3e0006001d9e000040801d7b06616880660808a770101c480060800c5f056b80802c04f738007208001eb080020b007a9d005e080120d0011e88024080204709d7408038297190004c0224e80026a77d7c000409e79c0006080163d01ad18800c0800047080033d0a26c10012027c0c004201cc08004a0a95d4003662d868001023adf8002a42dd9400080249c40136491a48049e08000b3080020b1c2f3d0078200000733b01c802c193f1c001c08004a9013d64801a08000c108001b7218cc9002808061090004f8803808002ef01a91880367ad98c008806aa64004a08008f906bd58801863b6a80024d802b000485759e0000a081f1d70004748072c78c78006c2c6fd00008080011908006bb01838101440616a801c8081cde70001188034662d00002a,
  0x3e583c002a0801091012d088006bb4514002408001cd00fb6480240800c89001554803c0802bf90023dc805c8bbc7c004c23558400244541ac0054098d32b000024802a0800dcd09cea08036157554004208008f9027e708008ab17e0004c080993b00eaa8808aa6371c00f0080057702f52c809608038d7038ef880ba0a71c4300000c83d80694d40030080ede500030c801e08004450035e8811005d388006c0800a9f0a573080ae093154004c026afc000e528e2000a0086589d000120803c080068510e018803c6fd530006208000b3016ba4800602996000060667fc0042020e90007c3476b8003804deb80048a38b18000c0850009000100803008001af0687a0804809d194f00001080540802635004a7880a6080137b0c6b94800e0b240000c4080022d640f3881e0080ea6d0013f880120801c7300114c80383d2ac400182d647c0078,
  0x2c4d2c000e08032f301168080220800b03037944801a051f9800c4080020b7708808018080842300117080364164fc000e041ff8016e02572c00701631040012648af8009c19185005f00770f0011e0810b5f0003fc805a080015d080036d042361000e04543c003006314c001208004ff0094c080048befa8008a08003c713e5f4802432ac9c000e0a6fc0001212cd0c002a085e4bd000188809c08006850cabd080b80802fd109d1a080445d6da8003c080415900a5a080160800b8d00303c803c0803e0f000c9c802608000c703a610805a48b23c00522394d8005605ffec001627fd800054081ac5d0000a8804401d2f000f605989c0414080128f004654825e081a0c5001480809c65a6e8000a438a44006e03ae280060085e69900002880040800c91002730802669e654000c2227b400221e86e80066,
  0x2f8e8000c080694f0002c0800608045ef004ed480a803e7d4002e080020b5fbfc882220801945000a14806651fdf8000808764b3000028808a080086903e624800c0800397874f9c803608003fb004370803a04479c000291b12800420603c400f02e5bbc00c64565180126d55ef400a844000c004e080c4c900607080ba09e0a400c4041ba40096030d6800620819201000314804807e25c007c06a29c00060800ae597b21080481ba6e0001e16f32c000c43b4d4006c08000e908002ab01620d001a7182400054110c68000c09400006a20804fbb0009f481500801db300f634804837d854001e0226f0003408004a30287b8802a021b1c0026080036d005d5880a80211d8001602ec8c004e080263f0e763080300800e87017190804208009712cebcc805408000a3080010101ca65001e0801bd70653b8801e92721c0048,
  0x800e752853c080544aa4f8002c080789500df40802420034800100802fdd001068801e21249c0008082694d000494805e01c350000603af2c0056080b705001148809a08c056900005480740e1aac00280800287008ba48086086616d000160819c0839a6f0000788090256cf80026080025100d1848016745cb000a808000d304f500858e1e3c6c001e04a0280032608fbc001c2241cc001203ed7800a40d5aa000120802eb700433c80300987ec006601d8f00006081531d000e6c805296f5a00002b5d3cc0042080cb050001a880180807e050091b8802a080050359b8748012020f5000880801e6d06f4208036027144001e080005908003050b6569002008021e5005d3880360800f6b05129c8054081da9d00016c80060801ec700333880603dfd1800180801a3500a058804803c6b800524a97e4001a37d50000280b10f0002c,
  0x3f4d4002603f5b0007e0809caf00047c804608004490afff880029fa844004608000ad26d1088098080021d56b0d8801c118f50000c080040f00c7688006080015b05a39c809805a49c00280812d910004ec803008001a50c0cfc8060081ed1900165c82f408000a3049b2482d8082f609000ac4805e080061104d8f8801a0a106c00ae0e17b800c0080446f007b288036025fc4004c080a75900051c801404ae4c009407e894001e2e2e880044080201104a3308018080002b08007d30707e10088080010108007db010ef1003e08012b5080c9c802404777400240cf3d40028dc1a0c0012080aae90014d0806c08001910214f8802c080121d006ee0800a177b9400ea08000fb01d83880a4411790004c067fc8006e08364c300029c82e8080730d00d31c843808000d308001f706ce7500100204b4004219aaa8001a082d47b00006480900804d3302d3bc808808631e500003c80485c022c0012,
  0x1ae8c000e0800db70022a080300801f8503d9c080700803103000de0803c08012b5001ae88012a6079400060804c0f000af8800274b2c400041000017a778ac8024134124001e08008154ebbc8807208261eb00024c8068077cb400cc298d0c021a51d30802c00802ae300078882080801bef05bed8819808011c5097398801e080735701d7e4802a0844023000048807e080034700b34c80440801e4d0ba494800a01b0c000200800cc72f4e00807601ba74005008043c7001ccc80349cf84c001408011830041b4801c083be2b0000cc80600800e2f35ba1c8038082270b00035c806c0808261000c048054072ee4001201a4c8001c033de0006e0800655002c1483360f746800a21e64e400160801b0501c5d880bc08001eb00c4d0822808013d900112080ea6eaa9400220998365000018806024d4b80042080251300fd2c805a08e1d000128637cc004203dff80006,
  0x80090715a044802608070c300056880be080576d001d94817c05f18c0012089cdd5000050800c0808c810010d8802807927800300801a3f074568802608006fb00de5c8090080188f01270c802a28bd48005e08518690000fc803e080d951001db0817408005bf169e8882be08206fb00049480049cd3a4001a0800301049c1080b8080174100bac0801a249de4005a7ba8080004080927d001110801ed3389c007e08040a3009fa880122d61a4015c,
]

theorem S0 : RSFrame.seg 52999967000000 52999967997310 0x410400000114500114044154145000455450014515104105104041151414410044115504515045114145511414411554410114105104044111454510104504150545104014054550415405544514115545105455154555545545455554505545515555555555545554455555545555555555555555545545155555545555555545155555554555555555155555555555155555555555555555555555555555555555555555155555555555555555545555545155555155555555555555555545555555155555555555555555555555555555555555555555555555544555555515555545555555555515555555545545555555555555555055555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999966991808 0x0 D0 8061 = true := by decide +kernel

theorem F : RSFrame.finOK 52999967000000 52999968000000 52999967997310 0x410400000114500114044154145000455450014515104105104041151414410044115504515045114145511414411554410114105104044111454510104504150545104014054550415405544514115545105455154555545545455554505545515555555555545554455555545555555555555555545545155555545555555545155555554555555555155555555555155555555555555555555555555555555555555555155555555555555555545555545155555155555555555555555545555555155555555555555555555555555555555555555555555555544555555515555545555555555515555555545545555555555555555055555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999967 * 1000000 ≤ n → n < 52999968 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999967000000 52999966991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999967 <= b) (hhi : b < 52999968) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999967 52999968 RSData.cov b hb hlo hhi
