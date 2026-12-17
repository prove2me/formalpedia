-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065458
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:10:46.199456+00:00
-- url     : https://prove2.me/submissions/5ca72e98-af32-4c00-b0f3-4d31c2f17242

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065458. Every even n in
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
  0x80138b0eab888056080955f002b3480040d0e3c0014080102500415c8006105e50001c08019a90013f8802c7273a0004e0803d0d0175348022080001f08004ff092a0100a408001eb0102c880700800139046c088014917b70003008002392da6d08046080393d00483c803c08b04400aa07464800d8080728f0046d88010080224f007c3880f008000c5268ab882de08003ad01b76483c608004c1010400807823b9f0000c4c643800162757e4007408000c50a38f4801c7452240072080025f076f38804e0800e27039fe480860804fdb000b608046080052900cb1c803c080005305b4ac80060c65700026083d1230001c4800a4afd90004823cb20002a081c73b00027c80260800f6b03c280803a0803d1f0004bc807e0803991002e50802608050b701da1c802e0a28e8001a0a4854000a0800b6500b8e0803808de2cf000050804e080668b00782c806405dec400f6098160008c080079d01ded89628,
  0x821437000cf080060805dfd02186481280805f6301c19c804e080d259003a288036082fe0f000404802a04d36800040800125080015b0c3cf10006082b019000894808c038bcc005e083bd5b0001b0800c08000fb028cf88192080158f0014f481220340f0012a2353d401b6082acc70003f0825a08018f50c72a4809a086e6e90001f8804a5a8594001e081de810000e880400800443082f6880742da21000be080a6b5000c9c802c0802ea30511f4803408025e1102864803c08013bb00cfb4800e0bce40003c061228001626a084003c0801a691354d4800e08020ff0042288060442898002a037874003a08006f1057a80800e0801391003a5480a60800eb92f6fe8800e0800053080023903cea500580800935004af4804e03f39000b6089f4a300003481de0800029488f2880361b992400441add24004e0803d6f013da880be08000f1080028d01451542fa086ec2300004882a808096c1000c88804c08024df10ab2080020291940022,
  0x8000c70ab748801208000f1023114804003dd94006e079f48001e0805d4f00ba1480060805d310091c0802e08d7bc000e9d4d08001e0bffc1d000004809c08035770479fc808a080135d00664080640645a80224080dded0009b08166081275b000f6c82b8080f12100045c809e1cd3f8024a080026b089c64801e08000656ee758801a23ed14002e0800a13005e38804e01e714000215ca480030356a68002a080110b00157c800a5e0dd000e6080238304cff4800a7e6f30008008008a540ec70802208008bf00446480f88cef2400400803db501cc5c801a499fa8000c0b70d000ba01d0bc01924fbd4800dc04a4c00248021af0006a5cdbf400da05d518032a0801edd00b56c814a08005150094408016570e7c000c08001bb33b9c4801281efe800360806e1700168c80547131540014080033b0800377005b9d000408a6840042,
  0x8083d70029f480860809e23000bb0803a080d91b001cbc80380468740010080296f00a3bc800608000971ce3008090080038f0337e080cc08007b51f30f880780805a3b00037880fc1645e0001e0907a400c613e4c80020290f6800788a8d3800360800a4913f17480040802195045cfc804ab41ca0002808024dd022ad080980800eb90044608004080002b080015d060859001a0812f9b00094480421569e00028080024103507080f00a6ef0006e29cf8400485cdddc00280802ff5000534803208001eb095770832886da8000187a619006de0809f2f00581480062651b800142ddfa0001e0800f29002b9480180811be70002cc802ea41ee80006080079d0062048014080148d060e24800a0321f0004a2d448c001e08004cd02c48080160800a994d4b948002082c77d0001f08024080188506a168800408002094dc4008014256ca800120800acf2b134480305debc40066,
  0x8000c101c188802a08001b7080d9c80260877fdb000028801c09e010002008000970243b0803a01bffc0042080079f008aa8807e080327501a96480f2157628001c08001a5024360825a08164fb00121c81980863757000104800a6f4b1800180801d2301f4588090030d980002224e9400160800dd300ea78801e04c74c0006080014b457f2080180801499003870806c08006418135588012080135d10eaec800208001010b27f0808a4d071c004208039fb00ff58801c0a45e000f843dd70020208735cb000144804299dd88005c0809103000610815c02a418001e022e3400040800277080062f00e0dd0008080e63f002c2c804654cd98000c080050960a080806e08014cb000a9c801c08005270053048002080e2d90051f8804e0866577000044801c0800827015f5481260800ab5004ba8807e0800b5d58ea448464021b8c0004a1d96c01320f5418001a08005770ebdfc800a08002c5009330805a,
  0xb2af00058187f20003c080326b062cb88050080f2a7001688801e0800d8d00e5dc80460800a6f036a8081d61168c402aa080015b138d8081e04b7ec00050160ea000f4080b2810002e881bed8ae34002e5056e0003e0c4461f00000480424a2f6000b40393e8002880efc8006e08205ff00031c8010098c7c003044cd3c00020828bc100009880040b97c000020e9b4c004e0500e000068c992c002e09c9780012726ef4003229c5d000d8261800006a080004308001994e762d00300227c4019e080015108003130112510354080050b07ba08808c3a44700040080010108004bd01ecf10036081567f00015c803e0801d95099ff8802408047830019a0801e08066950017fc80520800025080003db3ba4100320804603003adc805a0650f801140800107327a008018364df0012c080c42d0001288336860d1400580801297048174802a048ca80060,
  0xaca20001c08001df0554e880120800329014154802c01baac00b40800fef0017a4801c02a99c0012080063d003138802ab36e8c006208012af002990806408001851e601880120d0644000c08026650007bc80020800de566623880820807e47000bdc800208006470800805003401000606c32c0028daf8a4000208007510607a080b408001fd80d6b8800c08001c9216ca080040e97d8005ab3c3ac01bc05edac00145577f4009c080232f007ad4800408003d10216fc80080800a3100c4cc80300800b15007dbc811a13786002200800aab004f20808a02cb2c006235e0a8000c080018d021fd08256080800f0008ac819a080016102dcd08046b1b82c003c0826cbd000a148008024214003c46b91c001e080051b012e48800c0803be1001270801637164c004e5bcae800505b8538006c052810004008046c70043b0808c334718001608014a1004fa4806e,
  0x8073570007fc800608000c10800185021bb1003406d878000c0238500006080011925c1dc80500800c0700edbc80a281cbe00070080003b4c6140825e3c846c00201149ac003486fe740012079578003e0800d0100bccc807e081c40001ea18cf4000c788d8c001c080031d024d7480722589f0006208027530011ec835e0803c29019e90808c0802263001528805e080bd0d0009b4804a0800ffb006b9880d008128150025088068080a9390019d882340465b0002a494314005e080284900d68080d808016690465f080620427cc0034487f740044080dc7500028c8004080059f0aef3c801e0800a1f244f68801a02458c000629333800060800eb9403c2480462c100000540573480056054524005e2f39d00018080218503954080360809d3d0058a48030060a2c00260666c80034026ac0010408040bd00066882980800133011da885b4,
  0x8473cf000174801208002e30358e080443c4028000644800c012c080094900f7fc803a0800c070a5900809c081e5cf000318804a97a7f401920800af10262d081c00815edb0002108254496c88002804f068002c06724000deb3c3b4001c2b3a34004e19f9b0003e3201ec001208029a7021110803408008c30181f8804e0835071000384800e2441f0000a78e94c001e080004f080005316c6e10072080010f01f8cc8006080279b017af0801e0859bab000054803c4532dc005a975d68009202fecc02560800e17017148800c080f0cb0001e080a4b4663800120800bf500137c802a080cd3100016080040887dab0000a880200b12d80018080109103cb08809c08004bd004330801c08efc8000c08035ef000d20801edb027c02f6036a1803e81298580014080020b0fc68080600801c9900754080041f267800360803217001f8c806214f7f80036,
  0x2ae2d0006005ae500048080017f08001c10672a1001627186c0014086520d000164801608030cb000f608054080429700eec880740a4ae6500001081b60809271007624812a08217f10000f082c6080010f012764829208000d30124e080180800e9501c6508044019e88000408892fd000060808a24216c0062177c08005408006a1004d2080285d8550000608094b500c15c806c0c00cc00fe084dbdf000130804c08000fb0fb44880565ecbd400063f5f20001608037f70029dc801a03244000a2080067f09e9448126d26370003060dfd00502024eac00086943cc00280b592c002008fdcb100001c80120813ceb000638804e04a81c00b4080059f00b2fc813003bafc004250352000263d4dc400660804cfd000b1880340806cf5003ea0805602347c001808123e90004e4800a094f50003c122f58004e026f3400023f2a58000a,
  0x278a3c00720905e800680801fe70455088042d2575c0412080035f021570800c080c56f000288805a08004cf0ff3e4802a080010f08001bb068fd10054083b5df0000d880960830c4002c02e2640268097e6c005014612c001604c6f8000c0804dc9002cd0802025f61000060803e6500db74805a08000f1080026b02f3f1003437d9b800424e23c4001e0805d4f01fcf88098448108002a0800233158bfc800a0584700116080b5a3002c24806c0804e53003154800408462010000e4805a1b4e90002008013df0c9710802e0800a6718f27c802c1bef24003008000b501ecc48048d6115c07ea025d280078159bb800500802653000e38800a080a4c500111c8002931df0001019e8100006451a9400cc08002bd01cfa4802ccc66ec000c08a1b4300001c802208001d32ae32880240f657000140817b310000b8809408017ff01164080c00c27c00008,
  0x8000ef08002f9014ab1002448d5c80022994d1c01460810cd500467880f00805ffb001478804634b3cc000802605400284eb1540054080022d08003fd006685003002448c001e01f248002c0801b6b000950801c1449180078869328008a080048119dafc800e0805f3b008468804e080108700f8ec800c367c4c004c085ffc900003c806c0804ccd00a3ec80061cf7b8008c236990042a072bdc0096049c50002602b834002208001190171c08030272220008407c848005c081937b000220804605a714002608000b508000e3028eb9003a0801079000f3c80540801931012f2480500f3d1c01c85cf4f400280802af10016bc8044020d7c007e0800445464068804e05a284018c08f9e5900001c802e0800557186b58801a080031300f80c80341d85cc001a08000f101d698805a080a91b00061c80409646440012100001da4b4108066080057706dc44800c,
  0x80c17b002bd08070655e90002c080004308000d32f3459014e0810c3d0041348024268cbc002a080000d08009fd1123810084080088304e648804408005e700b9f0812a080022d28086c801e08000c71631a080cc05f08800562efc9c00460854c5b0002108032046c84004c080035b00b63480b00810d210008d4801608e6b0300001882cc04f75000900800bb7002c9083f40800a1302e398801e08040bd00060c804e084708f000330807a0801de100478480040802069008d8480480800cfb00272480020c9b00000a0800de502f03480264209a0001801c9f001080800095017e60805a03272c000a08009f5085c38801808009851517b88006019af400060813919001a1080921901a4001c082d92f0005f4803c01fdac001a5e0a48000608b3aeb000014801e08003a10800527004101001c081fe3b0017b8804a5cad240346080071f02a0a8830e080521f035be4813802d28c001208001e7032e588070d7a9480014,
  0xc7036800680800fa3001cd8800c08002e7595e70802a3c66ec004219a7c8001608004c119ad0c80e00803dab00d97c800a080690b00040880cca8876000aa104644002e080042701a73081280800049d93fa0804008015bb025860857c080021d017238803c08002dd010c5080320ac45c001008011d100fc0c80740811989002864800a04bff0006e0800b5d269a94801c080038f0071dc800c0803ee7004f74800208004c7169280803a01ec6c0044104c54001e08088d3000958801e15aeec000646f600002408000df080025f122489008402861000300832ecd0000508004086cf910000d88074080413305b360809008000c702354080900800df30088a0800c083212f0008988018120518012c01dc80024c7589a8028c080010108003370241b1000602e6bc002c033ee4003608004eb03dc008034080001f080006d6f23b9403c0800e350259e0800c35a828003844b13800248d04900030,
  0x6c8b580034099c90003e08021dd0013fc803626394800520800355175584806e080058106f658802808054d1001ba88014080005304349080041da7c8005408065a10053a080c801bf700358080090500e520841008000110e8600805e080314300240c800e082556d000fb8805202e9a40068080014b2d016c801824b4dc003a080007f0c61b0803c3fc078005a01db1400120800acfa2cfc08018086aa7500003080b008008ad025a50808404d5a800460f8a0c0026d85390000c08000c708002ef046e89001e0801d4b00116c8058080f5db0046bc805c0803e2f00f1f48070080343706a9d4819808017270079a48062491a40000c08002bd13eea880480803d37003e98800c05d10000a6055a6405c6273898011208001a5080021d01b48d007a08002a538873080b8082fe15000060802a08000a70182f480541a639400501b7d2c0022bad2c00002084036f000154800c27778c0016,
  0x80041b44f0ec804e608e48005a01d3bc005208001eb018b1080600805a9d011130803e080089f00292c800a01f2c0001808000a70174f081e0a93ef000120332f4005c0800d0f00674c81a20805cbf00063083800b26f0015404a9b8003604c2e4003207539800422fde14002a0393a000180801b73018d9080100800469005550803c0800fb500232880260213ac000c08047fb00ff1480040c2874008a0d0ba8008a080018d01460480e4088cef700002480b4080017b08001af011e7500200d082c01600236640042080cf19000750802c0801ba70afb0880426f208c002a080114501ee60801e08022b700175c801e080013d2782d880300807ba10007b880240800191056a80800608002390800419015d4d004808013df002cd4800c02b694060a080374f048eb8809e7172d4004002061c002008001f7010a9c8010192b34003c08009a3084594800223aca000e4,
  0x80014b0a9500815001c620042c0802c2f002ef8818e6182440076080cfcd0072008038080062f02a910801e08023f90006c48036083a3d3000548804001db08000801ce58001801c8880022081a7a900009c80b6080017b00e998805805d0780048ca2ee800fe0802e9703136480a604bc3001880800cc71b1ee08010080085d0044408036514464003005ff64000c12fabc0002065a88005a0801bbf002e34805808009ef3ce784801408013ed0022b480c00800e2f1d92c4800402dbac004a6a1b90001e01990400480800773942d54801c3462cc01860820539000c6080120808ebd001a04800e1602e000360b22a40046d50af80434080997d000580807c9f3b28003c024d50002012ff70003614dbd40010021ffc015e080018d0247e880ae06794c016605832000061b0504004a869ec0001e,
  0x8fcbc00640821fb3000084809c0800be10017ac800808455930000c48054080580f008b3c800c085392f000044804603c5400308045b5001a20ebe5400fe3f481001b4080151f003618804a0817edb0003f480120f70d0000a08002650cef7c80140800595054394801c0802221041fac800c08004bd06b274802602ac9800ea0a0cac019215f98000285438700006080050901002c807a080156b00385080240d04d80040080060d23f868801a0d36ac00dc08000ef0512dc81ce0801105006720836805c9b000601240f0008401c7780046080115901b0e480c20b9c6800060638440016080033b083700801e0c8a84000c069cfc001808bbe3d000054804a080327b0040788094c303c000200801675159b8080f6024fc400340809e33009f9c809608008ad031b0080a8bdf450017c080245f002588800c08029a1000be080b4080004924a2e8801c,
  0x11efb0008c080c119000248801c08001c90c4f80805a0800425003654805a1fed38003c3bf9a0014c01bf380292080eaf5000b948006d63428000c0800a2116404080bc0808837000ae880360919477000034800c019d74002e0800305163488803644a8640072719a48002a08034a500378c80963bd55800080800f310029f88018080526100036880a009d188007489a770008e1db62c012e0825aa5000068803c1d65c0011808056890300f0823cc210f800a6080001718c9b4c06e086c979000050803c0801c8b00b8d880120464d4005e0809469007578808408090230026d08164063628010e6101d401ba01f81800a808003fd027678804e7441bc000c1e71ac004a07dce0007e080052f2168e4805899ef64005a1065c000500809017001520810e64cb4c0042082bf67000080803a0241d401980806ff70005dc80e0,
  0x6000002a0e520c0120d771c000c0823f6f00111480160820ec30002e8804e080133700309c8044080302301bcec8160080085f0cfccc814008032d100deec80100825ef7000114800c080208900b0f48044082a4870000bc8018080b393006b2c80fc03a9b4008a080771d0185488070989148009208005f3030d5480160803b9f003af880fc031c50004e022f8c00b60803263002d388064080011559ff40806808020c507e7f082820223e401380803d1f052f7c805830447c008011c35c0016080006103066080b4536538007207923c00c24a9bd000a03f1230006894b940006a0801c0900d614803608003df017d0080f2028c4c00ee024fc001141c0e1800328a731c00a213e1100028080014b080017f00bd6100b60803325026a7c803a0800fe91cfd408002046edc008a04ab280444680d200048054890003009e5ae900001080240804f91002218804c,
  0x5cc200012080023b31b18480068e34900034080477d00214880027c2ddc0024097355d00002c809c05b01c003a1429500440c593b0001608107cb001cbc804e08225c500106880260806859002aa4807208012230042c88046062e2c006608008c300588080240620e8000e049cc4002202a5b800500ffd88002a0800f4d03d004800c059a340006080467f0290c0803c0ed2c8002a080bbf7002c2484c60705480012050b2c003c0800c8904455c800e3a9b50006c418f2800760803f9100a884817605170000ee0800e2700c9e4801a080fa6d004210802a384ab4005a0808aa30051b880180240c8005808025d90bb45882fa17904c001a22bbe0003a0800463866124801e05fbb003da0801d3500525480820800a31331428800813f348001e08020ed00f61c804c0801bd7067254800608048e50039488006080b7ef002544803e,
  0x17bf88005e08003cb003fb4800e08004c70032e08052061314004a0836d8005a0ee9cc003601acc80042080ae4d0070fc82801b2a84003009abcc003811995400c0080244d00088480a80806f2f012d9482dc08010c904847c809608003130634c0801c080397900f2b8803c08003d1080059f0046b1005408008dd01e6d8800c082682b0001508042020ae4005a2144b8005008004550cc6c88030d470080216095924004e08001af08002ab025991002808002830fe100800c08000b3206c5880141cbd40002e072174008c08071fb006e9c8016080025700762080261045ac00220800a7502bb30828205b47c00ea0801979010008802a080069d01091480d208007451764c0800202530400060800ae7001c10803602fe34011a22ce700022081052f0002048006080092b00894080420806bbf000564808a48eaa8005408002dd048480811a08174eb00221483a8ac4964000e,
  0x8006652f17b0804e0844ec90004bc80800b3e34000a1b5760003c0a3db8002055d788037808412730000c883103cb328002608589c70001648016044be0026c080092f02196880361a5f3c0004080cbff0011ac8116080087105f758808a080041901fd3c8016080884300b38880200cbc08001c080002508001511574d100440dd818002a08004490800737004d6d00120808207005cb0800408005b30281e8804208000a308000c556f67d402c14137c0034082de53000054801208350510000c080420ae0cc00364061d0007808b56db0000608006080921500045c80900f071400780812eef0002c48050161cbc010614d078016e0800071080013934aa6d021e08180002740a11a8006eb78d4c00586a54ec009c0800a970067bc80360800641584dd8800c080028d019b9080140870a0b000028800a0edc9c00021600100010080075703bdf08068100001d78c6e08100080006b031b6080d4,
  0x13708401a87be39400260814a13000140803c05a2a8001c08001012ac630800e021ca400de04a7e8045608bf909000034806c080229f00532c80064aa9c8008808002410756d8801a08043ed02f4048052086b8df0000c080247048c80078080018500b2f8803e0804bd9017c8c807c081a20d000324801e0801a05002e088018080bee5000888800211d08c00582312dc00785ebf5400060800e27002a4880080814e610003b88006085b6ab0001848036080285b0045508016080759d01128c803c08003ad02eadc801a0760e8006c08004498879c080a249c5dc0274a1add4001a0ea020060008000df0161208018035b90006a0801d7103e3dc803c080f4a900030c8026080183b0134a8804ca9f200001209459ed00002480aa1928f8000c5061b000908adb5000040811abb002118804205280c001a098fe4b000010801208855c000a08000c527f3188084,
  0x81a7d700132c817008001330428748028080009d01cb9c80780817fad00021c80441148d4002e040c3800bc087435d000020802e1e528c002a080176301c6b08020983510000a082c531000804801208001370293888066067194006c0e7d74008a08844790000c080381eb210001e0837aed0006ac803a0818e030004e0801a08004550067cc801e05bd300010086b00900003080420802531000ec4801e4a7270005408002b30ea37880268d8da400ac59412c00500801fd300144482da218bb0027c0801855000d988348080135701ace880200d8188003a0804de10012fc800cbee5640014081cf9f0000f480463f1f98001e080142100a4dc805c04d0ec001e080005930b7988004080e6b70008d080aa30c3ec002203b4d8003208013930089a4802a08045e3035aa080043385c8000e081bc71000254801e020540001e045adc0030080074597165c80e4,
  0x810d81000240801402138800283ae7f8001e06306c0038042fd400160833bb30000f0804a080107b04790c8030080017508006d900a24d000c08009e301f60c807210000710f3c808028109ef00006098cac00240806c5f00279c8054114ccc008c0b9c28d000004807c02028c01f82ae154011a02160000060801b91000a8c80200800a75176b9c801008259ab0010ec800203f610002a88dc0c00dc08e5aef0000548264080065300480c80261b30d0037659aec4003201dd2000160326f4006208132d9000110800c08085090001b880181e11c80006080f23b000ba480a208001fd0800305008559008a464a74004808025e1005204801201dc9000be103d1c000ea0ffa8000a1000011a8b76c802c08051a70003dc800421adc40012114360007208269bf00018c801a435b98006406b940003c11401800980804255000d58847e,
  0x80048b0a6ad4801cac83840036044088004202b494003c08004e1022164816a0800985573338802e08009f7055fbc800208001cf0be0788016035ea40056185e4002400d0640003a13f9ec0026039080000c0801bc51131088046b18b8c01343a3a2c023a0801777009100815629a9a4002e0f5d78002a06bdb4003018387c0036080a5530002288114080068301d610822a0800281a45814802a080ddfb000428800608000c1014384801608051d3023070803c0804bad0003d880062c75c4005a0802c81000d38802408007bb0cae3080183fb220005408f22eb000048809808002690061b8801e083a157000074808a080f69b0002388096080037379c1cc800608002f5006bc080060807e790108f4800408030fd00b8a48060080005307794c80ba085144900007881f803b868009c1459b0019a2d26d4008208000c520d348859026d598001006a7e8000c,
  0x8044bf022974804e08000c5012b1080184dfc40001a0804243046dd4800c08002e700ab4c804e0800cb301de48802203dc4400080801d4b006494802e08111830014588002080039700409c803aca6770000611328c0024080c17b001734803208002ab02ac8880227a22e4001e08022f70006d8853c050d8000d29f9ac40024080043f0041b480042117dc00380802e3300060480040df7ac004206cb1001220a293ed000014812008056830003c48142080ab0d000258804e0803d850003cc80a20803991008b38808608089270008a48028029c7c00141e4ae4004058407c00020cbb6000040647b8001a5313bc000a48e6d00032330e8c00c00be409b000004806a08000b516603882d00800fd10439f8809c03a2c0001a08008e104138480947884cc0128483ff4001e1dc49800a00c772800a4192ef0000c08419cb0005788066,
  0x8038a700232880ae04f0bc008610000bf1ae6f080540e3588002aaa88ac004e57c148003a02801400620800fd3178f00802235b35c02601836ac00300b54d400ac08005e705b5cc804a567790005e08112a500024c801a0cd9c000fa4a5a7c033008005cb008ebc806c08041bd013fa4815e0ebe580006107684001c0419f4006e0801639023c7880103ad3b8000202cdbc00280800cf701494c800e08000533104a88064bca7200008082cecd0008908016160a34001a08069df002cb080186ee640005408017e90068c880825f306400a41273cc005208014b7015d98805a04b93c003230de100144082a7f300050880060803f5900046481da080059900288881bc080009708053081ea080016108002c506ffe500481892ac006e686750008a080af33000434801098873400c20cc208021a0805171001644800c,
  0x861079000114800c01c614009c08001df039e7c808604ada0006008005172d0320805edc03bc00080800a630016dc802e389838008c0801733078f2080220532d40024080591700086480421431f000c80fc040002208011450010748056080305500be108040080078d008850806e0802b97032a44801014a93c010460fb2400f4080024b1497b4823c0813a2d000104818a109cc802760809b9f0028ec801208031270006788032080095f360284804e08005db00c0f88058080035508004930099d900a26458ac013846311c005005988400463bc418000803ecd8001e080827b00044c80540c030c7000004801802d55c0222cc72d0008a08000c10faed480100800a39005bbc80f2a7997800306a2e48004c0c39c0005a0802ee7082c148042080045d3ddda880e40802fdd000cc0808c2e302800ae0800f250364f48214080133700867c80c60da1a80030,
  0x8455bd000210800e01c154003c8c6fd4000a080871f000408800c1cd91000d803462000660801529005e8c8024080027700a7ac80920800d4f790a38806c08000ef02b45080c40822069000fd8801803403800a21d4a44001454399402b20802da1055018821608006172c41b4821ca86d3c01c2082399f0000e0800608d2540040080046328d51480188f805c002418a4c4000242aa680046752fc4000c080973300d284801e225978001207470c0030353b7400240d33d4002403d28400720851485000180805410a08800244658d0007e0802ae3002f948048080033505c28c800c4f8bc4006c0816d2f0001d4804804f884007e080016f265098802c0805435000a10809608092ad00b7f48024748dbc00b20e4d38014c08020b9000dc0805808031b104e8108426080067905be3c801441a6f4003a0668580036,
  0x80004308000830f5d2100640800151015018802c089f1d5000040800609478c00400803a1f06f894809c080033507263c80120802ccf019ae8803807f9d800c408001f31b93608404080095f023b48806003d048005e0801f4900093c80023fd1f800720827e53000134802802af2400060f6a68000294d38c003c0dd8e4001c0811ea3000dd480120800035bbe9c0800e09967ef00001c80600801459017aa480ba0841711000590800aa5fbc400e408060bf0005f4800c080010708004e100db8500500800b65b5a1348112537e5804a6080103f1270e4836c06436400120801241010550803a8e83840014361744002a0dee00004e081dba300017c808a11a770000a08093b3001ee4802a4929d800080806b0f002e788016081392d0001a480840bfd6c000808004b1b743dc8046452658000c08299990000908024d1dc18005a1383fc008416d154003003405c001e,
  0xb8d5c00cc0800b7b00d12c8190080179524972c803e1c27c000c457406800202fd1880016095d5400140801ecb089a34803a08154d9000db0803e082a23f00010c802e08000475d24d8800c2d90c0000620f034000227dfd0005a0bfe64003a0800e35012d38803e065c5c00040318cc001e3dfa88003008030cb08539880240800509007f2080743f0da800d00a87380170080067902e978825802f0f803c408008a5178b00817059b220004e0468ac0012080017f07bce08010080008971fc4080420800295020b5c801208114f5002118800e08008bd0155fc800c03afc4002e180678002613baf400340dbe3400aa0800a992530008036080887b000aac802208006a1012bd0807e034014000e646af8000a027654000c270dbc00c608000a708000c11ea381004208048f7033fe4807208005fb0280f880ba0851940362,
  0x304a70004208012d1301014804a08006d90cfb08803408053ab018cf0805a02b9d400240801a8700b694800e081aaad000cc8800402b3b0003e2f3c6c000c03f8bc003a08825f7000078806e08000fb08096c81ce437f50041a1c20c4000c01c60c001c0803eef03420c80a80807b8b0024cc81160800bf503c1308240080015d04dab0801003b0100018625080003625e3e4000c08003591a886c801e08007c90137408012ad784c002008023950a9b14803403329400320818f6d0013f08082af9194001e0800c950e54d08024197f2800180807efb00472880260801c550170848040080086900471c804a08020a1026f38805e0869ae5000024800203f838001274b40c0028080cf4000608052930015d880140800a390162708028080006508004cd02ff410018060690002a0800161012c9c805477f694000c151fbc015608011052f70f0838008029f300445082ee,
  0x50c93c00360800443008338806a25d4fc001a080009d08000c703b261001c08001a52c956880d42c33c0007ca516c801eeadfd1c0208080352d04092c8038083053b00099480ac025cec00182f190c03ec0805197002164801608088d3005fa080440801d870f16b88016080095508da2c802048cdac005808096a10007448032080d15d000118801c100000b08000ad6628e140b44564980032080289705ed548034080025f16b3cc802a0800ab5002b0880240804601017a90800208080e70166ac80723386d80010080035f76fdb8808c080a4d10028f0807220989400460800a570432c0821205ca64023408041350023cc80040804e3700351c801e08003350324f0806e080645d003ea4802a08070390005c0811207674c04766be2700036080bd59000cec8022080026b080041901e181001e1e54cc00063e539800086299980076080463900648c80140830383000884800a080033704fb00801474ff680034,
  0x804a8900111c80a812075c007862526c01ce08002e30800469005a01001e7445dc064e0802159005ce880680829903000c28803c080010d02e8a0800c080caed0004d880486662d8003a09711c001e0821f3b00043880500804adb003598804608000e908001010491c500268d95b000480800fa300ed808070084b9cb000060803ec330c4003002efac00062f28b8000c08168d9000460803ac3306c00c2080070900c0b8805833c22800025bcbdc004c0800aed003edc803c08003731808dc803c081ef1300020480360806221000600804408046790177c8800c0c88a000ca0800089484bb482c00c7d197000004807e73289005b0080015b01a1308048080016f04bea0803008012bf04bf00801805d990002c0820497000458804008242e7000198803c10b180006608083350004bc80089c2054001c028cbc00bc080285107f0dc80420801f9d0290b080060802773000a3c802808003131c07648080,
  0xa05e9c00960a14a0000c080002f08000df121d4900460ab384005603f9b000467bf33c0002080008308001c9053481005a09d440f0000148078080061f0136dc80c69f7c30000650eda4001208f0e690000208034080605f01a7a8802408001a300cf30802a1e74ac001a081b6010013a880480800b2d18abc8801210e32c004608185ff0006d8805c03a430009a08002874bfb6480f0080694f0022448338265b0400460828b97000a208086589d9c0010b8497c0056165c9801685d64280006080001d080049d086e35000c1b406400ba0803ec300116082a408078fb011358806808200b100035880042c508000785c08b0006208008db016634810cc8220c00180ae48c003e0801b59002d8880180230a800601f29e800067e38bc002808011d7002814801e0800ce500bb80801e08000b501638c801421578c00460800af1010ef0803e42a7bc001c,
  0x2509f800420800a6f20814c80300803623000774803e021808001c0b79f00048080836f003a8080860814c39000af4802a256de00034026bc800088ff458001208067910038fc80900812d0d00011c808a77b55002dc08011470029a8805208529ab00018c802641df38002a0800259019aec80d202ced000428932e402b0145c8c002008002e701561c801c08043e7006d5c800c6eea4c0098044834003a38ec08006c080042504f440811c080036d0113d880b250454c00846165540066080189d005c1080a8b610000012083660b00030c80263d54700042080d65500023c809a08007db27439880540800d0101f3508210ba9a5000200335f0004e0800af3001c34802a2240e0003008000ef024b80801c0801273000cd880200804ee9003d188030347a5800ba080078b17bf7c80dc777c3c036c0a6e3c0008022a6c0084,
  0x627380058377868021e458c2c006c2d487c00c40a2ab4f00000c801808006fd02474480660341d00030080013dd826d0801203267c0036c17940001808005e7cc11708054080059324b0e8803c080044902ca9080381719800216080612d01f99480160800d810094f880680864123000238800408000fb04b1b080200817c65001ff0801008001b7027330800c080eef1000c7880260802159008ffc803410f674002a4d74b0000808670630001c0801c080008ba3b0d8803c2f85f000360801073033e34801808011d102858480240633fc011c2f089c02680802e0d00081c80120804be9009300801e083c9fd000084801e08028df083f58803828ad88002a158894002818ff9c003208006554916f08070080064961c8908062894fa4007608009eb00d08082ea08043cf00230c80c40800d79006a2c8066106c080066021dbc001e080132705ead08018080024b098fa0803c,
  0x3d42800020807d450186ac80340800fa1076104808c26d41c001005085c003c080ac09000924802a0801a7b15d3688200080377f0006c880f41a4180002a08089f50016bc800c9232d4003eac733800300800e2f00dfd880940a09b000540801c1904e55880500802881000958803c08557cf0002b08022291da4016e08002a10209d08056083b6c00d04da66c037a1405300046081c7e300018c803208001cd00d60080180a34b00028080009d080035f02e98100620839e6b00008c800401de44004408002a501a9fc80c6080040f03f1608030acf24001ae026fdc0090042ccc003208028d500b960800a0810217000984804408007eb05272480120803e33007360807c0a069801708aef08008406b740002e0805b1f00078c800c0800a390037148066c33d8000088eaad00040080042d093330800e080733d00473c821602156802f402f9c00024,
  0x10ce3400360802a65012fa080460800b1b02298c80aa080224b002e00801c08009770045d8801e234204002a08025810f9c7882120800a39012b3c802a080065b00e140807e1938a4005e068748001e01b804003608000d3051a20813808005770199b0818603672c020a08007e1bd6930800208020ff004cc4800421d8fc004a080a6ff0021b08006608c6c0028080008904d3ac80f0083463d000084801408074b9007784800c1ffcac001208006fb00a4f0801006111000082bb32000481d54b0001054ed90002c080038f00611880540360500280080201b000cf080200836107000550803a0835ec000c080cabb00012c80200808d5f013354807e08501c10000f880c0080018503e288822e33fca4001801cdbc00c0080006b08002dd06ebdd002e0800b0301dc4083020c916c00d208010855017e880160a238df00000c80240696fc002a080ae8f005910802a0805e3900ed848012,
  0x8005e79b1ee480220b1270007408007f70fd5c8804202f06c0012084cc910000808016082a7a900030c800c0800a3d0086948074082093f000074801608002510a237880020199f400c6024e78001e0801d5d007a44808a024b780042080017500a73c80d80811d3b003c14801606640801c20680040300084d5570001a48012743dc001dcbef74801720800f2905753481b8085954f00013c800a04b42000060807f1500065480020469d0003cbafef8003a04a31c00020dce20000c080026b08003b300a32900f40800955015ba0802408011150cb388801a080094d0df7b4804e080065500de988006030fec0018080082302018c80fa0800607042b8884c801eb28002608018fd01e8d4801608004bd2c89b0802a0288b4008cae3554004213baa0001e0f1c84016c0805341025494806801f1740018080055d08007b5003545020408045e303bc5c80160287580026,
  0x800a6f05c25c807e0807b3b000270808604f7b4002808003ad4ef75c8074c8c0a4007e2a07f0001c366c78049a1b2e340028085355b00021c80900803f3b009c3c8012081f5d30001b08092080111502ee4c80ac050d84004e080038f3c394880de03d89c00720f0648001e210924000e08000fb010dc0807e05b3940072080fc9500512080181806d0007e5504a400460801d95004f68802008018c1006928800c627f7000240801df901b518800a080373f00b3ac804a08009a90d83a0803a080028308006f10095c500b6084d44d0000808012080095981dc9c8028080009d01c32c800e08000a708001d306a491002208080ad0032c4805c08314bf0003d480e4080759d0003bc80a609e22004b008000830f1380840e08040f700039c80021986e0003a0815b1d0004d480143ba7ac002e08002c51387f8800203c9ec000a080006d093d50805c083a991000128800a08057a1002f34808a509f10000e,
  0xab2cc4000c0803a87068cf4800e080022d725da0801c08052ff00166880020802429001da480064058a8008a080169303a36480420800373004d00804608000c101f8fc802c62123c000c1f9c1c00de0806e9f00a1f880d8031d680024080024101e650826a03e59c00340aca55d00000c80727d9fd00038080a5c50025c084a4613d380076082a57500012c801802325c00065680b0008a083ac6700033c801e080044f03300080600d284000422981dc004e0805d7900b7608020081832f000aa0800408005290187c88006080f2b1005dfc805c047ef4000a1911000012080499700189c801409b104000a08016ed0023a0801e0804ac30017ac802a080055d007890800608005db012144800641ae28002408001b1b95230801208001c9112014801402989400041230b4004802e17c004e1900b00008100001708001c10a56e100580800fad005490800208000e9cb47248070,
  0x161d5400a40204ac00d0080017b08005cf015595000208a6e0000a08005bf4651748044080121f00766c8034087131100009c80bad83c1800144fd300001e01b9a400180804e3d007e8c81d2080c691000ff083d4049868024c0800e090049d0800c574798002a08045bb002f3c801008007eb001f44800231bbe0000c044a88001ea99a74006a080454100cac88060080008b080035f091db900240595b0000c080047f1806a8800c08002814d3940803c0cf43800500802abb001f78802ea8a8cc0020080010f8f1904800a080521f00091880322e27ac000a080060700e280805a081193300036c810a0800653011c4880d6078e7c0008080089b014e24805408e3ee100001c80580801169047d84806c0800f43071b7480200800925001fe4821a080835d006f1881ce0841ba3000114804204fe78026c09b5a1f000020805e02d84c002a08021c701c350814608014cb0ca1fc804602cda80012,
  0x1a7d8c0030080880300db2480508c9ccc000c01a5fc002a306950001c08001b119ab98800c317a60002608001e70073f4801cca5b3400a2080d6ed000228808c0838f4d00008080240807879007348802e30993c007e08000430410a0800c475758000c0806a91016b9080261904cc0034083a3ff0002dc80a808017e1277efc80960800829010980802ac760a4003c73038c007e080254b0ef9e8805c27e50000700800053080009702cca1001246589400a8ab68dc0030b355b4022a0aa8da10000088046080f8c9000e04802608011ab327760804808142b1000d30803a080023b0e4a5c803e0801345105160805837ce9002b43639580222080014b00e2ac820208021fb001140801a0801a3f005df48022159c78004e08000a314319c801408d2d09000064802208017330e9640803808091db000d70803c0800347005398800c080285101474080f0096ee0008208377e700033c80a8,
  0x84096f0001e4801c4ae59c0042081c50b000a98800e08061ff005cec802e08005fb0adc4080860801a050039dc80de0b2cd800100800013392718835c08001a508006b900fe610264475048008e0607a400b009fc7c0040082ae11000abc801208015c10be33880200806a37008a088028362c58001a080fe7b00427c80ac08006cd0a24748030084d8c004e08034f1037f20802a0800aed004d1c80b6080007f0d82e0813208000a708000c706460d005403b594001c3b22fc005408004cd2c157c8012019cb000024fcd14005aa40e58000a7624d40032080254300e620801002a300000e080773500118c801e023c68007c05991001820c032eb00000484b00800685007c7c81da0a3cb8007e080115f00194c800a080494502698880120803761014004805a504e1000480800da30cf96080063b1a14002c7b7aa4005838d84c001408006d300228480584dae7c000c,
  0x81ef3d000114804a0801bd90051e88060080080f23a8a88010635cb800a80800d0f2792588050327da800e237aacc03020800a6300d97082ec509b68016a0800d1f005e0c800a08001919fa350804281ad94000e08038c50202d0802205c5a4006e1392b0019608571c0050081e5cf00009480040c5b7400020678b80016147234001208001b16f3df880140800061080065305c0810030080041908005d1003fa1004608001c1063c0c8020080018d1a1ddc804e08006d9274988801e369b8400a008000658f112c8072080049377848880089de7e803ac256110017a08000970d491c800e0809df1001fa0806c080e125002738802801d8f800ea0805a7f000d8c83bc080d177004394801804b944002e0805a3b0014a0801808008410542708074080fe4d0002f8801808005a700e608802808026c901369880180806ee9019f688002a7137c000c0805c470087f4804831123c001008000ef00f4ec802c,
  0x8019cf033e2880120800cb5060264800204ca90005e0865f71000024801208004eb032a90800808001cf00a64080c0080177b0482c080700804df9000720813407b1e801180f757800f80806f2f00327880fc04d4a001d835f1f0005408cc2800183ece380008155f1800540c60e001660831a750006e480120267f00050080abd7000f5080309a57300046080098903897c805c080019104487c800a0ecec80030160e480348080078d0020e88020080e3c9001478803614069c005a0dc5f80030081174f00033880581341d8000c080026b18cc60809262756c006a08da909000048806208015490153bc801c080002f06f66c807844cba401c47cfe140082080038f1214d081400825bd3000c7080420800f47001cc4800a06a038005a1885ec002a0ee110002a91425c003208000c5013888800a080061f0c98f4805c0369940028,
  0x817177000bd4800a08005ad2303b8805aac24ec001a16f7c00024344b28001c080071309d5c0801a0804c5700056c801008324e300008480c6080224f001ce08042080db1d00018c802a08008710053e8809602ed4c010203f708056a080015d03f7bc80146f4b7400a8080a283000764803402799c000608005114350a880d20809eb300030c810405cddc00480e352400246b591c005a083a11b00016080400800c2522bc60800806dab000c608001a514ab9c80600804de10076b480060800419011a08803cb01800000a6635dc002a08059b300f0488020935518003a08004c701cca4801208003b30800641006cc1003e081443b00175480824b8dc000440c212802880a4439100000881806011c8011a0800239052afc845638c068002e0800053080006d02ab3500120e22180018080e2750025c8801aa165dc0022080010708001250262e1003c255108002a0802cb700063c807e,
  0x254dc01dc0800133120c8c805e08009596abb8880420fcfe40044085ad630000a48010056c94015008001a3013d94800e0800925001ac0804008009fd0564c0800e0803a1f045334803012c17c0130080049d8a6dec818608000ad08002090294d90360080040fdabf98800e080b76d000c4c80420803307000e9880ae086a3f700002c807e080025f08004b101ace1000612679c001e08078bf000538805e665ba40020aa88f400461dd210005c05e288002808009a900aea880141592600094080dd87002f58802c7e2920004c08566ab00016880200291b8009c01a750007226b6cc0102bf73680028a462f8003007fa28001e080dc0d000114800e7a3a2005e60800a67125c4c804e080406d015978805a080009d08000b51ced1500cc3caddc010a080008990b7f8806c025d80000608008a536769c803c08010a5024ac480940816d77000114802a028380003608028f700126c802c,
  0x802ee700b2d48002974db000820800ffb011e44804e0803ba502d870800e0804b49001714801c26274c00264dcfb000d60801b37000a2c8320a0e7e4001c020de400b00800095080033503100d001e09fe10f00001080f608cb24018c08012fd025c9c803aae37f800563a570c02520800d69001b38800a086051b00006c80027c5970000a64da84000c04083c0012080001d080024b098581006e085d98b00008c8004c5847c0006080020b0f0ff0802608470400160a85e800360800cb3036324800635e9e0000c04744800ba080045d005664800e080207d000e7880a21fb07400040801877087a2c84146408b401100268ac00280f95f4003611e548003608006ad002e8c800208025cd016bc8803c080cea700044080220800083181d648050081b8400ac0806fd7002094800e082b7cf000958802e08000a7080013d139aad00f25b2068006c01a630009a,
  0x8003f5026484800801b76400841c65a4000483dc24007e0b4738006e2240bc001e08076f101afc0801c2a43f8001a0e98b400780ff494011a053cf00034080476f0016688242099d7c011808026350311dc8026ce80b80034080006b021de0802a080018505421c80500808c5d001c9480160800655009540804a344f8c00100955b3300000c80b48a129c018602c23802c01a4d78002e0a269c300000c800e08001190282a0804008001fd09efa080440801b65011198801e08078a1002b34810c080041b26435480ce080004f0d1348805a03179c004e080122b0224f8806a08001b7067cec81e2080d4e30001408156b52cd400240b4a7c00040815aed000804801e56c388006e08161050016b481420801475004ff88212080074b00644c8012081eedb001760814a0803dc100115c8052340b18001e02f2a400240503ac006c3f33fc000c,
  0x80019902145c8114080001f17dccc808a080059f0065108074080b8130002788054246ca0006a080015d080017b0250a500c80f7f0c0028081054900063c8002081808008e09761d300000c80240808c3b002de4805c01a75c004e08017c900f650803c4c94c80052089944b0000b4800208041650024d080c4081f7ab0000d8804808005779384d880f2474074003a08047350079e080140800b5d1010f88054080202916b3d080960975ac0324977f3c01f6080001373bbd080020b8a359000004803006faf4003abef8a8004a12f8ec00d80802911004e7480a0341394004292e83000140800e9501635880ee28a37c008008033a100a9c480ac640644002016b72401081aca7c0118b150340014084872500007c80340800059080010f058495005017fc1400400804ded031d34802401bd1400c204866802bc08008f901de8081020792cc043e0450000006,
  0x82dbf3000114801e0816987001fc880545dd290001a0800481054644806406bcdc010e08005cb0ff5e8801e2a278401ec3b9fac0086a3ecc8001e087d6c300005c80420801aa7000938801208001b7810764800caecaf4000408145c900066c8050064afc007e080004f05ed08808203dbe401920800eed418ef08002080644f01993c801c0804813000fe480aa08015110023c080520800419007254807408005d505a80c83ca080003d7d1ae080683f5f900018080380b0024a08070080016f1098c08032080561700a564800461d8a400060355980072828294001e080f4db0003a882540800647133580809a080359b001d348018065304000e0802753002b00801608006bb0233c48026082a76d00042880de226afc011e08120e9003ed08048058800006e0826fe9000d7c8078081ed130002fc80240b8dd63000004800c3a69ac00160800b1b2fb0c8810e080e55700339c82e40800c25005684804c,
  0x8004b107a99c80060972500054131cd800400800be90753d8808008008410038688004036ea000063b9c64002603ec1800060801613005a44807c0818a3f0000cc809c08006f100540c80140800cc700eef4801808004e100be9c80ba2ced80000a03ae3c00b40800f255ca8ac8050752684002206c7e0007828d0d0011c0803fad00222880dc08001df04c7408230081f8490010a0817a080a32b003dcc8118066a440014080644901a914801208000c52d97d0805a1cc8a400360800737050b10803c0894da500005880be0800305017a9c803818d0fc001025569c002c33aeec000a6857a0000e02bb5c001cac4acc0012080e4c7000378801a0823ced000b0c8036080049d1ed0888022025344017462e944007e0802f09009ba082ba019d1401c2081bfa1000248801008000b508000f10475390006080900700099c8090080589700723c80260800e3b004390802e,
  0x25c57c00100eb0a4001e08008db0131e880180975780002080619d005c6c805285e9f0006606ea0c00080807e0100037c8070070614002c08001cf0a0844806408000b30175bc809203d57001120800257141b4c828a29135802b60781d400020843c1b000058802808030d70039188014366d300018123460002a08003ad02112480463eb200003608ab835000054805008001e70800851009a8500dc0804f75007b3c8026080129702e990800c618bd8002e0800053ab723c80620aad23d0000088060080321501bf288046155a0c0042063ee8010e5567ac000856ae440042082aa6f000058805808000c524df0880ce19a224040c08001a308002dd04ec25000e79ebd800240800083849cb0800408076730113e8805a08001df363e4c801e0800d01002e38800606e7cc000808704c002e08000df437700803808013eb01b130833a022d94007a0800fef013e588006,
  0x1d328005405fb80001808039ef0007508008030ac000b208050ef026d9c80508945bc00dc2042c404080803b45011814803c125a8402100217a400c2027458002a088672300005c8006081994b0002f8801ca1cc40000201fd9c007c0803d730079ec80900800a8106d974801823ae7c000808018a7223fe4805e0800f0b111018804a0804efb00829480660847bab000118808408000530c22c0802abc4574013208007cf0025a8806408018071c14c08008080097704f4508060080252703a7b0802e08021b5047874808c39d514005821d8e4001a82c1a8003a9b6cf400c008046d302bbb482e403b1c401fc5784fc02ee08011f5004bd881ac0801393002210801808004e1483e808028038af000140817deb0001588060080c8dd0057f88030381868000420b320001e084b2690000e48012057a80005c0800295006a88811e069e940014,
  0x1bca400ae0801bef0008c881c20806317001e4480529205b00038052d0001865a4aec015c080003b080006705336d00460805da9012c9080061680fc00123c4f80004807a3d0002c1b9d5801240801163252e70808a0806f3d004d0480ae08012b5065760800c080144504b048806ed0ed6c00360b5a8002f80fcbd0012201f04c009c3b4eec0030089b5f7000034805208021e501ee708096080832100042c80060801d71090b28809608001a340284c805a999558006ed1ecb4006c08177df000e8c8022081364300360080500808249001a2083901564c0000618d72400167a97180032080201b00136c801613e348002408000f108008ad011a31001881f9000026080138b00188c805203e4f000c208002f507a054807209ecccb000008801001e0d801460801549007d5480724f614800ca0500dc005c080246b001804804e080183b231a908004,
  0x80158f01e0648168083f7b700006480900a0ea400120814bff000388801c08008dd00b9a080200504e0001c236bf8002a0808735000324803cc83f4c0002082e2d30001e8806c08021490130c080760807d3b004a4c80020d8050005a02a5ec001c0281040020082011d0016248064674ed4004e3078c0003c08c8c9f000078804e0ffc84002a01b558001e0822acf00099c80a808127c9000c84803608001af00ed608008080017f08002bd01757104300800071080016102e291018804d1a0003a08135c50000fc801a0280580040b63aa8005a080999500d6bc801408001df45d0c4807e0866200034096bb8000c06a6e00062080013300c044802204aa78003604599c00c2100001f080004366657940522ae0940006084eb5d000078802a0800139019b0c80bc4badfc003a06b2f8004a03ee3400d208012bf040e4080a608010f300b6c481260801a35001998801a,
  0x8004cf1b91a4800c0242ac001e0801b9d1aa9008002052a9c001608099ad000ab08042089d3d900003c805a0246a8005a0b0d2400080801ec1039f04801e176de800f008068ef00579880660800083060cd480340800eb931ca4c803808011a706fdf480340faf1400aa080021dd57d98805208000b301734c80244e792c0074080012508002e3048855005a128e7000f008000ad27d9d081a2080078d00e154826c080d1b10002b4814808f732700003c835698aef8001208001d304c0348010092cf4002c05273c000669eb90002a0807baf00de1c80040269c40036080159b2123588042951b4c005008011ef001eec804208010c1022880805208032d101baa4800608016190015308084080858700b29880122587ec003208000e91b0f4080e20802c23020ba4812001bbc40038080011b080028d04936d005e3e3e5000f2102ddc036408338810002c4804e03031800a409578001aa,
  0x80024100a2fc803221030800d008060cd0002588044080222500452080043550f800a2037aac003008010b10e12ac8024080041b33c5c480388893b4006a08000bf05dc7880661f26e40084080377f01eaec800e08bd68006408019a91336b080f001c8f0001a0813ab700263c815c08858c018c18448c002e0908700024d81878006208026c300338c802827654c00ea08001bb7a6d00829a08358c006632370000683fe87000b4a3bd880012082204b0001e48024081df75000f7c800493a05c00120811a950000f080a20800f5344328c80420803b53009dc88278090b3df0000288066080535d01a6548016080195100af8080320800a6105f6d4804e08021e9000880801c08007eb5792e8801408016450037a08084028508003a081045d002bd4803c0881b6300003c8050080b269006c5c804842d64c00420804f09000838807e0800bcf1f864483fa188e98029a,
  0x811c38001408002f5134410807c080259d012948802a08002691d937c808c080329f001acc800c082d97700020c80ca0284a000060801a2309be74802004aa44000a05e0800026083297b000794803c02dadc00a20801b91007c58801014ba5800200329d8000a0800e3b14ab7c804e162558000c1cb3300032951334005e080052f003f3081760802cb7015afc81000859a8b0001bc819419e01400c40a2e4c00b408001eb010e9c818e04823003400809a8b004f50803208688bd00002c804ca396d4001e01a838004401bbf0000441c028006008053fb01e018802a080095f018dbc800201c850001081b13000480800e7d493e00800c05734800421ebdfc001a043690004c4315980050104168004e08009050a5eb48228080006708000d309374d007825414402d00843ced00042481b00a7854004c283f8c00cc,
  0x8048a100f078801208020b90dfb0c80320ca43000182356c0004c080348b05f298801808f33410000188024083b5cd000390802a37b57c000c2be9840026b209a8003a03c1740098080368f00652c80ac803724005a01cfc8004208009232e8e948018080238f10f6ec80c6080025100697880fe0801df90304fc846608007cd1f0a4084d00916a1f00002080120803bb702d4c4805809756c00061fefc0001e080766f0002f4800e080b41300b94880187d5388001e46b67c0006080550d000590802a082f77f00067c8052080172700580880124b911400120839403000630807208004070d233c803034560c003245c8d80070d0c878001408009eb0a160080a2080065b013bbc8058573c3c011605852000fc2e81e8001038296806c2081b81100014c8066a2573800520806d3f00054c801e082f8a90000a88074083cf4d000350802808007e10101a08024,
  0x806e77000c6480e85c2c14024e088d7800c4080001755b900c04875fc30003c0356e8005c0812f830001c08216019f1c02c81dc7fc000cae30b4007e056fd0006808000d3274c60803008134b7000dc0803c042c98002208001af06a4f4801a08009230221508022087539d000084807e08000fb0627f0803c080413b0044e8801448dff00012081ca8d0002d4805a3b6008002a090bf1d000014804879d30c000a074a60001a08008150022cc80066604a000220629c400141acfb40070078fb4015208000bf0bbff088520800e8f0030dc80a208000bf2d3958802208007b505ed7c80140f343400100805c510004ec80180802cad0007ec805a0cdea800120645540030080159100891c8012082d10000231abb4001645144000020808d0b0002848022088b117000138803608001336ac5e480321fca68001e0801981001f9c803a,
  0xc39754001e08005bf200170800c08005290a1968806c08877c70000a08112080a55300035480386bb9e4015c080144d10149480160fbb080002067244002808008153dde14803c08000970b1dd4801e080107305b020806c080063d0318a8805c01b4d0006619a77c0112080066524af2080140801945006818802208002d701ab2c800c080005902e494804440825402f408008ad001ab482ee0878c7f0000d08034180498000208001fd04e02c8052a4580000540800a63013758800e0802ccb0a87ac821c5b9e8c0006129a7800160835d7f0003fc805a0759180098080062300cb38808208025d902a90c80420800a6f007b60800c038928008408000c5018cc0810a080309500073c805a0ef5e800169c5f7c00366bbe60002606974c005201a250002c249c28006408037f1001110801e05aad400480800509013074804e080101f0010388108080058100ae188032,
  0x8088d300020480020e984000520800443007d9480320b2c389000008827c83bf40016e08108ad0005cc811e6f259800a20802c1702d0e48168a9002c00080e016400763c4f68000608005d19d5dbc801a08143950001188022a08d74006208019b1044e9080520800c41018954803608137510002408078080173313ef308002080180700358480128e539800040800049089e20808c1fb63800600a3198014408081df00464084360a0cbc00a2080002f289710809e08009051bb3a48034daf5ec000208008150ca7f880780981f8004c6ba8a0001801d25001f808002ab9ca5c0801408119330026188060d606a8004608100150005f480540809053000dec803c08002690338ac8068c15b3c004c563c3400140802f7504015c8006080834d000530808248c1ec00c89387dc05b8146ee4002208fc3770000188012022f74005488e6b40038,
  0x8dee9000b20843a0f00054c80d809c95400380bb0635000004801e0800199015d9080063e29ac0106c67428002a086986300009c802408003d708004d5007a9500da080152500450881f80804b250030388196ae3b940086be6c40005206c21c00aa09f66a5000008803a080074b003b64801a08416000100bd00000060800b2d0030fc80540811117000774809e0533b001422ac50402c00a41c402080821f0d00051c802a08004690155b880500bd17800be08000972a60848008022fe4006008004190169e4802e08000df080013902dd210044080007f0b50e8803c6a5aa0002a037b2c000a080024b01240880aabbe61c007053c5bc006208001070800745019a01000a08000e305d084803003c234003822341401366e6eb00018080009d058f80802c0801c4f003718801c05cc10000c080136d001878801a08043bd00055c81f808400f7000134815a0bcd00001e,
  0x803497010ff8803204fe94037608000f11df9e8801e0800295007a1c80200e512c006a01f5a800cc08056ff0004e0821cb9ea58015608028f7031cd4801412c10c000408001991fb81c8006080006b2c3400806837d030003622f2ac00ba0858b6d00007080460b1d2c01a0ad35fc000608073e70051b880b208019b1004bfc8006080031d260e388008080010709b6c880a608006f103867c820cb76d2400ba08024d9001d2080240801c13005128800607420c004e08007574cec50807c2bdf8800440808d71000d70807808011391642c0814e0caac400a8043704018c8aabcc005c08019931ba1d4805e0801db3045ca88024080387d00c300820008006a302e10080760800bb901b0e4802a058a40000207bf7c00361834f00022080f65b002ebc80080f0f1400a0c94e240086038bf0000602ec0c0022088a7df00006082300800035064c008078,
  0x80195b05a3f080a808010030232e08116021ee400700800dff011b14815208014d5014f50809a08029690686f48014039bec00b808002b30f32948042080a4ed0082e0808c08040870181588196080072703771c80d4080f667000994801c97e9240012084013b0000d880c85470780052c8328c01160ef70800eaacd77401a413bd64001e0828d050000e0802e080015d00cd5c8078163074005408003df4f4c7c80320800fb50ce348806a08029bf01062c80500811cf900089c80220807039001830802a080247d0020f48018080621d014f94803e08001b10893508028080003b08000950f25810044472c58007c0807f6d00090080ec080063d00c9288270080629b0072988172043b6c01c226a4e0001408004cf0043b8804208001cf080025704d39d000483469c002a08033670018a880500801ecb004e88802e08ab77300003c8030080326f0034148278087f2fd000064800c0bb57400100804b0d02a3fc8032053710004c,
  0x1f13dc01022f8d88040801f9c800026ef3b40012080078b046f00805216565400aa03d808003a081127f004434805402bbfc003c0800f17001fec804a08002ef007460801825a5100012081361300143c80120862a800540800d79001c4080640802e0d012cd880e40802405019b90819a14ccec0052080013d0577688002080716901436c80ae02798800187849d80024039280001e086aae300013c802e31c968001808002414b0d6880d202553c0180044b1401040c47cc003008016e1102034800c0871ba9000044801e081385f0003288028081c30d00094881c80805261035cb880aa54c13400f6303808007e0800e1d0073b4801c08007c300df2c804202268000123eef74006ebbfd8000b473143802febfb2fc0048080003d4a6604802c02da6c00100806779002634803e0805047002bd8802a080166d001d5c800a,
  0x8017950d5360805408004cd00394880060eca24000208007f70d6da8800a080149f000e4c805c080553d000874800668b33000060800c732575dc806a080683f013830802a080521500075c8026080955d009bf0812c08049df0004d8800c3d5aa00006080015d017b7c8004157dc400240dbfcc001edb06d8006e0801999076fe480463e1ba0028a9f62d4043208001eb064d38816e0800a93002dac80183f39340064256c5c001a080036d06ff208006130c94002e070d28004808f49db00001880440802e93005d20804608064c90025448008080f0bf004aa4805206a860004e4ce2f400a2270d8000142cc6f8003a0801093002dcc8036068f2800120a4c7c002a080003b099900806c0800257008b3880cc08004d5018d508054146c28002494d4600006a37fdc001408023ef09a31c80040c34bc001a0800167aa3570805805ec8000a2,
  0x382f40028082eaa1000aa4808a080b1a9005fe880b0080b0e9001238809c66c2b000a80801db300d96081aa133cac00163157e0020024b4a001a408015290a850880340806b05002970801e0800c6d6dcdf48012080004319ef30802a0a7445100000c803c080fd0f00036c80061335a800680801e3d01b728804c08008e1004650800208002e30cadbc800c0808885000b5c800403cb94007e0805cc90003f0804a080d7bd001dbc800a4fe018000c022290002a0800c8302c034816a080a8370005a88166206d2401e80802519005b7c807c01aed4002c083681b0000f4803c17da24002e190a88002408003d74c770080320e92dc0012080a07900144880043cf9f000200e12900244dc0e18000e0e3014003408015cd00a794803e08080f5004058800a080315d059994802008737c00a6b6dac8000c076b30005608079f3002174805e1bba1806b4,
  0x3e92b00488404ae00064080094f7553b8800608009a301c38c8032933ef8002808000a703f3a8801ed974e4001e08001c10167a0801a0772940072080030508004cf010809005202c7cc00862b427800220800b03005cac801a061420012a098064030c091434009e0800b5125a968800a353d9c0054c5c78400080879f730000bc8052134f580026080314b005f5c800608000df010430801608005a71c70dc804e07a478000608025010192b4803c64b96c005602f78801120800223269e5c828a0818de7000740810c3b89c800145dc880002a69f6bc003608054a900734080ac080001308005cf13b9d9008c0800035080010f2b5d91002a080854b005bc481cc087f69f0000cc81b80f9c5c002408befe7000044801008027af0c6c84801e6b3f7000723719f4005c080560f001b1c8022081de150001b08056080038f080041901912d00340800e4b05ff04806003e52c0038,
  0x800191012d2080740800dbd13b5d881d209288c100003c81d607bcc8023a69e3bc012608730801184239a8001ebe00a400060802429004dd0801e0ade44000e08034af00bc18806a019bcc00440b3954008e080001f080002fd589a10014080a4c500156880581e6198001e13a694000c08325c900012c80540cc65400b036ce8c003623f0c000640800083503988802608099cd001cc4803023dc140034080303b01b5f480480e77bc002c0824791000a7c80cc06e41c04420804e9b00ace0818e03f584008a080033d2054f08024103c88001208044170025f4804c0ac1c4001a080ace1001588802208dfe3d000024809008001a300a464805a08006ad28e8a081920e1984012802416c006c3cc4840070080003d0a8e1c803608148550000d8801e08023450044948042aec4c800080ad8d8016e1099f40042080015d2d5d988034,
  0x42d278003c08006a1007fe0803e08003d121572c80ae08048cd0003088216088aa5b00002c81327ffa980018467b180016080075701886480240800a5706a89c800c0811cbd00011480380800481023dbc801608020e715c2a0802a25aebc0012a35c78004870dd18013208001fd0970ec8074a2b254001804fbd400160808c47005cd082940800409039af8825a1559ec00780800a610d6424814202c760008c080d6c30046a880580268f8000c0800c8359c100803808022390270b08012454e14002e0800407b0c19082e8080006708000b3033e4100204d1200001808000c726785080a803ab8000062ba11c000ca3997c001c062454003657d51800267439fc0004371c640050080a6bb003e5c80f60804b65005578803408039cd00093080140800ac104ed78806c01c39000640805a1f003f4880b40800949007bc080b603465400ee080019912b8f8806c,
  0x80c2b30005c8807c0803c6b034e308014072058054a3032dc0024b87574034e0803af300087080c01e92d0000c08b26810000a88056619d9c00184d84fc001039d35c00260800c9d0071b08006080052f0c9c4480960800fe9061bc88010080001f080004329dfd900841c0b90000861468000762cdaa400141b4dcc001e0811cf50004d0804808001cd0ba5e08054a8bcd80042523654002a080b449007a60803c08001390116a8800c082d33d00077080040786480050512bb800283bcaa8007406df70007808004b17a9fc080cc1cd75801e4039de0017008002ef015b80807279402400ae05d8c00072080074f0225a4840e080002908000bf078dc1000c3e9558001645618c008a080074b0031c880020801cb500136c8004131874000223fc08009a90a7c4003608095f9005da8803c08008dd030e4080480800043057990800c,
  0x800955002a388022019b6c0006058ed8002a01fbe4000808992390000948024080083f04af84802e0be7d00008085427500026080060eed44000a080b5e70015008030080169701272080960e4f3c0116080227f040538801c080002b1a3c10804a347cfc0010080050b3e8914805a064ae80014b39380000c971b48005e08024f50071f480805a5e04034e080531d0004f0848a13ceb4004e14d8a0006e093b1400240814b19000f74804c08001cd016a1c800cc1de2c003c4dc8ec008a080326b07da00802a0802e3700f204804889708400a8080010f0123b480980a28fc001e03ef20004213dd14001e13e3e00022080062f00abe480240805f9500279c8002a11650003009cc70001c0801b7f0527e8800c0800a93015ea08018d0167000140e05180102024dfc002ec1b378000c080169f0696908014,
  0x8004bd03c4388030051438001a0800d3f028d6c80120bb730000a0801915001584803c080aa5900015c802a08016250075f0802408000c70365888018080009d0800107129949005008003f516f8b8806a08002810800511006ded00480800bcb024d44801a0d6b40002e6f153c00320800fbb14db008012af219c0016081f65b00057080a808bc200170033680006c08003a100645882320231540266082bff3000598819601d66400f20800167080024102cf09003434f500012c0800115d567f8803608585b50002f4805012ccdc00061efcb0000408008ef001e18801452baa00040080fd2b000ba0800807fd50008a0228140022080f6070028f881d6165cf4004608010510020408066087f7b7000084800e0dfa080004b5c470000c227718008c0277a001a20960b31000024805616831000840819c930010b881a8033f7801e8302db8021c1796b00024,
  0x8028bd006730801e0800a2103fc5c82ca14ea20062a081b20500015480460800649079e008026d0fe640022086f30700003080e6691b2c00060832f210000b8800408000a70943b0803e63d21c0024080120d05e934803a2820d800540801a930de4b08012081b9b90007bc80660801ad70015c080080800095080048b018471002a0d213c001631b090002c0802bf300b7f88010080115f005a4880241644f000840e69e800a808052ab0154c8800c080006508000c54ed50100d20800ac100cdbc80624f62f8001c05e020000c0814db3000258802a241d1c00560228c8007c50f6d0000c0800aed1e607880ba08000ef02153480140800347040a9c800a08012bf18b028801203333c003e0b37b8040e0896d310000c4801008020b9025efc803c01977c000e029df800163e1b4c00f2081d2ff000688802808bf29f000018810e0a8711300000c80f80ed274013e30ebd00214,
  0x804ac5000e98804627fda400560d66a000360741a40028080636d0006e48314081a8b70005d4813608002f90d4070804e08008150a73dc800e0800257096b48807e02a364000c5985c40060c197a40016936a9800b408034a500ba908026080125f4037cc8022bcfbe0000808012231f88308048636a40002a9b02ac002e0800b8d04281080ae080130706263480e6080e8eb003238820e032424004825e51c0006080002507aaf086ba080010f7aeb6c80320835b80004023fd0008c7099d8000a080260f0106a480bc08071ef0020d48006087f92d0000208024080d62d001078800a080026b01635c801e01b498009c18e0700030080011b097fb080140800eed00a1488016080015135037c80020245f80012080061f00d87c80c608a1147000098809c024fb000460809d15000f9c800e0366e8007808002e3080035f006d29001808b6d53000068806a0801b9d004c448032,
  0x2f4c00000c0803ffd0029b880180800b5d007d58800e806e3c0046080003b080019905e171002a08000492c67e480c6080092b0061b08074080757700059880580801f0d00c5b880960a3d8c300000c843a09d4d2b00000881180807d1d002688804e084e67700023480062d9de0000208016f7003c64801e0802f6f032960800435d828001e34c6ec002408086c30001a4800208008f500851080420893091000074802e49d790006231c814000c080041b0084048082080007102cc10802c080079f0917d8844208004b100a2b4801401dbfc007008033670027248014ac745c000c08198830001dc801c080d397005a3c803001cac400de216ee80030088578007a08054110024f480942701d403a2080e39f001bd8800e08011d7003eb48028080010704f494802608000a7080060d01d421002a080232703b0e48030027b8c000c3691fc001e081258d000788801c06bee000320d2dac00480801da701153c802a,
  0x28ce00012b4db6c00aa0aea5800b2d71c0c011a0948f0031e08011a7178d4c80180817cdd000c0c800e20e7080054102460006603449c001c080245f0026648026da6e700066847ae40012080de00036595b3401001051440098083174700007480060801e4900365880100907c8000e0823add00049480d20e9fc80028030438007205487c00327eae800046080a9070002c4819a0af34000a84c2bb00070034650047608003970054d4801c08006ad29e68c804204420800b608064c7000dac8054095a7f300001c808208002b303f8d08026080492b017cbc800a080052fbb69508012118dac0002ab37d80064080191b04908080500806a87003e2080340861e350000488062504f5c00940822cd3000fb4804812ddf4004e080001d09b0a0800c6b3628001a055c0c00060800abd03be188004,
  0x20e7c400740801499018314805408073c10023fc80ca08422710002888038031cb8005475c200002408010b106e668800408650ad0000908032359aa4007222cd0800225923a400e6080c4a500033880120806fcd00051480f001ba1c019208092990058d081fc042108041a21314400300800617a5e904801e0d7bf800b009578800120ddb9c002a082750f000d1081260800815006b74801008042e302f49c8012080023b0eac00800c022e780054080002b0732c08002081bddf00026c8012080134f2c22f88024080a511000310801c080008308002b31226e9004202f87401380800dff2a858c80c819006400940800fd1004d3481b808a2f3100005c809a08004ebd779d880b602e18c009a36400801401984d800040804c930010208008112f1000e4080f73100029880280800095080021d01fc3902d60806803014b1480500804723004dcc801e080b263001f30800608072d9004d448022,
  0x80014b080028103a14d006242854800b809223800141d522000e40803455000488803401a7900044080ecd7000a2880705f5ba800260826eaf0002bc80581d9484001802f5a4003c0800de700de84802a0802e6f0041d0803254535c0024084cf2d0001f480181670a4000a080ca07004320801202a18c001e08000e53b9640804208043a5008cc4808c1ac0bc00d62aa63800060801fb5053814803c0f96fc001ed808b8001a08133d900052480d004e48c00120800067080035b02db41001eca7fc40110505a74003a080007f08000a39c53110072080060d00728483c608000492311808062080cee700625483f408bac4002c08001670de78480a002ed64009c080040705c6348080080fb3f00065c80401ba4dc0014080044f60b324802406f0740048059aec001e72ecc800660269840016080e6c50001b080320800a630017e4801c080db31001674803c,
  0x77c00007c02c298006c08005fb003750803208000e90800161035c3d003c080015b18761c803608002ab04f2e8809c0f9bf0007c22afe800e00811401003ab8806005529800c4080001d080006b1c5391003caa836800140801c4509a790800a173f7c004e08001390103e0800e080035f24c914801e080051193d47880100807b19013c38802c6bcc50004c080012512c40882be06d344035a08039bb0050e8823608207170000ac804608113ab001290800e2988ec00460824e650001c8800608e27ff0000248044087c9670000c4800a03dc80004208e16fb000024810e8271600042718a1c000803139c001e08001a3018590809402398800080800d8144b148801e4cd804002a08007554377b8801287d72c00180ab23c000a2926e00026047914003c050a8c008a2471780768080990d002b78802e08001b101926c809008086e9010e0c801e0801f9d000d808042,
  0x115a380060181208001e0ec66c00282073e400800836215000044800c182504004e080028d00af8880540fa43000700283b000243c4218000c44847000480683400012525d74003c08000e308003fd062e8d008a080003d73a730804a0f650c006c0d0ea4003c0800f31024fc48096080026907de00806426cef8007e05c0f407c8080004f08003051f764d0008080078d00766c80600806d3100acfc802203b56800980800059735a288018616438000427b7f0000c08b1e6f00007880200800aed01d1988016080253d02b1f480260655a00006555094005a0800af3041c2080166c528c00aa0801073158ce080300c9c40001808079c9014b1080248778f80040139788001ea9f20c000808210b300008c800a2b1e9800140800265006a40809004a96000580802d1d0036f081040ad272500000881020738d405b2,
  0x800281007ff4800a08024df0017888006082315f000894801a71f048000408000530800089034561002608c27c007608023350091c8801e0801d5d0676748032080d65500066880cc081656b00289080240800cb326c168810c080de7d00561080b037d330003008012b900ac90802408042550073a880240800097080011503424100540807f3d000748802a123eb405e6085e06900007880de4c6344009808016e5001d5c804c04610400720308100012a988040012205008001434706000221a523c0038a187540016080db73000240801a0801b47028e14804208017630108e880720816e8300016480280bc874000208850ff000050808acfa30c00546822bc00d00812b9900030c80e0787a14072a0d5ae0000c080254f006a68801238b53c000221bf60003608a6bbf00001c806408136c700051c806003951c005a084f2cb00025880b61fbefc000c01a38c001e,
  0x888b8002e080127d00188480060800b23004140800608000c708001b710abbd002a08006a3015a2080060818d73000264806608000490fe80880663267cc0042074868001e43e9fc00202c908400f40800905004c5c802c0803a03000674802e0296a0023609bf82900001480f0029a040016204d9802180801c2d0c8f48840608001f30800355008845003e983410001608628e1000084800814a3d40022081d23f0000908006080154100461480263566a80018077798007e03499400163b48400020aec80000420886aa3000094802e451f20005a309d2c004a0821839000e788004080178d020e50803c16edc80008080074f3946a881f61216a400020d42e8000413197005f409055801b808002c500fe188070100002b7df268803c0800cbb06a620807e0c25ec0012548880006ec8e76c001e5384680070080007f080015103a7290026,
  0x803bb90194c4805c080166902b3fc806c08869400dc0800409018984810e0a5b4000141e57f8012a92e94405fc0800623003df48004086dae10001bc80a4074b84002e080041b44ca608068a48b100028083b6030006008006080016712ab54800801edf400240805b4b02b4d48046082db8d000090800e53996c00161b5fe8000ecd2664007208001eb26f1f8805a08003cb040654803c0800abd02ac7c80120852dad000118809a1c53e4003008200e700093c8050080023b00c0c4801e554258001c01ea50005c065438001c080064d567660805c02d0b800e40826e010000a0801c4f6d2800061c23e4001a50c0f8000c0800db7101db080be0800b1103e07c80ba0800e7d21bd608320080253d0101e083e40800bcb01ba18801008001d30d5f48800e08003f1005f74806c08537bf00002c802808ba7c001e08060d901ff98803e089918100002c8028080c575002a3c8062,
  0x24914000c0747a400660b74b800ea081265300016c806004dd4400783d1d7404a4442ff401cc0800a1f02094c801a080098f1cce8080220b10fc0026080160f10ff9080780dca0000640801a03001c9880540896f2f00003080140ac90b9000008804c0804c2d0004b08026080ac93000164806a080016f03fe708006080ba61000384803c2c4ffc002003462400423a4fd8006608102fd0048bc800a0800ed500124880180801183005ce880b408008ad0d1bb0805a01f01401b208edbbd0000688516080020b08002330207ed021617678000100801b7f02d1e0801e30b4840002080052f762a608024105f880004067230000c08001af058398806255769c0030028604010688e2280002080107305618c801c02cb7400c001c1dc0026857d80001005886000360804d2700e24480200ed3a4000a082c20f000ae080780800e753046b08006,
  0x4a6b8000c88f260001408020c30235d88076123894001e080229f09a9b0805c04a0680072042b2c018c07f17400940881040182081039900011081f8080045d2da700801c08187ab00016880320c3104009a4900b000a8041220002601d1dc0004080074b76056c801408099bf000b3c800a4469d0001a08007c90026d4801c080189b03a77c8066048fa8001e1537a4004a7c7488001208000c108001074c891d005208002d72407808032080332500056c806a08107ef002aa881e8080d1c30001a88222074ca401a83eddbc00484ac70c00e0b4d8bc004203e350005808002ab4e2b208036061434005c080041b06329c8088080010d08001d319c29d00180811507002f0480aa305888006c080004908001bb0384d10028080013d08002ef038881011a06872400129cde7800080eac68000c083b1b5000100803a0803dab00e1b4808c6a28a4003c,
  0x806ca90021fc80260817f5f001ef8849c08007cd2bd700804a026bfc003c0c776c00240e314c000ac463f800c008b1041000078805c080024b07e3208046080457d0006b4802a208980003608155fb00072c80201014f40004134b2c0006051540000c050d78005008642e300014880840808ba3001000822c08000e508000e9089aa900022ebb8c002a080f7eb0005b080a8080f4db000e00801e040154025e080073721efd8801621e544001208001194cde38801e2e63bc01220802f57004778836601e86c0042080160902ccd880221d60940024080a56d00024c8006080de4f006810800e0e426c000a0362a000240800ceb001e788012080491f0017f4803608000d399d90880020803ee7003cec80a0080010704bd44802466678c0036080232f00981081e00800259057ed080603e6bb000841d392800080800065080047f040df9008a3bdb9c02ac769934000a,
  0x4cf9c0010a0005c00440807ea70002cc80065926400034080026902e338835613727c01547de29c0158080da2300397c808e0f6018005a080030117c2bc800208002cf013e80800a8493840042080b573006138800cd7d39000aa4f81ac001857710c010c03b97c015208007618842d08028080008b08001eb0e7cc100140801565003548800a0800e9b1a2f5c804e08033eb03b1a880500468b8003c6bd25000647f4688001e087d0f90000e4807807172400680800a8505e8648010080006d029b8c8006021060005608001df1c771c803a0c05400036080017b06a74c84260803b7b001b7882180888295000028801c029a60002a3a3f2c000c0807439013f44801203b1f0002606821c001852c7d4001c20d12c002c08010c916441c803c0248b4003608000f1093b60801e912514000c064a8c00224e87180042,
  0x81522d000750828e080024100a704801a02f660001008009718b3f80803e0834c5d0000ac80840800095055594807e08001010ff50080360fdbbc00060903f800180801b7f008b4880780710a800220803b59001efc800220ba2000040800959003888806092e578000e0817cb30000bc803608bb7890000708054027a280010b01e280050525338002a080010f140104801e080084101d308802860aab800140f4f60004e15f7b400d60808f5900394880b6081ec3100085480ea2cc998001608093f7002f1c80680636040006080031300ce9081d80518a0010251da4c00c2bfbf780076096324018208295800f608063f5000bd4810008000290800125112bb5000208018fd0031188096080061703cdc4800ccda4a4003a8c700000300832e030001e0801430e878000c129320007608002e3004d94801290a9b000361382f40038,
  0x80037700bdfc805a0d6ae800980ea818017808186250008e88018022a28000e08e79e900004c8048080059901093c80040800cc7009a14800601ed9800625644f400541a8304006a479cb8007a080086900580c80b44f14ec008e0e9f400098082db530000d08030080011b249470849ed15904000a93ea6002ac5040780018022008003c08068c5001620800c397938003808f3e89000028800c08001253a7ec08010080085dca296080540197e8004208038b706b19c803e080059f09c388805409a9a4d000010801c080a7bf0017588096080043fa7c3f4807e080028312ba90802a08013932dd764803c080040f06ef648050080033509784c80300800e7d13ed1c800401d49c0002080f107002b28805808090e90020b8803c0801d09001a10801a08019cf0044a480ae0802813007a20808208007554437cc803c02a6540030030bc400ae0392b8019e050ae4043e,
  0x800fb501ddc08002aced4c0036058130002e08002691c49f480f008013270044ac80260aafb8d00000880640823c95000600801404b8080024b1c1d00022083cb3f0000cc80548f75c401685e48bc001236ebb003022259d401de5ee63000aa13000400067fc7f000067f6e1c00124532e000341ecdc800720dca4c00600801ef712096c80e6052f58002221c36c0014082a3df0000ec809c8c2454003604ac7801982773b80042080094302585c803c10201c0034080004308003291a3e5d0066080080501c6f880080800fd303f72880120b2a8c0070080103d003b4c817a08003df08004fd003e11000c080630d0009d88018107bc8006c080443f0044d0803c0808ce3000858853c080d177007100808218eab4007e0800d8176fb0080140804289016fd8806a737cf4000608022870019c880201247080030080006d080010d061c89008e,
  0x8019db000c68803a01f91400324a0ab000040ff7380036044b5c00eaa99488002047f6c8007808074ab00203880dc080202d001200845608035a100924c80802579bc00840812689001274806a080011b2a7a8880aa08001e70fce5480a80801093525b74809c080157f20e3ac805801dc64001a08022750086c88024080159b115c7080222597dc00b40804e35001f7480860801d75000cc8800606146c000c01c8a40052146970003e08068b100083c80220800e270069308024080266f00df08801a10c91c001608005c9083f88801e3596dc00140836f8f0000d48010b2c9440036081d3f50001988024080eab30009f080f20805d67009c04839c080134f159e5c835a046d8000280800097116790806c1800007a4ca18805a083ebab00021c80180802ea3050904802c08006ad012224802a03ad1800368b169c001808067bd0003ec806a01af8800540804d8d009cf08078,
  0x8c71c00040d4a9c002c095cf8b00002c8096080115f004180802e16f95c00120801025012000802a38d51c004e0bbe300056449254000c080032958c744801e08005db1b5350801670a34c00ce0801343005ab88024023c0000940800f7f2c36b8801ecf4df40074080029500731c823a08002e702b6c0831608010c900bc1c801408000e3013094802208017f30009a8801a08065fb002dac8054080c25300389c8088084fa4b00006c8032060448007c08000e3012ba0805c08026cb0010e880060803091014a64800c9a2e2c002a08001b10091308028080022d01abe080502b9cc000100d8ae0003008008cb2bbb40805404c18801100b30a801300801b470022088362080033d032b3483f01e9604002828280400c03fd8fc00600cd1040096093198001208007130046ec800e0633880006ab283c003608003fd00ea80801e08020ed0047e4801e,
  0x80004f6a7340804e24b8d4001a08002090c0830804608f8fff000024803c0800ce31523dc80680800371009bcc80100804e95009c84801a08036e3024a1880ee0c119400f6080001d08002bd0f9901004408001a5018d28823208062090006fc826033004c00280a0ab2900000c80926b68a000ba0803bb9053e64806a0800035080003b06100940e60801319000f8c80120800c610022188084082d2000521a35d40012041b6800020801e89053b0480fc0866991000124804001e15c00560739f000360813811000b0c807e080785300081880540804c1b001b208010080061701c080809c08008f900c91880fc080038b08003ad00cb11006e080b28b00079c80581caebc034808006fb01343483ce080431f0055188018180000bb345a8808208000e90603e48054264f54005a532b7800b408000490800137747361001e09f736900000c805008045f7003bfc80420bad400040a524c00020080074f0251808012038b7c007e028160002a,
  0x80263f000d5880f40800071bb10d080b008002a11bd67080ae067834003c031384002a080092b0082a8801c0447300042087072d00008480360802e9704fc8080aa7052bc00d811d21400700801e4d07c34484040801c27060b9c811a080033b00c260801c04c5a8007408a85d5000040806a11cb8c00300801d4100314480c00802f6f0006cc8014080535d0236a4807c04047c001e033ff00044080028302e2f880160801c81000a44807e968e80008612d54c00060803fdd002af88034392d00003c0898fb900004880560800409003cac804623a6300078080016f0710a080b40c43c800140803e290035908018080028d00e620800c09bf38024a100001d1d1834802a39ebe000200800dab0079a08042080b9cb000514801e08006cd0290e0806608001cf00b0fc801c08063e90004748012ae08e80006080cea50001448032080970f003a18814808111fd0000d881400819cc9000da8801c,
  0x7e48580016080177b005cdc804402a5b400120800b99005d708016080405d00eff4803e100958009c08069bb01ccf080fc15b368022c8fe4a002046683b80374080417b02bff080042ed47800080802195000f28801c054c6000b464d028003c080002f04c200804a08013f301816c802808090af00018c803c080005908004cf0320ad003808012371ebec48024080385f03a5bc800635e3a0000a080ed59000b04801e08000fb5c733080180278a0006c080022d127c688056029a1c00ca080e7c5000e888014080210d01432080541dca0801f801afc802400802903008438807e09095c038e46dbb000720803ee101c3d4800e0e299000820800b990036b480060832cb90004208006065f04004e08040a903a698803e08006850083a4805804767c00ec08000ef026fb480220801d23016b30800202047c0016125640005a02370c001208000890421f881e8,
  0x9bf67100001480280407f40014080008302fc74805a081e8d5000730801c04e19800b6087e9d3000064802a07ffd80010030858001a1a31c4019e08000a304c6888046080136900b994800c08ecbcd00003c801e080e695000168803e080080f1ed24480a0036054002408013df0f3b3480020800071332200802a081189d000bec800c5abd3400e410c36401b608005a7023960801c08000c702abb8803c080138b25e990872008006cd303d50801a0800509003f0480283f9c5400ce0801693003650803008036ad0195b0801c02c628001443f3f0000c22d3180058080a480030475b180014080010701cb40806001f58000360800d3d004654805e086ae4d0000488048c0acc8004a080918500059c8024080eacb005554809402253c00b402274c001e081a593000120804803af5000141bd0b800040801d750455a0805c4c5f6800660800b1b05bc24805a,
  0x826833000710809a08022db00126c8036080119b0038d08002068abc0022081f267000b888002080236b018b8c8012080036d19cb8080961202e4004c080094918456c803c08005777448c4801a3b9e30003a05c1240128080a3d500bd5c821608001df0b93e080de080163300ea4c839020852c011808050fb0006b480300801145019f8c810e3c2238000c22bd800080085e8000362bfb6400460804337001ed880420809e51002634802008006110067948034088a607000024801801a5d4004a33e8a800765b42bc000c0ffb640012cc2c70001e0800a9905b644808608184e7000508808a048ee4004cbf3ff4004208596650000a8805a31c104010a034f30007002b770003c08752c300013881a4702f9000389a88e00066326f2c0028d93f14002c05d4dc033a8abf88023a0801ca30958bc800208016090658c08012,
  0x8020c306de6c80260801843008b18808202ef14000281eae0000a01e3cc0008066e1400280202140024d407e40068081cf8500084481060800e1d01438881b2081c361000134807037b2ac038608106730002188192081355300010c816208026dd0693d0800c04b4d800460279fc00260800ec3011560802e080045d87135c80140803437000c14802e080001d080002954984100c00801d9f0117c08002b5dda4007208078d900026880182709880076081292f00038480a823070c003c0801147003fcc800c0802fa5000744800e08019490695c0805a0800b5db165a4809008001750367648018a30c7c0016080008b02e9b0811408010af22e048851608008530069fc826408584590000cc80ba080002508003353e5801004438f368003624b5ac004e080673101c61080cc082f28b000458804008013d538e4588020080188f001108804008003f5024dc88038080254b00485880481c24b8004c08041e70006008038,
  0x856a5800fe5f87bc001e01efb0002a402814011402a1ac0034084f3790000cc806208020ab0cb9f8800ccc8050001602c4e40090084047700006c8050aeeac4002a01b850003603430c00060636c80160029c28003208022e113eba480060800125033b38800a19e474005a01b2a000320830af900086c802a080d48300566880a00863af7000078805a080ae8b000474802c01ef9400900806317024f8c8042080413300bfd8800408001bb0315f087760fee3c002e080130d0835f880060800b4712d20c804e08000df9768c0802c08000e50a8d2880581e62e80008081806b00081880280806857000288802a78821400300800a85001a4c805408bfa4006c080a3210001a480180b469c000808001752784ec80f608004091956c8802203a8fc0032029b1000120803d850018ec801c10e90c000c08000ad04e714802a041aa8002a,
  0x3607c4007e0811015002170804608010f300b9dc8044080096b65af9480540831a9900013484860800757002378805a0800565ce27b4800a0800287080028d03e3a10032080804100024480be450240001408003472e99d8800a080dd890038f4800e2b5bc800182b77b8003c047bc000f6c4ebd40334080625f00c96c8044084b151000034801608e7ec9000018803c08032b302e440800e080063d2a57d480660807e4100a258801c080004f099c608006084079300008480120693f0001209ab3c008418f38400120802807012de0805008007ed0a618080640809ab7000618815c08000a7015600800682b60c00380808411003f3480c008011f5134974800602ead8007e080232f0189c4806a0e7a6800b40805f65002940805a79ba44000897153c0082080003d080011524e41900fe9e08dc061008000c103fa2c801a8dec0800660b71eab000004800a080d8fb00028880240800053080013708aa81000c08007b590c3d88030,
  0x8029d7054edc82a60b9be001d008017e9000e00805aa74614000628f3c0000c4c36b800300800443006428800c0dca30009608129af003d3480c008004a90800593007fb5001c0828d5d000174803e080062b013030801c0de408016a086814f00004c805a0800cb515a3f08042052c24002808000df01656c802a08016e5000eb8801e07188c0030080060d00594c805a0801e4f00df9880780319980002700cb40012080003b086600801c334338003801bc68001c2188e0003203836c00b20804c21000348823a081336300029481bc0802e39026e8c82d82242cc000a077d480008381058002a08006df00443c806c0321f40016080009508001af1f7041008c0232d8001226578c001e0800419005bb88052092db7700002480de01f27800384a25b8005e080b0fb001f4480560800dd3007850802808091f100c6c080120b937c00360339900002,
  0x80bd59000138802c06362000060800a630109fc802208029a10050d0800e039614000a08000f1080033b02d8a100060801a7b000f54803265369000600800d030012b08022187e54001a0808ad10003b881980801e01004bf882820c3ecc0022c4ca40002407dcb8000e0800a1f02c4a48084080007104ee6c858e04ee6800124d173c0072d47a90001808010e7001300800401c7880044527c9000469637140054682a940006082987f0000f08012268bb4002a07c128003ece877400280800d7900132c806e34d59000b4080015b04dab88100080aac50077b8800608022b711fc34800e0803001000b80802e08000959e5644803001bf54003092ef8c000e1f15b80064080003b080016719b781000e08001af080064d00df3d0004110a9c008008050ed0146548016080012503d710808402ae2800124957bc00961ce768006c732300020a,
  0x80029521a12480f02bcbf4003a072888006e01a59c0040057d44001205d6d8008c08001b108002e702008100640800f3112f13880260818ad90001dc804808043b50387ac801c8b8f0c01320f51c000180578d0003808028ed0009e0820e0800463045ccc81d621f278018a080043fcc2ea4803c86058c002c3902b4001819a09c0034069e7c004a025cb80004750b4000785a3ab000300800871b53bf0809ea18e4400182b072400240801da70093c48010d7e794002c080fc970000ec8142d15ec0003608434c300036c8024bb40040032c8651800640801d3f0bb620807a15a424031208012410021f880c0964ad8001c0800b9b5df0f080140800827479d688052019d3400320819c250000a082dc082cec30002c88184080006508003d709d621000c083d1800c60f6aa4005a03a18800c01b34c80048,
  0xc804d8003039da58000c0800773046f508014091b1b100002880fc080025f080055d00ccd10148080003d08008510492010212032dac00580805a3b003eac80540800047048c848012081098b0005a0806c08337f10001f8803808001b1080022d0135f90058082e8b900055880328fd55c001c0801087048f6c80200543f4002e080004721bfd082180802db3000d0080967ab31c009009d84c00100802b7b00051c801208003c7009db0809608001b754f0b4800208003e52a5240804c0457680012081d4a30004d4819a080108500ab1080b808000e50800335026461003208019ab013a8c801e08011c30100c080101363e0000c28c78800540800c412d2be0800e0829497000584805408062dd00276480100800611020574816201db0804080802597003bb88116085bd6b00002c804804583c004c79a07c00300812eb1001e0c802a08003ad008160803e082cb310001ac801e08006533ccf68805a086cd9d00007c800608017c929a00880348e044000aa,
  0x1da2780018080448f006f28802205b9440026087344b0000c880460801a8900549c806208195ef0008c88072079f9400760800335005b68803608001e700e5a48134080564b0072dc806408004fd01212c80062572b0005608017cb01118c801813bfac00ae0800bcb0019488048039638029808031c3000918856608008e15e0b8c80123b8fe80022080b9dd00015c80260ead58000c08002a5048560801e08068d700041c804808024dd000674800a08000590402c08042089544000c35904c000208eddb50000208004080881f0002888024080febd000ab0806c389418003c844c80017408072250003a8809c080003b74a360803e0802e5b0064cc800a0626d0009e09801570000148022080891b0032708080083c92300031080060801de103043c806008eb94b000034818a080166d002d90818208000610800083086fd501da3f57880028080c395002dd88020080157d0246f880660800161080018d026c55004e0801a7b001f4081cc,
  0x8004c11ccc30805447c0c801a20800f251072a4846a08021b3001330815464c248009e6fa93c0016080049d2ad9e0800208043e7000574800a08009ef4cb1688024080005908000655e1281007ad4e7740012370d98003408004d5462600800c0201d8001a0801343008bc4803008369c0006080a4d100036880189e17e800064cedc400640806d730199d48080c4fdb400820804561011040800808002cf026b10801e080016f06c21480ea0801381001be0809c0bd8f801c60800c6100717c80060800727003cf0800c0ed7f800328e30cc001c082d6d700056480261a2e100006080011502516c803c0812bad000634819008086390006fc803605a0c0061e080019157bd24801a10000671b93b0800c083f07d0000b8800a0800137080019902ce75002634d758009408000b306b91080321585f40072080f8590029388012b28af4020203ce4000a4024c080004313a10005c,
  0x89d771000050809403c558009008030550030d88224080044f0646408094080069d5d01688092080127100310c800a08118fd00012080aa08003470bca64805409250c003417c85c000e080061f035c208240080007f01c520c0484bd3100030084c66d0000508016025764002a03f0900018080dbf7000540803ec056840040051ce400147e2e3c00040a169e500000c80b002bfcc002801bd2c00600304bc00f86c9a84008eb6c80800300e24b8000e08022f7090e2c801e085428f00016080ba0f5144014208004450dfdb88546080025f6ddc4c801208d3d23000048811408605fb000030803808029e3008de0800c0800c0714ed68801c08057130020d0800e22a89c003a08a88e70000c0808008006fb998a40802210860c012637bf30003c05c3e8001a1b01c4005a08007db0850f0805a08046d3000a0c80246ea58c007808000a7d86ddc805a,
  0x1b3cb00094080be070027d8804a34852c0172656c7000260a67e4001608001cf080039701090900240802b6d000690808c080739300cc88800a08d2e8f00003c805c261d34011802a2340038080538f00b80c80ae01ff100222086784700003480340801b4107b96c805a0829e150000f0807207e9840026cbe040038a080062f006cf4804c08032cb00147c806208dd3f5000010800c06a708004c3399600090081d63f00060080180800305b6b23080b408029230005e8800208011c300157c805e0db4680104bf6a200022c60b0400d2086b98000c080130d00a32080f00a2e40024201c22c005e2ce3800002080024b19051c801008017f50fc7ec805403f6b4001e080637d008aa88356080021d127664802aa8eaf800a0080187f09ffd8803c080015d05d840800219012400c608007d3007f3080b2141f3c000e0b401000103fb7300020,
  0x800907153da480840516e4003c09378d500003c801e080002b2d000080bc080575f001cd8801066760800442857600012080684d001e148046100004306b0d0803008018ad14805081821af06c00d2080044f004e8881de080d3c009c72b37c0036080963500a90883540802363107fa0803c0800b2372a698805a03486c010a4600a0001605a2dc005608003d7025d3880240605c00042428a74001c589c8c00201186040096080074b002dc8801e099b679000014800408051a701035c800e0805bfd0048288042086483d0000a4804e080474d049828805208040430003cc80b4080457f04f83c8044080ace100055c843601b468002c080f067000340803c0a9408003c181ab00090080124705255080040803ebd03160880484a8ba80012080189b0050948020080b7a90042d4803c0db724006a0809c010028c881cec16824009e0807dcb00d9d080b2082af5b0002dc800e,
  0x801337012b9c804e3e0920015603fcdc01ec0808f9f000194804809d8c400223fb1180036020c34003808a821500002c80100800577012b34803c0800e8f33c84c80920801b6500271080dc080821f001158819a0a0b145000014807009eabf700000c80f60803775028cc88002a7dc1c000401df7c00600b1b3400183e6f94039e0e948000280804de1008bb08048080044f30e8e080022a595c006c034f2400066fa9a800049b44b0003808028d50043c080fa080a2c500048c806e02405000049f6ee800140802543025b40802a08071c301ad44802ea92bd000de08009e30ed6b4816a0e870000602209c00366080766900c6d48072139b700012046e94000c0804be9000a4c802860948c00360801f7510b3d88084163d70004462474801a8080045d447a3880080800a85757678800c019f70004808002510ae2008022,
  0x8013bb05fb80801a0802fb302e61c8082080606b007788808a0803533014d54803833208c025608048b9001c6880620804e9b0259cc80286a647c001430f5fc0078080a5530015a480221fc15802f4080122b008ac080d43088280076178284000e08a8cc70000b0810e6f128c00181723e4010e080c72d002338816c08114a70003f08002a17e5c007c5b53e400027105700070bfb0b000602a723000960801db301b18c80240801e13001bfc80ae0888091000060801ec477240006081af800080801e4d042148802401fe4000600824f7f00010080f4080005308000711f54f90020563038000c0805ced01454080820846e4f00023483ae0de1e0003808044450046f0800c0800d2b01f5388208b33358000cb56fb00056080a3e50001f4807c08008e901899c8014256ce4006451d6d40006080002508000ad43d73101ce0c6834006e0b9d58004e,
  0x804357001ffc8010152cf400f008028c107d784801e29d6d8002c0806997000260803408007cf02c268801e035ebc00140802f29046b04800a0800313018d80801408dce800040231f0008a19a37c001e0800529003900801e06d4f4002a896e5000721e9c6c0032080b0cf005ba8800a03b55c001e0817d4d002628801e147924003c080e4eb001434800c08001df01a9dc80443566e400c4155a3c006205c1b8006c08000fb0127a081420802b27001fbc8344079d8c03340808ed3000e1c80842bd8740078cf5db400021154f0000a0806065000a44801405afbc00420fa7f0006604ebec014803879c000e08045490021588034194cd0000e08000e52175bc803c08007cf95b7d4802a08012291b9bf88016072954000208009fd003b08800602c86c003c08028610034e480466b5e18003208054b3027d948022,
  0x801bd900d414809608eb8fd000020801c0800cf10193c8804e080009508000c5018205000e7e93d00018080ee4f00188080287bb850001408008f500281880d2662b4c00b807635c004290fa50001e0803eb900951c804208035bd02385080301f32f0001a0800329008cec80480802803025d8c809008005c9033d3c86ca0800095038208821c2e01a000200804c21000c20802e08004930b38bc80300cba240020c027a400be08004d5202038803e019e94002a08003cb01fe88802201c89c00029906b0004e080008b0c767c801e08fd2b30000388034092c700002028f8400161655a000300801709001b00808408005bf008268802c080059f08007b50036210018043d90006c8ec0d8001c081646b0025e0800208003a100698c801249be7800c0080018500f1b88066080241707ca0c849e0274f00474022028004608c1b40056080065b00a730801e0ac79c0030,
  0x1e2ef8012e0852405000104813808c91a9000034803a08000610a5528802c080004903a9c0802e12c5dc00140803f910024f4804608000a33ba51080120805d4f001a4c80ba62c08801f40b03300042080024b0288ac801608002bd0d2180801403d4f8005808259bb00043880180816475001038803c080119b0ec70080540802b7b082e488060081960f00058880184fed38006e1a97ac01fe0801f01000b5080220af14c0002104c18001e08165c00d2035b78001e01eb74003a3d92d8006209212cd000014801e1754080082025bfc013a38c3c0041a183df4000a08007ed0044b881f20801f85043af4800c0800a571552bc801808002e313d85c801410f204002801b66c00140816ac300034480160800101014a00802608005e700d484801804591400ba5369f000700800dc903831080a808014590056a0809c06fdf80032080064d0066dc803c,
  0x8000c701716c807e0807075008a608032091eb0100001c804c08093190100a4805a08003fd03543080140f6ab800ee0f87cc000253dbf80018151d38008208f359b000024842008001b709881480440803ec9000b1480167f83c0007801dd30003c08025270038b8804408009852b4a50801e400b4c007202fd70001e08007eb0cee7c80420800355922d50806a08005d50917dc803814d5fc0148080094903bab48126080e37d000330805c080826100023880040800359232290809cd2e29800380800061025f58800c497f9000ba050ac400420801fa501b4d8802e22c98c000e087c72900002080ae10000130800083a8d655407e080410900047880b20800a3900180c81020b90a000842a2b68020621a7b401980828ad10007ac80400800209008d6c809e18c9a000300a9940000a08000b356916c80a2080007f0800511045ee9006608024670064ec804e08010f1011d008098982990013c,
  0x3cb08000a0802add0007ec80560829b5500038880100804b6500c2e880140f53b000220b295c004a0800137012448807003c0480122b3ac3400cc83fdbc0130080142f031cbc82d287ea08018c0800b7b00302080040822807000af8805a03ed9c005a193b300024748f38006670b654002608002e3a5ea1081d8080109d0d87e080322e402c0012445b8800c0385eb8000a1b9f9c004e080235904b348804e8e142400386cd2bc00060809203004f10807619670401140978985000024808c48826401869e81480172b250b400620fbb70005a1acdd4007e1a2c40001602bee4001e5de5f800aa0806a69005c6c803a0813379000ab080189e1de000980800655003b50803008005931c2710806a0807a1100108c80321bf8080072080082312943c83d0083f7a3000114801e080018d0186d8801e,
  0x8010af046e9c80980bc504002a0802c690047d88006081d98d0008d4827a0445c801e008036bb00040881bc084a7cd000030803208036b90454f4800ab15658007807e408008608003a92f6be4805a0343b800840802285000680800608bc38700001481ae0803d7903a36881fe0b223c0048080068300fb64803208005990592e8801c04137000260c337c001e0a26ef5000008802a08002f5008ffc807608085d300a158801a04e43400640800977012ef480bc080041901801c804608005951a4c48807a0802683003bbc8006080359900237881f6426804018c8b8bf4002c08006df121f7c804208016d90f4b88802e9f35f4001ad569e80106161514029a80d2b80122080098900349c81f0080ddf5000684801a080077902a760801e0311b4000c7229cc004c080acbd0001ec801415b35c000c37d14c00300804ffd03632c80f4080166f00129c804e08001b119b090805c,
  0x80214f00e2c8826408004632eb4e0840408002c5010bc88052908db4007a08107cb000380806423e908001a08030bf06898c804c0575c4004a17cff800340800101012ed08030080137b071a90800e0dfc54003c0b0f840066080013908002b300bbf10078289cc0001c0802011077b98803808007f7235c8880485a6608002a25234c001e934258000a08031990309548026160468009008000e508006d9012da90030080062f01b7288094269490000c2f932801dc1eaca0047e080e8af000f6c80d2139b00000c0800a81026ef8802c3299f00012083de4300005c80160800a6f1308c080380813dc5000190800c08029d70bf168801e06e74c00940598bc000e084600100005880280801421001c08801a08000b50e1884801823261c00a608022670008e880621dc0140232080055d008f70805441e338001a0344a400342fa83400141b4a9c001c,
  0x4592e0006a2bb8f4001e0800c0b034a10804408020a1000f58803008002651ac72882aa104cac022808243af0003cc801808036310015fc800e08015d700168880528e0a04001216cc500048080139d179e2080140801ff300371880420800fe9002404800c0800199036674801008001c100a0bc8020aded8c0018621e3c005809622f3000024805c080033b00efbc845a080285b029df0800e1be38c004c14bd0400064b17d0001e081125d00018c8044080c9d9000f0480840800eb90443448028080010100decc8006088a961000078803208001fd681d0c808a34d57000ca02450401880801bc500436480a8080089b0094fc80960800ad956b490805408011fb00aad8800ab929740054080065b41084480d40a443400460ee9080048084156d0000a8803c0800871414b10808008037f3019370807805a820010626c2a4003e05952800180d81b800820801e01030864801e,
  0x8000e308001750136b9019cd19f70006608001eb00d59c800608000c10c4218803c08015432119e0800e032914001c01ea14000805d1fc005a0ebb28002a0800aa922720c807808bd841000064803a0805b8700ac5080540800f4f01e04880e60808465008f248066084cdbd0000b080100800acf0022b08048067e60003e080a03f00083c80d2534e0004ce0803bd7010714800a085e1fb00003082d80bd0a0008a86a704004008007450c4adc807e0b7ed0000808000ad0800295022401000408007cd04a7a8804e07d2440018080029304c254805a06d1e800140e4b300022080025908003cb007af5001e08004d500aa10802408001c100e118801e01ce3c0036080025100f420803c080015d02d4f880c003bad80050b29cd800660800e6b09c2e4802eb5eea000063a563c0006080027708004ff00b1a9003c0801c13002c10806608004631f58ac80020800d3f0061c0802e043b8400260346a8003c,
  0xcf35400e402cea4008c2ae684001c038f7c004a069b6000120395d40034080178d006fe4801a3d05e000720944f3500001c807e0cda00002a068bf4007e080080f0101b080820a0914000e477650003a08005957f9d4c801437605400ac087054016e080011b55aac0803e1d985400122990e0003407b318001408075d10005f0802a0330bc00640802cad00444c80020a0bb0016c0382c8005a080afb7002fc48020081f49f0001f4800c08b902f00001c81d40800175080031300c04502ec5cd0540032087f4b700012880040800de50055e08014082d4610004788060355078001808023450111b8804e0800e17031aec80dc0800ddb0f03fc81340800d1324cdac801e08002090800239058af100520804531015a2c800e36653000221cd22c003608069b3000360804808002dd8c673080240800049040998800c0357300020080025100cbf08144,
  0x8003e501c6708018b94640001e0827683000e6c801010f9440042080009d08c46080500800e270053c080b202751c002a05d31800540800fbb507960801a490bc4000c7d876c001608092c3008b9880e608089ef005bac804e080079f001f00804c4c1c2800240815719000360803208d885300005c801c20922c00020801021229d8085b0081dd8b0001e08020040de0008208000b3045aa4801208000a308000ad064849002a080023304d6dc802a036cf00056b219fc007c23730c0032358fa8007208010e70be714803408003710233ac812e08046390357e080340800f4d000f1880f0080275f02176880e4081a0a70016b0805a0804be900d224805c4e8d440024080025f01237c80480b5eec001c080013351219c80a40800a8b04165c811e0800737002fd0804e9cbdfc04e2080109d0017b080de0800d8d47444c8012d062b000540800751007538804c1524f0001401b1d8002e,
  0x2e25a8006c372790001c0412f80032081b3ef0002bc801c080003b080004769dcd5005004e2a4013008067bd00276c8024080144d0038c4804a482fe0007e080c3a7003254801608fef8003605f97c0024ab6f6c00020801b41000a4080f68a70040070082a3850001a4811008024d9000664802a03dc00000a14aaa400aa083e63f00024880a00805567000c1880560802273027434836a080078b0051a88206080037102fb7c80240800dab008734805a5677700042078634005a080f44b0007d88012395c44000a08003df04d0a08078467d9000060800acf153bf480c002aef400c608016e506b1a8808408038dd00d110807a0c6e5400240800607052304808e0807a23000438802a01fb2401c808026c900071480560834291000058801e0802cef0570ac808a09e473f000008800c085c18f000200802e08002dd00675c802c037a2c0646080002f08000c710cd41003e02b334002a,
  0x801253344344801e096352b00001080a8080005307a8c080280804b31000330803e0802911010e1c80b8083f6fd00018c81d0080795d0145c480340413f4003608002e708fa30801a0808a77007bdc802e080160906ea008062056f14002e7f6aa0007408014211a4208808208008c31a4ec480300801127390c54809808002a516c6dc82da0802c4100195080f8092270100004081388cf05000be080f5db001be4804407f9dc002208000df02824880020247dc00420800097092180802a0f7dbc00280807b3b00824481a608289070000d0805e0800b290e75c4803e08005d540d968801c08007db00c420808424169800020b9bdc007608003f5019488802c01d5f0004207849c002a0a6c9b90000088028079728008a080022303e10c8194081003f00162481665926e001047f647801d2080319100150c8200080de3d0004c48016080cf370049688038259f48000c0800c0b0017c0808e08003ad0dd154803e,
  0x7541f8001e4b92a4002a02db7805d0080051b002dc8800a08410d10003fc801e080800b00232880aa032f1400521fae20007a082ef5b000214801e6ee750002838b6e00018046c5000480ec9a0002a0801db30a6cbc80060810bf50009c0808ca5cc0800ea8863ac01860f9938001c0807e6700b4f0803c08005cb37fb188018ce320800fe080299b00200c800a08004c7028d58801e08018df0571a4816e19c740009c080006708000a35cb18900900800aed00a3388030080c1090004088008081b919000668806604fc94004654f660002a08001610d15bc80c8080010f02195c80186595ac000a0800d850014b880b6a48d14009a0cf85803f809f12800180fe368006c1ce22000280801f75002d3080140802ccf058ec8802a08b7cfb00003480040a824c00d80801faf001c44803c20d72c003253918000549c48c80006,
  0x800443004fc481360d476000b601eeb401fc3339fc005a0301380030084c93d000108816801a95804bc080017f012a20803c04b618005c0801d8709c4308006080199902b03c807208012471f34008030080003d3c8f2080300800397007ac0804008008410045c080024ad3f4001c020d0c001ab33d1000064f9ff4004e08015b50c01188016044094005608006cd342f108184080064701177880ae02931c0056081961b000ac0802a080b7290083a4804e4fef500010081daa3000e70805a03063c00080814c9b000de480840800989148e2c80400e2a1c00360802ba3020f28829a0357e4003e08093950004d8801e074b94009a08352df0000a8800e08135e5002744801e7cf780006605560400580807ef700a29c80cc7d2f5c00e60800151011ce0800a0801159014a0c801a9021680042036d4c00540da89c00040823b2500006c8026,
  0x9726404fe0800da30309f8800a0800287018eac802a080101f5d3e70800203afdc013c087946b0000b4804a0800611057b80805e09dcd4002a080116f06d4708012080010f1cf9ec8014080122b02a424802216d76000087e10d0000a02207400900837ab70000cc8042080008b08004450226c900d205eca40032182630000451e148003008041bf00157880200886b8000aa19d24001804364400560ae8917000008803a2ccf1c006608001b7058308803c08001bb021cc080920801ff300c83c80340a0a35b00000c80206cc4fc00dc08009256abc5483140c57a0f00000484f808047890060ac8006171ad8001608094a5000b34807808002c50230ac800208001d3061a1880120427cc00060800f4d173938805a02a0ec000a4b6000005a448a340084080092301854c8030080127d03e574800c08007c31cadcc801808001670234e480cc080175d00519c8050080220902a86c800c,
  0xa28d0001ec23eec002a08001670105c0809208117f7001a2c80580801169002ebc8036080157d000a8080d4080042d1dba48800a0800161078354804e02a16800060443c4000c01fa040018080006d045a8c800608009f51b730880440ab440000a037dc400060800c5f5a0660806008003352da32080120800edb0055a48002878728001611f07c01640809b95001d2c803401b4a4005a08000950800373077cb904ce04ed2c0032071818006409cea0001206afec002a08013c30d27f88032b862bc001c028a7c002c04f34c000c0ac31c00120800503009aa8802807ed68003c080002f08000ef07f83100620800301433e7483f40d48d4002a08489fd000090800e410c0c000602ca58002408000290800949068381000c081006100015880520801087000ffc80187f09bc002a080007f08003fb05514100142302a8000c038500001e0804b7700100c8168,
  0x5f118001208177b3000aa4800235cb40001601dc94009e1271180004080dc39005a90805005fed000180801391098480803c3337e800900802b270201688012c8ff3c00180832f510009148018627ea4004c0b3fdc004452777400340805afd00036c800e08ae31300004080e801ac700096080004f02ccf4c06c081a953000624843e2de730036634c0bc000608001330415c8800808000c124bde8800608069c500c0dc802e08003474e8d60800875fb30001808000431d752080340804177000a0880602791380018080321502d9a880085b0ee8003a2c2284007a25c070008a0804255000a64801802613400240800407004b8c80482fdf2c004608040b7031788800c722a3000ea0803cdf0405fc803e0802d71004100801801c0d0023a080064d1a22a4836621725002163f09d40162252860000602f57c0022,
  0x96408006004f1e800b408832000320821fc10000a48004080a6d500153c802a0800bfb0232e0803808145df0032f08310080017f087bd080f0094fb7f000030801a752524009002983c0012080c941000238802a049a440010555b040026049fd801f611b50c007a0804e9b000e7880120802e03002a1c8084b536f4003408002b3cc9834800824b26c038ec37d58001e080017f084da4804e0803dbb05cd0080cc080d951000c788398080044f0082b8800415be50001e08029e3012c54801a102740003608026150005e4807008023f3014f648062070a50006608016f701d63c800c080003546c5dc804c080013702ac6c8096214ba800420800f670ce724803808005a70037648016080002b09e7a8809ed07d34005e0800373095a30801808017cb025ec08086053c5402f8080064d31a49c83840800ae7b3a564814cc1058c009c8bd0e40034208b84004e,
  0x897585000044802479453c0082b8819800260859c9b000044803c08029c300e44480220802e25000b10802604897c000a0838d310000f0801208003fd01ef9c80e00dabfc00e40c6cdc06a60829ac10001f8804808029d700163880420808db500047480aa080a0390002308018992060002403234800340800aab11727080d402e5980018481f880040091008003808006d30c6578802ab731e400660802f5700cab880100800269006588800c10923000186f00600012080181d00219c801e0800a93643740803820ec100024080125f0556d8800a08006a100ba8481164b2978017e08d352900002481e8034d0c00c00584fc01b4080326b060e6480c80805a9d001bbc824409a3bc00020d79a8005208028970187ec8012080003d080026509cc31001e11b884001ab4f7c0000c1b8f780012087b5170000d48090088bc0300004480a0633c3c010e,
  0x8000fb0ef140813c0eb8d8002a081e6e3000b7c80129d6dd0005c0807381000a28800408007ed039c308054080b1410005b88020080fa6d003638801c08000e908003c703b2b1006008530c9000030805a08070870082bc8038080048b043bac80340eab9400120805fe7029b80826008a13a70000408162021f1c00880801a6b0c816c828208000537c021880145c9540000c020128000608002d701aee480340805cc9000bf480140802b3102b46c805808006df64c80c801a0223880006083022700017c80760803d330081308060089783b00003080680802ec10066a0809c04b058003a082b8710000e481740801f75008acc8036080023b00e8e082ee98b89c010801f38c0080080023b01e1f480283dbe7c00020803f0d000ce0800c08027b30097a8804e102364005a08021490013488256080022d01a25c800e080224b033370801e01fb5c00be080128f00a5a88242043ce4001001e984002408008cb0585248014,
  0x80254f00150080308201a0002a0800137158994860205c27802b06439f8005a0801ecb03096c801408ba14b000014808e0802383060570803c07e46800140801d4116a050808845264000360803b89000d2c8002091310002818b580002c02ddb8000c021610003a0ffe94005608031ff07b130800608016d3000ba480ac096c9c003c080249b0016a4801e08006d31d2218804e56e62c005456051401980801d6303b64c803e57a67800b4080033759d380806a0800529057a44802c0206140090080205f02390c80fa01a94000e008009f718d78084fe04ff9c001c8d8d3c00420801505005b38801808003e5027b588050072938003c080312d02b5808016620fac004e08c8207000018804a12056c004609ca08000c080429d02178080500ec1200042d1fac4000404b4a4005a08011810037e080188e17900158,
  0x8002e319bcf4c26208013f333c25880260803995005014801e0aa2d00016090564004228a5e00024032ce8001408006d9005330803a47bdf4018208002830445d880c40801e2b009870806e01a47c004608153c50000d88038080077900458880dc0801163077a60801829f010004e31bffc00080802bbd001d9c8030899d640006081b3430000888112080019902354480a208006c529775080da080235100065c80de9aa6000022080398b05675480180805aef01d67c80cc050db4016a0800a8b6797208324080096b0abda88118080010734d628805c01b6700016d6b5040098052174005491ec4c00780bc1241000004801008012cd0ad9348024080012500e754802c08030fb00347c80780801391002d4c804c3ebdf4001808058bd0049748006651cd8000208092c300cebc806a0801c330007e080182f9d900048080121d11e6e0805408001cd19e55880743656b00028,
  0x1b5b4004c0447e4000e0800ce50838a080280801a3f00fc9080620cee6400be083391f0002d082a8081c493000640801c019b48002c0809985000310800a08117df000324801e0801acf03c660804e08006dfc1b7a480ae08001eb0098b881f210000fb08d0b48032081b5c50000e0800c0800049053fa8801c087e2090000308062030e6c00900f01b4009a425448005c080026901b080834008000e932100080126232d4002608001eb080021d00ba5100480497000018b71db0000a080361100a8e4801405d914001008017d5029cac8008083e8310002b480220839bbd000060800201e2b4005e08003fb120ae080fe01ad94004602d8580032081c9e70019fc82a04bc64402ac0803fcd009a34804c08006fd01a21480380802e2d003df480641ad81c0014d48e4c000a0800a7f0130b0800c28af8800065ac024001406cadc002808001b70a9d34802c08d0ac01e0,
  0x80460901ebc88060081c6d5000988803438ad80027808d829500007080100817ba30000f0800c08064c90005e8801a090c8c004c08114d30008f4807e080417b0249f0803e08079b100022c81de08005650146b88084080b8d5009750804409197a9000028813e523dcc019c5b343400e608003f530644880a00800f0b001248807808059ed005c5880a40aba70001208011a1000cf480121c33d8000408033c100c1808018080a7e300015080180809d9f0016e0817403fb58006208065ad000a848114317b7c004c080078d04d49c800e0703580022082012b000bac80326dd0f0005a03b12c002808008db36006c8026080078b00faa082c437b1e8025c559320002008005b30c466081268ea89c00460803ae50004c8803c161df0005408392c50000d8811009bb6230000088178080ab5b001d88801e4093a400aa080071306c4a8803a0a6b01300000c800e391b680034473cd0009e,
  0x8007bb1401f4802208002c51703888008080020b0c8c9881c8080035f026af8803408051490002d08090080044904473080da064e44013e08746001de97095c020c01f24c004808001d300796480461e96300006d47dbc000c09bcac003c31cbfc000207feb0003a086f7cd000024801e080016f0800251030361002002c0e000040800653250cc88072028434001208022f7000e10802601e89c005e080349d00c4c880627e44ec00fa080017b011fd080e01294700006489374008e08001f31dbd5880a809490800de02e8e40192178218004e0801d4b12c09c8008083c49900008c803c08008ad0f48bc800a100001308000c71ec3010020067f40004e1cfcdc007803550c00189decf4040e080227f03cbf8817896dde80050080132d054208801612d02c005408018df00f0e4800808001df0247f480120801a2f006950802a080b1a900ae7c802a,
  0x4588c80068080252702b67880188212b80004033c00001205e434003219db88023e080123131f62c829c25c70c003a17e5300048080275501f5c080606e5800001a138884007208007730119c8803c080037113b3b0808208098050005ac80060811821001320806c085cce3000048806602813400181bd8b4005c0805ba3007544807c08004a30067ec8014092dd400120784900010081ec59000090801a030e2400d2082e21d0001888028062028001a08001c906c6ec80ac08697c0198084086100021c8012044f58007a0441c40094081b13300053480900800a7b003e0480120bdc180050080a829006388800c08002e3263650831802ff2000b4081b18007e74a43c008e0800fa302262080782500500092072914015408000a716ee94800e081f33f000bc88088080143b003a388006c63bdc000608086a70023a08032,
  0xd0c580006166d0c005209d2d8004a6393440042080b8c100b270813008002cf01d0d0838cdb2a5800a00828d2d0001c880200bd188000408175e50008d080840800eef03bda880a204f20c003008010c100fce4804e616b480032080245f07c6e480360803659028658803a08004a90241448020345bbc0042081dd610001a0809c6af678005a76984c002408033fd000604802a0800a6f0449788034069570001498df6800782c62e802e2080c0f10008cc80521d121000e0038b90001008001b70e5ad08120055650004808006f7132b4080380800869001f9081205b799001ba080011904824c8026080071300d7b0805a088cf400be080028d00afe0804aaaee140190100001d1f72bc806e026d70008809d980005a18cb4c00020841dd7000118805408040b7004de0807c8d9108009c0b7ff001220d241c01d2,
  0x3dfe000320800ffb00152c813608005a700f2d081bc080027703904880140800b57014290800a2885c4000e08055fd025e80806401f368006e0801537006b74820e020040001a881ecc008eb11fb0005c24e72800060807c19006554802a0800c0b0f498880c42a5730047a081bf230002dc8062067618000c0802e37015a00800a080033d0085bc802c3261d40054063b74002803fa74001a54636800040800c836001e08002081e1f10003dc802e08000831c9800802a04b8f4006e05ebd000280806295019f808078b179b0013e0800c731fca3481d429f6ac01100806ae1002134804e0802cb301277080040800329014ce8803808004c7015c38802404ed1000420800eb90a3ebc80ac117084009e080050904e68880840b9030002808080e7003a8080380801da5051af081963f603c01f257000000f0080011908e92080120e03940002,
  0x8032f30054e4800c08001670119048030085644003c0808b0700174c80c25c7818004612612c006e0b4950001c0788e8006c0800d01006de0800c3404b800300804aef033618802c09a750f000010803a0628a4003c08005c9aa44d4804e01af88000e9b6f44001604df4001581002cff00ebd081cc0876919000048809c080025903d5c08102098d14500002482c60800067159f10801ebf50ac002a0c6ce002ac080047f3324388064080013d080018d049f810018d48ef00044080007f0e76088040080024b00ea18800e2f89e4007c081cfdf000d44801e484a880060080001709caf88006080821f0036e4804a2b58f8004608009431ed46480360800a8500792081b80800481014650804209b8c3b00001c802208026cb0052c8801407ce40011e080943f00a284801808066cd0141e480980c0753d00000481da08043bd002750802e0f3e64003808015c1002e7c802203e8e00060,
  0x4aa204009608397490000f08044080043f0053c8801808005fb01d6d88070109c68009626cacc00da080020905d3388142376bcc0162080236300b0d081825098fc00120802351004648801608002ef02b02c80380800727448cfc81c065feec005c0d8b6c026223fcd00066080871d00041480443a7bcc000c076fc4001e080ade7001e68800a05cd54007408164750011d4804808011811c361c8070024eac000c24adf400120800da30029a0800c08021490c7ed880182158c80020080037703a6d88082b31a14009008095cf00258c8014080016107693c807e08310c3000050807c080002b3eaf48c0560802e97012afc800408004ff1d661c804a08009ef102a30807e03b134065a74bc600234080c7cf008d388018080c1e70087388004080374506bc40803262764c00160801741008910803008028810118b08008080a8b5004c40800c02a778001634d3640018,
  0x7a05f0004c0615a800269a814c0036ce81c001420801fd300786c83787bb3dc02040806e7b0002c48006080033b08003d1004819000e0800509013f84801e080060d05dfe0802e080f79100017480380803b9b00157c8012170630000606a184001e0396f8001008006df0254b8807a0801b9d00824c810c08000c7011bd480200801307033c8c8096083e5ed0000708042c4984c003c0cc4040082c84270006e080023301fdd4807208000a705141080c60a01cc005e05a3d8002608016b5000c8c81b408008dd005cdc8114080067936a2b480320738c8006acf213c001464508c00ae05dc1000a80de0a0014a23360c00c0080ca5b0007fc819808013d50332cc806a420d680018c7258801340800407005f50801c0803e2900d2488036c2b29c002a0800425152c58801e099c61900000c804a0804db1008428805e08010a509ee74804e16afd0005a,
  0x8fe90500002c801e09d6155000008806a0770c40026d0e568002a0e86fc00f4080020b0cfccc801ac675c8001c122e20006808062170009708024a8948800ba0f38d400060802ba9002a5880222668740042711d80002c0800059080007110a5790060080147104bde8805408211e10011c0800424fc18000e0800119080028301b35d006008ab8c0052080172706b3288090080296f005958801e74afb401ac0c280110000048186081244b000178814208252cb0001bc81d68b5f28001008005d1021f4880080876edd00003880220800f6700204c806201c9d0008208041770041dc81b82e0144001c080156707f8848200080125f011404804806a2a40046adfbf80002080011908001c101015d000459f25c00380800fa701fc94805a0b0db6d000008800408003b3566250809c08037ab0081a880ba08044bd011a6c80ea196650001a088020300008c803a081cfd30000d8807e080bc4100018c806e,
  0x4599d0002836dda0001281ac5c002036d72401fc080052f0f4cd48068026f740042b0c53000700806997019b90804808a2c0d0000c080fc09eecad0000188054080002f080038f12906100360802b8d0077dc80380804787004afc80040d6cec00080800aa903bb64800401a394003609d48ff000018802c51fe20005a080031307beec80c608000b5080038b02c4210070080006d1260c084ac080cc8b0031b88040355038001404454000460800c0b13493480d2460950013e04ccd40026450ce8005455f9a0003c08072710027988006b181dc0028444bc4005c30ddec0082083b6a70000f080080801dc505ee80804202cd1400600e5f24002208005ad0ee5188018080083f0168d880ea03cb4c004e42fc48004804261800440804fdb009c40801c09cdd4f00001885160800b3f003a5c8276029a9000140819980054080019917d760801e,
  0x8052bb000afc805a19e1c0000a084a74003608002f5065ac0803e0821b17000454831e01fef80132093042100001c8150063634022608006831d6f8881ac08032090014e0801008002652fa3c08048080442900b4f0804484b1e8002e08002692cc3f4807808081af0064ec803205e828001808041f9015a58808208773d700018c8036522ca8001e06e364002002095c00100321cc001e044e80000c08035b70007688006112b84005008001755f10ec802a0801c4500a2f8804608000670594fc80983fbf0c02324549c800a40800851231100825e0383d4001c739ddc00202879ec009a081208b0042a88098080acf90001b8802a0221d40190023c7c01a601e21800400802e9300e9b880de11e11c000c86f4e400440affdc001e080132d003430800a0800049080004f45cded00300a301f500000c8002066968007c081c3af000f608038,
  0x46814050208004c1096bb88026080059906e7a480180e212c005882e114017601a5f001c802a1c000282e88d00048084ba0006013ce6000680800283034c7080d808000351315608010080189d1e9780802c08029d50102c88004125ee00014083b741000448801e1dc0ec003c282e5c0010080005355863c800c08008dd0038f480660f15c0002408019c7000b28803808004a301fbb8803c342250009408011a700274882be080028102d23482f4080058f1669448366050a78005c6cb90000780811227003dd0800a080083300f324800c08002e71e711c803808048ef00d21480c60803c01005f9880362396440012190898005e8c1534000e08023c5027b8080220800cfb00633c800c080232700066c8024080735700099c802c080ab71001fe4801c4730f4003e0278b000100810dcb002850800e08003a90045d48012080b91b003010803c08001eb08002410234990042,
]

theorem S0 : RSFrame.seg 52065458000000 52065458998586 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000405141500504455414454510550514501155540155554410415550115554515554110555555415555014515554515115510445554414510554455555404555410550554511155554555554515555554515550515554510515515515455154555541411554510555514515550554414515414555554555115515155454555455515555514555555515555551555555555555554555555455555155455555554555554515515555554555555555515515114555555451555555555555555515551555555555555555555555555555555455555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065457991808 0x0 D0 7546 = true := by decide +kernel

theorem F : RSFrame.finOK 52065458000000 52065459000000 52065458998586 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000405141500504455414454510550514501155540155554410415550115554515554110555555415555014515554515115510445554414510554455555404555410550554511155554555554515555554515550515554510515515515455154555541411554510555514515550554414515414555554555115515155454555455515555514555555515555551555555555555554555555455555155455555554555554515515555554555555555515515114555555451555555555555555515551555555555555555555555555555555455555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065458 * 1000000 ≤ n → n < 52065459 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065458000000 52065457991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065458 <= b) (hhi : b < 52065459) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065458 52065459 RSData.cov b hb hlo hhi
