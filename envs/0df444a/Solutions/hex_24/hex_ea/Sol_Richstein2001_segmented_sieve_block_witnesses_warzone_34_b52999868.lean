-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999868
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:10:13.604744+00:00
-- url     : https://prove2.me/submissions/71746afa-8573-4e4a-b363-bfa4f0b9a787

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999868. Every even n in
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
  0x775f2c00141308340024080139100472c802a0484a0004e0800c95153f74805819542c004208017330076b080680800871002ec0801603e5bc004a1a69000012080d661000664806a0800161093888801e080afa30011ac80020aabb8002acdaac400be0801ac9000d6880123d43ac007204473000420800017080035b0b598d005a4f1118001208013430f7cd480cc080032902994c84f20fec5800480800d214af26880020800b47005a74802e08006df005148800c0804fbb0004b080265b9264000408021dd0017c4801e08001190800233082f81006208115cf000ba4808434f45c006634bc98001e05791400360841a530001c08006602e04001808029e901bb2c802808979f3000054803e08005fb0460288012cb5c04001808039bf0675bc80840e8bdc002408061570003ac802a02f8c0002e099a1f100000c80240f6eac0086465a30001608003fb88ea8c9636,
  0x1b56c4003208100030000f8807c0800373018b4080600a2480006e08001af01e8cc800a0ac650003e0d55d400460b2818003608021f100a854804208084050154c8800e0c7c9400dc7dc57400380f067c005803ab0c0084025a9400200804b59005c54835e0802a9702b26082480800713523f1081740800833264148826e1dcf1c001e08011a50c6630801e25179c0006080035f146c28803e08002f908884c80122d12c8001008625b5000108801aac11ec005e08003b90095e8802c046c40000a0804e0b01983c80ae08029ed01a070802008a6bbf0000d0802e080207d001464800e080d2fd000cb8807e0834dc00180814363001ccc8082025458001808004b1432dc881a019b81803a8080009515f068835408004a33c3e00811a08009850dff3c802e04c590001808001c15c43c0801208082cf0018fc8006082e3000420800823001e24803c080f63500327c8078,
  0x3ce9fc00f027c7ac0058030c0c003208046b1027ae88052a77024002a0cdcb0000808000e5063b00803417f808001208001f301cc8c80780818629001dc481b215b3200010030c000068081c7450000d081e4b6e45800d8081c687000d08813a1457ec00720800b15001460802e09d2ddb00000c80cc0804fc001a106768002e0828ced00006c800e0fe4400090107620002e08002a5009b3480500407e400040806b9f00636c8002ddae9800580800185010818805c9902b000040800dff0023588018408678000256257c0058080125300225c8140080023b04f5a4815a02bb90009804a92001da08043070007ac83c045dd5c002406771400220803e050523e080c608009231e8754811007f1ec00ba51f400000a0808351012d2c805a687e28000c0802fe7000de08012080211302d3fc800c08003df0058bc8024,
  0x262880066083136d000064803611b45000644eeb080018080029508002f9005749002c133840006c24551800e80803d6f000be881b81c715800700668b800f00800125209ad88474cc8a000026080036d03a4fc800c080082102c23c8006080003d0770b08054b2b78800062ed0ec005a4789e8002808001bb08002ab00b1a9004a0d6ebc005e0800607002e3880a402da4000240801d71003128802420cb30003c051d18004e080a05b000c7c807638b8f0014a1b9cfc0062080055d01fef8803c87f92000880804f81033e10809e08002a5045e14801c1091f4001206c4c8007a0809ca30004c4802a3f85f0002e6c8d6c01a008099bf0001c48012080eacb000a708598080040701c8008050080002f05fc60805e08009435d7c8c800208182890000a0800c0a2728001e82b67c001008257630003b480386a4e6c004c080042515b88c8014,
  0x5f9100066045cfc00d80815fd70027cc81ec08006070752c4800e093dc0004c19066800c208007e113d1ec802e080006b080021d0421f900320803bb701421c81e006aff403ac0275c400f808b2f1f00003480724416e800060cd9f4002208041ab0030d8800c0801f0d08e290800e7499a4001e0aaddb9000008807008b4e8002a12dadc000802f24c002a08003e50061a08046080029503b55c804208163d9003150823603f25c010c2e5c9c0006080050906f000802408000e5046d5880680a0a080022c66b4c003076758c0048204d5c016408259402e6080004f08005db06612100d40bed1800ca1a9c6401760803533005968801608035c30530ac800e11d590003c08000e92b779880460800bdd1b7aac80120804dc9015708804408000b55a2300800a0804b0d02565c80200c094d70000048016026880007208c2773000084801a080908b0006988090,
  0x80100f04bc94803c080303b049b7480360801393008870805abb840400180801999084824800c093db4002a080016108001fd00c2c10024163dc80004169dd0003c08030bf00334880384c1b18000406ac800008a75df00034430d8800200b590ab000008801e4d5784001cafb4bc003e0800fb3016c28803c0800ce3003da0801054bdc0007a08001cf01678480060801ae31951c0802e0ab3540014080017f01691c801038c55c006e08001d3020e40808e72b6ac0122080281305af2080f0424580009c080095f00515880340801f0f0fa320817abc0d84011008007d30058ac807021f89400122a064801bc08020c5000f9083447e6b98002a091631b000034801048bed4000e0800cf10044f8801c074400005499c0a8001408003130ae9108024230b180040745b4800140800e2f0011c080300580a000420b894f70000048016,
  0x240a2c001e080008901c188800ed9d6b400e21969c800500304a8003a080e453006fe4803c08073bd00336c802a052b48002c7556b0001c0807151002c288038037e58001601a5a4002a0801a3500a4b888360806a3700318480880801db3002f1c8048059a3c002604b19000180800191d2f20080040800ddb025c08804a08003f100e7c4806c42db64003403c4bc00e64a03180016910614007e1eb13000180800b9308d300802c08004ff1455b8802208009ad00686480960800cb311ca1880b408016550ad4f080440823dcb0004d8804e0800119a1b2bc802203a1280032c2413c002a0802e03002a1080180803367002380802208004e104ef3c80021706a800302ccac80066b6c32400180800cc70046cc810604bff00438083c4370001e083001a80e000200871a730000a0801608001cd020cac80141c6e04003406ec4c0038,
  0x4aa33c00da104000005a2091bc0004080179f0010bc809008002dd2d6e1c802a49d3100126149ff400368293c800020800de700cd648030082561900011c80180bdcec0024082016d000754802a081ca8d000e38806415f72001ac080602f022648843cb7f6f0006e0216bc006432514c0032080127301b99881140c992001544e9f48002002820800580918f3f000048803e53a21400700801faf01bd748002159ba8001e12bdf4007c08004550292bc80060b18b800300804a0f02a4388024080028108003010086410006167fac000e02bb6800481951b800ca08123d90001bc800601c1b8003c0c0090003808000490467008076462cfc057e0c65a8023408071d10015108046c4992c0020080025f0090dc815c080065327ce84800a08000830aed9880420800bcb0354848002080012506473080303fd0100016,
  0x793a600058080085f0e7b10811a0801b311cbb64854608007c915da10801403194800540803109001520813201db3c008e0805aef0076e0805c0800d2100816880761b093c0074080026b00be84802a55bb80002208002e754d884801402a0640030085715d00004c802a122c2001020260a400100803145036d8c805a1f621800140802285025d2080280763500018a972e000420801669001434808608052a500d970806408019c7002268805c08001cd16e190801008006d3a5e3d08030b12fd0002cdc3708004c03e16000d208025cf0007d480c21aa9f8025e398e3c023e080001152b000800c1ab758005a445c2c008008027a700730c80520829159000d5080f008022ed020010829a2c0574002c0801367003bbc801c080213500702c800208130990005d880360bd87400460800d8b0167d0805c71987800340800d8100219080fc0823e910004f88012,
  0x430094000a13cfe000080806da50029f0802a08003df7abe448016087a617000150805a0803c1700438c80f202378800060d6ccc00122349f8009629036c006a08c2c8018208b45b7000014801e05ade8019008004cd06790880c8080031db6f19882ec08008ad002dc082c01501c0001e08020fb00320c80700800dcd00255c804adaccf0002a0800fb34677ec8028080045507a634805c0836c4700028c806a08001010527a0802a089dee900003c8014046d0c0054076ae4002210906800480747480090080205f06dea8804a080059914a944802e0804aed004878804e16b504008c2c2dcc00120ee4800004988998008a081eb0b0000e4805608ca880112083f06d000444808a070f8000668dc774002a26bb6000aa7647bc00300817e3700020c8016080014b00d08080240800503ac32a8803e0805b250003c480060604d00048,
  0x21d68003608b2cab000024803008178250012e4803e0800199155f80807608001af0364bc808a08089b9003480804a1a0264006a08001c902686880fc08009710197a0800608005e7030c24802c0800977019db4805208ee87d00001883ba1afae4004a138ef0000a104994011008075fb00d0e480100800649007e5480148cc4a40012044f900048267be0019c49d59801103c0a88011e0804db303c74480080802b3d0005ec803408017d5002454804a0800bb900d7c08054080c6b9003338811e0801df900162c805608020890333b0801e92f6e40016080036d217608802a08036ad0313d4802608152f300030880c00537f8002208000670311f4830e1386e8003408002570d6320801a95c33c0034080035f02ea7cc20c7a19ec02560800dc731da00807e08000a701905c80240800c73021bdc800e346ba0003c08002e3209368802e0807597000b9480c608184270000c0801a080008908001670e3aed000c,
  0x80007f07da00800c2fa318006c90c0900018080279500bb2080600800095130ce0800e08006490fde04816c08008e11fec24800608a2fa9000060804a0cb86c0004080619101e8dc8048080157d01551c80120634500006087cc6f000024807477d4b4001c0290dc00240f296400200800eb901e1f48016026c70006699155400ce080010d02bd688126080029398c21c8312080109317f6d88028080065b080e0880fc08000df0219f080ec08004cd24e4e8817408002a10309d0803068981000040800a1308edb8801414908000280813a69000db080020824b39000344801c18708c0060080bd170001bc802c0898a1d0000f4804c08826030000248066046758001e01fa04001e080004705a000804ad0a054001c0813bbf0036e480121f8e70000c070ae8002a0807771000a5c8060b676b4000e0809bbd00023880a801b7a8001c0a35c0001e080fed7000b04801e,
  0x1b628c03e20803d1f001db882d80802a1d001718816eac375c016808043570353b4800a0800fbb0582a88072080289f013adc803e02ad88009608007cf98c0148004080443b003c9c802c0800ae5053dc4801208000bf08001e713d3c90004080029506a260805a27924c0006080002f318c6080480800251c8463080200da050004c08005f301f068800e0ccd0c00400fc2dc007807d18400360809ac700da408024080041b010ed881ce09041c100003c80bc10712c03220803e77005be0814c0807a11004c8880fc5b3bb0002e08006fb06606c801808000bf19f0bc8012080011b0532e0806e02923c001c080080f862e3c80c6080306700054080aa080020b01f1d480cc132ebc00c00837d0b00007480760807f6d000228803801c4380006080010f07e72480760803afd049c808008020e90007608c5b1500009c80c8080245f00f404848c03bc5c006c08000e303f37c80160d0c38000608025cd000c848066,
  0x69dc400ac0812aff00029480144daa9400480869c6500009480940804511002b5c805c64adf40042080671f0003b080a21239140034020ed4000808001df0637f4800a026e800078080cbd50002d080180e38e000800800e7500bf20801008002cf0800827005f410014712d6800222502fc0044080431f0512d4802a9f2c1802fe08005c900330c852e0800cc70074a080140809053000218806a08003374459bc80320801e4f03a84080d2081217500350c80123c3e7800461ba14c000c08002f9675c3c8020467144001201f6d000180800a970ae7c0800608297cd00044c80305c93a40006099118001e0800cf700232c801e080041b0800977003951002e4caff4002c082d1b10004cc80300802af100bcec805808020c5000d5c801208000c107fbd8800c01b030001e0320640054080c3830004a4809e0804807042e30801cd14228001e3238a400120801e49000a6880b6,
  0x2b18a8002a01b484000c17e0ac0094368874002608068d1002198803616a48c003c291604007e081209b0011088070088164300004880b4081b4d3000240808a8eeedc00bc037cfc005a0802a9d00bb008010080009d8c3e2080180803437001c50801e0956a61000024803807bf7c00a809c53c003c348454017e080250100144080d21eb7cc018c082b17b000294835a080c81d000e70808c0801c81012788804204742c0006081b4250004d88078188af800ca3c3bf4001e0ce89800320802bbd0050cc801221bce0003c02ad7800040233a000240842dd90001688062550bc4005e080ac1500328880fc5c4660013e05082c00083e042c000c01f45c02f4081a33b0008bc8010bb1b2c006002ddd400aa080031300abe0807c08c7a5d000048800e0221bc032a08011f501ce38804606e1b40014,
  0x825580034080b0ed00033080687491a000a2cafa4400d6080035f0cc03080ce1b9b6c0096199f880180576718001cca99b000122eb42c000c0802ab90097ec806008025f700132c8024083b6e90006fc80085712bc001e395f2002d608435fb0004b4839c0801aff00f16480c008000ef08004a9015575004023a0fc00180800043080025904cb850014090621700004c802a257d500078080fef50000e0802802781000066b9cac002604f6b800520817daf0021fc800837162c005262aa2000180824623000150809e0805f350008148010083b5d90001bc803612c4f80056787fdc00a01a312400240817f5f0023948024080001308000df149755008a080b2ff0006a8803c08008e9004b60800e08014e3003614803c0800e6b07627481d8081c3cf00048c805408002a5011f0481b008403cf0004ec83cc08029e30a971c8014af6c0400780805deb002f84800a0800f290013508044,
  0xa1a32c000408002f50126fc804208031b10007c880900ea7c800aa0811fed00087480b428c12c001804e454003ad184b8000c19a9700042080071f00aa1c803e0875bb700005080040805747000858829a084248100003c8314141fac0006a858a0001c03dc08007a122df4006484fbdc0036083d453000180802c01ebc8004208059f300716c80040a4c64047a081fc27000408802a1fe4ec0008080045d021c4c800608079690017788010345468004e0b844c0002080016f009c6880040802b99002c70802c03cff800060807e79001ea48006081604f001400804008b080010e69612c00f6087380d00007884800800f43004e188020167668001008028ed0039a8800e0d65a40024080add100b3ec80220800a132b2450801a086b6e70001048072083ae6d000088808a0f2a2c001c0818c23001644802608000a308001af0235410028080058100b7f0802c,
  0x8fef410000588016080071321e88c811c1ac4a4006a08006cd5be1e08020051ca000280801da50a35308092084e9bf00011c800a0b8c3800020803eff0003ac8022080048b05ed108068369f40002890c7b0002c8484f8000c0800251080026501dc010030080007f08000c5561521012008000df5795e08124080031d0120d8805608422b30001dc801e39d5d0001e08005290045f480340808dc5000ec4801e39279000ea515064024e19b160018adb318c019a036bf8010e1a8384001e080303b0124c080401fbfc00020080711501258080a00807ba1004a408024081127f002058805c080092f1b6140800608008db0c3ff480340cb5d400b62334a0007e7487fc005e0804555003e8880420803b2d006c5480360801bef18835880265134ac005e0f3210006208e111f00004481fc08013452aa1ac820608016e10429588018080403f0008c8804e14adac00160800ae52a2310803e,
  0x1b4cc00701c1964001a0803e8701bb30801086d510003c09c7c8011408008bf004bf0816a72ce0c01c20346d800f60800df342b23c802a5b76380096080dbaf00512c8112089f57b0000a8810e0390fc001e08003370055b0800e0802273077e7c8022d08ff0002408041150070c882280340f8000e0fcdcc001e0800c250505608010080071f0c6fc0802a0cf54c02040800b8d1c10f48002080003508002ab1af721040e080549100066480a2080430700d48080483a9a50001e0803fbf0237a48046042e880024080a1410076e0808408006490364988002080358d008b0c809c0275fc000608001bb0436f0804c08003550f46c88008032e2800040887adb0000608066045f6c002408007c9004344804a08b10a9000058801802e5c8002a08000c1016ef4801cce2e84001a082cfa70006f8804c080ca690004b08044083ad03000058801008003cb004578807e078ce4049a,
  0x80416b010874802a66be88000abaa2e4001208000350b23e080140800a3904ca6880a008009d901ace8800c02ef20002469ca9800ae2918c40048082766b000084802608002e3021da08034080682d003e88802601de6400282df6b4004e0800125066a80801202fa9c0002080252701c958801e080373f0069648046080055d2c637080e0082b87d00025080040803c35027c48802a08001cd720ccc8018080189d1820ac80125e12e0004803fab0000608127fd00012c802a08008710338d0809c2eb5b8003808002f509f848819e03b464014208004bd004b78827802b9d8010e7d1c4c01fc061a1c017a0802d9d009570817c080259d003508802a0835f40058094f4e900002480180800a7502eb848008852f8c0016080040fcdf1288044087b5ef0000a08016080205101b96c80440f50b4001c0811f89003294802a0401a0002607e364002e08023d50095b8801a,
  0x80166f02c910817c08004a900396882c216e1bc010e080009d8e771881b8080952d000b6880120374d40006028f58002808077410001f880440803ebd0006808082080269f00e0dc80120806ac10017e8800c080025f0e5440805a0800b2305f13c802608108d9000140802a08002e70406848352d18ea800200800dbd001c1883960800c91001b74807e01af6000540800683028b38803a0825bcd00021c8012080084105cbe0805008002233b500080341904880078080bbc9000438803603f92400420800251da02c880a83d5ca8002a080008901a8ec80500800a6f8a799c80900645f400961fe928000608005110a247c80360800745039f1080222e518c0018837c84012e1314a006de51bb9c00a202cc6000540803f7904fec880660802ac50166ac80160801afb0129c080c008009850108c0800641ffdc002a47d1e00048080155f2905508054ba13380014080206914da00802a,
  0x8003f10afc08822e08051e3005784807e08041b7015b7080140800ac1001a4880220241a40002080448f006c20803c080092f00fb18802808027e30009d882480806cc7008528801c0800b993142b0800808080e7002080800c081c0d50006888016103854003c080051700525c8026080d235000d88800601bf3400100878ead000144800e0803a2700269080521f7f3400360364e0003808001bb00f730801c084e8ad0001f8800e3e93d40064080050b0af254800cbcac540006080009706e730803e02086c00d0080151f00369c804a08002e700754082b8080713301207081728fac3c00cc0801807000f0c807808010a30049ec800808b13fd000034801e0800065d8db08803c298760001e0855ce100034c802408001a3270d348010087a58b00015c800e559be0001612267c003c02b5fc0066080051b0042308032d4be5c01245e8ce4000608004fd0c172880120804f07029fc480140800a1f1acb94802e,
  0x5b5d08004408029110db8808040512a00005408ac7f3000048800c02cc400020080170900a9008024098ba800fa080013d04164c80540803c7106a32c8020080067f00cd34819608022f7011df0826c080316700cff880040800a610dc530802c0699e80046081647100075c80fc080ecf5001eb48020a8620c001234c01000660825bdd000854805a1320500034164aa800c80876f8003a10d8d400140800517003a7c800608f2a73000010814abdc01400f40808bd500020480fc08358c0044ccc6ac02d62a2a28023e080079f00c804801e080004303fbd0803005d930000e0800685aa58a48036080a6f10001d880280803df3012648805008534b3000068802e01df04001e08077e10024608108081f46f000090805408007cd00f13880500800089080011b098fc90030045808001608005577f5234807e080281b001440802006d880000c080030510499880480c24880178,
  0x402c60000608003c7102da480540bfed401c80800a932e9a64877001e91c009a08001c108002870209e9006e04d96c001e0c42d000220817c8f000204800608001a508002410097210050080151700f7408024427a1800723cde640016080092b1e27d88054080163d0086408008087f3c9000110802a038c8c0040080685d00042c801e08000e91e2820800e0818c9b0020b4802a08187210004d0805808002a5080065500d6810008080017508e6708066074abc00600899d4001e08b55800b408013870016c0800c08000b30674f88046080bbdb00297c801e0802c7703f2a080140802b9904f678809a02ff340036080ac630019688018080147111c3288206080028dc5694483e2080332b000498811c0800971017c6082bc084735d0001388164bac9a0001c0551e8001e036cfc00142bc4cc0060080187d1665ec8010080008b080009d03ee15000608053db000f78801ed1a54c00085d853c000c10fd740016,
  0x80015d06bf9081740800ae706b96881ec08020ed002290811e095994900000c820a080723b00dd40800e08001b702dd6480cc080424300061c80540abb3c00300802a2f04b8848034080a91b004c8c801a0800f0d003a58805e0801a2d000d7480020809203002f488064080046300522080087ba730002a0801e3d000e4480720f6c380022080c04005a080006d17fd6080da0800a81192e5480b278ee0800020803b4500baf4802808023c50008ac802c06f10c0036080b213001e708010119970013e08850c010e080125300c61883e00816f1f000418815a080e7e9002d3c802005bab4006a1409d000420800755004e9c802605ae20000c080195b005908801208005e7055ffc803404647c0092080059900291880780200f8005439110000100831c510005a08008080018508001af0d45110138080006d31196080a0080094f020760804a0800eed003364809a0838a71000108802408011c5000f90801e0800c9d02b68c805a,
  0x4f2568004608013ff3bd4a4802a08000dfa9c0c8805a40f35c000212017000120427dc0058055d34002a080013908004fd0227e900500804771002f9881ae080094d081324803e0296b000a6080753d00164480e406a5fc004a080238f002ed884549a4ca0000e11afdc005863780c000608086f50019f880b00800407644cd8802e0970a4001e082f5450000f0802c08043e7000bc880061ca80400a22a91d800d808064c101c2b880a2d4678c0126080027708002b30083a900be3e8d4c00ba080c1cd007f0880f008000290711d881100a66cd7000008801208000710aa97480220807c69018ff08018080ca9f000de08060537f60006e121cb4007c38df6c00e00800511004d84808205338800c008053b9006fa881c808002594d929880080b67680040147b8800260cd94c000a08020690152e880147c51a000400fb520002408807850000788044,
  0x4bd50012201ecdc02d6080ba5f0010a080c4045ee80036080195113200c804e0809a61002f7080121a3a9c003e9f55f0001208271210002448084080028d04bfc4801c080013d0100a48032081517f002af8801c02ded000780808c47000fc082b418a9e80030080040902651880665437240262080b56f000258800808035bd001e5880600804bbf0340d880405d9c7800ce3bc4c4002e01c7a000a808019a90008d080a2080020b0981fc80f817da840046080005329aab0800e0fd9b4006c080582b0225ec80a00802add0078b4802a080a3d500538880504c53280028cfbfb800660800623008d6c81e008067510009b484a608033a301264080240800125186a2880160801d9f008004800c0bde7c003222cc100072080505300dbbc804214cfd8001c08000e901e7508006062e5c000c4f7cac0020277444009608006f7004360800a08019490187148152,
  0x24a68004a080259d0040b481a804d6dc047a0808ce300e43081760800c410e819c80a0022374000e0801e4f039e9880160800c0b002664802c0bd5b4000c08008050047a4801e026e300048080aced00b140803a080046300bbbc80f80b5dfc0088084fab3000234800608008c30828c08050797de00046080036d0ae6b48020131bac001ec28108000c874d00002808016bd003ab0800e70814c004001ed8c001256919000aa06aa2c002a85a9d800b2084df5900003c819a0800095022330810e0994e40046d6e048010e28e90c0270080260b0061d480060801f91005a00802c0dbfb80036083f62f0000ac802a080166d042658802a30024400ca080676f00030080b4178908002c080df8500034080540801df90008d8815c0f9a60003a08ebe2f00006c800c080050303edb4802c0800a391fc144806c41e39c00600418dc000a,
  0x140bc80020082db8d0004e88018026e48002e08021730230f4803005078401a40801183141cb480d408001b700cf8c801e08014330011b0801808004d5004c00802a4a9d2c002808003fb00e40c80722ce51800560800377c0209c802826505c0050080577d01e49c80360f6550005e5f7c84000c0520bc00cc037a7c006e08480d3000478803a0802440242080a21300ded0803c0800e7d0e32d8805404c1f0018c08004550131c8821608008c3001e74807e02cbf00036080582d013e748040080c013005a24800c02a42c0036145fe0006cbadba8012e08001070140ec807e08017e904e7f08030080a0f30003d080a0080008308003e506f211003c0800edb1daf78806e07229c00063729d0002ec9264c003001bda40014080a04f000e0c8016080195b0023a080360801471002f7c800812bb4c001c4e3a2c004e0800089052fb080780800251580ce0800c,
  0x87f2b9000170801c08004931a97a880620237dc00eab89540003a0800283024cfc803608003ad9df020803c08001df08005f300eec9005408007610042c0802c080019108001b1010499001e080004303e8248016080004f2e050080ae74c6dc005c03028c001c027f8400020802ea5001450802a04d92400ee36948000aa086dbb30001f480c66b54600040cbdba00228080009d036db08008080019959f0c080122a9734000c03f22c0052661e60003604c404002415ac8c000608326210001e0800808008e1002930806a01c1dc001e21f0000090c9cc6003cc0ec3880138127db800fc08030bf007ce0802c08e208004208204970000c48028080357b06791480c208242bd0001108010083dea700063080560ab694001e08001390bb7d8803c0800b5d004150802a08068ff005e6c803008014750093bc800c2a4894001608043070009a880bc9a804000dc,
  0x8009d900fe50801619917c0006080e3770052f88002065b4c0052185f700030080b263002790807e0801b830087e4801808068c501c20c805008003d70063bc802e08082610021a8801a03bd6400426871d00064435828004a082386700023c807c45e88c000601e51000069590ac006c307d1c000c08004ff00387c80960817063000168814007569800180800e0900a67883ac08002ab26028081042f9e5802c20793ec00d40be904b00000480421869e8000a0895d05000024802c080080f559e94801e5390e000667abccc00360ba418000408015f7144a208012080035500594c80bc019f7c00880800097922644809e0805c47000698801608003d182f68c8012034c98001e4dacfc00788b31c400d43124fc007e08089ef0004d8802808003731c6b78817008000590800503066b0903f40c594000182f9d3000720a011c000e,
  0xcc242c004e089b95d000028801e08007f70804bc8030081435d00034c807c080177b0044dc801e30f64800080800d8b1b4b08803a0841c270000fc80660800a6704576880020800fb5016bdc8078451b14001008002950193a480480797340078081f145000384802aa0df1000480801d890498008042080701f00210c8158118634022c080003b080015d08abc5015c081714d000354835c71f06c000cb3e4bc000ad4aeb8002c08000890ba280800a080e9a10004d480120801bd90e4948807e086b0f9000054803e080006702c830809a0808131016df4801408007cf04b50c803a08000bf0800223035d01006e0806f6100dbac802408003d1080e24803409405c007a03248000c40800bf50032b88056080247d025c84823e07b4b00036080010f080051502e7c500120c15c0004a0800eb7002e9c8018080032b3e338c80340805fcf00164480d408002c50800335012c0506ba024538009c045c4000040802fed029b38800e0803f3b0073cc8036,
  0x5c6040024080034701062c804208006a105664081b8080082114b15080040801afb037e18804208094c3007824806e083adf5000268800a0f1f5c000663bf28000c2161b0002a142a6400e09b8c0c0082bfd9a8000c080002b080028317e801000e02ae8400240805b97000f64802a0800f590024c8803a080008b08006ad01a9dd00300804a5d0022bc801a0800abd870a40807c08004d5027d38800e3444d403f40804a57008e5c80802b39e40066080026b05c708803c0804f7b000700815c0805d1902630880520800107a83354801e81c4f80032080040f06968c800a05df3000089e9960002a83c26c002208003a9080042d0099d90078037818019228a85c002008004d50111dc802e054348003c38fee0001808003d711169080300814e750000f082820648b40062084583b0002a880540cbba0007808001b108001cf106e7102ac0c3f6801fe0246c4003408022b702fcc48020,
  0x122a6000f81ad410000c080065b07b47880060800293012a34804608005fb00c6c080260800e350caf4c802a08174b50000a08078080746b00bdb080304ff2700034477318001408002770251c0804e4a1dc4004c07e6b4001a08e751b0000288036080006b0246dc806001cc3c0030037444002818f804008c08028c101cfc480541153c40186082a47f000070820408003b3008b288024080033514b6a080400ef5e000385f34b0000a080019901b81c800e099ec000185da1f0001609975c00183243540048080031d01e5dc8086b090a80022080485502fd9c802a08132a1001e008036493d340024080135d00288c80a20800df3002ce880c60800bc301154481b80835a9500053c82ac0fa78c0018081643f00028480340809bcb00f5dc811a2e1e0800300829db90000788030047a48002008014d505d2c88018092b78003001fc880226,
  0x801d7d17cdc080e40894adb00001880380c46e800ba04485400820802263002a3080325f3c14006406b4cc001808096a1002ebc80260803b030003c880120809275002684800c08060ad021064801008018f50018fc804a66a208000c0838b730001608042028fb4006c0801d41027374805e080aceb0008b88134080022d2aa8a08070550800006608a4e5b00006c849a0802363045e008196b2c1c40108392fdc009ead42d8000c08a230009425ba9800140802ce10024e0800c43e3f800ca080008308000f13a6aad0024129b340018081e34f00015c80320801d7b007118801c08000e3065e20802608072070018ec805a37d2a0004608008051b8a3c8020788a74004209ef2d100001081420800a75bea85c8176080127303596080d60804c79003f2481be08231350006c880b2081695700087c819838cf34002a08001cd028fb0822e5f17d400c001ab7400260711380004,
  0x93885400c69884d8005a0800c737c9a5c801809c66400640801edd0f4734802c080341300079c802208008f5693ba0800853b3d000520803be1000aec820a0800b1b0213a88006081cc49000744800e0803c6b06925080240803e410006688036022324001e0801633001000804615e37c003601c998010a0809f770053a48046083bf7b0003788024080005908006b90445210020092a9b50000208066080cd5b000124806a28000030800097bd2f4100aa8c97f40034080615b0009cc857e08074b700dfd880ae088630b00007480a80800c5b06e1f4800408008f90193ec807e22abc8001408011c52819508022200754002c0800233006e24800a08018eb0e9d0080660363e400020824589000d10800a0cc0e4009e3c776000942110c8002008030ef00b248826a138a34000a08003775db7f08036489ffc000608001e7010308804813b438004e08000590db12c80480842d850001a4812c21c38403a2,
  0x6bf6d80006088299f000104800c334ccc00286962dc001e080094d012528805a0dfd1c002413107c003646269000500800481260bd0812c0392f800d80a55180010080015b082e488014065320001c07b07800da0821f650001f4825001b3cc0002082777b0003b080880802821001a4080f28779840052043818004407b590007013a6d000140825e41000128804c946470003c08004490143e8804a08005770072ac8378080036d03cfd480840aa114001803cb5c005201a1a800aa08000830278bc80040acc53900000c8018648a74000608033a1006060800e08016971b80fc80e808001850304bc806c0800aab769d948014080014b02072c806a080085d1553a081047bb078004c0807e470003c0800e17cd7c00100846a5900003c80e408e88400f008013d90159fc80140840d5900025c8196080016702c23881580800e4b0dbc388252,
  0x565b80005e08068bd002bbc80360800be90048d880140506f0010003d0b0000e0805a3b014434801ed06e08004c1a88c0002c02f4c8004c080152919fbf0805a08082070013a48008080095900998c801e0803eb9026db0800c08003a1097f588204080017b39b57083e8080b6b3002ee0817c1e16a8004008000df08000f11af1790024b53920008a7a7cb4000e28f07000481e436000cc08059ed0006588004068640002401b018000e61b2cc002e082dba7000180800c021048002c082ace5000290805808001fd0e9b20802a080854b00077480264b0c40015c14d638003408027af0049e080562fb22c02acd95c2c017e03cde00060080008b080013d09fba1023008000e508001a50d1381003608009ef5f506c80062d7c8800040a3e00005a082a2b100035480081737dc001c04446c00260990f8000409058a500003080ce08010af0a302482d6,
  0x8018670013808002080521500200c8012080e5cf00063880b208000e508001fd0a1b45002a08025cd0017a0807408005c90035f882e8138a18026415212000280800869016e3080420610440012080ada50098e8800e08a37db00001c801c08000e31003ec802a0801e0b000a80801a9320d4003c0835c110003f48004080fbc300095480e627400000481f6390002e08002c503fa5c80081879cc0040083178d00035480309c5d2400d489a49402bc08209a70012b480120800377c05ee0804816fc500042080050b01f8cc80669579000012080043f01f92c82700800a5700474c80f06e10b4002a080ac610013c8805a0801f4b000cb4809068edac009c1ef2c4003208001f3009e388004d3cb3000568f36ec00304ec6c4010c04176c0044080095500211c80186f8be400162ab478004a0558f4007201ac30000608059e9000f5c806008006550152248042,
  0x2b8c5400b04d5b4400884f64c400da3107f800ae47deb400280800a3d02aad4800c080cbb3007be48032251600000a080d03d0025ec80123915180062292cb400960810bf5004858813602cd6c0050043814000415300c001aaa9bf0003a0804db1004fa4801e82ab2000680601f000280a74c00242088576f00008c825204188800ee0f552c014c04ba840024081a4ad00049c805808001a3080040f029c65000cd7c5440044080e93b001d5c80100800e87001b5480063f552000444fe668002e034ac4003208010914ac3f88082080015d012f9c8060080163d181974815c0807c8b00044480f00bfc9401760822577000530805ab473c400420801a2d007ce88072080db1100023c8052080468d01e99081b811542002b8b26f1000a8080029501f8a08004080059f5487a8803008041bd00a578809029f868006c,
  0x80002f073e6080201db360000a7f2e94003c0322d400aa4d33000016080672702085c803608132e90012a8800609330c002c0a646c00640800b6f964854800201c4f80016080095f0a4bec801e08001eb6f07b0804803c0c0000608001619c732c80780801df5000ec4800e13b188005e0802905000f9c8006c4bba0001201c68c00b41bb454002408609b500009c800c33c804002a3fb46000060800e6b031884800208401b7000050803a08004b16226bc801a0295e8001e9444ec000a080b4490009a880422ce41c00c607d3880036582144007e0800709d3a8e0803e180001311d76c801608013f900b5f88014080037302ffb080ee08001a5013e0c80da08009770028c082e601eb04039c087ddfb000024808c19496c0040085475100036c80184a28e4008c08032c9004474801201db78003c2911c0001208006231a1ff48028,
  0x805261003ea081ec08001bb1963f88056085a74f0002e4804097800c0062081208b0049b8810608084410007d4800e082a6910001d084a2080101f055ee48026039c20001e01a854000c080022d02d844803c08061e100386c8042081124f002d508046020f1c004a0802ee7000f108006c9712400280800c6d00254480084b8c6c001e0239c80036080476f001bf48030080036d00d64c8064715e6c000803ea8c00520774c000080292300072bf5904003c60cab4001e08011810f67a8801653abac00260a75600042084cac00b408007cd024e74810608000b3696c4880a8094068001a5f453c001e0801b59050a6880220800905010e2480180657b40008080028101b10c800a0800a6f030ed08044033008002211f4e400200800b11027034800a293070003202098403960e8be001980659500372080c7fd0022e48076,
  0x8000f101b25480183b9d8c001e0800c4101174080640805c7700328880c2c4a8b4001c20dd5c00120801f9100aae88018080099b003ac880085ef678003cc7be600030120380009a01b0b4001a03b60800481e8228000a0d2a1400125cc9d0003608018e500b03480c6085d91d0001688468bd121803c208257690001cc803041c8e4004834b3f400fa0838cd70001e080de9c128400088c4254002a03e50000287cb390000c11bc98000e55d51c0036574970002a080051704c73c801c0801e95040fbc80020dc480005aaa9f2c0028096edff00000c806808220210002ec8010085ec03000204800843a96c00060913be10000108024192cf80006080175d02605c80040809eb3003c6c803c0801f0d00455480180995df100000c800e080052763aff08012655234007c0801bbf0037d4805a7bbb800030,
  0x8119e70001f8808a08002dd1043f480ec080160f0011fc80660843500046080a53b0001a48014088e64002808006f105f6f48030b862cc00500800841004f3c8046080043f311220801808001f301893080660508a4003c0800035270b7c804208357ef0002588018408228009c08333910003c0800e08080770001c4803a03c3f0004e8cc10c005408a114700005480060800b8d0772e0827e08008ef0044cc807e42f8f800ee03021c01e235628801d408030670006a080600a2160004c481998008c080377f002110808a026d5c006c09043fb0000148004081bb83001944809c08070ab0172148048080092f036474804208000fb2a50108006080096b02006480300802bf9001d1c800c08002a10b39c4802c13936c004c08020c301788c81dc03b6b40016046c98005c08011fb1ec2e080580801efd00bb5081820d61ec004c04b4d401aa0800025080004f3cbf4103c20801bd90061b48048,
  0x8001a501988480024002280034080d45f0001208008080fb2d00071080120802cff001dec81060800ad90083a081640806f790047d88028080b15b00b0e8801ea609d400e00801693001c3c825e510a1001922f7164003adab698000602bfa40006080008908001010c31e10044080064113d6c8803408026dd001d10801808026050a8300801a08016cf015c5c805e08d0f0002c0202a8002e08029a700276c804e08006fb5214c080240bc4780006050814003808006d300751c8004080003b24cec48054080050306ac8c804234a0b8006c080048b00975080120800d0f0023dc803c081bbef001f2c80123b289000060c02ac0054054abc009208012b9045f28807c08000c164b420804a08012b520b11480c00829e3f00032c80463c1bc0001887fb10008c080179f0a19f8802e08001bb02d23480ce080021d00d48080400800dab36c00080920802a6d00a5648198083a0c700004c80a22743180040,
  0x826e2c007e0801db7004028802a031fc4003a07f1a0002a080130d1353e48032080062f006e788004070920000808071c3005b10801c0800269157368806e080018d00e204802a08005cb01a618801c08311170002d0801408006cd03c668804834ff48000c08329bd0008e08028082a17b0003f0804a1ad8a400180800ef90040dc8012808ce80036a25c14001e092e06300004080300804e0b00a6608012080009501f57c80300938ce500002c80b4080110500a6b481140820651000efc802e049e30003608001990569c480089909a401360804cf1001cf884800c817800080800cfb004e5880883079980038080076d0022e880220806d5d01dc4c8002080028d01c070828829d3a0000c08006230196b88016080417700435c8014080e1b50019fc80460800c8300433880440801da70271a0804808000bf0ab650803a080007f08000b5031b3d00fe0801147000fe08006080004908002e703172d00222a8a300036080658d011ed4800c,
  0x81e28006243dbc4001c13932c004a08127210043b88088080013d00ccd880020800337007f0c800a0807fcd0016508060116a30002a08002ef02fdb4804a1cbd8800400801391001a588038080894d0001d8800408000ad178470802a0800f6b00920480f03720e4002a115818004e1ca82c006829e2140036083fdbb00031081b006a6d00172029784014c0800ce3031b4482da080049d0057008032157eac00061e9d7000a60801aff0572dc807e080082324cc788084080051b0627c08050080366b00326080240cafd80016080238f00ea248018080793f00a70480507834ac005808007613948e4803e8db3b000580800c9107668080240d8ca802900800bc302a608802e01eb7c0008091167f00001c801e2be4f000c051b7b000222206d404325fa01802d6080374500c4ec80120bef980044882110006408016390ac5a88002,
  0x80123105983080160800a13007a7c8296081dcab000d58807206f62c0028082d96700024c803623959800780813b1f0000d8812c08008a500513080aa080191b00548c811a086648010c12cb7000c6033504001488654400120be2b8003638572c003003d52c022603fa2000808d602000be02ee9c00320800061080006b18c9810052048d14001203b028018cb015a0015e01cc6c01d20801d95003fc08008080d1950004f080280800233017fa0801808000fb0406b0806e9069ac001e09fc823000008803a0800ae70077c480261a3a0800b8080011b250d888006c21bac002a46b4c80032134f5c008a0811f0b002ab081500800de5076c7081fe08009ad00234481da477bc003060800c115386048052c76a7000382207e0000a03a49400360800445049620805408021970013688054080028d0f74d0803e9fa0fc0046,
  0x81c36100076c800a08002e32a855080440b1568003c0800757002e1080ea45772c00344926fc005608121d5000208803001aa88000c082218f0005f0800a08005f309798c80020800e710068c8803c08047fb002000808808072d7006cf0804a080069d00386c829e0802a4f0038a0805c305e7800580800d2d7f3a588050052778007e51e00c0034080068300594c8008084263700032c812c08006f1003a2484500801fbb06580c803418672c00600d8a2c0032080055100fe6080400ce3a0001e1bf53400440802c810006ac800a08e0b5b00004880121ebe140096080011b097d88835608008ef001d5480240804dc9007ef4801c9d827c001a08023e3001ee8802e0800d21001af4804e0f0060005a08178030017dc802408016e501097480060800259093eb8806ea5490c0046081de790002d08054088ff21000108802c081c0c90000b0803449f458002a0800b231cd1248026144f38003c,
  0x4e4bc00501341ec01740504d4007e02c3e000180800269014ab0810208205c300015480fc085baed000074803a080008901b300800c0800ac100aab8801e080078b1f40c4804e5c78d0002a0805e2d00c5c480203bfedc004602a810001a6172cc008a0f7ca800220801db3008d9c802408001a501d5d48006049d70000603555c00540cdb84009e0824c1f0009a081000800751010b608360a259a000c00566a0004a0be784002e604470010a0a03815000014807c0bd29401bc8c6eec008408000a3094b9c805005909c002208115f10001808062080158f0042ac804c0801b6500117c801a080163900143080540801ec1000b3880180801a35000fe8804e1000025c25a2480340801b3b038a0c805c08015cd001594800a020c58001e080222100b1fc802c04a414009c08000bf52540c804008228290008dc84b038487c013802d3840014,
  0x4d85c00b0197b1c0084352bf402169f1c78029a08027c500e59c826e0800377007068804808015b5001cc880364af76c0006080c31100063080e006b2300004ca4958001e091ac4005c07615c009a080050300480080680a31e950000108024063418008e02bee4001e0800115080041b014191000e0801f9d002a8c801c080234500858c80a852623c02060800b5112f76081b002e180041406f41800280c856800148c30e000040800f070445f880ba05f6ac00360800ad90934388002080203300a924800a08000fb00f960800e08062ad0035ec807e0803259003c28802808011c500f4388078bd8508006c01deb0001a08030fd000914800ab70918008002a2a8003c54f8b0003ac0b46c00301c7ff400060897ea7000030800e0bda0c002e080134500e9b880120813edd002394802403fbac001e0806b890060f08066,
  0x7bda8001208005ab002f9c802803bd9c000c080917b00969c801e08024cd001c8082ae0894f4011a0804787000a9081cc1f8d3800120220ec00080800fe9044144800c0806e950105a4803cbee4ac007c0800d03040ddc8060080229f00371480480801ec1000a2c803c5d48cc001408002ab0a8e0cc034080385300d62c803608006d301657881e201dccc016c080046902d414804e71baa0004e08130eb00209480020805ea50007008060037540012c08008e9009988837c12543001264491b4000e08008e106fbd8802808b0d59000018802c0dbe6000644dba5800480802209000e2880bc081a693001b708048080521f00148080780ffbb0004e0800053033ba4805808005e7008a848014080009d040c04800a0426a800cc0800755098d30801e143b44007208001b108002090db57100e0080d76b0001708028d5dec00074080095f0074088018170a68003c11b3f0000a,
  0x163d8c00160821d3f000180803808007d30741d080404662f0000e0800a9fac130c8018034d24004210bd4000060896fdf0000748036100ef8001e1b0c1400105d081c002ca3af740028080018d022cec80ce080038b04c078810830f2180010080722f00439880900c9ca8002403dbf00006080015b02090480020800b89014b008042a800dc009c165374010c080030518c90c808a0976f8033838433802fe69065400cc0b829c004a6d2c80002417ff680076271074006c1921d4000e0800ce50a5ea880060800071a0bbe480121d9588000c097e500034080038f64bee880660805363037b84809219b658003c1cd540003c0801cf30d11c8800c080157f222e3080480800293021be08046080128f03c7a4800e08068d70008f8800c2265a00028081d7890000f08008080007107b80084240800eed0df9388038,
  0x1221f4004e08315250003d0802a080883700292c805408000b508003b904d9d500400809ca3000dec802a1d6fa000e4080038b028728802051df8800903c338802ac08001b11b38e0809608001df0636d4859a0800c5f0100c0804c109f980024082b871000120800e0811359000b3c80240803b4500041c8046080016708001c90465310030395bb0006c08518800140f2d500054182218002e0838be10003fc800803d54c008442043c005e4a6d18000e3c7a8c002408021a1001c1c801001c494002a080f0ad0047a08008c0d4b00016083486700009c800c080049300600c804e0800647014bb0803883e400008e146004003001b5c4004885ed1400504e6074000a11184001c2080245f0fb52c80ae01cda005580804d95026df080b4080395b0349f88186080817d001c14800208000a308000a736a9a9001e08263d70000a4804601e2100050bd90100012,
  0x805a13001d70800e01d30c0012080296f0009b08046080083f0038048054081f62700057c80300800e7500c3fc8048594e7c00680819ba30010b4802e0a3e60000e3a291c0004080980900018c801e08074b7001140800c0800c95001d588018080325d00d1588002029b94005208001d31a343080480bc1c0000808003a96ea530826808001df01d52080ea481ecc000c49a9dc001e03067800062dce7c003c08004a3014c94806e08002b3009c6880ee0e8f2c05ca08069bb0027d8800e8b954c00360805873002420801608eefe500003c806c08006a1169bcc8002027cb80004080011b0d1c70807e0800e1d1bde9c802008d157300004c8006323608001e080065b04e61480422accf800360288c40048080009d1084fc8034080069d003ccc8002080017b015fa0807e0810a0f00161c804611ff5800140804819009010804e082ccb700038c80060809cf1001ad8803a029ae40044,
  0x44a400082080079d005b8c801a171c98007808013c3006b18801639d6a4000c15a9d400120b3790000c0823c570000a88012044b74005a1449c0004e08005c9006d8c802408006adaea5e480244fe96c000e0800f43000f58803603b30c0054080109301cbac801e0d07a8009402418000f203b38c002a7faae8000ac4f944009c0804c2100201c807a0d3c5802ec08008690842108110ae0b3000e89f8ac001d4080260b032ce88032081ccc70002cc804608020b908e1b880480806157025c08806808294bf0008388016080060d0197948086086090d000070801025c0b0002c09c8daf000008807608097eb004d0480620830227000a28800a08df49500003c802a7ba080002021c9400064080b2d3000408801a32ff3c0016027eb8001409e53d100001083e40801505061798859a645ebc00b208019db16fe9080140811b15000758801c,
  0x81f8190001088056083a75100020c81120802507000a388050080be9f004e0880102737c8008608023e300f9a4801c080133707cd9480e403dd64051808a2767000034808e0802fc301ee70800e08005d100c8e4800c06647c001604791000c8504280001c0803d79017b38802c18ddb00120463f30007601c50c003e0800259041978809c1b2350002406f178002e080031d01b4a4801e41ebf000020f09ac006618c6a0004c6d486800660800ffd483ad4800203b978009a02ea94001805f3c40074d6b8740064080223100162c8018080012502c46c803008014b10017ac85b8085a64000e5cb5b802a0080184d024d88803408003b30119a080144540a800280801843002568815c08005cb0cfb70800808091130003a0800c0882f8d00002880180474580012083b34001002b59c000e03c4b8000c08025f70b8d208030,
  0x800407ad2ce0809605aaec004a0807d39006e608030080a56d0026c0801e039a6c000a080d23b007cb08002080085d00c1cc80520800241230b988068085f99b00012880401fca2800500800059034bc8804c08068690006c08038084018f000110805e085fe210001bc820a062e80001e06956400024d1940004664e7440014d1323c0012024608006408000a708002830dce6100140800761007828800408016cf29a2d0801e21ecf40032922d5000ae1c8b2c017e0321180176a586cc04a2081ac0f00043881160bb07c0066080025f008e30800c080875b0005d8803c08005030d8940804214db6c000c8694bc002a090d10001c08005d100b65880120646d4000c03f8040072080085d7f33c8805070a1f8000a08004b195a75c8006081a2a3001c9880140814323000eb0806408039a1043a58805a0800ec33b80bc8090082c6a7000174803207f190001c,
  0x140fb000300a375000480800335005a20801e080321d0420dc8048080336b00dc5480185aff0400180803c1701367c803449c46400c208060ad0004a880060fe134004c9a914c00025577e0006408aa38003205cf9c01f00800c2f0c492c823c080094302b87c8016084f6810002708024022458007403664000640811299001a5880e00807ce5001c188016046e24009e0800c0b0372508004080468b009b88808c080022d0256f0805a08016db000b6c8046ccff30006208004a30805fc80d6080e1d100120080bc8afb9801d80dee58001a0a6d74001e3dcc28000c10d2d0001c080042703ed788012080002908002cf0c5acd0050265aa4009a0800823838aa080240801acf05ef98801e03b6f4001a023128004c0973b0006c66ca6805b42f10b0000a0902ac000e08041ab0012a08016081db610000fc809208079930198708058,
  0x9f6fb40012080002f080005305c0a10020ba96e00022080028d11f5d4800e08472d300010080345a034800440801e71076d30801e31a6440186080038b0662f8811e72462c00ba081245b00106883d40b63f0027a08004eb0208448036080134500e9d0803c080ba0d000468803e1ba1840028135ccc0002080b82b002f488010080092b0880c8801a08007f702710c802408ebd4000a021f48000c01f800001247ba1c00a2080ef9f000af8801a1169fc002e08024df0054a880bc0818ac70000d0802a08053b90011848054aa937400c454a6ec0018395bbc0146c8d13003760801feb001464817409318c027c0803dbb0190ec80480506040080c78d04001808030a3006b9c801e037798000c08054a9001df0805408011813b4788802a080ccd10005b48004069a2c001e7db4d0001208002a100789c80bc0497140022080568f0080d08080,
  0x329088000e08019311c48f4806008e68a900001480300800dcd0019f4808e08009ef755ee0817003148001c80800f95003310845c082119d0007a880180800347004b68802236f774007ab4aaf0003a0802089003774801a1164e8013617c3c4003009ffcc000659aed0002402d6a800120805c51005214802001a1ec0060080013302e0548084081ab810001c4801c51b2ec004e07d6e800540801723037da0813808a6723000030803c1541e80006351d44001e080bf330013b08096098d3c0026276d78000c143f200016080045d03252c8056080103900f538809c080166d00125081b60c874c019c08727ed0000248414080009d08001c10ab4ed00c808001b7009cac805408752110000d4812abfa1f8011a08001cf0117b4801a01fa30001808002a124dbe08012226424003608c270003a08108df0016a4800c738b94000829735c0058,
  0x800ec333cc34820e0800745005c888018080a3a500e478800226fa5c005408039a1004acc800608005ab00eec0801cc2c058002a0800af10b4b04805a08008bf03a200806c080062f00cb88805408243cd000d80803017322000080801feb0081d0809aaca16c0008084e8530002bc800a026778008408033b9000990806c080e90b0007088002080179f000c5c802ec2953800a49917b0006008005bf08006df005571002e16269c00263f3ef8002a0815a9900028c80f6b740a804a40804bd900614080c40c79c80042080016f022f74809808008ef0032fc80ac080018d048e64809004974c000e0ee550001c080e447000ac8800c83bf200014107e28001c08005db0038408072080035f00ffe480121319e80060081e3d70000a8800202c9840034080233301d28c808a080132d0038b8801e0800c2501da9c8048080048b028aac800608003fb1637a080680889d000b40efe180058,
  0x31e1c002208000590cf22880a449e680031e080026b01acd48016081a73b001398803c219a200062bf6314001c2be2040036049338003e083e67d00007c802408e7afd00001480900800fb501d11c833402a27c028a082027f00014880244736f000480800b5d09cd00801c080387d051f18804887c4f8000c0d87e0006203cd9c002e08083ed001b00802a080159b017034802c08087f70001fc80400890c4700011480b608f29050000288028089e41900007880fe0813c1b00103c804e074380002e0800a1f04fbcc81800800f7f002fac800c0803cf700897c8068080065306fd3c8006080035b482530803608004cf01d5cc801e0ea188002e08002dd00651c802601aba0001c082150f000258803c080000d23e470800833ef2001680f08f000342adde8000e04e67c00100b3c7c00360800883052d40809604b8c401160800ce301c3a884201e725802b2,
  0x8002f9040d1c802008fa040076080bed9003390801e023fdc002a0800da32627a08012080023300a71c8084039d44005a0801c19000cc080f8080356500131080a208001f303fadc81b6080855d008f2080cc08028c100a298800a080220f132a7480908e36bc0060080357d00077480186b3d2400480c077400262eb9c800060811a4d0005a4802e0824c4f00096080120800ceb006c3c807802f4b4000208035dd010d38800401e480003ccd70880132080ddcf006edc80e408002090338ac81460801efd008950803c80e8f80130087bfeb0001388032048b6c00c4080962f00ce64840a082f92f000308802a0452a400040800ae70a8d5c80780801ee303fe348050083d6af00013c807c1e76bc007a0800a810015e08030081097f000340804021b1c0005aa83f6c008a080013900fe888048080037102abb8803208061c7005bc4801208074ab00b4a0805408412730000b8808808003fb0530e8800e,
  0x4819800014055e38000a2e3e84003608357d900055880720f36b4000e057098001258f034003621b348003c0800a970ba4d080220802b3f0006b480320992f8001811a808008e080a03f0039fc8018022b6c00d2081f26d000228806809d5e80042095077300001c81ea022f200138080e0f900393080fc080521f005d7880a2080a321000624807e05548800320801e1700493480e86433d4001a0817e870006d08220080034709eeb08182080179500320c80060804327020480806448e148007e080112d1275b48008cd71740016080005308003290ef881002c0f52e800a80800c0b06b0388016080042d08c37c8026490a60002a080609d0007b480308762cc00300b46a400dc08005d17d2134823c03ec4400e40fc38c00de080262701e5688010080283f075b28802ca5d1e00094080166d0099488036030594001205602800c6,
  0x808d0008201ad84002a0800029080064d062a49001e13ec3c00020802c1700332880960802573004b5c800a0ff3a800fcb38fe0002c09c5ed10000088010080154122e2e8800e080047f00755c81d203c4c801ac080037104aff0839608faa71000014804608007c900aa288338b36218004e2ac6ac003a08000b308003c7088c99000c08001df00bac0801a5cedb4001008001671302b480140db89c001808c52400460802b13000b28809202788c002808d7ae900006c80360800cb51b8e988018042468008402e0b0001a1ee72c00dc748f74003008005930c564c80720800d4f0036c080240801bd1135ca8815652abd4012608517c900030080a40801949000a88801e0805aa1006ba480b406928c00360800137080025f0414f900600806227008ac881b40800517015a8080600828d8f0003c08086080fc7300014c820e21a548020c08214a9001580804e08a058300001c80a0080258d0556ec8012,
  0x8810670000f082f00804dc90329f0824a080017586697c803607155000d808004a3008c408002982f4c00702efee4003e2064a000ae399fec002825e96c000c08001df05d35480360800f5b0d7e50800808048f701882080d80607d00090367c1000666c4ba40046080019902161881326cfb4c001408c77fb000064813608009eb08778080fe591d5401a20368400020080058f00d400850a39cab400880b7da40014058714002208025b101c8f08030080305b01cd10808c08893ab000058806ab2008c0006058ba80008080030102fc98803a08010f3168d5c80303219e4004208018b900f9f080c2082f29d00067480220804ce103a698809608024f5000c9c8008081714100088480dcd8df7400087417b4000c01aa2c00b81c4f4c001e080085f00a7a0808a0802fed00786c8048088fda3000084804408003ad00e674802e080028308005fb006fa90014,
  0x483f0001808004bd037f2080d8045ab0000c4ee44800420885dfb000054800e080142f212ba88012309bfc003608000610aecf8806c0bd6d0001201a7ac008a4bf71800220881b1d00006c80081d4c64009603cb180112080410900df2c8024c044dc00120cfee8002a08000a746ec54800c553ca4003e0805675000a6080042b6278002c0803daf000980801c0800035398e38804a08000ef082454810805b0fc0006080b1310011788768235348003605108c002e82d70000d4080e53f006f2880163603fc003026f5ec002036958c003c6982ac00101d79b4001e08000ad036c18803c88f2c0008c0d167800b2050694008c07c8ec000a2b3a28000617be6c006208ba48000a0a5b4c0014051a240010080028d00780c803c0801f7b06aac4809655c9c800fc,
  0x158554011e082b31b000678813808004e1aa9808803e0886bb50000d4802e082395f00042082f4080014b028248803608003f50070d480140813b110015dc8016497208002c4168a0007809d7900004985548000208006fb43ea5480dcd22f1c00500801b470f3494800c081ea9d0011cc80060364b800420681d4004e080027708004bd00ab09030c08003f10048508096cac51c01c20e6900003c034cb8001c08057d10011d08048080074f0066c0804208077ef00f48c80a20802e7f0911b88002080de6d0007cc801208002d7485210800a32dad400b40590c4001486009c0052cceaa8006611d00c003008008ef032d9c800805cb34001c08035a101d004800c0383c400727451b800240804f09004470803264418c003008003cb010db4804608002cf00c18082520907b99000024801a0801f51000a1885140801d7b000a80806e08451fd0001b480ba0df9f00010,
  0x804291055ff4803a0800119080014b25b8b900b40807c8b0005a0803c08045af03aea88054080006108003a9037b01000e01c31c00047d31fc001a02777800de0802e190007e481ec0abe9c038a08073c9006200801e0852b5500002c800452b8ac0014cb4adc0030080451100053c80222645100030080107b0ac9b08066052e2400064d35c8001e0821a0900083480120bcad8001a08015110010dc80d008008dd10faac816406b17c00c0080266500076c81bc081da9500079c80f654ca18000a08002930957cc803602a88800d20801d87000f6c8210127d6400060c1218000e03cb6c000c1cb53c001c9164340006080015d025a10806808022a305e0c0806408393350000a8805a01aa0c00ba06c99003a408d99fd000028808a0876dc0034100001f762b04800811d32c0066037730000a0aca94002608009711d2cd080108de4900026,
  0x662f00027408000531b7638805a49ec3c00440b2afc001c080245f0682bc80180800443007e24802408000d30458c4805a0cc1980036ac6af40002083f8ad00006880123e1e3c003c0737d4000601f4e0008408004551a187880e81fb018004e054894008c08d681d00006482980800a8b5f787c80ae0800ac1005f88803e28000055bc904804e080009d029c50804640638c005a08069c100543080500814c450030108004080021d027378803e8571c4014e08009ef01959080140f4b3802f805bdb8000e083348500007480120840513000118800a08019a904df1c80200806d4008a0811a3b004510801ca6a41800368fbcbc00080297ac000aa2be0801340800f47001dc0800c5dae5800120800aa90142ac8034594bc4003c08005bfc17ab480180807a05004794804a080f751000a60804208036070131bc803a08060bb00de7880bc03359002fa,
  0x3c0b403c20800191080055701e0d10060080a3550013f0803c0800761003038803c0dc4e0002408000b3027cc8801c36de60000c081a3d10008b880cc0852fc3000030802065c5700072112e8c0028080092500bbec807808001910ac76482d80798bc00160805beb005610802c01e41800220afa4c000608008051dbba8808c1477900040080028dcc62108062080118102f47c800a08024c50128b88012026f640014080050b0164b4800608018df118b80804008052ff017100800613e33c0006080368f000d988018080658f002448802408193df0013b08002080095f0093f4800c08013d501f81c8010143f3400480859363000084808a03cc30003c0a0cf8045619880400a40800481d1b7a4808a0800823277e7080480808cc5000980800a08025f701af34804a24408800b4080040f01d4d08006081bacf0002d4801cc5964c00560800e4b01eb80802ebc34840024db75cc01ee,
  0x791f00036bdfa0c002408045d9028d3c8010080151f0074048342080a2a90003d8804a0800d13075a7c809613fca800060800d0300239c8078080586f000494802e08008f93582c0801809e6d0005426584800427aa6e400080800be1006a3c80060803a4b04e4288024085826d00008080728e5adc003c29e4d4001e0a8a78000a080003b08001372c8aad00ba0803d7b01c5608140066be001260d9eac02400813c7f0000f481a208043a900315080ce112d3c0040080384b0004bc801a080028d01138080245733c80094b712f0002a0955c0900000c80060801b6b001b308014080139309c6f8801e08015490015f4804665cac0006e08530d700010482801fc7dc01e0080490d00387c802c5e8c3400300805bf1007aa4802832d93c009e08004090064a08004043d5800aa08005b3316aec802e080074f29e2a88072080257300375c801a02e81000720ea8d4004c,
  0x1f004c01f608027d101cbf0835608073c100202c80164601b800020808e79006fbc804602c2f80098059de800f6020abc00280b787c004a080a18d000188803a086342100018c81e60800ddb0029e88002080346304a45c801208004250053e08046a1475c00546fdc4400240b0544006821b9ec009408834ad00012c800221c29800a608019db0c18b4804a08004c103b7e881982542480238080068552342881b20285ac004c461b14000e08001fd0086f0804c080413b01840880240818b59000db080c20802b4f00ba34800a0800c2f004f08805c397ba000281d4ed0000808054e900058080240800a13011ab8802808001850abca880060240540030080057701542c80de0800059080009d8cfdc100e408193450003a88248080d117001e68817e08001c9cb646c804201add800a40800059080021d038c6100063416ec00040e0ba400320804553000508801001e078002c,
  0x8009490038e88014c9ba70001e08020690017b480a6082036500025880d4374c80018408018670108d880cc08015430058e0800e1498fc00d808014b7266d8c802409bb5f3000014808e3667b0006204de04008a0800527024c2882440801d3f0010508018d23360000c080064703e11880240800c4102db40802c080016103d3a8819e0808bfd00119c808801c974001e06132000068c913c007208c8b000bc08044c90241d881f208011830274ac800a0801bf7001680802601c42c009c0800d8500a62481325f56b800840c2ed0000a08ab1c0096081e67f0001b080300de7b0000e082afbf00025c80b80821ac70003e4814a084150018cb7c19800240800935008430801222fcd4000201d498000c0886d01000070803a080621700551480080809a1b000bbc800a03b4a8016860649800980bd268000c05b8800064092628006e,
  0x9dba4003a080234500933080c0080046940d9d082d6080031d0081fc802008062e9000f64802a250310000a0808963000aec803c08079c900036c8008080038b04bdfc80460800595390be88102d166dc0360080cd5100027c815c3cf9240020080006708002a10d0ae50042174038000a7635b400141d7fd4001e923030003c115658004c0800e21096e40807e47b47c0008029854001808040210476a480962024f800f606dd2c0048080763d00033481c6202ef00284bdbb88001648d794006e08000613fdcc0800a0800b2911592c803e03d73000700932d003000803c6b001a70801408001754685f8803c05c8100030080007f08005f30315110028080006d6261008054080028d02dee88024244410002c3bd2780022d8267c0084019e9c00dab48c3800ac077a6000d408023290576c8802403f5300034080011b02a4688018,
  0x53a260005206d2240068086bf4100011c81188dfd140056361f90001236d5ac001c080037106758480660802da1007ab8816e1f0e0c03e4080006108001b10e29bd0096da34a800aa082097b00028c80600800449080044f005e9d00046bb71c017c36ab0400400374f4003c0a2c47500000c809818f434001823836c0010080259f01bfe480202adaec00160946e00012080007f06d38c8002084dd71000058807c080049302154080e0080246701ac00801e0800cb52f8c54808440776400c4081dc4b00030c808008001370b856485343476b4003a2aae78005c24392000400831e8f0000608042080003d080017f845f1d000e08001cf84a18080c40800de5002aa880261fd0140010080259301bfb48032080051530ace88030041a88006a0806085017364806610c188002a080020942aaac800608022910548b8802c0803aa9059b90805a0801edd000e8481063aac100026,
  0x16485c00201f735400ae0cee40001c080ab01001728800c08007e1003e108090080008308003550543f101080801c0005aa6be94003807ae94001e08058030006a080064b22b400a8052e94002803245402100e1ec401ac081d7a100052481f60800a39274890804a0804285000a6c80d20817a3b0000f8801208075a100057480060cb518013c077190001809084000200800373189200809402c028001408050ef037bd0805250c72400480812373003fe480440803235000f8c801c08002bd03510c800608000fb08001af01a431007408007cd00494882ac03a3d002700808b1300b93082a00802273000d7080b415c9f8000c058970002e08093ef000ef48018080094901071c808a08000b308000bf02cb510018080147503f90080240805455015b58800c294360001a021614000408001a373563c8042080018d03b8e0802a08089230001a4800c0807d0900069c801202e9500098,
  0x80091d0128f48020080024b008bcc800a9f6108001a08072f5014854805234017000182314e0001a07a47c000c08015c100434c8042136270002272bd3c00ec073754009c60b00c00360802f6f092c9082e610d664006208023f300d1808028081dae3000150823031e77001da0f548c00160800b89002910803cb678e800b00800241107ea880700803775000648806c08dea0001808006d9296af08006080002521da04800809073c009a59fca00032245024003a0800e87000f7880a8041358005c7f4900000c08088fd001bb8802a03583c0028080519700216c8032122ce000060801a6b023c6c800a080003b08000fb08f3410066349d7c0050080058f34cf64820a08009c700e140846808031990032b080dc148d28003c0801517001ec08038080950900065080340800a31002418803c0803fd305cfd0805a04b7440008212da40028,
  0x170f680022080259701164c80120804613000b40800e080aa400dc08003d7081f6c80540418bc000608477550000488006080175d000fb4800e0801a230d75d0807e2fa7c400400839d93000084801a080cf5500802080a8080411100059080ba10259c02ca09c02800b40985c6f00002080040338280024080328d004cb080661000061179a6c80aa021a700034080049d004ff88084080095f04c140805603226c00226f0c9000308e3ef0000c0801b731dd3a8804e089441d0000e4803001b06c001808c5bc000801de94001279f6a8003408008f5a0a430800673b29400240532bc003c0829af500009c8122080e1cb001e8081307e3ea00416080290300056c80063840c8000a08004ff08c604801203f7b00056dbab74000a080336b001530804e0800d8d489d14809c3a4a84016a080356f026f9880f4084e691000060812808023f90875f0800a,
  0x8003d17895a080266b861c003408116dd00015c80080824f2b000ecc801cc6a494003c01b7ec006240b8a802407a6f6801b4080102b072d80801808004930284d081e6080051700542480900804d2900e3c4814a094ad000084769c000be7ed4c401b6080335f0008e88050080089b28f6b8803c1d81c0001e10a46400120803ff101736080281d8410009001e7b000020800bdd00167c80421c7618007c08125d700015080ce50704401ec331c8400120800c5b20e1f880c008197e10013b8822e08005650925cc80540800c5f0021c4805e080002509781880b0085374f00003880ae080334700199c80160801bd70f8250805a06bf1c001208a27cd00001880f6096ac2f00000c8050080611300b494800402585400060367c80090085f4c70000a8801a0a753c014e253cc802ea080013308001c90de80d0082080ecf5006b7080780807c37003d8080080800fd9003b908024,
  0x305abc009c07471400ee0802807000c008114095534b00001884460800de700c41c8034036234002408000c708001071764fd003e65a46000485003f0014e02403c01fe0800139414be8800e7bfae400165bd9d0003c08344050001f880500937480004724650002c080570b01031880280e35980014084621300004080d208111670010e4801601a7f00068080889300946080601b2960006008056b1009ce0802a21aeec000c21379400180745c4007008016b500a794818047ad4401d62bf808008808032ad026fe88044080353b002ea0805a08003f5120ea4803c12719c000c20d33400280e2a7c006621588001b60e3454020608029a100e5a8800c89099000d00800a570a2ff0800208028db0080d48028150a2c000e08002f9256e20801e04a8ac000a08170bd002190807205c784000208000970499588004,
  0xaa7a801e0080015d7f9ab8800808000d3080016704bb39001076096800180804fdb000318807e08004eb0214d4812608758530001808098117f1000040800b236175f880300800b8d0060a88020080094301faa88006080564b00247c8004907f44000e097538002ea69e0c005408e5f370000248024080c95300060c81080806809003894801a080082306495880061ba8dc0082080a649000d98804a08273af00016c80b4080321d0532e4804c08000c101ee4c80da080eb8500047085ce02799c000e08283e50003b88004084ebc5000030812e96218c002e0800a3d035e08800c0800059080023b18b101016a037d54001c5978f4002036e4dc000407e4d4007a080022d019028801e082c61d00017c804e615c20002824ae30008c06e0d8011208021dd0010ec809808004cd060dfc801e316498000a0800061080016707a5ed004a080262708c6c08010466560002408000e9025878803608003e50056c4802c,
  0x80003dccaab8803c0cace00020080001708002330ef42100480806c5b011810803c08006fd013fb8808208004a90393e480060f7278001e88f3a4000c0804adb00ec7c802a0807705010f20800c6bda680036089d1a500009c8036080002f07aaf08048080c1810074a08074020968015ca3d9c000c00802b3d000640842c1a8c580028ab9cd8003c081189d002be0813208005d101a844804401bafc026a0800377062b608018043810000404d7a8003e200abc001c499ca400540803afd00a284800c3c3bac000612b08800720800599008b8c80080800653003064802808188cf002244801e080020900fc4880060dd274000604a0d0009c2f0e68003c08002a1569be081200800cf7001620801a053ca4002e087d4910000f0801208038e300885c80382ca4e400180c10ca7000004804c022ee4001e048f78001a37c3b401260800607080d088448,
  0x8004a900858080b40807e3500319880780c5628000e080080f1ea69c807e080383500167080241aab08009a1acc94003c0802717006fb4801822b48c00200800e8f06638c81721feac8021e09c24400ee08b290002005e6d0001051c6f00042080004f2ca39c803ca9737c005a3c02a00030080bcd100024080481b50700054080119b2172d88122045ecc014208005f307e540811642adfc0022080152502d99080020800d69010334807e08004bd00415080121371d4006608001af00a1e0803a0f73ec008c0829d4100027482820800bcf001c7080464383fc0002157240001264f6cc0004019ecc00cc34cd4c00a408009adc353bc822c41163c007e080058f035ee080080cf7f0008a0802a1d01ae3c82700800335035a6481a408398150000bc801c08016970b9664801e080042700d1a0801251930c000c08001c90082ec8006,
  0x80040900e18480da02915800460800083139aac80300803d2100060c807e0801e3d059e50800868e9400028100000d08000bf7705510024080664701aad8806608017f300099c8008080d4f50010e480280800ce301bec4800c19bb1c00142c40ac00840801b230090bc801e0801609010cd88012089b59f000064806c04e20c001008005ab097e0c80360800d690018f0804203cccc003c08084cd00044480120803745000f90801e083ba400060800ae50020b8802a08019930011948008075e6c00340802cad05a12c809808046130172e480fa080ef450001c88024279ab0005c08002f509ecc880288a1d5800ae080038b54a5cc8006080013d024360803ca6a388000c2aaa1000561e1294000c08001b708006fb00835500b408005c9008f8483f6080094d037768837e08010f3144f94801808001fd1aae2c801c0800647020ae48012080305501ba508068080007f7bbae0800a04c3d4004e08008710a40108008080045d41c7a08010,
  0x8001df433c80806e08000b309129480b2080ece900024080205a1900001890d45000c611cda4002a0a03100028b7de6000240800ddb0e0718804e0805cbd02a564800c080035586a45c800e080425b0025e8800608017950975f48028080010706bf948026028060018c3150b800d00800a9700b6e8803219a224001c0bb83c0044080ed0700083c80dc08021590047dc811408020a102daec802401b6fc00080802a650029ec8372080013d046f78801605ae7c001a0801cb7067d08819c080dc51002c10801e3e097c0054080267b00540c8012083ac630002b880327c8a3401200800bdd0ffe2481900d974c00120802519001920800e08018850a0ea480b2080026902efe0809e0804025003a7c801817713c002e30bec8003608003df00db84807e080280d000bd0801a09d31c000429178c00200351c4005208001f7080026b04c2f100980804ac3026320878008031730085a0803a,
  0x8002510476ec804608954a9000030803c19cc08003808049630037788036081fbc04000f063c00d808052c900ebd482040800611123a2c80502844d400660216080010080260f0044b8805c0800089080014b0d03410012073bc4001e084e6a3000160801608003d101d2a480123256b0002004c270005808031910004e080b40800a750c7ed880a4080067907f7f0800608098e300324480060a353310000088010291288009e0825771000c2c8024080006b0386848012080059507253080de0804f190007848046083a93d000288800e0443d4007208080ab0003b880b208008a50f60cc8096322a5802f0080035f006b988016080010f15069c80801781740100080085102e8fc81767fe64000060bbc377000004802ab276e000be080014b08c49c801208009a306e4c0803c080001709e148806608000df0ef4fc80b607883000340800b2d177c78801480c180005a01aa4c0006080080f0067c080a0,
  0xb12740028a229ac00480800623046284800208018e516b4f08132080006502cbdc819c0756cc0042080017b028ad0800c0800133080017f0c78a900140800f53166ed080a8020d80000608033a3003dac80540207140082733a88004a08008ad003f94802e0800029080009d0eaca90002080004f08002cf0dab9d001c036054001a138c0801001115e8002645a534009a08044f9034f6882ee080007f08000ad04a88d00029546c8000ab8287c004a0800e8f002c208112dc1604038a080018d080059f011c59020c0814021000fb080b208002a501971c800208000c70517888058080e9a10001688086083ce5900041c80220502980038080187d000aa880060be5dc0012063ed8000c08024d90064f0800405e278000825bf3800240811fd10000d080060801cb501e50c8006080107b264f5880821f77b402b4081700b0001c480c60a9880000a08004a304c6bc80140921eb500001480340b9a6c0020,
  0xd0f84008e08155fb000eb8805a487d340006080189b0080b880cc0811a25000120805a080044f0800649005905003e08004d500a3f081f81a1f40001020d6600356bc98cc0022080058f0edab0806c080015d6358f8802c08006d9005900800408210050002b8800c08000ef0800277014be1000c080cbb30018a881686407b8002005e4f80010080017b01786880c00801fa512d578800c0800511a75e00802c080364d000ab880604370c8003c080128f004c10801c0c8e98001e02661c00800800971383f9c800a08008ad019cf8816208009f71b552c803c08001d301e1bc803c03c5ac00740ed6d4004e11c8900006b3d0dc0064053a2400260a19c5f000010802e076be4000e0a74bf7000008804e081b27100008c803a0801229006be8801a8ef1440004080357d00401480143bc0d400700800cb337b1bc80320800a750111208036080556300be2480960800a39002ba8840c080238f005eb0824e,
  0x66e640005611054c000686d62800363b2e1c00160563100084882ee80044b3f060003408392690003d880a8358d88005a02376c00507b6664010c08000e500fa5c80c808080230001fc8142080074b003a98820c08e0509000010823808002c502142080020805c0b00181c800608000ad1263d080ee02bdac00b6037c5800300a023a900000880280260b8003c08002b3224a608014022e2800e808016cf0df278800c28509000260802f6f000a6480640803fbf040434810408003e524fb6c80f47c6c74000e2146d0000450a948019acdb334001655c548006208010a502e1ec80162a78d8004e07b41400a8083ed2900003c80a4c0a4ec013e0a9787d000008822e59cf54007801dc2c0028036f24008008136b1000184800602f5400004080023b1a044880021705fc00b80fb4fc0038,
  0x95811f000010801c08013d5008c88803285205c005808005d10457a48104642ae400761fdbb0002006e4b0004e080ee67000de4803c08544330000bc80065c8310028615e3ac02420fb8a00070080004708001750567c1005408001a3604458801a08004a301a37480820800133399ae08188080ecad0002f08060083dde900011080724d252c009407d76c000c2aadac0042080013701a32880369e2fbc01640800dfd00ab1c8004080033b080035b00ca7500060800151072de0810a0800e590b191480280a7e7ef00000c80264159900006080292300340c800603b578001e2108fc001e080276d01b520823e080295d0089c485220801b910614a080424e4d34005c08008590393dc805405eb4c006a06c8b8001e14e2cc001e0800293022290800808006110072e0805408836bf00009880240573d000420800dc9002434808217f1a8001a0248ec015c08009a3005aac805e,
  0x1ae2400f607a2e801e6080098900c404861c063fcc005a23c7000026080011903c61c801c05f0dc00184de254004e0ac6b000080800eed0055a080220800883022494800e0227c0001e98d2ec005e1d8308000c30819000ba5e4a0c00260804d51036ef08006085e561000074807c08010b100a92c80320591880006080154900574c80760800d550090f080782bc9e000de0801393278d0c800e0372b8004008006f10091f88024080229d008280800e08001c1038dbc80a279366000545d9758009a080421f001f5c80aa08001f7009a70801c08011fb1c4328803e080218500a1bc825002361c046a08104f90001d8800a0805a4001a080188506e780800a022704004e39bf100014080064d011578804c08069df006ab0806008063c50020d0822e0800593011a0c8014082f03b0003c48006080a223005bc080220805b97002c04802c107254002a,
  0x2c1c0001a08a634008e08016eb016ad0808a21f2ac000e08005d51802c08012515c5c005a0402b800580930d8003208045bb016dec800a0defc0002a084a6a70000b480200801a9300188c801653058000f60c46bc008a0801a87002280800208003cbaa210c881a08000670b1a38809e25cb7c0006083fe9f0001008070080229f085f20802a0833c0100009c802a080181300682880060800071043044804ad35bc80036080069d28cc3c802a13166800180c77c80072080332b00fc6480100803f8b0489b48008021d640012598850006444f778002a08039bf020f04806e08ef3ab000068803a080b32d0003fc803660a758001a0800c9d00b84c802a0800aa93f73108058080006706e820800e1030cc001e083c08009a087d5fd0000cc800e1e3a1800780809535004868806c12b6f000040ae9a8000e853624009606d760001e,
  0x8045ad00108c801a3f1df8005a080568d006464805808001390109d4802a0800071058f20802c08008ad0fa50880be0893bc300002481200723fc00bc40441c003c52cc7c001e08001510ce860811808000594b5af0806e0800cf70767148004080040f16616480260805e7500344080100843b0d00006080360813d8300023480422ac3f0013a08004431b3ee480d00f0b0402480300f401a80801bf700df2c805a374dd800c81560c80108027368000a080224b01dcc4801e08006171994588032080112d16e67c8024085f8c70000a48052080009702c71880c27ffdcc000a080020b08003710337b100122d017400140800bcb02561c80e808f24b900005480a40800edb001e44811a0878980252080059f0238c4818008008832b23648216079e68001608026830034ec8032080548f021a58800a7640c4004e1f0f0800420800287016d3480060b11f800cc201ae0003c0801d410037688054,
  0x80061f008c20807808000c7aa3f50801e0cb5b4002e08011050108d8805c766520001008009050921008018055c5000b04a77900018026b400012080009508002810601e5000a2efc98002a0806631002c6480320800821109490811e08019ab000e948188080a2890008d48666080045d05ae18801008028d507fbd88018589758000e01d0140060872f14002227c16800140801ef700fda0801008002517f578080540806713000558803c0514e00074734dc8005e030864001e080035b02fb808026080006508000d30708dd0036a6f808004605451c001e08010e7022200800608012b5013f74805a0817a1f0003c0806e268b1c001208001757edac080c00803661001040804e0800355007a14823a08005a7033b508310080078b00237081a664d56401a41ca7c40010080609d0041dc801802f304005608003f1da20008064b59488002a02310c0002038020000a,
  0x8008ad003f8c80101cf62c00420800047080004921840102941984f8006e080013d01e58c833408013d5000bf4800807ddec0048080062301b13480960387e8001c081c63100021080249ab3d80038039238004e0800d010a485480600804ab10243ac809c080080f7b4ae4808ad21d30004008001eb8abdf08012044afc000e081e3350002508046080011931fc448008080118d03472c8016080036d0041b8803c135ed0004408011d100600880125adcb4001811bf1c0088083cb1500003c80200e8da4004c1e68ac000e0834f2d000130801208015c50e6884803c0845d1900008c802a08057d1002ae0802a08000b5035fbc806409894f100000c804408053950006ac800c080151f00ab4c801e080062b108668801808022b714772880b808bfff30000188318705b8803d808005d10507d881ce080025100830480020c5b8800600577b8001008001e7026b08804a0202b4000c1b0bfc00ae,
  0x32eae4004c08d38400260808a35001268803408ff40001e02511c0006026a48001e5dbc7c001e08000c73586808002081ac99002014801e080028100c7c0802a1a3e0400360800a57002480806008006071e4dc080d008002ab018ae0809808048550045d080820802a13012aec81b69d0680024008000978f0400819e035f4c006609130802ac08000950800161018121005477ede8002049cb580018a783b800de1cd2fc00540803b8100047c8022a3c4a0006808018130ce6f0800c080092500333880068d9b54001888063c004c36ff9c001e08019cf042d3880980801b7300cc5880700800977ba4e188062032c5c005208186290001b080240806dcd000f7880500802ddf0040d8803674d14c002801b114008608090230002c0801021cc60000e0642c4000c080cd090047cc80044e873c0044080399500043c80480474ac0054,
  0x187b70003a080055d002e8c80060802573002430800208000972447e480160800a99007d40803080eda0000c080163d1a55488006332634006e0803be10483e0804228180c001e01e7a0003c02061800d008039910606d8801e0800f0d009174800c0800be9281034809c042e6400020ef798017a0a9984004008ac9ff000084801e26acd800620802eb100548c802822721401d6317a2804a2080093500e30481040801ddb013b4c801604f0b0005ab62f74000e084c3a5000040804c0801bef03b358801201c04400ec08008cb00725c8036327c4000280801afb012c90801e03a6a40066082e6910001688008051ef8006067bfb8003c08004bd1ec7a08010384000004e1d8e84000c0802c0f00837c8030080037705325c803609108000b408023ad023058813408100970005f08208080259d0041a0811cbeaab801320807ef7001e8c833c,
  0x8037030235f8806008065fb001458805a08015c505d33c80381122dc000608957850000c880e8080089b01fcc88026080546100049c8012982228002e4053b4001e0800161063300800852fcf000240807b8b0002d880ae3e249c005a0800e27045de88010080403f001ed8801a0a771c002408000c5025864802208009eb1b4b7880240801ec5078e10800808029ab0126e0803459edb8058e093084021e08021b3004de0815a075e040030a8c77400182d4914007e0804f2d0016e0801431eec8000c08227f50000a080520800a6f279b6481020800287008e08808c082e273000320801c08008bf0a171880180800b2903e208801a080078b090e6c8004065634003ebefc4000240e60c80018080a7e3000188801e08353a50002cc802408020e700f3d481c608004690f59e880d208022b700132c80861de7a800961a819c04c608018a7006090805052d5f0031808004451cb9808048,
  0x8043330119ac800e0800167104750801e0800277033e9c808a1eed80006c0800b4768c7088298326b68018c1ffaa00036080022dd44084803e0b2bf800423123ec00b24141b0002a0bd114008c08066e300abf48016b92158009e0807cd500f1f480660800c250177d0800a019f5c002a02734802c0031e3801ea0800053080013d31f015006008386570000e4802c0800e8700eb7c800c080fd2b002fe480540810e1700034c80060ea4700034b5ed6800027df614006a08769790000f0803e08004b1080074b00525500665e2578006a57aa1c00c2d26a10007218b0740060080892d0019ac81da1b44380006cf4f3400280801d5d00174c8030080016f08003d100aca500060802f4d017310801e58ac04001e01a3e800d40838cfb00005080220801bd700233480720800c3102173880020a832c003c08125db001144806408271750000b48192080052700fde084ec,
  0xd53df8002a080307d0026ac800e04257800540c74e00190080013d438180801e02b794009808001370aafb480ae03519800b812ea1800840801f01000b4080120800305135474803e08000df0f8a20800c17e2080042061bbc001016bb640032081e1bb0000808040080015d08002d7064b01007a493c8404860800083080035f054d01007e0802f81000d548010cbc2bc000892d2b40022080028110f6b080c8029000007e080668b00245c81f6080119b0a5168800c0800fb5044100800647a6cc001e35fd78000c0800be9001fe0809881bcf00066085689d00010c80760800f4d00b6b8809808652e10000588088082664500061880a4051730001c080c3710016c8802608080cb0001f4803a08000d31de5d8802a080fb0f000834806808005bf2c569480c402fd3c03d28d3bb80144080031308005ad00a92100500800bb93da8c08012065d4c001208007450b8e58803408006bb0035708012,
  0xdabec0014250864007808001bb01cf84801608005d50083d0802a08016e5000f0c801208000e94fa6e8806228515400040affa4005408025cd0d5c0c80847c53e4008c27372404ccd9569c00ce14383000be08004e100866480600800355190bcc80080c8c9c002208097d9003900800201d1f4002832e29c000830f2a4006a27eaa8001a272744002401cfac00580f4b9c00020802195006f68800a122b2c002a0c7e9000380801a6904d5408034080030503496880960800065080028307ce0d4032b41b080082520d64015608006a301df28808c127d00003a1cd43c01b00de35404ca08297b500063880b808051b902b4b880380800c9d00123880241c3f70002e0805e75000f3c801e073a28004a1a8bf40126745bb80048035d68003a08003d1054d7480020801a870144b0800c0807781001df88010,
  0x80018d3495c0800e080031305b20480ca022a10002c12b9180006cc8b0c00120268a80010080d78003c08002ef047d3080321013e400540801a6b01d12c804c08005b30168cc804e080022308003b900f031000c45fe88000608146a500210c805a226fc8002008613250000388006080121f0d1be480240d327c005a080011b080052900f7110024036128002202859c00540806b39000eac807808048cd00063c8050089653b0000ec80420b5418019e08006d305f84c859a763d6801f2080247900094c800c0814c810000f4802a08189bf0000988022080191500b63480060801d890466f8800608001d3080023901e295006c9c2784000c08023c90015cc8030080d991001ac48056080021d02dd90802408186530016a8800c44deb00058080050b00c4e0801408008ad00327880165364cc0030080047f006e64800c0800c315178b4802a08000ad01d400801805a7b0001e02f85c009c094505d00000c8024,
  0x800ce50120bc802408059b302ec1c804808d364f00008c80640800883003084806e08060d901cc7880ca1174740074835fac01540831b3100005481e00d04dc002c0818101000e2c801608043a50003f08014080038f1659f8813208037a90029cc83b40806871023fa4802a0803bff00c3c8802a7991e4003a0801f39014460803c080025f160e18805a0802fb307722c8032868b700016081089d0000fc802008730010000ac808869d05c006e08003f100ad9880040803095002e50801a034e04000a31f3f8004859c0e8005a5ebe34005c08252df000094801c5976b4001a15f74000661cd75c00220afb30000e080080f142fb4809a080240b0d722080c001afa001a40800ffb003ca88012080160f000aec802a080baf10019e0806ead8b4c006c08ea8c06e23610080006080052709d404800c080c4f100018c8026025d780030c3fdb8001808092b90002688034,
  0x8006554177c8814c080443b0018b083ea1cf27c00703fd6ec0056080076d1ebef08370080006d030cf080b6080071345d2d48046167d4800420816f37000144801496f0d4000c08016330055dc8004672c0c0024080179504725c803e086ed4900006880644fd280000602787c0032080125f0012b0802208004ff073914801a02dbf8009c0800a9907ee6080100800469004ec080c20800bf51555b48022080359900586880c01e502800500804fff00ec18807608c1a2300008481381e972c049e14dcc00002046e8c001202e98800420800cbb002eb4800c080050b05b1bc804e0817d890002208096081b7cd000f94815a08189cb00138081e0080009505ff40801a08014cb084094802808043af00092480204c028c0046520830007e08021f503cdec801e0800b7b001398801e0809ce900e4cc80200832ac002a158918000608001e708260c801e63dfa0009c080052f03de88808a,
  0x83091f0002ec80ac080070900ea3c81040db514007601c1a000300dc1400014080fe930048f8801c0803b5900066080ce0800b15002894810208018a70736c080a80806f7d01a81080046d53780072100001fdd5e6c807225f320010a08002a529b744802e073c50000808001990486a0804c093937f000018800c0802ce10028508012080357b070c2c8024081f9e50005948068617be40132080011901465081960f6c84017408034af002fdc8030cf455400a20bfe68024208031270869fc802a3dd540025e080f01d00259c801808017090f56d4801c080077300a80c802a08088cf000fd88012080169301dcf480a4078df4001e0533600018ad159000600a955000040800ffd0ccf188042080084142e4cc80124f3c80001a029fe40028028b240068cee004000a08000fb0a222880f008001156e671881040b44d00016081741900062480620805c870004c0804c,
  0x83c1c1000054806e0802383003fb0802e08002d705b2fc8018080065b014c34804a039070009a39ff9c00ba0801a35031ae883920800fb5002a5c811403cbe400c4080118d0033fc81e8080109100da2480280a92ed700000c801a08362830000e0804816e1d0001635778c00c8d1f174000c033574004c081386b000474805c0806efb012bbc804808043e7001864806003cadc006408006c5004344800c1ba53c009c063474002a0801b310a3a708026080685d001184805a0df0d00046529c2c00486f7f5c008a01c08001b204eecc01840806f790006cc801208001852b6d10800208259e10000dc802814cd3c000e08002510074808028080341304bb7080bc083618006607723c012c0800d8b0099448058287f7c007a097308f00001080d008000bf1c63508344ab54380022ba4d6400200d6f3c00280c42e4000641f3e8003e,
  0x910f4b000028809a080521b005a54801208006170178208048081827100045080380809c5f001220807808039bb01c1b0806c081778000c08004a9005780801e062584000a08000c7026d908014191c98005e07de5c0134080cea50074ec81a4080094f001ef48082080035f0800641009ca9000208012232a4ffc800608276010001b8801204be5400480e680c004e06365800105fa408006008001f30417a8801e0801a11000b7c806c027dd400020801b910673408054b46d7800cc08000490d4c0080160807f3d0049d4823a0800c070b1c6083780800047080015b8fa7b1018808011a1000fa0803475bbf800081dcd88002a14e39c000c70cebc01300804d83028ca481a008011fb0050a48012080552b0062a8809c0800dfd002c8080182af470001c0408a8000e11cd340010080003da5f7448036082004700147080720ea23400b6080c8530064a0802a08048310089b48052639fa8001e,
  0x55714002e0800b6f008a9080420804c670245c4800608019b5008ac080080c3970002a71c08c0004086b7af000114804495318c001e08008f900521080780801f7b0009e0804e2fcefc00702a6c0c001218000111bf3008026192a0c007808004cd01af0c802a080098f18dfd0806c080266f09e6188348622fb801d208015490036cc805410ddcc0020082c09b000064801c080067f0c9eac80320839ac7000560802220f52c00440811fb300026c803a0800f0d08e0208446080041b01f594800a08003dfb68b0080f003d3e0003208093b5003e54808aa58f48006628bde4003008002a5d371c48016025a70003e9956b4001208018f51420f0801608002090081e48036296a18001a08008dd10aa6480820806cc7000ae0800608139bd00056480029215b0001e62732c00120806b5900041080ae080e18300175480900844d5b000284829e08000b5080028709cd6901620801d750abec4809e,
  0x658a94000c0800df30012b480960855a5300022880060d16dc0002c91438006008006df49a34880102842f8001ed1a8dc001207a298005a09a98c00780a76040032080e17700248082a6083548900026c83d882defc00302318840012080016704c400803408009491683a8802a05f46c00062003280012080026502e70480360800dff07b16880060ad4b4007e08009a902af608006d8999c00200215b400286cb0ac00301984bc0018c144b4000e08f3480004081f891000f90802605b234000c0803b45001c5480c080284c0054139fe400220826cbd0001808026080058f00c63480280447b4003c0801efd04c98c808c08000b3165b0c808204b69000da080308500570481180800e5d0015e4821633b340023a080424300069c81aab0221801a00800ae5002b78802eb305ec000e0361c0008a,
  0x61b444000e2f9948001c64779000060800455003a2c801a09396b7000010804008055a901f1108092086c25d00007480040803d850009b480360800dc9013e1880145bdb1001980801709116d40809067fb2000d20808fab0009dc801c0801df9000804804e0878e75000078804a200000b447d24800a08014e704b180807e0802c17097d4c82a6475a8801506100980060084692700034880de66d494001a0aeec800e808002d714bd888048081683b0006a8803c08012730a4550804808000df383580800601a96400aa082ad2b00082080180800e7500233080240805cbf0002f8807205b28c009c080c8390002bc82741d6a6c0014080962f002f2c80701c6b3c00080800e2f01f82c80060841aad000080807203344c002a08000b358937883dc06303001e21c1bb4006c11de14002a083d9f100032080365c968c001c08068d70010bc806e08009eb003ce0801c08013570278588066,
  0x644afc001808000e90126e480080804d65001b4480120f7ca0000a0ef4cc000208001850691b880360804459004864803c0d5d24006c0800287080035502ded5001008000df4ebc4c802408004cd015d5c80322af50000c6162af400d008076b7000b7c800c0800da324f1a48030080bee50061bc800e425d40004c15c4f80156080064d02c33481ac08008690ea95c85080800223075f2480380802c810813348072080346d005440800c4d4518001851c7b80004446a90003c08001f308006f700a609001e0802527001854804a080b2d3003f588016391f8c003607a8b0002008781af0000508016082b9b50002048032128e40006a6b8ecc001a081183d0028188096080d015000ac4801c08027370005ac806c8e8b04003608000e3080061101c231005a08057b500395482720801807131b1884fe0a60ac0034091adc006208002390353f08024aa34680088022038000c08011810049e0804e,
  0xbd555c00bc0805ba3000694801c29609400204b0d3c001c0436d4000e08250eb0000b0800a08000fb01cf2c802c2b28cc0034080035b20d1a480023e15d8000a06bf7c003c0803aeb032b8c803808057a101375c80660800ef900bbd080940ffd0800843971a000080801ad50633b080480805fa1004100800408001af01d0e880a4022ff000a253b9fc0406a6d2e003569042340022080094d1f38f080200b5270001eb0dd1c003a56508000180c105000204be2300078080496d0013a0805808013ed026370802a08646c000e03c400016008001f30111c080305651a0000209ed3e10000148048080577d000c5c8006081fe79000a408016378b4c00020c7d50001608012b500b904803c08063c1002d9c816e046d70011608000e908001074ac59d01cc08001150e30c481a60801e8f001180819896c73000e202d6fc0144,
  0x8003f1351300801a08df0b500004c8004080325d00785480241bff24007e0958800008023210004008d33000660800a7b01dd24807e764328003201c8f4010c7fa15405d8081fd2d000afc825e080055d1d7f408072084735d0003bc80280800dbd00381c804a6ae2d80034080036d7ed0b0800c0838a430005b8801e0801b3b0029ac8030080072700918c80140c06d4002247fd30000605a834002a084d705000030810e08005f300318c80560255880018384b98001209419ef000014800c080efc50005cc8006081938b0000b0803401bbe8015c0800a63391410831aa6f35405f808006f70f33cc800c08016e5005b7480200800059030104801e08046c9000518801c081fa5f0017408008080568f000410806c0800cc71fc7d88018080b5fd0025e8801c31ab500020081b30d000170803408001eb08003a1014e990018d2b418007408014a11ade50803a058dac003037d7b40054,
  0x1af9c002408184a90001e4800a14dae000140802b8d003a58804c080024b4f4ca0806c08005173fa758801e63b64c021626076000080802be70153b08090080090503fb3082f40800d552db428842c08016cf002630803605b7cc001e021c080046080e005000114800c080102b072a44805008091f1005d14800a18ba90002409a4e800bc080269b0d56d0804608004432db2ec805c051374008408070ab00025480240478dc003408002dd1cc80c80120243f00078054ea0005a08007450529d4801e0da0d0003e986264004612a278009808001c1080037301cc49026208005ab36c1ec806208314bf00005080a00802f7d0adbb0805c080743f00e46882e6b87cf400da42e5d80250530178009c08089f500ea60800e08004bd136004807e189ef8000c0800c83203930802408025310afaa8801e080065b003ab4806a025d58004a08cb1c007066a4040012,
  0x3d674005008ee3cf00004480b408001f700b254808e08000a308001190199390404037e50000a08012cd43170c8014080015185f2ac80160800305080032900ceb9001e1c30a4003208e32850000288106093994b0000248026718450002808003f50d05c0800c0ec328000c0807f87008a30801208016930217d483bc1dbffc005208014d506ba3080e0b0af10003c16130800180803ea10022b880a20a9cf4003481e0c40006080933b000210803602648400b60b664070000088210080290500224881240800af1002f7081b8080015b2e208080100800b150100e0800e080d9d300025c801008168cb001554801418031c003cac90cc004808005090507dc8070080071f0622a4801a080158f04bfa080220abfdbf00000c8012080052f42b7a882103405a8010808033ad00bc5883129541ec000814465c004808024bb0b2e94801c08091d90001d4801402adcc00220803a630316e08032080095f28e8848060,
  0x8012d10134108074080c7c100197880b808002c5005d1881aa080103d001af48224046a6c01ce01aa400058080021d3392108060bedc70000e080028d005ca4807042282c002c91ab0c001c0800fb3012ec480120840ac30005a0806e08a584004e209a080036311d1400247a479401081c7224001604db080072080fb1b004ddc805c0eb1a4000c01b4b400faaf3dd000c8080080f007a0080160260040018081f7bf00084c80660801aa704db98801408bf79b0000508142099b9401220806fd70014a8830c080276b00097081fe1a42fc00644e875400080803d6f01165c800a036948000808001a541c5e8806a0819f5100009c801e02c2c8000602826c00e408b771300006c8014dc3474000a0802bf901d77880240800871015ed0800e08a3d3500007c8078037174000a6563d000140804807005a98800c14fa50003a,
  0x80446f00cb98800c0e2f3000760801de10007bc810e080e3c500016883cc0849d5100009081f2587d0c006e080a765001bd0806c031c7800666c3554014a080011b53cb1880b40808563000d708148080007f072c00804208015cd0c3f548008031d5c003c0654a400160804f190336d880140800f31155e608004083ba170001f8803c032ee0000e0801d3f02f804800a08009c7028ef0806e0b699c001c09897c0062982778001e2881f4000a082036b000288802a473934002a0801505006a208066080042500786c80740800e594942248450080fe7b00135482a42ed48400080800313056ac480040801f6700195c802a468bb80006080040702f3dc80203e0a0400c6084760f00014080280800fa32cae7080120f9174002ca3f3fc004e0800a39007b9880ac08006a326f280805a08073bd00075c8230080521500163c801e1b7030001601df040012080109d0057608048,
  0x9993e4004208000470800065040f81003e080009d0dcf6481b00800ffd0013f4800a080038b7a91f0800c0599b800780c6e8800600801565000d988002057dfc02500801163005f4c8012615f0000120803b11010f2c800c02064c00f20399a0000ab3cf1c001a0800833030778806c07cf400016080007f20b854801e080d469006b58800e080184d00874480580806863009e4c801e08552d30001b0800c0800ab5002b38803c080b2c7000fc080e0b3360005ce8b2354003804fe5c0018127a2c0006111c280036080896300031480cc08039e500c5d480f605eb3802040e5c400052081171d0002f4801e0801a69000f60801e0800313096594803035997c002a0ede10004e081ae03000564800c0a12d3500000c808c0800fa700227c801632f088001208b5bb3000054801e0802a55001b48808a083f3370001a4800e080a05b000188803a0dded40012c873f00014,
  0x80052919a5448078080597b004644800c08000b508004690265d5002608012df015e4880100801a7d0283c88122081e977000a1c80ee08002830119e880ba0826581000a2c80147af69c004208540a700029880c661e67400166ab87000aa181f6c01f8080f4af00346483f4080107b1eca44802c466a84001c08c68e3000084806608010bb008238802c084f62100013080461c6dac017408614690000b480360807f130018308032245f14007208060110032f8801e04ef74000a0800443003558803e49c12c0120bc320400281d5ecc0074080095f07e71c805434426c000c08e5b790000648004067bcc00540810b8b000234810e044718002419e810002c0804031006e488060023038000617cadc00d208000bf7c7d88810202357c03ae01a6a8000c0246500076080e6bd00047480320800035043d00809a56880c00305332bc0074220f540040,
  0x9e6400030091fe0002408005cf0174d8800c080d099002d0080c8080dc0d000230812a029ba401b8080de5b000ea480be080058102bcb08092080004f04958c824c0805bc900103480840508dc005e074d30003684ff2400ba08004630074d0806e089bbf300007480242ffdf400541695c4000413791c002a07c5a8003808008db004cb88022354b640008080049d00397c8016a24e48004208051d30022748036080946d0008288012024c3c00742ed11c00ac08000fb1237d481ec20469c04740894ebb00009c81829a3660000608008e11714e480100805c3300387c80320800955b24e90802a08029d700c4fc800c080030100ce3c804e2459a8002e080079d0970148066080057712b6a0816219f05c00ce08004fd02f080800a09081d500003c800eaf23b00004080009709f6d88014080fb0f0043a080280801d5d006c30800203965c002209cb3070000188036,
  0x80025700946c8076080101f002130806c08002f501ace8812ea72ba400b2080013300ddb880188d58c800420800e5701ce6c800885750c00220800923005070805608009e302099c800c080014b04a9fc8004062c0400ce08011050767c880047bf36000ba0801d7507c9d4807a080085300218880102e27f8008c0801ec1076540800c041ac8000a0778bc01ce0801e7101525880aa0800167028144803485aa3c004e08002f90052e0800c06d15800380dcf7803520809fc70003fc828208001af080059301b4510008080606b00442080ca08b3e4b0000248050098be400120803599000a788004080002508000830bbb01001401cc58005a080051b0035cc8010c03744004a085fc090001f0801803e3c0002a0801609084ecc8030080038f04768c82040801bd7003104804e082667b00015880ee08044bf0067d4801205f1a8008608066cd00091c800619025000160801d350182f4803e080b3e30038c88034,
  0x6f8dc00380b2664001608001516b6700800c09553d5000018806c3dd970005402cc28030808000e30966b881d408fe70030c0714c800280246780036080e91500354c805608027730013d080040802a6503e478801e08004e114c6f480020800d1f00131880361529d4001808018431b43fc80b2080ae23000168801e08006c5053994800c233fdc009c0820bab00114c801a9b7c080022080071328e534800c08010e70bdccc804404d8cc00523782a00068081a69f0000d0801001b3f000540800859009528806e08064670135148090080ebdf00227c800c07a6fc014a080cdf1000e6080581548900032111ddc0016081c4ab0001e0800c07a208000c1bf270001eb8911c001e0814c450009788042080023b627ec4800c08f0dc001217ba88001808021fb05a948804eb0565c004e17f7f0006818a280023e0929040254,
  0x80480b000610803c139d48001c02e1400014024448002e08000e5080011b10023d004208ba485000018801408002bd0162708022081f13b0003b48024080393d000bdc800602014800180804c33026c5880260c9f3550000048088087183900006c803e080619d01a95080fa080152900828c802a08000ad080035f01fcf90002086496100004c80407d310c001453eb1400400aefb4003801be0c001e03035000700375f000446bab08004008052ab0002e88098081a4e30003f88022080002b07910480a40800869ac2f6485140800bb9004824804408019ab0066bc801609009000240842b6500004880a407f34001d41c9a08017a09d244000a080160900a110801e868014001e0800209080026b02b1e9001a05bf24000a08001cd009990806208b12f500001c801008080650009548032080019903e4e8807008003a900c738805c080891b008bd080b208000fb708e4c80540801f0101ef24805001c09c0094,
  0x8c91c3000020828608002510c3aa4800c0800125044d54802a08002870be5d880444ece60003c0801b7f005668800468b560000e01aa5c00100255540006080035b0406c8804a08029c3001124803c08012bf01022c804c8bed2c006808b5bc001ca0c494006c984054001203d7d0000e080217d00118c80340800eb700d4f4800e082e15100077080880800c5b1e084080cc0800053080008304c669002a080078b00407480aa09bf0000d20800cf7004934864e3856c0002e06183c000e0800ac1001ca8807e08003590076ac805209efec5000018802a22d5d4001e18c408009608004c1008c4c8006080015daaf820804e08d21c002c0ee3dc0016080041b00534080140800af10022288004023f1000860801d390f0694804c689a3c0038080007f01d17c80040800ffd006da480240818c7f00024c808a08000830793c880560288ec0168080023959ef6481d290ff7804c4,
  0x84508f00007c8018080011b00d9c4807e080232f00f1488036432d3c03dc0801fd3002094819408010790a46ec801c0800d3d048324800c0800ef900b544800e08968dd000080800c080144d0014c88058074fe80032af0c9c00641dad140060272a6c00080b1c5c000a0f6fd800120800c890012fc812e0823cf500026880d008002811688e8827e0801d7b0080ec807c19052400080801e3d0d026480129d7aa00108080074b1a6d1081f6045354023404e5f4000c15d8e400260c6478001806a28800340801645083a00808008008050c4f0080b2037adc003c081943b00012c80140213f400be0c378000180800617364230803008000110e6a908008055960000c083279d0005a8801201ff7c0018075dc4009c080108753d0a4801e08414fd00050080d010001df154c2081fa0a645c005819dff4021808000c1013cc4816e080143b0678b080a8,
  0x80003d082cac826e08032b30008a084283f8ed0002a1c4bac0070081a64d001f1480080800d0f05b054806c0882e9500005c800a08736000140473f8011e246b9400440c770f500000480120dee900076080022d008ab4802a02fc10001e08657590001a4802a080bc0300a2c0806e080026902744c8030080009508008bf0191cd001808418e50000c4805e08338f300004882dc080384706342081d4080266507171883360801f490741e4802608554d5000080803609bf840066080b69b000ff88054080010d0acde08100080008308000a7cdf0e10056035a5c00300868f9300002c80400801df5008e7480060801e0700e05880140876e1100002080060c7c09900000480060800e1d004808801e080018d4aab14802a01f8680028080a0e5000648804e4f98540020080133701de4c808a0800e211d2bf880be430b0c006e8cb5e0003603df84014e08266230000a88014ab4610017205bf140006107580000e,
  0x5c25a800420800cb5002ae4802a08061910013808020081432100044080a821e4d0015c0800097026a9880640802a6d014550806c4534980018080e7050014b8800622f7c4003248d38800540276d0007608021b3001194825a0819ff7000a7081a40805b2b00c83883b808b9f8300001880381925080036081649b000c0480100800025080010f4e30cd003204bd480036031474001003bc04004e086d6f1000030801808000250bb2c0806c01b558008c0802777000d708040062010001a8a7eec0076aad69000740801a4d05db18808808000e504b61880120800071080016108384500180816c0f00042c803279fa0000ee080d48d000564804e3fe2f8001e01a1b4002a08017e1006c488014080432700c0d0800c659d28002a01d99c00180211b400ac08003293474fc80e008023ef0a105c8022080151f166cf880200802bcd0569c880583d6fc8000c0f4470016a,
  0x80f0ad000a9080fc1bf7d8003c080058f0071c0808208033cb0146048078087d9ef00003c818e08006650731b0801808001eb12718080ee080001f080017b08bf75031408001df24371c80423419d800b4806230009c080188f02d0c880040c7350000e080871f0001c4809a02dc000014597a78011808024df005e6880020800e7d00bcb480060325280028080050305395880a40800ce301a800809008fefa7000020806a0800c110fdecc80180808ce30020ac800e093246100004080460f34ec01200802add000ec4805a0820a11000b4080140e1b68004808074e1007118800a5f055c004e0800071059e9880a4082f1b5000850806c08185e9001ee884d804e8580042099d44001801b0b400020f10f00456080494500082c8024080014b718aa480700806c2900180c800640ef30002a08002510a75bc806e08034010008c0802208018851903bc804a081af65000098802a08004eb02bafc803a4567e00024,
  0x1645580010080704f002f58801e08000c1080012504617d010808083cb014d9c82ba12137800d0080026b01f608802608020ab0032d481e604a09001264b6e740178021f6c006e0801945001898810c08bf800008080045d04c45080a2080139d0c116c802408046c9046754800a08000d303acb080660800e75002c4c800c0b2794002470f10400200801a350488148094080310900129c800c064b5400e00902e400040800df300548480a208008ad6f2a4880200d625800305f1158009608006070036c480400849a6500024c824c0800af30014ac852e0805cd1002e088072551c04002008539e100037c803608009a9037a18800608041ef0031dc800a08016e50021d8809c080015100af50800e0803dab000404804232b6d0005a080413b0058fc800c0bfa640030188d8c000a0802b310107708026752ad40016080137b005028802008f99dd000038801003a93800f207501c0012,
  0x80011500dda080180800a750170d0802a080109301134c809c0d1574034808033c100648c80546568d4010e0800a9700f09080da08004a900ac0c8294764ce4000a0813d0b0020a0803e2615a4004208000e51730e08076081ffc30002c480b0080191b00127c80dc08000a30194ac80b021794c00365d1cd0001e0817f8300019c803008001cf0135f48012121b50002a0802ff9003f1c801c0817053000b7c805442f24c000e0803a1f000c40802e0e6e8c009c0872f9500003c802a8a5388006c685b0001920825abf00026485fa08003970bf8c8808cceb310001203fe6c005a0800059080028729bc89007c02af0000d81437f00002062a7c0024080468b009764803608091ed0038d8803a58fc8c0014080813b00042480640800f532d4ac4800869db14000c080059500319c80460d368000300511e000566f387400580ac6ec0014080028d012cf4802a,
  0x8269bf0009fc805c8d646c007c0940801000024800e08011a1001d4882b00803dc10055c8800e0c065bb00000480fa01e73801dc243880028e032e8400ee080cdfd00049880140716e000a2097a66b00001c80060800377588c70801608add830000548006080021d080028701273900060988d400360800199074160803e26a91c0016080926b00037880247c1d300024080bd590056888132080074f0023648080080160900124c80ac15be2c009808a455d00001c80d85a91840150121784015a67e37800f20806241008d94800a0898fa70000c084340a7a8800060a58240006416cc0001c08000b5079368806008045bb00c1c88018160cc8006608001f7034b0c800e08e6953000010800a08000fb01158c8068082dfe50000a48028035e5c0192081188d000258802a2d72e4000c022e9c00960cbc40005608003b908717c801c08004bd00b28c801808133790041c48006,
  0x504a8013245e4e4000e080ae05001078801c08001250a2f0080241ca3880020080141b22035880120d7a7c000c09fa9b7000014804e08004bd010120802a2af88c002a0ad9247000008803a080067f05175c808c0811a790020e48046080000d1c4760806e08026ef01983480120802d4302de20806466ce5800420816fa90000cc828a0800e1d30ba8080224fc794000604fef0000e72431c000c6cdf7c002a4f0c5800ca2276dc0068080013d011c848694080018d838be4800c080096b18bf1c8018080070900222c80200801a87046ec4805a0bd920003404a028009e081ee5700044c801208000b5214d088004080017f00bbb0809808dc29b000020804e0802f1108408c80e804782c005608021c100084880640800779552300803e2be73c004c080b729002d0c802c0369dc00160839d5b000048806003a9080014080046920fa8080280341700018080011b029a0080c6,
  0x355788017008001b10096388088080094d05803880c20804ded0045f48208099798900000c803c033b04002469cf5400680806227001fe4801e08d4a80048085f3d1000038801c02cca0003e16765c004c080020907eb94802c24436c0072099ec37000010802808050ed005940802c0812ff50001e880700800c77436e188032029774003c0800c9d07b3ec8028202d4c00c64fd25002b80b8aa0023609956c00f6080410904c6a8801208001a501126c8052100a4000bc0809c67009d8881bc0802a5f025370801208004cd0516bc8028080038f123324800c339d4400600a463bf00000c80aa09fc5000280801ef70df1a0800608005cb0091ec8032027cd0004c12bbc800d4027310001c1e1ab8000e1c4284007e0800dfd00c76080ca080f3590063cc80c801fd84035e08003010dd8808096080003d08000ad55ac0501d60800b110036e880b8ad97a80240,
  0x3b75c00101d54dc0090029f4c001e08011e7258858803c0800035080023921f78100249e188800cc0c696003cc0811117003d688138287598003c08002418bb7e08026192cec00220450f000260800a4965404c8060088959300001c80ae0b2de1500000881720560dc018e12608800f00801253099458800c080009d020bf080527e28440008066d7c003c08001330b0bac800a0ff7b000125b3074006808ac1f30000748028597f0c0014c9f12401a8080092b0029ac80fc0803e0900954c801e3291000050083aebf0000a080ae085cf400f008014e307bd94808891e90c0002080051b27fef0807810000713762e080060524ec000a08033a1003f00801a0800a6f195824804051c504005417e61400325192c0002e033834002c1b0be4005804d72400140ca6ac023e035658004a045e440196,
  0x210a5400040800cfb0cc1ec801e0803401016f68807208033470004d480200be0540024080085101408c83ba76fdd8000608003f12ba9bc802808194570000b48080080448f00dc3480220800665462b28801e08469bd0001ec80060b7a80007e097a9190000248038080b82d00a244801c0800b93001f7480060801b2f004e308008080007f080009728c3c100523a989c00420804f2d0007f88026080214f09232c80042afd74003c080b9470008c480aa4a84a8039008004553a72b880c48b7a90001201ca1c00321736d80010080009508000e9024ca900129a101c000808005fb03f28c80040803d6f00042c804208008f928a988802002729801f273148c01f802997400462b894800120800301374afc801e08013f902011880383d57b800167dfb2c0012080621d000738805a07a7fc0006080051b1d749880240800bfb0d4b20800e080041b01bcac80cc01c2f400280a8d47700000c8014,
  0x8000df0106cc80f4105264025a0800035067b88813808005db031f18822e08009f7028a8c80de08017c90056f080820800067655bcc807e08007cd0028b081ec20a0a8000e1afccc0046080040f41a1b08054924d38002c1a2ab0006408546cb000048805a02d41400120800bdd093d50802c0216c8001cb2e000000c315be8004408000a70c4d208030a091000022080030123a4bc80da20f8b80196080223105a08480140a7474000c0801d7101587481f208004192d6ef881aa08021f1000a5482e80806a93019c7c8156085f4800180808af1002798803033dc78000c08035c3011840800a3fee8c00180800e7559e77c804808012bf002e2c800814e1d4007c09483cf000024805a2ef41000301cabb0002a0806d3f0002ac8012080023908003d700697900780802897015f18807233c9fc0042205f80005a03d5cc01400803d1b0003ac83481541cc0018,
  0x8bcd94003c3b868c001a0800a3d0acfd0800a01fdc40020081ab6f0013b4801654ff3000420c43ec0050080a4ff00283c802808093e500155480020605780046080030500e58c80b4080008907a6948066080074b0fe7a8802c306640000a0350f40036080018d0285c08012131fdc00aa0813531000208820a2224f40198a9c00401f2081d03b00076080222876f400bc08005f3016fe482520800c0b4a7d40800a08097d90002c480a408056710159ec80d60800943005d7880b002ebe80064080076d9e1e10802a080102b0074f480080803bcb0007248064112b9c000c08005bf0bec44800805132c005e080061f0222008006080019908003fd029d850020082959d00006480040762fc005a08000bf072228808a084fc190001bc800621f378005420ec50001e0f404400484f22c4001a080015108003a90162b1003a0800b23002664801e101880000c080017f163cf8804a,
  0x80c1790002488018080098500c398807808011a7005098801208017ff02518480960c16d8000408007c30043b08062b0a3dc01062c730000cc08d22800e60801ca3000c1481f68b76d0036e0805461003d248018080227f007a54802408047cb008a7c801615b8500002080aefd00bb2480100803eef021cfc8018082110900159c8044080195b00100480581dcde4002a0803c170220b0800208015110011548064d3b9840008083c5210002448064080271902e734801208004c10075d8805c0f857000900834ab90001708120081117100241080160805045000504807e01b0a8006208043e7003f7c809c08037a302285c8022080166f00247880cc080a3a50016b0805a081b77b0003b4801408055790004fc80100802a4f00291c802403ddf4006214e198001206820400780801e710edd3c80540801db3001ccc83484ad91c007e0819cb10000a080640800a851d3c888026668d7c041203b0880036,
  0x25e900488080037100596080700809f9500048080c0212400009e0803761001afc804c0cf0cc00743c3424005e01c4b8000608002b300d4ac80080946fc00584276ec0062080075500bfd8803c08007c91c5f80800a02784c0084070404001208181990000c08006083262f0002648008080013907c0048010047a9c010808bc14008c0801e13000aac8082080006131fae8801e080074b00294c80420da50800560e92e40012d16af800240801a4d0c2f0080220802c7703387c807e04c5c0000c06bb9804a4080022d0310e08038080065b2ae930824a315c540072020478001a08047510227a480e80824c8300057c803e081e71f000088803a0800b1102933480200811617001e7c80180b218c0018081202b001fac806c08005e72f330c809a0801c4b1c0b18805001c618005839d9c8002004d6d800e408001f308008e100818100120806b9f0023b4808a,
  0x175ad4001208000e5016be080905da9400028080095f012db0801a836aa4001008002ef005034800608009893a20f080480801a3f159180801a08015650034b48042a6db48001c261630002608009d9004e5c800cab8dac00102d603c009012738c000c099bac005402d5ac0060022e6c0036080040f7b8a00800c0804045000528803059992800383a3be800f40800493013cb081ec080085f0180d881a6192a4c0136a1172004020f2de400600f8d0c001457bdbc003c37e41c001808034690359cc803c124844001028d34c006008002810132cc802a080bc8f0095a0806201a3740022081828005a89025c003225a0c00012aa9084002a1df8d800040801d630101408038306050001e0bd56c00240803701008cb4802a081789100108880121b1e94013e01d9380034,
  0x80266f000e4c802010f12c005808000e3080013901edd5001e080094300ca8080180800eb7276c90802408023a702f6e880140800fa30028a0801c022398001e08001b70275ac8002094292100002880340800d2d117300800801fa90000404f0f8002c08007e1015790804c08001152d13f880083d7ac8000601d5e40052081e97f00007881c40805a6700283080060800b032a3754801012eebc001a081186d000b90801205acf4047a080309506c4488360084d11d0000e88160080358d00a848804e080305500255c802008002690089bc801261e358000a080495500096c804278f420004e08069a3002a54802008187610000bc800a081c6db000150801a080071301794480160800de70160b0802631d92c00b808005570a8c84800635ae58004aa54144003a0800d3d007500807e959a3c000e4c2cf800160f7bcc00c60729300032081e2a10007648058080006702ab34835608188c300179084b6,
  0x802c230025bc808a080e3fb0019e080d2762eac00ba1709880036019e6c004a0805dfd0019e880160802635002a3c800642cb1000360800a81007d3480180800107648a2c802c080006506c004800a028a8800380b58ca3000008802a06449c000a080977f00087080180801337178c80806e08007cf0445dc80180285d401142e579c022e03e4b003d20800665396f34808a06e7b8008408003553fceb08012088d0c0090080069d00572c81560800359005840807808b05f1000070801c08008f505d108800c08001b708001d3023401003c08e93c90000188054080033d0c88e08018080a5d900045080243fb6b8000608001e7080023300b8a500060800823256a70801e0817add0000b480360801a6b0013f88018080020900cc18809802f37800940809caf00d2608066058674003c08046f90004ec80660b0fd000600800335080077300597100900800d3f0d875083fe0801549005d948058054f840012080003528f6e0805a,
  0x4dbcc008e03f828003606623400cc0826aeb00009c80989ab65c00e4071dbc0172080028300aea880de02085c057808074b90040b4800a080a22f005b98804a02941c000a5541c0000e083cfe90004dc802e08025cf008328802c025630001008001f30479d0800e4b79dc000c92fda400040801bef0009cc801a0800ce5179660800609bf6b500001480582cbefc003208016eb006940801080286000083ecb10000a0ae74401ac0803c9701b8148046080013902a5588030196cc8003203be54002831beac000c08003370a7a6c8002080722501976880d008002ab521ef880540d8ba000e003e66000280edb10000602d2c40062dcafc0003408004810cb8f880140800a31001ed0836c080160f0948b881060808f23000d1482f00e46940046080396b003f6080240829561000348804a080035f010f4c800a0801381005d30807e,
  0x803d0d02cdb880f008079af00257880580802803004b48850c08001f3080042702249101c60b1414010408016130bdeb48048038edc0054087942900004c800407ce2400cc0c9b04000822513c005a08024cd04ab00802208178bb0001ec801a07eab80004080076d02da8080060800dc7015b9480481c1a5400024e2de00006080019900b39c801c040914004a01c808000a0800ce50e0f6480080922fc001c0800c2f0175bc800201ae28002808009494a46d880b6092dd6900001c800a0801543011b08802008001190fb698801e0e8d2402080800283014f7c813e08d2d004e20826db50000748006080025f93100081c604edbc00247a1a1400483aa0ac001256e038001e08071fb00c35480060801a3504b09080380dafc0001801f7f000060800bf5060cd4805a6d1f50002a219fc4011458b3ac0006080069d1ac858800601c28c000c,
  0xa400400120805f570086e8802a082bbc700096c801e08038d5004c088014198fa000360815ae70001b48072080283f00f53080104ec3f000060282b4001a080c0bb00091080a0080036d01365082d23afd8c015a01f9f8016a2a8dd4003c080326f029cfc80120807d450091488078028dd80142080016108002e700b61d001e12e238003ccea18000180d2390001808003a900b160806808124970008b0802408024b503f3288052080025f023d0c804e080b2a900064880920c1a78d00000480220801e4d0021608032020834016e08017770068e0826ac657440382082761d0000788018089072b000048801408018070c8b30803a270144003008451c002a080016f0dd9e88038200c68000c3a78c0000a08006850ff4ec800c0800281052f8c80381a060c0034080015d00a8fc80480806ff701dea4808a0802f83056bf880440761f0007008006653d6170800e042454001e,
  0x8a0acf0000b4800c0601140012635d300014080017b00c6988064914c400096747e9400aa552bc000460801c2b01f6bc801208001b17cd790802c0815bb10004a880ca080008b08001e70970bd00180803b1101e594807ea2d9f8005008022ed09d31880ee0815ea7000f8480fc01dbd4016e0800fa7506478826408048ef0046e08020080394d00d460802808008dd0064b0803608003f1a2651c806824397c0100080011908005ab00f1bd006808008a5002654803c0529ac000608001010bef4080066ce45c0028083683300072c801a037eb000220800a5700f15c80328c0188003c0fcf10003a0803cc704017c80fc081e50b00036c8134080e8af001c6480060800aed008470800c0b98e801a8dd53f802f408026f50b05e081880800065025ed080ba080043f02230c80240804025002014801ec56a08001008001cd009c188002083012b00007480300801169002c748046080c5fb000ac8811c0800833002fb081ea,
  0xfdb70004e130184000a29e38000080aa7d0000c08003ad012a88803a08173170001a4801408049d3013e5c808426fe34000c05c45c005a20a4d80072af0bc4001e1fa19800240800b5d062a80806c0809509000238802e0a8834013808022db06f5f4803e046360019608021410075548048080112700317483a203a02001bc080009d042fa880380806a690005788004080048b15f75080a4302498000c0807eeb001bd0804608020a10021fc805c033c8c004e05717000124114340036026d2000240de428005a01a5fc005e080167500dcf88024080099b0086a080e00800859006b60805a08001a335f3b4819008001cd00ec1c8006080004305700080b40f9318005c03aa200174024aa80468086f2e90001b880a80e115800f6080250704740480180860eab00004c8016080121f3b1ff0803201b1340070080528100978c8030,
  0x800b3f0055748080080095904210482320800727005c4081be080263500420480340802ccf05b71c802608002e30d7a50805a08034e10511e48012045c580034081669f0004b0800c080064d007ab8801441f6f0000606d9540054080535d0023ec8076080195b00c2108086026fcc003602b118035e08005e70085d48030080098f18a9a480c0080045d08541c800e080616f00034080a80800dcd06c710804208000ad01c8d4802e0802c69002c7080243e2d58005a080042d012ad48084599a6c00480800b295061b480540800a75037ecc800c08020b107bda4849e080ae8b000180801a080843b00082c800c080078b0795f4801808000d30e9d5c806c0818df10009948084080564d009364811808047230012e4805a47e5c0001a080099b00b9b48040080118d003ef4809c197724011a080096b0056a08066843aa40008292b8c00ca6f0cf000c208449870003448010080010d00fbdc8014043994004e080015100c818800c,
  0x8002f5018d08802a080d6a500285c80560ab251b0000088018319b08001c5901f000020803d4305fc3c8012591b18003a0b69340018080015b00af74808a10b030000e25bd340004719694000603e88000260801391080c0c80160855bb50000a880060800251080036d032eed006648ef700014080016702049881a2075d14016a2ef25001fc9701580008083748100014881e608012b30042c481e4c681b40006080001318dbd88008081e5210008f8800608079a3003844807c048714009208011e74200d0829403d68800e80800c73111318800e080c9cb001e04805809030f3000024801e0808ddf0036f080a2081f49300009c8008c0847c00b20260e8007808002810800359017e0900e6028ec4000a0800097080013901ed990068071108003a0800061042ffc806c054c5400480801a2d001614803204ed7800428bb4e400d26455b000ac080a6b50007f880ea,
  0x1425e4000e0804d590040588010084cd57000078807a253444002a39dc0001a20800bb93fed248062080067f388448824c77ee2002580809e53000ef082fa08fdaad00001480dc08005db02c0c4803604def80038061828000a081215d000564800e1dbdc8000416f83000480801bd9000960802c3a66e8000a080ec0b002964800e081b145000c2880a008006cd002718800c08000e5272b80802a08089cf000ccc8012080016f0755588014a18060000a08018770555b4809008003f504faac80780867f8500009c80d20800905ad00b880180821329000888805638eff4000417f13c005c0286f400d608004a90fb6108032080039734c24c802208040f9004f08859a520cd401c4021ae4000414a054002c01a774016808006a128ad64801c08003d74d2fec8002058f00001e08113cf0021ec810208020ff004c40801c080489700b598800c21e2b0002a0800d030013a48012,
  0x1ecbc000c0c3788b000004803c08182cf000094835e269e50000608000ef0800107078a1505040804f490030b4800e605020003c037d7800044634a0001a1b48f4000624e2a000060800a670046b4801e94e23800520806e770053f480ce0801fe7005c68803664c8ec001c0a5e4c00a42f28a400060802803001d60801e10cd2c001895b724001810a6240004080008304bc0c8014081d13100068c801608eb6ed00001880309b29c800560cb899300000480060798500010080022315ced0803e0800065202c848006080240503b738800a0c21e40014053a8c005a0802f27001598801008039cd0007c88008026f3800c608a3a090000dc80580802d49003204804a0801723000bd8800608007bb002d04802e0786300024080002f08001a36f23b90002082239f000d5480420878800036317434005a13db600042b1b6cc009a0aa3880012,
  0x5025e40072080c3d10007b080440803eff028378801c08008c30033908176080783500076480a81b28fc02a67e6e1801b06fa058002ec2e824005a0a1bc8002a080035b008fac803c07a01c00484ab47c017c08003ad06d77480120814e670001408004180000723fd788014a32bb0002e08001fd080051700d2b5006808105e30014fc8058ad6a8400140fea7c00581195a400b406bc4c00c86b3b54000a26aed00072ce5104000804918401c8179b6402da0200e80068080122b0085b8801c6fa77000300806cb300a8f0804808017bf0f9ba0804e0802d89001a9480980800c9d0093bc8172180c9000689b0f20001e52f90c003c01c454003a097ff8002a33470400060b1dc8018008006a3362f888044045b300046024a5c009808004d504e0c4805401a05c00464d73600002,
  0x34dcc00040804bb3012864800c672f2400900d6b54002a121380001403180801085b03a8040e080771b001c24820a080d283000478826a3ca6b4002a080207d0693b08028040da0008c102c88001c0293d0001a909704007008006a337dd54800c08034a500390c801208090b90096008048084047700039080a8080008308003290f10e10036cf576c00086e2d9c001608ab46d00001880180846c330000a8801e43a28c007201b108000c0805afd021e70804a087c4ad0000a48052080010d052e1880cc19b3c00140080026b006dc080f6a008ac0378080259f000d9c80c002c4d400ae080052f011d58803a0801b411880c48092084de030003d080340801169229098803659cb74006e080e7e9002740821650d5a4000c0800c5b1224ec8052048ac800240466500078c4a0a0000e0801cf90073c4803a0447f000180800409657ea08006,
  0x80121d022e98802a0bfe4c100000480840800e8748a46c809408097c3001d948002080a9c100245080601d20900004199c380008a5ddf800640801f670064b080de08005113dc98c804a080006d0406c0800a06257400140802e7900d8bc807c082bbe50008dc80260804937004240804e0a7b94008e080009508b5d880200d09d800dc08003350f3ff084b80802719003520825c08001b10089888012024a44001e1207f8001e08dc9c00200801aab0063148030335bcc002a0e0e580058190a880020b92d480010128b0800360ec49c00061000049663a5080e0080064101bd308060080051b4dc470800c627e9800a606876c00184ac40c003e0434c00010080002507f260801209905e300000c8054082462300084c8026080085f037708804602538c00620803f910023a8800a9e3ae40096080463903a0c8800c07eea0000e01a8840018,
  0x80013906c4c0821408049e500499880aa05b66c008e01bb58005c0800fb5209410806c0753080012057bd40058775b9c00140828e1100005c80a004f5cc003602d5d0003e41b994005408000ad08004ff045155006005e21c001008001b700b4b48026560320000a08013872809d4806e0a4780700001080100ba87000c837db00010c10f72804bc082f5a500051080240802195084738804a08005f304e38c809402c34c004801c1ac0044041e04004e,
]

theorem S0 : RSFrame.seg 52999868000000 52999868997476 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100141054014111450015500411514500141451005445110410400014415404505514514410150514455550555115154051415515510410155551555555510554515514415415515515555514554555555454555555554554515555504515555551555555515555115110555555555515555555551555555555555555555515555554514555555555555555515555555555555555554555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555554555515555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999867991808 0x0 D0 7672 = true := by decide +kernel

theorem F : RSFrame.finOK 52999868000000 52999869000000 52999868997476 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100141054014111450015500411514500141451005445110410400014415404505514514410150514455550555115154051415515510410155551555555510554515514415415515515555514554555555454555555554554515555504515555551555555515555115110555555555515555555551555555555555555555515555554514555555555555555515555555555555555554555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555554555515555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999868 * 1000000 ≤ n → n < 52999869 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999868000000 52999867991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999868 <= b) (hhi : b < 52999869) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999868 52999869 RSData.cov b hb hlo hhi
