-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065202
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:38:35.950483+00:00
-- url     : https://prove2.me/submissions/67bd6562-aa7e-4a75-b016-42d490eb0c12

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065202. Every even n in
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
  0x41d660000c08005c900271880444c69400054080030100a5f8800a2e7b8c006e040208001c080062300ab308008080a2230060e0804801f01000249b9cc8006008045c7001c588076087ba8500018c80b0080681700212c80542221c40012cd7030007c08070a5002fe8802c3a402006ae36f584006a01c5900014080595700af58803a02ab9400667f4c88008c08870b5000130801002d0f000021065ec008808337d5000144803e155e00002808003b90048308014081b0d70002a880160800ae5031e548006080028d011970803c2d172800186a3d28002410b420003808001fd013fd0801c8327b8002a5673b4000e080006b08000a30b75390006080d481004364804c0801a11001644804404db6c0040a59d140042081ba7f0000a8800608024c50d887c80180800a3d03a47c802a5e0038001ebd87240036080061f0073e09574,
  0x1e0614007002009401d0685594000a0b611800620802fed0a01e4802830873c0044082634b0000dc8016080010d02520080501104a0010209ec985000014809a18c0780302080128f28d46480223524a000560811fe3000284804c080018d091adc800c08022b7003fe48008aa290400be18e868004429041001900af3500290057eb0003c0c036800100801c4f0018d88020198d5800240800c4100b2f0801eb6acdc002e083851b0002e8801227cf9c0030063024000c08005290069fc802a341268004a08023350017b4804c01be4c0018080907300a7648038084a18500004480767e3750001a0800c7700173c80240d5ddc00ea081285d00038081bc0801b7300798881482c8c3805725ebd4c00820809d31000e708042adfe440012080909d0005e8801a0800f95033c44801c09b10c00300800db7026bec801e,
  0x801a93074d00806c080098f04fe7882a83fff0800c608051c1004cf4804e0852dad00031080ac0804a57001518822a081545100093480363d365800b80635e8002008019cf00393880460bb14c001808007cfdb63cc803c0804a8901d49c803608008334cfbd880aa83c7d4002a080020b08005170093210004062538000e0801d6900106c8034080094d0ca8fc8036080010102e638802c083ca03000110804223432c008e0804043003b10803c05bc98000c2269e000124c370400320815691000118810609a98c0384082204b000d74809208004195cb420807e20242400180be9713000004802a080060d161660801808001f3009bb080be0800f2506fa1480500d9dcc0054087d49100005c802e080189b062eb0813e03699c00020a36fe10000108046094468f00000c804e11da380002080a2d70006ac802e0800e2119fde88050080013d169b08801e080100f2063a480364b10c000060810d1b000154806c,
  0x804bad022bbc800c0802fc301acfc8090d56124008a08002510193d080120b1e54001c8027040002103ab00084228178000c08013f9001d908024106cd80072080a64900928c80120a71a0001c080602300ba188002097cc4004863d27c00100800d3d3d0a0480aa08004ff39cce0801c08000ef080024b013459005608020470bd584800408032150004bc802c0810e7100196c8010080019108003a90113f5004a0805e07000838805a03efa401aa08032e901fde081ea43c4040078080d3690013a4806808028bb01027c803a08028d90008e880084d3d28002209f474003008003f50047f4803eac31c800ee0800397006fcc815e081f100144656888004e0801b410da47c8094038ff400120800083080009703486100140801369003a88807208021a10a26c480640807b770002648042080006b080008b13b6d900240cccc00074080bc990005788102108c7400220800337317190801e066504002a,
  0x8006171cc2a8802a04e48c000c081297d0002dc806c08002bd0800371019855005c41b9f406b208a0a9f000048804a0801139000ee480ba05045000360801b9105d16c80060801aff105218800408029d50042f0804456e61800480811d35001688802808002390170b880985e0ac800180800a97001948800490798000242bae38000c08003d7025da0800e271e04001208041bf000d6080340800c91009eb8801a045e5c007c0820b690007d480120336780098080cbe90092c8804608192470002f4806c0c878400480800ffb00801c801e08004a94adc7880061eb9dc00c245b318002208016eb0978e480140800377004bc4800408002e30cb70c8062182e00003403520804b00faff800b4087bd000ba099aa400fc08002093b70cc806208250eb000620800c0802b330374388012a1735c0042407f6000105049c000140743d8002a0800b576d66948024,
  0x70e7800240c10b0001a0266e4006a019b18000e08023a70dfb5c82ee25ed9000180945800028080047f09b9d0800c080790700ead8800e13250c00042d6dd4007e0801d8912c49880240800d0311b2f08084080040707d298804e1f638c004e0800c958bdcd0801a080452b01af8c80467b5310001e0801a89004e9c8060080012508001bb02961d0080250d6c015a08000fb0800199012601005408044ad0046388018026bf8000205716c00d604f7580072080121f00479480240800c255648f4800c08006c50106bc803e080103d00117880e4042e50020a0800c5b0075ac82081f58ac000201fe58001219ca8400a04d53d40006298c08001e6a4f7c0038132d3c014a080008902b988801008256130009d88014080085903ef3080123bfd7c00ac091b54000c08003a1007854804408002330195148076080700f000fa8803c0800515656d90800c,
  0x800305005520808008005152727208018080035b4d7e908172087b94002608939a3000040800cb2c628003c0805723000850802e080240b05436c802c0802635000734802201f098012c3e6760005408012af021b2880300809ab700c468802026ecb8023a0802ba300136481923cf980000404978800240804e9b000330806c2bf21800021f6f640028080078b0d58c4806e0a2dfc9000008823408005930a96408270a94e6000660806dcd00032c802e0253c80048080f48b0001c8800c0808447000cf080140800a8502a998802270d5ec001a0713b0004c08008dd3205c88014083ef8100005080040800d79018108803c0800925014790806c02be1800d40215f000220819a3f000f0c801e080008324efd08020487d3000580b04c0002406559800422f414400142901940160065fdc0042096d0800741ce3e0000a7c1574008a,
  0x800c31811d7883121525b400040804e0503ee8c801e040f20003c08071db00b2f88066112bb40032080009d080014b4fd4b900040800821028350801a0804db100035c800c126e540012080010700e9c080461e50dc002a0b3220007e032274000e080074508008a5002499000a080540d018cb480140807219006f5c801608017090080a0805402d678000e083e8130000c48204027ba4006608000fb011c38818468c4c00020030700000a08277c30000b4802a0802c41006ca8800286627c0022080d117000c90802a0a9bb400ea0802eeb0354d88012081839700009c804e0800a93017fe880200809cfd000698805a860a140012267eb00424023b680012080277708cde480660804e670059888018080071f0388f8803c23bbf0013a788d3400340805b2b01d484809808090950004cc80525e9ec0005608142b100332c80a2080031331bb3080de08085fd000644802e080003d2007d8800c,
  0x8003010113b080460801093005484806801af140070080189b03a7dc81b815f52c01d47e810400162b4850001808020690046e08006080025716164c800e053c980028080684b01d898806c080745d01bf90808c0802273003608800a08005cf00456c80741f0c6400647ca214001e4722d800420b1fcc00440948c4002402f00c005e020ad800080800e3b004358803c74e9600004080c1bd000b8880560cdb7c00d60baf0001bc080078b00a33882529f3a5c0014080901700601482b0494364004a01faa80024082bf15000c8080b4080b3cb0030e880a823add8002408009f50cb0808136b67cb4004e203658000608002e70085bc800673d2e0001a08003374f19ec803c01a5540040080033d00492c800e02c338004c08011c501d28080380800119080066501667100841a9638004c0e061000a20803a2700d8cc8332,
  0x800581007ae08028080af09004950800804e08000060802ee700ab4480701c91ac00200807e4301514c808a080095901f7c08048039c5000060800a670515d480460803f5f00109880784246c8011426eb0001940800e71116ba8809a0802dc70006e48132069e4002d00e9a600014845458010e2b8fc4001e080dcd3004d60802a07eacc001e1345700016081c4a7000d148030cd995c00140b0a04001654ad1000325ddbf4019c028ddc01145ce194001408284b10002e480c00b7e8b9000004804605f05801160800c8306de34801843cf6400040800a970ae60c801473afd4004c7cf584004a0805281024100800c03fa48001268b9cc00960b12c801ce08000df080011b02a6ad0076080f1d5000270803608007b50049a4812e8e26e8015c08004b1007750806a17e77c00064280d000180801fe70862808038,
  0x8008ad0047288050080011b07b47880ba09a138b000014803408007cf49ba14849e08002b31143c0822a06e6bc008e08006070429f08096080560b000564801e174378000e11c06c0030080059300db94801c0800e2f47958c800e27c458007c0800d1f0049e080780fe430002a084c18300003c802c01b3a4003c080123115ff14800a080008308001a523176900140803bf5020230801208005295ba0d480960801073028d8080e40801b41002288806c6291e00034057a0800d217ddec00201d3ee4004e01e6b800480803c17002d888042080184d003acc803c42c9dc003c036194007c080008908001910b0d3d0278b4b09c001808003fb29918c802e08003c73b7780804eaba23c01b8083ddf300016482ec08002a100558c80325ca14800780818cdf00011880582f27580042090b835000054810208018b3006c3080300928b000081fbbe0000a08079af003dd480363732600020,
  0xf6004003c080086901faa480900818bdd0007fc80040808041003aec81880f7d140070085bdf300006c839e0847d2300008080282aef70005c080b69f0002a8810c94e06002780800cb3091eb08016097ac4002070aeac00640803c0100554480080803275000ed4804c08010a30242f480320804f7b0260b0804002c190008a15d95c005c060074003a1664d000720801c8b0023c4800608001b70eda80802a054fe4005c080386500055c80360807e710033c8800c0800de577a97080dc704ce80026080fad9000434818a080017b01486883800800191036f68819608001d300be5c80140800175009794801208000171443e0801e0800cf70cd9cc802408040eb000814807e343a60000a049d1c00e6080119b140e008022ad097c005c08011a12b168c808a52dd500034080008301f42880300c0b58004808046250444a8802a0779f40002518fc0001008001c90785a08054,
  0x8048010022e0807220e80c00b4200ab400148ef3cc00de03bbf0056e03305400140802acd0012d480941c980c010a0800805c16ff0800a03840c002c01e50c00360802fcf00050880c6100001150ef2480480801c8d00250c80280801cb503f1148012080059f006a688036080f86300027c801a0823480004080eef100012080120802195006e1c80560297100024080005317b018801208202d500007c80f6021c08006a08001eb08670c8006080048134ff08800c08004cd019f80801e0803b110004a4807e08001df0790f8845c506d30006cd35cd8024e0812d250000f48012b6cfd800724a4fdc000608000b5056f688066093fdc003c12c2ec001618d84800903f2d78001e083d2d70001ec805c08060d9000e74801c4b807c000c080efad00198c812c0347c4000208032b3013ce8802422967000162c1b04003c080062300adac8050,
  0x801025022f388008080748900024880240800829003050801e08000950fe2e480069e84c8004008012c1018918802cc978b0002a75b8cc000cb7d2ec00640800b1122a2bc80500807cf700023c816e080203302ae00812c03e398012c5edd7000107bcf9000185f2500002a0a43940018042654001401c6cc012a0801e710036008020083c7cf000040804e0202640096080017f00b5d881fc08000250800581155401033e0238fc0034080029397a184806c08002bd0302648012173ee0001808006550311d0803e0801ad700595480123ff050005a0800067050eb4803a080008b080015d03658900f00903a8004e080003d182c948024080011b10f47c808c04a804001e0805585000ef080280800e5d004a40801a0eb0b400d00801ef70080f4800c0801837000fb48002080f58d001030805804362000a408000e9043a988006131744001c08008ad001b9c803e080028d02db68807c,
  0x8002ef08007c9004c5d00060800acf094d708066080062b003084805008016f7004204800442bc9400d2095a17d000018803008176ad0013f8801e0800283080052701413d00f0089ac9d000024804e063ba0012208005dbb5e85c81680800923009b8c808a0800745012718802a08014bd0fa6f482ca6e7cd00004080da7b0017288018213468000c0804a4100030080240800eed018a3880683794a801f8080ce2f0010488270059b580016ab1bb4006c080033d08006530099250030080002b08001eb09458500020806b110002f080100205b0003c080002535a88880243bbdd0001808046cf001260800c081857d000f7880360801bd100084c807407dadc008a080249b0dd1e0807e0247040004088b1170000cc81d00800cc7004a6c8010024ccc001a080771b00030880062eeadc005808030e5000c248006080bd710003608030a7b80000d808103e10010b080fc080006508002ab02f5090192080e3c90002f48228077c34004208006c5019e60821c,
  0x80a2430004a88078055e0800c60806217000484802a0801ecb03a6a8805408011f5002f60800c080e29d001978805a08a7dc02e208377b30000b08040080022d080050900a89100060800a85374fdc800c08244c004e044910000c0802a4f001338801e03f69c003e0803f91001e4080420802d8906e23c8042080051100396881680aa8280028080045d66dc98804260606c00ae08010a3006258804408006f7003cb0817a044a5c02be08006fb65014080d208002f900901c801602b59000060803fbf0267b4806609e4180074112190000a8b2114003c3999e400200d0084000a08027ef0064508012080092f1bf39c8006ba69600096bb0fa400ba0800805001e0080f00800925005fa081ca9ce114001821c52c00840832a530000ac80043cc9840032080d9f1005128803cd683d002b81000043b2db00803c080011929246880362b2544000429b914003c,
  0x7a1914001eb23c58006c08816430000a0804067bea0003008054fd00084080ba08008bd04faf4800c0802e1900120c80260802b4f0014a8802408054350012e0801808000c5017d1080b4080114708c1c8801e08014a10626e48010208aac00860806ac90026e084480806b2d0011108036079d04003206b740000a0800305012f9c80020800c25040cb88018080031d007f88800a080e101001d1c80bc6c40f4001cc39204009601ee8800c606b85c004a0807705000b3880dc08032150153f081680a2060012c0eb6f8004e08000a7080022d02e9150002080ded7000128809c0800ac1033a7080660807721009bb4803008043e1001d0c802403c3740024da332402320829101000bd0818c08374b7000048802c52186000b42354680006667ab40034080dbcd00012c80260819c3700149880600d66a8002eaaf9c40030080922f0005ac802c2a4f0c003a023af0002c,
  0x80cdbb000b7c807208004630095e88086089bb370000d480cc0a02d4000608064f70044d8809a0ba15c00301856dc01f20800c31358710839c1884d80206a932c40090080023b008a94801c03095400380805fc50135348010458d540032080ce150032e0805a476fec0096363b000028382e90003c080003bd92e288012080a75700831c805008005a722d84c800a0aeae00002080028d080045d01c5050040080025f07406480140800bf539dcac8022123e70000808005090272e0801c081c871000288801e080999100024c802ccc2df400820800ce52524b080380b69200018036c70004e0ae95c003c08000f114d49480580804c1502f60480501d2dfc015479ac1c00e6028ec8007002bea804c80bad0800c60800277044d0c80303fd02c00140800301051e8c80b45dceec005abdf3f8001881c128002808063b30048d88062,
  0x80ad6500286c807e3d3180002e080139d03cce4800e0801feb0020988030082de7100006880e43e71a00294790a680012080094f1236d48034080065b7facc480203239b4007e080489b00fdf0801608113570015cc8086023a880022021774033e080016f0177988036084feef00005c802e7d7bd0004a33b894002841da740042080c9eb0011b880360beecc001e08120d30002a0801a0808f9900037c80040801a2f001794801237cbc0000c08000ad08002570349c90030080006b5b786880720800a7b0056c4802438acfc03ec0bf7c3100000480a619084800622430d400060ec1380042026b4c001208c1c79000080815608001a310d1dc804608000bf1b19f8809ecaaf7400280801dd7004b24801a280dc800120814c2d002f7480b4406ef400d2080042d005c1880640800283112410801208006d3012da4803008002b34db7ac800608000250ac20080060800607002ea4803c,
  0x950b1100001480760838a7300013880061e423c004aa266f8001e72e6d4000a0805f77001878802c080075701db90801c02bae8006608008db0037bc8032140018006a19ab74003608313ed0007c880080816d750001b880d0080092539a1b8803e080a423002c9c8052035b08021e6f4c64009a0806dc300f4f8808c737c90009c86354800d631410c00fe0810f370029b080fc09d069f000008801c031fe0001e08010792e8e94804e080018d0144d8804412d58000be9c0b64021e086ab13000028802808003b3051018803e08000bf08000c518b585002a04eb78006a080f5830032dc803c1c1fc4003e57f3e0005a4fe7e400d00846cdb0001a481bc0801a2300351c80b00221b4001c08056d500264c80fc087a31500003c80260800e5900837880a60800cfb0cf924807e98e590003008000610e71b080cc05e0f8010a09194a3000044806a0807a11000570804a,
  0x2c4f48003c0b7660002a249fe400f60800dbd641b2082b208a963100006c82c0080507101de7c80e808080ad01149c8050080748d000a7c80dc0803445045a44805008118b5000d24802e08006410046c88044267c50002a0f9704001e46b68000300fc320002e080d12f00399c800e17be88004208005b301618c80061a4de80040080089b095898806e080fcb5001a0c802e0800a3109e520803c081d801000f78802a05da2c009803552400a801a6d400ee0808f65000e8882483284780024080a44d0013608052080281b0010d480560808cad00067080960363d4020a089cb0027a08002e309ea3c8008080288100198480b20d57c8000c08044c9000570804808017ff0e8a40805008c34ff000020801c0801a3f013e7880080800083d7d4a880700300d800304310e800e6080078b0beb7c80ea7261d80120080fccd000328807608061130285b483ba0800d690cf408801a,
  0x801c4b0dc920804207f704006e0800481603a008042080025701f4b4805416f0fc004208002cf269990823e0432b4021271a550001205929c0006080008b080082901d781005e054e64005c08001752f447c800ab598d800327aaacc001008020b105fc1c80200800f590ac9fc80420800a3d0087b08052080019940fca480c208005d1019e288042082777b00058c800414ceec0072080013d2a06a880c02e489800140800851757970822667d7fc00e4267c9c000c0b29bc000e080944f0081e8805401da8000a00800cc71bad4084b209770c00fabd1ed8003665097c00140b75d4b00000480301a029c0012080170f009fb0801c08003710148c88014080026b02b1908084080e08f0001b880700551e80002871c6c008a071e7000060602b4001e0804b0b0142b880240806ae7015b60801008003a900dd408026a6a6d400100800fa700a3bc807e,
  0xab7740030081237f00012c8096080004f08000617d226100084e2ef0004c169c38003c0802d1f0148808182b1d03c010c12a3bc002a0800ce300e010809e1c4bf4000a0800a93005c4080240800a1329e9f8802c03e0600028080035508003b9007d110020120e300090080059300e9f080c4080035b10240880547383c0001808000430780308068080452b02f0c0819c083b8970000d8806007816800a453d8000100b58600000808082f9009c50809a0a2df0b00000c80b001ad7c007804d14401500750ec0258080f5950004dc8042080d427000578800a04133400c80800d550493f4801e0812cf70002088036081f29b000284801e0800509091f708040080013908001bb02c6d1005aae52d400420801b251bc2588036080011508003130274750024080064100671481404008d401666cfe280078080421f0004f880f0080078d42ff4880300800061080011b0291a9408a9d691400200802c39047324803a,
  0x8006f70040dc8066179a980492999b6c0028080e1bf0002048038039f44003a8755b00002080047f9a65648022080404504de0880360802363016b6c80782e57bc005601e3e0012605c66c01bc1cd35400c008010bb00248c805e080055108008ad002be1001e058554000e08007e1076768800a180000724ba54802a396960005408008dd108eb8806607380c0036080139d0d3980804e0805f57012414802408006ad0041ac800c080046900738c81340841f403ae0845563000140802a080006d07057c8016080037301b3c0802c0ce9a80060080060730fb68801808009a900780880040800d1f57cf30803c24d9080014089e100048080105100d6c0801c0485e800120818c070007bc80c608004a30944e8811005cfa802e80812dc1000238801c082035d000090800c14dcd8002606244c00a6078600000e0800529bd265c808e081a6ef000588804a0803bb70040948004,
  0x800133052fa8805a08238670001cc800c192644001608000fb03a44080147d493800181f23380088462168003603ab6c009c080127336498c802408000ad119ff480780800b2d0097a480300e519401a40802063001b0c80426c7e30000808082bd0001c08012134aac00365cb2d00036081cb23000d0480c0c4a75c001604e3a80044091730000a08000fb08003e502ad8d003c03d2fc0036080c491007d58807208006b9057264811c080560b001ea48024080510d017a8c8186618568007e8a605c011e0800ffd007e908192080011523835c80840800509005a0c8068081a7a900145c80f408004c700980482280802975047e5c803219535800466d21a400065b3ec0003202f1ac0028080027728a0648002160dd8004c0d52700002080165500661c804004f3a4003c070dc400380801433082064804802f554007e082ea510000688072,
  0x80b5000018080052f02031080c61c3914004858b92400260800a993b4278803c1cdf90000401d0e8003608880010001448002080b8f90076488040080010126a1f88038080795d014de8800408000d32abb80805008080f50020e0808a0b5e4c023a080078b018fe881542d45f0003c080026b0800407019b790020089df8000a0801843000c24801a2d5a500022080079d05ef14804e83d57000bc080280d0138f8802a080103d026bb480be5735b802f60816e9b000fdc829e08bce0000e06b76400280837ea300027c800e080858700fe18801008006ad1c2768800e1a4a040028078d8c005056ec34005e08643fd000090833e40cdfc003006c4940028080085101890c80263a8f38001801aea8000a080001d28311c8008ce5b1c005e087fcff00010880a81ed39800a808518750000788008027e08002403d3700040080055702efb0805c,
  0x803c1100111080960800f951ec054800802b22c00640801fa500ab6c806218927800be080009d9fb6048002a79708001e0812f3100068c8088080327703171c802a082372900034880148111e0003608001e70e37dc806a053ca001100800b511d5400815c0801edd1632f8811aa9f12c02d0080063d4dc89c837c08277c0024080411100083480186913a4003074ce740038023f74002a12dea0001608010bb0199a4801e3575b8000208001b708405c815a7d1cc00008a0769000a008ad11d00003080384f9400000a8f544c007e8db670002626846c0052080001745ba00803c080051b0f46c880bc1c0730001008938c9000030800e8c31040004095903500000c80989288ac0042191b58007007d9b8048e080810d016acc82b808043e7000704801e643f300010066f3000541efd68001a0813ba3000334803a,
  0x1eb3800082080232f015b34815e0801cf315e5c0836608016f9001c4c803a0800dd5015a80807e08000610bf664807a15d15000ee01b45c0002c7321000660802b7b02443480ee157098004a080006102aa848076062da80080a78d98003c0800035068fb0802808001b10936c08044a5c2a80178034ae800361da51c0024082bcb700018c8006080152500133880124409dc001404ab0c002808d9cc0036080069d193c80804408002650d1ee8801258dcb40072278ef0000c0800fef003c08818a0800d8705753480cc5c586c053401b5ac003802d424001215e1100070080013905db108008080004908005a7048f41000408047800240806e9f01cd10802a080410b00e1b48032080032b08504880340a539000087900400012080010f080043f042d95009a0800b6f39e418804408012b902ab20801213363c001e092f80005a0206bc002e,
  0x8092410003cc80d80803c2900ac8c8002896660001e08070c30003ac80780802fdd00457480460813d1d000348802c0800bb93eb5b0803ca0680800a808030b9000e488024080006d3dd300800a01c7340032080103901e4588018529eb80034080585500099080060753b4000802197c0070c1247400840800f7f367c8c806e62cc5000820c10ec00bc0801ec1001b948012061970001e03a394009a08033f100270080b608031b1004c94810ebcc06803ca084cd1b0001ec80240241bc00800291ec01e608001d3051c508004080094d055e48802a08001250d203c803208001fd0e73108034080c37100196880daccde0400a2c11950001c08003590053e8800862c4b80028081b2a7000828807a01cf34001e0817603000848801c17ed10000c16da7800c60802c810067bc8018080007107d0f48092080028d0066e880160803d9d0005dc803c086edbf00003c804a,
  0x8005bf1500ec80105db58c003c21335400320802a6d000740802808071c30016b08068082b5170002e0802a5eb1f4003602cae0007e47b2c4001c08005e729ce7480060800c31001aa0806c020e08000c0802795008f10801808cb80003c7d6868014c04b910064c08254410003188006081247500444c802c336f140078177d54003a08147650000f08048083280000c080383301a4d880381708b80018622738004e03d00c001608003a1b31300808a4cf1c4007e65cd3000020800b1bbd4264803406ce34003208052bb000b208046049284001e0800ce3004c98802008007c300c5d880225797a400025f2490003a081916b000c54803e0459200012187ccc0024080fadf000cf480b2080011b060b1080420801aa705dd8c81f408006ad015d548024329144003008ec3c002e5a4620004212398404a4,
  0x61538009c0803607000e00802a08017a50099ac803008609110000ac806a01e4f8003001e978001a0c70f5300000480220800aed0026a0804803bc1002f4080006b080009d1a2db900e408064f1011fa083d808010c9133ef080264adfbc0058843d14005001cd9c0028070bb4004a08419e3000350801e0815c95000ecc805a086a7d5000040801e080010d1982e480821edb000098080017fd9ebf0809008001913e2d50801608005a70870b48012a2a0e0003e08069d300f064803a0800ae56f6c3082180800089080013301ea410042091050f00001480300313dc00060857a27000110800a08003d7039ccc8024c4f55400440820801000c04802ed61f10004208003a103a2b4805c0830911000194808808003cb01f01484ca08035bf01fbb08150080029300a0f080c048f05000600399b0008eae621c005a42b580000e46c57c0028087c5d100006c801211cbb00012080071f004ca48008,
  0x8005fb01476080aa080032908007eb005fbd022c08090170002c480a402a7cc037e01fd50014a6f70cc000c3ed764001c25f344009e08ae04d000050801608021b50166a4803e0801f0d001ad880281543f8006845938800226bfba400a208006f70687c080260bbdc17000004801608002ef08003ad01eb890026604f9c002e75e8e000209539e0001c08005991cd5c880ae02d33c00120800a21151c3882820417540116067b8804080801a6b0051f880de081cec70005a48028c64794000e08032d1000bc08016080095f1b80648018062424000eb729080004020040002408027b9000f488014046b50009c0ae12f30000088022080283f05c85c805008019790115b4803443ddfc00260db58000780801ecb00d7b08046080019101284c807a08023ad00d7f080540748480154019ec00018080183707d13080141e1d98000c1a1670000c,
  0x80028316a490800e9086a4005a08017330036e08022080019901565480024166f800220800823001e0c80ba0302a000080809b1d0001f080ca080116f03582c800808015bb198de48010122cdc000804aadc00120800071021fe8800a0806a7b007f44808c01d86c0004084351d0002ac80a4087ae4002208031b1003a38805c0801c3d01e5e0804c0809bbd0002588002046d3c003408007d30a56848006080137b106530814c08069e3000bc8800c0a1a2000cc67724801180801c8b19ae988372cd8264032405f664004a08069b30003b8800c08001a300dfc0803a0800283007fa4800c080399100102c80a80800133080026b08817d006e0436580006281a94001e223040002213df04005618103000103723f000140800823043eb880520800e710c900c8032081b29f00010080240a5e8410000088016440dcc00fc0a2e4c006201cd90001e19d764003a,
  0x8001fd00954c8030080037102b3748032049988000c115c10001c0802ce3005ad8805c083252b0000a080dccf7d58019808003b3008e98811a3287dc000807406c002a0805b87000460800c08026c30e47b8801208016191bb3cc800c08e00c00600dfe7c002a03590800660801c8104fa0c805808002e7cb6a2480360dedb001040800dfd001708807c080187f12ef708312480924009046290c000216262800760800f434254fc8014024f4c006ab0dae000e408142b1000b28801423de50029e0802a6d0009e4809208004fd5e86b0800607d224008808000ef077844803208048a1046870802820000050800067b19181000e0802c9f0060ec800a0801b4f02529080140800be156fb188006448054004008148e700080480ae08016ed0780c0803e82e8e401800800e9b01137480ae08037f3003c58822608008050066fc80b4080040f2949b483ce08196bb0002788058085db2f000258803c,
  0x8003f54da534806008005d5006dec804808194e9000174800c08000c10580a4805608082250049708048080349d004ac0800603c9ac0046a9ca5800540800043080005312f181002008003c76eca40801c0802921015c7880300801d890008e88012088d7c00ba0802b99001b908108080085d02280080680959f61000010831c080062b3d2af8804a0800cb500f0ac80d808005d127a354829a0800649009080806c08000970a45b88024080038b035ce080402eb720002a039b1c0008107794002e933de00018080056506aa1080de179394009c03d914000e080016105ce60807c27a0080020511aa80054080017502e60080463dba2c00120af0b0002608002b306bd6480460b1cd8005408025b1003090802c0818d75000178806403111000cc076f38009e0802eeb0005b4800c08001cd080075100eec500483cfd1c001008002590a100480fc2786c4043808008bd001e0c811002302c0010,
  0x1296c800305b091800c608006496d39cc806461128c01100805f65023584800c32aa94009c0800f4315a2ac814a0800c9d1900a081c2080063d4bd3cc824c70db9c01e40806c5500105c801448b414001608006110082688012080030154b61c80380803347013f7c80640803bff00b604804801ffa4000808073df00113c806a08009072edec8807841cbf8001e031d34002608000ad143620801008003a90256808068028bd000b40800c6d003068802408000830319008046080089b03f6fc802a043da0004a099b5401d216bf48008608000bf044f4480e2035e08053c0433a000160801ae304bcb4801a08016930025408034026c280030080026b120108803c0804205001b00800e061b740010080024b00d91480e6080016108001750356190034026f7000540205c800260801945002fd4802a094448005a0ba987f00000480d0080c5410006e4800c0963ec100000c803c,
  0x9ce70023c2ae69801082779d80036080011508002dd00edad0010185e14001815dcec00d4080035f4a9c0c807e08008e90261388048504bf8004608136f1003144809824826c00042baab4001e0800c2f002b388038031b58000a2f19b4008a08022a30103e080300800295118140802680d2cc0034080149f031a4c801e080015d02e5908012026f0400240802ec300c90c80720800757330600802a0803e41000ec480c0080d76b00075c80f614afc0005408008290f6d0880c0080002b2a09d881c20ab0b9100000c84109810c40024ccfa4c001e0800469302050804802f1a0009c2e32e8007069bce8000c0206d000080a816000160800ceb0e0e4480748fd394006608025e1002bc0805204dcac007e080c911000360800c08034970418988008081508002a08000950196cc802208000970281a0803808005b30441b080b8bc37000014,
  0x8669af0000c080240806d31000b588008291c58008a080049306f70c806408004cf4519ec8198137b14001408157c7001bdc809a0803d1900330081fe08001f73d382482e28e38c0006e080373f009a4c802808006a300aadc803e0800dd300cde880a20359cc018c0804177030fac800c0cc49f3000004802a080048b0066108012091cbf3000034800c05bc940046022158002c0805cdd02c3f0803401bbe8003608032f900188480380804c5700922c801645edc000300813919001fe0803c01dbc800ea8d42cc00144f652c003a0661c80060080151101a058807a080038f01453c85020813d0b0008408006080017b64e6cc80380801bd100fc0481200803fe9018764804e489388004608027c500b61c803031ffbc0018080159b0229a48032022418000a03867c00241b07d4000c08108c1000bf4803608004a300469880120805e1b0002f4802a08064ab000e708018080219700a8608018,
  0x80078b0074cc800a081e9bb0001e0800c080b45b00b1d8802a08037f705b32c80308cb704002a61854000bc2c88b800100800cb3008fb8805408001070f768080480bae10006e0797b4003ac470a000240800745014b088050080199707adf88006080c6590037cc804c1386840014246d64003c08017b306be7c80e40801b3b000d7c802a08044bd03eeb880407996c8003c048de00042080421f00443484d0080015101b41c805a080035b2e1d68804c17f670008402d438001e0a9ca4007808005f3a7b3a4801e080013d61d28080483a3bf0001e0806fb5000204802608001d36f0dd88004973f20002608059750221e48058849e6400a208004eb2aace0802416d388002a68b35c007a02467000ba0806553006bfc80dc08093d7000234801a0800b5119ec70805a08041cb0009dc8022080040f022db880020800abd1b565c802208021e50076b080080267200010,
  0xa0da180002c02edc001203d4b0004e6d1294005e0e75280024704e50002008598810002f0804808010f10862a0801208259e100007c80585d161400b602d560006608040b1031fb480cc08114a7002cb4809006c964002e080108709c3c080184457d0006008004070124b080200800101b7151081ceb695dc031208005cb0702d0825e0865f5700020c8012079370003a1882ec0048083323f00009c8006803a6000183e15d0002a033804001808087c7000804800c01edd40014080386500cf94808a082c24b000058801008059e9027318802601d5e40016039b40000608b33690000b4802608146e900135880102c851800545b79a000065c1dd400b475f5f400ea08030850087d8800208004490cc704806c0e8c3c00e808021af010914814c0821a09000f2c83f402f6dc01bc08edf4001808017d50009cc8008,
  0x8065e3010d88802a2a2814011a39cfc0018e69faac0016080025908cb9880380803bff00057880720808f59000aac80120800dfd37b880813c067cf8003808005cfc22c1884f03561a8000c080025700bd608018080dccf000510800810d4a0001c08007570511f8804408016d3007e2080d20805a6701e8a4801e080887b000f40800cb24558000a080017500d05c80128aafb0000c080002f080015b43b40900183b54880036037044000e0694a000300800e59023b408054d457f80010081c1800360581dc032a06faf8001408038410010d0801208009a93ea0c4801c03b31c002008004e1332c9c8010081b33100015c806e08003ad008d8880889cbf28014408021b500b16081465aa6c4028008000972f47bc80f004aea40018080e81b0005f480320859aa90002608018234ad0000a0800449b33c7c8008716344006408003ad04b21c805c08003d1024a24800a,
  0x81ace100020c81620e1e2000de0e958402aa02f6d000d4070f48000608009258ba09c803406c774000c076284008a080025703187880060780540056082430005e08002d701b6b4802a0fff00017008003010095e08010808200008c06da08005a7536dc000441aa4400240800139080023b01fdf500620339e0004603a3d400b0037f9c0048c61b64003408001c9080027701a9c500261238b00526090b9400140800dd3084afc822882b52c000c080019908003ad00c22d006a9b07c000781f20900020080021d0185b0805208000ad03db54809c0800cf7030e34804808004c7066e7c801e08005b3201138808408009350038a0801e0800823002eec80120800977822300803e080102103ce8480ac1c5c6c000614e920000e08000ad2670f4803c0d6f3400044a5cd4006608012bf1dcb08800c080078d0082e0805c03c1880010,
  0xda7dc02200abcb0100000c809601f2000024082b3370008e8802008dae13000068802a0b73ec0006080006508003df036c6940c008021970e6fd88258751838001e73531c003a1cb9480090080014b030be8801408004cd0186d0801e1010a40004725304002a0b1288000c080e2f3000fc0805a0801b25003e4c812e98a43000dc080329f00100880f04c978801260800b931a93c4812693b1000030034da00134056588002403d9700022080179b0029dc8002027ad8004609a16400507feacc00d6080bb910001b081460805fbd0005b4808e7ce708010a3d38a400060b27293000008800a08003a900c09c807e028cf800b619f93c0096820ee000a8080c9af0018b0801e08054410199248072080ecb9000310800a11c1240012bd50b8003c025740004e0802f4b01c1c480200872c410000ac80940858ed100030c802c,
  0x8006a3004f48806408003c70ca0b0805a07fe3c005001ad44030a08032ad005c58803048a8a8010a1e8bdc014e05f71800c208005fb00de7c80523b5d1000089750a0001c1b35280062080395b001a74804264dc60000a0800a3100f2ac802c0801f75000e5c8040185f7c006688bb28005408000590800061055ec1006808061930022f08094080080fa32438803c080006751a5908048239340004e10e56400bc0459bc003c127fac011e0800293028ab8803209afcc00040801d39009f3c807a0803419007d788058223038002403afe0002608009fd00a96c800a080059f015b4080800800b1b02abc0815408050770035e8807a0ae7e40094211bb400f80b41fc000a080004908000971094e9001ea86174003c08056230004148078080724300267c803e319b38002a13895c008a2b9df0003a1d906400720c47280116,
  0x2e1190001e083607f00005480360803d330031f880240802b97008580800e400cb4025801e19c004c31236c0008080026b0075dc809614c020006c5552f800540800151080037101832102880800301602470829208018a71000a480140817fd10019dc8186c6d018006408008e9b635508030080144500cab0801e08c7e7d0000548006056f2800543813600018130f500002070acc00280802683037d64800e089140000408005030a5a38802646ffdc00b208005cb01a86880c20c757b300000480d808082df001fe480a6055c3801160541cc00e40805c75012ebc80347282d4005608000430c4000800408004634b76c8800c080033d0a7a608060080003d2a4c20806e0fa74400520806b9f014b20810208001fd587424820608a65bf0000b0804208032d100f22c80820930421000018801208600a70000cc80081babac008208033ad000a50801e0800a1f35927480080feb6c0036,
  0x85ae8000c0800a9f7e0600801a6ead6c007e08019b5003310810c080167507b588846a04b3740046080079f007d58801a54a4bc00362800b80006080534b000dc4803408022a3002b5c804e08004e1074d48802a08059d102dbf4805a0802f5106e0a08008080240b0108d0800a080175d044004803208000c5011e78802ad229cc003c59c9b4005a080500300a3e8800403405000d208008a5002c1c8008080c047000f1c803acc0b280030080e0d7003ee8801a0719fc00462628a8001e0a635d900000c8068080e7e900011c81b0373ffc019202283801c2424fc40034080041b004d648018194b5c00240802a9d00a464801808000df08002a10e718d003208000e961ba4081b008006bb4849a08322080312100fad48014055bdc00281a6bec00300803775001914800c0802f7d00c534800c045c24000e08053630086688016080045d6e1fcc801202cb38003242dc1c006a,
  0x80008b03a9ec800e506350002e081680d0002f4809c080086903771c800808003e5003acc802265980800440800c25004600800408005b318fac882d86322d800702bfed8000e0c2324000a08010e7016848800c08396230001e0804808009ad08ea70803e7f8be4000ab5b600002c08009f70500d880220801ab10036fc805c27cbec01ea01c0c8013e3761f40224080133702dab480b208002cf01d0d0806e080092503797c80ac32c6ac004a084f391000058801808007db09c6b8800c084075f0000a0803a043b24009208004ff040a6881780801139032988805c18d4600028080038f00c81080fc613f080008081a97b0000b880a001a8f8003e08009eb0b49a480180889b3100002c804c323f1c00080b083c008e080416b0259c8815e080040f11175481fc047574000c06267c008602c48000046fc918000c080245f00b0a0800e2e78840016,
  0x80e8a9002d14801c11121c008ca7b04c00ca2a1ea80036037c7400140802c4100c124800434bb94001a080e7490004b88022155a0c0074695a7400280802291001ecc81aa0821ca100007880800812c1d0004788066080136722d7c4805408151db00102480f0080085f0d82cc80d6082a991000378802485dcd0001e0804aed00033c803c03038400120330a8003804af48009008003f500c8f8809c142630011a08d43c01de0800c0b166320808cb4cec8000a081330f0003b4800c02ff94011c08184670015c4805a3d53d002b808043070035c0800c081bc5f0005088052080222b0ee044809c47f34c002a0809a0f0001f8801e04a0640048be5e340024080009d0ccb6480480800083027654806608c8c8000604e80400480800c890f9b34801401b61400b408068e1001a7480ac08060e9002b44800808005db00691c801c06ccb40018,
  0x15ea1800060641ac0006125550000808006b9074200801e4c547c001c1d33dc008c080007f32542480540802f0b0007cc803c03df4c002e0804bdd0016f8803025cba80038b6667801e6080132d05a8d480ea0803f0b009ec8801c96741000d2080236b0018fc803c04f3740012080078d039210804e2d4e3c02400b021400740810ec10004c4821408328d500015c80ba02ff1000ae0800b9301c7048002cc8e7000240465c80066080585b001f6c80160a6dd0002608033ad01e22480060802f4d0136b8804cb59f20000e07ddc4009a0801639146af08048200000d171300829c0801c8d0de1888070080493700d2d880a4181520001e080006b08000d309e6550046028a58001a47b57c006408007e1149c9480380efb3c003608003d71b2900802e0ce3c4030e08010510104f880fa08000df08001f7048e650198080307100189c80020800eb70018e08012,
  0x342b6c00060800277007148805e164094000e0555e000ba080e97b000394804235c2a8006408014b719e06080720840c0f0000cc800e07b8600022080043fcc68dc80846115740072067530001a0802a830101a4809608093a70001d080a608045a300a104818e08294d90004e8800c0802263064c30801808bef2b000020809605e8ec02b60801aff00a3688272896d640040080230900075c800e08005510ed1a880645c64c0001a074a34006a080481d0003188092065eb4000a08028bd00348080bc61319800220a527c005a08005db0065d080f0080b639000270804e1a690400260254d8000602a994002e02742000120805917006ad4805c08013270c5b3480dc080007f03fad480f00800be91319c481ce08000ef01827080020807baf005cb48024022ccc00720800083025ae080b412cfe801203efba802e2a614f400be08032cb001ab88048,
  0x4203c00360807ef10012d8805608002f900a18c800a023c28001e0f9e64000e027170009c0217b800c46f897000e0080010d00e930847a0a0fb40118082292100021c800e695bf000220a2e36500000c801494abf4002a0801cc914cb708030153770013c71fce800380803d3f000488802a080115f0ce5fc8064423c3c0002080042755932880060bd394001c085ef1b0000cc80181e408c00560803a670173f8808ebceecc000c0807f87000804801e4509a800302f0aa8007258800c005a0800923d4e20081141be388000808005991ab0b8811a0804ce70028dc800c08eefe500005c801e5c48c000600b0780039c0c7aa8002e0585e4003c6beb0c005a0805da9004a40815824cf10000a028a04004201a44800486570480066100001f5cf9c4813204b6d8001408001cf04e7d08006,
  0xf2fd00050080016f56d0108036114d94010010000533a23fc8032080047f642bc081080f641000d80808dd30002808370662e2000440a0db39000008818c080e2d3002b00801208015490287fc813c04cd7c001a80d530004e080368f002e9c804c08244150002ac802a05548800200c3a58002e0800a3d00be74800606f600000e2e367c000408009fd00bf64802408002b3017b44802a0801c3d003fc0800e096473b00002c821a0800a1f1161f080aa08224330000a4809c070fcc007c084cee5000414809c0b9454005a080580000c08000654ebad8800208018df00a15c806683208801ae080071f01ba8c8252081ac8014c5800002bd8d0ac06c03b6d80040175968008a320c94000813d3cc006608000e9014d98801e0801bbf00fab4802a0803bcb002fd88028168a68003808058d501a2788226080893900333c80420fcc78000e1543b400c4,
  0x80128f0153e08016080187d03f264802a0800c9d00162080080812dbb001c70809a01992c0122267da80018082bb4d00006881540801163029d0080060801d87001d1c801e080658f020298806004c068002a0814057000d44805008010930015148028291a8c000208002330ec4b08054619628002208002e700cd5c80380be3b330000048016730b18003c08237890000f080b619db9400340327cc002c0800c8300182c80646df10400240800b7b04a5bc806808557c00b812ae54001426685400c612d18000fc6debf8003a0fcc2400f207699003de05a05c00e4080963b00148c800a080025f02e8d8800ca5c7800030080007f049b6080443f6418022c0821b810000c0801204488c003c01ac94000c0829aad0000cc80260802c570036408082080064d004ddc8002080065502846880220800e3b003894804a0837657000160800a088fd9700009c804e,
  0x80151f00850c800a2f3c5800780a66f800c01b14b8007a084ff430000d480603b3e7c00ee0800df3020718806e080425b0008b480fc2761f402e632e0f803000801543017c2880200807781001e688010457d28001e0a1454000e08017b9144af08052080ef4d001434804a8a1f28005e03a2fc0012563ad8003075d63800680804b650022b880160862e37000084808008009a300cfec80a808089fb007d3c8028062a84005c04591400160805b01007578801e0809b510008048036080001708000fb25ca710054080484702e4e880741d28800006081177d00133c803c08112370001dc8096088fb810000d0803009d2a6900001080c018fa900028080b59900996080380819f5100019080400801ab118b01080560800071080025f03bca502e2084bef9000040806008003ad06a88083241fe478002e18ae3c000603a890003c08001a52489e8806213e224004608080ad0018188014,
  0x3dbf80016047c64002008007611e7114805a080552b0244d8806a066d8c0030081363f000534802408007ed061a348006068b5000180802527003540803c08000ad03670880c808302b30000888102080299b00674c80ee0570a8004408003fb005ef0801e09cf4c000a82dd000038264910008208003f1c46c8c818c1cb8940180080abdd00c2ac819a020a40002808190330001508042080008b08004a902e46500a80a5f9c000e4800002bec642c02e18bdcc000608165790003a88060457d880080d0b63802f40801d69006370804c0800e17003d6880208222a8000c16f100003c0805125004078804e08037750007648030854ef4003a080149905b5d880327e0b0c002e0a16b800da085836f00004480a66b2ea80078080c86b000678800c019b9000020dd35c0030048ea40054055abc0094086bf450001bc804e080102526fe808032,
  0x8016550e8200802a08000c508002f901dbed003c081a1400260803be300687880be271614002a0805a5b0072788008080170f001b3880100a5a9800060afc2c007e081acdd0001e080b41ed908027e09fb74011208004a90c86e8807820b518000c08055f30009f080320a1564006a0800c07008d18800274ab84000a080011508002830453010032119e6c0046142b9000b008006b903d010802a9e76a4008e0809743001140800c0802d49001ae88092358edc0384082f3650001cc80220809b8d0020b880180800727053c8880360379a4001434f3ac005808010a5001374802a080230b001050802408010f30150a880200800f4300f578801808204fb0002d88324080708d0040f0804c0803e2f001488802408001d34d391080440800eb7002e48818a08014b7083214803c08053b900077480020b096800120800e75013bac8010081222700041480361717080050080aefd00c3e881fe0c99469000004808a,
  0x800e8f398690804e080035925609c8084571e9400460800a21041460800801ead0003c080c99d00065881c260dd740096081fe530001588178023bf80026056adc010664a2e0003212b4bc00240800a7b00c5e48360080025101459c80460803b11000dc88056232364000408019b50009fc803626d168003608041b7004d7c80260805f63004150805808000290df8608048459390006c183f78003608054a9034a7c80ba02df180066080588d00a10480bc080079f7138cc80ba05d8600094080006b1909f880241eae3001da1d1aec0120114504002008039fb025a54803a080098900e3588032080ded100319c80a836d7fc00a008001e7080047f00c26500f005e14c006e082351f000db880480801fa508b3588018062038005a63f4e40028080142123c22c800e10013800840800071080008b022ab100ae02198c01e608efbb5000028811a0800e7d014b4c800a,
  0x8043f901d394805008019970109dc803a080aa59005b80802403d2a8000808002872c5e28801e084ff870000448016956c400038080020b083db0803a080162500e64c809c080013d07bd8c83c6080023b246378809629a57c01f40800c770059ec803c0816bdf0015a4802a087db1f0000e880a2081736f0004ac808a0e79e0001005cf40001a0800f670030dc801e08017e90844d0805e080ac93005844800e08523a3000038801280294c0022083b8750000908018084c5610000608018080009d9666f08114045cd8007408000f108002390fade100100f25800008080cfef0017f080060baa84001813e7ac001e08657e9000148806637625c001c0801c4b0008c4852208085ff004350810207eaa40246084cdff00012080b40623e8003252126c001c080042703ddc4800208328c1000088801e080146b000e8c80580257c4001ec26eb00008032420000a0800b8d00501c802c2972bc0012,
  0x806737000b28801ad3441c00220800be10139508026080006508002f5071fd500902fe534003a09b0d000d2080176304ebdc80620801087365ee88328425d480066a57d64014008009d90143fc828c0804a570077ac800601ea0800860802c09020bb4801e082c195000c40802e0a0b9c005c3428bc001231f5b800be0800581002bec80240d02540044080f4a9000184801e086480003a081aeab00012c8008080134500d52c802e0856b0f00006081ac080286700e138800c01f73000100802f05032eb0803c039be8006c0800c6d0072c0800201df9c0066070450007e0804ea10033d48024037c8400c471ebfc051c0801a23000abc80d8080386500b5ec8030521acc008c78575c0060080358f0009bc800608173c90000f880400800095080013701f219000e2e97740042853f48001e08001a3090f1c802a0803e81000b18806401d88000bc8ba39801ba,
  0x8922c006658cec0003208095ad00146c80300821fa1000224807602e1d0020a0807a9b005304803e04190000043c7a280014b67df0004808001a5080064900b54100220804451001e9c804e08000e3033960802a04f7640036dae0e000183c423000480800779042c6080140f540800042b05f0005c08a242b00002880180d862800e47109000024081387d002c4880220800ec3017d24806c02880c004405338c006008001bb09de1c8058080235903d41c813e47d3a80032054b3c017a12bf3005f4056eb8000c080008b8224f0809c04b11800122a48a4002e0d01e80008aea2e8004c08b4d00096080652f000aec80060800035080017f143089003c08a58d50000c0801e080bf8d00018c803007dcdc0012168f00005408037df05323880300802ce1047598800808008a53cb518803408005cf07d880800608002e300750c8036,
  0x747a8001a084c02d0000c4805a0800ec3004a8081e008172490007c080060913bf3000014801c0a96f4d00000c804808074b7003b4c801e024090000858a36000363cbe84004c0c462c00482547fc00302c6b4400540802e57000c3c800c083d4bf0000cc802402c484005c0ac394005a0ae338035803c798000c08002ab02fa30802c0801885098f48805e0815061000a5c80720557b8007a7182a4002e08009e30026e8808608001cd0fdbdc81fe37156000460aa37c001e08004a337210880ba146e8c0002101020003a08033070029048012294c180002039db4000c0a473400be7e9810000608015cd001adc801a0c5a70005807e3c000120221dc00200801b9d00293c81b608057890005f0800c0801dd701301882940a5f07300001081de080092b6dab8c808a0803c0d0034e080500800e4b4e0f40807c080173315db18801e,
  0x415800116044fd400b401ab94004e27dc300022081b5c300084c80561c916000280808405000510803608059e90002f480060804c210235f880201927d8003a0800a9704faac800608008e1007cc8801a0803d4300222480168ae7780048092d2a10000188170192b0805f801fd88000e080a44d00cd1c8030668fec001008004cd172a948024b594dc00120808a350125108042083061d0004d48042081216d00022880900806a3d021678802a02d834001408092c300044c805819679400c8024274000c080003b0db8e4801cb32fbc00020800bcb0087c8803405d21000080420e0009008006830683c0801208045a3010ffc80c00a537c055808011a502f9ec801008001670eb854805a0815677000288800608006a3acf5fc801e08966eb00009080cc02e278008408005db003ed0800e08016bd2c4a4c802e387138002c0a6520005408001cd012c888028,
  0x3b59c00480807a57007034806a0802eb709072080b617f26404120367b00002080021d195254801808002f9080037100774500060e419000280800e3b1e00c0807201c8e40032084c8d9000068804608007ed3dcd64801e0c8f70002a08000970800101045895005a20000114bcaf880b608007cf00954482e01c98e400380801a7d002014803a080075707fd88803e541d14008a85e45800168e242c00c6080010108002ef0370b1001230b2a40032a035e80172272ff400d20800425008ac081940800de7001d68806064f438001808006d915a2c8800a080280d04026c8074083d4b10000dc802a080080f01b098809c0258e00028080565d02241080020800e750b0dc480525ea77800c608004cf0b034c825a080763d000e188058080031d00769880321ebe640012bb66f000906ed41000640801ec1003fd880260802abb02b5d480526815b80038080d7b10002d8803c080625f00313080b8,
  0x80020b06cb80818422d02801ce08034f1000fcc801e03f1200008084bb470000b0807612ca14000c03c93c0038080dac01000800599039e4c8012080440b014568801429777000060d2664005421868400c0336c8c00b808058bd000ad483c6081b64f0002a0804408004c10085b88076080094f001b6c801e01e2d0004408000530e2d78801e08002f500596c802401abc40022083e33500012080840800fd90349688014080110b00dd90800c08077f300710880603baf08004225f00c0120082930f00013c811a0800859104060814e0836b1b00050480360800515171a988008097769b00002880ac0801e2b05bf5080382c74400060049a000004080905300850880b043560800580807525004f6880b408002230763808038076f30029e08e65cf000024807a180560000a08006075709cc803c080bc230005dc800809880c00520ca620002a02151c0044,
  0x802f8301e2dc802c8da69c002a09d8a9b00001080f4083edc10001c8842808a01bf0000988030080f3af00174880041dc910003c449fb80006080013d010464800e079150000408640d500013880149e7ec0006401bee8000e080025101b3a4800c033cec002410bcec0004080bfd50032f4801e0801b7f001b78800854f098005802e158009e081dc510007fc82a4080dd530076448036080035504e468800c0802a65002df080360815607002f4c803202b5a0012c080c173004a0880120802e5b0026a4803c0b042c000c02d8e4001c082decb00075c80060d54b000c008079390039308032151634009a08000a3037bd880ec080086905cc608048223c70001c5881080020b4b228001c0ddd60003001e9c00032080819d00857c801885ba0c00a6036ea000e008052450004a080a613919401381bc81c01560800d0307c4b8805c,
  0x8315910000dc80281ceb340084080030103a404801a177ad0008e0d96d400081407140016080521500dea8802a17232c00088302ac00e80800eb9002034805c1c53ac00540248d40018050a1c018c080046303b96c80a60813cc900027080120800dbd08171482580800de5016014803e08012af12d060803002d4c00082c287f404ce0800b5710bea080620811d31000a6480300807b37002e6c80160db6f000120800ae700144c800e080328d0022f080160805c0f00042c804408004a900425c80240800cb3065d8c80060f9fb8003008010f1002f68805208000c730b70c80060800c0b06ee3880d20800101c8661c8026080153d02fc9880b48d60a0004c07fb18004402d5800030089c6000e8080fb93001530804e35be0c00020800f172e88b0800c0242c800220823f6f0001ec802c0d7f74008411d59c00a001d79c022a080016f0177e08082,
  0x8de1a3000054801805ed7c000e08011a7031dc080064261f400820935445000030826c0444c8039c0801b37087b2080ee080050b47d18c80ae08000fb0a9c0880a40801feb01bfe080900802a13000d008088876ab0005a0b8a04001a92b778000a04c1dc00120800f67001f5080240520380014444860001e024224007e0800b5101ca18804208000c501b094801217c480005e1e29c400060c6bb80006080060d056d84807e08111970002d08054080b8390004f8803c04c2f0026c03672801660b06dc015003128401e6190380006c080018502281880083057c8002a0800eb704601c80060a29ae100000880187acb18006005ae78005208000df08000ef18fd45020c08021410044548010ad3f7c008c16e284001808164e90003dc806a08008cb025e90801e682cd4002c0801b3b002cbc800608e86330000508028086a600032,
  0x80022d03f390801e08004490800869003625000e0805cc90006c880120804a1d0317e4804608003d7261d38804e081c94f000a8c80546bc58c00623aab400006a1f56c001e080045508004c700473901380804a5d000758800a24543c006c08006a399d74c803c32a174000e08006f72d0f38802a01f45c00044b4df4002a0541c8001208009a9005f7c804a04dae000d0bb9e00001e195e4c01860816465000168806e061a6c04e00804133001d448090080065b0a3c94812c08001f308002f900bd7d001e08004b10045c880280800b3f06c4388066080015d08005d501ee65005628df2000523250440050080895700257c80100802717007bb4803e0ccec000d003696000060804f910005ac8006028de8009e080044900400480160800a9f00276080fc08030fd0011b88006911514002ada8f6800a80800a8b66f94880060803a130006b4800608041ef02a12080300801ddb006a80807e0756cc003c,
  0x8079ab00971481520217580078080ad53000ea880280eede80002082a90b000364801c08001f301ee7c80440803feb00134c802205ad500026034004000a081a4b30010508038b5b500004c203ad800c8082869d0001d88022080760f00552c80200800a630035848046080184d0290b8804a02b8ec0036046648040808001f74923e8807008040b70013088042080026b116e8c802a080224f017700801208000b501491c805003527c002a59166801a8787098002c081d857000ec0803448988800da080127905219c816c08005652b422c8020022d9c0024021f3401c224b6c00022129f840024080062f0553d4804a01b9a0002e17efbc000e080025961c2f8803acd03a400a808005030523148044c8a6c400888bd40c0012b7526800140800a8104400081c8080321d06541085ac8a504800400800df3001188801e08586430001448006,
  0x8009a901d6a080440800a1f1af7f880340800239080025f008bb1004e08238690000cc803e3086a8002ab1e984006c08008530cdfb4809a080043f080052900d579000608023f90598bc80c6080512300cf60803e5758dc000c08927bf000074800a0800065084c4880c003d4880072080024106252c816a0556400246080061102b8bc853208000d30a3e9080024e79840022080360501dd78803cc98430000e0800d03001e1c8016048d08005a0cc504000e4267a8001601e4ec00263f670000065bac3c000408002a516104c80360809a75000a8080143b423800a20801ad50d3864802e080032b06f018800e04763c004c08001f70aa49c8050080f115000d84800a0800dd509cf9080542aed78004e08005171c667480c6080004f08001eb03f481003e106a0c02c808005bf1b4f74808a0364e000d4605ea80216080041904d974800a082e18000c732120001e08006d30022748234,
  0x67ab640052ac1c700008047840003c46e2c800160801273057c3c800802dbbc00280876f8b000084801e080060d002880805024f56000340306a80014080037701e3b080280802d4d0b2800801a08c4a5f0000648004082efaf0006248050ab9d1c003002120c004602e8a803cc08020650349208012083d5d300005480960800a750d4d90800208004b105aa9c803694ae60004808000e301441082b6080155f00105c80ea0800cb30023d0807e08091c90008c4800e08055670012b8800a080926b00036c800601dc2800260870c990001dc800608c559f00008080780801d1b005630805404c9a8001e70528400420800d4f03b88880040837f67000060807808000b502c9d08020080281f07adb080880801e3d003a2080661773b400bc08036cd00b23480365710d00148020820005610842404987722bc01487cb7ec0032080763f0042d080520800d69017f4c8006,
  0x235a100048080680300276082d8080007107c39080c00800dab25805080341b50b80032227c6c000a055a70000608461830000e4802c063d9c003014ad0c003a6286c8003606326400c00801a8900312c827e0816b000a8080eab300046080a808000c1080025f038cb100700800067046230800c08077b9001ff880249dd9d00096061d0400360800241019f68801e0801c4b0ae5f48038080089b00a15c802e08022a3103050800662e1ac003e64ab4800520999cab00000c802601ac78004614bb84003c170e7400ba2c58c0005a0925edb00000c80060c108000380801445245ef0801c0be9680002080268101075c80ac0800f1727726c82461abb9000320800ed501874c800408002690e2b3c802403ac74008021152c007e65864003e4031348002e6ed624006e0809ca3001540803608003f1039b3c802212b850000e,
  0x44184001238f8b00020084391b00031080c008012790a093080e20800ac003e023f90002808003a10255c0801e0800125020124801a08fe2c3000010800c08000a708000e38886c901b6b2a144011a8f798802dc08007cd002aa080061f7684000c0800683023a648012080201d0019d880520803235011d3c800c08032c90041f4800608005db9f52b08018080040f0800527009d21001e0f1c8c0042082a1850007e080720800191080d84801e081b0d70002408114069498023c02f120010c08067ab0005e88006080191b061dac80120803653000d688014080d655000110805803a980003c17cc58005a080063d9328448062080017f00af90805e03a4ac00380804e0501a4ec80108914a4011c08032cf00098c8016081a0230001e080448758580018034778033602dd7c00f608034910019f080a00276f0014a1b3a1400020941c8001c08001cd3ad040808646700c0022,
  0x8c21cb00002081d20802a6b00183c812637fa7001e0080063d033e108018080017b07c8008044080353b0089a88036080064912d04c8012080669b01c418800c14dc70003609e03c001e07a2e800461f341c004203a87800548b3e3000540800a390022c880f081040801be2b3454007c186804001e08107690007388012080028300936c8014061a44009003d30401180800029080016723febd001a080ab0d002c38810c0758d0033e08001bb00a904812410ad24007a1d51d8003c1cb6200058080017f063c90800c1bf8b8003e0801e4f000b84808299fc4801ee1aa7640022071838000856d178000a0801ab1004d1c800208002e7080094d0054d1004e2f7b1400160ad4d80006080076d01a0348086027af0000608009fd0834d480540e060c001c08009ad002724803c08015c11793dc802008001b13e11f480760800af10f18608336,
  0x803ba703b94c8024080f121001bb480088084ec00280aa6340048080a6b500051c800e0801741007ab080780802fab054b6080b8093aad700003080380879709000040800c15cf9800040e31600038048670007647316c00a2080020b0800241050281024c080046301f27880060801f67008184801403b3fc0004b55924005cb50e64005a0800cb333a040800c7623580034080000b080038b42ffc100e608f38c0028080050900caec808603f41802f408008f9001a5081324a12bc016c080279d01167c80501a1e84001c0abf6c002608046010167b08034197628001408033410025c0826a081027100033480364bb780009608000c70428fc8036b8ddb800280af5a800240844c93000270804e830bec00301c79c4004e0802c9f000678801a0802a8902bf9480400800a1f006c6c800c080065300c8dc800c36ec7c004203c930007408046df0077a88144,
  0x80000b1a5e008104023de800580800dd5053a1880987412d800220a7d65d00000c8038081439500026c80a00803fad01a00480680800fd121e3fc806c1ba15400ba087fcc70000f882bc053670001e0800b5da0515c80480814329003714803e01ffe800ca289a94000e8f7e4800280800a7504e85880cc19db5000a806afe0011007a3c00372035b0400240800409005474801c08012712a570c803c08013ed011004801803a59c00203d984400300800a61007964801c08049e7000a8c80deb5a760003e277754000a080042d0e46f080e09b6cb0000a080b56f00087c80500838eb500005c809a08087590012a8816a1a8c4c000a080029308002c5031c8100a40cd6d8002ac244e4013608006830218b8801e08006410097a480e407a16c0066081165f000348806e080006d07baac80a21e7f8800163f8ebc03600855a1b00026481dc08000f11e17ec8040,
  0x8004434c536c80b4080064d6cdbcc801493b4dc00102da26c0048080129701a49c802a083aed300033080ae0844afb000144801a30c740004e878cd4016608000b30febc880d40800133080034700f11101c008008511dd030818007839003e6080033700821c800a1083f0000689b91400201ec2ec001208020ff139ee08006250cb40024081961f00076c800c0800a9f013c84803a0800025080008b196681002a01d6c4001208001bb0612d8800e33fab4004608628510001208054034ba8004a0801e71106624804c0c255c00140802fdd004e1c800c13496c001c0800cb94bf9e48018047dcc01680bdf3c02000c2ec4700000481b6080010d0a54e8809c06091000640914b8002a08000e9016044811aacc020003eb5be9c003603ac48001801f6d8003451d7a0005001fc00001c0845d5b000198800c0801ec516aeb08024060f1800b4,
  0x939f1400120440480070211638006699e15400fe0da53002440800bdd001e4880e60800c4101c43c8036080012503673080640253680044080023b0800493020081000419d238001808033c10320e8801a039f2c001c0a5a44008c4ea3e4002a081eba7000a10800a6d6e0c0074080018d08001eb00ad5d010e080060d0094e880484c89c802dc08058df001190801c4e49c8008c045340001c24c9a80012b4600c00420805ae5008fa0803c08000b328acb880ec634750007608009e3002de48050080160f0077fc83700869f4000e0554a8007608001b701df4c800c54399c002008005b3004f04803608002ef00adf880702c3c880078081c001000618813a08025810061dc80cc08038e10005bc81c80801df50051ac8112080013d50149880200803cdf002378802808004bd012e58800208095cf00400c8042083bb7b00007080181fc180001e0be6fc0070,
  0x8009d900e3d0800e3d0a24000408010690016a4801e080036d009d5080200802405019a5080221460ac001208000b50ec5c8804e0c6ffc002a08004554d79788020089df2d00003881a248d59c004808000e9249e348026040d3800160805dfd003b1c806008019fd003174813e08026c30505b0805c080d9910013d8805e097863900000c801a3111b80012081c4b30000ec80640801145418c4480380811f0500020c80cc08005f300254c8042080055d03461080b20324fc00329388b8011e2007cc023008a02290000a480ac08050030033548020080950900104c81aa0806989012740806608d61c001c1da594004880bca4017a0d55b8000c08001df09e160803c080006748feb880a8080003b085428816208004bd007164801a081e185001a20805417447800280801f7b09e9b8807440720000f02678e0009a0800ad9001d94801207d898005002a058005a57b78c000c,
  0x8000c108002d70352e5000c086a18300002c800608051f5002120812a08007c300cc6c802c0ad4f400e4080080f025954806c09c44c002a080007f10000c701d38100281ee3d00020080010f02e6908060095bb6700001080de08031ff000dac802a08014cb0093e0802e083413b0002dc80060670f8000608002095f625c804e1e84f0011c0802605021358800c24d7c003ee0808f4500837c8062023c60000a08037a900278481080800b65001b84806e080133700706080ac08023a700556881400aa10490000088046052e3c001a0809af30011f88078080108500d1d8803a080b6db000204804a080357d000710801c080d433002b98801e08025cd048c24800c0801e25068a54804212ca8000d20806c5f00afbc8006554cd0008048c4d000820800ac100d56c80740e68e400480dbb3c009603a59801c2080024b0373348066a0262800d008008e103c9d88194032ab0033c08c408002a08029470022b4806a,
  0x1acadc007e0586c000121f270c0016422cd0003c066e88006808005511c1e5880dc082d919000450801a08000590845d480180197cc005a841648001e0800e170030f480600bc2645000004801201b7a8001c080a52b000780800e086805d000034806c05d1e400b4080813b000d3c8106080041b05eba881d608000df080010720ff9d00dc0816a89000f6c80920801e4f001630804e0802089001ebc803408019b1000a14804a043ef8003002c758001c727fe0004a7eade400540698140016080008b1c35188198080134f0016988006083ee6700006c801a65993800400804c730029e880560839f1300026c804e080033b08b3c0800408052db01a268806c080064904aa60808c04bcf8012408013ed01f980832a03ed2400781a637c00620fcd780048080430700216880060e0a940046080015d031c50801402d3f8001e145e5c0036086c80001e,
  0x8033d30006288018081c8d9000a1880040802c0f01b96080b6081d36b00011c80a872f20c000c080103d0a3eac80be0569700170021950022e08004cf2fef5481ce429458043826a928001008001cd080022d08f47900186ade68006c0800f670014a0801e039e04002c0800851003934803c07594c001e080b4f70005a8800a08017e105e98c803c7da264000608e440000802a3b0002a09202d5000014800a0818bcb000438800c081f943000150800665445c002470b11400ae98e200002a0800029080026b0808a500260806bef0013a0807c26467800420810a3300392480d408060f5004664801c10f9740006be8be80068ced36800645200e0007208885cd0000fc801e0800ce500b3408020083006500010080ba182824002a6ca078002e1b50ac003625899004b60520d400d8204bac00e40df614012005b98c0008,
  0x80026514d408811608069d300b24c847a086a877000158803c13c340004c10000ad01a478805a08000c508c67c80e6a2abe800182d47c80064080075500897080129a4bd40006915600001e083f6130000548014071074002208002592321b8801ac1e13c00060803f790006388090026848003c082cedf00008080480803215000910802a048c8c0028080089b00cb048096080033d008d6080440801b7f004f8880640badb0028803e4c000180800859a81a7086b428e528003e20eb44003c25ec5c0016129d680002080064d1064b4800408bfe2b00002480140804fdb0266e4800c080100f0105f4802a8afb780034525f00000e0805fcf017b94800408055270006e4800c08043e70041048056080175d11cb7880180801ec10008d8807608059570010ec801e08000a3134f4080800800d8d00b540800c08018df0065a880060fb354001e08022f701186080160803707075bac800e,
  0x116198000661589c002a0220880028080062bd75668806e0438dc009021e0a40012019c18004275446c00040809ca300018c803c01cefc00420800b3f04eb70804a0804e8500032c800608011ef0074b0809a081ac290001448024080002b0ca59c801a0801709007b80801c0800617522f78803c043110000c03ab18001e08008718382248032080c91f00014880d208726470000348012080206900deb0812c0a08ec1000008822c0800209169ce080200801517129da0801c080a98b0008b880240803037025e6080442a11a8003a08125210004ec840e232ed802161f794c001a0806fe90131688024080394d073120801e05596c00283bd05400560801837002288803008017f303254880420804a5700151c800a08003d134f650802608002ab024f4480060804273008798801608028d5063b64800886bf0400100ccd74000e08003dfb220e08064081688900010880500bc0780070,
  0x35a9400126d11f80088108dc800380803fe90004e8803a08003b903204c84e00840d630002948044089a90300001c80180800edb0bedec803071fdf4000a079f68019e08011d701922483080809f8f00e36c8082080aed1000168802008036ad0066b8801204d6d400122a6c100046044c34000c080309507b624800e0329f00010094e3000442d37d80024429c200004389a48002c081538b00010080060807ba900070480180805d5500047c802e081ad31000d088014096940006a080010f11f394801e8e8ab0000e640174006601a608001c080493702b71080c849ad8000540800305505be8801209c784006c080006b05057c8006080fd1900025080180800047037c60806ab10894012008002c505a15c8192030d980042080bd5f006144801462965c000c019edc010208065b90071208172708c6c033e0800eb100cbc0800c,
  0xe161800980801bd10af5f8802408037a3008e90800c080d1e3001a18800a08008f52836ec808036a9f400340ea204009e08116f30004408024486898004206034c00280800bcb785a3c80187802040036074538000e1c73440024080319100424c802406b43400181ef184004618fea00038097173700001080182eaf80004208040df0039ec802424994c0336203008032a0bdc8c02b811f67400060a6bf73000008801caf68c00024080025f040068804a08005c900d864802a08fae5f000010804c0803a87000ac880540804787000ab080060800e5700765c803c080599900030c804e0802c870a3290801e109a040066032118000e081701500059c801c06feac001208073ab00285080540805a95001cc8807208003557c89e4802c036f4400a008000e315bdcc805c08003ad0095148028080b1dd00200480721810e000140bf6380006,
  0x616cc00460832b93000408807202b884005408001a500a67480aa0325a8000a08010b10023ac820608033ad01592884540802b4b02aed082de02854c001608015830c26e8806e37ad7c0010037dac0002081692b002488801208093a700157c80300801445003284802409c79c0022080202d001f08800608009f55b39bc80120803c430035b8800c080005308000b304b271002608041bf008e4c80463052f8004420143000121e6764001608002c5075e40801e08025970986ac8012080bc030004208054191ad8003232c36c00b20c6930003208013872b21f4807229c1b800dcd15b9001020a42ec002a0813adb001b18803608005c9852024806608037c90100e0808437825805a6080006d090c84809c052f8c0044080d17100641c800a45e4d800202c2f88002483c4d0003008001b708001cf00ac91002408177b50001d8801208003b31b389c808a04b3700064,
  0x81a85700013c80a6080033b00a9088024086790001408001c1016aa8801808001bb073ec880824506fc005408009ad019194801a080074b0f60f8801008000e301411880721212fc001236b490005c08039af000518801e67201c0058054324003008007cd02529c807808019310601bc8002080016101ef58801008018a7048f78803c08000e908001af014e81002a08007bb4968e4800c080032b08005d500bd0d0074080771d00b96c830c087c54f0000bc836c08001c100b4ac80ee08001fd2848e0801e0f0c5400120809881004b00803c0803029046398802a049b540012cf99f0001e080c181000384802a094080008a8a0bc400082096b4002834467c001a100003b05ebb88036080011b0b69448024105d6c00044180ec00140801b91001afc802aa45f6000400803d0d0011a0805608090fd005dd4803a210f000038074830001c07c278003003abd8003c0811de5001680800e,
  0x807e910072d8800c2073c000c64b3804013a0805921000740812002060000282923b000125984f4002a08196f30021a88012083a4c50006cc802a08019810093c0804e081949f00189c8080422654000a0802755089a908072769d0400120845f7d00016880140f5960007608006df00213c810a03e420049808008592b41708066082f28b000734803008051a1000514800408114f50004d4802608016a925d8f080520497c400720fefb8001e080300d0012b4800e495e5000300800053048850805256da5c002a080d7bd00064880780804dcf000a68801a02240c000a080006b08003710783c1000c080007103e29880ce03a70c001020bcd40060080356f0043448044b70cac019008177dd0000e480a227e3400066093f1dd000024801e08017770f4a58803208005951ab2bc81ec13cdbc043e0826eab00028080900807e050009a0807608391c00060800be94715b88032,
  0x8003fd090cf4804613f38004868845bc0146083b08100023880280801d871807f88006032eec006808064f100b584801008022db000744802c12c1dc00061048e8002a0800101011aac803092edfc002830bed4002003ac0c004c0a26d8300000c811041b39c00229c1ed800301bbb680080080068505edf880700e8d58016a68643400360800b233061d881bc0800407050c0083de60baec00a808012fd004d4480580c4c8c0066080098f005f28803e401d4c000a080094f053bc88042080ac7f00354c800c085d7c00180514ec01160807bb300dc90800a026154001e0811d31003f608008081e4eb0007308058645060000208001b701df7480d608006550041d0804e0947f40030080059999d98c806e0352780028080337f02221880aa0809c2300026c80280826b37000654802606b7f800528d228c00c00802a5500bba4804e,
  0x808fb7001dac8024080267b0063248002057ec000940800a5768698880680a7348004e034e14004232aa4800822a018c0038acf0f400401432ec0038d964840012080394100ca608064198dc8006231c4b4004e0bc3f8000678e2fc00582c4edc00142cfe1c002e0766f8000e0837f5d00046c804e080cd25004600802208001cd15fbdc8114080affd0041dc802a1851c0001a0809025011624804808007270f1144800c0e7a9c010c10730400203573a400660803ee105c3c083301ae1e001240caba8008c160880000c085e69f0000988042080028715b24c801608001af00cd68802a08003c7034a4c80440344740198080011506109480d07760ac002499ce1c004e178a58000c080279b08edd08014080033d006ad8802205183400503dfafc00160899b800840c38d00062,
  0x8028bb016854800c06a8240036c70c80003c1c639800546fa620004808016070af05080a8490380000c07aaa8006e135664008208053ef033a6880360800b8d00ee4480247372ec0008231a1c0034060cfc00120818e21001bd88042161e140032472690006a51048c008c0821a2b000154810622a298007a08011690079e482f80800ce50438848452060ef0001e0800b5d04cff4803a0520e00002080005304310c800a3fc708002a0c0c540012080011b5343f080200803b21001f708006085184001e516b38001008016152071f88032080565f006b84806c080004908002090b49bd00301f1bfc014a70bd18001605798400020800df34832488028080078b034e4880240467d00008031de000180790f0000a0a0d92300000c81fe595c20001e02019c01dc1eb81c03b808002b33fda7c8018,
  0x8023d50347a080060800e35003b34805c08004c700355c805a111c2800e80800abd5bef488066432444006c08071db0025748008080380505c0bc805a08031c30230f080de0801bbf000a1c801608008c300f1f8806008004d50117d8803030136800560826add0000ac80880801517003624800e080080511bcd0801c08008ef10cf0880381b09080700080280d027fd88002085b79b00002c8034080015b012f9c80068d36f00030080023b1bbfd0802a08007093071f48030200a8400020806bbd0008988028080139d071b388044080007f08002a1023e0100543f8ed800880809b510002b88072080015103a1dc8032080006b08001190d6701000608300370003ec80520816739000c3080c6080008b11bfec803e080006508000a3042e79003608016eb19d30c80e40829f17000b84800a25560002720800cb543a9248462021b3800220198cc00089c500c002a0800b57007150800608158690000dc805a7b2b90003a0800a39005ed4803808d8edd00001c8004,
  0x80529d0086708006080018508001d3009c5500860371f80004080078d04b33080ba0803ed700ecdc80ae0801183000ea0801a08a91d100003480220341b8000c100001108000536d209140020800371c9b6bc80342595b4000801cf7c001c0821e930000b4808c0d6664002243b540001416ca6800420801cb5000c94800a080009d08001e705e381007a080044302f4ec81b608002dd004e2081e008000890d84a082100800fb50037c0808483a0680388080db85001b788006080003d08000e305e435002a08043eb0010c8806e14c8c4001c18aac400022ed7b00046080edc500462c8048591c0c0006080047f016e18802674e9e40016cf9db0001e08eef0900003c80023b16b00096080a3db000fa48070080006d02205c809208001f705abe0809401eb88000608002871c8d5c802402c31c01700b659c024a4ded70003c0801a6b0790f88026073bdc002450a1b4001e0a044b500000881e4,
  0x257a340012080727f0088b8802208000df08000fb13e48d0038d69afc00186b839c005e084278d0002888002028a3c00360801253000c688010080006508000950309a90068080855100d328806008023f30022d880a24fc99401e004b5bc000c0802c2301a41c801c32c2bc000208025ab028b20805e080acab00432c8014a0ae54001608000c703d3b0803601bc54003c08058b50082ec806c08002a5010efc80425ee9900158080005308001a33879a100100a9c800140685f000108082345f0000b080fc57263800100800955a0ec18806808068d1000b788288a47ad8004208303c00362e994800340bade0001409c718000408251dd00057080180805b4b003cc0802408001c1019b7880180345780066080933b00732c806c6897240030aae61400a40ff13c00d2082b6f9000bf884060800823153fe480c2080013d0263a88096081407500036480460760b00060,
  0x8599000160802467001a7c8012026100009807a53001260804bf7000c8c822e3716d803ea03218c0198b7058c001c080c3110005dc80a808005a7002a2480422ae238000e08030e500275c800a08002cf0d1ce8801a01cdbc00100cd0140012080047f257a908024080055124112880540811c3b00018080201007c0003401b3480042091a33b000024805c083272f00008c803402c6040008056dc4005e08029f3000b288038080038f729e0880180586e8000a0800185080019100f2f5004208004ff043e9080320800653270484826a0c14c8002e0806fcb0105fc8056080141b0232d080340ccb5800f83d8cb804f60800373053e44803009ca0a100000c801a081045d0001588012022bf4005208024af001350804a0804ed70370f4800a08b6e250000188024080cee3003ae080f60801d090766ec8030083820900068480680bb7a21000004804640fcf8005c0ca7000012,
  0x781ec02be082450b000dc880380b04c800b20800989187ee480a2456c30007a0953f4100001c804c08001eb026ed4803208000b302d8008018083066b00017080c00814ec7001610802e081120d00029480c0080534500795c803003e10c002c0800dd30067cc802210003a103c7c8800e08408a100007480421850c8008206906c0200031754002860f48c00127ad660000c08007ed508ea88020080b58700095880066fe4d4005a0845a430000888108021e4802320822af30002ac801a9a56a001cc0800cf70e2248822e4c22c4005004358c002aa1d44800282801b80026083f85d0000c4808408044090021d4802a08017a514ef40803c1345d80024047600009a08062dd00267c800808003471481ec8058080259f000dec804a02c6d8002ed6755c005608000b308003a102b8b10010773a30001e0800755cde9fc800c03a6d4001eda9f400038,
  0x813a690008148046080017504c2608042080018512e01c804e265f8000b008078d300d5a0801e98e9cc00240803a79044aac80640c59f4001e080033d038478800c0800709065e8080da08011ef3ce63c80dc07f1ac01e00d893c00140803cc705170c80543cec14002e080076d461a18806eacd12c04e03156c4002419dbb4001c08875d500005480660800049361bc080148f9f18000a0806c29003e4c8008080059f51a6c48064082901100033c80c0066d5c003c13c7c400087e23d4003c81db1c002e155b500018080307d0224a08006080732100b9c4807e0800a1f080328805a51fd44000808526c70000bc803c08367af0000ac803a120b88001e083bc650001a4800e0bc0b001f0964290001208003ad07287c802408027c5005904800608003715c4b588018080adf90005b880500816a8100071880280805da90047888018048df80002080032901084c8070,
  0x8103990012c88028080098f304f3880080a3d1800402183b80044082ab00012081e9cb0006a4812411354404520bcc6000d8080fde50001d0803a080023b017064802a0811e8700037880082c2d78000c1e1d800022080055702bfa4801809a92c00960d12200024080e22b0022f8836008006850c1cf8804408000c5080013d05b8b1000c08002d707f9d8801c080015d1af400801e1799f400021c27400034082b837000558801e13143c003201fe98003c08013d9001640803c048908000608187d90001048054086eb2d0001948058080011908001c100f09d00ec080015d00c80c81e608107b7000a4080b80808bfd00e8b0822a0808f2d0045d480120800f47003b388004080138707d97080429e1f9c00a80800e1d0f0f6c81d6080263b03a5d081c802d340002e08001c971f5d480180800bcb04aba4805608231a3000118800408229a300018080602862c00012785d9c00361f13700002,
  0x3ca7000300a4470016801bd00001e06b15c01180800a93001f2c8054170b5c01da21f828002c082c1890000e0805208000f103e6648006080258101941080d406fda8000a08000b308000d307464d001a188fc0002206119400144c1cfc002e080011508005bf02239900b401d49000d42bf9a801740800fef44ee80819813b550013815ce20018c081746b0006e8804c08009fd5fff7080800807603007e70804208001a303119c803c146bcc0004080044f2af6b4804240717800de21e97c000c03cc840078196434004e0800e2f0642a8803c080014bce0c7080124b80c4005a0d1a78002a080f06700012c813a01a1b0001c078048004e0800d1f0ccf24800c18210c001208000e37c5420803c08006d900958880500806aa300822880709be338001a047d440046046338001e080003d11cd548042023a180008,
  0x18b6ec0046086f0bf0000488006232b0c00720800065034218819a080075101557480c608043390008d880300800191080038b00a02900040800af30019808042080c473004ca4805c204f94004203cc4000280801dc5000bd08006080144500f594803c0804df902280c80303d0cbc0066080a153001440801a0989c7100001480280a710c00c0083680b00009c8006829c50009c4278a8001208006c50ff72c800804829c000c080175d00b63c800aa7fa480116080294702ea548004450b1c0006080180700502880300582180020038e78000a1ce6fc00fc0494f4006202f0f8001e081421900350c801e080025908002830093d10016080022d06ee44805aa1a7b0008a08004cd0c69e480c0080cee7001a648080ab890c0030080521b000454801007d2a400060805dd700e7908072081164500063c8044031864003a080008908000c11d0b5100fc0800be9893ef881c40800c410738b08030,
  0x63e98c002409f8540060a44a0c00ae99ba2002700809c00358cf9c3000780716a0000e84ceec0006080d23b0007b8801c038340002408cc37d000018809008005fb00eb38807e0a89ed100000c80180a9494003e0923ce500001080cc08060df0021b8800c0800329256700800a180001354449480a8080035b0755dc801408ded07000044800a080eaeb0058e08048080189b00f4b08018038ee000680812373000250802a025d14008407137400285d52a40014080377f008144803a3cdf98000c0801c4f001290804208005654f11e4803e08000ef0ca2108070130ef00032091f75300003484ae121bf0004e080085f193a7c801a0819f390001008022142f74003e0c92c000160e7174000c0800641095604804a08008bd55088880340801eef00a5008018a49850001a14fa64003a0cde78009c080051b072990805608020b9000ba48090,
  0x810327000444800607a5e0037e09b694024e080b34500014880840412c0003a1a5944005608056e700a3608016080c06d000dd4808c0800755146a048004080163d03426c8038774b2400960800065080022316127900a00800aed0f84a8811c11ad4000580800b2960bcd080245f09b8001a158f4400360800061080035f0337290022d1349c000808080ab002a1c808a08001fd1be840803c0800397013be88024080015d0a8080803c2baeb8004c02247000320800419080584818a080370101db68823a21fd44008a987e10042c080927d003e5880500800b89003db8800a08043bd03573c803619dc88006250462c0034349c8c00068c0dc000a4048c080012080eb5b00014c80280423cc00564fec0800060800449c5d7cc803008025bd000644804e080059f0172f08036c067040040080263f06d9bc80b6080011b010388809a080040900eba4800e0822a270001d880d2,
  0x8005cf002f54800a082bd470000c0805c05ddb8000aa18ac400022c39b000280800a81001f2080320802383008794802428721c00720800d212dc050800a12893401220800bcf131f38805a080410b0004fc8028023ed40032082a7c3000350815008a6c4f0000d081f8c530c0004e08003d100599c803a083018b00015081be080e85100028c837e8aa2e800160800581c1b9fc8078080025f00cf6c800c02df24000866362c005a080100f05834080180800bcb01097080c408012b300a938804a080085d002be4800608008cb00d4f8800a0adafc00360ce6880006089454003646bf30003808006b9040880801e01f874000a0310b000320807af500efec805201a448004208001b708002a5078a5d01140800e2f00aaac80cc632f94002c8070ec002a3472780024083a53100023080346226c8001413252000160801df507980c80240a961400c0,
  0x800c890030b880342800003080006d8074410050c135a0001c08051e3007398807e07c71c00181723ec0012d5397800f2083835f0001dc803c080574701337c8048080018508006b90154c501120804e0b01f8a88312057564045e34b608000c080164f054ad0802e080158f00300c80360802c5701852880429e5944004e41e1e8008c7af4100016081307f00030c801e01cea8001ebfeb540002acd4e800060807ef100803c8064516d5c00143e1b8c00480b0464002a085951b00005880a808007bb002be88018080017500c36881000841a130004388054029e20004208095090024cc8048080008908003550380dd00bc085264005a080066513e1608220080008908001c906cc61048c405fa801c808086e9000d388024077b50004472af28000402b620000c6de558003008f3373000018800238146c000601f4c800840800ce50693d0806a080c37f0065ac8014,
  0x706cc00c40829c0f000b94801a26612800480802e3300240880100807897003018805a0833a0d00018c802416cc140060100002b08000b517db9501a4047ff400ea05b0800198ce30d0034e080277f00129c803c0800949003d148020082d68300008c801808b19c0012047ca8010004a8c8002c38585000ac0800281013b4880b0081234d0004d8801808001fd018d7880420800f0b0a8c14800a5cc3d000440dc798004808bb3610000288036afb28c003a084fa710002b8804e08016b50d9e54806e0b22a0001e08010c91249cc801c08001613040ec806886e384007008003471fa2bc80960ad7300042080017b2c74148158080026948071c81aeab0d80038408043a5020028801436701000129f3d34002a0801b8300c7188004080003d0470708050080e2cd0004f08004040938007409b8400022080586d0003e4801a08008c30f446880040811cbd000840808c,
  0x80260b09fd28802a0808d4100ad0c801e08004c153a778800a08000c1080024b013615001409f31590000148018085a2d1000184801c0800683012144801e0800b990015488008029d88005a085fb1900017c8076081cd80128a751c801000801e4f0046c8804e09c99c000229e9d8000c020b1000300800fa138ce3083de080085f0038cc80f408018070036e48036542ac0001813bab0004e04716c005c08059b1013064801e047f00007802129000be080080f0156cc806c48a13400e602099002263058a4002c0a22140046080050b004a408030080343707c0e0801a7692dc006a08285f70008288024080015101ae50802a09a6d4000235e9d80078048728028e08009eb00f754816202b0d800c60926edb00001480a20800823001cb880421518f4002408000fb080076d019815005a08001e701b398804201fedc005208071cb01959080120801a3f0b502c8044,
  0x801dc500291c809c90c954003802cd2c00905dc3f40156080010108001070b40c9000a03a3a4006c080247d01d10c80b008863400b808000e54a580c808c080497303298480100802d1d08e77c801811f13c001e092d5cb000018802c083c7e5000380806608006bb115dcc800a0805f330002a080420eca5400ea03322801b6320004012eb9008000100801e490a91a080cc08002a5076a88800ed46f54009ad501c80314080009d03985080c0080020b0800529015af10030d178b0001c080024b7cbb888050082ab3b000958802a07d5b400640800821003f84804e0802a65007aa0802a04f4ac003e0804a7d03abd08088080003b08002bd03c601000206aa2c001802fb0400780800e71359bdc804c080194501962c81da080085f474c9080cc8316d8029a08043e1003bf4806e09cd7800dc08eb50100003081320cc18c01e208058a3003298806608001f708002950112dd005474051c001e,
  0x8003590151688024032490000e08086f500889c801e0509a80028080095f02f208801e07c0bc000c0834ed300083480180801fff001efc8054081808b0018cc80cc0800c25018e94801408003f100f31480127a8348006408033470744f0806e0a5bcc006408000bf214a9480080365b401a829358c001479d7340094080143307cca481b213c688033c4800002a2a820c100080191522b60080240800f47003fa880b40804633006690804a03f9ec00663d4050005e08002810eaf3c802c091eac00780dbc440016146f40004a6c692c001e08000e301703080281bf1e00018084c38b000330800c080467f02acd8803008003b3007068803213115c001813750c000a080871d00a65080c808cfc0008a1581dc00540874e1500002c802e080003d0f5898814c080096b0236f08006288e8c0034080025715efdc807a2eb268016808089c30037188316,
  0xa820400ea08002ef23c4f0801e080875900848480b008002f50b1c5c801c080130d0059dc806661d07000cc0827b75000678807201a1fc00480821455000444801e0598680012086dc5500006c8008080229d0055dc805e4245a8003003d75800240326d0001e0800b991082c48066080006d080024b0415c9001ebb6d04007203d7280024080006b14a96080e4519498005a0800e8f1918d4800208001a50cb3e080521431cc001e0805ea5020b80801e0800f17005c34801e2135e8005002a60800e80801d3911c4d8800822a848000a0801091001bcc80300e78c4007808032ed01c7dc807a080036d732070803ca74f2802080499c800e608018c703c274813219bfe8015408000ef07ea508054048e58005008027770009e880ba4e29e400280800f5908ff04801e01af88005008006dfa652a880ba08004cd0192a4821008023030031e4802808000250a58f48006,
  0x1069dc000c023f3c0094081317100168c80065a87d8000e0499fc000c080337f000cbc805801ec84005438ff6400a80af3d4017628c46000060256ac009608009a90161988036080141b002cd481bc0803b71002bcc805203b6a000540806ae7000cd8803005a22800500800e7d150028804e08326bf000604808a08b9b8013606f8ac002c0812adb00045480d019c83c007a091c0d1000010803c0800e4b0d296882741e5af000120800f436070448036033300000c7692180060063c180198080321d000a08802a080595d0115bc80621f3b20004c080bcb900040880500404c800ba080025708002cf01192d004604486800fe031f0c01800801777001184818c10335400780d3624001808004c70042dc802807715400020831679000820802a0bbef6f000004806c080acbd000244804e0801b59000e98814a069f740010,
  0x80518f00402c800609ef10000886b720002a0801d7b00397c81e608003f103e30081baad98440102088b607000078806c080144d00bdf0801e03a92c0006033e580014071e40001220785c002acc083800600961f5f00002880a80804c9300275882020e3c7c02180809e2d002b4c806008263ad0002d4806c08001372e31e4801c2ffdb40008080158f01321c806a3bac3000620800305017cbc8066081cf4b000f40801e055d24000a09284e9000030805008d5f000060c013400160803325008208807808002bd005a1880ce0446a400ac082014008c086f5ad000104815401f284002c08053b9001a3c807208012d10017d8809a2eaa0c00ba0febb000f00633f0024608000b51427c4800e0803c6b000b9880f0451ef800101d08f800320977d7b00001480128c2880008e01c2b4006208375590002208018330830007e,
  0x9801e801020803e330048ac802808022850070a48188080025f007ef48052080265907317080421d1e1c001e08ed673000030805481448800063c6f0c002a08001eb08006a300acf9000817e02800b40819c5b000590808e21b3940098081ab430001c480940804ac5007f448080058d0c0046080022302feb08038080535d000b00808a05324c00d008032cb0189fc800e08001cd020f9081a208002c50609cc81ca755dc800940587d00038080048107bc4083700451e000380802b33056270801608000a320922c801e09e2f8008408004c1007b008036080007f0b6004802c0800de50012a4803008001c10504c4801c0d2c0c009608fb9f30000188024085a2b3000150804a0aa2b400100803fe900237c8008081136500293c805a032338006c080098901e6e0807808016d90154f0803a0800e21001e0c84622f2e48005408002f90e3f70803812e260000c08040f9001dc880121045640094,
  0x80df3d0001cc80dc24be2c00360801163002e38810a080052f0045ec82d416868400180800293994efc802408008e908f67c800e08025ab0061488010080119b002268802c080185500b2f0800c0865947000028803a08000fb84549c802a080002f08000e50726f100f81db6a000e8080060d0b3970813e019d1c000e9b9d3800a008024af00094880241c8030007208016c301d3f48020025e5c001805c1f4018a0dc1280026024784002a051ef8001008002dd037b78800208008a5007d8c8070080021d04227c808c08032f30013dc8042080232f0084c881c20809c97001d548232080a00100456081080820357000270807808014e70034e0812208017090a6544801c04ed5c009808009770058dc80b80801e6d00419480980927f63000014800c094fdc000a0804513005a488044367ae0002240854c001810000435833bc801e039ff0003c027648005c01e5000046042d74015e,
  0x218688002408012b90015c0800e0800d810775b480d84904fc0018081de130002848090047ce4000a0f45f0006c0800c6d00a488802c3fa4e000060c9c5c0034080024b0800853008635006608003ad33f5a080260800a133484b48084080628d0029ec804209a858000a3e9ff4000c080227500a5fc8002291c08005a0fc73c0042080058f00f0a080660801f4b04592c803a080025108002c501cf21005a080094908979c806e3dcbb0003a2208840644238594003402a27c0056080fbf300050080b40805419003a48801e080017f1589d4800a08007570310388018080006d058a58803c94c620003c07be28000822ac78001255db4c00400800af30041c480da08025f70095c0804285cf0c004c03510c0018041ff4000c10ae8c003e0804cf1033b20815408091f100376880380803f4100f9b880040800035080008b0efdc1011008008536c8420800a08001f300876c8038,
  0x717c0001a01a93c005e0822f8700045080360800c95198c24800c08ba09700003c80180ad5ec00540800be10165b480e00b0a440024087b097000034801808009eb0122ec801204134800e47e1750001808009d900f3e0808a0ab5a4001c081aef30000848050080050b090ea4811413a084001212bba800300801583080d68818408000b3080028d019b01000c080327707ba98803c08000ad08002ef070e9104040805053002308825c08b82a1000090803008099af000ff080301ddc90000208003a11a584c80780818c01000154800c0804be9003e8c8030080042d03037c8022084b29f0000c08060080186705f280808031b0800034196608000861c978006a0800ae5006f3c801806f7ec00560801df50056a880060803b59001b94800a07e1f8008c080aa150087a08004293958001e805ddc002401bc9c003c08002a108003d701269d00020804bf701892880dc2ba9a0071a080025f7bc5648012,
  0x1424fc001012c32400540806f790046bc80b008011a1357f94826804938c00080ad17c002a080160f01e610805e08000a3020f34805c23693c001e134d40001608002b30108cc801a0ce2a0000408009710020888012052fbc003008002c5080042d007165001a0255200198410630007e32368c026802825400300800aa900291c80320802cef001d20801e05fc74008a08026dd0018b08048080017514008080c008002953f0100801008001df4e6060801208013bb03f7bc802c01a1f40016081a6050009a8801201acf400c8b203b4005aba49900012081317b000334801e1cf75000340d59180012080006b0c392480020801a1700d720801c6c38880008080d1570003b880220b63c400badab320027008005fb00ae0080d20800b5d001f1484765777500072080fb2d001084801808ddcc0010cff8c4000682ef300078,
  0x80af13003348801e0803cc700a68c803e08005d10281e080580638100092099dac01f2080949f000188824401fce0003e0b9f8fb000004801e08003ad1223d8804c0800dab051630800caf576800240801147001f50800c084dd1f000258801e0807aa5000bf4800c08032b301f2e4803208050c90174a0845c7de9780004022da0000c3ff7f8003c0829f23000d5080300800dbd013b30804419afc800c00360980132024d84003401f464000c056fac000808005dbaf67d4808a08003d7087ee080a0080050300822080780806c67002010819408007db015148808a0800a75033824805a373480000c164a08005208be70f00009c8024080f223000ce4803008008bf001ecc8074080314b001ffc806c080ec4d00227c82aa08cbc51000018825e0800e2f0b8b3c80c64e09c000181ed950000208039bf0003dc801e080f5510003b0807e081649b00010480300398cc00220807a1b00b6108032,
  0x3f3f0004a2f9654000a08004cf002fe8800641d2ac002608004ff0964d08028080028100930080260275ec001808000e903788c80a608032b7016f0880483a88b80594082f4d700078082582b7af0008a0a4d45900000c802a01e34800027ccbd4004208000710b8ca080dc0201a80006080275f010e24803208008ddcb08d88012080029302677480060804b0d0090b880540643a0000c080044306d568800608001cf06f11c802208021a101285880180802581016d58800206fbbc000c09b9840010080ebd5006024800e2910b000b4081e3470001488186088df230000748148093ef402063760a0033608000a714d46c8076078cd8000c0801efd00519080200801105009350801c0f74b8008408006112469f080480801a7d10ede0802c08001cf0420388004785400002408001330faf9880b608018350126c4801c0804c8d006d4480140a7a64000408046f901b3248006,
  0x80bfe30004bc8042082d0ef000090800e080020b097cdc81201ceb0c02bc080016f013ca4800e0423a003d0082b4e70003c0805408000251bb3e880080819a930005a8802808018fd0088f8803253db9c00169f7f98001a07399c00340a9cd400205e6e14005e06b73000b4030f78015e03877c0006051b2000120946fc001c08260950003fc804e0800515a19178803c0806fcd00f8d0804208003fd026b2c8014080170f07c82c80581069bc0014089d88900007c824601b520011412ba8802c404fc300034200aa800300800a8100baa8802408032cf0038a08008144490010c5e4d1800540808bff0002108030080b795001d70805608011c3001d6c8004080239500eb2c8042080567500685880bad49544001a0688d0008208010c912a9bc803244ae08000408002e75dbfa080f608033a10005dc80327922f0001c1d9ec80024,
  0x256200014080ab5b0018388082080b663009204802a1931a0000608003df140c04807e3c93180024082097b00069080440e7c5800160800bb700263480300800fa100153c812608007bb010e308030080397d004bf0803008115930005d0801e328a1c002c4658ec000cc8106400220800f17143580800e080246b000b9c800c0865bcf00002c8088080013308001393429850078080163909da1c86fe88b53000540817e45000308801e0804b0700c2b4800a080033b108f18801a217384000a0802b1300267080122b5b7c00480806d310003fc8066080002fadce5080b00af5b000340804d29000ac8802c080028300d370801e311164003a0811a91000240800c118428001830b6e800f6080509f011514806c2e074c001408001cd1dc20480b424187400a808004eb9b7b0c803011943400d601fb48001e08025270228fc80800c4ff4013e080008908001513824510010044f10004e,
  0x8e47250000508046080065303233480140809535000244806401edd4004aaaac20004c20c268014c687e9001e6b706bc00de0800b8d08fe58801c0ad01000060800481280914806c1dbfbc003c080015b04908c800608002f50094c8800208002577ea2348070be8c0c00560357980186081b1ff00032c821408008bf5985e4802608013ff001418802e0245c400500800d81089d5c80b2082c98002408018d900a6b081ceb5dc04001208027e304929080020801999186f6480665364800010b05f20000e874f84001c03b1b4004e0800971032c10806e0823e6700007480720801ebb0235d08060069a30001001a0d0000608325030006cc80c61054f800d20801ecb003a148038618c2c0090080026b07b1dc8070080848b0017ac818e0800fb30045b882343735e0026a08046e500231480c608000c1aaa2c0800a08001eb6ecc1c802c0800ce3008b1c803a,
  0x6eefe0003e29324c000608001fd1d8378804e080226706c5a4804c0800d130023ac804a080006b08001331c1b11003408038e3018ee8804e080003b04a10c81640767ec006408000bf080042d01e2050152084351d000068828c082ddaf0000c0805602074c0064080b7050001a480e608000a3067c00817405235801ce08001fd0795bc80100803637017fac800c08001391abefc801e08015d700cb58800208013eb000e14805407922c00422fabd80046088fd67000054801a0800a7b007eb880a00d3c98000208064210002ec802e15c79800900803dab006318800659f8ec00960800337004da0810a0803541000fac802819e1d4021208004e100a0a880464b2b140078080546b00a41c800e081b919000b00800a080a1c5000c0c8048302334005a077538002c08030cb0018d08108a12540002e049a4c02e8080089b07ce3c803608d0d8001a089c6650000ec800c02533c00700512dc0026,
  0x42b9400cc0e25840014080044308008510049dd000408020e301170c803e0417f8001c080e6f3001740800c08001d3081d08800e080085dcdbf64802e080085f03a11080c65e69bc003e01c77801a80827b8f0004f8800808362c30000b8804e05f21c001c391eb400140800b9b005624802201f5a8001a08025f70b5c9c8018080015d08003fb00e3cd006408099ad008d9c803c125394003c03eb74000c0e565c0036094128001a081ccc70005cc803c0808d7900019c8006549f7001680802b3f006fe085400859d9500022080044e6d68003e0976423000014802808000b545bba4800208002f9008a588078081e04d000178801208078ad002a1c80540809f050048f4802e080005303ca508030081a5790006f0802a3887040110080448300424480de9738a0008a022d840046080071310efc0801e080025f937b0c8066080d397000c48801808001992941088006155de40012088bd8003c,
  0x8050ed0012c8800a098389500000c800e02bac8002e080002508edc4c018047fdc00020800e9b02dad8801c746070004201a24400380800bfb00296c8058082211100039c80302a2b140054080020b1b5064801808003ad14d57c804a107740006a1a67b400500cff0400ca3b9a48006c084c8cd00042080f00801115007e008330080016f6f642084880814035000890800a080efdb00051c801a1ce5a8003c0800751093850803008acb0000a01d79c002a08030e5001608801e080787700218480260827a27000380800c08003b31f23b8806408016e500df20807a0834eb90006c48012123f680066080009506404c8076080093501e2d08090080063d08006410045910056082490b0008d48094080bdef0002c4801408440ef00007c80340809557006f54804a05bac8003a080622700c744801e6991f80008081b8cb000118800a0800907004efc80780803c650198fc80800800cb556968485280431cc0034,
  0x16aaa802d8080141b002608818c08010730489508024080d375000118802a10c2ac00280801d69147cb48006ad7d38009281b354002e081c6d50016f8804a0ba5e3900000480760800c89003d98802051435800040829daf000990801a05a70c0042200968003a080551b000e1c800e080119b0811a88006080033b0045dc804c02eb5400240393b4004a0805c33007688801ca8b2500012080cb350077c4802a0800cbb00424880fc08001072822408006080069d00297c8104080f7790033f480580800d1f42987c802c08a985f00005c837c055a7c02480803ae50006bc809a0925c8009c080089f4a3e5080d20801b9d0b3a0c802a9bc5080054122790003c0289680008080703900f8788030080037708005ab007239001e0807d3f00de4480180db3340036080136d07d27080280802d7100b700800e080035f00433c802a226930017a16e32c001e080166d000ee08046080016f08001fd01f3150056,
  0x801877000f1480460801c2d00f7088066080025100606c805c0bf62c000a08024f50616b0804e02e164001408018ad12e62c800608005cb00a5408028081b4fd0003f080720ab4bc0096080021d01c4a0802a08003d794404c805a02d3a80096080e28700039c800e127c7000060805441000d4c802e080019106f2e8802604553c004008006a100e6ac817009685c013608004c1c2d5d086ce0805bb10060dc800c65b6040010080058f315c5480301feb640018c9519c00140814da300018480a05a309c00140802011038b3c802a5c61e800100a11a800080892797000038800a080021d03660c8078087103f0000cc80380804d2701b5b480220d8f60004a08030010022ac805808001d300fce480a2080ba070026288032188b2400342b98540026080441700f1c080060abf640078327f2c001e942f68003c082a16f0001308052083c2830000b482d8316d9c0142,
  0x28b28003c089ad6f000040801c319458068a3f935400121a5290003e0513d4000608005170058e880280423d800020d648c003c08ba62500002c8012080160f299de88046080023b031ca48012080028150578880060800511083154802660e9f0001c08ea58011c0800bb7005c208018080044f3eb4908024c7c3780042ab11d4000c0800139080049302cf3d00ca080375d001cc88096080aee50093cc8086999e0001da0229dc007e1892300240c22e1002ec08088f3001698808404f4d0003808000d3080014b1c8b810058080132d002430803c0800fd9008748800c08012df004740803e10727c001e080070901caa8802e13e72c000c0800cc7716a248014080020b0080fc802208043af008d788068079a48002208029f3004f44804804a9dc0008080161312c89c808407dbc4006a1730b8008c080038b47c200828224d5f4049809b0cc000c,
  0x1dbd400a4029f1400a80801e0100c74c83721b29c802a6080c7310002e480c61516000004836da80030804be80062622eac00040800287080040f00c4450012080060d02c718801e08009c700c6fc8032229b38001c045bd00018082dabb000060800c03b838000e0804945000bb48022080bcb7000678800c08010fd4e153080500800b23006eb0802e1c320c019e08132b5003e88804a0801a2d0fb87c80d2a44320008808003b301b75080080801da7001580807e101c14007e0a979800b208000d3080015b018505004e080096b016878801e22e444039061dd54018819dec40018019de4006408c079f00009c81561731a800860ca8f4007e0cc01000640800089080018d042a6900180804d6b00b5f8802c080052f21632080061136b4007c08008331511048048aedb84011a1a9ad80014519f10002e0816a410026f48002081830000c,
  0x4f102801ca083327d00004c809c081ac5f00066480760893fdd00003080a8105900006208013570027d482aa5ef998005c4afd1000de080337306bd04802e080091d02f6e8806608001b110debc8014022acc00300805bf1001234801608044a5002c2881561376c4001e069750009608bedcb0000248074080030179f32480960c62500040a8aad0004212e79c00320800c8978cb98800c051790001608239ef00048c804e080013d0a3c688006081c1bd000174804208030910391c88072ac5fcc020c2cbd8c00700633b4006811779c02e608002870d7fa080fe05caa40184080007f7a40e4801208882b30000788018080d42f000c7880ae0964a4007a080bb270002088016021f54000217ed68005408001b701486080282d1d700014080003b08ece880108d21780014080b2a900b4e0807212bce4010e4a8820001001c2c00036,
  0xee51c001804b41c02d60815fd900054881b008d6193000028805801b3180014080ac4f002900800cbf2b88001c2a6030002a0801ab900a35c8030080429d00fdec802a080281b0034f880140829147000280804601c76400de9bf448006e080006108001510dc805001e6d4da00076a279d4002a08000b508002e30523e1002401ff380018034ed800420800dfd001e0c808cb6d41c0016080097120a8a0804a01d84c00220801079002628801e0801613284cc48110ab21ec00340800871003eac857e14a7e800400819c390001f8804408000b30cad00801c080065504cb488024082202700018080bc080a543000278801c0838b00008084d70d00034080a2083e8750003d48046d3aa900002310a8c006449308c002a0802e5b0009f0805602446400cc08027c500febc80100802363002a6c806e07229001720768cc001201b498003208009050020d4808e,
  0x80bdd1001434806801c2c4000a1d51d000200b9830001c0526380012080008b02c9ac800c09a291900000c806e0638e0000ab686ec001a020678000cc85a0000ac04e6a8003e0864ce70000948060080c2b300206c80160807879004140803853a1d000100d56f000120808fab000d148048080063d005b4480aa08017e10135f88088081f2350004388030078a6800380806c35001bb8806a080435703195c80260801c3d01a76880b40803d7502b1c0822c9401e805d004d358001a08025f90e71648028050a84000201d9c00052045fe4001432eb2c001c08002570e31848014080038b0f3584801c02874c002a042f18004a087daad0000bc801e08080a500074880185b6e0800220800a130036e48030024c8400e00800dd30cf89c805402a154006408002e70ed36c80c25909900028080064900b3a080a808000615424f0827e,
  0x81a6c90001c8800c222ff0000e950d5c00240b7d0c0010086696100003c800c5ca54c0014b79d6c001c08003590f747c801e0814057000258806e08000b3015d2480b20338b801620800443a03314815c08005cb00c33c82a259e378002808017951179a88036095949900000c800e473aa0004c0801f4b0280388006d2fb34003cc3048c003c19052400680800c0b21bc4481c61c9050002a085fc0900027c80180801a050038ac80240800ffd013b2480620996d690000208034080044f006b88800eb51dc400360afe70001e41622400b2971c1000123fecdc001e028590005c080008945acb880520214d40074080035905a724808208024d9009a08800e0816f2d0000f4802a08009f5818338800a08001753dc89c801e019a58004a184274003408062ff00038480c6080008b046860805008038e3009f4081780851f4d00003082cc08015f7000e388472,
  0x1d0bc00340802ecd00bf7c803207b278001636d014001403ec840016080006508000e32f1cd9003c5e13a0004202457c00f20802c9f050c78808e528414003809191d1000014825807dc6c01ce080055701f8208052b1c0b4007e0804c61013b00800e484a5c004c080061f25bf0c80862879c0003ab3f034001a08e96ef000038807ebae3cc003a6ce178018817904800040726300006255b64000802384c000608280970000e88022080fe030016748030080094f1bbb74804a080235100e3f080040800af18efed8803e08083350015a480b81c056c001a0389c801d8080063d04ced8807403a63000dc01d1a800b0444188017aa021dc00d81e5d0402ca028ae00028335010001a083217300070480820807a7d003ca88060019ff8002610d624000a0801115004098807421c1f00004,
  0x86069800062bd4bc00a644c76000180800191011eb0801408bb22500008880100802c35016b788060080004f0800425042109000e08005152bf6f4804608001a359e38080a403413802d457555001f401cfa8000a0808dd300555c801208003a102e95080187aa9c0004a42673c0186094d47300002081c80373f000c4080014b2f64a880020800be900d21c802e08047c3004338800208bafa100001480340800a6f009da480080800283046a1480040801e8f010584800631e2280014073690007c080be7500031880780806f53000858801e2389a400f8080022d01121c805201ecd802660820bcd0001c4804008030df02f9648336080068500c600801208017ff00ce948020066df4002408004b1003f5c802809cedc002c080952d00043c804e0bbed00240037cf00064081be1500010880f208000e3017e6c80160807415011988808c080ac9d000ee08028081a7ad0000908012080005394eabc8044,
  0x21ece4003a1a5fe00020081ba190008e08010080024b322200800608005d10176f4800e08d4e99000058803403ec1000020974fc003a0800f5901c458805a23cc4c000208134470013c0801003456000020801a1701d4d480043365f4001208064f7000270801207d9c4001808005ab00f2dc8006aa6c700066209bec006c08164a10000b4800e0801db3002c50800a3921cc003c06cbdc011427432c00200db8a4002e0825b2900018080e60500bc04000e724c006009ab50b00000c8014080398b03a574800a080010f012168801408096c1001610802444cb5800040802dc7020f4080480812f170037508030080474b000990805409e35800149b3c8000789a45f00076055bcc00da08000fb078f7081c808004bd75dee080040800013080010d10ea39002a0a57440030080137b07764c801a1a0bf0007e12361c00b270cad0002c,
  0xe7a54003a080f373000318800ed1483c000c080008908002410b8b95002418df6c0028080032b009984800e097424500001080100800239177c30800e080d8fb00043c80100816ac30004ec803c074a54002c080320900965c800402dad400540803d750082bc8006080034702c86880a2166a34009e08010bb003608804c080160902f6d0819a040c3c00c4080291104106482d20800097030310c14a08130d9001a4482c4080025f05c2c480360800301083728801e08023590026ec808808030a904a1b4803223fcf800be080010746debc802a08009eb065b38802408614830000c0802404a92800180e65680002080069d0441c4804e36b64800640800a7f0d66e080360801c4f0edf9c80627fa7b000280802dc502fb20800e07d1ec00a0080a3d5000774801808024cb0e0b74805a08007f70217e080240820d110002e880380f7b9800e473972000c07de7e001800837cbb0004a084200803eff0012208246,
  0x800dbd02e608800c0806e9f014ac0801e4a4594000c0e02bc0050026924000a08001cd02b338806c3393600152080747b00026c83cc5d9d2402fa080047f023ab080040805cf900af98803ec75704004608034570005a0800c08a33b70000188008080063d5aabb880a0026ef8001208003a1032634800608047510281588018036618001ebf2d1c001e080110b006420802a080bfb9000e4c8066217a400032184784005208000b3045798801a081116d0003d4800a0800265ba0f9080080e24e000240802b4b0034d8802808017cb01ca28805009218800760806bdb00069c80800283ac003a081b4330019f8805c08075d9000410808208005d5246864801e080009701d9708018b23020001a04fb640048089381d00004c80be08004a9236e20805c0801c99001618801ccd17f0001a60605c039005d58403be02ade001320801381001134801e8f7a80001a,
  0x807e610146e480880801b9d068cf4803208001cf0128e0801c0adfb800420801a4d004c14808a080413f012c908042086afc00020aa4380046106fbc002c5fb1b4001c1650fc00560800e2701b34080960bc0ecb000004814251f090003e36e044000a0802ba902220080121c94f4000c0d640400488257140086a82b48002808a183100001885660802a8900a334800c08034010312ac80b2080033d5c84108014080032bc9164880180800095080010f07d649001210a5e400340803df3006fb480442d059c00100800a9900fb948054080042500a944800cb44b0c008a080022321f45080842075280026093b4400880811bf1000264803e081c745000eb0802808000d306f90080360807a1500ae0c801a06a360000a19b66c004e08006a10281d080180802921013980800608005a74409c4807a0962800076094c5c00721d6f7000605dc090000c,
  0x8002c5d64f9880463704c4000e08001fd092cf08010d90710000c08077ef0005e8801e080061f02877c80200800f4d010b64800481c804015e1e5128000a0379d40060081bd7b000a44803208bbe000940800dcd0ad7a880980801bd70009f8805e08e1ac700005480ec0897c8700002c80b80802c810010bc830e080815f007cd883b80830451000198808a862824001421be34000c01c01c000a0800025092670805a99597c00120824b0f000bb8807a9481ac000a0808be100057080020803a8700047c802e08002e721f39080140845b390000c880a80800e1d005f38804808d512100002880160800101015fb4804e937380003e0800757278e9c803c08205b5000d6480b28688780026080f067001a6c808e08001c1446c4080c00801ec10660c080440899c130000288066083201500088c802e080427304d91080148b3ef8001e1be614001e102cb0002a080840500cea482c440a0540420,
  0x683f84002a0807225000b90800c9f6808003c08021dd00080080420829ad700016c8046080068505e950801e039e3400660834dcb00043880088b0eb800b8080d8d7000108801208002f93f71f4800c08084a900036c806208045c700813884ea026b44001a08037a9016ea080c43f7c080002080ed5500014c8042093169b000010806a080033b109d6480a8082516500033c81f408002572db3548060ae191c0006080098fa8c9b880ea082060f0000a4800422454400060800137092a308002080524301f9dc800c081dd9b0012dc80580800779004524800e66f1b800282438280096081d7cb000dec80263cd3600016080008308000e50f2c05003c05043c004e080043f008820800208003f10b57cc8096080e90f001250806408012b300aab880e00217a80252080f847000404837808000830800761035df50016081882900031880020844d8900007c802808048b90004d48014080586f000584804278cf0800401755d80038,
  0x800445038028801e2baf7c001e088c179000030801a0802881006db4801e080a1c30004a0804e082dc9b00028c83360814111000568802e08006fd06212480620801fe7007fd882b2d1ee2c002208049ab003d508042084840700015c80a20800125080020b0f01690224080008b0235c0807808009055d9c708016032244001e080224b1189388002210eec0028080a76f000264804e080008308000df05bf69004e9b0e2c001a194738000a055ac4001457142c0022080357b000a08804208387490000e4801808008f90adf9480360827275000498802a1ac43c001299fdb000140ae848003c08229eb000d9080fa04fadc00de080164f0e81408018080007f080009507b2710060768c3000e608006bb07a9e4808208000894f680080c8080169f0350b0823a08002ab0c99948046080152b00333080548ab508007208053ab00089481dc0801d39004bd480dc1fb9e4001a080010f012640801c1445b8004201e5ac0050,
  0x800047120d18802a082554d0000c4802a1eead0002e3348fc001803a0ec0026be9af8026e08611bf0001ec82100590940092080afb70054c8804629ccf4005644d340009a080008b08000b306b065006608041cb0012c0817613f82c000a48da40000e0800aab049b1c80e20800be100c1e0801a08017f500413c807209ca1e3000008800601ae3c000a080b8b700016880140800029704180801c10f72800024a9ee400b234812000d408002ef00b4c885b2080125f000f3480180806e950010dc8016674ad80014019f7000100267f0000e77cbf400462e528801328b2c84015208044bd03a780804801e370001c5899f800423914f4004a08000d308007450144a1002a08006a102fbfc80461188c0003c08001d302a558801808000650290e8801e08001eb080023906696d003608ea700038080019101f100804c08048310180d88014080035500ab40801c,
  0x1c43400200800167080028d00f9c50208068574007a065f00000a0800a8b0fc624801e08002830083d080122815a4004a026ba8003c08020ab052880805815e5b0003e08001b10322f480042bd5ec00540801b830b0f348014022bec0012063628013e0808e91000b8c80420800c9d23af98801005c148002a130c44001e08015bb080f58807803358800240207300032080545f03425c800601fa0000780d073000f00800167cbb4b0805e0e9b44003e08000710adcc8800a080855d0014dc80807884d40036080042d56ed08802808007db03067883080203a8018cbefd00003c3e51180040047f580006080202d03903c803008000e37bab6c80803d55cc0094d06cec00ae0349080078080a651000228801e9bdf9c017a02938801d008125090001a8801008044ad001ba8800802de980010080041b01ab388038,
  0x80064715b6fc8004080134901dba4802456d36c000807139c00220800df30399f0804808016b50407a08146c1521400ea03f8c0040e080cac300011c80460827c410002e8800c08017f5000a80804208051f700c8648032116458002202b8fc004e08008154866a8801ac072d400420800755004f00803a13845c0092080109d060aa8804608044d7004adc80540361d4001a080035b00800080100226e000120835a5300075c802a08004a9005fb8801208001c97d493c80ec17d674021c17c25400280804e6701ac7c801a49af500046084addd000114804e8afa0800062c7ad4000c08002ab826c5c80360802a01043db880380800db700aca880f008000590300e88036080244d059854817803a50c00180800779004be4801203b6b800300800e0900205884d0060e08003c08001a3010280806a080075500d104801e086d561000030803c17f478004a080ec29003a1c8010,
  0x80135d01da68800a08138950009e4801a082c5fd0001c0809a064eb4000c08001c102970c800cd41594002024929c0042080141b01df38807808000d308000f117e829014408003df00512081d4083a07b00008881980800fa1001298802214394c00060803259046b18803c080008908004250a4881406c0802e39052d88811a03951c001403238400280806dc100dee4800204c0580034079ad0004a30dd84006a80f5f8002604030c00be080326f001620802a08017c90036fc803208058bd000688805408142b5002f00809001f52000d022c2c0001208004a302426480020801241015568802207055400720849ba700015080722eec3c007a08003f1934b8883e208085d300032480b608f815f00002880de080055d01574c802e0800b5700b3d0800e0800a67008f9c800c080973300514c802e0801df906f54080c6260f94006801cbf40210081810d0003ac80280800e4b001a0480480802969001bfc8008,
  0x8002c5c8d430810e0801ee3052b5c80dc06066c012e087de450000e080280802b550024f0848078ce1000f601cd7c000e080510b00a1788072334f04001e084b6800280800f4f151ab880360301bc000612ada000980801349006b308064080033d52dc588012080aabf004cd480140802821001ed4801008014b1312a8c804a0228680024047ba000220e538c00560800bb90c7e5080040801ac9013db880842f922000aa080078d05be6480a224c838005215cabc00322f7140048c08385eb0005f8803c080085f056ab0802a0841c6b00058c8046080038f047310807204e0b40060080078b002cc4804e080120d00d1d0802458aec80054080121f022c2080489c9a5000182f532000540800aed6bfa7880023b7d9c0070080009d080040901f08d0024093657f00002480360800e59003060800220a3c4002804a064006825c7e4022c01a334000e,
  0x8004c10358c8804a08011050785bc8034080082109863481e80802abb001bac81e611f5900046032c4c001e08017f30173888068690088011e400e5400780803c8502102480080802e190076f4802e2911e000240a396800181581d80078080007f08001c90b2219000c080018d644e208068151cf000a60800acf00f3fc80548ff4fc0038080004738b8648124080035f00d59c803009e214004a0503f000b80800043080004f068341004abe879401a42234ec02b821746c027c080100f0024bc80422fd488003a083326f00009c800c08005bf02538c802034de7c00c40800af3006d2c8018080011b01b804800c068f640006b6247000500800175490cf0800a08003730103748026080013303bb30805408003552057c8801c0806e7b00b310806c08161d7002598806e0801669004504802e080153d0015608006695604002a064380003c080015d2c59c88084080095901f2008038,
  0x8572050000f0804a5cb07c001c0813ef10001448014082425f0005e480940800ed100c7ec8050599ad40040082b9c059c2554f4017a3a3c2800161d8a94011c04bfac00601b0224008a0801c7300821080524e3c0c004e2f22300032acc4540022befe48004e22e3cc0036150f000006080151100981c801e38000039c01a8c04e097f83700000c800208000c108003730295b94036080c4b7002dbc80240911365000014801688fff80014106270002a0803dbb0007ac80dc0802351016494840e019ae8025a054494002412495400220c8538001e080002b08005990996e500060803aa502c2e0806608096c1002154804e784d58003e0844df10000f481ec080187100618480a80b8864004e08001eb2c13e8804e0802e03009364802a082357b0002f8800a029f7c001e08082b5005c58801408001fd01f270801c03b2c8007808522d10000488060,
  0x800577005be086e40ee038006e08c8b7b00003480121066a8001259518c002a0800be9006ce0802406d55800341187d00012080332505c04c802c0803ea1000f1c80280800233707f3480420801faf00eb2080020800fad1eaab48048080316700a3f4800c15757c00762f917801029b19b4004834c6bc002008002510c1694800409e07c00980800be103ae948016047610000c05dac8000e08003550f07c4801011ad5c001a0800b03004c18801e080006102be94800c08263c00d8080962f0069d484f009cb4df00000c808c026a1c004c080809500081c80b00284d4001209a3f5d000010804c118b7800482c18e800320807c93002bac800c080815300041c803c0800313007bec805226f6d000b441efc8003c322d70002608008ad01ef34804e0803feb008e58814431e220001c0801f85000e2880142288c0004c01a688000c,
  0x7837e8001634fe84001e080f4450002a0801402b808000408b705b000090801421f12800360822705000214801c08001b71c68e48066d8f648004801d2f8005a25d2ec017005bf2401660805fd50057a8808408000610245a08060082ed750002a0804a0281fc000a08000250800101a798f900665f6e7400560885963000140801808f16a50000108028080a4ef000fc0800e08060530023548132080016700c7c0818c46da980334080016f00a140800e4fa2640088080010d4f9df480266b6f18001808010f139d018806a080085d00f24c801a0800d1301d0f0809c04fb2801a80801bd91f21f880260806c7701affc802a0271e8006c080922f0029f0803449d448005a08018e50105fc80360800869008478802a085375b00003c80d20800853005730801815f8a0008c08007e1671f78801c08c9bed0000308038098d200060081c051000160801808175db0000d0800c0803f8b00bab880dc,
  0x8014211033c8811a0802d3b000eac80085fd09400060800373055318804208024b500484c80040803c9700069c8078080a7b100276c806608005090203a083742b3fa800d808015d7077c68801607188c003e080043f8eb4a0800a08039eb00ab0c806e0802dc504cbb0804e274204001e08001df00f92880104f12c800200803ebd002eb8804010001154373e88060080102b0270d880620b22f4032408638570001b4800603922000880c8df0005a080016f0303b4801a0278f8003458a1c0006626f184008c1183e4000a09575d100001880240802c39006900803e0800a7b00172c80a20801c09001340831cb5f428003c0d629000180802659017fa080680809947000830801002a1b00050080024100ab70806a08307ed0000b48014230924000409666c006e080035f5c591080461c2aa4003205ae0000060806b75017624838e0800043080075703df69012e07bb2c005a,
  0x8004a9313780800608053b9000994808208000bf058d70801a0804561008894803a08006d305e758800604683c011c08003d71847d482920800679006ea0804e080b06900b31c80b603306800b4079db0027408504d70000a8802a080000d3d3c2c80540bb41c00e00bf77c000608001df00a6c0802e080003d080014b064105001e0f4e48003e08001c10a927480281f36a4004208000a30188e880060a020cd00000c801405465c0024080e339001ff4801c08f01c00380803109001834802408005ad2547ac80520801d410013988084744e4000a40803599003538811a23f12c014e0800209080062b00f79901ac8eb8b000d02726d0036e08003fd031ec480460847dcb0000a8805608001af00e5648040080fb1b00159c80202181bc0064080092b1e08ac800c080388f04b09c801a080cc1d000cb88024023300000ad9ba2c001eb6f790000809e96000ac192f7800260283cc0082,
  0x801369001ccc803025dc54007608000e582848080320883d11000064812005dd340034080a5d90093e480440435040070080002f74e6a480480ab1b2100000c804e105360010e567f8400540815119002514804a0d323800ae0804d2f00098c825608000c510608080c258813400fa02e2780008081387f0029f880840802bf3014570803a61a8a4000608142610006f0800246ee5c001e0800265013d308022080d6e100144c80a808026d500237c80320802507036dd880a008007b5165ee8802004a1f8004008004bd01f1e880f6080fbc300015c844c33d6f401660c39a800420801537000da4805c07d92400842e10140076080817f0063d880862c9d8c001008551ff00003c81100812565003274804e0821cd1000370809403430800142b4d800016088683100003c8020080279b02c9bc803a0800d3d04cc20803601ecfc00060800a6f362ec8801208012310018b480c2,
  0x805d550057c8800c08000ad021f2080b8034b30004406b5e8000618259c005a080364f009c08801e31000c004c080a301000fe48150092f7c003e0803ebf000548802408003291e3410805a080043f00708480240801a2d1ae17480180801d75006ed48028a7861403c008003c70223748240084c7150000fc80500803ae500b204801e01afd800041e9b70000e0852e5300005c800c0800955004424802e0c24c0000e0b9aac004c91602c0014080187f069e2480960800565013f88803c03b740009a2319fc00ba08000ad08001af08d109006231cb4c01ea080b303002100808408008c30d5a98832a08000c705a7bc8030080035f013b0c80020801fff146540801e08191ad00035c8036033bc8006c08006534dc5c0808e08010b111a84c80500817f9f0005e480ae535438000a0800137080015d00cfb5001e26b0f8000c57e04000d40800f0b00263880420800bb71042248016192cd8000e,
  0x53e2000245efb78003e29096c0136093150007e388014016e2e216800a409ee195000010804808002e300a640801e3b73ec009008028c103cb9c8078080485900970c82866d03f80012080048b01911c8222082830f0006008006032d840002080741b00031080c60800f7f00193c801e0e9228005408001c10ca780c0300800ad9002a2080163e967c004230000034d3cd0803e7c907c001c0802add000bf4806c0803ca7000414801a080028700ecb08090080dcf9004c308048080044501bd00800c0dfa08003a0806d7f000474803e0835ecf000518813806932800d07a46780044080271900712083f467c27800de0dea740014080f35f0004f480540d551400342d41dc008002b8140112db2fa00044084b7270000c880e806eaa8000608021e9000894805c05b50400467683d8005408000df01c350801a0b9c6c0012,
  0x1bd134002a0829113000090802408037010190c8804408003fd389de0811a0852c4f0001f4801c0800f290992ac82903e735c009408020ff00176480240801f8500d26c802a02f49000140800359008cc880160f5ea4002608004550bb2b08184080002b0800053070cc9028e1d901c005a2dfd3800020810dc5004cac80642f502c0012080034716453880263acec4005e08005810194a0807808007e1012870809e0802ae300c8fc806c080065b1344bc803608010250025908006112f24003c0800161804cc48070cdb474003e0814629003490804e73912c000c080285b0037f480221be1d8007e080bafd005e5c802608003f51201f080a808c000042c55109801685340980022080346900642c800603a218004a080033b0fd21c8046080033701a62880260801ec5144fc480160825543000270800c0800bb900a09880aa080184d0015bc805e235ea800a209101c700003c801e08008e9001e788054,
  0x83982700008c803417033400f2cd5610001c0800e2100af388092028f04004c08ab27700009c801e40ffe0001a080005305eb14805aa00bb8001c080082702cb80806e33487c0294080683f00f58481ea08112a5001128802c01e7f0000a0bbefc0050022124003c080124703f964812a060090013a0805dad00216480e408082d500c3ec806a08001df06d14080060748a400c608002c5007f38801e0a8aec0066086b699000120800802a6d0000c0800a130d20888024073550003c08013df005438804608c2bc0066dbe3a00024080152900a6c880720800a970075cc830e08020c3000dd8821c269860002e0934a4001408070c700058c803c080098f5acd6480040825073000da480b00ce66c001808956c500001c80040801a1100c564800c08001bb034f44801e0800c410ffff08032473d940040081735700018c8018042834008c0661040040,
  0x800d1300a110800c097398003c12a6200026080136d0035b48064080685d008d0c80747141cc00a0025bcc001e2800003826ea88002b6efcc001e0801d87032bb8805e080173302bddc806c03d014006208074e100659080a808000e30106008004664278018c0837c39000120823c3065380018b60368001e0805fd5006b8480180a1f240006906d40002e18020400b402d7bc00500800209a55bf4801c097e6c005408007e100318c801208107a1000d9880800e3098003406b2b000de08002a12a60cc80d4080755f00aedc80c408003c700cc24812e37f378006a05c5a40068080180700f64c8058080004708002a527f8950152bb253000e2080314b009b4c83320803ae10008388046923ae4001272c108000216742c004e08050c9003cc8803407e870000608000a308001c1026d9d002c08016b5002f5c80460802861004c2080447313d8001e,
  0x986e740080080241900323c802a080158f058fb8801658ce3c00ea08000679ef83880d402fad0000a035d5400260fbe7000f6d8f014000637e21800160802605004f8c801a080107b001c7880341cf4d002520d881c022e04de5000ba51c6fc00a408a8ac90000a4801e183bc8002401fd50002a138ddc027608000290800115085cf1007208003b9006a6c802208b9c800a2080005309bc1c801e080115921b62880d408bbdb7000020804218457c000a080078b00a2d880321dc074001e02e77800040800d010a75208020080006107bc20807204add4000c08001510b7b748046084bb4b00034880a408b25000224f5324003803fa7c0054085753900028c816001a1e4001e1b3e88004e08034d3002cf48006080100310041080363eda74000c0811ae500056480d208b998002a0a6e5e300000c807891cd04005a,
  0x806751007aa88022065f9400780802ccb00287480425b3560001e0800281012d2c802a01d910003c056e6800124c020c011c0805293018154802e01f0e001ca0800c91065d94800c0801a6900bcfc83782d60ec00ca080052701c890807249e9e40006080009577cb80808427baa8002a083a90700015c805008f2fc005408003970200cc800a08005cb22660880180804f810100f8802008018e500581880600803f3d000c08801c080021d6ffba080ce08076730025dc8012080011508002f9011fe1012c01caf8015a08002510eaf84802a038f40001e0817263001644800e01c528005e0800871065bd480ea08156a70001c88012080dfb7000b7c804a26afa0018a01fcbc01b209f5d91000008831c09a950005402e2a8004e740bbc00081d947c000a0800125105318802a0803f7d00047480263d9f58005401ed40006008000fb018c80803c03b758005e,
  0x80009705aa00803c172988002ab7e57c006409e867100000c807431f2d400520800fe90f1fe0802608006a300622c816c05c7cc00c006c594003c01c73400b00802ec303a0348036080417b00143880c608009052773548076080044301e7808122080bb9d00adfc8250081910b00216c807a6693280030083481700005880660800eb10019348054082e12700088c801008009f5289464806208338810000d08034080032b005dd8802c08304af0000b0806a0e735400cc082206100069c805c58de640004080075101016480a80807fc900066c80a899a6ec007208219a1000180803008058b500bbe0803e0807ea70044b480d6081d765000e28803201f5ec018c08131530000bc813013623c034a080027700e128803c04de90001c150e580006209184000e0409300016080107b0e9214805c0904ed900001c81140c577fb00000480f60808d23001f2880a808001df01fb98804236f2d40066,
  0x8002ab0165808046081dbbb0003848012080024148add0803e08002d7013394800a08000b30d50c0809008008bf005d608044080931f00c2088028091694b000048828813d5f8040e0801aa7043cbc81da08200f9000b88801a080821f0004b4801e08008e1043ec880240800b6f0eb1b08064085073d0001c88030097d5c30000188032082bebf0007dc801e06b72800340800089080009d1b8881000e020824008808029c301e0cc8012087e9b30000908050056c50001647f1fc00140999a4001808004d5002e9c801e107ab0000c080012508efa880040804ec1004ef0806e03179c005acf03e000302dbb4000a60800be90148748068080094900fdb4839a08003cb13f6b0804e0844d4001a03ae2000540804fd9003848806608016a9005a0484860800b230017e080100802b7b0036008056932fcc005e084dc09000048806606d68c003608011ef12b4608032080147104f7bc805e080082112c9c0801e080305b0027e48002,
  0x80e275005c1086141c7c08003a08003cb0c0d2c800c0849cc70001a48098a0b59c001e0815e350003108006524cb40036037bc8003a0800b1114db4c803e38cf7800600807fc30003f88072083219d0000ac80163cf2b8000e031c4c00164364d0001e080285b052cec802003076c00f60826dfb000268802e080063d55344c800608006d3171ba0802099f9e00030,
]

theorem S0 : RSFrame.seg 52065202000000 52065202998220 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004001115011550415155514414544504544515055554510515514544504145154455545545555145555155115555155555555055555515555545555554551555515555555545545545545555555555554555554555555555555555554555555555555555555555555555545555555555555555555545555555555555555555555555555555155555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065201991808 0x0 D0 8009 = true := by decide +kernel

theorem F : RSFrame.finOK 52065202000000 52065203000000 52065202998220 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004001115011550415155514414544504544515055554510515514544504145154455545545555145555155115555155555555055555515555545555554551555515555555545545545545555555555554555554555555555555555554555555555555555555555555555545555555555555555555545555555555555555555555555555555155555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065202 * 1000000 ≤ n → n < 52065203 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065202000000 52065201991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065202 <= b) (hhi : b < 52065203) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065202 52065203 RSData.cov b hb hlo hhi
