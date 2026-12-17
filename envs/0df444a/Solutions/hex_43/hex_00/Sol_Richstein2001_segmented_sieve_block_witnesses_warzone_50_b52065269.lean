-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065269
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:47:12.546498+00:00
-- url     : https://prove2.me/submissions/edb27a80-3406-45e5-98f2-638861675e97

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065269. Every even n in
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
  0x8228ef0008e8815e092c599000014813001c80c002c0862a3d000034807c1b525c001e08016af0239d08096080016702ceec8002080b107000b00801802cdb0002259d18c000808002dd02d2bc80040851b4b0000cc80a403c3c4000c08000b3080011901edad0016080059f27055880d401c940005a0815b1500130c802e64fd70006202d4b40064643f2c000209e7a0007c092061300001880f80800359008df882b226f19404060800115012dc8801a1455a4002e0800823049b488030332e38017a08046f900b0f48018100001d43f68c8036054888000c08704990000f0800cb30ec8006202fbac003c081752700204480220e1dc800380944a80046080260f007ddc8030db051c00020855e23000118800c08007eb004120802e080022302870480029d6fc0004808003fb2b9eb0808808e5711000060806eb17d54005a038cf000240806c650044789628,
  0x80dd39003230800a6cce3401a008006d9003374821a0aa29800b69f7b34005e08000674e35a0811c0aa54f1000008825608011a7004164809869ed4c00240805cd70076c4802a0c37d0004e8cc50c008419f03c0040080092f08d7ec80141e64fc00466c78a8004e08000830380ac80120801c8d03dab8802c13d78000280801aab0080d080aa6ad4c401ae327d800018080bb6d000210800e0800101baef74803008024b50007e48054029b3c004e022030004c092161b000018816eb6a54c00b00801e070008fc802208093550007c880420801a0301a25c805a08016cf0021c0800c080010d0169c8800c0825543000210801a08005c919c2c480040548f4006e080021d037808802e03bb1401ca0805e5700036880640829ad30000c081e208006bb02989c81120839be7000138815c080004930ada0801a1381f4005a081d66b001af8800c0800acf025c60801c70fa880048,
  0x8001eb06526080b40800b7b829e3881d20808803000e1c842e3a66b800280801cf30287288024026520000c082feaf00010880300800175010248802c1b8f300018087920007c51e0b800300803037002d788032080f8ff0053d4807608170ab002a7880ce0b5d0c0028acbfcc00080c9fd400160800e8f01443080540803b390011b880024d53dc016c0800af18875bc805008004b112e624808a0f9ff80034080205100c810809209ace0f0000148016080023b098fa0803008000a708f340812008154010003008042080099b272d848212080005308000590968a900d00802ea30020e8805616085c03ac304374001808010a50295bc80020800d81207f80801e9b67940054080161b0025dc80428da228001008008ad00d54880c608070390002348086025d60004c0275b80002080625f027fc4807066ef1c001a080475d00e050802a0844f270000dc8028025a1c000c080025702c4548092,
  0x15444000380821491000070801063fe700002080123700a4a4800608002f90085608046083f19100006c803c0801a11001014805a7e1d58004208000c71ddb1c803208041ab002b00812a080017b1bbcf480027674080072081c7fb0001b48024080028d02da9c801c0804643046074802003011c0040030054002c09772c001e01d5700010775b30000c080013700fca880b408007db085e30800c0ef778007403107005e608007731eb6f48186ac7ec8004202c2d400500801e4f0012bc800a29d6c00030086c3fd0000608002080026b0114ec802e080545500438080a239513c001406a3e4001e0806ee3001d7880581f9de8003203abc40030089682900009480d60c5e080020324b1800820e820c005630a598014a0800f67001c3480ae04b9c8006a035afc0018037464008a05c4c000a208007d3009294800e,
  0x80c88d0037b4803c0800647c2987c801c064eb4005006356c00c064481c009a0a8288016802c9b8002cb3a7d0000637c1740024052634000a08037f70016f8802a0803b9b0016a4801a080c86b0002608006cfdd4400723a9130005408005d10d9778801c081d923000ff0804402813800240800425080062b004a81000608000430f562c800c0807f4b00fd64802a080152501f68880a6080012508001df00f7bd00620878eb90000388126a2d1d4015c15539c007808012cd025ef48028266e5c01b808097a5000f8c807204dde0000409d43230000188108080222101cff88030046668000e080191b05650c803c080166f000acc80180800f0d01879c80043975fc0006918a50006008000d37d0a90800e176abc005202cf10003e0e7b24019808000b325678c85860803f5f00aa888018da3b68003c080011bad6910806e02ae2400060801ea10200988004,
  0x803c1705454c802a080144d036b10809808001b101244080060801bef002a4480cc08c284001c080025f4288a4801e0800049167b9880440813f07000460805408086b70002d881260825d65000284836a0804de103f798802408002513343b0803e028ce4001c0800503003c9c800e080247d00124080300800cf7298f60802207d07c00260800b2d002d10808208017e1010cec825a0333f8019e14f65c00a208000b50800551016419001809c137d000008800408044bd0491a0800c082668003e0c09d4008e0810499000570803603b814002a08013370121b0801808013df1d94c0828808035810113d081140bdcd8005c3070f0006c504e18003c0800dd3067780800a01aa24002c06cca4010c080675b000ec4801808005d13d5dbc8270682f5c02700806d4f00075c8048080275300b6c4803812cd0c008408004b101e8e4800a02d6f000260eb94c0012082f19b0000808060107b400042,
  0xa34d004c8080023b0fe1c08050080223902e3a0800408005e7006f78805c08001850cec20803001a2000004578508000608001a3011064802475c66c001a080092f026c5080780800ae73e55808040564c000054a1c9e80056080029503527c800a1f6e78009e083b42900065c800aa39ed8007408020650648a080ba0d75ac041a121d1800ee08011d1002b4480200800c9d0034cc800601e550000a0800e9b0168b4805a0800139128ce880180807a7d000c78801808005c99db43880320800463922e1480360808f4b007208800c08000f10279808054bb74b800540824a330000708076054c540180080bdeb001f4482f408008a5a02864801e02ec200110895f00003008000bf0bbb20800c0802755003a28804c231930016e08cfcd100006c8168074b5c00e607e008004e7a2acc002a13b96800100801db3008958804408003ad0134e080481c40300046,
  0x80a4ed00139c819c080b8eb0033b480666696c000e008047dd003a0080e2080187d00a0d4800e0800125013ca0800a0806bff007284800e88aa700064080051500c7f8808c081c2dd0002508064115b18002422ad0000c2080249b0eef54822c32339400500800607003514803c084e90700034c800403d05c004e078f7801580b3572b000008800408007cd030150806e08006a300a4d4803601b8480030192a580442111624015e656008009a080454100180c800e280bc8000a023d6c002c01b104000a08105e30001988096082c9b90000e4800c08400b1000084802608001af816278802a080044f0071a480220635d000d2092c10f00000c805c0303a40018a00a5c00ba0802ea5000f5081d45bb3e80106130344007a7fd1c80006b8c5d4004605e8f0007a0290cc000a049bd8002669748c00ea6e17b8010c,
  0x801b2302395881aa08009eb003dd4805008d19ff00001c800608dbaa9000028800c0801607009e30802444eac8000c03e210001204337c005485d02400f032108c001208004450f02808046021084000808010c90b5db4809a080077320dbd0805a6e1c54000c3d87d40168080090506b3c481020801697004ef0803208006b90027448010080179f1609bc80c808011a114f914800608076690009d080060a08e7f0000148048019c5400a208004a39c52908060213d100052b258c400300801d39001374834808000950800161298d95013881bae4000808034910041148018794fcc0006080021d00eb00801c0804dc90009488002080008308001510237bd00720dc8a0001808256670006d08028080004f252120800c0813f3f001c98800889bd38000c231860003a0800119080027701c8e5000e04a6b0004e0802905064514843608322b50001f880c2083249d0001fc807608053470008e880a803a4b80002,
  0x800e750015a0802e080061f42879c82d2692c6000300803085000b00802804b3900098903080012008000f1080017502714102f82c0490017608018d9000aac8076089a075000078805a029ff4000208006f700574080120803109036a9c803c0939f400760800c11019ab880a2080dccf00468c800c0802b33053814801e0800a7b1801208030080152b1f7340800e0808fd5008a1c805808049ab0390cc801ec0a128001a255b14001608000e9094098800e087b1550000d480b40c643c010808004cd003d94805429009c01c008af0c028a0d2028005e98d6b40090081fcdb0000cc801820badc03a808006cd006954800c0803aa901476c80024b99b0003ca373080024081006100215080065307bc00300801597026c6c8030074cd40040088781500008480d8101b5c00721b51f0006808d709f0000208004203da800260800b5d028b2c807209e2be70000088310,
  0x800fd31c4d18800c0812ca10000c0800e08fe23700002c8052080002b08000b378ca810098a939300010030f9001ce0802b3f09aefc838608013570020c8801c080090500fc30800c4c03f80030061c380020218e18009c0324e00028080031d027750804a0807dd50011ec801e5b1d40006c0a688800ea023a1c007608033070019f880f008eaf6d000048824602523c00685dca94000a0838edf0002e8802a080856f000384804414836c03400492b401bc08002390d1f7c801a08082f1001c70801c0d1a18000e582e3c00e20802b4f0013f8804208afcc000e14fc680078080e8e10006e88018086f2ad0001288012080c30700026c803008044450048c4800c080009508001c1042a7d0066080191b0d739080a8079f40003409f45f1000018807a01e614000a8c4f9000420804283000b04800208a748001008e65450000188020220e98000c08019930013d08078,
  0x80103f0030d0815a08018b918827480fc0806ef300d40481702ffc9c02aa0800b6f015cf08008080002f1c00c080840b2ce49000008801008055c90026288042080509300f90c804419b1cc004608000c708001751a02810290080258d0028608016530ebc006e0803b03022268803a07782c002439393c00aa0800dab008a08806c0805ffb000790808208048ef000984816a12ee48003607433c00180bb5f40028080151f05bd6480de01dcd000240802773001428804e33411c00324f6088001008017330498a8801a081cdf30001f480302340d401ce080042708211883d2741754002e0800abd5e8d38803003e268003c082e417000480809c08002e709b8f8800602e4ac004e8c4ae0001e08005a700629480320800083052400803a0c1d7c001208000978e6518800eb89acc0046255540000801991000280800e210938a08032080061f007b34801c080b3110045b48036,
  0x246240080083799100008c80120824d0700056880180800065af383881600cbfb801c80802861008e088014083091f000050803a2e92cc000e08016752f40a0812c09092800460830e690006fc81f40801d3506f45481920800e9506ea1083a008002e7080052700bc11007a04a26c0010080121d05b734802c080648d009f34800aa9cd700080082ffbd000170806429e24800303ffc780014134de000404550a0003c0801369016038807e0800e5d0017ac802a0821c53000228804447c9300012080010d01d8248034080006d08001b10c876d00680ccab9f000004807e080099b0f6658805a0db254002808006fb087a1480080861ecd00005c800c2c996c000a083f8dd000168801e24fc0c00300b7f3c000c0a89e400e60e9138012c0d9760020808002b3048b7080c65e66ec0014150154001e51a8a000180810e070001108016071424006003a0d4004a,
  0x80075712f3e480320800c0b07f538804c91a0a00032080102104d24c806c08000c508000e307447d002a08016a9000cd080a8059180002208136f100180c80440811f750026d48028b23be400547e015c002c40cd3c00dc1f697400aa1d84c8013c0800dd3083e2081b60aeec400a802bd0400860805a8500077880060802b7b075cec816208a1c170000388376080014b57acec80f8095ca1f00001c800608019810b82a0800a080004f08006170729cd000e080017b00f2f080040800095035b68806c080064d00d6b0806608718c0044076b7400d00802ea3009cfc8038021e8c001008068e100704480620804bcb0411c88006d2ea440012080d715002798803c080f409001f6080963dddd4012a03156004bc120498005620c6ec001008021af00183c80a40729c4001049251c00260da8e8006c5ed5d0000a083ddb700021c801208000e5012f78803c08003b30133e08072,
  0x803ca7046c8c805aa18d28000c080004f08000ad4704f1008634f39400dc02aa7402b80800175441d448018944d84001a080065b71ea08806c081cc31000a60802e9f492c00240b3844001e0800067080025703b4c1003e01990c00066a17080060575c48006008003f10056688046080b2f9003624800eb73710003c2c0378005a0700cc008806fb94000e7152e8006c80ac2000780807a57000250822801cd60009c0601580016081e8650012e4802a08046c70052688044080bb690017e0801e09bc1400e8081a7d3000174805a0340e000d86ba03000fe0db4b4002427257c000a5e369800c008013370331c880303a45f800321959740028bb3dac0062031640032e10f65c018608038530014e881aa081b331000abc807a0801223052d508018157be00024067c28001c0822600042,
  0x698040050080170f02619480f60816add00088080d823d010010c08004cd01d658806c08000350800095818ee100180800067023fd080320832ecd000664801c2938ec00320835e4b00013080c60801ddb08e27481840834171000354803c080049d016fd4802c0801df5000e84801c080410b0003fc801e0800823010e7880481895b8004417fd40016c1f1bc802d8080511100a5b880c00800443186c88803a15374400503974bc004e08240f70005c880040801ecb013e00807e35145c003c5957f4000cc533dc00ec0804fd900061c80420801645000a88803cd6082000d20801079003e148010080177b011ea48030080022315c63c80606865d400261e0fd000ba04d354017e0800419010e008282830754035408004c116f25480500226e40028080064904d7848012080b6a5000540801a7e2234001e01ac50002a080035b008084807204fce8002408000ef5bda10803a,
  0x3b5c000120281840016080035b017df080381b9e00001c0804be300ac98800608c964f00006c802408004eb0dbf24802c080040f03211c801205ebe80046080543b003414805c0801537003cec801c0800fa7001e84802a042bb8000e08011470b6a648054a701ec002e080019900ce5880de08012b505c01c80aa08c9b2900002880340803533060b7080481aa60000ea08007db0800841001d650162143838031e08000fb08001eb03f69d034a285608000c02e480002408007cf03b58880180806bff01c52880180800acf01cfb880b4080006d1f5910800408b1c7f00001880260808c9f0002bc801e2251a0005405e7a8001008078dd000528808a0bdabc0024111d1400380257740142076f08001e166a7c004e231630001408083e9000c58803c08004a900e33080040800859001c68806e078d3c00760807ef700fd80804e080057713e35480c608009ef0104b880ae2753f40078,
  0x8008bf8aa16c8036080035504c000802275a614009e08023c500118080522ea85c005aaa9f280006d9fc44033e1f56e0000401d4d8007808028f70005b8801424448000cac2b8540018090684001a08021350cd8c8803605ccb4001e08001071c86a0801693105c001e0807861001068802a023a9c001208000fb1ad600802c0803d1b002618810803b9d80010099ac59000018808608000e5057e3c8036080082908860080e20806c8f005ae4824ec8efa000540801b230a4a08801208f9a2b000014802802612400080d1e040040abb6040024080020901c914801802007c006c080040900e2a4804a3e1550006c0830e890000e880760800f075cab34803208005110083188058422b68011001c1d8042408010e7008f708066080309105b17c801ac0097000520800f0b0021fc800202277802144fd10001e83346100138,
  0x8ff93800040806e770011a0802008046010055a0801c08007cf004de8800c08031d50004b0802c080028da152c880240345d0007c01b4c8005608000436059b4801209c35800460809c9d0057b4805c317edc001208005ab002fc080280800ae516f6b0804a0800b2d0eb31c847a081ed2100086881ce0802fcf00231482e8381efc00060c7970003a146afc00062d5c70000608016f9058d048012061740004a5194ac001008a83670000248018080080f060ce480020b3f131000008802251b2a4001e0ea048000c03da40002a080048b080065b003b3500620802b130011a880040800fb300bfa08036242fc400240803f650005f4814608027d10811a08016082cad7000a44800206e89000962e736c00101dd7ec003e01b578008e0a11d0500000c8014080042705cee4801c08142b1000354800c05bdf4001e178bd8004267050c0338d60fe4021c,
  0x80597b0150bc8042080023948e78080c408001859aada880140803f7d000410808e03c264000c0a68fc001e0800d010031e0807e01d04c007208077e9009480801e3cfa2c00420800ab501554081f4080112d005618833c0fa42003700d848000682973b0003a080019900be8c800808005650e33448046080202704ec60803c0800b1531f2a8800c07341000120800e3505aedc80143a496c0084080085f1b9a5480468abd30001e08009a9007a94801801cefc001e081fdad00085880504df9d8000408001e7090ea0800c080003506100880122013e4000ebf69c80052099cc8500002480620b5c600066958f34008201d61003605e18b003ea080004f0c0e04823a020d78001e08006ad05cbd48014aac24c000c088167900013c801e080034701985080060f1aec008e0801bd100151880120801bd702151c803208003fd07c8e08006d1fa2c0096,
  0xaf920003c08015970051a8802408001a308001fd01392100803b5d600046080103f31ca4c80180803ffd02712c80203d99dc008808006070d4bd48174080649300e46c81380801e4d0014ac81080805a850011f4815601e78005165e6b9c00060800593004ff880a40811677004400800a08009a3002a0c801a08008330313b8800408057a900efd0801a07bc1c007e083d01900068080120849b1300025c8012b92288000a080b2bd0003fc803e0803ba7001348800c01e11000049ae498002c0816a89000790808824402000ba0fab6c003808193bd000104801808001c900bf5c804e08074e70085d081500736300034080363b065ce8806e1c576403cc08017f300efb483a80805b2500d5bc802a2014d000762598fc009208001a307d6c0800401c7e8005a02fb2c000e0800cb30026d8803a08049e50004ec802601b718000a080158f000edc80240827e0900024c80960868d37000120800e,
  0x801b9d00a6c88086256204001008a7a400062c79c000540800db701e558821608050b700bc04831272ca9800380800ce5186998814e08032e9000d74801e0402000002589fe4000c075bb4001205cbc00058080061113527080320802b4b002fd480f03240340054504db40006032e48016c423540008025274000300738a0005422ffb8003405d2d00024756318003c03aa70001408000b321455880160814c5f0000fc801e01f980006c08000e32b0548806e0e638402ee08048a100bef0830c080008b10b7d88108080863f00032880f63c454c00040476c40026080038b0050a8801c0800241013830803208000e3080010f115ea500640800bb707e75c800808027c5002294800a08004810ba000800c08001f3b71d58804e08029750c9ec48006751a4000606b7d80000e0c6076f00000480040800053cefb14806e08ee800010,
  0x806d39001ea880ea080089f01d304800c080009508ffc480180800a1f88cadc8014c3c57400180354ec000c080c6850079c4804e08190cf000ce0803008177c7001b80803008d9433000020804208052bb00187c80100800e7507740c8002080006b06cc68802a0801a8900370c80cc02944403e229578800bc080bae3004330823e2863d4005601eed8008a13c5ac007e08037f700126880d6080025901338c801a0813b29000e08801c080010701cb00800609e739d00000c8066080000b5f2b488014075800003608381430004dc801e034b880004080eb850001b0805a0800e4b001a4c8002026b880018164fc80018080016106660880160800493b4821480544e9dec000e10887800f6034c94004c0800617013164814407233c0008080403f00c0d48012080025908ba38805a0808e7900e59c80760dd598000208002411658b4802a080041b0039b0802401f6b8000608ba42500004c8022,
  0x800a7b174364801c0810843000fcc802a0800013202ec0806e481534000a0800e9b013a1080141905280064020b20002c080024111e32881ae082ce6d0002dc80780416ac00720400c8000c08053f3000b4080320800b6faaa6f4801c14763c00484afb8c075006612c001e08030e5002ef88008078c0800a2085094000a0800407381150802008182330000d080060217dc004e0804dcf0043e8800a08564a300006c80380801163092d1480182479c4007008007bb01de5c80c60906a801aa0806fe9009c9c800806b69c0012129940001808001eb029cf08012069f04000c5282b400280861a9f0000fc8044107af40030083026500076c80a2c9ba68000ccef5c00078038ab0000608915c002208000e901170080607af1c000a401d288016829481801622cd88400ac08002ab4e906c80f03a90bc0012,
  0xe35bc002c15b384001008003b9d2dc14802a0803e290357d88008080007108000df030e09005408051a700031080060a920400a00567fc001201dca0002c08003fd006d48801003bb98007e0800517b63f7c80e6054520001008013c33b7900800e08046d50115b48324020f2402f403f26c004214bdb0003c080006b0e639880280800025080014b185f8900363cf9cc003c04a91c0018080f23300036c8018083a20d0003cc8098c8ff0c00e208000c5058110801e0800935455c7c800208009f500ad50801608001370553ec80060805ba3011f58803c08003a11ae140801808204cb000630807e080017b019b54807a087ad0d000020812005956002ac0802813089e4882e2044f44004808001d300dec4804008000ef08001a50785f50006083fdf30002b88080080004908000df0976d9001609997c3000024813208001390206e88012080056502d57c80200800e5d00256c800a0804541000d20800c08056330005588006080130d0cdb848098,
  0x177e380064080aea7003660802c0800b1b001bc8801c0800035080060d0610b10002080594500584c802e0826f030000f0809008005c9022410802c0818b1d000b4880222ba40c01d60800c0b02d418806002f798034e08008e94a2cf480400d91f4000602b860002408003b31f1e68801250b314000e44a38800660266b4003a0805261010ea8800ca1634000240caff8003008089b3003768801e96b55c009618d4d0006016a550003808007735f6e0081305761e000860bf3a43000004800617d5a8002e08017090d2834800c35742c002408060790002c480180ecc1c00fc06111c0018080042d005cac800e0734f8000c0802a65004340800a080d783000144802608a145300002080a20800c83015fd4802e0800017080007f0c33c1008ab599d4016a0818bf300084881a8080103f0bd1f880c608006a100a02c805c0827df900007480763be1e80212080080f1283fc82b0,
  0x1d27c000409fadef00000c80ae0800373a3c770802a081355900056480502ee1040292bbf578020c081ed630002c08030080003506d2e0800a08018fd005d848012080bd1d00ac688092080085d008b7c80760800773502f38800c0800dfd007380800e1a788c0072083884f000080800a080b3450017c480389a8574015048431c004e0806295001fc080060804b31004a3c80e208000ef08001df0832b101220887bc011e08000431aed70801208000bf08001e701c10500660804bad0007808020a3c8400066080b11d000cec80640800ceb2f9d0c812c6062f404222228f00066082418d0003bc80040d278c001496a87400540e74ac004c080ebdf00057c80562856f8001c08002cf0074d0807a02a3ac00100807ded0015cc800205b9d80046080006b08000c53b07250014033b240370080325902a174801414043400820813d9300130880260800f0d323c3c805819b924000e051d00006c,
  0x89da74002425bb040050020fb40042020338002208035bd0280a4805408005810d47cc80060846000122b0f96c008e0800115196fe080d49a9378001e518f1400fc0831147000164823e3f5388010e71744400fe08001cf0a669080600800503004cf08010080038b004ef08030080bc1d000630802a080e0b900011480060fc2100018080cc410020a0800e081af7b000484802e51814801a024a0180106080176317616c81740853ef7000174800e08413290003888048080316d0075f88022080183700150c8014060c04008808005d1002f1c801408038b700aba482320802ba3001500808c081a7a90002d880600eb7480024023ea0002e08001c91984bc80cc08168c10004d4803808001cf153b8c8028081c03d0014dc80486376ec001408005990c6d3c83dc0895bc00de080003b1fb60080b06cd5a0002e5ea904001a4c60d00012080ef630008ec800c,
  0x800ef90116048026080031308003a1008f81000c38a508002808014b70a6de8800ea9597400d6080046904abb081ca0c5fe4044a01a85800049a19a000300800167d5444080720e3004001a080005908000c526b629003a081e0400ba0894c001b82a61d0004e0804d8300038c8016084cadd000138804e036e1c00b0080467f03274c80040b72ac004814241c000e4826d800240583d0003c050638000a14810400144096040088066f6c005008443210001cc801c08006fd2b4f4c80b608036230363088022080149907ee7c801e2c287800060800773884c94804e083fb77000060801a01dd5c008808253c02fab50b4802060a751c0310d7741401700807621000f2c80060894d0002831a6400020081387f003e80800c080033508004430066b9000a080031d032dcc801e081177f000f1880020b06d400046d63140054,
  0xf39300020191e70003408000bf03a428803c01b150004e08046330080f48066099ef8f0000188014120ee0004e09b2fc00f039ff4c004e0eaf38003608080ff00b5b480d608001cd2583f080380823fd10002c0802e08000e50122dc80326000002b50400c0220564840008028bc4002e088427d000090801e18be44002a100001326e4408036080082305976c80a80942b1d00000c804e68bed800c608001b713a87481562a0d5005d00fd1d00032028124004859833c00040e9a6c00141cc66c001c0811821000bac800811fc9c003c463dcc008a0abe62b0000088010026ad800a4080004708001672ef9d100c0251930000a01a2d4004a0fcd180024080009508001f30238c1006c02f07800041b4920004402d3e8003008079ff00503880062d712c00ae01f750005408008cb2caaa88058080026b15e6b88036,
  0x2394d0006008001610527b08064080008b08001af049ea900e40801a6b0161a080145273480042080020900895480720801eef00a3308054081c48d001a78802e01d9c40032136d18005208009770197948050026fd400162379d800d210ddcc00d40803b53001dcc81c04d0f64025e0807f630150f0805c080002906402880540803b5f00cc5080dc02f17800080615c8005a080203302b9cc800a169200000c080016f011808801808016e10083e8805a04791c00c2c5078000a610797c009c080139f00413481be027380000c080a8e50008188030067f48010e081afe900015480ea57a2f802c20800419015234802a080026b17fdc0800c39ed7800a402182000340804c1b001ab88012080047f024d5c802a0429000032080012503c76c80468d6d50011a080025701cd948056080098f02621080ae104a3402f40429c40228a3744c0046,
  0x37f36000c4136cc8013806844800d40803059089a40802a27485c003c6b2f0c001005c88c000c080178d2ac32480420886927000048802408000a708000b3033391001208bdb090000248074080118101e46c8106080015b080020b00eda900e615d6dc03460802e7f076c808092080307d0060d4806c05e82c0048080103f00aa9c8042cdf550003606f53c001c18ffe4000c0804c9900054c805a08000e5080033506d501001a080070904174480ca080006d080035b08fbc900060ab187300000c801a23e7c8000a08006df0ac05c80a408036af002f74830c5f00e4005208107770001e0804ea58094001e0800a81071718800621bae400300800d3f059e4481220865d4900003880c4080043f07881081a015b6500226080096b0d64948012337da000300803fd3005dc0801208022e505f61c803e08002bd00b0e0803008021f5001ac08040080004908000592af5410044058e58010651735c001e1c3e300020,
  0x109d04000c347a6c0026081c9750003e0800603c0d4003c080076d114674800a265b18001e37f95c00421ec4f80042080023b0080348102d66d40007203d4ac000208072cd0021c880220800b1561857c802c02053c013808002f50e0b9c80dc0801e1701e69c805a080020b023d60807e0807f1300722480cc08005b313b24c8102080109155fd2883304ae9c801d008013ff00120880d00801a03043a58806808000970ffcb880420810e47000514805a08006ad1c3ea080522ed514005c084c31900011c801e08008051d7f88804018f2e800600446b8001408086a7000520802e7fb80400020800a316e1bc080242814f800640800527003ff0801e082ca8f00078c803c8122140054080005908001df0e070d00440804e9b006b6c8054091aec0306d647f801260809cc1000704804e187f9000700803a31000e70805a08066f50018b4800608798490000908084080016700b0b880d4,
  0x80a5dd0064c080305631a0001c31f8780002087e37f0001048040080b3f90003cc80600806c2b0069b4803008030a300fa74811408000ad01aa0c81684dabdc008601ed0000d6080187f04b48c82188a234400ea080059902e3d0801e0be2a4d000004800a152d00000626aa74003e080259d00ee488016083fab7000174800c7bcb94004a0800191009860804251c554040e080180708b70081de08024bb03f87c801208082430016e080781a7e10005c080503f005de880120810ca9000a4c800c08018d700652c8084028fc4004201c8d00034080f8dd0002588048279fa8003008004e103ff48802a080007f05d75c807e08ac6fd000018801408071c90009208046080025705298c808408026690281f4801430703c0022080006108001af06aaa101dc127988001c0803277004e3085240dde4801980b0993d00000880060805f990036d4802e0802ccf0028b0800e05336c004608008c300b9b88072,
  0x8002930513b48026066ab8000a08044db0364ec80120800d3d2e3dd0806201eb9c00642340e40246098418020008018eb057988800c0800d2d016100804e08023950041fc801c08028df0016bc804408007091ff20480060b04c5500000880ea10961c00d2080017b3325a0815a0801115057f24801e057150001808008e90093008036d3233c0080a6069400f0085e237000244812a17d420006608003fd00fdd48012080020950949080600c17d00006080006b0380f480080802b7b00070480100800e7d021c6c800667207801580803b2100042880a8089528d00003880f0081d131000f08800c08001cf009d108360074a70001002619000c80814c6f000d00805836f9900060794a9000062b53fc00122cec2000960810ba90004d480380f77a4006608000e504fe9880ca096315100000c808c032cb4009406c624008a1e18f00020083b2f30000508048,
  0x801d99002fa4802e0800fd90183908066080264b0017ac804a08004c101f2508006031d4400d616eb280104087e9002020800821d5191480f0301014001a056a38001239daec000a080013d031620801e2c9f1c0044084de9d0003d480460800313187b3080840801eef003d9880420807c190002c4800c080063d2b4094803e0715d001180800089047e80810202c1b4011a0800b93032fb880e64309fc015c32f1a40016080c25d000a38803e370fc4002493ef54001e0802b6f0669b880c0085b58007008118610001c88056080f7e700026c805808011a70016d48032080ca39002078802ac6ef6c005808005510992c48020080f6eb0007e4807208104cb000110802208009c70086ac8066080004908000c5350ac10002080146f0019cc80881b3bac03ec3b8aec0016081743700097880600804ea1000438802c362a50001e2e30fc009408075f5019fbc80020a9e3800fa,
  0x8001e7080050300c3710004080492b0017b8800e063ea400a60800125020a60806608006f102943c8018a7d7a4005408000bf2c0dfc8218085b37500010c80060801f97002440803c092e7800de080291100106c80a83c8e94007c08018eb01da0c801edb8fb800ba0800409b14464802a08399250000c0807a070484004e09bff2f0000108034081dd5f000768837a0801c2b0158b481180d15140006080224b0df90880ea0624cc001a6583d0001e066cc400124e06500004080022d01039880080801159001b58804608002f501953c80620cf39800340801073018ba0803202f5e401c00800c4100291c8264080185500434480140802c9f01b1fc8018217394005e080b7550068a0802c080112d03762880343f0ba0001408006554270d8801c080b82d000480800808008711cac50800a08003d7274fd480080625cc00701f9014015e080033d00fb9084382218c000040393180026,
  0x83506f0000c080481010d0004808124b1001f20800c77617800420807a9f00e40c80140805cc3006d4c801c4cd4e4000cc1ed8c00bc08003c70a192c800a080055700d80080540b01780044080299b043fd0815c604cd80318095c6f700002880ac080023302a69080480800b7b6114008090100002bd2ac20800608008ef0055bc80726129300002083598900017c800c045874004c08a95ef00006c8066080083309f330803c0802fcf04bac88122054d94031604b258002048f458003c08003ad014110800686b5c400341354d4000e124f4000282fb950003c0800095023b98804a080d48100059c808e08000c708002390440e904506adc5800326b0cd4004001eb6400c2080008b01cf40804e0b0414001c0800a6101c80c80b408079390011dc80560800e4b00518880300800acf002278802a1b820c010c08000d303f114800808004fd0c3104801e0800b5759b6408018,
  0x801d4b00a0a88072080107900514481c034676400189a8e34003208005ad6f8d1080280802add001aa0802c081aac50000e8800a280000734e744800c080cd25000c6c801203c138000c74202000bc36480800be080e20300771c810a08013370136d8832805ddc8003e0801d890c54ec81660801253027cc080d808b6c2d000090807a0816ee3000244801208133010009c880547bda300052026f1c001a080246b001f1880780733e8014e080e97b00444c80e64481e00022082b7b700015c80360810f19000930801a320d4c000c14341c0058a0ec6c01380806703000474801e0b34480084080e71f005040809e490ebc001208003d70066e0806a0bbe9c000e0800059062690800c090c68002a0813283002df48382058980007a083e3cf000044808413d11c003a08023e30008108080761a10009002c4100270080163d003fd080240800eed03ec988004,
  0x80025f732d6c804c02a42c006c081e5bd0000cc802008015970015f4814208012c1001c688042080214f0007d4800c0b4294001476d48c00a203c59001f60814ab30006b48218038a0400289746f40002079d20001607d994005408106c90009548018080646700027c804e08000613e724080440800ed51a0d2880280831a2d000048803224d9cc0070030d2c0050057f1c028e93ed280262081aaad00093c801a08002a508006d9009471001208016e1125ef480160820407000d208014080026500b10880ca080157d00345c8002a3efa00090080059500bfc0804c080af570079c880ba43f38c008408016cf00132c806689f460009c084c963000168801401bd0000f0081cf99000aa080520492fc0002052268001801e0b8004008016a905c44880080802c0906263881c6d9b3240006c7ede0001e0903def00003c80d20801d1b0012c080140403a80198,
  0x8b231500002480840800af30059c4800e031fd00036022acc00060a00a73000008801c08034d30033c080320a6a8c003c082714f00047c801e03cd580024437b600010081467b001ec0809208f6d7b00001480160805d31016890801e1f0a34001e126f78005c0819ab7000f4081300802629006a2084b008000110800241264901032a08002f9004fbc8006026a60001808008dd009570802a080232702970c80020800aed0018f8800c080049d22a800806008000c7038540808a01bbb4005205aac8001408064430006e0800401e588000e0d5e5400062dc9b000b40804c0d02f8188024a20080002208011d102a11480ba0807e2f0009d8801e080062b00279c8018510894003c05244c00b404ec54001a0800ac10024b88012ba4c9c0052080000d0800029386581001408730db00002880900800e7d00371880120804d050042d4823a0804d95004ae0818c10000e5150e38807008008cb020328800e,
  0x801625000a9c800a080002f3066608006080006b059ba4804262d9900038080028d1b94a0805a08311a10008fc804e0800c310125b08052080130d01827c80260802eb100052080041922b800502de6180030084eabd0002a8801e0801a7d06546483900c42c401e6080017b080017f00de1104f80809e9500208080160ac62c00068af0a80014080102b0048e08070080009d08001cd0bbbc1000c054f180074080075700d6c0801008164f50029a08008080001f080003d319c31003010d470001c0ef8c8002408240d9000150801808000ad05c40080180810be50009f0801a0fedf4000c0acc9c00340a01f3500000c806e080031d135d40801c768108000e08592f100025c802e37dbb0000c08021dd0472c8803809a19800e8046938005c080404300038083b8080028d06525080bc0800527131c988282033a9401f00803f670051cc8020034d5c00306e189c000a080010f37140080540800df3004c088162,
  0x25494400fc0825d2f0007fc831e0837e8b00018883285011080008080fe030000e8809a0801e130d521c801a0807f13009e90801628350c0020c47a64002a080157f0100d0801e080146b00b7ec801e08066290005f8800a234f84001208010fd037d4080985bc09000360803a270132948046080038b1c3218801a08029e90028e4800406a56c001e081fef70004208018080a2470099908030aaf190002a0805e690027cc803c08000ef00fb64800605f2380066082c3dd000564809008008dd0964a482163b3e20029a08107ef000e7c80147001cc00060803f0d002828801c0acb000036080f257000fe48024080560f00069c80146356d4009c310ce400240802683002fe48144080385700119c811e03dc20030e080015b08001f70243dd00240800e351ce44c800410a37c00200803127049a74801c08011d7004b6c8042088f9800320355c400040217d4001e6e1b70006e,
  0x53aa0c00c0ac7a64015c01a98c003406d92c000608001fd65526080240801f0d0013088072d9e804001e0805c0f011b68802a08065a50005dc806810b50c004c361b54001803bb440014080565d007484804c0800f17002454803e2a509000286819000042081394f000dbc80064802d0010a06bd1400e40214cc03f608652f30000688046313914003c413844006c0a47cc003011094c001a0ddf0801da1d67f401189bcfdc01dc080011b4bcc8c800a1ac5c8008603e2dc009c0802e3300aa548028080074f059a6c8054d302b4001a03bf18003a0803a5b003dd48032795dc0001c08018d71f7b3880680801087004a68804c08004550e0a6080304b054000200804205000a008016cb28cc009e0800c4102c948809a08000e530d764808c1d9324015c0929f3b00004480a81b0c74000c,
  0x6d1a9c000201b22000100802f41001a40804a080043f00af6c801c080129703981c801a0854c000360801231378a6c805a080b9930007a0800a0834f43000264800c10650c0014080149f00100c804e7e9d10004608605510000fc80bc0cbb9c007c4c0fbc001e0800139080015105e8d9003008009a90087a8802a080020b01b0b4827e0815e3b000868802441cd80005281e7b40066037a100002080116f001bc480c408001b108001df04c46500a29bbec00146064abc00182b21dc004e0800049080025904daf900222ba334003c095d5df00000c804e080003d080007f4d313100b00536f002b802a8c0016e21ea44001cd1b944000c04536c00620e7a10002a02b08400041313c4006c0804bad00246c80200905cc001c08003d1008bbc805a08d6f9d000030806c180000d3c90d8819e4f3a64005408000950b3b5c8068094d5c0264080b47700436481c8,
  0x800c8903f0508010080010f013830805a080abd300210c81520800419279698804608029ab05595c801e9dd7f0003e080b9e700035c8102027230003608039bb0021bc801008003fd00a1948066080015d04549880087b0b780054080387100446086700800511018d80800c01e2e80002081a93f000e5c8058186f2400a2080008b0e823080500802ae3006c10804608008ad632ea48012080364f0011a0808a0800257011e2c805008022db001f0480d6028d400012411384001abcb348000a0809bcb00d6448042309f90002c0800859002308802acac40c00660802753002cf8802e08029bf016e0c801a0809a8b009c58801c115a100084080075500427880740f172000364948e40012b30ed002d608019b10013cc800a019ef0069e1526a4000a08007cf015300806608034690385d48050080091d102a4c8004080139104422c8018080152b011ba480060849f030000308006081110b0004bc8030,
  0x804d29000334803408002771f60a480020a153fb0000108022080006126cf04800619e78000900800abd0016e080b0080280300ee00803a6ef904003c0a94f7700000c807e0805c1d00cb8882de04a35400780832a5300022c81780840f2d00053480ecc5aa9c022c0800359012804803207721800280fe71800440867d00028100001f112a40802c022e88001c08000c70667b08002081a16d0000a4801608004bd011a00802c08013c3007268816c9bab70011accc8f400360804c150009308002591c1c00160800043080055d0948010014020bb8009c08111bf00016080ea40f15400061d9540006a099dec0006080e663006720800e0625540012025f6002c40977b2300002883b81ca7a8002a0800af30022a4802408002f9005e748048080298f0030e4801e0803e05011340808022bdc000182aa790000a032c7c00501f52ec0094080013d00c3e48002,
  0xb5bc000b0080090501b5e080400b6520003e080011b080016702dbcd0054080130d004a8c80220800c8902563880d808f118013408089b9001460803008004090e420080fa0801a35037e2481ee04e710030c0800bc3003ad8800408005c9005430807a0800dc90ac6fc802211b8780044024370001c082e62d0008e88008ce1ed800100e0ce8000e080181d002fcc807c080071359025c809c08000473d77e480380800d850013cc8076080fc7900024080a20bdad4001208001f7080022300c7f900e61729e40076080025135cbe0846e7758fc029408432400240801cb7000d5c803e08024a1000878800c081001b00074080180a399ab00001080780726e0007008315d90003c0805c08000ad08000f10423690006320d14000622555000300804603000d30803a080adcb003a5c802a080426100058880320800551005224800608006a300dca880ae0811ed900020c803002e23400b208020ef039df8800e077a640030,
  0x80005906d2f080120800bb701c05c8030bf423400140e407c002e08225d900031880680357e800ca395cc403560800503358318826a02270c01b008077b900027480060806c73000668801c08000351345808020120340001c08002ef189a08804808003fd0f877880180447a8003c08605e10000308036121044000e025958002e08000ad1319ac800214b74800120a5e2c002e385e4800180889e910000d880422609ac0074bf2f8401680802c41009d6c80ae0f1f60002e080b62900731480441d2b5c0046080026909fb70802a0800fb502da14865c0801241004f6c802201f7a0005caae2080064080094387e7608036355614000606931800540800be90123c0810a0819c3d0004f4803a081a4a7000fa8803c080009508002e3018fc100029b9084003621db1000600c5650002e08013c30209f4800c08006bb2086ec8032130b68013c,
  0x80013d02172c80f835f02403fa08002a52e399880326676dc00840b9f2b30000048082080f499003df88012080026500c684802c08069650173148010101814001808573970000fc80120800b2d007f688044080a4ad000190809a206b2c001e09e1000054879e88001a03944c007c080431f035574803608002f508004690180c10030080048b2fb020802ac2f67c027c11fab4000e080060d0265a8804222dd04005a0ebe40002a080100322c4b480a006cf0c000e080096b07db1080603ddab00040080019914ae7081460ac3b40294080046904aca4805e986be0011c3b478801426d6974000c08002cf08008bd0055a50056035ae0002e0806601009864806c0876fdb0000cc80960801d3f0df68080020800293005f0c80307670440006084d65d0003b0807208392930005cc80120802443013cb880ca04c2e4004e083e58b000258810412eb70012409e99d3000018803c,
  0x71148006c289560001408005270fa988805255356c006001c26c024e08010f10d0898801e081fdf900034c8034254964001e08001eb080045d0244c900480807091000b88805008037f10004b880d2084d2810001b480d0cd7e2c01e00820f6b0001a480720825feb0000c0808c0867b9d0000f88046080a27d000f24801e080004f43d2208026086a0430001dc8010a098b4008c080363b00460c81240800d8b0af08c80c6b8f4b8002c084583900025080be080ff0d0027cc8002080006d080007f0e3091004c080058f038388803e0800445189ac480060805db9001b7080100802fb308cdf080421edc8c00800aeb6c0034080258d09bc1c828e080139d02a588811c08005cf055ab08064d64cb8002a0800b296e1b1c80080800bf50021c480180802e5b0b411c80d8080075748ca7c804c081126900015c801808159cb002e44801a080179b00713880640801d7b0007e0801a0833521000064805a5a0848000c09ad2e700002080460619ec000c,
  0x36f168000e080191b037c6480b448a9c4021c21ef3c012607b1000226081267100018c80f60a9098003208018430057a48004080021d0127ec8032080d4e3000b78803c08136f90003808028053130003004fbf00068021e00001008583010001e0803c080009d03b088804808003a92087e8808c42c740018402e248000e081f04b0009bc80060801933228cb0803c080038b0159288016080023902424c80260800a31012520803408019db16b7988080067228002808001d300d458804818bfb8015616b11404e6080043f0092a0801ab2051c001c084894005002e7cc00062ff3180078124bf8002e084fbb50000cc8038080a60d006694802a408538004e080017b08005bf00efed001ccacd34006828fd74000a080004f49080080843f601800ba08032b700ee5c80960ce2980068082d35f0000b8814a09da2401d404ab9c000a,
  0x81c1bd00035080100803fe9023eb0803ec0356c001208017e90054b0803608058c100e4ec802e0804b65000ac8803602e56c0038080008913f394800412060c000808036f70005cc800a39f900000808ac88f00005080540a3658000a0af5cc009c21393c00c0081387f000e34801e08002231c71c0801e0817ee10000cc806616f42800061d2e3c00d418549400060871581000068802e0802d4300339c81820800c070dbb7883600800257459658803a32e4f4001a08001cd00ff10802808013ed0820e080ae080494500084c801e08039e5062a78804e08017b304f0ec808a0800985004548801e03b88c005003edac00700d247401d00800a9900154c80280801b7f053b2c80263f8120003008002e7035d4080121ebfbc000a0908efb00001880cc1186b00066a27af400060508980018726a380068038308000c1b1c000058081302b0006f08024,
  0x802ac5033ae883cc0800ab5005e6081da08b271500001c802e080652f00357080aa085e3af00006480be08009050fff00800c080031d0bc80880240805d9500732080240617e80038080451100f3e8801c08015c50331b0800e08001b1249034803a100001fa5e2e0800207e1b400480837bd300022480d008000ef54866480082f2984006408b59c004a0800125686380802819071001040262a8004601d12403420800065030be883a20804bd90194ac8048342e34000c54f7ec000208000bf08002dd08cdf90102082cd9d0006648064080a427000c0c806c504dbc000e08116ad0001a8801c08018b9077e508008084da000780848500016224a3c002a20949000bc0801253005ab8801e9dcd14000a081aeb50004c88044181d20001e082772100053c8012429e0000340827571000ac8804403be9000e208027d100ef94837a0807d9f00111882ca043e5c00400699b4025a,
  0x114a58000c021a9000220304a400182a96fc001203c708004e1307ac002c1c67ec00245285cc00c008721990000dc80369a33d000d808004fd0186a080540808e6900027880d802e3d800d2034b3401ea08058d5021b1080080811461000100802a080103f17c8ac801608014b100108080426771fc000e1a50a0002e081ad07000204800603c22800140804cf10033d080d23d2f04003a027138037808018771c57c8803c0801645174030811a08a6ed90000848008080127122a114800a080009706e11880a268792401980800ae701458c8032047c2001661262ac02040803af301cb84801a08012df17a81880183c2908000a01e1bc0008080024b42358480120800cb90e1aa0801608363790000e4804849fbb400360805f11001d58804a08007edba6854803cb8965400060801c4b00a8a080060925a6700002c801e0355b80090,
  0x8003fd21ba44808808010730014dc8096080337301e61880fe0800337004a44801e65a970001c0ee33800080818427000208803c080df33000230810c084b81700037882460804eb3001b6c812ec92950011e48296400d436ea5c02f2097421d00001880263172e4001608021a1016b90800e08a9e4100001c8004d6b6fc00080d109c008a080179f003088811a0802a65020bfc8066020c98002e0fdcbc000c082b1a500029480da080cf19000e80804c080e8a90007c8807802bb18001a08001b1008c14805a74dfb0000c08044ab0141c88052be38e40068080b50d00aa2482684c8264000e4cabb8004208000e908001070418cd001c959b14001e080033b0074a080e402e6f80084080176300ff90847a0807af9018c3c80180808f5300048c802010da8c00060800edb0114e080520305640056076ff0000408036e3007e7880320800cb500d414801008023c500624c800e,
  0x80290500e92081c2080043f00b0a481ae08000490a9ec08156bfe47c00120800443123bd08020080102b05603080a80b59a0002a0800a210be4fc802e080368b02b650802a080363502c31c806e08002d700640081cc35e96800200803f3700050880420809540010080061f022b24803608022a3022758802c08105730031408070080156b027a2080e60848d81000044822e080e9ef000ad88034025dd0003c08048f7016908801a0814ac10006048058080152500b3f480b00803929000c8c825208005a706b770807008000351778708030052b300024072018005a81077400625e2d30003c07a3d800100801e4900496881440823d59000f30808c08002e70402c8809415d4700036080af43006bdc801444a4640046b3289000080892783000020817e0faa04012264efe001000800119124da08062088378f0000c480d60860c4100021080ce088ba9f00001c802e08008590038e88038046ca80072,
  0x8010c1006284802a4362e0000602216c00220854a0300009080060816bb900054c804a08017b900a25080460800577007284806c13d184001802757c00360286b00060081970f00099080264d062c01980802ccf00a6cc81fc080151101faac8216080148d0202508006080003b080028d09fcfd003208015492de620800c062db80076037f5c00540446ac0002083728b00013080402b3530003c0837b11000768833e081027d00047c80220800c5b001398801209fb640078080008908000a3019e9d0026080085f03acd88052080143306b2ec803246e9700018644e600024033fb80072080213500f52c801c02cb5c00024e8fa8001e02d8cc00964c89b0004c0fbbf80018637488002c0717b000820807991000b3480e60805179005720808e081284d000ec4800edb82e8000435a72000a2080363706eb2c803205c918002208004691b7cec810a,
  0x303f000002114644004008002dd00545480445eae3c00a817b6b400be0282a8000c08ce5000aa6e1a94000a081833b001cc8803808013df0057e88040080020b00f648802004d6c8004608001e70800257010ac5000e01d8f000a625b894012c080ee7300042c8212080bd17000c9882340801db706376082f2026d3c002408021590025748024dbecf4000e08001750800551014ab10060094ef5700001080d80804067000820804e08061cd000c64800a08002b300ce108090080058f0337b0803040a1f000020908ec004808000c50198bc80120804f4900036880285410380026025b5c001c15f4ec00720805689015000830e0808c3b00128c808a3105d0006a08da8c007e98bb000050a131e000d2080ba7f0070c4807c080158306f7a4803e080099b5552f882021000061066e3481e80814183001c6480a80801327003fd480220ab2a00036022a640020,
  0x80109100e9ac805408017ff01ca4c80240800283c8337c803c08011a5071e4480960806d2b001068805008010af0048088012080438b01475c8018080011513a35480820801af30018f08044087c1e9000028809a08010bb00234c800e0804ea100036880ba0804681001c3c8312083c200430080011b6e1a80800c0805ed9025cf8807e080061f0112ec8020080062306c26c8046080139d002ca08020d325600046080088301b714803003a59c007e080079d015eb8802a0800191091cbc80aa01d2900048080146f00bb40800c133798009c080109d0a3610800c0801105011ba8802e080440b0009cc80480800fb3004efc8002080435700324880700813c970002b880b4080fae70004e08204080dc0d000d9880260e5564001601f0e000300800329080062b006b4100320809d5500203c802408114a70013cc80963bd848046603eb5c014c080181d0101a4801e0800cbb04f6b880a00262080026080029300e95c803a2d7188015e9f3ebc0046,
  0x705760004002dc60003608002770065ac837e094ce370000188128080055d16c40881cc08089db002a90802c09fbe650000088058080020b08d108801808022030347e88044080551b000dd0801e080102501b89c804808003f10b8e4480360800527022748800c0800427003ac0801e0804417000424801608006d3059e6880260800685002f4480be080011b08001cf02de1100aa080009dbb60848040080161325b21c800e13d7a0007802101000420803fbf032c84800a1358e800242e1df0003c2fc62801ac0824a9900010081120800dc733d2b483da08062530030b8817e080030101fdc48008080b03f0001c4806608001f79e95d0806c0292880010110208002c08008713ef20080040804eaf0069d8803208d26c008e1f1e3800540281d0001e0b745c01582e6d24001208005fb002bc0c03a08170ff0009b4800e08284ad000110801c0802513014f2880a40869fdd0001f0800437e4c8005c080024b012890800a,
  0x80883700979080400804997010c5080560800083034b5c805e3343f8001e61bccc00181d88fc003608002e3007d70803805176000484c80b0005e30e9dc001e64399800606853080090082ea510000a881ca0800e750657ec804e0800b23106dc880400800b030034c88006033a2c000c080268f001cec8048259c44000608006f1455f88800e14b924000a2716c8007409b0f0004620ca24002a0852ae30001b0802408000c108006f70228190018a74b8800f80803e87004588812a01dc1c008c085bd3f0000c4816e08085b700022083c008001a53c496080100800059080006104a88100026e19d400ca25288800740802e79007d0080cc6bbe38001029d1c8003c02cf10000808011f5411ac0806a01e2dc0044416f8400160bbfc8005a080085105e14c808008034630041cc805808087c7002094809602afa801025530bc0002,
  0x8026590013888084080daf50002008016080426100ac8c81c2080166d00117085ea08003e5334e14803624c790001e04265c001e0ace71d000008802836ed780044080004f093bc08082411f54000208000bf083738819004c57800240511b0006622be4c00680b293c0042024b30001201daf4001030270c0060080aee5006d7480082e0b8c00223d6a88002605891c004608000490fb400805c084e5ef000068815603c83c0150080c70d0003348030080fb470031dc80a60b913000c8083d400270080022308002a502b5e1003411ec98002c0bace000e2170d540072081d59f0006a880120800e7d165aec800608001f300b7d88024040e00004e08565690000fc801208112eb000b40803008003134b3960803e0800371016684808e0801d6909bf8880420800445d9437c800258ebc000280800cb50013b080302cca300006080199900096c801a,
  0x80297500b5908306102ff4005e101dd8008c080004322f270800a63776400a40a28ec005808000df2b23fc808601980801500813ba90003988300028d38000a08002650d44b4801e08003770040f8801e1090ec0002080727f003b388028080040702a468802a0b8f440024080e2cd0007ec809608007db60b250806008000fb4cd6108026b1d544001c080009708000b304950d005408004bd1323e4801e0803d6f00dd58800e08009a302aac48088081f037000084834208008db0de5288200034288000c4341e0005a082231500007c800602ea20000616cae4000a7dca0001f222bccc0104085b1cf0000c480a801c55c006408bca400f008046330021fc805a08000430838388078080142f000ca8800c0c52e000381115300024080f9250002488018081b3fb0001d880180809f43000638802e08005cb0046bc8018080a7b90006b4806208361250002f88046080181d0cc45c8032,
  0x80050b04401080387ae9000018085810007e0800d0300321482c40800425294a4c811e0917fd90000308038049160002a86871400a0081cbf700009c80023b9e78000a08004ff167c4c809c0803bd7000654800802afec00700801d4b04c194803c052bfc0026080683f00e908817408003fd00c9e080280564f0001e18fa74000c080f7bd00023480960805789012db0801a080149f079ab4804612a290007208005930085148014080353b000a1c8028022aac00380f9fd4007e08aec8f000098851401e06000fe126d64006a083610004203bc04003e08058ff0003d0801e02c62c00b410f984001e080115f04ceb080100964cf900003080c808008e10031c08046080e0d50012cc806008006df00a82480f6080118d0115f88020cad4b800480827ebd000dd88024bfc75000360808f69000cc480226ac2c0003c086a67f000108801808000fb0cd2488044,
  0x804c7f00035c800a0800e270e21d080a80800d032c75a081b20800b9900fa54801608000c708001150da79100500800959569470802e08002770070bc821208008e90dce1083a608006530ee7c481b62d244800f00802027082db880140d2430000cab7ac8003c326420001c080017b3baf7880065d45cc000e4239800028184350002608025e107691c80309c9304002e08cb7c7000018803c08000530ccff080a404ce88006408024290227a080020804bd90254a4804808001c104b4ac802a064768033490dfb00104057ce800ee08001070dbdec80020802e37000a18801c08006c50025b0801480a89800e801e0a8017608097870023748186080002f72e440800c080013d0931e8808a080099b0f590c80247508d4005a0819acf000358801008005fb0bb8788012080edfb00321c801e0804f63006d08801406f830009a08005090f0f84801e08296a10006008002080100318d64c803a08030670678d8800c,
  0x874bf700003c80ea080055d6eb5c0854c065928007a43f58c0006080017f00aa98809c0300b0001201fbdc000c0802f7d00424c80600800c5f6a007c80f42a5b2c004e08002bd01e1b0803008000ad11be30800c570d0800149064f0000a20f9c40006930ed000b40800335060f78803220935c0064120c84003608016cf0c2730806c3f7c08008c080019104114080223fd58400360800a9f30f030800208003f1654334807001f23c0114080031d0081fc84c47c950403360801ca51699f0800408099950042a880060802bfd000a148018082ab5f0008f4809208038210103d8802a1f3f7c006a080481d000d808024082466d0001f88074375370000c16eda80088a731d8000e080008901b68c801c080068575330c800e0811be100017880120272440010040eb4000657304800180a7fb8001a0823887000074805e0800e950011b88002,
  0xb032c8042e0257d40006080110506457080420980a9f00001c80280800137080017500ec1d00120800259043de880240a27500050a44830003431cab8000e30243400046e0f940114020214004a0802185002ab88036080476f03843480060198d000040801da71332a88014165c800030019d20002208f9f4018e0800449031ac085ee2f20c4006c08003df029bcc8004257e4400320802a6d0021a0801608833ef00015c8026080a42300398880280802c09000678805608028c10028cc80880800313004cd480a80800709d2018c801e01af10006208003a900597480127387b800601549b800180801c99001178802205ef1400b0af65bc002e080d1bd004788806c0800b152d43e080241d0b38000c0800097133080801e08073570076d4804e08008710031f88078081ee77000ee8800c2ff3a0003608022bd003a8c809e0a11c800340800493052d10807e,
  0x75852c00300800199080064900d32d006c0806cf5008e5c80fe08011451945c0824a0a74ea100000c80aa066b7801061cc1f40096253aa0002a0801393006e1c8156083923b00012082160800269005ed481560806faf00958880082838c8000a08449590002c4804a08039eb03fa10800c0802467004528800608011e7027b148018320584001008073e7018bdc8048082ff570001d4808a0801a6b06484880080805107003e7881140801fbb03454081f8080b11d007130802e03f384001808035410180b48068080f72d00010c81f2023a5000be0802195004344806e08000bf080018506777901620da41400cc080430f0005ec80040871d7f000054808a08000e9080036d0639c1003c152ef8000c4310d0001e94b1ec00246cd9d4002c7145fc014208017e100147080080b51c0001c080217d012138800c326bb0006e231dac000a2cc280007408019db008878801e9d261c03d0080031d1d619c8102,
  0x80028300b554802808002a10684848030080020b0800241007c45002a08214b5000b4080080804dc9001ab08018044e00002a03bd0400ba0803d750014c880ae04390c006a08112390009d8841c4693f00070080063d0cc9f080740822c5b0004d88004423000000605715c001208000bf016b3080147e3488006408355310002a08002080022d08003ad007b3502821c3c2800607bb818001008019a9057d0882a213709c00281a7774000c080778100111c802cd5e9fc003ca3c9f4005e082ea03000540804a1093f40064307c2c02ee0f96a8006008013d90579d8803208004c700337480420804e8b001de0802408009a9057c3880400809af3001db88038080146f04166880640686a0013808401650003908264080224b03f19881460800eb9000f8c801808012b3124e8c803007423c003a080023900796880020d691c004247f5300048d2af00006c234a18009a,
  0x8072ef0199f88098080582d002a98800a47478c004418443c0006244090017e3a6704015208344ad0000d0824639bb240072087055f000020807807195001320814c59001874805e08001bb012f30808008065ff013450803a0800df36430d4803001a37c003e0b1d0000fa3b1b7c00660812f8300414080060806e2900ea54801e13efd8005608162c7001474803a1b74b800aa080940100421c80ee080006d0543a88258019ed8005408012bf03369082e422d4e80012866d7c00340273b400120801ddb007518801a08007c3028b64802e02e7b800060847bc70000b4805cbb98a4007806edf40006080b53f007fe880060483a4004e47b1e000300800503048f80805208427d50004148164be8c1c006a0800ed5001140800e06d29402d4080a4d1009594821c080022d08003050361ed003c0802f0500fa2c8026035980001208f45c000c,
  0x6cc6000060d07dc00203b2bd4001e01ed880006080205f019dec800a19ca88003e08000a308000c1055ab5000a3df60800ea0318cc0072d7a7b0000cbcb6c800840800bc3a5e43080ce0ce4d40042081fe3b0006b0801c08005172f2458805c08008690370c08010bd0420000c1029d8001a111974003c02cdf4012c080121f0223648204a0ec4c004c02385c006e08a278006408042d30198c080121164cc00140801675000a1c81804db98403f00800ed528eefc803408000ef06780c80d2061bd800140580a0002a080ffa90002b4805a053e180036bddb74004c0800a6f0046bc801208005e79c165080300804f6d001770806609898e700000c801208286430001e08096080033b007044803608011690695e880121bbf4c000203122000220800b930031bc80720bed8800f003ceb800780af45800f0,
  0x6c809c000a0800b5d043d58802408037df01797080c80800527101f6080900803fe9010c0080341437d8001e0801b2500e19c80aa0804255003718801808035e70794f8800a08a560b00006c80501c0edc06580800829004df483442f644c002408040310013fc8004025434001e01aee000200804fd900d2a0805e07e5c400421a05e0001e204e64000e020a280010080092b013c688036080095f00381c800e1dffe000600c53e0009a080094302ac54800208005090ffde8801e0c6a84000c08152b7000284803a0802e37017520801209d255500000c800608065f3008cd0808a0804223025d0480d828f2240042dc1a78005608009e301ad4c8018080079f14fcfc802408004551362bc80a20800c95001e4080102a8b20066c0604080006080481900156c801a1810e80022080035b0800509004a1d0050cadeb4000c04101400583d5bac0048080015108005fb00eb8d0036,
  0x308e401148bb9f405fe4714f80096081f86100039c8012085f9bd0000788014a3d9000046085e53b00003c805a08000fb0800269069b4100724ac57400060803217006450803c080007103031880d407dbd0000c04af68007c874da00048023af0000208006d9009c3480165f8c20003206a6fc004e080a4690002e08016080189b1aa96c8090080386f000d448020080005925a8dc800c24ff74002e1894e0002a080044f00fc6c8048080013958d7b4800602cd90003808a443b000080802e08000290735b480020b1fa0000a035274002a080069d03d548804403707000e84b9660044a0899f3b00009c8254080009d03aa9c80e208022a307d6a08204060108000e08260ad00098c80240818b650009748016080bac1001bd880140a77a00058078c300002834584008a080158f0819988004082fa41000090800e04c55c000c080049318dc248048,
  0x566440054125b7c0010080106909b6f4800208531e30000e0810c0800133a17318802608000470393f48024080184302dfac810814fffc02a0080016702400480ae01f618000a080172300108c804a0f9f20003c0800aab002798802e54c2c4000608002dd10fa408012089d54001432d0c401c805da5403e408233770001f4800a080a6ab00124880360aac340012080307101ab3880660800305023b74805008038e3034d248054080151109deac802e6938e8001801d14800d20d06bc004208014b10030f080500801079006fd080223e55cc00680803d2d0047bc806a081497d001008800c03e2b0007207aeec00060801ecb0e3ee08030229a4000540800c4101099880d20837c7f00009c809c08722ad0001d480740803d03001834803c08019db0051bc8046b3301000260739f40016a0339800080401380010080f0e9000978801a0803bd7055954806c,
  0x70e2c000c3a5dfc001008008ef007614800604b2100038080040f29540080ae150f9400420803fbf009a60802204b8040008080283f000694803a678d38018008fc08900001880bc79d320033008d359700008082f208001f321635480aa086416f000248808e0803d1f0006fc80380801591001504803a05a0a8005c083569f0002308018080024b104720806a652b9c0014080028d080032b01250d00160801b410026288042080001d08961c8002026a70003401a598003c03171000480805cbf003240800e2f203401500802eb1075e0c80c408052bb01011c807808000c705c79c802a077ec80044642fd0000408003b923ae5880ba080015b0baa2c806e08046d5004cb88034084e73100009080440800e95015478802ac900ec010208000adad7f5082ce080564d000714814a080e7890002a0800e0801bf7000d04801c08000490ce694802608009a3006dc0800aa88a0c000608024d901c560801a,
  0x8469e10000e4814a3cc2d000e008067e5003190800c08028c108f7288004080010d0d5870805004aa70004004b030005c0800c6100fa28801e0801c2d000a6480480e07ac025618f42001f20807d3b0009fc8024081fd3b0008dc80383176e400123b88e0005a080065329733480ae0809f23001b7080663505940022080006d57ea0080f6d3b624000e28a1e801243507f001940800a571502188096063fbc003a0800821474c4880621c22e4001208000b50164008048167510001c6a9f0800420840b402d6241b480126080397900078c801a5aa02802da0830c290001a4808c5b174c001c080015d265c74808c3bb544000408015412210348032080028d00a600802e02979c00860a0a01900000880300806d7300020880eec23afc001a0800b290128d880227b32dc002a0808ce30002d080200eadf0004c4a43a80002,
  0x800b8d6c0d088098080207d12144880be0808e730039e4807825542c00c608004630b08e0801460deb8000635e80400540808f5300041c804296464004420be524004a0fae08000a08090310009b4800e0801c0903aca880a624de54000201a018000403d260001233a1f400080800b57570ecc800408001fd00f5f4801a6eb6d00094bd0618043e080384100278480c26c69f80018292328001c080aceb000960803e179a64001e1c7df8004204623400640800ce30b931c80ea08005d553d1688050083aa0b0001588006080061109ad2c800a5e27380056053ecc00100804f7b01020c81e0089364012608000c502649080420800239080035501be05002c0806dcd00070c800608004a300417880120801a35003004800408014e300537c80260800d3d02e9f08046080edd70001a4800e08064390030c880063e18a4005453f70400122148700016,
  0xd5780007e03429c00302fce440294080017501187482581a85b4000e073930005a1273640082080010701699880300589f800200800295007978800a09807c001201a9a0005c0801421049dd8806c08004fd0a0190809a0803055000e1c80060800edb001d108084c747a8008c6cb7b001b6080259d0036ec800a054510001e0815a99002f94809e08000e9046388804208032e9000bb4805a065c8000220801b7f19a46c80020800c95012ef88052080127d4098b4806613e37800ba036d4401e8267b8c02aa08079c9015bd080180800de7015c00800e3bac44000a08003cb0093f08050040cf0000c080585d009e98803c0844c350000a08052163284002602765000780f424000ca341904000230281800e208a319300003c80a810440c02220957be3000030804a062824007c02ff34006e08112270020788010,
  0x2da84003008006d3007a14805a0b901800168041a4006c034ca4002402b044001e2344800002086890900008c802208035d5005b98801a08bdb1b0000148094030fb4008608040b1000c70802e02904c009608003e51d2de8800e0d725400de080244d00a270801c03cf18003291e674007e0816b3b000598813608003df029c64809c2011bc004a08121af00146081320370ac021c08000ef08004d503b6d5024c39ebfc01c0571d7c001e0803d2d02ffd08048087a7c5000120804e080de9d000564803c08008bf0afdac801206859800184f7328000608003b30afbe480506e3e64000a0801837005fb880aa0800ffb300fec80360800035080016f2946f9001e080fc6500086c806c01fe8c00dc0803feb0083f4824899ebcc00780585dc0064081aa07000354800801cdb400700a0b9c003208000e306e47080041d119800143cc9200010,
  0x800b6f0d27608052080c115000fb480ea0800c2f67c638808a0802881003edc8006546d680002573244001e02fe18006608010c91773c48024029df4000608005cf00d65880540801565246e80804808000bf1450f080720809d1500016c802e0801a230674d0805a0800d2b0148d486d808047390171b48044083f93d0000648034080134300672c801a03a7d8003408000131e744080480800b1b072b70809802ae000082080097700333c80263aa690002808000e90226208024080079f00d0f8801463c9d0000c08041e700f0288072080bb3d005a4c802208001d39214b0800e0802173005c9c803443bb1c001408003cb01d3fc8006bffab800e4052f90014a083877d0001e480d8080c3710001c481b6080102502ed808472080b7550016bc803c08021e90104dc80e0085b5a100016c803a0810963002f7080200800c2504d6f080300691f0004c080074f1b5568803e0fbc5c003404efe4001a08071c3002de08042,
  0xd9fa80016146a6c00060800151266b80801e29a864000208000ef05bcc0804e024b5c000a080080f16e8d080146b40f80160080050b0f7f08805008013d51e76e880b80802b33009b58844c08006116a520082620fc054001204450800300801cb7010d8880780ab4c8003685128c009c0800a6fb8ea5c805a082387b0000f0800862da60004c0c4f38005008028bb0b84d8800618ee1c000c08001190295ac804656cf28001420abf00024163a6800420801feb10541c801c07ebac0050a8eac4002808bcd4006e07478000580800907005af08008080010d472540802a0800565bbf79c800a0802f4d000708814c084155d00004085ec078a6800c2cbddfc000c064394007c08004d518f39c800c08030fb06bd3c80c210af48002e080012508003cb0184d500123991c8005a0bba3400060800641047178801a0823a310003d48012,
  0x87c660000c0801f5103fa9880260802e93004f7c80180800eb70118ac80660800e8764fa8080060e2cac001204525000340453a80014080006d08000710b8c41002a081ac99001a7480340827dc00380771dc00460800359ca9ab8801202f22c01922d6cc000440ae50eb000008804c0800265076aa0801a080167501039c801e1388f0000c08003f1006268800a08e4c4004e0214f800cc0802a1d0353d0811c0305f8027c14a3a00006cfae7c0004080082101d54480140bdfb8300000480100a97f40044aa68cc002a080107900ac58801e33110c00960800cb524d10080842f333802c80809881002178802c2333f00064080015b0169f8803683bdf4006209d19800fa0846c4f0001a480660202f8007a081c30f00055c802208000590e63a08138080042d0ac71080da0874ac0042080021d086a088004080260f005850801e04f944003e,
  0x8466ab0000d880680800815111f5880160894d230000b48032064988002a7f9984001c889e9c001208004a917125880ce080013d023a948010080058fb2488c80120ed018001e09be88700000c801a08022e50f9668800608005ad0282bc805408004cf009dc4804208010a301f360816801d0b00306184834031c080009527aca481b81c249c003008023ad03a99c807e08006cd0062808004043938000c0800e590583e080023b850400460e8fb0002a18795c000e02bd60009002da40005808086410013b0806608013370cd854801418e044004808000d309f98c800408024b5000804800c08032b3000834803c0804e3d00378c804808dd989000024805c1273cc01cc05181c007818185400260423c800badae30c01ae08000ef0505f884508748480074080044300c10080060f736c001039ba84002a08032cf06e8808146080d5b5001994800a,
  0x27b0b800a80d25e8004208068ef00057c80386f5c8c00540806283002074803c7ae724000c086a27d0001f4803c05c56c00a80800aed0143cc80045d246c000817788400b20aa508022208008e1002e5c824c0800e6b00126c843e06b9a0002a08fa60700003c8036080625100e3a0801a0334dc000a08000ad03b35880140803cdd029d10801e0800b8d06098c801e0804c330011f8800c1a08a000b4193808001c5418c0006c6c6d38006608000b50281f48044080063d004a0c80425f79100018080083f00ca60800608011a1216e9c8054080fb7500290c8016080004f402900802a0803e4100143480c89d94d4009647c9b0012a44ceec00b601c1900012080091d018a4c803a08000c50800313052db9002c0800c410018408312083ccc04600823c9500018c8006081012d005130802437b3d800543e1960003808024cb00bbd08070080b165005f70800c,
  0x8000fb08001b10f9a4500189aeaa400f00801e130095ac802408033cb0080c481b80802bcd004f3480b4437f1400220801d4b01a718800c243240000e0800815291d0c830c662fb402ce2c35b000066fd8fc0014080371b00077c8004080352d00b58c8012080009d08001b701a3110036080010108001cf01314d000801dad4002a63034000060836467000064807c08000c5253a94809c3ff96c002608008e1018c288064080015b013410800c083028d0009d8806e08003f10095248036080125f05bc30800408005772f9b38800e08000a702084c8028b4513c0030080254b00d67480a4080046905c9ec81c001a06400c60403f8015206af34001e40703800240311c000644526b8000e080215900208c823a08078790147c880b40800067bee98080c007c60000b40664b80046080099b045204801e0800d3f0d2a50802602c77400101a6ff4005a080a7fb0005d0801866ac800024,
  0x4bfc6000ae081ba250003b4804e02c358032408002b3008be080ae0800f29001a1c801a08004430298908010061530002a0822e1700057c802008062fb000c4c815014d3f402bc08005a701f02c80200c7cdc00160806557010b488056080364d02a90482dc080ee09005164805a08015052da540800a0804339001f8c80080a0dd400ee08030df0041408104080044fbe3828802e08002dd0f58ec80321d7218002808053fb001758805608007cd16105c80160837987000090800c27aae80008cb2928002404936000be08007e10023c48098029504007c0801a2d0009fc83da0801ee3009538807008008830043c8839e0802da9006eec801e080107b001910804208080db00d79c80401b533400240806d7f00c0fc8050aa4404007626a678005008003370800679005649008a0220240004093e19100000c801403f54400a00b9a9c0018c6a53c0036080040901fcc880624389ec0004,
  0x800239008d808012080336700a3848012bb79c8001e080e6f30058cc806a08036af05266880c24c63fc002a0800eed6477b08070080134900183081c434c2c800f6c9b6fc0076086b4c5000030814083255003c6087d9c006408004cf00759c80780a2e34001220d0a8008c1844f0000a08001f70b054480140929761000044802808090c500680480de0fe8380014080051700cd60801c0825fcf0006d8804e0e694c003e37e6700028b02500000c05a9a80054080002b1bbf408042080009d148be4801e08009a30379808062727a6c00701c257c01a409204c00140f728c006c08008a5196f34800a080136d0067808008176510001e080675b00233c8036080134f32d6688010019ed8006e0801ddb011d6480d0a519a4003608000a7025140806cd62018001e4b4434011008004a31f252c80841b1e74006c04e95c00a6,
  0x9bf580074081a64b000230800cca083800100800269014a188018b82bb8001e08018850012cc80140239a4000a1f3530006c08000f12b82e880aa0806c31007fe480760840639000048812e1e6284012494caf40014080026b01819c80160800607c6d5008006080775d00030c812e0800f95003388803a7f01ac001e08000713dd178800c048750005608006473b0a34802a0fb270003a13a814022a081aebd00015882f8080022d906dc8802a1a5a9400560801517002ff880540833b930000b080041be62800780a3878003e0bfe64002203be08009e080410b00afcc802403002c0018161d3400169354a8024008000e505bba8843202ad2c001409d17400180801b2f0eb114803c080286709a5d48016029fb8001e0801a8706221480a822971c00360800935063f00809e03b7f4001801ec2c001084795c007a,
  0x80458f000c6c806e080276d008228800401aee0004e080061100351c801a0800ec3002110807068cc70001e9203c4006604b7c8002a08074fb014cac80121bbd30003208044db020504802e080023b03af5080a209234c013a080010f1b6008809a080187d00110481d608012cd001aa8806a15a86c004e08536630000a8804408013bb0028a080be0a7ae40062080f9710007a0807008007cd2eba80802a080017f052af4803c15e52c001e08001b1583758823c091c0001c80a95b001080f1fa0003a08031910919d4804408004c1007ef480340609fc0014080121f0972c48046305328000c08028db015330801e09174c0044048b74001e0800f7f07f55080b2484f2c0048041ae40008bd559c000a1e4b78000c0800595391b0080480422d0008c08129c700194882ac440e0001c801f7500198080017f0b5ac080100800557068be08024,
  0x8349af000430812a08050030012248008080025103cb2c8016080020908002f9009961001e05f034001aae575000f4054a9800c0085aa670001f8806c080824500369080c8187ba000120806661021f348018084f9010000c4800607f1c000be4a3ea4001e02f8c8008c0800ffb010f90808208018ad0050dc810201dce800600dbfa8009e0b1b6c004c16cc8c0222034c5000080b8a000088080061f0037b080e00958cdd000010800602b79c00360800527003ec88042086023300004c80100bdaa400364aeb78001405f380000a10000bf02fff4803608001b725b90080020801a050010ac80d0384864004e0b1e40000e0a8e7400880802eb1006dec8014081970f00062c8102080351d0006288046035a2402780800c73020fbc81da0802b3f045a58836c4597a000ea08003f5048ee480280db93c005a08007db109968800844ba48003a,
  0x801bbf049a948086408130004c08004c7003df8809208024bb00b6bc8034080030507cdc48020020e94001c08003e5092ed4806c0800cb303a944803006a2cc006e080049300c64080100893e17000060805608001cf74f824801807306c0064355cec00c808020ed000d24801c0266f40042803010003c0813bc100028880020802cef0323d48040080429100066c83ce38780801e40800ab5146bb080740806c91017e18819209a0c4005408040a90059cc8022046308001408001b108003fb00d491002a080302302fbac8028080017b053124802608008e90e0440800608a9f1300003480720803215007310802a080040901070c805e08022e10018c080d8210390007a752d7c009c08002ab01b334800c082b9ab0000dc803c086c0f1000064807c1f8c240006023910001808000e502c3a080900813735000480800c0800269010e78804808058bd018558808401ed5001dc080463302e1f88234080258101fff081e0,
  0x800223080028d0070d500788e75d4002c080011901262c8040080025975219c806c0388ec0026080160709a2b080160803daf032064803008001512b352480480e7054003c08b073d00003c8002080ac63007e28813c080014b0800455012361008c0800cb30175d8815a0fbf9401822cdcb0001e0801cb505b234801c0c1104005a026928001408009590019c0805408002ef20486883b208001150251dc810405354c00d608005d17b7e00810208001390caf4480620802eb709e28880040807b4f000330800c07abf8004e9455dc007803de2400320806d390025d8802a190ef40022482370007a080b15b00328c803a0803f910003a880020800ab502c2cc80040e5f140026a4453000780803fad04202082041a577800ca272e1402c60806485001298820a0ec62c004e0471f80022143e8c00443d6b2c00ee0800c418831a0802a0800b9b229cec800c08279f5000d74803c,
  0x82865d0000b08070357390018251fc34005e0800af19b0850804408000c104dc08801202c8e4022e0a8a8d500000883061680ec002e369f000042350544001a9270e8000a05049c000e0813241000188803a281d6c00ba080009d5232f080f20632cc022608003a1747c0080200313c0000a0801fff005e2c8014080e789001a848070cbae34000808805ab00001c803c04bf5c001e389da0000a080110500450c807e0809ac7009cf0805408006d332f328803c09ba30001a09b6bc004008027b3001a4c801e2c2740001208000430ed774808a080038b078318800c0800ae71bea90803008fae85000030810a08096d30084c483c608f7500180212ed001e0081531d000130801c0802be7007cf88024080eabb0032708042080035b5c289c802608017091aae20802e080100300e70c80140c2546d00000480280800469011ab480061fea8000865137b4004c,
  0x80217d0113f0803a3ce42400b608018a704565080285915a000480222f0000c0802605076c68802c40b86000160801867001f2c80540be5540038080004f08001a310cd2d001e0826c470000a080d208001e7009ed48112080115f00a90880ba04329c0072080006d86ff4080248b05d80008128e48001e08c0a400060816cbb000220802204e24c001851ae6c01220aba5bd000008802403bea0000624b62400be4b703801d40bfc1002a6080289702c84480d40801bd7008c848084060fac001c0800ae501014c80784f9524006e01bd100042080653900034c81121224a80120080001308002bd7b5e09400e080107900104c801e02a95000280801feb03f7e08018080ca25002cd0803e08012cd114f04806c635e4c0036093dea50000108030080405d0005f0801808016bd1c0420800608013f9002684803a8501a0004a0800edb174a4c80120267c8000c,
  0x786fcc0018035f7c001204df4000020801b830030a4801e08003b909b180805809137b500003080ce49c814002e0800805090cd880fe02bd44022808001eb012b9c808208051c100061880980d583801a208002f90839dc80088b561c00180802afb004d0c808a126c4000b20801ca3014184809205cf98007e082634d0003ac81da66c3880004080058f03be808006080025102d204801208002e70074d08084080024b080039701c3c900547991a00254080049d00ad08807c080241700390080b00813e00082080083f002d8482ee0803be300534080561ca9e4002208008710062d0803808032290046a0800c04e42800b202088c00f208023e3087200800a01dba400060ac4a000de5ddbe40080081be29001124809a08a0af900003080a205c31c004a0817851000fb8801823ca88003008001010716d8802899388802840806371000c108366092a9401aa,
  0x22694c01cc08007bb011454800e09ec4b7000008807e8d8114000c40e6d4001c08001bb08005bf0098950036569ee0002c08005a734ff888004080127100fcc0816ea598f402fc03eb4c000ccf20a400060800d21003d1880400805d79003258800e01dd7c005a0aa888003408005d50806108072080079f019be48036080e1e5006e40802c4bd738004608003fb04a094805c2a60bc0004474fe4000e0800335007700800c080007f0dcf48801c8c535000604141b00164083c8470000b881001d9a4801040800115016b2084240801915016008808009fb49d000008805a0801d35070e948006080085d1b7fe88120031528000a08002cf008d6c8006081b7bd001668803e08b0c35000014802a09c5f8004e0a06040070221cf4029a0828d8003c087a83d0000c0800e0800a63001b4c8034082b3730008dc8062080d9730006c8801c0800527053ac080260802fd10051c48070,
  0x8012c1008c1c80180522b4002403a9d40050112634009c16c31c01843e289c02280bc124035003bc14008e08004cf341d908012385134000c08019b50862a4800c0585e40056080059904feb080160801bc50035ac808008006f7002ce480a2080fd85000fa0801809b16630000108064080062b002d18806008001b700e53880c2080023319a504816c02b9ec0042044568000e086d7c3000044801e392350003608020510416448066080127d1bc058809606611c000608007570df0c080a80800355a4db90806a0809d2d003d148012081b1ff001ae880420aa9aa300000c801808244210004d482540f395c01380801d0900bdec808a0a7338001608001d308002a50406150012080062301cab8805aa70d9c0096080496d00baa8801e0bfcdc005a07c6f80072023b74000808003590540ec8112022f20001402c908006c080029508003470069210064099ef9b0000188206,
  0x1db438009a033ce4004209222002ee0801319397344807ad5d570004e08070ff01528480909bd98c00060338d80004080a457000540817c2f7728007c080011501887084d0beae1000120bd5f5f000004802201d5f800020ab764001208018130027a0800c08003478a43b8801c080e25b004050804208005510800607003ce500147520b4000a06ef10005632e7440012080015b0fa6c080940a31880036080014b29580c80ae08012d100a770807e080047f01374c810a080138100eec0801e0811a550020bc823e08369bf0002b881ac08017e911a19082ec0801997000ca8800201d444000a053940008c3ea6b8019608176e30005c4806e0838b430000e08006120f94001208071d10012b0801e8506fc001c080359b02dfb4803002d1ec00021097f8004e08059bd005374802a3671a80004080d3fd000ba0804202673c00480df134000c,
  0xb79ae00060080001f08009e3078961002a764514000c2d852c007404462400400801aa704ec24805408071fb00ff6c802c027c64004e08010af01a27080ca080348b00336c801a13c6d800f603b14c005a0ba9e800c4080030108003d100dd410020081c17100038080ca080017b08001f3010c8d0242080016f0800373020d6902880fe5d800220800d2b0cb2ec806c7e35f4008a5b6d280018033e58003808020ed000898809408000ad08000c10382e10038203bd0000a080156500a3148056080235301ba30802817f160006c08008e1003798802a62eddc000e91277800100800065080009702d07901160815bb10018dc80ea8cded801b61dcdc4000a080023b034ff8802a0800cf1006894804208046810003608024221d180018208b480042080038b05ff7c801e0dcf68001e08014bd002ab480120471d800260800e9b27da6c800c08052a500a3dc804601d0e80078b73e580008,
  0x80c6130008ac8108080035b98b47c8068081ce61000184804c03b82c001e080010108002cf0122110038b2dcc0003c0803059052418801e293894002201c06800e61abdfc000601bad0003a0525cc00b60801bd70025d0809a81b5bc022236364801da033a440032a2fa00009408c62800240805bd5002f70800e071edc00120801f0f0041f08034140da8001a0a8af4005208005db088ef08008080b65700250080a2171074002a0801319061768803a0808d0b0007bc800e8961b8016603acbc003c08008e9023b5c805008002dd1b55b4800c036e8c00760801e4d12e2508026c5b4bc01980801cc904332482e80828cc30000ac821a08000df010ef080a820112000500800c310068808054512c38002825a02801d60e42cc00820803b59039168800c0841f6f000540806808002a508008530053f1000c4423e8007808008db006ec88004,
  0x80b07b003f548006080022d0143708098063bc00046080493700042c804229d9f0002c09d77db00000880d20807bd3000ed4801c05e7f4003c080006d080007105a7bd00680802e7f00c22c803a08002870342c0801e11e7c4005c0800773005c14805a080366b001f78801e1972f4006408011d700450c802408179290004ec804872d53c0042080085db7328880b40805aef02151080661000007a9428c803601e468002c2546c00180084364b000040808425f478004641a42c002c054c5c001e080551b00c248802808020690bf6b880b4021ea0003c0f98e802e40800233009ca08018130370001e081a75b0016ac806a083b9b3000360806e12305c02b804c094006c080877100245c803c0800bcf00b3b4802a05d53000b2080279b0080c4800608007730b9400801834bc900030034710001e08001bb09135c80121f9d10001e080136d0358d4800e08011c30da1e8812a,
  0x56598005a01f8840060023ba400aa0800a211a94b08048080125f39dc608034d0d628002405aff0001815ee8001146935e800f20801a050016f4815a315b40000c080e96300241880dea7b4c400480b7bac01c203e7a801bc08001250145e0804a095b04002a080e9170027f8813c0800043080025939c601002c467cc8008a01d2dc00120800a6700acd0809a0800065071634802c08100330000ec800c08042890076ac8168080754d000e7480dc07bd2c0036080d5970002b880325d99dc004c01d13c00840831fbd0002dc801208002c5033450803e080bc1d0006c4800c04076c0036094c8f1000010800a539acc06680816699001e4c808e08007d30e2b30801810000610c0d80c05408022210f2568805410bdb0001a02e21c004c0817ce700009c801808010e7031d7c80480d70640018c52584000808ecfc000608046a9001a38802e,
  0x8002930097c0802e2484e400320800f7f3dcd008024080101f020ff88034053c10000c0802897004ea8805603a69c00120800d2d3a7ee8801e0814cd100037480be080c895003db080fc46d0e8048c08010910eeda080180895671000030801e0803e0900246c8056080080f00c928803a03873c00440c8c6c000c080abc5001084803c080020b9d80948024096494000c081f6270010048022555948026a0801bef0077dc828a0800ed5002890803a08009a3021cb4802c086a94000608015c13298a880280800abd036ee880360800b47018e6480900368040068080154900495481480801a1101971c80266cbdb001cc0847b5b00010881d0080019108004cf00a6e9004808023a70008c8800a1415ac004a08025310138a08024080227f0007b8809a09edef500000c814c08084cd013d6c810615468000080806c83000730804e0804997004d74804208002d7032030808808001c108001e70369c100780804a6b0417308068083910f0000808064,
  0xc8b54004e08ee657000010802408129d90006c880183efa38007e08016e10035bc801c3a3f5c014c038bf4003c080038b03af3c8448836c4c00300cb31c005c08000df080018d04a1150004019c14002608411df00003880340250b0000808b016d0000208010080c4f10018008032080295d038c24803c7244b4002a02edb001260b943401aa080017f080029500b6310162083f48d00016c801c0807e6b00140480120339f0002619cf04000a08311a100051080064b3d7400720800c9507c14080060b6424008006a81400160a1f5800180803491003ee8805c051d60006c08007f7077be88142499ecc02520847b9f00006081ee080015b00ee4c8112a1a8a0001208003770c9144801e1a52c0004408555df000038804208316930004348006970978001c7b30f0000c080004f080049302f5f9003008000b30b62f882ea0813e310003c4802228c6e00050,
  0x5512001540800647095aa8803808072e3000508803001988800ba0831fa300090480100566ac00ba080118d004ce080fe61f4d400ae021a28000a2c82b4049e16339800302923c800380d9ee800a00804e2b000408803859ec7800c0080115f1029288046046c2c0044040484003a08030fd0524d080188f9c40006c05ee48004e080243d001d04805a06e598007408012972f3b108024313378004e080a42700547c800a080141b26c478801809dd6050000188084081549300018080180809073000510804a6acd8401f202654800180c4fa8006c080ec21001f70822e08054fd001cfc820808001e734b9e4800c08698f500005480060800059058740803608012370190ec80260800293008ae88022519ccc01aa1d6af0021608100b500039c80180801afb0027e4805a0b2320000208001eb007864801e0801a891d7c2080306fdcc0002a,
  0x6919c01d2080017508001850e3d7901d408029870689d080ea027ec4002071442400a80f29740012080002f0800071072219008408000ef0b7d0080700806d5d005b20802cae95680018104068002e36c924005023a7ac001824fa940066080008909cca0803c33a7d800362b94fc000408002e3080032b00615d008408001c105223c800e36361000100808bfd0018f0807e08001511ddef480f804634c008861848c003c0800755040f5c8470080052900e45c802a0f31a80012080090703f944800c08003290046fc802a07c82800b204d91c004808001cd0af02c80683f9ca401cc0801aff020e8c8182286cb800060952405000014800ad25988005a104a3c00365d439800380825a8700039880d606252c003008001f78d0a14802a080095f01897880060800a9900300c80360803c17007410801a080462700060480342efb54003c0805c7d001c8c80ce,
  0x2171ac0024080034704db4480063a0890000c6af908004e154104003e16fa6000240e31b80016cf62dc0014080917b0049ac800c0802ba50022948012090da8001208a144300002c80280800cb9033b4c8020192cc4000c080399b0022648016080159b003b7080125a71f40128150c8c004808002ab00841c8070034e9c000692e0200090080032900a740812e080074b00e93c829a37cb7002fa2c2fb400101749fc000c08026f50013ec802c080042701613c80040a3104009017ccdc00ce080f4c30019b880c00805273001658803c08001eb008b10801c080052f77a108800e08022f70083bc800ab377f8000c0800b93005610800608054b3007cec80180e0544001a01f900000a0803cb5003f0c80cc08005f36e0fc4810a08002cfb65940801c082520d00049880181b77280032b34be400e2080006505bdd080f60801a890029ac81f4,
  0x80017f01b51c804e8d0468001408006ad5114208006080023b06595c80180839e40010080267b03daac800608000594c0d88803c0b8b0000080800241018a9080340800ac11fabf880020517c4004e08001bb080064d00a7f90058081f6930001f8801e14ae9402540814c8100179c80640856e8100009c803863ccac0228081564f001a0c80060252400072577f340006080329f010f7080884911c0005a08127fd0000e48132080b5d50018d8805c0800905002050802408011050079288016a3497c003e080005910fa00801cc6b44800b408000a7080011b25e7210030080008b080050b023401000e0cf20c0016143dd80042080006b02a8dc808c07231c00187c3fcc00be08041ab00321080f613e3cc002c08008211e179c85a0b1cb84004e025f10006c8c84f8002801ef78001e02d12c005017591c005a08009e3007238802209a3ec000805e8ec0010,
  0x8000b304554081048884180262080fb3f003a74800c1d52b40054069aa4000e4f8388000c08006b90c4000811e0800a9f4f0b3c809e961fa8004c030c30009e0807e0500614c804c49353c026c055abc01f608010a541e4e880020c971c002a5d9b00007808000890f4670801808017a50098e08046080021d0144cc803e0382480022adbeb400060802c0901aec8803c0206700018080c7cf000120807e07641c005a08072110002d0802c442ad8004c0927c00072080051b62081480740a11bf100001480900805ad30020a481c804b17c00b26004e0005ab5e05400c0083fce300003c80541d87dc001a080076d0023f0807606360c0024a0a5ec0006412710003c0800e750e3f5881d402e7d0037e084193f0000cc80240da00400020801e0701b1e8800443e7e000082bd4b0006a081053d000c3c800c,
  0x25c6a40066b41f68003608350210001bc806e0804283008330805e0f948c000e01adf8006c0800dd3019000803c1067d8001c080279b0068d08018080010708006fb0154e1007e080033daeab84802a020490001209cd95100000c80380800a490817c48172370f68001208045af02480480560800b1b0053a8802808000a3d28178800c0801ba709cae080480b6430000c080392300892880547bec70008c365848002a08002095a8d7c801208018d7003bc081ba3ceb1403000a86f4900000c83360800eef15c6608050123a400048080faab000ad0809635926c000a01f7d000200804855006c10807e7d4cf4008a09b772100002081b46e94a80014a8b0f0001c34a718001a1dcd44008409d4540004b223cc001e01f87800180800c31005868800205765c005a09cc700058080044328b6c080c0080035b017ac080080801b250672b080b8,
  0x8169ff00168880421c63e4009a0807bd300240080240801541031218800c080006d04bc60800c058248000608001df01dfc480fc04d76c007408aeac100005c800a081686d0006488018080069d00b9e880120806e75000bf48008080a4ef009c14800c080d2b3002774802203238800300801d89001b1880aa0e364401421346d002420801a890036d4806608779e700004082fe080098f01926c82a2d2fb0000100800283014fa08032083b01700008c803408033d300051c8024b2647c000c0801ecb007c7480720407d000303fe1900014267248002a2122ac0018078254000c0806a4b0006f4803a693fd800240369f0006e0807bfd00459480420800e270029908108080009d080017b03ff8100780e1fd0044a0803f3d0056fc80e411137c0048080144d07195c803408005035118cc808c096e3f700001c804604ca880006089d3c008a01ae980054080016100ab308006,
  0x800be101a220809e080059500a09c800408004c1336b648074080010f06bcb48010cd9554001408020ff00329c80040c642c001a080005908000ad0384d1002e01f374008c0818f11000104800a08003cb007968800e081210f002d2c802e0801d350516308078080001713ec0081e2083673d0000bc811e08000b54fb60083c2d6ac2c001808001c10137bc80820354d8001205fd6c004e080052f003d6880a2050bbc015008061b5006bc4807208012230510c0802001b880005a0806443006fc480060a0b40003c3b30a800940802077006120803808008690397308042080430700044c80ca080d6030015788032c6dd14001c54171c00205b4c3c001c080059f005d84807208015b500dce0800808795ad0000b080100852f81000270809809524000ee9f387c0308063cdc003659f6a801e008c963d00005881bc0800c83100750802a081a07d00163480960800c9d431f50802e08009a9c1eef4800e,
  0x836fcb000270802ac20b8c0084080081500404480080800053080008b03172d001c08000c704d70c8036243720006008006b9004860803808053ab007f9080b20993d0500000c81382143bc01bc080033702436c80d4080279b00c8b480d60803e290026d08134c70f18004603a74c00d20fa5a8001a0ecc9c002406bd4c002e08013f3052da080bc080035f5e448882a408005d5024f6080aa2c878c000408029e30006b4805608030fd012ad880cc080014b0358c0826217d9e4006e08090b90003e0801601a1e400c804874c008e080215f0d14188050080d217000188802801ef18001a0ab0dc00482699a40040080fe4b000aec80603892bc000c08022b704614c806608011630065d0800808007c3297da080300ac5800058088fd85000090803ec6f32c0106d85148039e0800e5d08cefc8064080a0210002ac817608021350035c880e40806c77008a7082f201cb0c0006,
  0x2b214003007996c002808054eb028614804a0803551030f28800a02205c004208016a9002e5080c808000df073c60802218116400da080244106051880821745940014d3c82c001c01de74000e0807ced0001e88010026aa801c2080006d424704833e238d7800241f9940024c0802e6f00bdc8803a46fd340048349b54009c080038b03042c800c3aaafc00fc035784000208ae68006c7be18000480800a85161bd080040388c80042249054000e08021a10043d880484bbc98000a180000708000713f5c65000269722000940803623000528804a0854d75000214800a0809715000f308054037cc8001808018d70be87880740800481005f9081740813c9900138881800804d6500dad882860a22c4005c04ea04013c0800e5902cba4819ad42ce8000c0804045056360800c035fd8002a0801ca500c64c800a0802be70013208018,
  0x81378d001538805808002d704492880fc0801ab907347080bc08158690007b88012083316900008c800c086a32d0000bc808209fc0c300001880206185a8004008001af010c6881f407601000ca080029510de5c841a080035f144c1880260804f6d0009648028c6d17c00200801d5d06ae1480de4fe1d0001c08010fd035e088152080224b0077fc806408cbbc001e0231f0000229b6fc0036080351d01e4a080544c6a6800be142f2c000208025cd081448807c7ec9000024080041b044ef880da0800097080024b062ccd00280a58cd900000c800c08007bb01235480300804165001584801a025178003605fc1400363d76f0000a0801c27162d74806e0801db700c640830a0899b5900003c819808000ef295ee48002080281b0aa078803c08003a945718080160803821005ae480746b285c04de0800053a006b080140dd138000a024774001808036bb023874800c08210050004ec800e0801709005b708042,
  0x800e956e2ee8802e8ced1c006202cca801f808013450081c8804e029af400360802867070720807e08021f102038c802808000f1659f64804808002f508003a101a545006e080135d0a97d8801c08000df0e12d080500806b0f0007d080700291f000d808013d9006a8080b05c22200040082459b000360803605307c0012316d70011c0800e2103a2b880a0080013d00d0c8806e02b394003c056f14008a080005905ce1081e0080004f031cd0802a0806e1700041c80a0be97940080080015b08005cb017895022e9bd9800016081ce400240800ed5164a6c8006080022d048c00803008016970bd1208030043bc0000c993078004808024fb0025c8802c090ea5b0000408040d3c8c000120800623012b4c806c0dae14002a10a31000c608018a70050f4805c082367d00053c80c008019ed00a96480ee08b290011608026dd0014ec804c0ceeec014a77fa18000608001b70b994c804a,
  0x8a3ec002813d9ac0042080150b0013e0803c08000bf08001f31b322900980800bcb00296882880800119177db88018080036d0077188594aad7f00022082011d00108c8018abf24c00060808d790008d0800e080163d07cbf480d2080ccd1000130804c08035bd00a5a88024080063d002a30802a085176f000354800c080018531884c801802e5e40048080003577e944800833299c0072080259702a370802808003df01020080260802b7b04b1f4801c080138700222c805a0800b51042258803808051df0013b8803a0fafec002608017f3000cf8800407e930001877fbe0002a225984004a081870d000188801002b9f8004408927310000708022080015100bb2c81b8035e4c003a0800611005f2880020800a3100fe54809408060790128048008080020b00764c8028c47574000c080ded70001a4805a080036d01293081080800e090057c084502b7160000c08000d304a718801e098bd4000815649c0042,
  0x80098f00224c80281481c401a40810bb300470482be5812f8006c0800cfb03e67080c618510c001e0800883036348800eaf5a1c00063a054000480801549096410808208008c3001fa4803e6561b0001e036b240010080f96100207c80501f17ac0010081297f000174800e08002c505e1f8801e731a64005a0813c15000cc88024080a70f0016c080b4968938004e05119c0264080006b02b4848088080429700a01480d4080cdfd0044cc801c0801ea10821f48026080254f0ef63880100801e07000af8801a080ac4f000514805408081b3000d1c802e08000113ca6e0806e0a6f5401ba022f500170080146f0b207082149213a8008c10b8b0001e08040430003f4807643456800140800b7b0213e0800408008ad00d7e8801e0aaa9c0008080357b00ca248010080b4c7000684804a2782a800241492100022095750500000c800c08012cd05a75c807e0d51380002,
  0x2926e00012343f14000e087ebd100002080400800047754b60801ec5d78c00180811ea30003cc800808002f9015f2c801c082148700033c8006048420005a081a147000174800608002a50187e08030080489b002040805c0f5ed800223e3d9c001e57fd0800360800511007a7c821c080018d08001bb05c03500202b59bc000a09ed90002c08008c300194880107f852800540836d75000150800608020270258b48102080048b00cba0800608132400421000007080001d7233f1005a020364000c0800d5500240c8002080007f05600080243b2298001224d3b400520800821050370801e0803ae50023dc80aa080440b0074e0805208011a50298bc803008ad8d900003c802637b01000040801d3f0023b8809c080391d017c70805c29277800a008222a70000788078b924b80336080b6870031a480320800a9f001508801208029ab000fdc800409444c300002480803116bc00120800f0b0fe7688096,
  0x83792d0000b080e208011592fb5e4802401cf440036080010d062838805408039250076b08048080dd170036008038686690014a01ab1c00181db9ac001802ac2c0022080b9a7000558804408052db001f90811208055a900b85c82b83f078c01e25f8f1800240800cc724109080b4080079d00dbc880e2081e5750002f482b20c0660002c090d18002208002c500b364801240cfe0000e0d02040018209b840024022ec40042080009d080015b070419001e080fd190001cc80b2b032080036080346901a724802033c08c003cce9d94002203c9c00036592434005c080161500befc80be0842253000060802c3d7f3800d208006bb10b4ac815017a60400760800c893277c8803204b764042c08b2457000064800a02104800120800cb5001674802c0807d4d0011848084080127d0043c482580800d8b006c4c8046080f6370014b880304c159801a4,
  0x702d0000a01c56c005008009590020fc80783bad7c003008005fb0042dc825808007f72b01fc811e0802d1f0009c0800c08008697ef4c8802c2427700018029f60007e08017770028ac809a0f1cb0000c031b78003008006f10c3f1880321664b40018088cf75000034800a0801e4f02d150803208014a1000acc804e117f1000a008002651bee50824e08040b705713480302d663400465e73e801a0080002b0990088010082fbc700016880083eecb80016080de4100012c800e029cb0006a01d1b4004808e83b5000054819a08023590015e88030080199920cc18801808008e9080091d001b6900f4080064736f840802a19d37c026608021c70636e080a0ade7a0003608002ab37ddfc800e08eb27300003883160801d630046d480300804c1b00030c809e185170012624dabc00600800611002e0c8006081b6cb000088801c080031d588fc08044081095700165880401985280044,
  0x1aea80001e081736b00014c801208092cb000ce080120800a1f03828480120845c4d0000b8801608003f54873bc802c08085ff0004b480100800dff032154804a08a4600078080e749000a10801205b0b401ae080003b111e70801a08024d7036424802879eb64004a080006b08005290258e9010c03ed00000c1b0d68000c0818581000510800e046394007208023bf000d9080a806e780009a023bec024e080448300049080b284908400140d6d3c001c080009545c7d480b494410c0032c7c5e0004e0800e3b026a94809c0e52d4015a02cda80090080092f259848813a02387c01d208014e3014ee080e016eb200046428ff4001a0327a000100803637021fc080022d649c000a0800b6540ab388042080532300c9fc802c0c2443900000480a808013810ad2dc805203c858033c080765500fd2080aa04200400700801307003eac8006080023bd901a08038,
  0x80003b080068507cc810032185c44001609ba9000086f4ae0003c01f958001674a21c000e02f5a0003c080e48f0001d8801808008f90d0858802a0800133080025908c2b500cc09881c002e10d2b0004a1b0ca4004231f528000408000fb0e2530800c0800871376ba8800c7bfc6000c8243ef002f8080289706af2082900801e2b0037c080ac8cbab8006c080654b0157b0802c046838001002f928000c08001a51bdc808030082801f000de0843e093769500002480080f5bc40060080011b01f2648006084406f000178801003b538001408002f9101f8080120800cbb00219480180800095080015b105f65001008000e506e91c800e240710000c03d7d800460b529c00080800b8d01312480061772900010080024b17613080562df3d400360812c130000f8800609205400d00b65d400b41c77540312593dc00288030b700098,
  0x28b720008c0197a8004608010c1004d94801418491c009602bb88004801ba18000cc83e0004200206c00408083608f0000708006080163906f31480160cd488002a0802e79001164800c199d04004a0604b8002e18000115a90b4804411507c0046080080f007638801408068c5001ca0801c081eb0f0018d8802a15be4400420800d873ec670802a0814263000744806208303830003888124083b7610000f0801e091dac005414682c0068080229f001c3c800439e8bc001e34b16800083349d80048065d0800606237b800d805d2f8001008008cbd89708802ab86e0c000808617a700008c8036c5de18003ca9f00004de08096fd0002948018d370dc000608026b306b7d8802a08001b10292bc801408100a30006dc805a081833d000e688028080166f018a68802a080007f080018d0f19a5009c080120d02bdf480f893546401c6,
  0x8016130075f881ce65aee40012bb0e68000a080009d024a2c80484ea4c4002a08000970309008030080006505346082a8371cf0044208047bf000c9c802a02d82800143fe4b00040081eef9000db08002080065500445c806c132d0400180801b9d0357ac804c022af4000603b0a0012cd92528001e080028708004e100d7050006b0ce80001e2399340008083f45b0001348046080139d0490c88002080b61b00107c801e08071950165f880720801b4f000dcc838a0554b000400c3d50004a0801d090012ec801e055e2000181992b00064119688001e09ef1c016e64a9d000503190d00226094a641000024814c0802b3d04ad1c8076080ef6b000360804a08314770000f48084d8506c00c408008f503b0c4800c03fec4005608027c1004d48800408003c700fc908024080064d006468807e080091d6ca38c80e4168a5c005608006ad01850880ac,
  0x80092f1e80a0802608004eb11687c80220380100042092f23300003c80a808000a308005e702ab4d000c08009a30025bc801e080284900e178801e801d440036080576101c68080a81042500026080d12f001aa48012022cc0002808001df00db30804803372000180800025080002f0bea71003c05d82800321fbc5c014a8f6b40027008202930001a084f808053ff007b7080b203cfe4000e0a63d0001c06cb8800183396480026c3a3dc001e7547000082080023901aa9c800c0802b8d002b748036080574d0011b8801a0805bb100928480060515680034099f900006080052f3bfab4804a2e9930003a356d6c002a0800347054558800c080425500039080085c4140001c4568e8001e0800e6b06da4c80123e4b2800240802d49005d6080d20801ecb00642c800e0804c210009208040080004705f6a080aa08001999e3c74805246a148001e072744001a,
  0x8032b301ead084860a0d5c04260feb18006008093c70005d880060844f0f0000d4802403e9a400223a500000060802f7d0372e4802a080166d0064208008080006108003c70ff731000a517fd4003031a21400547dd81c00246b7edc00601d7654007208002870800301023ce9007a080a9eb004eac80ca0800ed5304e00800c0bbf98001e01aeec002c5b571c002a08049690019008096080013309fca481e0080350902d7948040080045d1277dc802c248ffc00060897e2b0000b0804c084396f000078803c08003a908003b9010861000c066d38000c15efd0008603f70400344ea2b400b6080074b0a16f083120800f5b001ce482ca644f6800100802197012678800c05f820008a0801cf90949148072085580b0001c8800c5d0630002604f6fc00583b4174004408207950000c480640b202c000c23445c000c03b67c00480800abd0f5e8c8012,
  0x800b5d0025ac805a080926b0014188030080c98f0010e8807804bbf80034080028701b390807e080028d08004fd01244500082ba61400180817c63000f7c80060801ecb0869d88054122a400016080366104fe3c801466f5fc0018081bf91000a24802808017270117cc805019b9ac002208000e3213ac880080814b190002f8805a0807163000e74803006496c00b80800d8b1a15dc804402a5bc00b2020478020c08001fd013cf080303a9030005801c6e0000c0800ae501baf880143a7aa0021408004ff00b7d8856008006d9011b788016021e94001808000ef08001f3019dc5001a6b8d980054082a8db0000808030080366b00376080063126ac006a5595c0000608013452297dc800234f8d0002e080f4630020ac80ba080653f00402080780801d4b009c3080c80b6de0004c082e3f90001688026a3ec440034081d8a900021c80260cb1e80078080296900227880282718d8002c,
  0x5aef88000203c644002a0fb3f0001c08002d72ed2388390080ab710001f881280802e03000b188036098b2e700001c80e4192cf403e40800a3d233a1c804608006d3080940803c0cac080014202a200070080cbff000b40802c4c2dd800281454e8007e04ab1400120808f8d000228801a18a7fc00300838fc001208010fd2e61c0801c0800a57004e18801808002230e0148808c22c1c0014805cdf002e808000c783fb2080c60800fa7000e34806012b2d4006e0c3fb8000408003cb029490816a028a840132081607f0002a880960808cc500053c805a755b48004608841d50000b4800208035650751188024081962d0001c08084080242900a7f8812002b4c800521dedf4002a0dc9800020080d943001fc08004085df79000108803608396310001ec800c0802f75034e24806208008bf00233080ee080023b4a066480ea08003051293c085c408034c90038b8800e,
  0x801c4f0037c88014080b76d000410801608054710099e4802a0800053051f3080724f134c002a0800af10119b88020080042d742148805808001b7080025106e98901ec08003a90126f082fa033abc037805487c002608024851072a080847d35880006080022d0d2f748048670ad40082048be800020452840078081f9bd000074806c5d1de400160801a2d00c0008024080030500e238801a5f69d40042080c7a500190080360803e05003d34803c080075501e7b4804c08010a307aea480300800dfd0f7cd4800c08007d316dfdc8002068608006aae6864001408010c1001e04803c08114eb00202c80ea080065558a240802a8cd0ec004e2a541000120800f7f025684802a0809fc70050f8804e08003b31a8394805e080017bc76b0080e008019db0866c080700427200080080bef90039a08042183f7c001c0804bdf0006248060080258101a094805a08001c922d5b080740893383000098804e08114350007fc80b2,
  0x80040f10767080120acdc4900000c8038c76dec004806638c005414bdfc00760800eef00a128800c08022db001080802402aeb80080081da3b0004a8800c080008b01e820806c084688b000038807e0377cc03482d7e5c032a0808d2900ee8880d80867adb00002881600804165035cb880122316e4000ecfab38007e08015b5031d44801e824d80001c08000b502a138800c2375d0000808775c10001a08054081f58001e02eccc000a039078000c0fc9300036080035f095b5c800c4b0e4c002a080131904def880d8b5e67803680909e8046805e988000a7ba254002008002e33de8fc801c0805b01002514802c080121d012f44808208000ef0800139115e0100060ec2a40066080346d00aa2880440800eed083da080520800ed52b3e3c8098089fec0010d63fa40006080299b0022e0801408036370008088012080064702b58c803c0d75c400b2,
  0x8002ef6f0e3c8040081814f0002f4802608726610000208066080080f00293c807c08000c7022dc48002224098000a3a067400121f33e0003e4ab49c00040375cc002416bd2c00320802b9708b6f082200870d210000908056080307901480c808e019e18002608031f70009c480700806a2b00192c804808013570134f4801208000c7018f18832c045950000a03db840056080013720d23080ee16f11c02c60801669007718803c610a900054080896300209880300801d09040358802a0f06bc000a1174e0006037e4e00006081a7ad000f248006082271700007880a808000ef08000f1013249006005d1f80032039b440018080020b0800463021455001051132c029a02283001ce08023450ac89c80bc08045c700e2cc8064081cf0f0000b48104b8eebc012a0599880114092361f000030803203bcd400060553c0003a76b7ec001e1f37100060,
  0x81131d000150801a056a64007e1ab940000c12ef18001e081221100016480a209c71800060a0c6c0036c0f110009a0802051001d1c83ae080dbaf000d2080ae9806f4006c082640b00018c8050059b4c001e080005304c1908012080119b02a74c805426cef400460d2c48001a0800aab01e06480a810b00400182f0ec4006430a404008076c834006c3fe79400f62059880298911bc800d408002c55cada0802a77553400280246cc000853f764000438edf401e608005271ebec8827627ab3c0018080015b08001cf011b8d004a13f348007e40e5a4000a9e6ec8001a080642700238c805406490402161331b0007208139150009a4801c8297f4002a0800517004020801e19176c0078081065100212480bc08000490d6cf480de0c808001ec67887800760eebcc0008,
  0x8012d1004530803e2f82ac004608034130034688158af121803ba080037103ccdc80282ffcf4000808023ad0046b480540800493046edc8064d5344400180802ab900309c8098083814700008c80044bb0ac0044083972d00018480e2080030102bb00802a589044000c08000c50f9e04804e4a8968001e080565f01827c804a0800b11001bb8803a0800f6b0187ec80b47ecaec00260805ae50091008030053420000cd1e5e8000a08001bb01377c800e08243f5000548803a05241c0006080058102dfd88018d3c51800da08008276ad2f48136029ec800900807e2900031882400482880258080035b00ebc8824c080009503f5a0800e14c3e400a20e6a40000408000530800373091909002008000a701f928801e582d84000c045b44001c080033703d11c800e0802ec30320b0801e08006b901f13c8060085f21f000064803408006ad03990c800208034ff026488803a080214102ae948042,
  0x31f8000a40815f7900014881aa0813ab700091c80600801c13008e1c81ea08029ab0195f0803e0edff4001008005d1020b4480421a07900006080001308007131251250138080073702df848026094778001208000670800565053f2d000401e2ac0092145408000a0807b9b000a74800c0800053080015d032c1d006803baa403de080059900efe080c4126d080008080156b01fd18800a4fb96c0032081fb3d0005b0800c080071f007238803c0801169000dc0809a18b214003c149f040006080041b7f654880440800e0900218081620800377036a048304086f2d5000024805405003400240242dc009c0800ab547d72c80308471f40002080e1f700098880540806727001280801c08003b300409880620995ecb000014815c082ab1d00010c80fc08b989700001482c40a4b54001011442c001808012b300a284803e0814be100208080460801b591e43bc802a08055c90016208024082ffbd000a38801e080bdd10001448036,
  0xb94f0001a08025f902fa14802e08016a909e460800eb3c494009c084887b0002cc806a08007c9019758809e25fb2c03120a853b5000008801c0803901001aa087220312640046080074b0021f080061a8c8c001a08012311e4f10800c0800c5b003ab8801608009890b5aac8008080072707d64480460800d3d0264f080480683a0000e080044903833c800a08005ab008c10800e08da14d00005c804e65d088000a1f56e4002a2b4e50001a4b41a400040802849002574802a26d6c0001e1646f400780809c35003abc8038080191b01bb84800a08000f1080062b02247100080861ac3000080801008000df08000e970d761001a08003fb171e5c804608002510f816080501000007c6bb00809613333c035a0800d0102ff60815008057af003b80801c0800ce3005748802a2922840012095691700003080a255e1a400ae020d30000608005f30041c4803c300fb400140804789000374806002f6fc0022,
  0xa65dc005e0536b80068356708004e6d615400180800c1100443c80184c33f4002a0871b390001b880660807b35002524807808040df000674800c049b1c003a1785c000140f06880042084443d0002fc803608468cd000038803008016f9003458801810bba80012232c64001c1d1834005a2153b8000c554c7000320826b6d000994804e04a510007c08c76810000188008041d08022e08dd4c000a08000fb8fcd48802c0491e00010702600003c08806f5000078805a122a3c002c080093500200c8222081679300057884320800ce300145480220952500036080079f00cb1c80c60800ce50bfa18805408e7fbf000030801a0e82ec007c1ba2cc000608046b1019ed880140800f4f03679080040800407010488800e080031300755c801008001910110648012023e9800ba08469090000e480320829de30006b0812408000c10242e8800c,
  0x55b5800dc08003f1c74ee0805603200c002e080060d024f1880020602140010080de97000c54802a080092b003de080120800d7947bf2c807408001377c09dc80640811563000f9c800e02e930002808001c98fb0208060080b821001f2080120804dc900f8f4801e081ca0b00048080020219ac00041db86c00f20a6a90000408036d1000d388024352140000202ad04003003a624003c0802a6d00e11482ce0801163002178842e080681100023c80060805b010184a0804608019330735e4812808004cd0c5404800a71c73000900800d690cecd08026232984000a0ac470003808007c9058b80805e080085901b354800c08a0e4f000054802c7b572c00781d92cc002e08000c53b7858803c0814def000450808c1b1438001e0819b3500013c801c061e0c00620256c000e8080015d02bb90800c08f22ff000018829483ebf003d208278b300035480a20801247005aa88032,
  0x446b0003608019a3001ea481a447671c00220892e75000048800c080003b08000a7041a01008a080ff1d000c9c805408123eb000c3c80e40802231007fbc800806497c00160804c7302ea4080860568fc0058080e7cd0056ac813406b56c00180801f4b001e5c821a0800dd30901f8834873a3b8000608130af000fe480060621900042080059328e09c801248cc78000208f658d000014806c048e440048080ad5f00107c801c08028ed00206480a4089796d00003482b00802173000ec4806c7abdac00745c6554001e0275e0000a1101cc003cd6c764001a080132d00302080720c30d71000004801c2f7a8c00981bdf4c0006316a780076080010f022c5c808c02efdc01240936ca900003c8008080100f00b4a4804030a71c000801f784000a581358008a3be104004a08122750009e081ce09190c900003480a6116778050c4242e00024,
  0x4df80037c270228001202fd3c00620831a2f0005e0800c023848000408012cd006480805a022d34003211e868004c0c76500030080059300669080360800b110215c480080823cb9000104803a081e475000480803e4312dc004e080730d000308804601ad3c0266080183b0f2ab081021b6944015408003295d0d2c803008009e3002ebc800e1c45d8003c67f030003c0822081000098800c08c214d00002080a8081c837000650802a080ca9300232c800a0802351057bb8801e082a0d300009c806c1380cc007e0803ea1000fd8841008093f7000478800a080038b00bf1c802a0800dab01c2f0801e08008dd1eb43c801e0856c87000258800808247ab0001a88006618af4001008199cf001284805408012fd33cb1c8014080058127f29c800608056e7000a0084964d6db401140320dc0014092324000452428c006e08007571c0960804e02446c016e08000470800065558449000c,
  0x80b1070003a8801e08174bb0002c4800e0803c890518c0804c05743800a8080011b08001df09d3390032575fec002a08026f5001be08028093db000e4081507f0001f880140804a410003e0804c082c9410007c8808c080016f7d5b5082f40810b830053d880cc080051b00e810801602c31c005a0813fb70000f0801208001610105e480689301f40100080953900438c803c4ecb1c0032080202d008f00801807eaf0000c08007271628c8821a6a3b24004e080028362ed28824e0357dc0076b27ee0007a0712dc00520804fa5038a4880301ff7e8003c08002b305997080120800b6509e18480380800a7f001f64804c1dc3c40020082d1b100087480b2100002f080006d073e6100e408000ef080020b03a42901760802ccb0141d480602ae8cc01cc0800685198aa4805002a7840054532dcc0124081b713000fcc8072559860002a084fbc10000b480142070c400180ff9dc0012bd733000a8,
  0x80064902334081705e582000880803401017130800e0800e2f00322c82460802ce900216880b21eb0340038080586d00058480de080063d03b3a8803408001150d72b0803c0647e8003808072cd005548800a08023bf00e6ac8054080bacb00843c807408005b306dc6480460815dbd0002e8809601fcec00680801c990e1d3c802401c24c0066080276b0073288078080066515ef78801c08062e9007c20800c0faa280014112a60007c0803ff101327880800fbbe800be030fb4043e055b3003ea0823809000384800c08018b90020dc8066080160f00c588805608003f1013f24803c08481400400800b9b0380c48014080535d003c1c801208029bf06b7f88016025554000e080ac370014c080100e11200014080dc510004e880281b3318000e08106bd001f6c807e0801b650127d080d201c96400cc0807edf001a9c803605f4f8000a2353a40032020cf000060801d750017ec80a6,
  0x24b190014608732c002415994c001c0800d4f39a77c816a080326f00127080a0080013927c9f08096080044300998480020405e00058167010003e080029500e974802407076c0034080358f0004ec806c0800dd5034ac4807242d7280002095dd40042080025100b2c08172081d42b00012c811c03b7c40310080a05b007be480420800a3d342a808038019a500018080a1e30061a08028094461f00003080da1aeb1c024c08023450145dc8046080570100df98800201f67c002a1af7a0004c0800f070fc648802a04e054001a065740007e026d44005e0c1d88005008575b100009880e2063b34036008000a702e68c8018088b7e900002480a8082c0c30005dc80023927a00030282f80000c04ffa8003c08003ad0800751005831000c043588001c080024b0425a0803e080630d000b6c80400802507021ccc802c05872c008462bd2c0082,
  0x80089f04665480a208015cd005f088024080132700c52082682022f001144aa58800481b7ed800b64a542c0018080076100b344800608005291b5a7080360800e7503c27480c00800b5d0119a4828201e440019008781cf000060800c0800443045e888056280334001608004191a97f08002052ccc00107aaa44000808008db0023248394080064d00491480800430f4014a08001bb1865c080480413f000040800d69001368807808b7e8000e04495c0012080461300048880460802b69006234808a0801e2f000ee880b608002cf005dac8154935f940096080238f048eb880a4080187711bff08040597750008408016e5073848808a086962900002480b60801223039aa8802201c97400080800a3d001fc480480804e37000374803a08006fb009ed0806218ccac00c60e2ba0016c08001cd14b7b8801e08018eb06d85481040801541180974812408048f70106a48210080011525755c80f6,
  0x524dc00380800c77057e54807c181fbc000e0800a570024c880280801f67003bb8800608336050000e4801a08002810e5ee8804e085afe50001fc80162356e000180a8a50007208061090076bc80142ebfd40018080444b0003ec803c0802627001c24813e01bd00007c080025709d5d8801408063c1002960802e08005d51310dc802c440014006c0801639000b3c801e4ae378032a2c218400be2f77f80024080006b8dc00080ba0d15a400ec080026b013bdc814a08004d565842081d80800b2307065080261cdf2c004608009354ee8c880666a7de400240db2ac002a0289b0010e080003d080004f0bbddd00081733cc00042474ac003808cc9c001e036110001e0461bc0088080022d306cfc80241009140008080107b0200cc8034080bef90004ec802608015c1004af880340800557033db0805a080025fbd423c80a20800be9002298808408052970187b08092,
  0x2b7d000ba08015c1005d0c801e0804219000b408048081bd510001b0800c3dcba801220801b4707334c803c10f73c0010645a140084080dd690005048008080028704d33c803c08019ab01967c8016080001d08002cf12a0810048080130d00fb1080367037f4006e03a088028c0800db76c57f082600800a7b030f1080247ce6c8004601bc6c0008990bd400a808aa840034080161b00381c803016d0640012086445d0000308032083937900056c80060802303003ec080224dc01c00382d14cc01980b3aac001608004b1023c70802408000b3080029301786900f208006fd4a9dac803a080021d008250805c9ba17800ba0f6a4c000409c35400300800a6100765c80320800aab0adf98800a080032b1db17c80187a4a8c003269b05000a6080d69d00012c800c08008bf0019bc830c080944f00b754856408000251c0b0c809c1861d400020464b0004e08007eb00c82c804c,
  0x8002dd36d94480780846db900005480f0504dd400ec0802eeb00060480fc0800d4f0024dc80d8021544018c08a2d4f000034806a0800ab50206e8804803aa8800240801f0d0103e0802a253a64000ca595940062080002f080005315c251402a02c7dc004c179a84008662268802f408016c3003730807e080013926509c811e08002b3a508e8823a080116f0bfa5480022c4be000280801cf910b2d08038080009d06ea2080280800581124290811a08010f300f474804a0814c390000b880280801639047718802c080cc1900076080220885e1300006c80d20801997000a98801e0800a7b00365480080806f79000e7480346f1b24002a04e6f0003635ebe4001809b50c500000c80620801aff04c6308048080115f002c0081322e96dc004208008056cf5c88396080006b0327f4833004219c005e080019128c650809607635c00780806601015c9c801e080044f0189a8801a0803d3700286c801804f70c0052,
  0x1bdd4007208007eb02e8308014138fc8006a080d433002a54801a080057754b00080e80b8ef00014080062bba61a88060025b280084aaa640010808057ef00c9b0820208011ef00f6e480b60802cad0bc5c0802202f91c001e07c2c0002c0801e0b0586e880ba04aa2c0024080738100085c80300800ab502359c8072080baa30010e8800c0a5df0001042ff900036278fc4004208001c900d5c0804e08037d5068fac803c964fbc00a2080686900133880bc08003b3009c1084f6556a94002008ceeb7000014801608006f700da28803c080f359000360804401ed48008e9ca5fc009803760c029e0806fe3003810801a080d9730037dc800a0803509003318808c0801e49001a9080160801253252f3c801284c420000e131e5400100800133011e2c805c086028100016c80b2080009501c638800232b40c0028097aac00560ba8f8002804b4c80042,
  0x466cc0066068a50003c04248802646c5ad0051a08000d30800647014c9500180800fb3508914800e100009505c8108010080546101e570801a0802ba500701c800408052c7000a7480ae1c5c48002a35028c000e08017770022e8804c08866b10000f08018083b77f0006c0803601aa84003e08005e700ae38801c05be60002c0801efd06bc08801c0d5930007a08001fdbecbec802a16883800a8080501b0006588052049f14001e5ebe5800180808fad000678802c0583300030080085f03ad90837e50ed3c001020e0a4047602649800281bf67800062b6bcc00ea080040f1a7eb8801a02d28c0040080071392b11c800208002c51c1540806a0807e9d0025bc800c080370101e96c804e08009ef003d68803e091f9c00a845f61400ac435a2c001e0814bb70001c8800201e964005408064390003ec80062111e0003a023214000c,
  0x80a3f1005d9880280806d990005288018390e88000e068a0400521a731800e408004bd22d910801e4b912c002a027d80000808291c70008b0802a080041901129c83180a532c002808005ad1fb21c804e316500001e08008a504707c801225f1a00056874aa400402440d4002a08008dd022920800e02529400040804b1300087c80420800c9100a09880120801a170c79bc805086a58c001c14229c00aa08000b51df21880b8a226b8004a080259d001b8c81560800e1d313af8818a080075102f3ac806c0836427000084801e253fb000ec72b678005a1e362c0072094d79f0000208052806634029c080adc30008bc8046056118006008003f50876a8803e082346100024482bc0c015c00120803bf5003060802a084767500030c8044080ef1b00014c80060802e5b00c9588004080166904dd90803609c590500000c801e0527b80006080fa5b000ef48020,
  0xadaee9000008800615d844000a0810ec50003488048078ee8003811231800160804133030bc48032032b18009408009a30139508014499b28004002db58000c0805f470082b0801408001a50800907008759000aa2a89c00b403e25c007e975630000e03bbf40024080003d0fbaf481f809f0dc01a2044f58006c07c1a0003e083b00f00023c81a2080024b03c960840e08a9c7300009c809808000b519c79c803a08006ad16c6e0803204e9f400540801dd703af64800c18b27c00100801ebb0611348014082991b0000dc800a100000708000b3936661002c080083f640ce880420800977004ed480523f6de0005a63267c0024057264005c682964002820df3c00c60cad7000182af960003e01991c00060808357004ad881080ca98802d00801d4b005b2880360c3b1405160d79b0000c126f580028080044508b6688008,
  0x804603014a24818818383c000a0800d03002850803e2a6c44005a08026ef00926080f0c47140004c09f61ef000018807a080107b03442c80660805d5b000518804c080016102b9b0814a0800c89002004802a08001bb04c60880721b65c400680873c8100004c83b2081b72d0006f0818208001c103e2c480040dc9bc001e2d6738004408001a509b20080600220c0000c0801e250e9db8800a0802ce30005dc80aa49c3c000a8080c541000170802a081e27d0011bc80d63aae50006c0a9908017c08001f700ac60805208029a700a1dc8068075d6c006401c2cc000c0f1be4003e080121d087650808208013df1259c4802a1a7678002c0802d070006a080480a6450001e02167400520808821000270801a0803c7101405482bc0805c47000264840a058910008e2bf88400380807d77000b5480120800119080033b0189410006080d95700012481180800577099c0c80b00806511001aa480ae,
  0xa665c0008080a64b000c948558157ea4003c08016bd10dcec802a08051490011808028cee410002c08006530152d8802804ae38001408008bf2723e080220dc14c0014080807700038c808844f75400fe08094e1000268801e04aee4006a080361100d398803808000df053908803a080110b006a748024080222b134814800e080385f0026308018bca9e0001c0805c33014f28801208046b100081c80200803a6305bacc803a0802b550005d080023ffc8c00720801e4d013988801208be83700002c80c008017bf10cec4805e08081df0085088284080032b411d00815684519400b2641fd000961b3b3400487bd41c0024080049318d0bc80200808ec700038c81560801387003a00807c08001cf1a45e8829008000bf2a6658801008003a908006a1007ff900540802e930278a080e40800d2b01345880020360bc0024391dcc001e2c3b70003a9c2e8c002ab90e38008608012af0023a48004,
  0x80e5450063008024080244d01f458801808066f5000408801e5e6ddc000601fbc0002a080063d0b0bbc804e0802ae3001a708104080cf9d002b2881a4030a000046080084100399c802a080033d0184208030080037701524080240807ced000408801a2fab5c00400804bf1001494800608000c10522d880140801979000b90801e0800c1101048c800a08008e12b2b40807a08020ed000f2c804e0a2df0007c329928007e0800709005ba483380800cb900d7cc825c09392400020800581002ad0803a42348c0018082945900015c80620800d2d4b494880b80c5b38006c080010d045660805a0803661052e8480240804ed70045e4802c080137b03af4c80128ab308001caabbf000540800b2900f79880083438e8001e080844f0051a4803608063b30005b08072074dac003414742c00080802029003194800c1619bc01061ad99000060800295011c3480e0081289b000544804608001c12175488276,
  0x800a573f9b9881ea01bd14003c021c3c00142502c4003462d9840002356738000a0802e850628d4803c0800d1f0075cc809c08004ff1b0a44801801f0140006081cac3001608804e08001cf30f84c804a05f46800c0cb826800b4bcf45000ba40903400ea080260505bfe880f60813d9b00080c80460845f9b0000f0808a04e60c0032138d4801c808009f700491880d242c1e401da0802881001d90805408132b5000e988070239d7800360800cf10021cc80368ecb90001e064194005a080e22b000360800c0805db9000cd8801806be98011c080042538f2a080b40806c83003128807e0265cc000a0898a6500001880240800293007e608012094ad0d00000c801e,
]

theorem S0 : RSFrame.seg 52065269000000 52065269997704 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500105441010100541415455110450445505455555551544555555555551554550455555551555555554515551545555455551555555515555554451555555451555455451551455555551555555555555555555555555554555555555555555451555555555555555555555455555555555455555555551555555555555555555551555455455555555555555555555555555555555555555555155555555555555554555555555555551455555555555555555555555555554555555555555555551555555555555555555555555555555555555555554555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065268991808 0x0 D0 7634 = true := by decide +kernel

theorem F : RSFrame.finOK 52065269000000 52065270000000 52065269997704 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500105441010100541415455110450445505455555551544555555555551554550455555551555555554515551545555455551555555515555554451555555451555455451551455555551555555555555555555555555554555555555555555451555555555555555555555455555555555455555555551555555555555555555551555455455555555555555555555555555555555555555555155555555555555554555555555555551455555555555555555555555555554555555555555555551555555555555555555555555555555555555555554555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065269 * 1000000 ≤ n → n < 52065270 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065269000000 52065268991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065269 <= b) (hhi : b < 52065270) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065269 52065270 RSData.cov b hb hlo hhi
