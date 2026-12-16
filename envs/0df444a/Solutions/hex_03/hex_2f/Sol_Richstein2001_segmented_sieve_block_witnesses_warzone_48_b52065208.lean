-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065208
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:39:07.961571+00:00
-- url     : https://prove2.me/submissions/8d982381-4ca0-4756-953b-92173f2acd43

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065208. Every even n in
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
  0x80e6ab0067c481662aa3680348180af8001a237b6c002414d82400189af594001e08005ab0fc1f08016080beb700021c805a5d86d00050127ff00028367a4000120effac001a08000f1013048805e0857659000174801459fbfc0016080059994cfc8801408001c90b509080360808b0d0035b4803a29ebf000120c1aac005a080335f003408805c3611c0000c1ddba800060806caf00169480181ba63c00a608018e5059e2080fc0807589004488837a082b32500074c843614b158004a0d0c04011808070f9001a3480122141a0003e09eddc002e08000590c2bc8803206827c001e35f7c80030252068000c0803dc9007b7080580803b71008f40806e0804b6503502c805e0802d3b014e088014080d427000980800c08cd3800461db55400e6080c065002230800408007375465b88014088e6eb000020805208001b107e1449622,
  0x804c4b0284b8802a098f9400480800773026ed4805608007f7007798818c6a77b000242826e800180800fa3201488801808012310317988034080006d03c5a08030080030568e380800c0800337006a6880263a9e4c015408002d70c68ac80f208000a308000b502cfb1005e080025f01a4cc80180bae7c001a22e0d0006c08002392d222881f622a55c01c808005110589bc80f2080aaab00a5b880ba03ad9c010008035e7000d2c80a4086bfd70000c48064080023308002a100bdb500380800a1f21556c801e357b9800968b54640010080026503ad7c801e0802089000780805c0802be7012a58801c081eedb0000f0802008002dd15053080120885f4006608009e383246080ba08825e500001c8010083942b00069c800e2803f00118489a80003c080080f0475f8810808000d30207488044080033502ac1081fc08002f9081828800c08002d70e2c208008080005902c8f0801e04b10c003408016d907263c833608000ef32f94080b6,
  0x450e4000147784f800060810061000ca4800c10e9c40012081c500042091004004e080122b036a3080101c34d000a2036b64000808f4cb700001c8070080402502b2b48030080175d04acc480202a5a9400a842bfcc006a08fefe90000188042027aec01a40800097019f1483a21f18c8040408007730191808040040e00002611d3d4000c0d21dc001008001670250a480026b96f8006c08014e30c6760804808ed50003c080b65900020880220785f400a819734c00920406600040070e60003e0aa11c000a080c55f000150805408008f522f6988056080147100103c80187e446c0010067d4c00260678a0003a53ecec003e30439000a0085f6a500009084e208563c02920800fb3001d88800c08607000384f8040000c0806d7b01272880f008032ed020cd88004080258d0006c08054,
  0x17a66c0062080102b002bb880de08001a300a1ec801e0800611005c60800408085d3000d38805013649800640800c2f009990802c08146cf000158801c08002a5006ae0801e08001070247d480180800f0d02f8ec8054080024b08002690557f5003e02b1b0005a046eec0040080249b0219fc806ed5fb00022c3cd188003c8d2430001808006b900a800804a080230b01b124800a0802303012948814c080009d13f2408270ac5c20022053a12000020a355c004002028c0006041cd0003e091630f00002c80160811cb300094880080a542800a039c258000808001253e3438803a08032f90012b480480803be10524f4805402222400ba08004812e71d880da0308e4008805568c002c0802fcf0040b480040a636cf00000c800c08001fd08009a900771d000608033790484e080a40800e2734bb0881de080385f007eb485d83a0604008808007c90020ac801a0801517081e48801c21b2500018,
  0x12b618000a86f6340050025a9c000408204cb000ffc80500840a8700016480840c5c10f000004804208003fd08004a3009b51003c08097c3000d48812008021d7143f18801001ea38000e08234430000c4803408843e500003c80f8231e6c005e0764b8004808002e700baa8806e080b6a50040cc80dc048ccc05e245dbc0005033d7e0002a03e87c0042080e8af0009f88024080a603000680802ebf43fc00265bd2780004080d4930054f080743542780034b45280006802d130001c1f56d8016e080eaeb00057c8036080092f0231f0803c0803d7500d5a8803e08097d90012dc80046ed9240024ae69fc002408008f5023d0c8002021c2000600800287011a2080600b1560004208026d504cacc80ae237a4002d63f62cc04b4b135f4006239a3e8000a3c8a9c002408018a70018b4806618a740000e08006fd022e748064,
  0x3e481c002c08004a3014cfc804008031030125dc8032019db0006008234b90001f080461fea5c00fe08247f3000778853a8143f40336080003b080009d0cf9e9002e128c4c00380804a81008f2c8018080536300041c802408b3acd000074800a080017f00c630803008005fb0b67f080420eed64002c080135d01495c800a0813c43002ca0810e0801ea10b613c804823325c000608072e3003f48801e0800f29030804804a283be80054080085f02471080220371c4002a84d5d80024076110001408054c5000b68803a080013d08002e307bbdd000c0808ac1002364803c080a5d900189c801208006bb0800823002641001e080011908001df04aebd00421b060000360805347001b3c80421ab6500024080061f9ef4a88098080010f02aef8803c0b06e0024408001d301081880240800cfb0050708024080064900af38822e080738d002cdc832c0408ac00460800e5d02d4c880c20bec707000004802e08013d5005dd880180402780050,
  0x8040a30021808010080155f00696080980802b5508b010807c7b00d800440d3910001c080083f229f988008709f280024080038b031ee0801c080007f027be8800c324e10001a08000c56cbf748004080a46300024c801a08006470470e0802249ad3c002c1577ec005205b4a0000208002a101024c802a084c417000088800a0836299000504800e0a2eb41000008804801dc18001c0891409000090803605234400c6080010d08002f900ead903de23db4c02820807c19005e68825818127800200800be1011758808a04ec94006a0805c2f022d40803caf3ab800500c00b8004608000bf08000fb69e34d000e0832ecf000080800c08069b300071880223cdca40002387f2000300813265000ac080360fc14c00a6080e73d001458800e3e725c0006080179f02702080280f0ab00018080129700b5208030080033503ed00803e03fae40010080b345002a54808c080040f0092e48010,
  0x825da70000908012a4577c00960477c000ae080127d119f1c828e08018b3175488803e13ea34000a0800223041c58808008005db179e5882280bc40804120800209010e24809e08201970002088034080052f0c3ea0801a4c9bec00640b3634001e274f3800389f40d8001e061e1c0042134db80048085e2eb0000e8800a08001014c4c4c801208507010000f080080800ceb0184608040026ee00032057dcc003a496c6800780225d8000e5fbbd400d608000a3038850800214353400547c9cac006a1549b00008a68a40002401a1b800640800b1106d2f086fc03e808015e039d9400420800fb33422d8804c0809f0500036080082325500042269e6c001008284b700060c801a0891b2b0000c8801e152264001e080025701ae00803408005bf379848802050eeb8001c2780a0002617cf3c002a,
  0x800137091ba48040271d640012054270006c080092f142968826a02190c017405c01c011c08023a70020b4801208000c1168880802a0503e4004c95202c02be1ba36800441fd290001808027af004d608012033ae4001e307700001208080cb00b194803609ca7001180800529029ac0801e0cf21c02586b730c004402fd2c001c092964000e080031308ece880240801a69025d50804e0803bff032084801808795f500005c801675cdc800082f5a38003a216f240002049c10000a1a334c0032d957a802580803be100116883d20802ec1026a5c804608051df000f788086056684000608000df08003d106af41003c08008f500df488028080c07f00976880080290c8002e05637c00246c834c0050080076d2db37480164bc228003c22cf8000140277a8000a03714c0030080010d24ee74802a,
  0x83682d0007508002080362300bcfc801c25da24002c4550e4003c8fb24c001007c11c003208a49530000e0800608001eb03899c801c0c9e4c00f20ccc880012200000d7d947cc0a803d7d40034aca58c001e887be0000601be4c00cc08029d704173c803e02f2c000c60803a2b009314803467317c0042080a49b00070880c20800335004b1c85860315480056029d9400a608011ef022ec0802c08002cf2fb3a8804e081979b0019348016080023b02f6a0801431dc0800243bab5000460806b1100120c80183ef8a400e00800be1a9b22c8004080f277002cf480207b8f14005e083cf3b000150805a081064300036c809808002ab009344800c080312100146c81c802e604002202e26000de2c11ec00d208002a50f4c80804a087444900002c80400803a1500042c81380fb6ac0024b2e51c004a080015b336fe080047766880002,
  0x942ae0006211b2ec0006d042f00036080a3fd00b5e4811a20885000120804f8101f00c8012222bf8004e10454c002a71b2b8003a0800c77049614825a0800f7f0149b0804e0420ac0082021030003238a1dc02ee080759d001870823e08001b10800347010e85000c902c4c00300800de717757c809c0cc4ec000c08086c3004ca4801808009430106a4805a37fab80060080b38000e08008db012754809c3bc4dc0072592b70003c08306b3000098801c0803cf10031208032080181300e97480780805045031a6c82bc08003df006ce4800c080de4001a0804513017638801c0808fef000db08042082663b00057c8006080587b01af40803e08008f508ea5c80480800527002d34806a1d5920005408028c100ffd8800808000e902525880128e4d4c003a117e1000fc08001070169688096080033510a1e4826607f42002260742ec013a1434a00118,
  0x80087106bc88800201a684002a08352430003808004080065b2c24b8802a080229f0008ac80180805a1f0008dc806008031b1095f4c80323daef0005808014b11862a08068080c51d000130809608005f3014cb48030080124122522c823e79dfb801da080037102a48c802c9a6e0400300bb2c4000408276b300044480380c8bcc003c08005510d92c480b23fa4b803cc0820e970000f0805a08000e30800107018c5500a8d1ddec0014023d2c005a184fd00042084bdc1000094801c3d655400200fb35c000430c234008c0da74c000c0c83d4003c0b4f8c0048085394026208023d5000990811a0803ae5000984801408028d5045f9480960802e19075b68804608005a780982c807e080bdeb002d0080266f62a400060b4fbeb000008804001ddd8001e08000e508000fb14f52d000c7e221400b408001fd0285b4805c081179100232c80a80826dcb000d8480180355e4000a,
  0x5248000887bef10001455b32801060313bc002609214e1000010807e08008e1029434804c0802ce10022ec84a408000e3026484801e6c76c8001402e2500004a6c998002067ebf8000608007eb03ca3c803a080158303868880020bc804004602a7380014080c029000d708096080041b01aa7c800c080238f0cbe54800602fb6000780803469001f10802aa989a401b0061dcc01d20804e8b0041b8805c080145901aae0805a16678c0034080061706cb7c800c26de34007208a1f80084180000b4ffec0801808000c564641082e208000e303b28c804e0800dc9354d50800e07423c003008001c1a0eb2c80065937980016080230303492c801408001071066348036080002f18a108800a083de3d00006c80680801ab1000cc4808e135678007a07cd84015608021b500db9880a80800eed0222e8841204091400320804945033d30802e0800e9500297c801e,
  0x447d7400320803173000970803088135000a8080024b3d8800801008000c108003fd0128a100aa08075d900029c80240906baf00001480120d3b20003608c6d3900005c83ca0800e3501cda080240801f9d11b2d88056080a7bf000c34809451414c00fc0817e7f0002dc8018103eb4000c07740c00200bb85a7000004803094456c00300ba44c000c080090556179c80ac08001a3075da4806e0801b41009f28815a17418c02a870d7140016080009501a0b880c2081df4d000fec800406bff40050080ae4d00057482980648b4019208002d704681881e83c8a68001e07d4140066080055d0055908028092460006008002ddb9f460800c0806ca9000378802003291800040800c1140398080200c65c000720c7e4c00f60fa87000761125e4002a0a63b002fc991aa800040d50300024080007108000891c6849010808006df0020b880021ae474002a,
  0x4fd17805f60804b5900305c80180c94fc0028023e2c00680c5ca87000004802201d778001e08017b900390c801a0ab05130000088040029e6800d4cf7fa00006081143d00508c801cdb4cbc0002cef888000c08006fb002200804c08390a90000d880244da5a0001e3135b4003002c30400666d8d68003263876400b2208d1000382dad80008e08001a50a0dac83926d0e40002436ee58000c0801b9d0048e08046080ab01000804801a26ada00010035400003c01c6f8001e73a0ac00360801d1b02c8e0846e4ca9f4013208000490fc2a0800608012af002c1c801444220400360223000016080a6b5000a8c80140800a97bbca7480480265dc001008000b311f60480a418020c002408020ed001f3c800c0804c5700ac6c8016081f48003845416801060800b1b0133bc821c08014e306e3ac81b0,
  0x81043900108080440800989308018801815c128001208985b100002c802408019ed050914800c121984001808b7e2d0000748030c02d7c001c11036400680804eb5003634807608e7400048233df000320821bff00007c811e081196b00393080481497000030081984f0001e080e4086ce803c203f23c0040080451304281c801a080015d44f020803a19743c006618d620007808005e700a05082cad5486c010e736bc000a4080187f00c2f88010506c88006008003d7157368800228b8a400a606af980002082434d00008c8036028da8001008010e74288f8802008069c10004b8801c08000c102b5c0800208759a3000034808806cd74000202e4c80034038c40000c023fb8002c2a24500006080015d080083f00b40500a62e93980008093b1800ae1a2d3c00c008d339900001c80e2081970f000528824e0803b2100a8d4809a,
  0x3d5840000223102c000a04a9e800320805a0d022eac8070023694009e080004fae8008809a080461300039c802c3af69400520800a8b0379388002330dac00126289f00004094a28000e5fb474000a090f7800d80802db503133883c8080064d29433883fa08000bf2f9acc80082a7e4c000c048fbc006c24625400360ce818006c08000a710a360800450e458002408002ab1b459080260808d0d0029e480040821ca7000264805a0ce50800120808a350004ec801e1dcb08002008025731058a880300801f0f01b328802a0c37540046080024b06d188801208005bf005424804a08352ab0000d0807e0800df31c064c807c08005b30083dc8030080078db293a4803e08001df0e40a0800a08007f7b02ecc804a0802f4d00399880420fd41407ae31f03800720802bcd00066c80302757b400ba08009a301cfe08020083196d0000a0802a03adbc0046,
  0x8083ed0003e4803e4a0f20005408028db04b5a8800c08122e7000fa0801c88c9c8001e081bc130011c4802c06fd7c0048080005303bfcc805808006cd005b14806e041198003a08008bf10fe3c800e415268003c0b6c90003008059f3004df0801c1025e800a40807d77000f708136268524016820cd3c0086081c79f001c78838808001330102a8805cb8e8c00058080a6cf00189080b608001f705fcec8010080006708000890600cd0224080137b173ccc804802033c003c080d94f0053d4801611fe38002a0817f4b00135c8026c09de80012080011b0ea2a4802a0801d6900173080060804e9b014b348036315ef800763a13940018098757100000c8018069edc003c0804f0903741c807e08001150113e882c6081279f000274818c08003e5129e548034080025110749c800c0811baf0000fc806208026270964f0834608006ad06999c8062081723d001d80801e0809bb1001bac805e0852c930001388024,
  0x50a630003297af9c000c0a076c001e08001df080080f00b51900160800133063a5c803c170d0c008a0800eb91a8920804e080112d001854800e08003b30147c8801c0804bdd00609080020807b010013e4800608006fd010f60800c69db88005208000a304c3a481560800bcb00766882fc180000b0800043308c8100ae1f0f64000c0df5c40030080753b002504807838aeec000c29ebdc0024080058f1a26c480040800d3f027504808c08000ef6862648064080d9eb003ec480560da0480364080991f000300808408003a10718688086081297d001d448018064c84000c067bec0016530118003c0803b9f0030008006334d1c00240eada4002c65106401242d3714002002f144002a08019db092a888018080179b0efdc8804008038ff0006d8805c0ba0d000040804f8701726880a2080026503ff0c810208001070c0fc0826c0846be300008881ba08000d30328d4803608005c90325988396,
  0x76681c00161d6d3000060818fd7000bdc80d8426eac00240b160c00ae30ccf000420273e40050080011b08001510232e5027630020000365f269400047a3bd400680dbc64000a4850b8001204a9340008ac539401e4d47e94026c0803bad03dad48066afc6280276309254006a080ca25003e58806c33291000380802329000800803a08009d9005724800609af80009c080003d060168805a0801e2f133be48092080143b019690806c0808f710062a880a00806631005b9880203740d8000401eed00006080009d017f348032a169e0000408000ad77a978801a04b35c000a0804f2d0002d0802c656c1800100800089080035f068bc901a404e1b00744080001f080002507ce4900020801147000dc480662e8f98001c08039cd01b6008008080042d0199108018d3774000120800f67043cac8046081cc750003f0801a0dda340046,
  0x1be78028867b028000a08005650054fc8048043d04004a8a2ae0001604f0ec002a080026b080059f006ba1004216161c000608f370003c15dba800140805747006ad08028080f3af00012080240801327077cb88048133d88004e080480b010824800208001a308003d100c029003a026994001808006790041f48018b2bb7c001e14e5a80048167e98000c08d690006603137400a405a5ec027cc865c4003a080006717de708006080083f016df48060081dd130000cc802c02cc6c0010080002908000df15b2d50006114360002040ac20000a08000a704dd6c802a9ffeb80018058488002408018df07c8c08024080224b003b888050080001f08000d30955d9016c080006d08006a303f00103aa0800b8900c80c80280809af700023480560801a0322151080040bc568000608d80400320800ec304b8088078080202d00281880ca23418c000e100000d8709e8807e,
  0x80164f0023288030090a01b000018801e04d96400020828d5d0002a8801858d4b8002865bc98001a080e65300024480460254b8002c1000011d320508010082650d0004b080c6ac9adc00f0081014b003ce48174080092b0f632482b40be7d7f00000483d028eb3400540806b410002ac80200c4ff690000048024089138700008c805801ff1400326d00d00010080033d08003d10139b10018083af870000c080380801ca30cc250800a027cb40042080132d03fe58804e08040b105c7548050041b64000608222370000d0801008004e108008ef003b11001e0800c83161afc8018025bb4008c080f077000a3480120800b8d00894880160801f7b0f5e4480240801f9d0688bc804459e2740010080064701f56c80e6095e40003c08043370357888028094968001e0f35dc0018083ca1f0001d4805008818ed0000ec80ae16afb000c60814183000a64816208000e308002e7019cc10060456c800192080f23b0004cc811a,
  0x8005fb7de7408012c3afd400b4080151f0099b480140804d2900056c80d21a2d08007e081f49f0004fc829e1723b0001e60143400560800a39003818800a05114400a4080127d09ba1c82ee0803c43001bb081c83e9e00001c0804a23001458801e0800083b9ad8c800c7d86ec0002084da110003d080164dc0040032082cd3b000160803a1f5e94007e04b1b000a408624801680a3c1730000088030612088001608043f1002064801416d02c00d008498b90000b4802a085e10b00003080440800a67ac4ba880b211c43c000e0cd65800ca06eb74002c0a114c02ca0800bb70022e880c608000a705e574801607c9b00006080bcd5003dec802a548a30003c080389900052880120485f4002a080438b000d208018080ed2f000750803004bab0006210d164015c08000ef396cc4801e64154800160800649008f348032ce213800a0,
  0x11d27c00140624a400661aea000018229990003608000c112e6a480b4087dc40462b9fc0803240800259080041b00ba1100180800ad9217240802e08027c1018edc80ba080959f005190806c08046030003a8807a913f8400700b0fc40012080062309f420802694a1640082037470000e18c83c001c0e658c00360800b8d0ddfd0803208004490f4a548004071f94001e08ad5a3000018805c0801655250fd0800c08410390000e8802e085e0f3000054800cab1ddc0012080022d696c00802412f918003c027b40001244838c00302f1f0c001e1c6380002a08bb4e300009c80129cf888002a0800eb100c99c8060080002f13586480fe082bd7500012880d20801d3f0063d4806408009a3a95b4c800225bad8006a05f42401ce888f180002080031d0081148012073850002a02096c000a087f10300004880120800fe901ac7c8012,
  0x803bad016c08800601aa24002c168754005a08000895e2e9080a21510e400a0232314001e081a11f000c30821c08001bb0bf38881d6080031d35ebac80e408006bb06f95c80420eea80002203866401220b3eb80040080080f005478803e087e01f00004c803c08172f100014c80220af2c0000601977c004408040610439ac801e0800a310d6f708028080032b00a4a08060202aa000360e2b540006080340f07b8e8803e080801500134c80120802773013f2880903996b8001c16c0b0009604f4340356080016700b7f8805a0825fd9000e14804e08aa5800640806859000600809c08015c5005838813208974a700009c830c089c1c002c083523d0000c48004080137b001aac80060800ac1099ae080680928e43000010800a0939a9b000024808054679400540800bcb073e04801eabe018001c0208e00032086b9c00700801459001104800649fa70004e,
  0x856cb300016c82761a6e2801fe080038f0f0ebc80760806011000b708098080b449007340816e0884ed70000dc804808059d1002974801008071db005d54801e08030910018788042243c6c004208002390069f08090081be29000930805a081dce100008480069e51100044081e76d000a18801e08080ff000a0c803c080026b080065500956d00641ac00401080aea2c00320486f8004e020224002a3a45780060062f3800c4067e6000ea03ac44003e0801b73022b5086ae11ecfc00e816ea8c00380804ffd03b8c48034080115f0016bc80200801f75096314802ad6fe28003c080094f001f00800a08002bd08003a900d44d0006080002f0691e0803608019a9000bac802c06bfa4007e637a2000040814a2b00103880060800ae70134f48024080a243002ae4802608009ad001958800aa38a5c003808003e500d42c804e111c680058180000b7fda7880e60836bdd0001548036080011b08004cd02f5f100f4,
  0x3a14b400f0080028d02d05480180802d07006d1482904a2934009c080f22300296c809c0805c2901a64480d20813379000cd080520800191026cc4802408044d701035c8042178ec0005008003470065208216ad5954000a080025718d320802a0800067080015b121435003e08060d900ac70808839978000ba0266340024cf8514009006560400060818ebf00016880c00812a5100019880083e84d8000c1e66700642035e84002476e01c00040eda1400420983280012080016708001d301da85001e08001c9026da880360800241080044900942d00560731200010080090510ce0080300802309007560802a080097700339c80b00a52e4000c71ff6c00dc08c7237000054806c08016330093e48030086e4bb00017480c221b2a0003a1463c4001208005fb005e08807a080ba29001a2c803c080051515cf5c801c080079d022494804a031030003441e008001a08005bf00454c8018,
  0x800139080014b01f4b900361273ec002c080026b33f3ac802e09404670000188042080010108004ff038d3d0030080059f06975c801a0208d000700803a51048210802ab643cc014c08a454000622c1f80102080022d00eb1c80e8080c51d000384808608022b701fd7881e60803c35002d1480220804369003078806c08034a500327080381f132005860fb214000608003010c9cd880241b2a00004a0802ce100091c801e08008ef00f1308028ab0060006e0309c400224c1dc000321d4b14001008001070bb20c804808018350026ac800e08ce90001c1db608001e204984003e08042b50003a08030083074f0004c0805206bdcc010a72de6804e008095f90007b8804c0802dc700b5b0805408067cd00091880560807c31002024801e0801f99053ba0801e14f0bc000a02fbb0000608047b10005dc80360815a43000fa8805408048f7005b5080180800f6b003300800201ad140004,
  0x9ca93c001c14a4a4010e18f3f0000e082479700119c801e97e8a8002a18030400b2a55e20006609304fb000024801e0803b71003af88018082af6b0001f880027634b400660aa1f80030060d88001608043330023f4801237cd2800a80c196800740800095725a7080460886e2b000054806c5b212c007e06c21000f22fb44400901d9d3400ee0c5d30028a0cc38c00160804efb00039080300806a9100a8308012080002b08001af0e219500c05e6f5c001401b9ac002a11ecd0001e0800aab0334e480245e31fc001e080002510b49080280811bc30023a080360aca16100000c8032037d5000e239d2e4000e5b97b0001c0800b9b0aea988014080743f000b308358c6d0200090080040f0b4900801a1f2724001008030d7052284808608004fd546e208024729878036c080003d04088080ea081167d0021bc8082,
  0x191568008a0a5abc000c08433c700021c802a031758000808030a9005ca8835e080169300321c8006080ac370005108006080011b00e64c80140a1ef4003a0c0d68002408006b9a1f1c080aec205a400060800527054b888096080193300096c82a8080015b08003df00d02500060800b6500817080820807e550002348056248f6000a00fe2e0000e08033350520f480760285a800c0080103905cf8880900810d53001758808c184b20004c08003a921b2c880cc025e3000b604e41c000a080018514dcf080140801bf7034468803c04fab0011a4ac50c00e207ca2801040800c9d4d04d080062447d4000a031410003c023ad8000e0800d8d00118480046a3d34006201fe5000be226d3403c81b9ee4037c6428640026080028700c7008004084a90b0000d880742e6eb00004155778001e0a8406b00000c801e080008b08001f30c03310026,
  0x8001af014da0806c05e80800129f802c002403000401c62d61b000860c5f653000004801c08003df02b6ec803e08089ef010d30801e08020ff0012a4802835a024005c126ee4006a01eca800680801df9029e18805a40736c010c02193c01349077fc0022064a1000146408b8006a01bef400480803d3300050481a608009a94c50c8801c01a6a00138026f1000060800b654a480480140818e8f001054802803d6bc0020143f8c0034030c9c039e28fa7802c4080ac0900148080160800a570758dc805a080002b10ad60807808000350800125043351000802cc20009cd165580054701a40005a03d96c002a20b138001615270c006c6e472c005a87b400001806ca5000ae4b41c401b2083f283000110809608082b5000e548030a1c78c003408000d301ccd48066cc46500024,
  0x800fe9001220804e0f2884001e0801f850fbfd8802a0829f330003ac806c0b19c4014208000a7c1c39880140803dc1011030802a0816933001a84808408019b104d6ec804016a0f4000e0819b3d000388834074d04801465600a402348052940216020318000c0800edb1f2e80801eb54bcc00120801ec502a3e080040807a23000b28801e086bb8d00006c803208000a7033508801c080021d7ca4c08054080006526e6c8808cd21280002208001a5d98414802a080fc6d0047b8800e0801b55001bdc80280b5104005408003b30064bc803c08008e101995c8086bb85b0001629fc4c001208035ef008a0080aa0802fa5000d7c831c04d49c02640851cc700003c803c131c9400667396f8001a08009ef002914808e0808c8f00034881267f82dc02341cb51c000c08000493a3824802020c474004e20000050800053627cb1001e080658f01034c801808009d90053ec800408012df36c09c800e,
  0xd72ddc001e080078d0800821002e690008188f48005e0a1a7b100000c801a082bf0d0001888096a3a024036a08073df008aa8804201eda40020182dc40028d711bc00360c7b180038899c48000c095e741000010801c08348dd00016881580801d210009b8806a4198bc019408529c100003480180229cc0036082f9e90000d08078373fa0004e0a8fd400128bc960000405ca7800122ee74400aaa32be00084310828000601bb6c001008007d300888c8036080142f1405808096080359b044e2c80de080298f00061881800801139017da8853c080201b02f32080720803a6d01bacc80100828ad10000848014082fd5b00004c8022d89b10000e0d85fc00280e5d4c00ba080fd51003e708156080006d02781c806c080d60f0083c480140804c7900133c8004082f6150001ec802608040df01009080160827ac0008080010704ad1c803408006535b79048026,
  0x1a532400180270140118080534500686481dc020f440460080019911b58480e60801ebb0039808036d6aa440004080102b0015b480d806e6340056080005915b99080162a459c002a02121000680229a000464527e400141f6f64004202c4880042080074b00f2bc80b8080098900a7c4801209d650001a17722c002a030778004606cffc002007aa7401e6080059f0060b080f49b88d8043a82ccf400100801567001a04800c15b64c0008090bb4003a0800a8100e688823c08038210046a08168080c253000230803a044d6c000c09e6c40012080098f00e8e08006080092f47cc7c803c5a216c000e08003378015c0802e0800aed00234c80361525380036080085900246c803e3026f000d208068d10031f480600800fad00b7d480a20b689d7000008810e08024170036dc8178626874018808005cb1d842c80dc,
  0x4daf401360814999002178800e771b3c000a08088030006a8805408019310126c080083ae17000a2080905300550480c60901a00136025b0c003608018710ee42880420efc04005a36aa10009822aea000844e4d68001c0e86e001f4035c4801e60f2bdc041a0f3068002208002d700dd94800808053410004248012102400001002f9a0007808010f301c1d08072080230908eac480140aa32400160801aad0103388018080063d002fb8800602f274003c0c1c8c000c0801a5101032c801e0802c57000b108030080220f000ff0804e0803aa500a3a4800e1de08800700800185019008807e4ec5dc00264b1330009ccaf448003005c97800ee07130400f016434c003608003fb009a50800603ef940012067c800014d34e280040080715f003ee8806c0803ee1018600802a055f740044,
  0x8123cb000104804608003290403f880180f95e8006c0a9a70006006bcd0005c080e4550002088214133d100042080017529a3cc801808028d9084474804e08000df0ff000803003936002fa064e24017409d2b4026c081e30d0001dc8006089c36b000020805410bb080034080452b000c9080ba08008dd003a5c802a0800a6102fe38801a0800301075424800a18a140001a080f877001d84801e082fa370005b0805a0829a97000094807e08001f3080024101cca100700812e0b0020408038094383f0000108024080632f00065880120806b050004cc807e01df1801ae143784000c0800d0100369c800208002ab006eb08076080002508001010b7e950018080191b007dc4819a0486a0027a083be450002dc826c08000970271f480045059a4009823bf3400100800dbd0f0384804408dfac003c530b04004cd4877c00a817fe5c0044080749b00fb2c804008047c301499480bc08003df00ab4c8048,
  0x16e45c000c136e24004a083d71d0004d080ea0801d3f06b5cc80be01fec000020800eed00303480124301380070107d18045810020800f648a3ac000a2a538800b03b7a880184066ae000140856389000058801c047f40004a08031c700559c804242c3b8007c08001af0299708018086d00000ea50b8400300819f3300015480ee0c883800322dcb44007008002b308002f501442500142314dc000a0806c730022388002412564005808007c90086c4805a03c3c0001eca7cf4011608000c5080048102ed99002e0806ccb016c8c802c080b3270001e4802408092cb00395c80d608000b501a7f0809c0803ad50052c883d408002770ad350822e080ae490012ec8042066470002208921400621691a8015c4ba6d0009a0800c9d07548c80200ba3a400360800e172144b080042467f800420978e4001a0800c0b03adf08006,
  0x8030710a161c806e0800139080023900ec6900164d65a4008c023b9c00482b99ac004623e3c80050081000f0022a8805808000e908002d702f179004e080033d01a5a480200e97f401ec09a49c00120800827c115c0803a080076d00ec7c804a023e4800be0e136c0008080024b13984c802a080597b0026d8809c08002f900a5a080a22205a40276080059500539080340591d8000e528ddc010e0478f0000608000b50240ac800408018b31219bc801e080002b080009d26f2810066084aac10003fc80d4087fec01b008009f546ae948060c2ab14003408007130c0174801208000a303be20805408093e50001f88014212810005e08196bb00009c800c080665b0053ac80300d3f8c000c4116e4002a0800301005c7080060800eb15afd8c80380b7c2c00460dd5380024034620003008001a50753c0801810f5f0003008001fd00f69080480801ca5010920810257f9cc0030,
  0x8359c00d008019c70f12fc802a0806fcb0013208002030914001e080004fc934a0804208157870001cc80040800907385e9c8036022b48002a0800e57021714800e305108020440c130043808001b795f380823408578ed0000588010084f4bf000078800e080d2a300416c800608110c9000190804801dfc0008e080006d032d6c805a07ad3000124a664c008c08015170080548016578aa800f8082018003408005e7079470800851382000647eb778000c3e25c000680bd9d00082081df990000fc800c080002f061a1c8086058f7800285653680042145c440096081ead30000788002080077900a114814827117c050025b7dc0040080e7530002048008080d2e30001fc801c08009ad1cc2e4808608001b14557a0801c08006798dd4288014080edd7000100805a7faec4001e16c390000c5df71800100818a91001338800c08129310000c0804e,
  0x10f82c000a0da2e000140800623002cc880060689b400cc451a5c020e0b37d8001a080071f00412c800601e3e8001808000e9025c78804c070e90000e08013eb0d82e480d608005f30056e8801e0801f910f9a8c801a650e8801d221bb14044a081fc1f000d80807e7cacac0060080074f0021fc803c0803d0d04af4c806e25931000280801b6500db608008080112706f7308024080008009408006530170a0814a86942400d8080cf4d00084c80320672e80018084c4210000988006083231500005c80100865af700015c80e64dad9000d808003f1080042d004f6101060862f5f0000848002080329900a79080060823c6f00015480287f560c0062080110b3770508214084b575000078806e063524014e08013ff01dc708162021504003e13475000900800679015af080100ffc3000260f8a940060081076900482c80ae080007108002c504aff900d605787c0014,
  0x39b478000c08001f7ad92b08098080049d005f80810c06b41802d00224e800da0809efb002dd4800601c2b80060080062b0052a880220e2a4c00260802519001868802802ac18005008012730113d881840802eb1016bc083cc021ee8009603decc00020847c8700003880060827ba7000cbc80220800419038448802c494bf0009655b5b4000608015b5002f688064080d50b0021f0803804be600022082b98b00066c808635dc10002a080d25900026c80c0322e340052c8a9180150081748900025880aa6f8d44005a02107000220739bc012033da6400260800373080039700cee1001c2e26a8001a082a9eb0001dc859a5f0300007c025de8004208002cf01284c8018077454001208023dd006f90806ec2446c00640800029080003b30bcf500120b4558001a079b0400180801a8708a004801e080032b3ce068808808000c5039d088062,
  0x524c6800de08ba9c0012080157d06a2288004059070000208011ab3d1af480280815bdb000da48026253850002aa1d52c001c046134002a128df000120261b4002a08001df0189a880300801c4f000978804e0b0ff4010408010af07fae4803c08008ad00fd84801608023c9033f3082d208d1e8b000044813e08000f1080011b092cf101b00800a6f9d6a50802e08004c7035a8480540800bb900321c80781892c400240800419008cdc802a080092b002280802408000b50800301034d59008c058760029a08006470182bc801c9ed42c004e08002395e6cf880120819a1b000114801a080321d0069408094070f980048080d98b000c18801a13db84006c4b3e8c031c080043f011ed4807e0800e4b012f48801831d388001208010510116dc8008081997f000c4480ae1c72e8005e0271bc000c080c293001cd48020080a12900102480600801bc5029bf4801825220c00582971ec00c6,
  0x801459052d4c801e0bcc7000ba050a6c003002258400aa0805da3000818807e0805c2f0003648034080151f0024cc806c01bc6c000c080134900639c80c008916f70000fc8278154e7c00b20800ae506a740827e5bc264017408012df00d414809644ee1000662d1de40030080a577001034818c081314d0014a48034ad6fc400320800025080094f067161001c7a97d8001e0800259cc4b3c80600812340038080332f03b0748012084d1830000b88070080d1590002588054080026900e190804208000a37e27b480300801b37001fbc803c080c767000b94807a082c2ab00050081fe0800a813abb148126083b180004149250002aacc524002a0520980066080b6b10002c48008080cab50028cc802e0c63300018100001f0800029131a61008411161801f80b149802c60d5e9c002808000f100ed3c80de0800e090357f081100cc8b00048068ea000cc09033ed0000388258,
  0x800607055770801808014cb037fe08006098124004e087f7ff0000488002080175d0ada0480a859a1e4001e080c8390052d880481b6208000a01b75c002607e8a8000a0800db7001044800c08002d7005c64803601f6e00048080013d5b6ad0810408759fb0001b880c60801c270057d4805a133b38000408008f951e40080121076c400120814b0f0007688018080035b5dfc18802a06f60c002608622750000b88042035f24002806d8cc04fa74eba00418299cd0000e0c5bc40036022388002a080010108002570c925d000a08014751ca700801208008a501f50c80560804dc900047080420925c830000148022ce9ec8000e08017b3000e2c80420802a73000ff880186e9ed8001e02f5f400160df110004a67eb2400588ee45c00300cdf14003e080507701c010802808000470c99c080020800355007994808206e47800240249f00012,
  0x33b00019008053f3001260809c1fa118004204343400082b4c44001c080007f0369fc803c08001757d68ec8014080683b021584801c022d04000208000e30415008016083e02f000084803204595002740808a850020588192033d2c0096080052f00de18801208071630125ac802c114ecc001e080040701d780805a105bb4003008001df0140ec80640225b40056080215f0980d8804c9755a00414161208005a083b3c500006c802c08011e7061804801c08004c105670c80680800829010714801808002dd047c9c80160a2eb800180805e45022de88044080335b0096d0808858590000ded33bb40090090d7400c2510b200046080026908002b303e91d001a08cc6000600805beb000fa0800408033b902e6388038146d380054069e00008ab9ef54035403361401c8080045d00c1fc824c12b1bc004008005934dd90c804808005030062c4801e,
  0x80146f000f3c801e080001141be00804a0d5d3c000a0801c27000a38800808012b3156628800c08000bf070090804c080594d0074b8802c0a45c0003c0802501066bf88004c1dc4000600800115ad8b00802c5efe3800460800257028a0482f00263cc0018080179f1cb1e48582080093510398880120233540012080c6cd006a4080a208003011905f48048044f1400360800b0300b080800a4d2eb4000202dc08009601f52c007c38811c004a0835531000070804608007510090b4802a08008e9045510800c45c3a8003c1f0ec0001e0831d230002ac801a19c8b00088aee0400068080049d01d770809a47f66401220800c2533d91880660800329016edc801e080191b21e15080121329ac0034635d2400120800371d29e4080480814cf50013508008b90c60000a080d069000f8480a80800623031e0c818820e88c00ac0944c3500000c80a4777fd40306,
  0x802b31001ac48018066504002008005270060448054081ba13001dbc802a239c90003411707800560806bef002734807c145af4020408658e100002483d4088346700007c83160968280002d505840078081bd0d00008c800ad994a0003c668d4800900800f4d009168801e561dd4000801dddc0076080023960fbd080140800209010a6880580801273019968802c08008bf017ce0802a0801c190d3fac8006081009700014080480c3ad00048080013300c6a080220456fc007e080032958302080500317c000100801d71006ae08084080089f2888e8806602283c00723580380272080576101539484d808001072eb3cc8122080042502b850803a081c8fd0001bc800606c8d000321c2bec0040b46d4400621fa1f80084211120006008058970003a0800c08003d70a04d8800402f8800008020e70002801d22001a408002cf08cfe8804e,
  0x80004308003d10d95510016080036d0ada248018080009708000ad0bc335005603e728004041707800200800115080070900e6c904622dc23c024635772800400803491000468803202ac1c007c082b3d900018c80300830c8b00012c80fe080015b024a00803a080bb9100ab6c80260413c0000409cc5890000188036152c940068021cac0016088f50006c0800e3500b9b88002359dd400dc82140c008c02741c0006080134501c1d880400830521000108808a080015109486c80500364cc008a417170019203052c001c080079d6fb90485d208010392abe3080120802363009fdc803c05ac2c00ac080191b012d2c804e0800eb90096c08020036100008208024b50014648044080dc8500640c800a08004077fa6a080d208003f5080041b009c8500ba0824c17000228804219d21400186b2464000e052018000a01974c002a071bb0000e080160f0012bc806a6b4ea00012,
  0x8001eb08003130245410054091df3500001880300803a7900c52880c017cad80014087130005a0800be10014d48012078c3800120800d1f0026848072a04ef0004c0802195032f288072080015113031480260800e1d0a7b88804c080094d00fc9080180cf96000480804d650163b08012080008308000ef121af500080c3f6400a005409c00ea18cfd802400804eb3010ba8845e08004b112869c800a05a888003808186830001e880240803cbf00064080480800d691a921080307a1430005a08002dd85aaac800c0801ca5000b84802a07cc30005e080aa3b00054c804872c5f4017c0800bf55a6284801808085f9003064802240a028002c3549a0004e0803feb000c94801c0800959007efc80ae0cf33000080800527009920803002b9000004b1b358009201d8b4007c0800313a086b480563a7630006a081012d00054c806c0802eeb046bfc814c08013f900167c8046081474f000c608008,
  0x80e74700080c800a08006553e24e8803c0a8cf000080800fd3003560802209a4cf700000c8026080468d041f50806603fc2c00062176480016080073700c8648012080085134918880200803e2f0005788046c7617c001205fe68001a07363400400801fe1000f2480d473c5bc0028021354000e0812323000130800a080065300da648092080003505a48880220801cf3017e1481800800e5d00578482724e86f0001c19ebe8008a0808e630003fc815c01f61401f8bfc7840132a7185801b008024cd000bb88008080635f0267b8800c0941b00034073f3800020973f400280adae4003c08003d7010e9c800e0270e0006062b1e000241b1b3800189e4bc8004e07ed3c00300800b5d0cea2c803019025c00ae0811435000f7082a6080011b09ce3c809642f748013e5511f4023e08014d505a60081160800edb49db1c800a,
  0x802ff9000840801e081a5eb00077480600801741002094806202d4000090080004906a1e0813e0808e7f0001cc800a08001f304515080f21d830c022e080003b0800449046af10004d6fa580486080063d074b5c80140636c4001c13158c00200f89fc002404259c006408024c500a38c80066a23c0006e2fd1b400466d93c8000625560c000c01f9a4001e088e2250000488024080118d0fbd30805a0807a0f0029c4801808002930101648030050a3c007808004e128be64801e08000b308000e306aa41001e0807d3b000d5c80080acb7c005408063ef004bbc800652e740011a080035f007b348076084b08b000060802c050c48019c0800a390255f083b60800067080060d02cffd02ee2fe208001c0802fa50014d08008080042501748080402ce500001217bb6c000c08001cf5ac18c8012366ba0005a081f73300087c800253af88002e0801e250066e480a808edac0020,
  0x8011a53034cc814a080018d0e56e8802a31129c0022c24450007a0801a2d0f530c8120c2386c00460861787000030800c080b43500250880ea663a4400060800d2d019fc880b6080a7ed00065c8016080000d12f30080126ff1d4000205eb68001203744401020907f8f00005080d0080136d013710835c08003b974423880180806ac901b3988034080020b01df40809e18925c00e8080235108fcf48050080e369001c9c800416c7340042080016f0236288060080b1f5001608808408b0d550000c0808008008051fcfc080400800443003b40801422ed4800068a8b6c00ae0c42b0016609f57c009208005e700c2c080d61811dc00120800053054ab080f8535f00007008013570090608102055efc007a0804e350004d8813608001df3f2604814c05749c000c028b94005806f684002411388c00920800c250ccef0809a0801dc513323c80200838569000064805e,
  0x21300006008057d3011f40808601ca740082309690005a23f01c00661d6a90001490ac480060b065a8005e084f0730000cc802608002a508003c7006141000a850a1c000c08005c93788ac806c0800a390022d4803c23ac0c00420800d69001140803803ec900018080018d0800287021561007c08024bb0443888014020500004227344c0052082ec2d0008e88002036b7400ac080006104bf6c808001eddc001cb96d9c035c0800ae70f55dc800a080cb6500589881da0807361000eac8008080058100736c8042080013d08003df0271d100100aa4f0016808035410005408102459864022e03dfe0000e7202440036ced6f800a208010a30074cc80121896500046080654b000d74809834bcdc000c08c41c0010080654d001f74802c080139f0109e4803c58ce0400842fc6d401800813f0d000224800c04f204001c07104c002c,
  0x8004e1016ce0805431ba98003c0a4580002a0800dff00242480b00800f290022c482ee080008b08000df045a1102c80a30e0004e08001fd590de48278060ed400060b23e8004213be3c00100800935002184801e02b27800120fe97c00780d8ce4001808002c508eeb4804407af44003a0801e130050b88060081ab9d000198807208023ad018234803e08005cb029a6880180803ebf000c6880580800c110047e8805a528084001408009717eeee480060859479000040800408000e308001af126f19007e080044501751480187d2014000208016f9001d78802e0800503043b84802a080f001001b7880200368d800be04410c000e0800301147400800a415464004808008ef00fc6c819808003292252dc80201d5484004e372ef000b4080072704c528800a20dc84001a0615a0005a08be2af0000a4806c12c0bc010231763005f8080102b14e32080840801b2f0091c8800c,
  0x806d0d00a910803a0b6e44000208054df004948803a08065e300054c800e9c95180024081ee950002e080100801565035040805a0805a1302e6a480b41305fc0078034fa4007408027a70033f4810c08000ef0ac41c84ce080298305599880aa3f844c027a080a87d0007508026080b1dd0001548028080159700155480020f2cf0004808028df000fe0803004e440009c0800aa92621a880220802da9002c7c81102bccac000a0b3c700008319a00001c7d9268003643c974001e08000a3034aa080a82b959000381b716000180800199b646b0804811b460004e3b6e6c002408a8f8300001c803c080b1b9002b94800c0614a4007c080003d080007f0c7e3d001808007ed1fcb0c800e0800a131adc38801c29d510004e08004cd09f324802c02254400120804b65002a588016080071304ddfc8032085dd4b000058808e08075f500a11c80a4080368b000a6c8004080e071000594807e,
  0x11247404800802ff500a6c480f004813c00429ffb50003c089d9390000c880160812319000a2c80420812ea7000798801e080103d005f04802a0e008800140800125012070801e0835045000244800c081dbbb0004cc80160800e7d4136d08006488d0c0050080089f00b3ec80280926b0300003c80140803235047b6c801608012730014408030080ab010014a0801e08008690e05ec806844c6d40004044f6400206430ac004605b680008c4476b800e8080402b002fe8800c0801fbb004080801e12d08c003c071c7c0060081f10f000b04811608027c5004520837c0807ebb009fd88002081cf150003dc8016080143b06cca8800601d31c00120800a310678a88054080046901e2a080620868ea500017c8066038b1000ca97e594000e081b89f0001a082f407db88005408012b3014170803ca03f18000408024a10d65f081020795cc003208007b513922880043072600038,
  0x8127d8001211e9bc00320818581000200817e080993100017480440800cc72245f4809c0882c6f00002c805e089d64f000018803c08002952aa4d08062081af6900035c805e08020e301701084f213ac040264124614005a080189b03a5f0802006c1300054080444b002548801e080011508001f700ee4d0040081c0370003b48032080030500677880100801f0f011c58801808003730157c8800268cffc003cb6ad04003a0802597000d388008021f98001e06a9dc001cb623a400200c5fe4007608005d18c9c58803236692c007c080b50d000ffc80260ca7b0001c058e1800068c877c007e08146cf00339080200800b034afb7080245692480048020878008a0381140046cae7c800140827b59000f108090c1b9b0003c080094f003338805ad6436c009408001eb080034701683d00547b464400060331f80002080334104696481ba08003b90f9990827e,
  0x814e6100099c80d2080010f05773881f808018070a3b4881fa9254b400dc080026b00f474805008004d506a0cc805a08002ef01d3f8800a080001d5540c4c06608000a708004fd057349001a12fac40036295e88000608010f3002d448018198d640012ba66e800de04246c0060080892300055c801808055f303381480100507b4000e08018eb001ac0801008060d90002a0801e0803fcd0020648024732504003209d9d2b00000882040812469000cd081980802e93024800827c08ad62d0000b881620aa54c0010080102b00645c8042080113907b660802a08029ab05340c802408001ebaefcfc80ba080059938a7b0806c0809b27000e28806c0801db3021de08018329550002408046e5002e688020022dc8001e077314001608000ad01ca4080120804483000e948012080e0270072d88036042a440132086ad80018080095fb8f42880120803df3051ccc8006082562d000108800e5229dc004e0812e77001a908004,
  0x8029bf02559c801e41b3f8007a080030102e1bc80b8080594500062480265921180046080075504d664803e080c7670072d080b208004bd05ac9c802a0ea288001a08c70f700001480d608005a7603a988038080a291003b3880d0aaa4980056028ebc014a080163d100a08804c080027701cc50802a01de74004e08000a72dd02080260823de50000948034751f5c0012031ba8004a52cf3c0136080276d0095b88110040f18029403280000d05c052002121e84ec0010080de1900033c800e0807877015200802a0712840022035d78002021b038005a08e9095000014801c05568c00240800a610b77bc80920801669075ad0805e0801147005a0c80241b2f4c001208bc1910000a8804808266a7000078801e08000a30800139152bed007a080161301ad6880a01f5588000c0800089080024101a25100683d2ec00006082c6c50009ac80a6080002b0630d88302080138117eea48064,
  0x8000ad0800283031b71003a662a9c0018149d9c001a080124706cc28802a27763400300445fc002a0800fb30019108058080017bbc9940803c080008b01b468802608008e1001ccc806a0808ebd005aa881820800a1f00a2bc804628c698000205941c00120800eb1036f10810809cce0023e080018508001df00a52503986da2e4023408007cf007afc806a080819b000288805a030864005054b8dc001008032f30079bc80265bd608002401ee50001e0802c57005be4800c342cf4001608007791aa33080a2080ef6300180c805a9c2bf800240801cb50721508032080060d0bd754805804866c002c221eac00581773fc022a0796c00064d298b8002632283401a208065fb0010688018512208009e08060ad0080bc83fa039468001407d5a00058023610002a02547c003e088ccb10000208006cded4c000c081351d0001cc801c,
  0x10ba7c00162eee8800180da718000e090045100004c80240256040010381d1400080cf52c00521e8f70003204dcec002a0a91203000008806408004935c32b0802623ef2401e00801867000c9483e20800083080008903db0100362fb35c0024056e74001204b6a8003c08009f501125080ba02c49c006e08091f300eae0803c0800dbd005e288070080403f036fd8800e08041bf00298c8028080045501247480aa0817fb30029f88024080092f0dac00802a7e5c6c005808058bd0002948008081b9dd0000bc80282ca15c0038080254f00165480b20803217061308807416c22000460800dfd004a94806841eb3400168fe75800da080366b0008bc800a1ede9000140804a870140d880600a7392b00000881ba02da8c004814994c0552080100300270081221e2c2c0010949134001808007cd0105248012080387d002a7880f62723040086,
  0x26d144002a210c60003c08005d10067688008080955d000a28803a0803c71014e5c808c082409700091480640a69d0d00000c81beb8740800d001bf7800140800557008440820e29ceec026cd2725c007e080040900377080100e10f000140800445ad892880180800b0358f1c880040813b2f000210803e299d5c001e080010108001b11224890022b10dbc00300801f5100114c801208000ad08003c7025cb100200e7f10003a0801d9f1768bc807227394800ba0802cef000e4c8266080977f008b18803c0801f0f036980802e0fb784013a6f65b000940577f80104080007f022b8080060957d400160b6418001442e32000aca665d800de0802c0f058434804e6ba75002f4080e8190001088006b3532c003808002ef0d5ebc802238e7e800062790fc00260913d0002a080048b02af44803c152a5c03ca0775b00108082ece5000600800e,
  0x8032b3001ba8802020b0d8001e0800b8d0b630c813c0202a401e6080152501a028829008001a5a12b888148080bbed0035b880360803b1b03ca7480060809fdf003f608020080c38300046080040d4c2800f895a3b8000c9712700076080757700054c80021635e0007e028dfc000a08001df007e90800e080047f007cb4803a0800e9b003a80801402adb800420802629001064802e08010f1008028810a0802b3f001b9485080801bd7005b5c800e080308500ed88800a08002815e2ce48012080036d070800801e085920700003c80720399600062556474000c080067903993480e20802923001a40805a17affc01760821dbb001120803a0571a4000608002238e9b60805c080217d0021988040081f52300085880802880880028080096b002cb8808c08013692057808070080016f19a2208012db01ec0038080072701db24805208006470165a8807a70303400ba861800001e08007eb0081bc82c8,
  0x280000548e004806808069710094e4803a08003fd006b7080241fd92800841089c00408080094fba321080c83b9c20002a0b2e8c000608008bf3a5ac0801e07696c003c055ab4003a209d480038080903b00107880540800c41008f008034080002b080007f0e29c902e2cce9f40048085a13d00003c8002083df430001c0801e080125300249480120801093001ae08036c381440042080134f0c7330809601fe140018080f9410028f4800a080758b00288080183841500066080026b2845ec80020818f3500088080240a5f2d10000088024033ad0000a08001f7027564817c0ddd2c0006080a0b5009268801208000c704495c801002a9e4004404fc84001e08109990002b0808a080040700bedc8126080021d00b21080e208009492fdbf48002433298006c08004a9051e50801e0807861000ab4800a080006d02c88080cc0802c870015488090022f98002c0857c3b00017080522713740042,
  0x80f7eb00095c80160801d7d0a24e08014080103d044408801608004e121db9c8006081423700048080680812be3002c908010089f69d0000308014080092f602d8880060800a4922b724803650b510008215d974000c0800d5502036480300bf5ec007208004cd27ee50803c08000b579a6b8806c9054c0004e21263400660802519000bb883500800b152ff25881444e961001b60803037002bac80be08001070161e881ca0805a950023fc80220802eb7000c90802098ac70004008bd445000090801e08014d500adc480320801aad0caf90800a02a6cc007208044db000a98803c0e16600020c2de20012a02df0c003e0800119080040701aed100424ab3fc004608000b35bc2008068037610005e0d2594001e35a1080446506e5400480803581001d0c80060800101058b108012033344000c0839b050003d4800a080024b01e3c0803e080ea2f0001ac81d2080a6df00a4a080180800ab5007290804e,
  0x801d1b006aa8803c02e3d0001878478000820a155c001808033d306b2a480060237c0005602671c001e0804fff014c68809a0806fcb0028bc803e048d78002809a998005c08b1b0f00002080c42d391802cc038c80006a080fff10001a4806c080047f1636d480320801f4b0173b080640802a83045a98807a0803d6f0238ac804e083ed80130080249b0286088020083294100023880242ba6b0000a0e912400724a78e8008a0801073000d74801e0801367005bf8809c7b3b70003e0800241423a9c803cca6d54029e045d80000c043f380020068708000a0800f4d002c7c803c08001cd00fef480f814bbf402dc08001eb44c714823a080020bbf348080c40dfdb8002c08011470031a0803619a20c00842cf68c001608029e3029a00806c0800f670039a8805c0221900028563fa0001a5d5dac007013365c0080,
  0x377db4001208016f7001d58802a287b5c000c0821ecf00024c801a03a1a8001009b688003c418e6000420805315015d748012029fe8003e02209c00900800283080029304601d001c0800a49001a94802a1328d000060801aad00666c80320802ae3030f20805808008bf050970801e08032cf027864803c1e4aac001e080034700a4408006181ee4001e08157870003a88024080134909ebb0807a085873300002c801230a228001245bda4001e11a8a80052027f24003206c1100046080254f069bf4800c097f68f00000c80420801f0d009af88024080064d22a340810e1419e40006080026b009b288096080290300099c8014422ffc0198080006d08000e50c873502320fed3002ee0878aed00003c801e034ff8003008083210001c8809c6a5f00006802a2f00054083ab7d000058812c0801fd3001bb080100522f0000e080446f03652c803c092fb4002a,
  0x14dd8c001e082c053000090803c44c508003808000f104b2388006073bbc001c2036dc00f2cd3f6000b40801ddb00ac28805a0801ce100092c80420803899002a80805448bc98000a080021d0412a4802448d6a4006609543000c80c7c6002c27c06ec01228926d8037e080064100418480d20868d7300018880dc95e500003e08008a5001de4805804bad4002a080b9ad0031808024080001708001b10d7f290054080254b024570801a0805f95000a3c800c4da01400480b9164b00000480249e3af4001601e840002a0800853bdacec8036079f8000140815f3d0000b880340ca350002a08027d1001164807a096e1800f0019cb802701f34a800407dcec804105c5c180016025d1c007206a848004208016bd0585b48056211a38000403c3000018080e639002310801eca431c0006080a9d9001f988006,
  0x8078e50008688028081c62d00031880060e9ae40036080004f08000e30baf31017c332888002a080058100a39c801e8b97680024080085901cac0801e08155dd0003d480460800427a0d86880261e3d64006602aee0006c697b58004c0b193002c603b29c01f2080011b6a000082740606a800081f199800fa9025740002a818d0007c081b6a30001988030080003b08000837fed09001e080139f003cfc807e0800443014b8080380840c1f000350801808000c10237e0801008009fd3f7740800808000e508006110297d1004e26bb8c001c0a4df6700000c8014073f4c0022274cb000ba080c9df000864829a59ce6801681717c80074080036d03a61085e67f17b400020b7dc00006220654000601f16800280801e17001488808002a458001208000650ab734800443338c002608023f303ec20800c01dc380022044cac005009b54c007c,
  0x75168000201c9ac003a037e00008a02d4ec00140803d33001fcc8018080c803000904802e080eab300043880180800e9b0050888008bdd0780052080909d00306c804430c59c003a08006fb00f438812c21c000004e17922c011c1315cc0052080032908005930059e90060a83d380288080074f185a7884da08039eb01efb48036d15a28003208027550045a4802206837000148aee7800180263f8001208009ef0559248004bba76c000e08011d10167f08046080009d2de51480206e53fc003c4b463c002a379738012434b7b000e4085799b000108816e03c6b400020800551006ba8800c0715900030089244d000050802a080158f00169c801e089611f0000408066979ae400d008027af04fb6c85ca1c254000ae0800607013794802409fa75f00000c8014039bb4001008bf5a300003c800808009d9322504801e08002dd486e988018,
  0x800cfb031704805a0b15d0003e080891100025480520280b00042080023905715c802c08003fb02324c805a0800059032e008096082bd05000874803608054fd000508801e01cbdc00de081928300023080de0801b5500fd4c80244b85cc01802043a400ca09de03300001881dc08002e329a4a081da070d9c0046100003b080007f082fe10060457860008039e620000ccef4280066804884000c08011e7002b1c80d60517c800242349f0000658265400c0020a84001e585d380050080185501160881a408011c5001880800a06081c005603f7c000220244ec004e08070ed0088e08108024e1000420800e27004bb4806c08007bb008c4c805696cf38004208012710864ac8028080050b0dc71c81081ee4e403f80800dff009ca4823a0845800228080022302f2f0800602f44c001008000bf012a448080080319f000494800c9d6fb4003a,
  0x3a15400030081f2cb0000a0815608019c7001c94801e08742803ee6cccfc03c60389d0006c08006b9142d58800208000e908003b304dcbd002e08412e100016880300c46380006084ccd500026480800802b3308660c800c0800acf13d3ec80420945700030080cb03000e5080160801d39003cb48044080655300034c800414a60c004809b214003205a1c0000608171bb001144805a08000350800089093d01001625a58c01ca0803a0303dcc080ca3104c400a22ab328006e080125f01f1b48012235fd800c40800191080037301f7a1001a08ccf3100001c801808004b10214ac811a027a8804180800161550ea88072085fcbf000084803cac680c000260aad8001e0804445001d84801855d75c001e0800eb9002d7080600839b8d0000b0806a343dac001e08001c10d8cc08044053d08002a09a090b000014803a175ef001da0f0cfc004845f234000e01e4f00016,
  0x6ad7000da081069300305c81c2081d92300101884546a85d001a60800e710a12ac800c03d30400340800dd30bfdcc800e0800d8b003d58804c08003d700543080d2081638b00204c80720801433006c1880a2b685b4001e0800115d7f5c8800ecf00f400726893c800420801b41016874802e080002908000b3873a99004e2fc0ac002a097518002008006550f1d7880060228c4000608013490b54c0803c030e1800280800c83002e9880260800dab092d64801e08035c3010a5081b0255a90015a50337c00860800241080056500adb10330a20e90030a08001cd0800313008155000c08003730740f48012035a600048080290503b97080120d242c003c080312100075c801e0807163000e58803804ee78002e02b14c00360804135000a808006851484003208003a90752b080de082cc5d00091c806a080001d08000350fc481002408007bb01ee28805408016bd0a7430800208058550003ac803608001f70072a08030,
  0xc57d44002001f06c00164ab530003c3224e8010212378c0026080030508009230051b90078b73d8800cc080013900f04080180807225003410816208003cb05a92c8076080004f08000c502f3a101ee0a0f04005e091a2710000188554022d20000a082cf5d0009e480062b2300001e0299f4003608031430474a8800c48a740003c08a9645000018803613b90c005a08002d7051228805c019c30000a080004f08000ef16ec85003c080028d00c51c8048033f9c00140f388c00464de5600006080295d0009fc801408103e500127480a20800d2d30ab388016080085920a4bc8078029d3c0026115e40000a086e00300003c800e08063d9001b70807e08006a101c69c8004145c2c000e08005f300bff0800a16b03c000e08029f3003140802e0800167d6bc548048080b9cb0083f4801e0801e3d0028c880904a575801140433500036080cdc1000234802c4b8914005e,
  0x1cb64804100822ab7000068804608001df01a574801a373648000a019e6c003808b95fd00001c80d20800da3054850801e0271ac000a0818f61000120804e30b49c013e0819117000168805c0800b47b105f083760849733000054802a08000ad080020911193100362c1b64000e0a9b680040080098fb404c88026080163d01151c80400be4340032084de5d00014880a818f068003a01a7fc0050080042d02d62c801e444d7802320804ea1000354803c0817e390001148032080089f002018800c0819a1b0014e08040030ea0007e080c3710018b4804a0801cf9001ab080060362ec004e07551800581b58c8000e0800a1f016dfc80600210ac00e87b93cc0524080205100d2a4811808008dd0030cc800e086b37500005880580804bbf00241880261429b40010080022d00e3c4800e0f4a800090405d600034061848001e040c8c005402d8c4000c,
  0xafb3fc0006080039703a6508006030e640036080c86b0055f880de0800935006d7484fa08019fd17a3988004062d000018080134f0012908014080003d0800095054929003038ee88004608000f1059a24820608012af1556508004100001d0b7a088044100004f1bdd20801e0800115025c4c803608055d900b5e8800608009f507795c8084080047fce50b4815a02d75000860800199080023b0266cd001c08003010049d4800c08009ef0042fc800c0cdb84004a0816073001228805a909dac00401c4dfc00e424e604008008054df008b5480220800de500dff8810408d5b0300002083dc08008597e15a8809e08b8f0d00005c8268111a1400184b1e6c001a681328001e2625c4007603af50002a36d68c000e08033cb00652080060802be7001b7c807e08000ad0c4ec8800c7d228000881000013260550805416873800146d49e00006752b0c00280800acf00b0c48020080d1d70001548106,
  0x9064c003402d8dc001808002b3018c3c80360818d15000330801e0a032c00443e8e4c001e08358f1000050804e080208901f454807808047870028cc8034023d8400200804c15002a8c80d8080134320decc828208003c7080041b01187900968b665400340800bc308f1cc801e05635800480803aa500757880605ab838000e0800b2d0228dc806a0801e4d06ca988026b4b22400163c2940005a4675440032158128001608002cf1f769480061816500054063b88007a61e29c01801e13340232080028dbc4990808c042ec8000aa0eaec0032029fe0000a08002e30149c4804804ff8c001e08000c10270008104080011b06041881f6805dac011c08c0b4b00001c803617d628003008584450001b88016080026b036e1c800808000650997b4801c16257c0074080d5130005d4809601c180011408021e9008e5880280800dd3046c088066,
  0xd5ce2000420800989080ec480280800737002b44806e081259f00017080520470f400200800e574eff4c84c009425bb00000c809c0803b230003cc8014085578d00007c8018ca038400040897cab000084801e1f576800920273dc0024080041b651dfc80100815df7001554801e469bf0000e46d7a4005e0802e7f0099d8809208057a901a7c4813c0aa2bc009e071a8000a245be24003c1e39bc001208001bb0116e0801608002ef00783c816208086410007b0810e08027190f38c48014176ad4001c9586ec00080800b4720e61c802208017a51126208032081a1cd0000a4821c47cc24011e0208c8027608009c7005334800c0ae744001a03f170002e0808b13001974803812490400944ddb4c00380800e0927e6a4800403068400328d920000040812f4f0021d880083477b8003a080392f02181c80140823575000c4c802a0409e80462,
  0x8085d30003bc802403ba4401ba08001f71b21f0800e080c10900193480223cff3000540537a8006208029e900a30c80ca080079d003ab0807a1587dc003008018070033ac810c0800ffb30d9148234080085f007b3c834e0800c0ba5c4e0803c01d628006207e3f40046111d980038080073704d15880a003a2a800440802f8309962080844f2f980024103d3000400f0f300044080976f00044880a608091c100059481fe080a5a7004c80800c080743900aed8805a87f3840008082a6d70000ac800c035854000c0800f530a243c80b42598f400125ba2e8000a08016eb1156d4800c035394001409e8fc002e0fb418005a095c34002a08033d30004b080c2082b0c1000344807e081fbeb000b90805a08013c31992f4800c517e4c00060800cfb00a2b8804637371c0098080b5fd00076c80300804a870028f480960800e27088390804c027888038c,
  0x8029d7001608804408001c169614081a8080074f7fa550804408042e30005c8807c08000d3064e90817a0fe0ac01e00801583013e9c80200814ed50011cc81020849e59000058808220a8f4009c08034ff00c99c804a02d928001c0800f433b3490802009929cb000010804802ffe0003c373438003c080028d0800301039771009a087e340014081574f00064c8048080015b00d28c802a08004d5016ab080300306b0005ac8d05c023ec8bce000f0080095f044400801a61914400124a2858009c029470006009d670001c09d0f8900001880600808fef001c3880180805975001878802c0806e9f0006d0801eb0bd0c00420800acf875630801608007090034bc8108041a6c024c0801a930012cc8408a163ac00320f23d800124537040012053f200004080163903da28803208079d50025dc8006080035f0800409007a090018080abd30024888010a12188001e080059f0f003c8098,
  0x26ae800a20cd86400641c2fcc0006080035b005f40803608592910002048006033618000e087878700007c812c0801d39024efc8246080145916e98880420810f7b0002e4812a0809787000ab0808c0c540800160801acf00378c80780800089080015d0358a5000802882c00880a8985f00000c801808001f308004a9015e9504a0080368b05f63c807008001c9099384801488e8b40010080004703f0fc806e60bfa8006408005fb2b6ce08020024620001c0817239001ab8800208052810027d480060803bff014d6880460247ec005ac8c80802e808001cf031fc880b00803d6f0207f8802e080eab9000da48024c62b2c004a020a500060060ef0008e0800e9b0084b4802a080033508718081d6043bec001208004cd0bd850801c0816b3b000348817a080015d08a92480020806a87000280800c1970d8001e1a650400160822c75001200800808006dfda8ed0801e0804fd900217c805a080065b022300801c,
  0x804681040dec809c138e3c000cc22964004602af30002a5885940024082ce870003cc800c0c81cc00182153dc0024cab1ec00500800ed10040c480289a0bb400540373a4001402edbc003c0806f6100952c8040585c54002408005fb254ba482f4080d8d700056482c4086c899000084801a0802581012a00807e37486c002207ac4000120800fa7145a4c804208001670138d88302085196d00005c805a08009a90043a0803608000bf08001e70c5e85001e04d408003a043b0c00180800eb70023c48012034dd0007a20234c012a08023b10593e88002bbed0c001c092d26500000c801208014b1004308803229732c009647b8c80198080177b0045e883d808b7aa300009880345c7d50004408020770008f8802808001bbd76e088078080031d0bdbe8800c08016af239f70806008018a705d75080080808f230046c0803408018f50f16f88018ad14c80128,
  0x821cd30007f0801601c0bc0014080067f06e52480241b68cc003a0800043254a008032994de4000c08004c10060f4800c211054001004c1c400020801ab10032c8802208000670adea48008031cac0076646ab800125cabf4001e070a88007a08003ad22edf4802a085c7c10000e080420a6484000a0360a8005c0807b77016030801c0802ea50628f8800e08002a100bbcc804215e458003c0800679bbc340801808025f7000df0803c17a7a8001e1a94dc0174080bef90007b4825291c87001442a9c28017a81e8f402c4202874004c080129715519c802c081ef6700014c802207eeb80038080016108002410171590004080443b03daa08048080005305e9b0802408000bf075288800c080083f008370802a0809751000264803c080043f04aab48036080015b013338802a464fc4008c02919400de080f06b004810804c08929d1000048800c08000c707a3a0807a,
  0xc564800460700bc002c0800709079a8c808a082cb010003b080120805747000b2c800402f85c006e080079f02bfd8800a3490bc00540806863001ddc80ec080a2af0012dc81d2080026b0f78f080960800125012d2c803e08025270009f8822e037b7c0016080003508000c114f1610480053d60001e03761400320800cb90013c0801c9d207800380235b800181b02c8001208032b30398b4802208019a3046b0080080449f0003408007459025f8807408011e7003ca0801e08002390115948036783c5800460828ae3000bac80121000017625a58806e08bd90100007c80640800139046284806004139400d20801d3501a640801e0805abb000c24804a0800115080011900cdd1006026351000345bccc8001e08000611762a4800ec155f0007c0801e711834c8814408001a500e8508774080042d02f058814a1f7304001408071cb002a94804e080016700c1f0802208024b500c9b4801a08bcc210000688054,
  0xd988400066d5a38001e08261df000ce4801414ffb4001e080013908001cf089289006408000254ffb0080a808183650001508048080010109fba08048080094d29ffd0802a0805d950003e48132080006b0a453881b04abf980050080076d018f28803408071fb000cf08024069348004408005930b01208010080010f080031302bf810080080152b085d80800a020a3c00f602c280007837bed000200a6310038808337a90000c08068080753d00cc70802a080afb700233c80ca08009f501fa8880420804613014fc481040800b932ca94c801e01e5c0007013aa60001202561400e6226850008e0ab23402780c19ac008808053950007ec80e00801867005c3c801e5b42b800340800abd00d47080082df220003a034b0c00300808bbb00020480de0456f0028808007573df440801a2d1eec009408277cf000cb480e6080ac390003f8804e584044004e0802a9d0859a0800c,
  0x7939d8005e6beb9c00380800d81086c74805803908400120800d1f003408805a05724c013a08009ef0d7ea0815a053bec02faae1d5801ca06a0f4002208608b3000060801208007c30135e480c608000831c51b080360800101080013702d5ad00140800eef001b2c80120819e67000698801210ac84005e152838006e03bcfc0042126d5800b8193d5800aa0800ef90025c480c40801ab900092480187db0ec0056877490000cc469a8013204570c01601ae8fc00c80ea0c400b40800a854c381c80fcd473d4002867a52c000c662cc4005a07b70800ce0811d3b0002bc81380802c230055cc81feb32e400030080524300262080168a522c003808024170033ac802208019b500db00800c08000f1080013d240b8901260800269007a6480660810cb7001950800e08044a10188d4801c0802a8b00054c800c01ba8c001a33b8f0005e,
  0x80b3e1001c74804e52e990003e08027c100082c806c2614b4001e080172300fc20801c08044170450d8801e080329f00af1480c0080006503e9c480d208026c3010f08805a0809d150001bc809e0cd3e804320804b49009fd480220801b2500b790825a08004fd0046648064080107b1d90348002100000b100000d8b7fb1002402565800700801297011508803c080010707aa3080480e4540001e1713cc000c0bf244004a0d38e800ac080284901428080a24dda2c000609066c30000308038080119b065ec0805e08002ab012bf480964f1958000e08083ff000cac80240807c31000ca4800a0265e0009003cfc00078080006724651080d4503c980090d94f7800e2080376100e85c829002e784014a080087101dc9080342a478800480802af1000918805608c6563000014812c76492c00720805a9502d350801213f5d40186a95700000a09fde6300000c801e08bb47100009080d4,
  0x800641004f84800a2b1130003c080266f0015a8802c7914a000ac1aa52801aa04ce3c020a035b20000208003ad00a9fc80400815e1b00066c801a64c4c8003a0cc95400ba1a42400042038a0c0014d56c1c003a080041b00fc6080b0860140000601f3fc008a030220043625d85c0036080006b1af35880080a039d1000008803c08006d3220cc080c6080030100c47c801e103cb8004e08000c703c3f480102e78d40014c3dbac000a54b7000012083fb870003b4803208001df012f68803c08006a173c00080340800089048a3882f631d45c0066416420009014fa40007008043930079e0802a08018c100156c8002044a8800762f1f9c0084080854b0014348008081c30f00013c80a8ca40540076080051b004f9880200832f7700011882ec13b9f00098451f000048a8d4b000280800f67038520802a,
  0x809167000244800a08032f905d4f8805a08015493229a480180f3e04002c0c28dc00840800be1020b3482e83a21fc01fe08023c505ebe880400800ddb089598802a05eb3c003c0800e3b09a164804e32be3000240814ac1000198803609ec3400ea4dda68009c0800425024ff082e80801357006840800293c1cc0036acfbb0001601f98c002a08012b907ddf08020420430006008d42bd000050803c0805dd3002d288046080a4d5000294803c0800989005eec806e0801e95014de8802201a37c001e08020630045a880061931c4003e0805f990091708084080867d0010e88088080325d000ac881c208001010260ac81c40833e5d0005e4804c04b804004a08007c9b6ba608042080091d02f944808e08001f7013380815801ac30025e08030a9000f1480482c186c0010054594002a0800bdd1ee3d0808c083747b000118800408000b52fb0b0807808160f700090080bc1086f80042,
  0x38c1d0003409ee080008080751f003fc8801842b608001c080010d74f8b080260fe6cc00460800347010818814c0aa780001608007eb00429c8038080c0370001dc806008775bd0000ac8012d568000010080003d0649e080960807f8700039c80065d4b18001408006b924d28080220523a4002c08006d90767ec8060377b64011a05c5d000b202031c008c084362b0001848028545454005608367e70000f8801e08001610975c480300b91ac0076100006d022290803c080006708000c104639904440800233aa7ed080260ef09c005208000df11640080200800de7088b408010080001317eda08030138840006624e064011c0813ecb0001ac837819b83c005ab29ee8004c0800581b2f800803208002a50b47cc807808078a1000dcc80e20b68f8008c08000830bb63080040800b51252198801a0800e59003dc48040080314b00066c8014123e84002a0800949487df8801e,
  0x8201a90000e48006289b7800020803cb5013094808a0808df700d34080040800125025818800e02f6b400c008005c913dcec8004081198d000cb4801a0803e05000aa0800a35fafc00020c5b18003441ce20000808026ad013730804e2ccb6c000a080bfd50001e08012080099b0221ac8006080609d014b5080a808002ab08002f9009de101020802b4b0035ac839216e30802f2080130d188e8c820414e5cc0008080545f012a64804e6bc0600004080cf610019088056100004353a854803493efac0026080007f08003d1057d290004220f500038080076102ff80800464ebb800681d0638002415c5e000300801ec50a5e00801c0656580002080124702daf4801e0aa3f8001206c94400fa0808d5b00bc708002080a88f002e9c8016081cd9b00054080380398f000ca0801bd1011d84807a31dc98003a43c92c02580fa29c062c11680c00760810f070001e08008,
  0x2d80700062080002f080017f0e3625002a08007b5015428803c01eaa0000c021e780010080264b038328805408003f5099a80800608006d9275694806609373800f80801c73004e28826408000e908004eb030c510016081870700039c802a639f30007e08002514f275c80840850abb00023480b008022630007fc832203a81800260894d4700001c80280901d4002c07675c000a080139f1fbcc08006080c0bb0001ec8090082296700042c80140801763001294800c0800ed500118c800a01aac000860d247c004c01eabc005a080019108002a103cd09003c0800257080027704545100900be890000e01b914006a1d26e00066149484000c0806439000cb4800c080094d003384803c080d91b0004bc800634026000320804ad500eb64806402439c015809afa7900001c809c04e1c4052206288801020802063001124805a08002a508004190190d1004c08007099c73c880ae0800a490015b4808008004a903ed64807c,
  0x8259f100035480300806f170003fc803c3a2384002010af24003018c824005a03a4a8001c02859000aa0800a7500cc7c80220ad8c80002ad41dc002803b4e4000e0811327000328800408000c52f5740805002d260001e877f4c000608005fb310688801808001e70320f8810e0c1024003c080017f2c2cf482c208cd08100003080980800869001ea080362b60fc000636de6800c01f635800300892d800160800a6f01d19c8066ae0ed0001a08080db01708480340721740044148bec006c034304000c083b18b00006480221d59c800180813edd0010f880200801af3010b5880180873f9d000068801808609e5000058820e8d7ecc00f00932ca900000c8030080c0110050f4805c080fa9700079c80060801a350177c8801e08038a7002d1480ae0930cab00001080f008024af00103080d0180390006608039af02c4b480c80811e4b003b5c83b2,
  0x4f344002003a66c000c0eadcc00280263dc001a157ed0000408002bd06c3d8801408004cd10b7008024080363b0021e880122aadbc008e031c68001408081b30064f0801e02ff4400127c74d0004c080a8fd000408835673cf64009c08d0a5d00005c801020baac003e025f88001208004e10d5a0c80460813f07000168804abfc3fc00360800581096a48804c6c0c900050080486d0005b08006080de190029cc80cc08e89400d2084f13f00003881a2080247d00689480120800737a0c44080c80230f00046180000ba5a3d4c00e4e2a58000a082f9e9000174804a092cfcb00002080040800095031c38804215ca14003614cda8000808020c3037e888048080538f0006588466080069d00402c818c214e0c009c20000057009a4c04a0800a970032988018457768000c0800295016fd0801c04804800d40800bfb1de390808205fd8402dc,
  0x800b2300366c8014936cc4003408c196d000024800601b210004813002000a8081345100069080120a491c012209b06800ca080263b05f3ac823c08002650cab74803054a39400122742e80018081886b00063880060800be104d57c801008008f57f96d48024080033502f3dc801e08052930037c8802a0800043073b9c80120800e17102c00806c142038018c08003470a96b0814a29b0d401400b9bc401c8080004f08006230504c5005a080055114610880185f4a4801140375a00070063a800048080d70b000330801a07da8c002855ff8c01100477a4006a0800d8b0139088092139a8c0088080050b017cdc805008001cd05e72c806408014d52936dc800c24e88c000208028510812c0803c080013900cf888006080018504ec64804e08307810001a0803608029a700097c81fc7579d401d4636d740306081f04b000a3880120380f40102080002b05a7e0802a,
  0x298518006208003fd4d911c80dc779fac00660800d7901a79083f8076360014e07e534011a080e005000270802420a738003e66863c0006025fc0002a080e8e5000ba4803408011f5000cfc80b07346cc0064083b8b100006c8074773da4002262ba70000c0808cdd00043880142ee370008205067c00143a7b54003089b3c4007060ce1c00f8083294008e08000e93c8d18806e0800829006bbc803410e2ac003005b644011c72768403fc0c553400780800449370754805877c90400d208002bd03b7608042080090706975c80b60801c09002cb0801e01f57c0168080340f000514801c080ee630015248072290fe8008008005571b1e08805e027e04001e08005e700891080060820377000384804849196400740bda340004086e905000054800c0801df504cdac8014087251100003480187355740004,
  0x8004a33448508128083a14d00008083300811e15000fa080460800a311141bc801e08025d901c45880c608519d900005480fe08651f70000d08192080063d1246548060027b8c00041a217c00e4080040700e15480789a50cc00120812323002058800e08002b300ab4c8136080013308002f9034981000603519c003032f874000c0a80fc000e0333e00054489628000c08145df0006e080820800a9300b34c8044080007f6ed07c80ca08009497b660081f40800377005ca88270082b2a9000c38827c06e1400018c089f0004e08251e900014c810608122b3000b888036080038f121b6c8006080184d0109b0802608055d90023d4804604e7f8002a08020e301605c8024439a7c00020835d1f000058801008003e52480588006094044009e080004708001cf060c1100106cb0d0003c90754800ecdbd1e0003a03fc6c005008005a702ca34807608006bb4a5ce0803642213c004208000598ab970800c,
  0x4a43780024419b500032200f6c00300801c33003f748036087c88900002080120801ec5059a74801e45d30000040f4a280062089418f0000d4802e0802615002c28802a55152c003e15fc2800ee0802ccb08ceec80020a194ff000008800a0807f390005948084080189b0230f48042637d88001208057470004bc80a4468c4c003a2ac94800263309d4002a06d948008e03630c013858cd6402e40820cdb00014c8432b96710000c027358007008017090050e8801408001f301151080300803acd006e5080666355cc00300800047080018d037b2d00160800ed1479868802a0800b930016a4807e0cba48003008005b300dd88803635f754006e813e800010080049d00a920800e080128f00410c801e1af368002a081f8250002a480400800cf70cd4dc800c0468fc003e08018c100c220815a080006d080040f034ee5000c080030100ecf4805c080100f0b08cc80a6,
  0x801da514a660804208004c705f76c806217246800460801a8918912c8018421494019a0800d010b5778800608001c102bf4c800a0800cfb25f218802408002950a830080087797b0000c081ef1f00012880360802aeb001b748004403ac40408840fb4035a081169500072081100800061031b80812a08012b33336e480060800a49003ea08014080eaeb001448801ea5949c00de08351af000500801c09fc48000208d0f4002a3b61d0002e08026b300b19c8024080077300dcec800e2c4d70003c0f2d0800426b338c002e080100f57a96880180800d3f001188804435e16000061c3924002809864c00382a311c0082088bf4f000030801e18e6ac005a080444502e56080e02576600064069738000c31a4c0015808008410046d084060805fe701302c803603dc080024c2f850008a09777c003008136c0014100074f002a94832e,
  0x800bc30023608060073e20007e08011c50061ac86820cc420001e080080f00a44c801e080336701f7e8800205617c000a08050a10358b0802408004455054288002049444003c08005770033048004026a3c001a080050306b5d080a0080102b18e25080126dbf0c003c01bcfc006e01de28003c080817f003a60801626963400a801bd44023014f36c000c262424003a080004308003550c0a69003c0800a7f028f80801a035a0400104a7c0c024e0803eff0032f085ee08165430004e48006128de8000ad2a11c0006080155f0129a8801237e57c0020080259f03997c805e080371b000b58801204893c0002062ec00012080b26d000644821c03a3fc002a08016ed00f3b080880800f5300bb80802603723400069de718001c0801f510008d080060802e5700534c801e081063900355880600528d8001e080132703dd7c8102352db80084,
  0x80b8a50001688084080dcb5001bc080300800199080074f00db610008bb2110005e080033504758c800c02ae4c005408a265b00002480063c4458002408008ad07f080807208eadf10000548044087eaaf00002c806a0800fd3003540801ad3bfd4000a08007e10026b8801409094e100001080060d8b6c001c080023b0121a4802a085a629000258826a08009a90082ec8672080038f0091808090482fa0004e08062fb00e04c80080f211c001e1289980006080147108925480b41415240018081b10f00061c806003f20c00066eae380004080003d0800463061201001208124bd0039b48008080560f0119cc8054080011b03e38480300800a858a887c80160802ecd01dbf8803858cc58001e0802e0103cdfc800abf79a8000e26ff44005401e21400180807d590008e4803c44335c006a08051a3000ee8800e04637c001608000a37f2cf080140457d800c408057890010e081880255700258,
  0x83c8bf0000588012080061f0951c480b4080846100023c80ee080f3590000f0820c0808fb300e9c8803c081b2270000e0801008fac000b6b056240016080035b0049f880240800a3d003de0801408067910003e8801c0800c2500f60080680806f1700afd0804604755c0026080d235001c488028cad4d802de08000a708000c709f67503302e2df40058080057701251c80242b499400184c821c0056051db8000a07df34001a1f0630001e0b6774003c09dd3c003a043ba8001a1ba25c005401dad40066080075501e500807008010210015608114080551b009a9880661c3fa400540284f4008609e4e80084080ad45000190803008004ebc9b330804659e83c002408003df0a5e9480061a15d0008a0810a7b0002ac80240804d5100057c8206081d74100083883de08001d300982480c0080686b00775c803a080011b00cd3880562e8eec00423173c80010,
  0x545e500024081ade30003a8803e06a8c40048080006b04ed0c811e0808ba300042080020324c4004e08002dd00818081180f87900180080227f001f5082dc08d3e49000018800e20abec0042080591b0059c880360802fd10050fc80180800f9500349c805803602400a20802beb0193088186080036d0065dc806c2540040036214a88000ed1492c00600802b3100208c801e0803f67004400801e08033eb000be4800608004693eae18803c0802ce10024408054080035904a158803c29366000308272c0035e080460100c5c480742d260c003405855400123187b0001e083c4bb000474802c05299400ba0802e37001888800c0800871002cf0802e080a793002c6483020794b001c6673f4400120800c5f004ce0808a1e7f14003c08012b9018414802408027ef00d7ac804a0809e170021f8803408002ef080033701eff100480807dad01260080440888721000028803c0801cf9005f008054,
  0x80025f1ed8fc80aa0801b250028d080f609b522500001480580adf7c003808acfcf00001c801209d96000241d84f80010031ab8007e0800185a5f744806e0805afd0033e0845605556402880800089080031d01fc05001608011450037c8804a08015d700a784801845f874008e080022d043878804a0800745005eb4801c0800511118944801a08009eb00b2588010080b07b004d2880140b00500010080c7e100555080180800301c9b7c080180832599000210805a3fc7ec003808112a900010c802e158b500002080096b00285481482a35dc00620269d80040080c8d5007f388002085a97d00007c807c05d45c02fa08137c30027d8835629eeac00dc097b86100000c80142c83cc002808000ad01c014808c08002b32623dc804c0801b6b01110c8036080b6e300015080380800f4d01d42080040e5e7800da108af4004e5b394800580800c3100154880200802bbd006e7880120d90dc0022,
  0x8001bb6ef348800408000970542a0810e08002cf4944fc8050080570500151c8028080963100734480120a2db0001a0800af1072ba4800c081683b00026c806608040f9002038801c2f1660012609d615500000c8072080163d003990800208021e5017bc4809a0f1ea800060801a9301665c802a1a0208005a0800fd301b2ac805c6b3aec009a081f1dd000648800208010f10db0ec800408c199f00002480f0092a72100000c80067e8c4000480878e2300015080120800313292aac804408002870b8c24802e100004946b4688008080006b08000c5046499008e022e5400188a27fc0006080e8750006c08018025d10003c08481970002e880720217a401820828d1d000cb0855c080012507c128808408122ad0006308008ad11a000820d0e6c004e2a9e4000060479c400540818e7d001fec801e08002cf011c7080600889cd5000090803804b6e0002a0802ecd000b9c801c0800e276d72d48014080f5d100017c8004,
  0x492d68001208003b34cc1c4800e9177c8000408008e103ee80802c08002ab276c28802408102000ac082270b0000788054038b2000380800713118c3080f4080004f074118803c08007c901a010801206c48c0078086b813000024801a5d0988006608023bf004114805a2db15803fa04a00402d25467d00022581bec002467cadc00180807a11014a0c802415aaf4009e43b5f00054082be4300027880480b1cc8d000008802207e30c00660848a1f000168802c08076850003d080540c91e8006a9cf21c004a085a5e300004080240cff3800040800313016b9080c8025520000608001f300d1cc803a080002f238e6081c408017c90010a8800a080f20f002cac801408005cb1f9214801c640b3c00922a82c00016d3163400800800265093d34800a437d00003208024cb00284c8048080d7b100035c80400809e2d007f2c8392ae6ce802a0,
  0x800e9b0117f8802808001d3018af8803c0800a571230c080720ed54c001e27a0e0006e080069d03bc14800a08a4b0001402e648001c033810008662ea840082080178d0d6140807408003290424288522af4854024c080ea3500155c8010080050309b00480840669cc006601d7480104080028d080035500f38100580803ec5012750800e08008ef0f082480220800301008a30802008031c3000cd08012a2aa7400223ddb980032080163d0577ac80c4080004f11e44c8056200630000a07a25c004e08009fd03738080060566c4000608024670011e880240809a8b0009608008024050000a0801acf061c4480860800e21008770806a038ab4002a08000d3080013d05a169006c080005303cc90803808000c708000e3496e81019608334750001a48018db62ac041a080187d0c04b0813a083248f00029c80d20807705001198829e0800199029db4800220ab98001e2fe25c0030add314009a,
  0x8000c555e79880902cd8b800a21108bc00b4086b4400ce8dd6f000b408017f3008ea881de0835cf30001bc8066d2b5e000120800463195b4c8018080f0c500611480b01d0a3400fa2fc89800360802a9d000f6c80840801e890031bc810208000c5056e8081b60818ba100198c80080437cc000611360800124ab4bc008808024410076bc8032080116f2c1f20804c08017cb1d1408801a08006490061e480580886b5d00002480380800b23010de480ae0800f7f143c68802a7a9cd4055e06458800400800d01008508803208006070089b480040801655000a44805609cf50000c062458004608001a3022ca48048080031d012474800606609000060b03640018081b181001944800208003a9074770801623c78401820800b470019c0807c0ad44800620802b4f01e3ac80cc0805fcf00065c80120303f80006080025100b0fc802e0dc86000060827b590000b48026,
  0x12bd60001208003d7021b1c805a08026cb0009a8805a080009d031a94802002ea24001c0803cc700069c8020086d00900005c804e08001cd022ac0801c1864380098041518002e12bbd4001a223688001c080742d000930801eb0d2dc0012080a3f1000c3080540882c250000d8802407b0c0031a08056d500428c813e43705001d4080cbd1001888819877a5980022068c4c002a0800133080028d010261004e08001679d82f4800c0800dc93a581c80e6080b1a90034608010108d800030a5fea00006080068300e9648060080004f08000df1da8950008080f2a70024c4801005133c0024080002b08000e5057685003608000650b2590800608141b90006cc80080808bfd00518c80462aee08002408013f3005880801208169030014c4800c0812e0b003d5c80300801ddb000da480201b977c000a0809c350006f0800e080649f00031c8016080092505ef38801e8f96ac0002080460102f318807e0809749000254800a,
  0x816840030080804b005acc801a08001f301ad68800a1fa45400240897cbd0000cc80260766d00042080089f13aaac804063075c001e080045d00b730800608006650178ec802001b65c00341094dc0138412f2c03f2081387f0014a88088080004911fb988050081012300534880640800dd301671080200814515000bf0801608016130efa3c803cd7589c003003ed6c00200fd384001802b1840016080011908001c904be110030112cb000140870b3b0001e880540800b03058ba0805a081aeb50002d48010080003b080035b09bbbd0054ba8c94010a080042710925083c0022270000a08018370b238c80060468900062081da95001334808e08015cd062e5080180800047080085303b3a10002080013d08001850d9b35013661dcd0006c0807993000498821e080023b027ca48078086f74001841443c005e08009a3095340802a0800edb61d2bc808405b5e4001e1ef738007e0801ea1019a1c8006,
  0x8000a70b5e9480347fc43401a608003a905a56080fc0800a1f002848832e20fba4009c1c7cac006c08031c300126c80240801f75002394802408003136e3f048006cb1f600020080029500efe080c608bb6150000148052080264b00795080960808f59001bb4827e08005d101709880480760b80012080120d005dac805e0800f070050e880360f015c00380ec4c4006c080535d0004348006028a38000c08001d301e1408172080013304b21c8348080163d0092f4813e08009ad005c10802a0c47ac002c085345b00022c800a0805827001b9080740808939006ce88054082102900068080067fe464000a08001b7db876080200800f250faba080a2871604006048e91400041cb7440030080022300705c80660800371030828806e2874d4027c05116c0228080031d00a90c801297f720000408007550572b8806208082df00169c82ec080074b8a5bec80802878540018080277309b3a48070,
  0x80276d032d5c801c6d00d4005c08012793e123c80520804fd900661881220800101080044f01d7dd01d887419403800801b2300085c81060802cb3000be8802a08710b700002480c23f631000460fe33400740800be9010e7c8150083630100008c800c080075700721c8028130df4002a08000710e4f008030037860000c082654f0000a8806e0803a27011a8c801e0801aa71462f08096080723b009bec80b86360cc001413c8ac00c4080013900cb948092310600004820acd0008208001330cf3cc808a080025118d3c8818008004d50041888422080033b0800551005145000c081427f00029c80240802dc704aefc80ac083c85d00006c806c08006d30554c480200800d857d77dc805a02f6900046b40e6400240800679adaedc80a2080305b035c28800e08075eb0002ec800a080669500199880a401a50001e608058ab0052ac802e2025d800c8274d6800c608105050056248066b4b3b00040421f50000e,
  0x800cb9005a248036026328004808079ff0196f880245235f000180895f090000608018080134f0191d0800e0805f95004154800a0810d930002408080a571c0005408000fb080041901248900420bb9cc00a077838c01220804d9500893081b60a702c002208001e7007e608074086438b0000b8800c0823c11000460806c080d7fb0002188016080178d03078c801e0a8de0002a080024100768c80123d7ef800660800c7300d83c80f001a88c013e0800125080050b00ff010372080035b1838ac80020801b59041c6880060802d4d000e74804e08000e308003fd025b51004c10252801460251d4006634a680007008295ff0002a0800e080317f014cd480fa081039900327080e0080058101c910800688a27c006a08000ad0800269021a510078080179f16050080cc1ec10800ba08001192db31c80681075cc00062a29a8000408eafad000030800e3746a400c01a4f4c001808e137700003480722c06e00012,
  0xd91d0004e1bd44c003c080502900092480120801e2f082d58801408026b30247d0801e080014b080031301379d013208379cd0002b0802e0800757311334801808000610dc0a4801a0807735001bd0809608092030003ac802a080188f005330805a08016bd001114817808004fd04e8ac82c6070400006608008dd479834820850f154026c08004a9020594800a080c665006b5880860f542c002402164c002a080031d01b5f0804c1e6cd8000e0f54bc00060808885007a90801008fcd000140803c6504415880420802a8901d0ec801e1490d800c008000b5080051b01a589000c0808369007eb0802e08006ad003bc4800e08007730094a8801c0802527040980806608043eb006a748042031dd0001e9caa7c020c080166f102e2c8226383f7000ae02bc5c02d291b310015c0870b55000058807e0804c6100046480780801a6b0008cc80ea01a738002420f0b000100801acf04af1080482b0e600006,
  0x803d3f009f2480440801ebb001a6c802a08000c702096881601c88b8001a0817c150002d4834c1b387c004e080007f08000ef0db33100020800851001ad4807008017c900156c803801bbfc0048053cd40064082d49300072c800c08063ef005c34807208001751015c8802405a480000808022f7000bb080060a86f4002406a1ec00463a239000320800359012c5c834e2e6a30019e50a37c003608d2780010034ba8006008002e30134e8804e0801bbf015114802408020ed0029348036af12080056080f6790047ec803a082473d0001f880120800d871f7214805c080229101693c8078080543b00f674807008011c501dcdc8012064ab800320c6f4c000a080107b0808b080260c3dac0046193188013a1ac7d405a03c0f2c000408052db00041480240803059039ce48008146314000a08021e902caf080a8080bc8f003c0080362a4e6c00060829a29000ac8800c,
  0x84a8bb00019484b6080159b033488802e089d3c001408047a50013c480b84b6c2400381e3d7c0076200718009c08010f30a9bc080440a0018001c0800551104a00800e0849f3d00004c8010080061f56a84c80180803835007e84807e4bacf80054080203300a83080b4080cd630001f88018080043f00b268820c0803bcb0037408058080968f00d6b0801408018d7003a4882ac080b6870002b0825c0800d790037688254183e30000abc4b6400181a5ac400068b72e00026080010d08001a500d485004674d9d8000c184290001208012d1001d1c80080800aab033a7c804003c2dc001a080115f045c68802808000591a3cb8806cc9156000680814aa9000d30803a08000c501ec6c81160308b0005e01f6a4001216deb0002c2bb1a80018082090f000818803602ad5400d806325c0108080214104120c802e8aae00019a06da6c007003d89c003c,
  0xbf8ad400ee096ed270000188062080008905bb94804008097b70039fc802c08003f500640480e29378180044605120017808b5cc9000090800e0541fc040e03b5d8001608003591d718c801a0803f79015f588016080058f1a71ec801e08000970800175488551001e0846ac5000294800e0a2a18001c0800e4b354d20800c7ff0c8000e0802afb0042d48082019f98008c15f610004c67525802a278c074039a0801093140640803208039bf000424805206b388000819abb8000a080587b00209480260803c110005988040080580d000be880140201e000460803afd009f3c808a080001d080017f189c01003c08003fb004e48802c0802cad02551080180f6d00005e0801b6b00267c80440d1fec001c1563fc00180807ef1000e348120030e9401a65a3788003c0802ed30009d0804609c521500000c803c3ade5c00084abdfc005a08009070076e881ce08034e100536c809c,
  0x801b2301d518809008078a1006118802e0808735001bb4800c080017f5d43148002080121f13e7c08024255d48005a080359b016dfc80160800139307cf880360902dd900002482d8098ce40082097911f000018803263f98c00960807aa10027b880fc08009eb010e1080040802a9d000678809057922800aa080ea5f00203c816e08339e300053880dc08021490007e08050278b4000ba080112700282480420800409d1d058801c0801b311de17080181d7f6000248778d8003c080028701c92080de38070c002ac773700044080205f002cd8810e080bb9d004c7c808e080022351345082a608078070003fc803c053a0c01202eb894026c22198c00640800095133c44800c080047fa3bc54802c17ae3c00240801ac90bbd3c8072080a5c5000250804c0800b9b1b57d8800e080023b01267c800a08019a90addd880140804483001ba08060362ae001360c96e400080802be70029e481bc080260f000e6c8084,
  0x1c52600004080157f0022688042026cf400320a26b6b0000108106080102b00b3c480080800c950032a480040b74d4001a2472f8005460169000b408022e10006c880c6080f5b70001cc80c085455400e208002dd07a83880c2080315d00106c80e808002d7989754800601d088004e0394bc000e087a5e70000208034085b480038081102d000b1880820a277400080807d090001dc8258bb4e4c02beb902a80180080bc83001ac880580807a650027188030080010708003e5049819000202a9d400280498e4002401fe0c0092ccce68009c080010d02da0080c608aec6500005c80c408025cd070e6c8042036d08001215597c000c0804ee9001cd4803e0849867000110813c082e3270003a8807e0827040024080001d12474c82e417f2b4000a08001eb08002f50195790086080014b0c199c801c1016f4007e0800be90098e8805a719e5c00ba380970002c,
  0x8ea10900001880560edde4018a081315300073881b608002d7032e74803603e46000ea0802da90013148284080085f148c54801608003fb51b8088038080181300228880044bbfa0001408018df002e48827a08004b100c9fc8108080d5230016ec800604b798000e08020770104e4804e037730005a0804be303df5480120db098005a4b2a5c01a8024e34001208000ad03c4b080260803833025e3480180820fef00056c80964961680016080a5c100a734809c08010f30030fc8072080004308001b72b4041002c0803703015218802402bf600018080089f37783080de080946d00157c806c0800a9f0018d480fc080188f01a02c808a0804e2b000c5080244f865800280842e8d00004881ca08010e7003f8c80700cacd400ba080004f0ea51081220808c5300580c806402b67400d2080025f762960804e0800bdd00d37480ce72c5a800461717bc004e08000611992c082b229e85401b80830d5d0006948006,
  0x814e9d000130801e080474b0041d481ba08b340d00006084f2080009d02e464802c67c02400e408001eb17e064801204b668002a081a44f00186480e208000c1793020806004afa000061a9ab40050146e3c00a80263fc000a08014330633f08048080009508001071b60c100aa092a3e100001480160813b8b0000c0803e10cf5400180e0fd400fa08002d705f3a0803215ba8c000abe6ae800ea03edfc0008080148d004a24800c10993c004808014d50045648094165fcc008003f6740186023168041403f9400012081faab00039480f604cd90002a513754003408048970130d4809c0259ec0054080015d08eefc803c4fb72c00961363b000420813b1f000e64800c0802ce100e8bc8002091fec300001080d008015b500933080080af42000281ca1900018080018d07f1a080020309c400120800eb900672880840961d0001c,
  0x80003d6bd000801e0ad28c01ec0800313080041901d4cd0272128d28008208021f50115a4800e0800b2d06716880340da5800032080c93d0004e480ee080017f00b940800813ebb0002a2869940028080118108fa24801e08000590280b080260800455014794801808e3617000034800a0c93c00006080060d105cfc80200c9cb0b000004800c0800a99003464803008008835f54d4800c0cb734004208006cd042fe0802208029650083dc80b025e3ec071a01bc5800c40800d2d01e900805608003472a20ec802208069bb00585080120800acf16dbd4800608002ab080033b0179a1000e0801319020c8c801608002cf080065b00aa8900080857b8f0000e8804c96777000a40c2f780082a7b08c005027493c002a38bcf000180800d1f030680801603ec4c003c0806661000ec4806208027a700c4a880046d2210004810ea80000607c7f4003e062a08004c089501b000060802c08001cd0f8ba8803c,
  0x21510008c0812ef5001358813614493c00f204c618010208062e900567484fc08005d52a78fc8024082b60f00033c807e2fe7e8001808010fd01f78880385caf580058080c205001ff8805c2e05e00136026214001e087d77d0000788002024b8c0024930de4000608014450162a0804c086b3f90001688030080a7e3001db880920824ab10000bc80b20476a000e40805945001c98804a0800829668c8480c404e3cc00e40cf2f4007208022750f08d0800c0623e800a408015cd031bd0808206cf24000c0331bc00620dd41000240577e80064080125f022980808cc377f80030082af970006088096bd938c000c090fac008a10c2d0003409b9e801b80814927002cf8800608017e1007db480a203993803400849d7b00004880260816ab1000134800a0805c29005c28803014a1680012080032b809d6c81220b49200070,
  0x804ed100030c8008080329902872c802e083e15b0001c880a408192e5000620800c0800683003778802a029cb4006411904c00142aa58c003c0804c570003c4800651e24000400800b11046a40801e081456300195c8078080224f003ce480740802659007744802a080014b00c5a8805808058d3000738805a164d54000e0802ce1003e6880426c33dc002483f1ec00181c5c04000c1df434005e0800a810026b88038080022300773882320ea7ec05600817821000c148022080f5d1001a7080ba49dde40042084392b000048803208096cb00f0348028080733d000dec807204f6e0000c0803c970028c8802c0820489001010806c06c1180058046fc8005a0803dc90455c4802008057b50037fc80780801b25005d7c800604fb38002e0800607098c9480060803335026d90803e72377c00c00241640072071bd000780fe900005e50d39c005011f35c000a,
  0x99334005e0811f050008b8803e080326f00083c81361b3360002c0806191001328802408103ed002680800408083a7001c08800c09f420002a383f6400b408196390004448012100002b146b8080180ef9d0012808000df3bec00807c0818613000dc8817c3e2cd0031c3dd178001408010f1004010808206165c00020800c89028628806a02640c000e08026dd0051f8803008020ab148f488040081e1510002b8814a0588840044080232f0e5e74804c08000e501140c807a080127d016030802a08015910159bc800a0ac9f80032080438b00235c801e08010bb02b678804ebc3554000c08439b7000044804801d3cc014e7000c8000e6f6c34002a04b6f8001201f1240082a9dd3000380dfdc00016080dfd5006dec80ea080009d08003ad08c04101d608007bbd3acbc82fe08000b52b90f8808c0800191021e8080b8080095f556d70817a0283a400ce080a0c90009808016,
  0x9daedc00280853aa300008480a471a10c005208000590672c0812801e37001de13215c003c03c42c003e080022d03fd40808a4b87040006080260f0050208010483f00007a0cf0a40048be65dc0024096ac4100001480180469fc00404f2804005a10677000180800757181ce0806c08023dd01ed9884b208005f302668c80e4114d24001e54cc20007008012df064980801208105d9002bd480181e5c6400120801a35000be8801a0a577c03ac0804357000c5480180802fcf018f6c8080080dae90005b480a208003b32252c8801c02a2100008505c4000900805705003fa0801608b96c3000024805042d25c011e028a28003e1acabc0016080ca750005108006080008901dcf4800809436c0016080083f01a748806608ab2db0000848060081a17700045c80180801f7503c0fc838c081be2d00049c80ae2f05e800c60342ac0114,
  0x802c4101bfbc80040800bc301929c803c07ad9c001808000c5053b148018051d5c00bc41e0c4001e3f0430001653df24002a047b500012129174004808002230d51d48080039eb4005821d37401b8081375300277481680806ff1001f7c811a08004c1023f1882400800af30024288054b97fb000160801619043b548050080103f00101c81e002293c001e02ee38004e4465dc00523f091800aa0811b5500106c80045fb1dc005008006f10122748034080076d10c9bc8020030934004c0801877009d7480480800b29002f948012080004f080010f0bb9f90084080b22d00af50801808002ab061e00801208003a911b3ec80c00311040114080127901d22c80540801ad709f4bc801814558401460803b5903611080040804d81001d2880320800d8d0091cc809091172c010c080141b0203648260b57e3400160800bcf8a3540803208051a1001e148028080027702e02c8008,
  0x800905060aa880100800565088c68808a08038e105a09c80307b99cc00500803217016bd4835a080578900043084de08005ad002b4480446d62f4001c23d174000e080bb5b0006c88018292d98000408085630002a0803805ce3000220270fc002008004c709834480220800be169eb08802408029a1003ba08018487ef000840801ac90051188080080059f032ae8800408001cf0800293020221006e0800ac12ae38480104a916c000608004bd0067f880560c178c001c0800b3f005814806e16a99800400804087000858807e080003d884de480de0800aa90a06e080d4087ca570000f88034059fd000260802a250055fc802e05974800020889cc30000dc801608003fb0501d8809e0801003133724803608000434bc830804e2274ec0402435f7002f4080049d065c7880180352580040081e38b0000a880b4080c18d0051f080242936b800180800805091d288080add518000c1d2ca0004e,
  0x8005cb281c7c8006080034705e080802408046cf0003d880c6024a74003208027e30c3fe8804c08004cd00a1108014858578000602adc4000408102290010148042d2045000cc080aee9000df8802c04450000c40807b71003948805a0801229024174802a080e43b000870800208007570643548042080121d06453880107abd5800a80813283001c68800c08005772d732080a8080082702c9d08026080046909da44802802a864008c0802dc0028080017b4df01c81086dee4c00c208049ab0096f88556092e1ef00000c816801b9840026080c55f000bb0801cabb14800140802dd300c85080a808021b304ee0080ca08009e300551480120800841003528803e08005cf0800923002a45000a080011b46e3a8804a21c254000a534b10004208000c10521ac8068081d9b70000948022080259d061f6880d2080247d001134802a099480000e0804193012adc80240414c4006408762ef00003c804a0e41c00054,
  0x80970f001200800e080045512e2648042197fe0000607027400c607161800e20804bb5003414800e2edf0800a608007c300414c8012080abfd002c58803e0804c1b000694801e080065506ebc0801c062f2800748f46e000242929880100080002f080007f05c7d904080867ae7000048833e0a278400660800d8d0bdd00800a0800493038de4804a916d08001008f4d80006080064704662c80140dbbb4003a5e4f10003608002d731b6b4801a0803cf700c5f0800c080012505f39880340a1670000605bfd400ce08007450bc1e8806469fc000050085fa00030285d000012b60e7c005a3bfc180054081f72d000080804c0424c80098080bfdd0007d8804e080684d00088480d21db2f8001e0800af322d5948720085cbc900007c801e080003d043340800a93f7bc007e08001675cd2d0802c0802b6900204880586c9a38010a5a61c40004,
  0xa6fc080032736924000608447070000e88154246d200038144d30003a02289c001e0808e75000fc0800c116a480012086090d00009c806e0806a8700233880060802f75014f0c804c080052900cfe480c612f64801105bf6a8047204199400660800347b93fe880182aff7800180800025080019962380900240800607005e8080620572a4006c080041b0420f48064080cd4900594c80022c6a68000c0800b51937a00807c08033c107e76880861deab4000a080011508001c103a1e9008a85221c003c047ff400200da954002805e134002a0801b8300df08801e0596ac000e08013eb014a208024080279b0006588054499570002e080563901590c804e086f28d0000d8805608018710346248006080023b058b8080ea13ed34022c45345c0032080b8a50003d0822e093b9c001c0801aad000b04800c523d64008a355890000c080235300efb8800c,
  0xa291a80034068310012c01b3a800240800305004f50802a08010790071ac804e08009490024c08072081d11100018c802008f374007e0821ab7000320800c40b718002a26e9340030080073700ed8c80300825cb700044c8048080045d057e0c801022cc7400b02a02bc00ae2533a802220803f79004924808a080283d022810804602d7ec003e0801b37002ba880f4049740008c08011811bbe48807208019fd0c767c803a0800503015270802a32f79c006c53cd0c00480387cc00381b703400721f90c001f008200e7000360803c0d4cb800c00800125608ad8804e080f9cd0008f4804a0818055000688821008002bd3a0048808208005d55f5a6480623e83d00006080edf700019c801098817c00a808025bd06e81483f89f017c010c10f8b4002a0800859009cd88014081c73b000470800408013af01b948803e16a8dc00a80834e7f0005748082,
  0x800745013f4080a21a827400220af698002c080c30700026080a68f7ffc003c1bf17400600800b5d013884814408001070afbb4805403e3340014080224b001e7c803cb07464006607a9c0009a01e89400140800bcf02ea74806006ee7c011e8d448804142d60c0000808283df000350804c75a0c8000e04a0fc002a033a480024082c77d0000a080040b1b28000e800614003601a8d000060809fa3000bbc80a20d0e80000c0a8da800300811e99001018803acb0ed4006e04013800102442d8001a040664002a7ed0900204034798002a080341b02be94800a0800281098ee0802c0801bd10017d8805e08005f3007c448002132478007c662910023a0b3f7c04b00800a850edc5480181f00ec0014a6b584007c080263f000f84806608023290029a0800e0804465017efc8066,
  0x34d2c000c830324005808003d701ae2c800208058d5012598807043d568002032f4e8007e0810d93000334800c0a9e1c04180658ec02e80800f6b0c04ec808c10789c0006080729b001090806c0ad890f000008807c065e800038b4e8f0000a08790eb0000fc80060f9cf0006808e721d00002080e80802a9701815080120904ec004808002d70400748036080022d00a290808008008338b3a50808e0bf46c0038080298700215c801c05424c005a0800281080028d025549006642ed84017c034cc4005808003b9080055d00adc50020024b440052aa65200024b4343800b0c0ca78004e08068d10144bc803401af6403080827aa90000dc83100bfbd4004e080052701b6d8805001a16800d00800871007b4880440906753000020803c5c4808003451e6400020114d0000700807151004e608030da4cc0013802d3900008,
  0x141cb8005e01ecb400560835a01000260802808006235f5a10805606a14400fa21c87000da01f91c01bc04851401064954c8000e052934000a04fb48000e08007c99d96c480281df5a4002636b230001e080008918c70c801e0802197000a28801c080118d0d1fa0801e0da874002ac9081005ae38ddfc0030d8234400120802ea5001810805a080dcdf003a0c802208da9800b420a630008c080043f0b67288022295014000e01bc680010019908001e08005270201b4805410dfac0044080363500a334801c0b3334000284ffd00052080bf89000cfc801a0801dc500182880460885a4700006c8078080c293000aec80180800dc90025d4818c08009f50497c480c8080217d00febc8004081d6ed00020481aa031b1800060804be5031854804e082cd1300006080060801ac9143e2c803224b6f000061ee15c0018,
  0x807243000a608012080064d582e24805408024af001174806c20bd9c00ac03c024003608ddd3b00001880ce080006d0800097027185001ebbf960004601ba7400f002687400e61e5cc8050e08021a10aab44810a080009d022198801008000834559e8803626a1bc001231dd18008a152b74000823249c0064289f44003823b26400ba151cd80016100006b0fc3e480560800823001b2080d20b7e14005e0dd3400014080159700a468800c08001e703f38080424a331400120862879000188803c045860001808826e1000070803c08001072a3ab8802a08005db0030648022396d2001740ca1e802640801a4d000e708084080006502f808808a08005f3002ab4828a035bc0005a7455c40012080263f04c3d8801609401400024673d8004036dbd800aa08002c522ff9480288c4c9c011407fd94000e521e900024,
  0xc6c48001e08008c30853748060ab726c060eabf92000427fdfec0024082aacf0001cc801e687d8800582b77d80048080269b028fc88014080451100c670801e7318240028080003d14292c8020d1263c0082080332f0323a08008080156b002e90801619e7d4004e3227880030080c311000228803e0802a1d00b98c80040807d630003cc804a11e730027cabfed80010123d38001801be88006808002651c6be88052080062f093594803005772c000c2dc0e4000e0804307043f40804e087fa40064361d1c023608012fd005e70827a0804a0f03920480060801645011e50802408001cd40df888006081a09900182481c4080118d03bd64800a08005176dab80807413d01800407954f800121fb594006208038d7012490800c0803143000de8805e189dec0014081ac0f0005ec800a0a2ea0005a08a89b300002480143f4afc0012,
  0x80444b0012648018080038fc26b3c808208000e962c958816808d9d4d000018832a080065302e3bc82a64de338006608029a10070d4809e664f900012034a1400280801b2f174a8c802c11c92c0034080b92f00516c801408007cf4b7a24807e0c3a28004845767800be0a2a37700000c816a08008330874e88006c344d400040a82ac001405defc0012080051b080064d003969001c08000f1034620808008004bd0036a0805403d0e800de025f3c006ab4f078001804e498003609c800b00000c801e03411002f0081068d00203080540821c61000548813e03ecb401f288ee38003008eed0300005880600f5d6800a008ca18009c05e29000ae08004e105582481502fc22c002c08fdbc001c01a82c002a01a1f0000e8c7694003cb8dc2c00603601540022080035b03ffd8803208fa1400420800301348b50801c,
  0x8000e302a0c0801a08000a7080011904fe45003c0fc4c400788fddfc001216b080000c4e28d8005816ce7801ceadc1e4001a0807e01001c488066080246b01004c80960800d79009730815c082179d0007a88096080153d0a9204800a1752780228033bb8000c042a50004a08002690175f4800c68cb94005a0803c1702a53080165163e4003e0805c6f004f18825608011f510d1fc8074271094000a08000e5080016720ece1000c0adef8000e3aa324000401b57c001e048fd8002c080008908002331976b1004e08000df164cd4823a0875000084326f08025e081b9fd000094810e0faee000c4080013d08003fd036f79015209baa40012085207f00005080044fd868002408001cf01d880806678aa4c0062081a8d9000d70803a0f8f04000608007db5209b0800603e9f40002080074f0691a080280800b990327908008080025930700080040801d63001368800e,
  0x25a1c0026080f661000e50800a080035f025344800e080010f048d40803432740800540810dc50050d080ec0284a802a6201cac010208002c5079888800c0800b6f0015108066100004f6e2a3c80100805c7500f5dc800c080006721876c800c082634d00033c800602faa8012c0800125080023b0386d1001409d378001c0808fd5000210804298fe5c00300800779005fc48044082337700058c801241dc8002a072f4c00034080038f08032880620803623076994803401d514003004239c0072069f48015002f32804c207bdbc005408001510ccc9c801208014e30043f88008080045d011cc8805e08032630200dc801e238a1000120800377010554805c489c2c00060800095066e78804208075b50002b4800a0809e0b00039080620808c39000224812a0805579001ba8815c0b9e2000a41f45a8000604b70c001e8101300006080f67f001e94801c1f76640006,
  0x76e0a800a42404d0004c27bc5801fe0815f97000294802a0809ce900efe88032080655f000e5c8016066d98002408000fbbef41080180800a3d03cea0809c0804297000f788014083305f000140800c080263500474880f008016bd000d8880b208001a500fb048440081a6ff000484817e4d46a8003e085fb030000a480060801d5d0012a080060ad08c0036028688000c08040db012bb0801e089aaef0000dc803423826c000808010fd07321c800a9508f800a40cba4000580af5300038062c60000aa9c1f4000208000c5116908808a080139d041bb4802a11e3600058068af0002a0801faf0b5a04804808010af0b6784808008009ef00521c823a096da65000028805e08ec555000024800808051c0006084291300034080f60de04c00ee5b6ea8005c0802195004b40802e080036d04e78c8030947ebc0104ccbf84047e0800a61004e008066080ea110012fc803c,
  0x803aa500f500800c049658004e317d4c009a0802e0d01c788806e080517101e2a480a8073aa402a00874f401140800223297764800445dbb4001e080002508000b3157ec1005a9087e4001e0800851008730800e32467c00184aab5400105178e4005c080098910753481860a31600022080134504ea2c8042032d48000e042814000659a1f00016091cd4004e084d753000348806608000fb03b79c804e080011b03390080b66a423c00c40800089c720e481a6080001d08002571ce1c1009a93207c0006081c8350007808008080061f0306d0804c080172700b3588006081af6500012c8030080158318236480320354c8003c1a0290007008006a3b2935080c20236e4006408031db002304815c256d94049454b7c4007208b5abf00002080100800e955bc08080504cee20001e0447740024080019105f03c802803ff0c000201ef380058,
  0x811dac044008011050dc864801805dc7400a06349d4001a0fa108000a08022670033e48038081df810003148040083273100063c82be01a3880188728578000a0802063005f348002080026969d970807e1d69ec00180800c41007cac802e080006b080010d180859002045b1c8008a48f6d4005eab9eb8001277427c00480e6c4c001e08005090a21c8801206a854004208000c103aa408032088b2b90000c4809c080059f039c2c807e4d0788014e11a744015e0805903020050813e06c964003410f104028e0800f5925b150800c080002f0800161d54b49006e66c9d4003c080065b73ab04803c02cccc00fa286ba8001e080446f000474803012945c001431c8ac00400e0cac022e0800dd3066468813aa87f04000a31de50001a0808c4700161c805407a3d40046158b3800080bb6b800063f02a40066,
  0x8016750014e0800c0439b8003a03db84003c0825add00008480546431f4006c080298304697481ee0837e4100010082920800e7531c0bc821e055520004012b0a0001e2144940036118ba800662ce5e4001408003290084dc8054080098f001e1c801807343c00280800397012aec80305c4a2c0036080181d0023d080440800e8f0013b880b40831e490000e08048d47cb00204080064d26d51880de080048b638e6c804ebe0af001d426ee9800160229d4000808472d30000c480ac0816789002724806208008a50070f080340806727017fe88080183758025e08db22300007481301d664c0042080a0610007c8803849a188003601e3ec0094a69ddc00420bece0003608002d72130848030665184005a1f93200012080002f080c4c81380801087020f1c803e0800a57002bd080761666ec000e0802077003ff8806008003f10774988046,
  0xc7d84008478edac00180801f8500e134806608000a3071d40801821ebf00004080568f000588802c023750016808070c3007e2081ae08027e30eab9480f23860600262244f2c0018080bfdd0002dc80660a6fe0001e0800199a9f2cc802a4f4d30005c0805f5d0076a880400800089024a08802c31dd4000600801d09009680803c24dd38001008047fb00fc78800603483c00a801ec240014080016701121c801801f96c0198368d6403c008394ed0000dc8054082be890003948006328930004607f9a4000c080151110347c80380800a6700d4148010080a82b0006fc80380800b29007cc480d60815fd9000180805a08008ad12897c80e60801a6b01a80080cc08011fb0c9db881c20807771017744800c0801181008f0c802203e3e800186283080072080374f04449c8012080821f014730800c20fdd800449e1010000408018771ca1788090020f880014,
  0x6e07c00120b3478006208a201d00008c8022082e01b0000c0800e044b3401e01b2224014467162400e408000c102173c8004080ce9300035480bc2708140010080d70b002664801836cb4c00420800c910498c0800e0804067009bcc803408040db0018fc8012097424500001880080800c315808b8800a88fcd4007a11f5000034080e53f001b78806c0615c000140800cf7001318809c081a9810001a08034080161501ed9880503256b800f4080033d020970811606838c00e45fd14c00dc080038f0513248036080038b00463880420801a69015234801e080008b13e8b880020805cdd009514804606cd08002608006d933cd7c8064080121f0014dc80fc0805a7f0004bc80800b541400281e5f6400de7e0ab00150195030000e080037700dec48012180001d693f70805208009f71b6b04804417490400dc080156b09e82c827008000a393fe4c8038085be3500008c800c,
  0x2e3a8015c08008270146e080722d55f4001e0812a010007008030932860005a081c9d30001b4808e080f7730018f082300801acf00475080300801b9d001430800c08007f7001f88801c085c7250000c0802401e2b8008c08362000ac08002a100f8e8806c080059306e6d0800608000c708004b101209d005a07d01001bc080105101fb1880ae0806db101440c81a40800097090fe48308083cc13000304802a080040908fc5080280807ef1001860802c0229d800420801e890047a4805808767290000cc806008060370009fc815e85baa800120801633016f4c802a6e9d20001c080018500e2c8802607ceac004811f9fc00309dddac001c0804bdd025d7c8038b2bd4c000608009717e7e5881841fa430002c03c0880168082f8f90000b881d216077c01dc08003e50263bc81a2080676f00085880241597e0007869e31000180801613004d40800688694400200656e40004,
  0x8011a105f490803e02999c005408004ff3f1f34801008036230005f480b0024acc012404fd7c01be028ad8006a080285b01c74c80b008129730000dc841e3088f8001201e2dc0032044470008822bc0000060801ff3000714806e438878003a0d218c001e080113910b67880240800985007e60806606bb5c002038351c00fc0806085000484800608005e7010310801208020b9007a1480cc0804a7d00908c8006a26d48029e080bdeb0002f48018d0815c0002d56ae8013c08081df00492080c0088620001a0800b4701f4d480700800281d384d48012080462701318881bc01fbf00264052098000608786c100003c801803c2c4002c08006ad042fc480d80856fa70001b4806a080010110b030801e45de54002c4a9434007e080475d0265c08054660728004208339a900060480120f511000280f38a000a20801d8700981c8002,
  0x80db1100016880f22395fc00e8080092b004b9c83f24bbaa0009005cb4000ca0800053080024b07d85d0122080188f001388801c04bbd0000e080060d00db2c802e24eb38001a0969e3d00001c806cb1f734003a086268004e082d6650000cc80d20895e6900010880e0080855d0002c8811408083d5004df0800450740800140b70e0000c0800515008ba880e40800b2d04f3008052093794d00000c8006080111500e79080c009f0f0006262fa5c02ac080080f5b7b8481c80800449080056500bbe501380216d4003408001e7012c6c806c08001af00e2ec807431135400a63b1240007209a9e5500000c802022c07c000ac6f9a800a8080139d060858802a085b4bf00003c801201a1c0002a080004912f8f4805a574428002a5563bc00320cd5800010037260001e080013701d244804a0525100010583bf0005a08007737341e4806e0808bdb0094a080b8,
  0x959a68001c08000fbb36cd0801e08006f710584c80260803463001688808408013bb05686085bc82630800c20baf5c003a89a0300018027b400014060e98013c080025109b0a0805a08003ad26271c8036100001112000080508509a000b40892ed50000f880a8933298007604ee94007804860c006608000b308003d701da0100440800313014938803a3958bc00200800dc975c59c8022c4a880001a083a1b9000154804e0801bf7010af0801808024d9003b808052081895b001d64805a080058102ce08806008067e5002148824ea0b02c0096068ba002f80804f85000ff0801808003d107038080624914ec001c0804ed70004ec8030426054004248432000366da03400feb770a8012a08006a302d0b480904cda6c0158123adc000c08204e90001f4800a08030fb003048800e0609ac001e01eb50000a01c6d4000e0801d890054a08034,
  0x82008d0016ac8058080aaab0010a481921bc64803140811d310046f0813801a56000160981b5b00000c8006080009d063858802a080c0370002ac80620837ed90001908018158660016c08002cf09de78803207223c000c0821d150006a48048088544006c021c1401b603f968000408006171ee9d0806208013490125fc802809380fb00003c803608000bf0c66f0802c0801da500a478809c0805d41014920806a0801b4705f58c80a81cd27401740305340486080016f02cc58803608000590a4d24803c08013c300372c809808024c50013b4806a080993d002b2080081b385000180807a1b00b8a081ea0850039000054811408005db002cdc80660801c4f0016f880020c0244000a06d80000020800cb5150d04801279fc280042080019900fbe4806608000f102762880763f291c0032035578000c5ee520006c05b16800060444ac006004c93c000c080062f157de4801e,
  0x802b5500fe48807008006471f8fd8802642ab74006008032170031dc804e14ef70000a0800d3f0c7c4480261d4c5000160832f7700015c802a08004250075f0801e2206d400180801529003bf48018080271900e63480380d1dd400649e21c40002080022d127e8880048dafb000784647c0003808001c112b8d08018653020010e080085f0b162c80f0080164f01f82c811408771c0064080089f1b9054808a08129fb0019e080b05dfec0004008128a10005408566080062b00c83c8016080069d002628809cc4119000061fe42c002408007e129a48c80ae046ce00008201a3000160802e0100c924803c08000e509246c800815feec006a0801b25091728803809d048001c10f7a00006080047f0569c480680800f5310d884806c25006c01cc3aa6c40012080038f0831f0803206ad8400d8080bb4b0004ac80040800cf100348c80060802ff5041058809e,
  0x43de00007e080123707d794807c08023c90cf9b48032baa5880024080081500f0a0803c080060d00d2c8801c0247b0003630021c003808021e500f9bc801e0807bd300036880a2080011990400c8058bcf9dc001e042408001e06545401640de16c0022b0da200150be638002de0802b8d00089c802a06167000040802a55000b288042080f07900021c803224c980005e080b38700a65c826c076ba400fa08063d900d99880b008019a3023fc8804601ba44000208053b9013fb8803a04e084000208aeb890000b0809408004c100bce880020acb44003a0c61b0000e44937400540800dc70016348022080acf100085880741c79000004364968002aaf0e5400120800623002e80801ab2fc0400488b7aa4002a2e36d8011e08017bf0f0714861a080028301b2d88244a44750003c029a180018813ac80068,
  0x8505f700038080120a43fc0006080be27000170803408004cf003c78801493e2c0001608152a100195c804e0c0fa8006e08000c5100cfc81ce0845109000080827c279e4803ea1b24d4008e1279980006080e7400cc080189d005994800c031c44009c0804b0d00b9648012081c451000180802a080a56100acbc803e09aa90001e0802267006a24800c06475c00060728300018082a6af000860804e0801ba703769480306b0ef400460ca0f800120801d3f02016c801e341b08003e15011c000408002510800445010c15003608b398001a8ba354004c0512ac0054080028d00c5f4806c085e06700008480303ab36c001808000d3012edc80e41fb17402e208000650619e0850a080814300038481a40803bad000a148012080015d02ade0802a080e3ff0024cc800e42a210001808e2507000040800a080125f204ef48014081328300013c80180a0d44002a,
  0x98acb700002081c8080946d0107f0813208aa8ab00003480ea486248005205cc4c001e08036370029b880361394340026080422f009a00801c173ce800180801c3d037ff8801e0802d8902166c80320863bb100005880040801733001c5080780800e1d161400801801a7f0001e14d6e4002408002510b98bc8042093525f0000188014058ea000101a0b80003c08083cb0050288026080010f11b88c8400019914032c07942c002808008e126cea480143d3ffc000a63bb0800560802f6f0008fc80405ad254003841a24400465f3070003c08000650a4358801e0802c93084e7c807aa084d800761575fc005a080247d008fe880080800bf503a198805243506c00a80583740002080444b000aa0800a0800cb521c6cc80782666dc005408017770009fc802608007db04b068801216ecd40012a99a600054508f1800d208025930a6064802a,
  0x91337100002884a43d52b0023a080c54700016c81387c8f9400160801da500f4808020084313f0004c0801c955188006e0231340034080003b080015b6685d500180a302d900000c802a0804c1500294080200800493124c0080100826245000720800e05309c000c080ef1b00014c806a3766f8003e02c02c005a63bbe8003c0bf650004607caf4006c322b0c000c080029307200c8042134670004aa24e5c002e4f47c0005408010fd00e028804e08038e101a07c81980800f0d1fb81c823008039dd00047c80ea0800757001ee8813e64ec2c00de,
]

theorem S0 : RSFrame.seg 52065208000000 52065208997744 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100414410404114510114000514100500514414014414104504000400114404114504114010504104000414510010504514014110014100110014514510104404410100510014014110514404504514104510514514404414514500510414514504514514414110514114514514510110514155554514415550455554515515550555555515555514555455515555555515555555511555555554515455555555555555555555555555555555555555555515555555515555555555555555555555555554555555555555555555555555555554555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065207991808 0x0 D0 7627 = true := by decide +kernel

theorem F : RSFrame.finOK 52065208000000 52065209000000 52065208997744 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100414410404114510114000514100500514414014414104504000400114404114504114010504104000414510010504514014110014100110014514510104404410100510014014110514404504514104510514514404414514500510414514504514514414110514114514514510110514155554514415550455554515515550555555515555514555455515555555515555555511555555554515455555555555555555555555555555555555555555515555555515555555555555555555555555554555555555555555555555555555554555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065208 * 1000000 ≤ n → n < 52065209 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065208000000 52065207991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065208 <= b) (hhi : b < 52065209) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065208 52065209 RSData.cov b hb hlo hhi
