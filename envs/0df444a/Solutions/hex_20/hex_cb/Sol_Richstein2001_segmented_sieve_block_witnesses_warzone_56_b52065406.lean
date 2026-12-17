-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065406
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:05:02.871353+00:00
-- url     : https://prove2.me/submissions/fa6ece7a-39f0-4fff-a547-6d6eadaea6c2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065406. Every even n in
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
  0x2b744000632a0400064044748001a9151f40022080050300ab0080300800dd301896080bc04e63800fa080007f0d97c480981463e400de080097705afb881f0153a38001e080005304fd948048023f940014084a26100005c80600434140048080377f0028b4802a05c93000c60807d5300698c80120800119043720801809fc50000a08002ab01d72480240800e173a8e04805a0881a0002a08013bb0599ac84fe08169cf0003f0834e0800a6f0063fc803808001c1021f34803c033d240016080022341b6e0801a04b3dc000a08042dd0021a8805c6eabe00012a7785c004c080180700e2d48012a97d000032046d74006016072c0066080377502aa3080360800f5b031c2480602e5b440004080008912b36480120800bfb00127880740800db701e3b0c022cd1a9c00120800a8b0068888012d7c064005c2fee8c00180898d3100001c9632,
  0x801ff300c3f88016080351d0094d480140800d4f005c44804005e29c009c14472c018e02884000fa0800419011d9c810e0800c25527190830234087c0006095f200010a93080002c0808ee70003c8800a080042d029ea4804e0856cc900010880202c83b8000605e6b4001c08053ff00393c80c2081807300077080580e2a40001408038d7001388821a72f3cc011a02b2f000a4849ff80088080026b253488803e0810b5500508480a6080037100651080c88cd88000060fef840012a87bd0001c5c389801e0081e121001608817a18d71c014a094afa100003080067a5b3c000e3bfa9800160d6efc00d4084ec9500013480704d430c000e0809b27000ce880180811555001508800608001df08003fd027c5d007229f7b8002a51c58c001c081eb5100009c806001dcdc03382b83f4002a974908006408d2f1d000060804a,
  0x8002e38592008224815c380046080155f1f491c800c0c333c0026080056500d8c8806c0802b3f050ff08118654b40004a0b663c04b6080d4e300104080640802f4b067818800c080026b00fba0807e080c1cd00015c803604e378000609653a100000c801408bbd4004c01d61c002c08013f3013ec4803608008c322d6d88064228720007410e508030622d1bc001e0803ad500049080341340580086d2f134001603f9300048064ec0000c080004903f0a88060080060708e008803e080385f000eb4804208000df0335d88048080119b0023c880a830a2f800040800977016200802a121b840018080085d022f44807e3820800054083de29000138802008021350097b880526bc3640030080036d0083f48012080082101e990801e080645d00b064804a4738a002ee08066e30012ec8046080615b000dc880440800fad07963080940bacd80020084622f0002088030,
  0x80037300f6cc80840803f3d0051e4845608000b5018bb88006080b4670006b4801a31bd1800300800239080033503f5a90016089f04000608078970010e080200d7a20006602b1a400246eb34c0012479798000c03fd90002aab1bec000aa5049800502fe318004668fd24007e3d29000042080032b005754801a26eaf8022e081d07100046c80360803d1f00218085160801051015884803a01f6e000b008007c3024080807e08001bb02a79480580811fb300081c80120801b650b8fb08012080148d0012e4800c9a9d7c00d4080011505e48c800a0802cdb00f768809e080c5410076848034928104001e080064917d4088024034fb000020808207001f04800c43c4cc0010080025f011ab480240843061000084803008000bf0271d480320797c8001608038410086348030080445900045c8078b14b3c00060800d1f05e14080246822d800180800373b21c288024,
  0x8002f9028c74800e080475d001288800c9d9270004677031c00180a2d38f00000c80082444140030887da400220801f91058da0801e02205c007e111c78004a0690ec004e0a54131000008801e08009550775cc80d80801f51001f1c80040654cc00b6061e2800400800fad25540880140800fa11f8bb0801e0738740004080224b03b99482300cc96b70000048384104734003008000d30188e480be8168e8005c0726100010d0c2f0007a08b6c3b00001480220802861000948802408000350800115157a71008c3de1b8001e0a7ecc001c0d9bb40042091e00004a0800527011854801e080006d08000ad0ae911001096a710001a0805cc300ad84803a081bae70008b8807a08002231557d4804608008db10d448800c0800281052230811a08000b3023de4801a0803a79005de8802208005d502e6748026080716900e3488034080028300633080ba18fccc03c80606ac0160,
  0x388280018070268004c0a9770006c18b9e801380819f51001c6880386f8f380036022acc002273dfb8003808037df0550e8800403a7d0003e08a32c00128cf3f00082080006b388944810a080007f080013d04ed890004080014b07e750802c0611680012041834002a082ed1d00008080100806a670004e0807836c87002c601ca54018a53a690007a0937fc900001c810e033740010846c1b000180800aed014480809c0800d4f037238801e1b0fa40016080010d54cae08014082d65f000a28807c08000d373b9c0805002ca20005e0f401400b40800b1b001b848174d58d2400620c16f0006642eec400280311dc00180802fd101ac7c806808014cb00128c80100afddc00263009e8000a08029d5019df480620800e7d1a9050810c0804b6d0004f882b4080503f00f7d0801e08004b101b47c80760806fbb010f988222,
  0x8607510001ec803e1fa3f000300805873005510804201a2e4002e08012470394508038375dc00004081d18b0000a880180c2d78001408009497fbce080b408a42ed00003882f88a9c7802de197ffc002a451838004c08000470436208008080e1bb0001f0802208002a1bb5c6c801208001c96301c8801408002f901fcc08004038058005609a04c002878da3402840807303002fd48018c5ad1c00100800313d9890c802c05395c000a18a278004a08677400660e9e48007c0801b41000ba0804808189550000f080b6080277701109c801208030710014008012080050b010f9480820802fb3027138805602eeac004601f620005a028d0400120822c85000228800c080064900fd50802c080004708004cf064329001005d70800360808ce300696c82700da31c0206080368f00a5a081900db240023a0801ad716d244802c53b25c00040801bc5006f24801a,
  0x8000c11c53f4809a080044f3803d080e6205fcc03b289d3c0003208018c70cddd48054068ecc003a01d1c00024392bf8011c080d04f0032c0802808004450076b0802a08106bd00087c80120828ea90002e8802a936b94000808001d3012bfc8048030dac00e208002e73744c08014072b780120080137b0196a8815a080403f000414802c0802c3901f72480d2088408008208182530025ec80668709d800500a0c58011a7d377c02100800d21002d6482da0800ec3172050802a08043690009548012080091d00f7f8800c2e4760001401afa8003c480280000604dc3c0028080062b005754802404431c009c080019182f97480ea03a8f001d40804b85002da8815c0800137054e7080261fe88c00040859dbb000054808c204b5400960800a21001e98804c081da170000c0801a080082100d094803a0823f80060080919d0098e8800212ad2c0034,
  0x58e4d400600815bd100030c80cc2a1f8c00140800b1b0281fc8010080035f1a223c800208587a7000038801e0802965000664800c08000bf08000c726752d00121b3290000a21711c00ba3591d8000208139eb00042480820800b6505c580802a2c0e8c00e4080011b0b7da4805a08050c9006bd0806e01b9a4007002ca84015c080005375f59486920803d9d0602c8804c080098505ec808020082fa790008c0801c0bafd800180803463001548803011c178000c080005908001df1921e100200882fd3000020804e080033d006b9c80a60637380050111158000c081e94d00028080182a7310001801a560001808211c70001d0804604d9c4003e7049180030083f97300054880dc080004312fc3080204070b0001c31e078000208005e720f504802801de2c00143a2f94001008012af001af4808008000b501d08481420800c415ea80881d00839a25000158806a0831a590009248050,
  0x800a675501b481de3f8688000c08000ad080015d16dd31000e08003970067e4804c0834a0b000354805a01a77800060803bff000744800208004cd0f3038806a0804ea100186c803c080c827008f4c80e0080f94f00023c811a080a9390062d880f00816411000358846808007bb04a2488186080120d0046248006295550004c08c30cb000018804e066b4c00060718500014080082901a858800a5002ec00540813c990034a48006038a60001808000c50137108030080001f07887080180850fe9000120800e2d8dd400183f070400280803857000f24806614c98802ae080517100759480460800f6b003b108012083bcdd0005c48056080625f000f40802208037a300090c80540808da70004bc80aa0c0b8000a608057ef0067a485360197d8000a65550c00020800cc74332108018083f761000080802a080095f0026fc801811357c006c080005946ef9480520801b31000a80806e21e884019e430478011e,
  0x800ffd09de1c802e0801da50041a0803006a08000d80800409021150802c06ad18000408f74b70000308060080023b00f390800c080d537000348801202dbdc0048020ae4000e34040800760800737002c9480663b7e7000081acb0000760800e1d009eac817608004cf1f93288196080962f00038480c80804bbf002774812a08144950002e881b8061d6800b408000e508001eb020741008220fa5400204fb3d4005e080011b68f0408060026e80008a1551fc009c19e9240008080109100347c80466cb65800260800577003214803c0800773093db4809a08030670958208060080008b08003350857a1000c08457f1000468802a6d311c000811d9dc00420bdf2000544494e8008a02a90400220800b515a9c60827e01bab4033a0806fe30012f0814c08051e302d2f8801816f3b8000608002f91078cc803a08000a3016db8803287ecbc00400801741001df48110,
  0x800779004dd0806e6c2564005a2849c00078080063d29c1b08136080094d00acbc806c0858fc01c804692c0026080b15b0001708006034b4c007c08001bb9aac3480c8225cec0028080180707ea7482be0801a1119a670800e082cd550000c4801e01c17800280c96d8003e0801471009d9480a0085332900029482be027f30011a08027170b38d4801e080410b008a00800e080011b00d09c800608002cf00501880062891140018d3393c00120800c9d4d61e8804e08f9ff7000014808220b908005008004ff055b68801e080543500085c801620b410002636dd3c000c080098f01a2cc822c3b790c000e023518001e080b4e500272c803010000e304ec6481a4082aa8100033480520800b3f1dffd0806c1b4608008c2b3180008408005ad00b458815c0800eb7163b40828c0803d3300286880201f6358000a073be4005039ef6c00300835ae9000454800c,
  0x4fd4b8003608018df003ac4802e0800b89afc80080c80801b9d00c67085aa080c773000834822e0800d6906bac08060025200001e457f5c0012083677b0006608002092418f000034801821455c005470d174002a08004eb06a9d0807208046d300097c801608007c91af22080200ffe20000ada627400069dd700000e084c45100010c80422309e0001e1964ec001e3566a8002a080158300409c8016080061f003c48805c0a02f130000108054044f78005208013ff0efb8c802a30a2900074d35fe8011282c98c015215a9a000cc0a5602100000880e417920004f8274e70001cb1544800748030f000160801e6d1050cc807808b01d300003c8018080010f4ce1ec803c084efdd0001d4802c080030112efcc807c08004070f1bfc80060ac47000480800a971e12c0803c0800d0f00151880200800bb70029d8801208096c000401cfa40006,
  0x800aed001d58806c0bef50021c080110506196880440800b5100d990804605cc7c00060d95d8001202799c005008004b10a745c804e6aac9800844ca6b0005a16e44c00580de59400080804d650197a480340800409012f0c802a082da810008408164084428b0000e88024081dc210004f080f4052de8007a080463900035c805868727c00c2841d6004cc0800c91114e28806c0800139080019109d2310020756f70009608004694bb7ac80460550c80032241bd400182181dc000a08002a1006c90801a305444009a080010f0800337010ae901323c4bb4016208008ad03b400804e51c2c4001a080f8590002508064b7c73800140803c4f014840800c130268008a16cc4c003c0808eb100313c800a01f99800c2080058f0031fc80124007e000d008030b908c0408078022b90003828642000300800935026a80800a08006fd0026c48152,
  0x800ce30070b0801a68e1ec007275fbf8000a08068ff0155c48008080061f04241c80c00801b3b007034802e1403e800503e85c80078080141b12e69880222e62b400180800233080058f00816d00020f86b0008a2bfc4c007e080073700676080f608001bb0134d4839608005fb0df078841e0aab8c00de080002b080005345ae91001801caa000060802c39006084800808455f500025c80520802e19014ee080ba080206504d3648014042c5c00580917bbd00002480185eb7a4001208003ad5229c0801408176890000c88028080002b1ad3a88048080035b039678800c64e36000600800167014460802c8a62c8001211d0bc0030081069300026c80480800373008a64817404dedc00060802c57000500824c0807e61000c28819069541800060804219011ba48008080bd8f0024c480600291140034080457d00a5b4800c0824c5300017480560800d0f0cb8c080340829b07000168808028e2d801a8,
  0x8164a70005288050073e38001e08112a900060480280800ffd01460480d40e4ff4033c21a99404920787a8000408003f50098408050200c200012080205f00533c800a01db38009608021f1031aac801a350158002208003e501c98c803e4466080064080136d000c00804e080042704710c801e08003cbc4bfd880447ec3e0003a0904d79000054807a1074580078d92088003401db20000295599c000a080775f0080b880787a86f8006003b628001e080018d049f5c80da01e418002a0845f130002bc801c08016f9009e7c801e74c9a00032604aa4022608005032e47f0866c080c9370002b8801a080621701e4cc801608000c705a168803e0800a1f06c92c800661f790003408000ef18d4b8805c81a990001008029d503e01080502427b0001e08050c900b5ac802e080139d006c7880500812ef5003b48802208016cf004e3c803c080c46100018c8006,
  0x8030b90008e4845408084830006cc81160802303091c70800a086746b000054800c04860c00320800b150bcfc0805408003b300dcd8804e21586400064d2250000403e5c800484894f8003c080812f00a4a08060124da000020800b5d02f79480de082fe970000e08006080183500c4f4806c08001150daa748010022554002c080afd5005954800a1039500050272930004674ff4c002408009550041ac8030080022d016584806608020890138f0823a03324c03ce578840000c0817fad001f18804808027e3013a18810002cc58006608000530d913480488568fc0024082e79f000174808408000a309699c80a80803d3f028fa4811a0881cf5000168806c0b85300042081482b00144c804a044ba8000a2d348c000ec935f800240805777000680800c0807dd5003278801608362110001448014080201b078e0c803c0a720c009608233000100800d87004710800c,
  0x92533f00003080260c452c004ebae0d800480802209001e28801e0fa8d400360813c69000fb080040800101028a888042095b80900000c80120800a6f0016208032100001f2dc2d4802e080d711000120800e08009f500259c800c3f44e4001808021f5003194800661a290001c08000ef08004ff040d2900021738fc005808054d10047ac811a06447000903b8ef0001e090fe4008c50c96c00dc01d784022808abaf100003c824c05cd5400ce0bdfa00054188b58000c0800a67028be081ec081708d0014f8803a2a0d1400087330c400245188f4007e08037d5034d00803c0807beb000398802208009a32ea5d4800e95dba8002a080038f00f49c80be080021d011aa8801808012d107b79880629f85fc000a080149f001bf0801e0802ce9004b84807a7720600022080071f002e5c80963aa6d0010816e060008008384970000a0815401b378016a,
  0x1c23000f8081731b000320803c824c180102080353b065c8c80ae101d5801201fa888003c088575300005080120801a930018d480280800c110294e48006080058f006c308018080024b00a560801808004490156f08006082db89000b9480c0b7f87c00720816b77000540803c092958000608007d3036bdc801e08013450b5680804e0800abd001524808608087350006c8801c5e1460008c02190800900807cf701226880d2bb1d7404e60807705008fd882ca08006110045d480704da6b4003208020b1001a60801c08e0b0d00001880b09850d800280815145000138801e0801eef15189c80660800095159690802c7592f8002408064a300c2b08064365808001e08015bb1141448036080041b006060803653d5ac001808006070b0754808470ef24002c4c789400840260fc01540800043080009d0cd2e501f4080009532c56c803039b63c0196984c0000420803c4f0018248426,
  0x297c400400b781c0012080002b0b1cd8804a07a94400360c41d8000408017c9039870803204a0a400100946a7f000024800c06a89c00300780e4000e0800ae5315458800a02025c000c080fbf300039c800621ab60000808001e704e73080340800eed22dd78805a0800101080013738f61d020009ea2c04a20800805004ef0803c080cb0500139880fc080c1e10003c0802c022dd800040800443011520805c081235b002918805846ec780050042c6800f0dbf0080196c4a2bc001a421c88001e080179b0009ec8028cebb840054152ed4001208007371b564080120800239a695b48084053b2c001202b110006e6549c4001c2d221400320800b5d010c78802804b85800020800727002594813809001db0000348070155c0400aa038300021608008cb81d3ac834e0c6c98004608005b30637d4803608484df0000c08018,
  0x8084250005c48006422718003c10f500001e082afb5000aec807a028e10003408003011f6f6883260801ead122d648070ab1224001e08019930f5a00802608a21990000d481bc3ec56c00482d1ec4009a0bbe48002c646b20000c080635f000ea8800408000a30fd80080148469880016080219503db6c807208002590062b8803617763c00480808d0b00146480785f544c0048081246d0001ec801e08004190254108096a82c4c006697def800380827f910001b8800a08007137b1ac4801e02974800207444b800160804f87004c74801a080c5ef003688800c01dd20001e08025cd01ad94808a08013ff0016d080a208001b11f6984851008034af013b9482dc08000bf0172b48012080ddcf0019708004621c78003c0800d4f31689080061e9fcc002002335c001e08090950008988040080df09000588807e08006f700209480de08094e1001170800602052c0014,
  0x800167174a84801cbd770400660904b0005408000df08001990b0149006009c947d0000188014032720007237e214000408001b1080022d01233d000212b8f0001008000d30800175061351004809cf00000c571ab8005aa1e82400140800af30026548028081943b0003cc80ea8b762800ec735010004cadea5800a80817b5d0007688024087150300006084745c3088010e0800e7100207c822e0ec880002006ebc000a6080076d3aa8a48050085fd130000dc80483ecd2c001e100006b021128800a09384c002608005ab0580e880305d986800668100c400281ff28400360800ec31beac08008a486f000240b9368003c0801ce100fe50801808034010055c0801e08002571a464c803c0801cf30370ac80581b64bc00080800d4f033014809a08012b90acd5880e658608400ba06be280066d5b72c01da0810ad70025b88120072a48000a,
  0x800c83002d8c80d0080067f00360c803c024894002a02c3d0005008069df002030800c067198011a2a34f4001ed2b0d8012c08006c52cedb081aa08043f101679c830c08306310003348342081952b0003a080181ef530000a080144d2c6b44802c02233400100801fe10009b48060086bdf100005480120843d6300018080a823a4b000361e0ad4000e0806ccb001238802e08003c700411c801201b168003063b118003c0803ba7033810800c08011d709a45880d20801537003ec480c6243df8013408a9f0f000020805204c284001e0800067142440804a0ddb34006c0802a9d04bd7c80120476300004080014b2a328880500f036801260800f5b1fd5948708080c8ed0055f480420231880028080b2010005b880123003b40002683590000616f6ac0034080040f0586448060080358d0065c4802c10ff4c000a081b7d90007b0809c08034e10167288092,
  0x4915f4002e08169a5000198801821a8a8002c9e6cb0001e04681400280867e7700005480380501c400100800bb902d98480080a288402a05f5c7c009a0552900068080008908001f704f521005801e4b0030208000950e1884819e08001af1e5990800408020b1001398802408eb9fd0000608038c83c50003c2174d8004607b3cc0002080040f034e88804e080009d4d6a5c803a087181f0000a8801e0800be10096e4802a08001c90146b8800c0800e7d35e110800c08518950001c8801e081b16700024c8054436efc002c460f9c00100802a8b0072cc803608015bb009930807a0800d0f55febc806a08012cd1b3d98805408109db001aa08068068b7004c059d39002c4040f08003e0800b8905b12c80127f34a8002802c1a80074080279d0091d08010080076d06f6f08018568320000208008293d9f64805408039250382c4804057f81c004a1412e00012,
  0x26e240040e65abe4008e0802063008298800c1000013080004722a6d1009c4fdd78000e6d4294001c0800397025ac48030080033d0087b4801470f8140028080cb530003fc801e08036b9004bf0802a1acd0c00920af3b2d00000880d25a798402a0080277f00841c801e0804ac5002918806687ec5c00109b1dbc001e0504f0002a08009d90d1b14801225f39800147a447000180252400016036294001e080098900e9b880443cf6100010080002f0bb410800c080010f080042501867900140800a81100f90805806a8c00144140cb803325d7dd402e6080013d01ccf8808a0800905013efc807208001994b7dd0801408018a70009b8805408016cf073f40805a0801d63089aac807008001c10724d4802068960c005a0800a7f0045b8803cade4c0001c080991f001428804e30aaf400ba080099b014778801a072ed4002801efb4005c083df370005fc8024,
  0x8d5100024486f48004e0359640048091c44004a080210d02f758827a080059500a044804a35be8000580649b0003e08001e70279048046648b5804d6080124705ad84800c4a4c34002a080667d00b0508046080026907baec8006d073e8003c0800b0302e0e08048080035f78e9d08006521f1c00545ab9c4001401a354001208033a301b3508022086636100006c80500801aab01cd44803c0800aa9a0b44c80ee3ed10800bc47716001380800259310ed0823808002f9008e8081f408125990002a8802abf837c000c2d106400600801fff05be6480720804045006718805461b4a002fe099fe4001208086c30006c0803e07c1240022080034705490080780800139015330802408020a101fa888018392c5800140800185080023b0aa111005e2d0084009808005cf004264801208022ed0012e0803a0800043080008335e4f5000e0379d0004003a2900248,
  0x22fc400fa087ca800269308a400362146100058b05a40011602ccbc000408014b10069248032080099b007978809cc61b7002580818c5b000d4083ba080025700d67c8046154ec0001e0803bf50681fc806008009890017f4801808974170000e4807a0800fd1590120806a08011d701953c80500800949001a2c80f034cf9c009aa0dc880012020d9c003808001f30221d4804602e848001e08006fb010e9c800c333f9c002a7394d000201921f0001862942000ea080683b01c5f481020840f8024408000a709ab008468312e10003e0abdc4002a080090700386080584364d000c601d3ac001e2a3798001429d8c0004c0c3558000807521800301b8de8007808008f58e154880d208029ed01a93c807808001b132396c803017297c0042039cd0002861590000180257d00060,
  0x80080f0027908174087082b000168820a08106eb0057548026059678002a04c21400280801253465ffc803ebb6528006a08014710065f4801408009a905eb8c801801de6400064d43b0001e08000a30bf414802a03fda00024080085f492bc8803c0800089275720807008001e7080050900fb41000c08001b13113b880660802d9d0044dc8024080157f204b1c8020cc283c00a008061870005ac8404217dd400180461140006221e10002a0800fe900244480fa0806efb0009788032032f84008808056d50281c480320802cef001ff0802a0801fe7023b7c847208010b125fa88800608095210008c4800e0800ed5005770803c9474f8004c080e22b005f4080780800067080006b051211001e083083f0002ac801208010a510f29080200819777000290804e08036ad00781c80161c4e08001e0810ae90008dc80c2080103f0b9458806a080abaf000cb4805048b97400e20291300054080015b00b4a880420800b9b01539c8014,
  0xd37b40010080314303099c80082024a4012c0e71ac00e208053e9013da080b408005170800a1f002ce9000c08001f708004bd0081610020081cf690000e0800a0804bdf00642c801e0809da9000630802a080064700b2a4801e08000072f4000801a4c061c001208000ef080013719d9390018023108003a0800095842de480f811d364001e7be2a80004081e2bf00045080380658a00048080014b8551108126036ecc006a080010701a8b0800c08001150800265012979003808085b70072f8801005f2980012080052f18456c807a0221300010080001d080033d110c1101162f72bc02b60804e170025c881ce080075577c01c8008080018503116c8030080548f0101bc80901acd14000608068bd00aa00800c3a41b80030080002b080003b1c5db9002a08005d500b56c815675c56800fa8bacdc002408030d104d094808c090d6c0018080007108003fb03d72d0058083f5cb0002ac8006a22508004808009f7003a98802aaa2c4401aa,
  0x1b890008826c4c000063df374002a07db2000120800061080008904d81500120802b9900193880960814441000d1480fc080413f008a84804a3358a0004c08029e3001ba8806c0801b23001e9083a208015b5015a1481ec080136d003c3c800c14774400060816f37001a1080680807027005120808a080065301142c80a8080024102f534802e3ea1e00056d6112c000c0856dd700010c800608000df080018d0dec71000670031c006c0219c4002a08006d387ba28800609606c300001480f40812fd700165c800ec2b088007808020770f6aa88106080ba250004ec802a08061e1000c78806c081cbdf0014a080c8080059320f990803008001b703cfb0804c080bfcf00022880380e4c28004e0806fb500056c802e2fc4f0004e0805b1f02757c80a20800bc300363085d0b3c79000782b3500003e2143540018080024b0664ac800c021fac001e08010030a2800803c10bb48000c080002f0b12908042,
  0x83e39f0001348006225290007808001cf1207a080fa080122301110c80140804541008c14811842615c000e053d0800360a456c008808046810008c480740800cb3005f8c84b40800713006abc801a020788015c0f4c0001441eb5a8002e08081310137ac800c08370c00120800c6d02d120803c08010af006768804210e5c400120802b3d0006c080a22b9a64006808015490051bc8034083b14900003c802004a57c002e0801949008bc8804a297394015a2165a0000c083a49b000168804e08059f3015ef480069e952000140809809000b48801e05939c00f6080454901d650865401bb9800ae10505c014401cd0c0034c99294003c080095534c7f48002279620003c080139f016858803a081060100012c801e08000c74fc338800c0805ea501bea0801e0800065041d9c808c1d4f7400100802e3f003ec4801a260078002e08001c9022ca48026,
  0x8001bb3a00a8801049240800a2ca36a4000e6e028800360816b3b000274800608020e702ac20800a081fb0b00024c80cecca6f0001c9f9e2800180802c0f001cc8800c64dd30001808002090651008048499170001208406bd0002dc80060749400008c517d0000a080cf55006c24803c080008916782c80b42e04c404b01377e404c2061008001404795000360807169002a2c804e08831800160802ea500363c801a91bbf80016086078100014480aa080154301e5d8800c0a24700010080023301ec3080540effb8002c082c6ed0002508010080006702e290804407eb480034081619f0018008012cd5d4400420806b590024788006080062300a74c80060594c000a466d19801081788f8009a08451250001bc801e4c58e80026080043f0067fc801687de00000802c510001e06d6dc0046080161b0a3f988086,
  0x65038002e08077a700d10480144a5abc000a08011fb096810800e4acfbc001c08b6b2b00003c808a06de18000e080201d04b5a480300a0e4c0040084a9e70000fc80ae0885e47000030801a1079ec00463252f0001e02613c0042163b9000020800ac152e9ac8028080268f012e648008080a7fb0052e4817208051f70008e883de08017b30116ac8320080228700071c8012080006107e2f880f6080560b0191e4804c287e2c0086081fc870009c88004080028d05be90800e05b22c0024080b08700bb54809a440118009c08363d30000608054562398008008000c10800355067049003a0803d8501599c802c48f0f4000a71836800060800f25018dd4802408004a9021294801205502000140a06d8000a080b0ed001a1c801a080e7490060708036445fcc043e080066542da1882e87bd448003c08000ef080019107bc8100f608003b97151d481620800581032d50802e3aea74000e,
  0x80048b00427c8106080587b009be8800c080017f00e8508006293b8c0008081b34700047c80640800e5d006864800c080003d042c0c80c60800329091248801e080004f0412a480360800a7b5859c080244ee748001e0a6c6ad00000c80920800d0104614880100804531000bb88008080147502b3788084080033d00a960801c08005fb0058388078080335f04df8881ee50b9fc0474082f399000074807608b1455000078806601ba5c0026050a50003c0801f67009448806c0807441002de080fa085c209000054800603d3e000240802b6f01f6088026080067f111d24805408046f9006bec8030102e6c0040080c3e9000da480149fedc4005ea41de0000c0802a65032898801e08006fb00f5dc803008005ad00879c8006d448a00012080189b003b6480920800e213fd288803c34726000ac080d01300034884fa0800ad905af048352019e300092080002536a63c804008003ad43167c80083774bc003a080009710eca88020,
  0x9701040234c3222c005cc7a77c00e4080022d00653c80720322c0000a14c4fc001a0800de50025d880340801f9114c850801208310cd00039c80a408043a90005d480e8080009508000bf0d28950326af65680016081d7710000e480a803267c0008d2be6c0042080017b0ab3288010080007f192198808c081b3890015408244223d2803780800d1f0087a880680c2938002408104a1003df08004082f0770007388042080bff300141c802a0800b15812310800804b7c0000a0841d9700005480480805b67000ce480b60817a3b000e30801208a4675000064801c082ecdb00084c806e080028d00d198804cce98e000080804a6b015cd0800a08001cd080085d00900d00aa077338007e080677900145482c80800f07001f2c807a08014e30017088006080a141000994806689ef90000a080094d00d2b480320a45d80090083edd9000188807c08000e30bc10080d402eb0800c008004931d0f9881740801c990c1af0816e,
  0x10000430fe4488014020da0012a35439c00d410000d30ef9fc8016139a88005a08001c900b2a4803e01f9a8002404f240001c2a3f1800020819d59000e9c80160800c956f9498802a080e07100024c801e54ac3800540800d014ae4a080380800bcb001b70803abb3efc000c4f5e4c007403fcdc00120319a8001e9f240400ca080006102ed8883a456c8000006080f2db0004cc805e0800a616030788002084e9d100004c803608a1471000038809a42537c029c0811ca700053c826208000ad01fe788008080266903f08880164d42ac0032080cd3d000e388004b0a690000e7ff84c00960800c416799e8800a08044ab000eac80060837e7700010880a43778c00060080472f006f80808203ff6c001e082952b000240804a080025f1600cc8022080d27f00031880604c3158001e08019fd00768c80020808f6500057880480808fb9000c38806a0807b3b0032c4827c,
  0x2c4f800062e549c000a086a453000048806e01aca400122906c80010021a080086080269f01a5dc800a08020e700a638800608003a10abbc4811c088e7c00841a26fc00760803cdf000a20800808358b100055080a20db73c00a008057d30004d4810408001150363c480828d0e4000e40699d801e297badc02ec080022300945c80140803e0f0199c4801620bb18000206c9dc00461000025da0aa8806c157ce00092086634700002c808e3172200014048d7800540b9890001012d1d0003608003cb007e24806c0802231001ecc802602c42001120805c51002004810413eb8c00301f865c0064080103f00239480060ded80001465ed7800660800fa31fa2ac801c080471703764480020801231103ab0803c081f691000c5880160800977031b0c80f206bf9801ae080068302784c81ee14459001ba0801dc50d5d2c814a,
  0x808105000774810208004430412f8804a01e8b40072a2365000063d7a940024d4542c00c0080065500c1b480760801ad7007ad0802608024f50011148054081dfd10004e4802e068ee0004a08024b5065354803a15b1480044a27b10001603c2940018080025116e74480547ce77400660800095080025701b30100fc776fb8010a44914c00ae05d2a802a60d3e64000a0ebde8002c0327a000640803ebf017748801e077a0c005a097548002c127fd0006011d4900004080009508003df03b2f9001e08001f30094bc80181bf3fc00c8500854035e21ed9000180801cf3003420801a080011b00e2ac80360802011000b8082f208006ad6d368c81520c69f8001c0800377160d40802c039e98003405940000723316a400380350240028081842b0016a480c61197f0007a080e52500113c800408014990266f4806e,
  0x807eb900df94801e0af6e8003008000710850e88030080c3a7000548801601bd8c00e03fd0340010249ce4007208013eb112698808a24b91c008a01f0e0002a08002ab040fbc806608000ad05ee008036190be401b80ad9d4050408bee4900003481060608700056363ecc00582ce7c4005ac18c000002080e1290006a4801c0bc0f4004808016bd007b0c800c080591b00042c803e080e6830001a0803a0803e1d009f3c800c08006bba84fa480081d7e5c001201bda0000c8c0188006436b10001400800e952b7d80809c2201680046080245f02979c804a080111502880880420820bbd0000ec805e08006f7006a0880c6080455300fb04808c08000ad018704801c08002bd005e2c804239b8080414080098959346082cc5b4d88002408001753428808028082a9f70002d0800208045ef00f0bc800a0983e0b000018802408dc24d000030803808962ef000020803a,
  0x8001fd080023300de85002c070f8400240f16fc00be080ff4d0010c880300800083080033b01dc89001a08001af06635c800a08062950119708074199b08004203947c008a0808fd50001f082bc0800eb1004ba884080801b2f1b84d880c63473ac003808001c1016d5c804e11c1b000641378c800020803f910056bc80060b7868001208016f7014c3c8046080100f002da8802a0800b2d449f948054080566b0083dc810208000c70326e880080bd998001c0800a630067808038986d70007208001c9034064807c09325fb00000c8084080109d3e76cc80368becc0000e20ea5c00600805e390126f4803c082ee2f000494802408017ff1173ac80400793d400ea0800337086730803e02723c00d84efb74000c08150df00019c824c021674043c0a425d300000c80560802c39003610802208471b50001bc808008005e700be4c80104cb9e4000c082a575000a8c80780816619000a1480321a86000066,
  0x8000f170f51c80280483b4002a033000000607d96400960800a4900424880c21ea9cc007e08004c7005038820a08304cd0001f4825609b808001a12b50c000a0808dd9000cc080140800445021b08800424ec70000e08037010051c480340803e57005c4c80241dd68400301372440138080057704d2ec819a55d5c001d8080023b9187b0800c0857b290001f8806e08030e503b194801008002391bdbcc802c0780ac001e0570e8000649c834001208671c300018880b802f5380074080b1b9000220800aa0fb0c008610f0c0001e0800bf5092d1480940f67d401740800199009b34838ab2c860020c0802d65003d88810c08140830002d081341104f8002a034e2c00180846e2f000214800a04bbd0003c08005f3052668801420c6900004390498002c03a310004c513b88002c080741b010fc0804e056b6c00b8,
  0x26d75c002ab017e0002446906800de0808995002454801202bd58006808001cf0111b880284b53b8018c5160000354080a4ed008fe8820c391dc00036d1a0ac000404af1c00b00800751003a4c81ce08003df0315b0801e0adf84002808000e909c5f480300806f6500bb2c805a080008303c270805608005b3cd5cf4808a080135d30cbb0800c030488002208016ed000a44809c1b8fc400621e3518004614124c008c091e27100003480d008069a301278c8002080056504e97080340801d21006af8801237926c00bc03af8400a00dd8ec00d408078fb007cb480dc296d54000c0847adf0000e4806e074738003c0541c00196094fd403b0326c6c0012080881b000c508006d4afec002edbf018000808012bf0245a8800a0803925006ce4801e081f2b5000cd88002aec0ac000405b95c005a080031d029d4880f2,
  0x28f24006a0800527039450810a086f0fb00003482ac0800a1308278c800c021304005807a03400060803bd7014d30800801c30000422fd434008809a7ac006c0a30e1b00000c80a2080d1030050108114080f7a500052880300819f6d000fa880720cc35400782c8f8c0044081bd2b00049c8004086c34300005480680800469013a0c80903366c40012080a70f000230800a19599c000e04d1a000460d770c0080080017b09a0f480780803fbf0130dc802e081b39500019880cc08005ad07f4d08098383980021008001b1010120815c2d6bf80226080015103fe1c800ecae5c0008233e09400560726500342080b71d001a24802808007790dd7e4807e3e184000080800be900bbf08054667918001c0c6b10000c081d7a30002e88014080728f000290801c080020b01a4788020080025911f9d8802e30f63c002c08071f5004ba480520803f5f0062408006,
  0x3ae74026231d2e00014cb89d80036a9b2ec014a2f4f0800e2080103f04277480120d041000080877753000140802808000ef07a2b0804e080002b0800125114265001a08009a9001d20804208042e3000c44805401aee4000408e11c00debce71000e6080092304586c80340815a210010ec8012082f04b00007880207d3578003408004eb0047708182080098503212c80c0080195b02e96c826a080622101a8d881f80800fef0bf938802e390e04001812ab3c0054a7daa4004a0f40a0000c08005d520d2d8800a0b9c040006080215f0a0848809608001b1942fb4800e08001e7080038f03602100c4035d1800ae2127840108080017f12795c80e0080316700efb4801610c8c0000e0800305080032b01577d0024080098900207480220291180018080eedf005598802a08108730005c4804e0803607002e98801208099d7003f8481027cf77000d4084c19f00020880040800565332220827e,
  0x1347c0002408007cd040b78805c0811c710001c0800a252324002a080032b02c5c8808c08004cf15fd40803a0801115018d2c80380800de700302c804829aacc00d001fddc0002080006d22a30880300800c5b0150f88054080079d678ca080245a4648034011875800c20800c890030bc80b808cd74d00002480060800f07029328803003871800260e2a540018080420700039480d20a94a801aa0bb24c022e1b521800463fcd14003c0800ac101f23c80140806863000344809c1dec94014a0804bb30071b08022026ff4007e02cc1000120bbfd4002a0802231002a18800e0648140066080036d0095b0805817c6a00006080013d0781ec802687611800061fc27c00e808004fd080079d002d3d013a080001f0d4cc882200801877021c48800c08277f7000d20809008003d7004bc0802c0800bcf010688802a08013ff3142dc802a0804067000d4081180510f000b6,
  0x80684b00027c80301fe9e4007abe030000122d38e40010080ddf5001ca48006088001500009080120800ffb040adc801208008411251d880307c0938001a074ddc00400810a03000114816e080a7fb0003a8805ab7ab84000e089227900006880040800a490d36e080483a65900032535784002e0812eb30000f0802608029c30019f4808408006bb00b02c81020804a8f000fe88064080184d1413f080860803cc701fe9480a6080059502ea588096257ff4002a9cb14800620800e8701364c807e1ea3b801725c56a40360081442500060c80480327e4000e08001cd3ef39880420800089033d9c80ea080106939245080062582bc00660801085002128802e1e6a4400a208002a50c172880080800233009988807c16b09000140805dd300aaf880f62f521c005a039a48009a080a74d008bbc81f479988c0160084a2430000fc809208001af00aca880b20808f150005348042,
  0x803f5f0088c48040080457d00282c80780800101019404802a9057a80006572a9c0096080015b1674c080bc0808fef000238800a08008cb03a164800c08000fb051edc802a080637f0035288012080004f159a1480ae08005d108d708803c1bcb10001a0bfe3c002208079250002e8802c0800be10c7780805e01edbc004208a569b0000c08032080075701b2b4814a0800ec300c8988220080e68f00163880d8318b8805481cb3080012081e22900028c80040dd844001a0a2808000c0806f9d0007d0801608070ab00bc7c80f808da9ed000014800a1b9ea0008a080c64100174c800209076a7000028800a08130ff0014dc8032d234d0005808174a10020a080200f4ba0000a646eb4003c244adc003e8fb048006c27cf4000542c351800720803ec5004aa48016080f75100223880361d9d0c009e0232a0015c0341480480159ad802640800a630651208046,
  0xce379c000803cddc00640802ddf04f4dc805a080179f006228803020a0a800540803379004e9081280846e890004608198080046911a89083ae08000fb05f744803c5b22b40076089cc6d000030803c0726a8000c0800419015360804e01f3a4003608014e7153618805c071e60002843f050000e082d34f0001ac802808007c95ac57c806008004a35b11248054080970d00777c800ed9f22000a60f75cc002c4fab94001e17fb000028afd91000060fd614002408006d902fb748008439d2c00940808785001f2c803e08002d7080047f00d259003407d94000440801faf001e688064280350005c08045f700bbd8800605396c0046081199b0001e081a60805029005ad48258080039700764c84840801f99006f6c802a043698001408004c10361a080a8080774b00101080a2100037700aa3c802a4684180006080a213000d5480360be340000a0801079081d148038,
  0x80028d47c1008038bfd0b00118080022309c36080c01721a00098080035f007e5080760253a4038c080013d257aec80ca08036ad00229880120ffb7c00300807e71008db4800208002f907ba70805a202024002a0bb8b8003c0810da70004d080343984a800ea0800d550343d4807e0800e9b0a2d08807492c75000a00801a7d0595b08026081e63d001684802e2c5ab8001a0a6b1c003a0bdea00060080050300eee0805615c37c00be11d528002c08003e50800611003fa100360800107012014807205a650029466696801fe08002c5041624823808005db015d74803cc8ffdc000e0800b1b011bd8802408001f3018ce0803c08008a50b3c688012021f4c01c8080033d06fc64804caca5bc00360a6f5000240800089024798800208003370b131c800ab752b0002a08003559858848008c016cc011408021590037ac805e0804ac5037ea8807808000a30800251082c99002a,
  0x1b558007ab352dc002a080ef63000260872c08064430095d8805a0eb9c4000401b2340014046184006a0809133002c108054080026b00fcd88014a8fa0000781d9710007e0828dab0000dc801208bebbf000070809a087ed03000054801e08005770028808062038b1c00c6080408700b930800a0804eaf016944801e08030370006608032080044900fe3c80040838a8f00024c803008000c1b4c6848030507b1c0090080c22f007f8c80484358c4015808003ad01238c862809c7a40008082261f000de4802e082c5210006d8803e01a6440004080a5d3005e2c80500802d71030434800a8b8de00018082314700021080320817959001b8c803c0801085106f548018026f740012092900002a08071fb000914801c0770c4001208039a100075080d20979ff500000c80e608b925500002081300809751006a8080060800527020844800e01fa38001227cc5c005e08247d30003d8803c,
  0x8000610253b480120bddf0000a0ebecc004808003f12002ec80e40801df9003a44816a0226f001a208020e300c7d48056080015d02308085b202dd1c00467768b000080841b21000280803605027c001c0806e1500027c80620800407061918800a5b665c00200803119003f7c80240b990d900000480160800aab00b4f0800803a7c0002a636064005408006cd52865c8006080bf5d002008800c0f7520004c49c278004a0804d65007f54800a080006d080013d0899a10008461770006408000ef454ea8801e0801b05005064800e0800d3f3dcab0804c080038b2ba9588158097868022c059f1001620800a1f01a1b4800e0801d950537b0802e9d3cd4001409ef8c00c408000e901d2a4801e126d08002ac0447c0014027674000c0854d9300004c803608002f90c5998800c08002410800503019e110004080beb7002898805405eb60000e68b0f40052acbf60009c,
  0x8004c7002f348024080044f0040ec80aa080af6d007918804608091bb00198c811a0801f5101cc088146032e1c001008002dd18564c801203c2880012061b8400124ee100002a080048b304b84802a0805c6f001fc880aa08003c70d6304804c0820bc7000114803c080011b04286480980825bcd00071c8004024c240096102270005a03af7400cccf794400500a2ba4002a080006b0992f080720477c400120efea80796081001b00093c801a0804e19011af8804608065ff01bb34805a029ce80002058894003a13a7900014080491902447880525d28ec003004df9400500725240012080032901c6c0800a08391bd0002c480fe08051490003108010080243d0121508020136550001c080013d080062f019999000608006f10038ac801a0803b9b000a28804e0803acd04eac4801042cd74003c080334106f27c80380800233400e3480d21e25d000040814a950001f8801a,
  0x806c5900043c809098c3ec00480800c25090c9480360244a800f0085464f000098801608041e7005ab4805a020c88000e0ec24c00a608000fb0d9440802c026008001c080048b003210800c03730800626d4d34006a08000df0727808126080025f06d44c8140c65c5c00162a4c380026080025101f60480307a371c00fc080065b00f4f48430080046900eebc80060800269026ef8805a08012af0d41fc805401f524000e080082316fa0080060e6b3c001c08068e10124748014083b0d5000094802e02ef38029006c5180018080a29b000ab880040821125000ea08008dac5f0005a08023d500571c80520880b4b000048808a023c94008008094e700095c807e0806b1101c01882880800a852f231881d4028cd0004804b6a0000a0850d8b000174804e080010f997f5080500803eb900ee7080520800805133674805608001f30c358080ea08001eb08002230209b5014a084d09f0001788052,
  0x41a804006e79b0680004031da000300ab540001e09f984000208007511e3e00800603874400ba08016e50bee80802408039ef000cf8800c288860000c080b4b5000a48812608001eb0288ec802a0800b650063888052080534100c2dc804e080120d04dc8880180802fab00139880080abb397000008803435cb80004208001b737592480021b9778001c06a2c0011610bb1400fc09cef2300001481842fc064003236d55000de0800bb9016e2c829e08062e90127c8803c01af400020080123102e880802e08032350010bc8038025a54005e1dbc380002a6dd1c00660803ab700efc8804e080025707ca9c8096176920000a09aca4006c08020fb00ab3c8014b91a4c0088082b021000ccc80c608000c5d7049080783f0e40010a080064d03173c80640800a49001d1c829a089b48b000090800803df6000488b1b10006408f3e802a2,
  0x507fc000e8ed03800247ea7f00024099c680022080048178a3bc80140832bb70000748016080012506c1b08014529c48000a1455b4002a080c09b0056a0808008001190267a0808a080041b11a974802e0802851005c70803208036b9000964803608aa92d00002080400832ecd000060816e080123100933c82e408f2c40006ce5070065a4eb894000c084916300009480302a47d400281e936c001e3fabd80012360fe4000e068728000c08045ef00a4e0807c080096b00b538801a1e998c001c080247f03dfec807a0603f80058b169180084080d4c5004cb0800802b6c0001cb9d048002a0f093c001e0803d43014088802a080011900ca2c809608040670023b88074b4cad0001815b860004601f4ac00c60808c4700073880d808045f503f6188084c45090046e033abc03bc080122b00cecc8018125e9c0004,
  0x8026f500114c83720807c730002d0801408002f900c698800410000677913408032170eac006c13e4b400060810f790003688064080099b74e8f0800e1751cc008804427402d2080095510afe080c6036a3400040820efd00066c8008080743900530c80c0080078b0048f48010080191b0097d480721c1ce8001e8a1ecc004e080055102ec20806605a1bc001e080040f0408188024044fd0006803bcc000060803a5b000d9c8010aa895c005608001a304b8488028556068001408000f11de93080d6080581500050480fe6edba803b808006110056b8800208028db002354847209cdb000320451b4001c0802b7b0032c4802008052b10010cc800c0914f4300001c8012034738001e578e9c00407b0864008a08000c5080023303b7d9006e0800d8b2361a4802401cbf400222ed16000560d948c002a080016f290fe08016080035925aed4800805233c0058,
  0x80349100c81c8024080146b00e94c802c501074010c08002f902bdf480e001de1c000641b6d001d80f69c000200800779002e0080240801619006ec8808a080a8c1000e84819e08007ed008198842020d928000418f3600006080276b00315c800c0800a6389b7dc8018c5de6400120446580008082750f0000c880a808010bb0010e880163e4324001e08000671dc9a08096081195f0023dc809001e93c017008022850011ec8048476aec0036019d68004231545400e422e2bc02b81941ec0004080094f9623ac801408020ff02f3ec83b80dc584004e02ff4000260800b1b25141c801c08001f70dcd94808408000490596dc800e0801087002e88802201b054005c0800a9f026f848028080153d00cb3480187024a4000e949280000a5119140014087a045000044808812bf9400e408022e103846c8008d9db54003001a8940154,
  0x80ce7b00046c807c080003d080020926b9ed003208046c9022ed080a6104c34004e080e37d00040880c66eba0401580a0174018a08000e508000fb01273900e00a677bd000008824a3acf5c005a08019a9001530800c080a1110017e880140499d00018080139f007ba080060416cc001e16cb2800de062cec039a0800e172321888030080028d098a48800c081b133000150802602b604003a0f11d0000e080039702096c805802d71400260801145002be8800caeb08000ca9acbcc004e0805dad003ab080420c21e4025a080096b0b5e2882b608000a30569ac801e080031d00e4f0805008017e1016390801e08098b10016dc803c9d936c008a0802737000aa8800a0801f91089844801e08019b5006ee8801234deec008c02123c0016989df000027913740054140d14006008001c900d0f4803608a355f00006880d608002c503a38c809e0834c1b0005f08070080183b004ef0801e,
  0x6b100c002a01ec78001e080c0b300426c8026080bd8f0074e080720800e270829fc805e08001eb080051101d341000c08001f30e521882fc0811fff00013082980844815000300801a570cf4007630aaa00020ac8fe000ba07f01c0016405c000042083329b000054800250624800040806343000450802654082c008a0800089272db0800c6bb2b8003c0198800046340b9c00441842dc005408061cd00086c80040808675000f5480c0080007f080008b0b14a5000c085875d000204802a08020e301fa7080380ecea0015469d188010403d09000e808128050029a0827e07d294014208008590025e0817c08042970356a8808e29889c00c20808b09006628809a08020ed01cefc806e4de768001c0812b6b002580805c080743f00a0e8800601afd40046080016f080017b19c9510048081e865000d2080b601c60400061ab5c8003c08016bd00ab5080242b1698001e,
  0x8076c30008d8801608000b3c80244c018240cb4006c08005813e61e4801a0801e250032608060080135d001be08004080fe8f000198803611703c0008a982740004080092b25f9d48012080137b04e5d08042080210d08bd64802c1a9c3c000c080314b057d548064080077920a66c800608000490bbe188014028dc00048035d500070317f70001e0813e0d001d94805051b78c002e0801b6b0362b8807a87e83c0724080a53b00d0d4801221d09801ce455fc4000e03de800022080229106bab4807408016eb06220480180c08ec004003f834000c203214002c0802329032be480340823c2d00030c800204f3b8001e080017f015364804223bcd800dc08a1663000030807a51a52c003a080510b013578803208002a105baec801689929800300800773008118804a2aa9fc003a01dd30002a08006df008c4c8062080015d0468e881ce08025e100397c81c0,
  0x3c5b0034e329fa4001238a250001008004b10532b08002080453100085c8076084ef0b0000608018232230000c08045af001b78800602871c003c08004c700675c803c0801529003714802624cf50000c0805c89002fa8803a080134f00584480ea20235000501026500070058e9001dc0800a63002ff8819e080397d001c1c800a0805cdd008088815008001bb019848801e080087101bc2480c868d83c00280c914400300800edb229cbc823a0ae408013204cf7400141b5dbc009008015650597c480062c64a0006039332000122dce14001008193bd00015c80600814f210015cc802a0800d8b001d58801a082040d000394808e08016e10480a88018365928004a4ae45c000602b468002402882000dc080efad00034881e804aff8056e0906e4009006f474006208001d3d9406880760874269000024802008001bb0da6ec8012,
  0x80028d45380080ca9e45f40048080228509da04801808002e704c50c80aa08027af0046b8831045178800243cf57000a2080014b1c875c80320c8168001c0800c110410d0800c080daf5000708803c08001a5080025902148100783d5090000808009e3009c808018088b1000420802d49004fdc801608038d50079e0800c01f78800240372c0004208096a1000dec82180813ecb00051482500800b1100e4b4801a080325d000748800c080011b08003c7040061001e4e5ffc00a80f4444002e1c11d80044080010d0662f080100802c3500a4d0802a080125f1922c48018081063900075c803c08000e9080030101d305002609bc7800486a7b18003003afd8000c08019ab0079c080280288f0000e0803d7300187c803408ba4c002c08002cf01d3cc813e0806f2f0024388472c25e8400264a2f58002a0800101015dc4803a0f2e20009c9e2f38001e0337bc0044080099b00e59480ba,
  0x8157c700036c81aa98c7c002d6080006108001392bde1501ec8d6f8401c4bc01dc0036b9c7980022080098900e58c802009a46b500001c807c0802fb300062480240801d8900156c80d2090a200006080e02d002364803e080020b07d8a8801e08021130013ac800c085682100002c801808005cb00293c80820804919001ad0803e0800c113a67cc8048c80c84001208005e7024220805403ac58003a0809d15002fac802a080c4f100039080360889cb100009c865608011810e94f8802846da48005c829610002805d3c0005a084234d0002ac812c041c64000808092e700402480403f7854010406644c00120801d7100b488801208050530028dc8030080040915f3dc801010000710546e48036080025f007fc88002080673f0017848022080033dc0ff60805008007c3307c00804e080112701c33480a2c64e200348cebaf0013c08082d5015a688008080023b080032b0353f900220bbc2c003208513cd0001608030,
  0x2c26f8004a080526d003424807e096a780004080742d004a40806c592d58003e0bf293b00000480220894a4b000018801408006850845008042080b795001f84802808003df01b7d480300e7954002404c5e40042035d00000ebeabc4000c08178cd0000dc801c32ae0400ec02b31c020e08174290010e0804e14a54c003e21252803ac080007108003fb03435100b60805219002bc4802408006df3a6cb480222cc6e80074558850004c08051b9001e48817c080085f450ac0801e0838c77000094808a0807af50005308088301f200068102a1000120805d0b01264c804608c820002a0800d0100ee448006024d8000ba1cbb4c010a080403f02a5f880a0080204d000f78803c080014b0b6940804a64bf8c004008001d300b814803602c04000080223d0009001d09000226648e400020800dbd7e2908808a01c52c00520800065031a10813e,
  0xb573400508691740016123948001e05c84400260812c49000c8080646e8cc80044c55c300052047ff40030080025f00b93480423ea04801b6085b0a5000264812e0800c31006ca08004c15c48002cbce880004e01d09c03a60803c350006a880ec080001f098bc081680802285001c708012b8286c00220877def000138801293579c002c08350e700011c803c039aac00042a5694002a08019c723fc58801e26fdcc001e9a86c0000e06b69c0028273bc401e80803607002a14811808000df03d68c808c4dc1740046080150b001410805601c204001e0803cf700a448800608008ef0bf9d480220a1538007816f9c8001a081474100029c8028083d57d00015c80ea080af4f0006f08006bcf88c0042080008303a3e0863e08020c3000d9482bc08181f9001a1c800eb3ce70000c0800b150bf7288006080004908000fb131015000a,
  0x80e2ff003da480c6081efc1000600819e0825e410006fc803e0294f80022080044f42618c802a080085f00609080260801979001b148028082e3c0024c4c4ac004ada82680066208334003408005c900b4e4805c08029e3006ac4804208066eb014f7880dc026430017012ec50006a083ae4002604a870002a057cf400b8081806700009c822a08003b303231884de08009e300360c800e08027b9015760805807cfb0002c08199630015e8802e08025730007bc80080800f59224dbc801608ef80001e4b0dd400083b816c00284b38c40036040bd8000201ceac002808004fd009f6c800e0800e8f023c68800a080fe2f00519c80683e9a8c00640bc3340026080067f0bce30803c210c28010615db0c00c8083226d0007c485160800883c1e1f08064932f58000e21fa240040080247901ad6c800208047b100038880ee2d1cbc015c,
  0xb2868001608001fd0122ac802408056390048b48020145654005808000c702841c803805ba9c00b208002ab03468080e4080044f0878e8800c0812a000020813d050006ac80180800f1703160c8042080254b0008a8802423cda001b0080db2500194080460802717020cf480120800f67031650800c0800a1f010b18803e0804a4100098c800a08012df057318809608001c90fab9c81c8080103f36e21482c66c01600052157e5400e67a3bd001f60800e8f0026f4805002845400300810523004c3480c402f0c4008c46cb74000c99bbb4003a09624f900001880367edc8c005610420000b4080315d00473880160815edd00030c802c05467400823fcbd00050080079d080085d002a710058081af530000c080624976a401860805fc50009b08016080c86b0005c480246c084c007e08005e7028380801e1701540068250cb4024a0f8b2000dab934f400d0,
  0x62b70000601f2f40012080098f04d2008082082930900042c804e080023b080024100c4e1003607e0b40006a9a71800540b19c0002c080006b2e2898800a0a09a4001a0802089008ce0812a0803f0d0004a48006a8c9c00050089cad3000020803c622f880018021118004289d7cc003409207c00140800fd12b765480960802c2f0a0708801e080052779e3ac8064089167300003c8008086168d0000bc8016080c6910007f880c2084d70d00004c802208001f709345081dc08012290035088040082ad9f0003188092080235900527c8012080259f0a6d3080123a50d40076b67ea0003e0802f6f0009ec807c0b13fc001401da34007e08003291bb5e881e40800a810246c083c820cd1000a805bd6000400846f3300006080185f63d0002a08005290800943003535000c0800647b5743c8006318bb8000e079474001c08003e503933c80d47eda2c006a09f06d30000188098,
  0xc806b0001e0d112c000a080055700cba080600832f2f0002a0803c127e78007808006a3bb87388074190bb0006c098ed8007808642f100023881240804ee90017408270080055d4d4f6082580806bdb000210807405d488004cc362700086080a1a5008b0480540804f19003d94805a0803d9100f448800408a55d50000c080aa021014002e0803923027db0800e0497d4004e08006170089088016080026b09e79c81640976dc01441a0a1c002e08002b30b3a00809805b310002820000057ef780808a0aabbc0006080034713e9608080041660003a08000f100fce4803e4318d0002403af28003c080fd9f0037d0804c0800bfb012d088018966b2800140261400052213e6400200808af100029c806a08003ad01ea3880b4187da0000ea20154002408484190003dc807e08094630022c083a208010e701e344848c080008302195c80220800b230039608038,
  0x8d471100001c800a08185f500013880183fb50800420343ec003ca62e7c00180800c9163ebd480120314e80098260a68000a07b1bc0014aef00400160800751655d7080140ad30800580800ce30b72b88002080019100faac820e0800de502686881b0b922a8015608351e500036c801e03b8b0007e08015bb036114803e0e8088000c080030108ae208042080ef950001cc8004080014b080033b00cfcd00c20c9470005a401354004205d1580094083401f000090807e08000a302a294811a08051a7000f00820a053e1400560fbec000160801ad70014dc80bc4a8ce4000c080b8c100026c802a080f529003f50804801daa001da080581500fd9c80cc1e4094024c61fc24000408011152bf8fc80126ab5700008db3f8000f0080686300bc208048080050300b390801608263b10003b480720800025072c0080200733c000040547f80044,
  0x800925590f88802a01bdd400380806427005b4c8036c436e8015010946803840802b4b014470819242d4fc000c057de40066081eeef00012880820800b65002034803c08002233e8a1c8006021de0007a83c1ac004808000e908001191e730d00880800713047f04800263e918005a07159c008e0800f2900187880328b3c1c00220785100006080049d00957c805a887cd000066f3894001e0849c2b00043880300468780024080166f001aa080c60801c3301785c80f008028df003984804e08a411d0000788002080280d004c24806a0801229097d4080240803707040ae880505a9058006447f370003812c6e0009008000170a1800811402ae6802d00800595070af880a2080128f090e44801664e52800061af784000208004d52b7f0880108632c8005408016f700a8308116057cec00de260cd8003008001fd080028705dcc9018608057010104b48300,
  0x2abd08010208048a1007bbc80be84aab8003008000290a4cb8808c0f2710007808001670161c0805202a5ac007a256eb8005808002a1015fa8803c081b2a700048080a207eec4001201dd4800aa2e837c021008240f700035c813e68dfc8005207b00c000208011d107bb8081e00801a0300a34080100800f59019b60806e0817a7d000d9c800c386b84001808003e500589c801008001330bb92c806218f238004602d4a400060824daf0003008006080015d0f2d3c81c2081a2810000f081e0080878f004a10801202085c0110080045d2bdd4c80ee0800139079b90803e04b8fc002a08006d3d19cc0800a0838c270000fc8012080aa35000ca8813e085fe1300005481320383e800720800b2d03bdcc800c08809ef00003c800805509c00b404cae4001e692368007c10560000b008055510007a080060807b710062b480420801a6b00299080121491bc0052,
  0x807c190005ac8050080eb0900202c802e096186700001880140803a870014e08076080df090006b480060805d4f0013c880020801ca3004b1480360d15a8002e082acc70001a4802c080894d001d448004080019902c37c800c3b676c001e08156770005288116080c6cd0081a480160559b0003c08254d7000078804e87b454003c029e5c01081836b4033ecf29c803580374e8000e72369400100800095849f8480240800ab5016f2c8036080127d2eb5e880aa058ab4001e0800aab1ef3b88108035e1800ac2aefa0008a08049b50401048008080139d00b89c802a0827ae1000368800608070e5006574803608005cb021010800c0f9c08003667961c00424d8408002208230950000e480980802be700251c803c2ed2f40058070bcc004213ab68005408002ab007b6080420800c9d003ce4800608026dd008070803295bd5c0034067c5c00a8083e70d00003c8266,
  0x801ddb0158e8802a02ecd4000c7b4b3c002403180c000e0800139031d78803408159c1001110809608000c701671c8050080590300c35c83a80842aa500017c801c2382cc000e080b3e100482080940805d950008e88062080135d08c3cc80526847500018080002fb944e0803614ff1c00060256f8000808029210013b8802a13957c00723fe7a000ca0803551002454813808d5667000024801a0840e01000038800a0801b4700084c803203b1d00022084e9bf00009c805a0d3b48002423943002720806e33001ffc801c08118db0043a48012080037102c790800e08001af023f2c80b82b8c540098081dd130007e48016080ba2500013880262d2a94003a084370500004880240800251059dc080120502a4000208006a307b7a8800a08009251c8804803808002c50bd4fc80360800e2100821880240f62200490080014b0438c0805c08192b30002f8823a5e0b1400c008212290003148088,
  0x8099950027fc815608008ad00721880e405dd800044967e68000c022960001e080048106835c80240371240046d2a3b0005c080697100e49880580375d800063e07fc004a08013d5027ef880840800277080d40800c0434c80280086688012803b5a800360800e09011f54804c08001c904e8c482d2104ff000221423bc008c11fc8c02441095e4002c18a5f4008e0801933010248809808000296f5bb8800c035ff0002208c25c004212f8e8005ad71744002408000350c669c80020801aad00186880160817d730028bc80243cadac0002616030001c027a3800e6080e9330007e481f806607400a00396cc0008ae0d6402f4080115f0022548040080035b0255b480080805cd7019dfc802808073bd007314803e080e053001958802a080458f00034c8022081185100051080d455f43801b00801b2f005c788010,
  0x800059080031d04e7a1010609c95400120fa9b000180807b17002e8080080800d8700a57080240800151a5ffb8802a0800bb79e4b84805a08290230000a0800c08013270c60888016027f3c0012080078d009e2880120800727005424802a08000df9e8d40800c0801ad700b778804e0ba9840024080026900bbec80180800371054b7c80661c61e80036490b6c00720800713003d9881400751180094080044900519081c208000df08002590b47bd02280ac44c02e201dbc800203381f8002408deb0009c08000e5080026508dd19002e080292302e284801408164fb0018ec80b841cd540104080be79000af4800422020c003c080759d011a84801e086fa3f0000c08020032f0000181b7870006008000953d4230815c1311080394080316d032310812c2706d8002c0800cfb0239808024215c98000408006a1060690803c080215f0015a88068080004f08004b104bab9004604abd4002008003470055cc8094,
  0x8002950093188012081c30d00060c806c0801ec513ac7c813a4f5248040e080326f0045ac80821a2428004e0800f171eeed4801477a95c00c608018710881c88028583e48003618edfc00600844bc30000548002082c0a70000c8801825d728004608016e10225cc8044080026908004fd0079ad008853ba7c0042081be5d0000c0801857e7f0008c0802f45007f488010264528001e08000f10800101031d4d001e0804f75000ea080ea468864001a0800cb909a4c8804e0763b4002e2e6e600054911f28000821464800dc080035b873930805408020b900c438811c01ae900570085bcab00005080cc08149e10009e881fe08051a7005c2480184da21400182981a40070131acc002408006fd40f9d48012080050b00f810800c080040715a2488002080036d009f5c805203baf0001408063ef00b1e8801c08012df020070805008003a9009d10801c080570b0009d8804a06a21c0042,
  0x8098a700124480522c01f0015c269838010e0801fa5093e1c81ee08573790002e0812008000f1021f208040ab7920007e197b5c00321000025392ec08076080305b0067ec808c080808d00092c8034023eec02120801c4b00253080180802e2d083000801808005ab002bf0802a0803c890009c4803c080152900175c807014cff400120aaa00001808028c101d250800608092cb011274802c13b76400240800301015cd4802a0801a11001010829e0809da500123c82c608006c502f8a88190080026b015c7880c00809feb0028f8808c172ab0000444d3a800740800949cf03e08042057f1c000408017ff0517bc800e238f88001e057b6c00060843f07000130806a05867400200816b1f0001ac8030095a74000c02fb5400645713ec006e08006a10a0ac0800c3c4af8002e6131f4006c0ece7400f60801e49081978808c04d2f002b8080086900a2808004,
  0x8003d110fe6480040800b1b074cc4804e027810006e0803acd00227c803a0800083035e8081080921735000030802604681c0028080040702f9648002082a8290001d080060402f400ac7b13d400d43824540088083dce70004ec803618a0c801466a525c013808d46c300007480700800d030cb07c803cba28d4004208472150004b0803e36bfec00a0085f78900018c80f60802173004008800c02175001d609ef5c003a041850003813b5200040075f600002617f9c000c08121d9001a5c812a7895100044934f88000a100003d627534804a037d00006c46a078008e7af754021e0d6df000ee059bbc02d80800cfb02d17c801846a58400220806c9b0007508006045c8400140800089132cec80720802dc70019e8803c5173c0004092c7c00030080001713e660809608011c5037d348030080064d00372c8050,
  0xe3cdc004a080b66f0044a881d20804969005b448096457b4802844e15400012c057c4001203bd3800169fd13400440802629081b5c808e08008dd7ad5288018052f9800ae08000ad22a94c801808004d502f0048050080cd3f0003f4802a0af0480030bd267802b00803bad04f03880660800e3b038d0c80200801d630bc60c806c29a4cc017e0800cc73c1c6880fe08bcdb900005c800a080187f000d08801a0297a40012080107900547080060861e0700002c804c08187af000e6480a841a774000c080017b0405e48096080cf8900013880920800dbd00206c80ca08005151f260080e6034e3400dc08883a300006c8020080160f003de48130203d9c001a0802807002c988024080085f03f7a080ae0b8270b00000485bc8c9dfc003808009f5078214802e080055d005c4080245766d800900800b290bf44880080720b800580340f80026080fdf3000cd4807808003fb2f09e48174,
  0x81be4005ac2b490004e041074001608663290000a8803808006d3023348801e080332b01b88c8004080042d13d7fc802408760990001a480540800ae506a5fc80380800773014794801208000c13dfa50804808026ad01bbc080ac0812763003798804e0801ddb001fa480360499e00132080030502e734846e080bf5d0007e080aa08139d5000ff482b602e7a0000e2d5c9c003c080ed790001dc805a080b2fd00015880285f416800080804de1004df880c6198ac4002227b328007a082824f0000bc800a08003d70058e080080803379008090800a026ed4000c5645c40068080a4ef0008ec800a080017fcb0dc080a40fea080012d777240036afc588004c0801b8300375080540800ffd02185880320800f6719123c801c0803fcd00078c806608409c300024081dc08001e700ad9880304387b80310084760f0001c8808002c0d8005a080037103afac800c0a12cc003a08389c5000258804e,
  0x8005bf16a530801208236c30003a480280da424002c08009d900310c80121b7880005a08009430589948018080f50300308c81cc0805125000324800e0dadc800a208002d704c07c8028993c84006cdc2564001e080002b08007b5055a41002a080074b009f24808c08060f50024a4803c080015b04fc54802808010af02ed4c81ac0acd5c00ca080070902e4a0806e080233302443c80307ff714004608ab2db00001880360802cb70038948150080031d0048b4807e08011d701e9f080b401e3780026069344003008004cd0c3a3c801e0800443055a008054080024b0088788046055e0c04100441bc00e29bd7c8001e08006ad00675c800e03e0b00018080560f01a8a0801e01ad5c0024066c7c002215feb8006e030d24002e08000c1038460801a11669c0016080016f04c800804408001cd0e0f3880b808000df028728804a15ff5c003c26ca44001008051e303210c826c,
  0x81ad3b000a8080260822b47000f6481603598d4043402c5ac0066080963b0008c0805a08004d54112d480b2080e2f30006a88024080b0bf000660807e93597c005a0800779002c1080ea065214018c08006fb0800853002725004e080020b01f2a880200807c1901772880180299d800123b855c000c080111507fd2c8180ccd54c00a00800a136b50a4801408001a500e4c4803601efe800120dc9c40028a82244000e664d08003c08032c9078c2082d00896ef5000080810e06880c006cc9aef4011e08004c7013ad0802a070a94000c0800a3d0077348042cd5ea00002060f7c00120aa5e61000008801e08164050005d4801608008a50a8930815c3318d8008401fb3000b6080013d00fa4c8046712698000c05c700010e0517ec01e80802225003a6c82ec08451c0026297b5000460805bf1000534801808002b305a7a4804208001a50515108020,
  0x5878c001e080556700b888808405f6800010261d20002c0aed40d000008806c12e350000c081ab55000088802e67bad4034a08002f901371881125a140401461000029bd4ef88180ac2fb8029e080118300483c80620af7780006080bc41001bf48016cb19c0002a051864000822789c0016080033d006210805c0800065040298807c02f700004a081b49d0008ec80c60db1a0003a080120d00bd3c80189f9dd400563624b000520813c7f000474800c02244c00a808018132757cc802a081381f00015080920802fe700162480cc030794029209b73000e00800047036ef0804208000f108001c901df750004081f295000ad4807e59a1c8019208016b50009cc805c0810c4b000164800a742218000624b6340032080224b004fd8810608986650000cc803cb4192c0002a420600010080125f467d00808008001616d2a0080065d704c003a,
  0x8002d739f9688012080162509d7a480045cf49c006608033d3044910803601a6ac002a08000e3809fd08048043d40001408032a7003b6881fc1a4d2003d88ec17002fc080f3d7005158800c3d4e60001e08001b7ba2c3c8004080d4810001bc80360801ac9053c108020080051b7f567080d008069010198f0802408000e30785b880302f6ad80012d2470400440843c5d000034800608017e903c2b0809a08016eb0dc2b4807a135f380016082bced000a2c80260800f4d0430d08066080e90f0007fc802804440c000208002cf12daf081a8080007f058aa08086063694006008068d7012fdc808255887002a2080531d036a94846c02447400303be044003c1037dc003c088ad2b00005480021000600010026e80002c080106918564880220800c830039848024084d8310002648018130a04003c0bf91c00201ff504006408005930242ac800e03c8f00006,
  0x800f4701d22c81100b468c000a14659801e208005db08e29481d408002f90111a483ea0826e7300017880f66e959c002208003590b0448808a08001e709c09c800c081f8fd0000fc802c3e4b2c000461a34c00428eed98003608001df007c5c80500801fff004f0481000806c55017904802a08003a109ad58807a7d7e8c0030080753b007ae4803c08b71a900001480040292ec002c80c4bc000403684c001284d3200026707494001005a84c0036080f455000288801e0ebb84009c0803145062db480240800107099e9480c00801d3f00528c8062080195b03a6d881366a66d40426080c04700255082b42693a800040800595007c20800601ca1c002c080c031001ebc8060092710f000034801e0828fcf000e0080dc29b608004208043bd000384801408000df19274c8030084ef5b00004c8054080112d0052ac8024081668500016480607e634c001e2c49700024,
  0x81a7850000a88084080a28b0065d0821008000fb013f50806e019e34004c01a5ec0032080240b03992881321ea19c01c80d609c001804a2840058080084100b934803e08005f3012998800408000c108d5a08018081c9f900009080202b9430002e1ded0400c80800e8708a7b480160801ba7035f888042089358300005480024015f0008a0805f4007e1150c000e20800827001dc4833c081d25d000a5c81260ea798004e0372e4005c327fc400761c7028005c3c874000420806e8101a88480fa08001fd080028d008299018c0330f000380800e17573640801619707c0060c75954010e19db98001a6f892400360ab1d800180801d1b008518804e2cea0c0028025314001e08007c98325c080aa0301c400640800de506903c80080800943247a74800c41e04c00040800c6d0073d4805057adfc00960800be10b1ce8802e,
  0x8021e900c68c800a080b52d0001f8804408001918693e08022033c9c002c08f6e9f00002c806610001b1013ee8801e08005770245cc801601fd700024080092b68fa18807a093404700001480045af0cc00ec2178340340081309f00084c80020801b37001c308054080875b003da88006176da4003a0bd8880002080044f0667ac801e451498007e080510d0022c48070084437500008480148cbbd400ac08044ad0014ac803603450000ba08001f7027dec80120c24d803ae080095900204c809ea2c4d0000604adec000c1a78a400940800bc30282fc80540758c401e2085c48014801dce8010a08018f5001804807e0330c8010c0800281012c6080320d1bfc005246d7a8002408045f50004b0803c08001610800175047389003c01d2e0001408003e51d5cb880042802f0001a080010108004c70102ad003664bd7000122b9b8c00c60909200034,
  0x815265000204800c514e3c006c08040db000c9c800808010c90010f4800a546e88001e081d8390000b4800c0803367006924801e08001c100f88880440801cc9001400801603cb1c0096080025f025db8805a080321d0217bc8030080129700380480ae0fd6c802a6bdd9bc008008000bf02c3e4809408a7fbf00002482d20803cc70136a08234080b4c10002188126086ed01000074809c0e686400120800f5300349080064f42f4000c08004a9092414801c668274001e0800d79002268803608000d3080014b04035d002a0801d4104507880186b80680072bdb5a4001e776628005a08035a1005f04802620091800340800fa103030080480802033032490809e0802063006b0c801608029a70011e8800865d1b800be080044fbee00c80c049b33c03200d00c400360fc0b0005a02ecc4001062358c0030080040701238480f60801a5103267080d8080103d001c8083600c384000c2,
  0x85e1750001a880c00800e4b00237880280800101080016f02b459014403834000180895bf3000030809c0445f800d20633cc0036306f78001a0c6ed81000004801e0806ae100e248801e08ca2c009a08b93800180538f8000608005d5080099b002935002a4a071800803f9998000a080007f08000e9044f7d00740c14ba1000004800a08010fd021978801808a594d000018807208000bf52347c8012080033d4838708066067c440014380884008408000df6b491c8042080266900785080343c199800260800d791327fc81902fca240194080055d1d6a1c827698f7c801da080e4b5000254802e08561e30001f88018080024b00a1e88006080fb1b002214804e08b14002c60800259012e5c80960800d2b684da8801c6524d0003682ca34001a055e10000c02178800161f18d4005608164c3000140801808fc4f10000108028080004f1a06408012020f7c00449958cc0034,
  0x801fd3148c88804c93e8b00020080095f002770800608b9c5100009480480c658401300800a6310db5c816e0345a801d038fa0800e252ff440008308404002a42fc70002a08011fb020eb480120800b232474f880340c537000327547cc000c023be40036022d9802320800b0313fac481262830c8000e085c6bf00007c8016080069d05a0f08008024c800006080344502d28480402a0174003201f39000cc4825a800060ba7940010aa6dcc001a080099b72e9f880480800a97021748804808011830c2ae880400808a8500154882ee0803a31003aa481e20802777055d98805a0801c73183e548004080031d0298bc800808006f772003480460807bf1001500803e08ce8a500002c8094059e2c0002080233500e8e880040802501004c50803e093b29500001481a2080025f009630815e314a94001036f60c00ba0803c010111c080aa3fdcac026a,
  0x15d75c0018085f44100002c8004661ac4002a08025730005e880060e8044001208001a3009d98806607f0bc01bc157d3401d0080340f000d6c855c08002ab00b9dc80320358b800661f2b54000a08068690028f88020020488003007fe280016093564002c02630c00160801619002b9880e408228ef0000c080780805029005430803608061b5003654801a10e130000608a1f8d00007c80220888189000120800205df5c000c2e558400942dc42c00cc0801d690789b480120800d8d0037e08204089ae9b0000d882a031bca800ea0800511002e7482220e9e80009004bc6000fe0bdb6c004c398db4002c088364004801a7d40036080a42700636880220811317000b4c8084234f9c00140800805002954800a91a91000200822e91000110804e08014bd0076fc80120811269000a10808815ab6000560808b090083a48036,
  0x30d38005608067270072ac803606b24000662928dc008a0813363000ca080640800e71132438802608000b50a0384800a08005a70064c8800c5761e0006e080011b01369480fc08007c9002b1c865408006ad2ce63c804602d198005a61cb6c000808085e10002d480940800115be55dc803008006c5014124804a1910c8001cb3cb80007a8946a40024080b629009bcc8004044bbc001208003ad0223f8803008000592f1cd880fc080085113a4c080500800b8d003ca0803a0801537001764805a080935500bc88801408096c10006b08036080015b1d8dcc80883a2ccc0024080033b004c8c80ea9089580188080d76b00011880a00801ae30c550883ce04b2240036c0eb60003c08469a9000178806a02bc44010a1574800004081635b001ed880740802fa500221081200802bcd0043f0802241c94c0002084dd670001e88060022088002808e0080086080b23f000fbc803c,
  0x80520900a8e8860c0800a8107b4c08036081600f0009dc806a08005db00900080d468bd480028080008b1e7878801e08015d700954c801e0800b57007530800c080040f4e92b880300802ba50062e880080800427044cf880220805afb0019bc8024082bae90000fc802a0a85e8001e0800cf70012fc801244827800420840969000084807e0800071080017b0235c900d208010fd00cef480081aae2c0006078a48000a5b3f4400141aee7c00be019d1000300801df500aa70803001d79000680812f310002c080100893a0005c0804261000868823208418c700024c8006080050300421880bc08000890c938080e8080aced00663081f808002230309c083480511b000080800c0b058360801008062d5004200804a2bf50400ba0801dd7000c288004080002508001010f6571001404b0e8004202d6ec0090080654006a080bf870050108014080560b0004e8806a13050c00ba06d56000500871400034,
  0x1d3f6804b608002b33aac2c80047fa8bc00a8022b3c0258130d9400029624d0001e01d3ec008e08121eb000a38809008001bb059b688024019bf000080800241246ac080106b7360001e19467c000208003fb00a460801c420588005408007095ac180803e89aba40004080501d03374480ec08302290009d4808250976000720801c73001a1c801808009a9011fc481160802fe700226080a00802b330005a0800e09070ad00004c805406d24401c2af083802d6085656900005c825c4455cc001808013690e6934800c02a78c00301ef414002608000df01360081980a8b30007e0807a9f0158e4803a080026b03f5a08032096e6a100001c804c1fd1fc0018080109d13443c804e05f4d800200801b6b03d6d8800c0925c00010080009d08000e94dfb2100620802f5700ac7c804c0804c0f001b9c80240801039031bb480365bdaf000aa0ed1040132,
  0x8548690000bc803a088930b000060801a3fedd4006608015cd026020805a080020b04d0bc80460800b51364f208014905948000cb8c4e000a84fc13000160816fff000b1c806221796000482a6ef000a0080052f0260d0800c0814651001bd880560d046c001208039eb04824883040800cb31870e08036080280d0039fc86a80800fd307c92c800c082566700021c802a0802225108e888012019f140054087428d0000fc800605d660000e5daa3c004208014d518e480801e074824001cda27ac000608000a7080064703ae01001e0800d0f5102f4801e083b1d10000a880142c41a0001811ac500028081a4b30002a0800608051df01eeac8024080c7d5001f2c80180266640014080383303bef4802e0d7028003e044c8400100800e7d0fee448038080efdb000284803608004d5005620801e824b1c002a279250003c18e7c80036080088312673c802e619d1001c4,
  0x8005b300f8c4806008007453f22ec801e0801d75035aa880b6056d7400b409b2e400d62cc028008008004b1039f88817a08000a73eecfc808a08003771dfdb0809c082367100015883a622262400905e6cd400241fa2ec0006809b08003c08002690a4be0805a08023030146ac801208003970095588008052558006408001fd85e9908098051f800076080042d088fa48002080023b006d708096021c3400880587ac005caf9aec026a080cfb500125880ac080011507b930803e28cccc001c0804f3f0112ec80020b46f8000644368c00040800b57005cdc808c0802c090096d4803008104cb0047cc809a08071c300037881ca01fda4002e084a0b30004088024080006b08001d306fe41007e0800d13346764811c080102b001a7480880813ee5002c4c81880800ffb2a8ddc81240806db700177c83b02ca764002208003710775808084080e25b0019f88012080ca3900027c800cd1385c0014,
  0xd5a4080036187804003613afc0001608010030066e4803208005271c1ab0805e08199a50008f48068080306701c3dc87320804be90006408004080028108003fd007c0900301220b80038772948003c08000594dfd70800a0801fe100a434802401f9a4001a080564b001360824c08005cf27ee8880900de8d8002e024b4c000e02f7d0004c083ea5b0002e8800e081738700020c8046080085f068850801236e124000c1094f400420813cdf00027080540801b73000c18802408254170006c0802c04bfb800160800b6507b06c805052dabc01006f500400840800b890025a484e210ca90006408016af0010c88014080096b07f6a0800c1531e80040080022d010938800e08000e91a61a4806c0800d1f0019dc804e0e9878000408018df0079b08024080019901762880b01421380022087b5e900006c80b0270c34001c080115910f08c806c0688440066080259f076248805a,
  0x971c840046025e60001806087000900529b0006204381406842c9b64000a085c41100009082b40808c7b011be8802805cf580062081ccdb000ebc809008004d504f8748016024768000e01f03c00100821a0900018c80500801d210b878c8004759b34000c08006bb2261f4800e0803f3b0004d0801e080294705942c802e028fc800084454c800280800065034e48801a59555c0004080013308003ad02451d002a08004cf0258788012080074f002c0480067d21b800422bf584002a080206500198080201456c0005a595dd401cc102c9c019a4756c0001003b2e0007858abb00026080059901ee5c83d0080189d0a764c813202dd2000cc4802e8001e05d8940012953da8003880a488001635604c008a0500b8007204ee0400323f8ed0000c5059e8004eb8dd440012,
  0x8001a3080076100c0fd029a6c8928001408121f7000d70801e08000b3017e6c80160d6b180078080049d889308802055e6f800300ea518001208000a308004ff01c78d001e080123700f6b8802a43788400f00800a1304201c80dc081ef830000fc8212088c1800120800ceb0f8d7c804012cc0c009c0800b1b004ac4802010dc6c001c0800053080015b0fa44d00320800175014690803408014e302c208803e08040a9003194804e025e700016db75e40056080d3430003e880cc05f2c000180803bff0152f08016080000da060a4803c0298ec022e08a150037208005030086c4847608057ef0004c0801e0817abf001f94804608007550042d880380219c800227353540002080009d080058104f6c1000a080efc300020480129ea2e80008080015b12ea08800c0800595b2bbe08024b5032800360801cf90015ec80160800469aaf100803809d850000c08067850028b8800608032ad0030f4800a0220f80056,
  0x800be901058c807601e2a00056080089b004814808409e6cf500001481fc08047ed04adcc81bc02313c0030080af090097a48020027c34002a080103d002948801e080b705001de48042080008302b688801c08134ff001e3080ae087d74005a08012af02f10080142b4b18000a080050bc237cc801e08021a1004368801a9c96440036080024b0092a88094080023918984080b689415400ba01b220018a7c335c048e04ed10009602d214002e0881007000108801802d0a8000203767c004622495800120812d51000c9c801868901c0014080571f001ed480700bab64026041974c0010081198d0000fc8020080023b080049d00afb50016086457f000240805608000d306e02c800408164a7000b64809608000590298208042080def10004a480201aa2fc0072461938004e0805a0100031c801208000c506d0888018732368001e0801dd70faffc81e43c1b84018c,
  0xb47a7c000e028790000608ddcc005a080ebfd00383080f602105c001ea18538001e080189d24dc7c83460818017001260815e06dd54002e080036d00dd88801e035c1c0006c725400084071c880008bccac80082080022301aa54815804c9e4003a080169f014880801a02bfdc001008006a30159e483920a07b810000088052080016f2e4a3c81402968b400c608008330096b880060800abd0025dc802e08007e100861080208780f0007e08a38e300001c802e025e4800561ce4f40288022e1c0022080356f000468802a08017230028d4807e0803347005c5880201c86e80028080160901378880060b40fc004ac869d8003cc29ce00096081ef170000c48232781e30013401d8e8006a080170907464c80d808041bf01ca4c801a0801475000af080b203711c0014ba983c0078088ba9f0000948016084dd4900007880fe,
  0x994c18003c556e200012080c17b001acc80480802fd109bca4804e1a9b9000702a96900012080139d1a76248044080f0c500079c8004026fdc00600541a4001e0813b250015c08020080035f041c80800a080007f080008902a95500322717f800ea08071fb00189480300803cf1007204810e504e380078080439304782882a602b35400a20804937000598807008009857064b8803c0801511013860803c080ef93000978808c080c98f0029f080a0080139100279080ea027bac029a08012712615e88014080010700dea0800408101bf0003d880140802da906e1b0809a0800edb00264c80620455d8005408005650508908004073188003608004d500399c800608071150010508068081dae9000bc08010039660004272768c004a04b688000c080ba250037f080340800ffb158568807408205bd0002e0820808015830016b081d008001679f3f1080c40800b150481f8805a08db43d000024801a057400000a,
  0xb6ecbc001e080eaad0046b08056080070900ea148024080e01d00119c8036080b04b0011b08196080d1590001148024a2de24000c0800a31002484801e080d3eb0004c880200800ef91a3dc8804e09683c0006080c635006380805e0801d53008c048038080092f361b448096036848005408007eb01a48080a20cdba5f0000048010080071309faec835401b57c013e9537d800305a7338000e0829e7500065c801e50f54000ee08065a5000ec4806e080058f0b24f8804808025e10c2a5881c20815f6b0000ec804e080b93b001018805408003e502153080120801051028d1480101b543c00960811a4d00174080240380880026080020b22bb4480880800c7300408c807e0845f13000120801e08001cf02ebcc807e0800061080062f033e29003c08001c9080025f094891001401aa68007208009ad0019c4807c89fc3400504beda4038e0abff00126065ab40132080003d080015b43b00102be08063d900558c80a40801837002c548012,
  0x82baab000264803c080008b043734801221fdf8003e03bcbc001208006d9448408804204256c004845220c01560802e2500d76881980834fc30000c880220805c050052d4805454d8fc00060800d8b00b640c0360800a6707df4c80180803a87001f74805608012c10c40a8802a0801ad5004574826408029c3004324817208008dd03ccd88020080055115f4e8804609823f500000c801819610400420800be1002e38821608002ef004c7480740842e570000f4801e1a61c8005408005770030808090bf2ae0003a04e534006896f964001c08008a500b634801a08016ed0070f0805208050fb007e5480e608023a700d34080d00806f1f002be0812e08016f70077ec81422361c00020122680000436af0800322e27040082080028d115bf080ea0804fb7014f04805008010390012f48064080378d02e524801e3eb9c8007a3df12c002417a8cc0202081288004a0800dd50022dc807c,
  0x83365f00017480123358500078075f0000847f44a800240800d0304d0d0801e5ab43c0032083c52100023081d4787a4800280fcfd8000c197d00000c080b23f003a6880b418b88003aa08024bb001f0482b20801565002c388004080a5cb00204080440803c530058a880486ddc18005e1776e4002a08009fd017e08800c0802acd000a80801208175e500099c800e1c81c001200af600007e0884f770000ec80040c1b54000c080af4f0008dc80500f5a440012038620000a08004253f81cc80120344b800c003c8280030080099b0043088018220ae8001e08001cd08006f7008395005608065a1000b90808e08000ad0290dc8140081948f001e7c8174080fe2f0002b480042aa50c0048080a43b000b04804e0801f97044f58800e3feedc000a081b0e5000588806c0800b2d01f590801e7d463c021c0800611002f1c822408002e7ab4234806418d8540024,
  0x43c8c01025f8e48003213495c004e54521800a2080511100f65c804e080062300d318800c6367900012d173c400460556e000020805fd500164c8006b6a2f000180800371004ae0809408008057278d880260806703000724805421d024002a08071d1000470803c0352b800420800c07675aac80a86ff85c000a0804d9b0041d0800c1e9588000c080006d08000c1053a61000820c8d000480804bcb000680806a0e3d5400680803b9f00136c80ca3217f80122b21e1c0118080a8d7000984807e080008311fb98807a223fcc026408073c900257c809024e3bc023a0fc7b801aa080260f0d9f84801c08004b108005d5004a1d000c15a44c00300800101417a7480120800527002ee08018096cf0001a2edbb40004080014b020a84805008df64004c08002e31160ac800c0f04bc0026026138000c0800151603440801208721d90000dc8004,
  0x141f54000e083003700015880642509b000240800bb703f9a8801e080b609004344806608004a91175a0804e0397ec018825f69400a80238ac006430645c000e55ab00003a105d14000c08001b703561c8050061964004c080042700e6dc8018c57ffc007e08000674bd2f080980802db5013d20802e04388400182c77bc007802a894022e08008c353365882840800aabcd5e00806a0bdc5401740232ec00ce9e54d8006408001b700a0e08032080e005000ebc80c41fc8e400804c689400840808f9f00d394801839229c009a08023c901a3588044080045d077600803c025c8800d0080074f00c048807ab86924003c0800373004aec802808001f3d25ba48020080025166aa2480160808c89000240802618b6ec000a08031c7025b60808a04ea5c01f8081cb40018094c44700000c8024669f9c030c080109100342c81e0,
  0x8035c3005f28805a080094f001af481920324f0000c9b3dd800120806e7b00171c800842ebcc003604bb98001231691c000a080013d1d6040801408083a7008de88082081bf8b0004a4806208018370432b08054433978002408231d700046080180d64900040081b3b30000908270080fb3f001470832a53cf7c021c080683b001d04807a08027c1001570803c595a980006418d2c006c123b3c0016080015d5c24e8805a080183b01197c802608010a504d018800c0801951020ad0800c16ad98002a081b67d00165480400800b110d179c800e0801eef12fce8802ad5b66c00288e3a34000e3a5ec8008408001371fc8e0802a215e64001608cced5000060801896d710002c0800acf0304b880b211dec400c8236cfc01080800295365084826a087cdcf000080806008046250040c082e80b7df000240a04c2b0000088010080112d32194880780803121006f788042,
  0x3f6460002a081e4250000dc806605144000520800ef9091434804a163508002a322c4c004803461c0060052fc4001008038c5011b14800e84a028019c081150000e0802d070017e4830608149c5000f8880040800617003e40851e79450c0016082fb0100013880547a0c7000140a433800165e635c009001a94c000e0800f252258208006cb6f44004005a234004808cdeb900003c800c074e74003208169f1001c58801edb5a04006a080013d678a98806e0801297000fac80043cb5d40008095220100001480e8080039706ea0c8024129dec002a08001cd080041b01a839000c02880000481b91b00032081c13500081480120800eef004198803008000670330688040177468013a13c96c076e08000fb010e288022815fdc003c163d940054084605100006c801803ba3c002008018b3003b848018100013d084a9c8016,
  0x83c93500027c80906e0b5c0020082bc21000104815c080300101795481323bf9b00042080004f078f14804608007b500a50080782a21f000080800329021400808e0800a570b48ac800c08013df01578c800222667800b8019d58000c0813ae3000b40802a080c31300159c8024025f2c014468c60400440800f0d0acbd480469fb6b804740439e0007808005db008430804a8a176c001808002a5076c04805e080067f0903908026068b3c003c080335f003d5480540800d01003644800aa90b90005003ca900082034884000e21df1000400804243000b10828858d9a000f27b65b40042140f98001e080b4490060c48028154b2400202f86f4001657168000200d9dc0004676ea14001a167d80003a080078b0093b480021cc988007803e3c800720804b0703496c801e03da980090274fb8003c,
  0x1044e400980805245001bbc80300816723000a5480060800755002150803c1a7b48000a4e41f40092255f80018a01f71c00600f34bc01e8080134901b10482d6579fb00306071434007c34839c002008008bd133534801c086aed90000e480081d4e6c00820801f0f00db6080180389d000360800859326b2c804a080045d00d190802808012730055e0800c0800251076c98800e04999c002e080a03f0035d0801a0314fc00160829543000270800c0800a6f001f38808c08023d5023b0080b8080ca01001cb080060800cb97c2a4480600810e4d0003fc80481056b40014362114029e08728b10001b080a8080017525a580831a0967fc01c2ab945800180abca6300000880066f245c004608000894ec900806c1ada08008a0803bc301011c80120801d3900c630801808000e3363840803c6a4778001a0826e3d0003948010ae5544005673fd98005e,
  0x808a41011904805403162c004208024a103bcb8811a03e67c027209fd400654027ed8000c0800053080006b4b1401002a03ab2c0052081c2650002e8803808000bf09b0788004114c9000440800aab0019b8809402e0e0001e1bb7b40002080018500e66080940800067080006d0336a9000803c2d8000a080003b08000c54623fd000c0808f150002948036111510003808126490006e080160800eb10099248026ce1ff8003c08011ab04a65080540803c7103a148803a0211a4003e919e0800c616811c0010080503f02b59c80542a186c001a08693970000708802081143500243c81920800047036948801e0808af100198c800c081f7cb0000cc800c066114003608006d3bdfed08002048a1c002a08002bd01557880124795b4001e080015b0b7cc88012084eab500003480166964c8001e0801b47001b6c80267f3f400042080144d148c548010080020b00a5b48012cd1f880096,
  0x29060008808006b91b7a10820a080001708002810e5f2d006c080015144901c80e00fdb5c00220801ad70011a0800e0806539000c2c8016080501d000df8806c753d8000b00804c7303dca0801608000c13964bc80080807e29000464802408052ff006f348024080017f080018500b1bd003602892800240803e8702e5e0805208f58c000c0800175050ebc800e08046030049d8801e16960c0010081979b000714807805594400f00a8f6e100000c80261376f0072c0800445009bf880346188700002080b50d00532c803aac05a8002659722400042e19ac003e1321e8007c0800b47012030802408005510046f8802c080146b0f3a9080662000005c9043cc0f008074e1001c34800a080064762c91080180804855002c408056080006b033b6c801e080ad3f001a1880b2080154132883c801a080033d0800529005541000408057ef000b28802c0918aa7000020801c0801ec50a38188026369c7400040910d49000024808a08001c1008340801e,
  0x83cc3b000090803c02fb38007a383524003a81633000320b224c000c080199701bc7480a8080a27900998c8022080802101062080020baa423000004805a4201b8000a0800755017274801204ff5001400994dc7000010804e01fe8c0066080050b00daf8801207c9fc0040080071f3f85bc8068020144002809328b9000024803c08077b90006b480b00800cc747d35c80300810363000634802a03788802b29ad97405380803d1f0010a480cc08003b302b134803c080097107794c8062052e10001209db03300001480160806e9f0004808014080fe4d000148802806f348000c0800af1238b90801a05182400480800bdd0022ac803c13440400302da21c001602f658004e747ad400b40801b050f06cc80140806c73001504802a07cb880064044460003008027b3048a8080aa029374004e08001d301e650825e52012c03d80802ba900055c8042,
  0x531d4008208008c3066fd880a408076c30143b0801e08030df000764801c0812ed10003fc809e080103945ee60800c0800233080041b00cc8900ac0826819000d5080801a6e900076080269f03356480200812eed00010480360802363000ea8802e04a4840032671998003c1257a0002a4b7b8c002a07af18004603b12400247ad8ac026a080017f01629084640801b910018e88016035844004e0800fa71e6a8080426635ac001e080002f1f53c080f60a75aeb00000c8126080006d0946688092089794001e0809a25002528801801acf8002a034e04001808a391300004c8054080434f007acc80107158b4003617fc40000e080009d32f894803008013ed00bf2c805e080028d0408d880300b64a800260815a1f000dac800c31c27c0058080061f06f66c800c23a8c4013467217c0036259768005a9a1684023808036b9000e64837202ece00108,
  0x1979c01b00816b1700035c83460817b0f001dd0800c02b458003eb95a74001c08076f1000294802a0803e4101b2d0803c080405d00046881b80c3c880208344a48005c04e1c0003a1d268c0030080152b015cfc806c4174ec001a024ce0000649dc8400e408019fd00178c804608000a3169200807e73d9ac00180ea93c0104081190b00158c800c08045d9000c1c80900800851016e74800a0800c9d00678080a85a18f0037a080045d17033c802a08001eb08007ed0082e901e619486c010808004ff454a548064073ca400420800013080001f18a741000e1376ec010e08061550014d8809cac6cf0005e080d745000c24803007ed2c00320803805000cb0804c080ef710007688014080c72d00049080520819c93001b6c804808008710eebcc803801c88c001e08001f305f59080a00cd0b0002a06113400de44b86004ce081ff6f0000e480c0080268101d2d48194,
  0x800d810be530801e080fc9b003dec8096080026933fdf8800c2d59100054ba316800ba08001c93391a482be08006f1019c68857806f028003c08001fdac7e9080168dfe34008a0800bc30143d0802a0801b6b0049a4801a07bcc800120809e2d00118c80063329d8003a08e08c000201e920001e054ba4002e0800727028848808a0802b550037bc807ac16c40009009b279700002081ae080090548f72c804a0807c490003508022081203700062480627af1e800040f7920001a08018070139ac80127558e8001e6c4c6c009a30dde8017408051f5015ab08030081092b000750836e08008e942a3c48030080786d00709c80425216f0003a080181301a22c80604b357c00ec081152d00354480766975480084a5a950002c4c3e68004c0806661000ae080180dc4d00002086d207000064802a101ca800d0081762f001e78802608165950003048078,
  0x801a93004de484a80805189018234806e0800119022b80808a14cecc0070080100f001d94800203b738006008026810e337880180d86b8000a046c2c00aa08c170002408001c908002dd00b1f9000407a16000c80800aed079fd08036080ad5f0016f48010081a6ef0002dc804e0805f5d0029588002080032900e804800a0808df50033f0803808003cb00ef60802a0800d1306ff14808403472c0036089ae83000068800c08002f900c9408034105558003208031ed001ba4800c08012df0015dc800408093dd00302480140800eb71861fc8136079140002c585218001001cb780812183fdc00060f23c80052080352d03d9ec8026081fe850002f8801c0800925012f90802a72efac000210f048007e080980b00028480a015f384001a28e3e80028021dc80038080015b7eda3880342ffb80000867b3d00054bc96d8002808017cb00e4a8804208007eb09117c8012,
  0x80c2ff00644083280800dab0ca53080720afa7c003608169e7000f608150aff980009e57b71c002a0804e1d000890809a25079400741400cc004695ed5801760807f3d014a448090da253401560801fa5004ed080640802c4100103880260801e1306f83c800a1592e800088d7318001c0805071003ba0801a642374007e080bb0900113080460800d0f00e13c803608005b3017aa8822e080033b005d5480ba0800a8b0342a8818208003cb0138a4800485698c00c808099f10003748016a59f6002d21c4dec02a40802a13024ffc802a0d926000020801a210019ac8012080b1e5000208806608005b3097fe4804e0814f810002308012080016f080081501012d0108513bfc00581f87a400446a766c000c08106d9000d848046080003d0f7f808012080565f0324b4801408032ed004c1c8064a6f1f4004208046cf031068809008002870d3848801e13d69402e8080050918a7648008,
  0x85f1050000b48020033fec00b411ed4400c608003ad011c38814a01c46c04ba08006170457e080620ec624001008000b50a491c805a080074b0021d8802c08027950016f0809c08008411a57688004042d50007a02236c003008018d102438c8004080006708002e3025aad002481f8c4002a080014b0412088048019818005008000a308001f701a75900162ca3b4010e02cf40001e1cbc0c006008002c50d45bc81ee08013371ab178813c0848a3d0000f0805c082bb9b00090880a01fdce800840801079021c90824804742000ca50e07401b8042b6c00d0c6b4cc0020041974000c080085f06d6cc801208012bf009c4080280800e6b002df080720808a6d0002dc8050082d8d500046c804e7a8c90000a080371b00354c80d402453c00d02b9fd4009c080021d0372248006a53870003008084050015f0800808001af188e40804602b9bc001408001a535e9f48066,
  0xaa6c0c00040e3d0c001e080051707365080920800fef01668480ae0800c31004ff0801022e1b0002a0801d95004cd480200801afb0898cc800469d59c001e03c228006008000c702f0b88050ac3dd8001e3c8f54005812420c0044080074500687480220800871004a4080d808000a310b5d0801208018eb026a9c8140081761d00127c811e0802db5047250859401d5f8003808055f300362880422cbabc007e098698001e4db62400340800c0703d4c48026a262c800340806dc30015c080620803d330463fc801ca38b7c00420bed4000600801db7003480803c583338000e1b74bc00240dfafc00160801933000918803008005991b3f78805c0ced2000a80860fe900005080360410cc004608326b7000198815c04d6a000206518e000120800295045ebc804c08024a101995c802008268c900006480940801df9000ccc8050479f9c0160,
  0x36ae00032177074005aa815580024080180700a040824008003b30053c080a00800a3d02b9808018072990007201fa34012e025850042c0854167000038802808000c707f3f880ba08013d529ca24803c566b74000e77f5a0002a84065c00760847017000060801e08867cb0000fc800c80d48c00128f6f58001e49b2940006080b10500a860809c0810cff000258800c0800191014b508006038064002c08017c9008834801e080406d00b4d0806c080059500e998829e080a3790001a48020080017f00a11480640803dc1000c3c80060811c03004ae8802409ff00004208009f5b0a2ac802a080026b2fef0880021181d40078080062305b774807c08085db001344818077222405241ebdf4000a090120002a0447b40062080011b0226a88024020c800022033b64001a8c09a80004080204709ed008020bac5c000306868600066,
  0x54a540028080297500498c800c59376c00245baff400d408011590018bc812a08001b70255a882fc080556702b6d080304badf0001028bb1000cc080f44b0002b882062d800c0298048dec005a02833800240816d7b0010e080441aff480054175730000a08a872500006c8014030f4c001008ea34000c080033d0a31c480080801a4d10d24c802e04d9d0005015c0500078080074501d14081e0080949f00fb808112080862f000234807a08000ef8bf858805808262610001388002080629b025bac8034c9515401c2234eb8022244f45401b20802a0100056080160810ab7000bac80323f5fb0000408003a90120d8807408001fd1236e0801003318000800800b652bbf80806a0803f3b000624806e1bc77000240800d2d0058e880c69b1fdc00040ac155900000c80f208000d3037430801c080043f5b51988048067e1800440802ba30040c08010,
  0xea9dc000408054b30028bc8078080bb970053c480360807859000e40800208000b310a96c80101076c4000e080bf6b000380809c0834721000488804883fb48004c08024790022e0804808325a90002d080720800115100344833e102af001180800fd917a90082120d1edc000a08004c70a123880300801ebb002268803e037d9c000a5885580024080e00500069080142df988001608008a5099bf480840804dc9012cfc803008007c393ba6c801e08005a72e3398800206f5fc0004388af4006e31841000cc62fcf8010c0800dd5447f00806e08022bd057274828208000899e91a0812004e02001c629ae1c0012083d84f000150800262b96c0060085028b00008c80282ae8ec002a1df65800d4062d20007e08007bb4b1964808a994f100016080001f080029308d1bd00a208010f3081720800c0800d03005e08804e08d0e3100006c800c0800a9f007b2480560802fcf042b08802a,
  0x85033f00006c800611eb000032089af4001e08020ff00602080f60803e6305b39c8064d2d8cc0054080356500087c801a080014bb675b0800a081669f00012c801e0ccd80002c03ee78005e0c57fc01e20800049087668822e08000b323bdfc8052088c4c1000078803c47de70009605e4340002046700003c080234502c43880dc09c6f0001ac8c86c00241346a4005e080830b013788804209516c001408003b3485ad4804c201cb4005008007b5004b14800c9aaf2c0028080650b0063cc80020d37c8007ec0f88c0108080021dc206ec816e0800709108560810608008410029ac804844c40c002608009a3001dc88058080545f0242e8801e080438b00b1e4817c2eb27403d80808a23008e24800aca575000061f7034006878653c001c03b6c40026080007f045dd08036080625f0055cc80b808003b903855c80020800d3f09d2b08036,
  0x8003fb007d40805608015910013cc8006265318005801d9b8001808002cf01789881b017e21800060806241000a148020043034001c080f4db0001a4816212ba00001a092486b00001480660806571007900802a0829011000e14800425169400b02bb62c00100230dc005a08060370004b08032ca948c0040080692f0055a4809e4ebff001b0080277f0ba430818c5bf3d8004e1d2814011a5c3ca800340305a0007851ef70012229425c00a8bd2e6402c408039830634cc8016086b833000078801824bb680006080013d0100a48068041254006a0800133080020902e159005a05d87c0048a9de1400ba08069e5000510804802f1c0018e0353d40004062bbc003c1413cc003801e32c00180802ea505f20480a608005ab03a5d880f20be49c017a26fda0003408001cd01c1888198178878001e,
  0x8044f901e48c8024085d253000054803025c53c015c08000f100fb7c80c008001af00b81480485e992c01ee0831a5700006880c00801e8f004ad8800c08000c560aeb0804c291c1800680803607000bd8829224831c01d6124aa800540800ae5046c10805aaa504c001c0800e270127ec8038817d2c002408011a50d2cd4800a4225f8007e08240bf000294800e1b69a000542bf7480042ca2e14004c08001bb049c1480bc6b0cbc00a20d0ca0000ad3a25c003c080bfad00459c8048090105f000024815608002f94539d8824201ec74001e022258004c080079f0cb7c080740803dc10080d8801c08011d10f0ae08014019bf80024100000d3b5910805a0801d41014e6c80060805a170068f0802207edd40018080010f016c8c840298bd88003e080164f000ab48090080055d00c8ec800a585768003808001c907e6f880348da29000746293f80064,
  0x84a3410001348072678898002a7ab01c005e467ad80074b06390002408027e30393c88168080014b1b88e880280ed0a800540d17000008080015b015350804e08001bb3ca58c8016065d7800300802ff901dda88018d53528009e01b5cc0016080085f2d60f08018cd9800007207a85c0014080286700173c808a01f36001180377d00066049e2400a85ded3c00e401f7f400b0080029300fbb4819076a61c006260111800ee08006530107ac80c80800161080031300b02d03180801253019db4801001c194000c0644c4004a1d1560003a02bd4c002a39c7f800120800593aa8a7c800808003710f8624804808003a100574c80786e854401980ef59c01241001e2f004c8c8134080062315935c800408075bb00efdc808034ab24009407209c013a0eab60003c02288800940b32800006,
  0x8003df06bccc8004080485501f1c480120802ea50408a880b4080040f0069f0804abb238c001c12e514003008042610003fc801408b851d000014809408a90f3000024802a04ede0009ec03cac000c08005d502f56c800a4223b8004808004250e21888012080005908000835be56500482a9ec4007a08034e104034080ba06bcec00b80a737c100000c80d85542a4026c0802db30a3cb480041048a40014021fbc001c08164ed0004a48006713b20002a0800b65048e048002a2db98003015a568007608058bd001224810808010850061a4806039738c00020800409008318803c0801381002cb0800408005db005a1880260859ea5000094802e53904000c008000470800281103741010208319af00036c841c030d7c000cac48dc00302d0a3c00480de58c0066b2d6900004083c1e10001f88068080486d0003f8806c0800305080035900b901000c0804b0b00065880660963740018,
  0x80df3700110481b22cc7b0000a0800b5d00270c80d233820800180805633018be8808c0809917001430803c08003df2e7998800c057f200054083b2850002188046c39cb4017c080ac400043d9a7c001a080438b010b98803408002e7014cd0802a20f28c001202e518007a08539950001b4801e040ca8001e083ef4009434e7d4000206124000be4f7b74015c3f6894026a080020b09a93880ea092904015c080007111bee480140800bf501bb5c800409af2c700000c800808030fb00121c800602d4a000480800977007fd0808e084f3570000fc805002c60c003a0800e171e5fa080320801f0d000c4480ee0800d8b032520829008002e3009dc080360b838400360800269092d9880428e622c0006058a7800403d82280006080425500165c80b008017e109cb4480f0098cd0300001480460800107015180806808001a302a47080300e83d003c6,
  0x806a4b0100cc800a080409100c378801203513c002c080ac1b004d8480820e7b88000c0800a9904afa0802c02c2e8000408002c5011dc08020080032b2259808072302d7c0084080016108001a5010bbd003450c9640038027964013008000fb028a34801e0800cfb06fde0803c080274d001f98800c0346b0000e0800097080038b01e46d000401f434001403397c007e249928028605667c019a0f605800ee02fa54029c08ce2b500001480ee0803c2901fae88086088331d00003480d0064bcc0032289e98002297bb04006203c200001039bee000200800283011120801c0913105000018802c08116e7001cf080600804627000670802e17895c001208020b10239d0802608006df190474801c8490fc007e23e770006e080038f9c1a5c80be080d8ad00010880b03cf48800d663fef40036080700f000d80801a02e6c40258080233300da248244,
  0x806251000a0080cc0c6628001e064e4400460802a2f0103e080060807a15000a1480123d9a10002c865a7800820801273001d64802608004690800493006dd9002a08024a107bd64803003eabc018abd5a00007408006bb02a0088154080026b022dd0800c0801ff30b33e8800209726400220800f31080eb08006081a70100017480aa0800083d47590805e080028300d55483060800185029b6881500800683019cc8816e08006a1023acc802c08697c300002c801608000b50800463034879000e18f87400221724b80068080e593000158801c0800445146b80806c0800eed002358802408000e31a03a08050031640006c01be4800e40802acd02de6080120800b2d2b4f7480a0080080f024e0480a2028cf8001408060e90063b0800a0803a130051cc806e080a8a9000460802a08145f30000c4803c03c64c006c01b724025808709f100010481800a4f6c00881f68b4028e09b6a00054082c2930004f880b6,
  0x800db704812080540530b8007e08010f100549c80684e6bd40040080091d15030c8024080010d01956c8074080019111d42482c40bd46400060801087003b68804002b338002a080457f0042cc804454ce84003c367c2401f8080a1ad0034c4800a085e969000270809e08058b5012ebc819e08010791556d880540530b0000a0d39a4000605199000084032800034139488003808000c70751e8814a080076103cdfc81da080ac15008e6080281e33300054b532d800663b0484000c1aa7a4002423025c00182f4c9c001201b19800180800b15002b08807208001eb2564f4801a01baa0000a1edf14002409145e900003c803c085877500003c803c3b289c002a0800e876786008038793af003f60946ac01a208004ff011ee08008d79f300054080195b002df880461ac3ac001e08001b7008b2080120806ca900030c815e,
  0x1d17d000186905c0000a08021f500090c8050080003b04a534806074b4a400162d07200006093ce4004814c9f400720801feb0012608060041460000c045ac801f40365200124412ea80050080097703984881ae080cdbb0008f481220805a2f026a38802e080282100387c802608005e708ee10805208001390308f480da79e658021c09930db000020800c160e68002208057a900894c8038080127d00c3148058033a8c001e378dc8009c0277b000140b2478004c08319090000f0833804fa0000100803f0b022ce08050242840003a1fbd5c001801f164024208009ef032848802201a604006801d69c000c080e3510055b480580801ad503a194801a0801d41000c88800641fa6400f008024af001414805e0809733000ae08152038854001012b67c00320800371018c988154082ed27000090810a9b2984020e,
  0x801c450150688022081042100249c802c08004690039ec8006080264b02d580807208008f9017e2480f008006f7004dfc80104c7f04001e0804061049da0801408092d7006d4880220802b69004adc80180800eed1829f480023390400010181aa000a403d6e800a60800065080035f02e20d03b4080478300072c811401bd2c00260802659002f508006080fa7b000254801008019b5003ec4801208b7a0001e0800e4b0f87cc80b60802615000cc880540c677000220800167040df48042b17398013884dcf800c21cae54001208006fb0231d08006080b8670016b480484c63b400360defb8003617bf7c006a08a31570000d88024019aa000d40800cc70289e883fa0801a870ccb64806208006410029c082da0291cc002a036df800140426d0002a01e1c400480a430c003c08005993451b4801208011c3031d90808e0802d9d0037bc806c84348c002a08090af002a1880ec,
  0x310824007e4bdad00024085eb0d000228800e08012cd02f5fc8022587958003c046890001a1f7c9c005208000ad0a0de880360a1a0c00180812f0500087c82660a2dd0008409665800c6081003f00064480240800e9b05338c816c50a1d4043a0bb2c8001004945800140cc4c0004e9dbb84003609dca0b00000880240876b0004208019db044b54800a2791c80012080c6b3000ad4807408a247300007c802a0809d55000208801c0800517011f408006080022d011ab4804e01f57800420cfce400d80800d5543a31c804208012b50023a0802614551c02e00805213011cf4808635c54800100821ab70002e8801ec2e1340006466860001412fe080094b0565000180ba2a000260802033000f8c8046080071f0062e8821e04dc8c0288080016702ed7480dc08101f900012c805c0919ac000a080067922c4588008,
  0x8434dd0001a880489042080148030ca800ce07bbb4000cd13404000c083942b0003c48084c0d234000a08005f300a95083c83c9400002e0801a3500a05c8036080025906ccd8800608001a5258504806601e5a000201934600060336ca0002808077e9009ed081a00395f00010917c10025208015830d49c480720800de7001fc8806002305800300800923005bf880020bea979000004802408e24c008a01d1f800180d7198001e08249d100022c804e08000ad016120801c07efd800020803a6d033f7c80360ae5a5d0000088046080048104067480ce06bcb003c00d86d0000a08455990000b48030021ce4002c08001cd784e74800a01d73000560800eb900276480be379a58018808000c7080a9881922118dc00de070cb80072080662900257c800c40cfcc0046051f90000cc849d8002608002a102713c8070,
  0x80025901527080180800e9507e5a080062e7a0c001e01f068002608025b1013c84802a0800a570cf6e88018063a48003c0a308f9000010800a08005950031d48044026594002a04eaa000220677f4009c021774017c08024df00308c82f2059328043e081a6050011c480120804b77006678803208005c9035d4c800608005bf0425a8804615c5c4001e08004a91726b08014333aa8000408020c300b28080143b15980046494b8c00b00803215004edc80040a3c17d00000c8030169374002c08176390004948022080013d01daa880500816d350003b880d608026ad015474804e041280004e0800de54c233c801a271b70000603dcac0022080004f63f2a080800eeb2000100801c130009c0837e080e3750002ac807e080b7f5006a98800e0b209c000602d9a0008208000434e43a4801a025ce80022080055d17d0b48056334e98000a2f2e6c0026,
  0x6dfab8005609768400e808008db0fb8ec80c80812407000974808e080019901b780808a080181311ce5c831a198dd8014e0809a4b00417c83443b4a1c002e024018002a080b7350029c4801408025cf043ebc8012158c6800220256ec002c0bd16c0028080188f09ede480c2aff178010e080089f63d6dc800634fe8000160800ce31b2a9c802a0801c4b001500800c0800cc70923b8807e08531610000b480c65a29a0000e6cc5e400280bd1440002080019908002a503d7f1009602732c003ad8bcd0001e61860c003c080146f09f414807e0800b990e74e08126084f26700026481dc0800971317614857008dca0b0000148090254084004c200000531e0e4800c08020c50011f480021000017080007f542a59005e926cdc00380801223003eb4800450f66400660808ca7002e68801e1a82540054037494002c080033b8a272c80220800607081ca8800c08006b9105b708060,
  0x86040100002c80dc0809e2700039c844619211000340800e6b1b95288012086859f00009c802a1b273000960841a7f00045c80120e9dc0001a08042830006ac80188ae2cc002e08000f101500080381376b0000a0803ab704ab748012080015b08003cb02b3090060080085900307880200801bd7003db8803c0861cd90000a0801808055070003d081fc6d405801d608044c9001a248006206600003c048d18002a8bb8fc0046088025d00016880148aef800040081c00010e884fc400963fa7e80038021728059e08013810098dc800c46e4d4005c08004691376b4800c27fee40004080021d009fcc80140800be900735480882a8214003630f858001a07955c007609a0f8005a0839bbf0001ec803c08009591274ac80303109d4005022453400460803ed7044520800808035ef000430805a353174003c0b5ebc0036367e980028,
  0x806ac100856482ec0807e7300027c834e08023f302e62080c20824d9100029c80960800d2d00b510804e02c344000a0800191877f80807808006c55f0550804a0c906400100806fd30007bc800808004250f0a948016019e600026bde4ec00fa02b4a0006010000a30919e0809e0800665016a24801c085f9110001a4808c01bdb4008a08000530f0e0083b81cc7d00012785a2400420cfbb800444676e0017e2a8784000e3b0bd8011808018c1019e18802c0802309008240804602bcbc011a080151f01d700806208021410fc6a4803003706400460417300002084f8c00100a90bc01800800125080017b04d43d006c17b614009e25e448006608001bb0178f4800a08002dd08005b300fbb9008c6da7e00096080319f0008fc81b00803c4f0040348114022714002a0803cb504f0d8801e0802cff077f74805202f178001e08008e900c804804e080116f01e9608116,
  0x80022d0a03e080ae080021d08004e10092dd00e40889c0900003c813808000e311f154805011113c00660644e001f205527c02a05fecc4006080df2c018008012d100329c801e080416b005d80801c0197e800660803127015c6c8006080079d03cc30809e086ebc300004c802219a430005a0d31dc001e0800aedc14a00802a0802ec3000b4c807e26df90001808009d90e8c80801e083902500036c806e18645800600849631000118800a08fc36d00003c801208084ef00a6b080140872ccb00005880400803db501f9f8800c0b20b000781e09c0040a62bb44029808216050002c480ce0802c9f046b208006595954002e0214f800780800359008778806c14c3d0005c080109d000e38800c08029f300e4a0804c152b98000c080110b00267080860aba0c004004ef24001a031c10008808009e3058b6080143c95d80018783668004c0800a7b4ac8b0800e,
  0x802ce900494480b601d85803160802e570015cc800e084339d000130816c080050900dba880180801763004e18801a0d77f4002a080359900c9e080160802d1d001434800c08000e37237bc8026086418300007080a6080087100606c800208000ad08000c10ea101001c1db54800ec0f6bb000040dcc68021803065800d822175800b8038e3800122d251400b60809ef90003f88010b5d538000c08000c72949f080240800f0700e9b8803e0803481001d74800c0801a87000cd4800a080010708001393ce3a101a6060a3c02f25f9550017c0801d4b00eea8803423ac3000c808000df08004cd026d4100284267b0003c08002e3613fc880366843fc0050026294000a0801bc500b118801a0c06340064084ad9d00003c8050080193301499c800a08000e901d268802c0801349056c30801808e2cff00002080820814ffb000c24805018b9bc00a068a69c00200814515000cbc80dc0812973000d5c8012,
  0x2c238400840812bed0000bc804e09cd780094024ea000203923e0004e080997d00341c80160c7458002608bd3f10000148082081fbfb0002588014080083f0181a0801e0800191017c1480129a2b000046080017500a8cc80505c2f84010e089abc500005881600800b99b14428808c4c05e0058e08009f703cfbc8088076524005a032d00007e75401400120b30a0000c06313800060800c5f0a5dd4805a21c258006e0806bbd018934801e03bc9000342283d8001a1c4b1c00be08039790041b8802c0b2d80000a14c994002a0895cc5000018804408012290dad50804808000470800139065c01003a0801a2300a94480080831b8900097480d0c9708c003828637c00421fe5c800040c47a0007e2a9aa400f808034af00cefc827a0805fd500210080026389fc001022d4cc00e60fa73000125372ec0064,
  0x80037105a43880080ed3b8001608095810019148078080115900468c800e137c60006008000530b4460802208055970025ec815c64dba402960803cf101a1b881f20802a1301c754801c0803139011bd4803c29cb7400b608001bb2ee17880f608065fb0013dc80a00801d9f09f78c803ea09f10001e216f4c0030080175d00188c803406d9d4004820af3c000809da6c003c02308c002216bd50001808001070800685010381003608e974010a119500017e14238c00481fa3f400b40825d8900009c80260815bd1002bc08004080076d001f98805608009350043e4809a08013f32c5d28804a292c7c00ac09b24401083bc7e4040e32a24000c60276b40002085d75d0001f0800a0804b3b007fa48014081406f00025c8006337858001001ea380096aa8ac40008081189d00034480700800e210019bc800687a6e00050c04900002a,
  0x119f94015c080438d0039e4806808016970365fc801861e6c4009006ec2400120801c190023f08280080114705a0f080320804b6501c304801e04a8d000520800eb100252c8056040b80013c08016d904dcb882301570d800eac108dc0046740028002408004d509930080384c1cb0001c1635d8002a080033d06bea4803c09abb4005a080007f049ea880320802ce302db2c803608145f9000da880720804285002354804c470d3c01040803cdf00fe8480600d701400700523a4009c02f3040150080015d02dc0c83800800a7b007364802802e914012c080038b00c8dc80088f4ac40004b1e10c0024082cfd7000b1c802a145f500062d17eec0018080cfc50002cc80b2531df8019a0800a6302289480ac0287f400140813ee5001364809408759e900003c804e08003ad841ce08042073464001e08000f10800161029be1002608058f1000b148076,
  0x80044f008b388104080191b049750804008000e90cdfb08026248bfc004604171801520809af70013c483dc08002a100e1848038c2d7f400960b3a2000280800fa30314d080d20802f4b009c848030a9f284004252fdb80078a11a3800140a6382100001080240809fb3001cd8806a0816f6100102c805011290c0028087f70f00012c803c08000e52686bc80800805c4d007f8480240f3ecc00362ba888002437c69000060553fc0004083a45900005480180801a6b00876c829a08804610000488044080136900be1087320811069000814803c4ea33c003a02d42000080800209080038f0275b100040800043143928802c08f4307000010801008040df019ef0801a2b44040018080033d01eefc802e0629d0005408006d307cde880120800d8503d4f48038265b2c002ed924680008080008b08714880600d1c0800180800371033788801c080a45700924080120804417004d348018,
  0x80dd39001388810604ecfc008c27f19401d80413040164382fac03000800d8708a45480520838c8f000168802a08027c1001bcc802408beb4000e080033b1134a080240802653031888800c08087b30017c08112082169d000f0c8024080016f92546480260800f5b27a798822c4f9bf000180837243000300803808001b700a450800a08dbdc0032063a28003003bed80064081f0390003f0801208000b30716c48102083d99f000108809c08000df0e25f0809e0c50a4f000004813c0800dc9001794800ec7ff400490080013d080014b0ed4e1002c080113907ea28800603dfcc00647d3fac0020080422900061c806a95f2200006194d24001e02620800180825c2d0004988006303e34006c0801efd11becc80200ce26400060811f390003e8805a4bb55400ae35b528006c5fad9001f249258c00220867e1d0000d88012080006d08001d336aa95003208003590063208094,
  0x4f009002fa01ef4c0004080050949533c804a08001c905a020801c0800167080026b034f0900180800e35003ee880088ac17800100802ff507c0c8803808004b1061fb880a0928608006c0372000060080041b33e940802a080f859004a4c80b66b4c80001208001a300a9c4803c9237a4002208017d51a052080060f5eec00300d343400480809539008bec806608000ef0103f880a80811299000168804a01e40c00ee0801afb03016880202ae52800f60b49ec04e4080138100204c802a08019c7006f308008030640000a090605b00005480020800c6d01f2c880120c85f8900000480060814927000388802233aa340008080058f00b02c803a083fe9b00015080540807f39014f58803e081d6990005fc812a09626d10000188032da619400100233c400365af22800a803f138004ec3e0ac001a0864b8002208013270037d4803c08002f90339fc8138080005305b5548032,
  0x8002a57361d08062929284004608000df10fb00804a021c1c036c080a421000dcc80100805d1300078c801401e5ec00240800c8928607c809008001912a42a4804c0800b7b871fa4801e082a9c50000f0801ea0ea740068027cd4004c3bf13c0030ba137400560e8160007c28eb8800d408037f103ebc0806c9c233800a6656844006c082b6df0001ec81ec0803119020124803008cb7402240869fc00fa080033d0d7af082ac08005cf00271880080800a3d0043d880240800e09006fa0801608000ef0266c480022df070000a0800c6d34eb34827e5fe060001c02dbe8001808614800142d60500006086378d00010c802408080ab00199c80060802f29012e30800c2d0c88004e9d105c00dec9760000ba08032990770b480e8080e3c50004ec800e080150b0666e0807c0801b7f006648800c2e68f0002c0260d800584cbb28026c,
  0x39e9400020085700003c05be280022080051700c93c806c4b36cc02d603bac001bc0809c01002d488012080999b00ea24807208492a10000c0800808001b701ff7080580800277080098500618100682c9ef0003008020c5008230803408046e50264d8809e08c88f900007c801e0818a2b000d1080c6bdc1e400ae521d28000612992c001c080d06f000bac8056114d58005e0802627003744806e0c4000000c080144500cb98801c0801ab1003ab080720800a7f0017f480301046f401ee0807dbd0003b085740b1af8002a080d58b0001148038026894002e9889c800180800a8101a4d880060281ac00306c0abc000808022730006f4803c080051522cbbc806c0801ebb00211480840805dc100026c804e17111800d62fcfdc0116080006104e9d0807008008f544d1b08014080464303a74880840801795042d0080a0080002f0be44080b085dfe000ee08062dd000534811a,
  0x259ad4002a3f60200046357504000802a26c000c4e4f7c0030172274001605df6000060817daf0000b4803203c5f0002a082672500056c801008006550df9a4800c0801a1100369c80320a744000cc08002331dce48801c08000652411d080740802f27006ea8805440486000a8080a279004b5081440f8f68048c08003f10ac7508082030d14005452c5e4001a01b950001613a2a4006839073c02882bf60c006a08016b5002610808c080a7230013788028080058f052db88048080006d080008b0de829000c080013701a460804e4d268c001808ac2b9000024808c0812785000ea480040801e8900f24c804a0809631008360801c08003b9018fd8802a08004810fc0b48024091b41d000024805053ef0c00d8551e54002208000c107930880240801549014850803008b77000060a6913100000c806e02ae4800361bc1fc01963000003bf79f08168,
  0x7cdb00024080265900092880a012b2c8026c080112d00731083a201c79c0046069120000c08036b907f6988002080350903b17c8042080018d1222008040783a80000650c04c00180354b40002080033500524080a80800449008b90803c082cb8003408010c900a17080c808001d300ae80801c080303b06fe588006080357b05c0c48002080033b1d4b38808e0800065036f0c801a0804a7d01e9e88060ad7418000408002f5bdd4a085d69b6cdc023a08039cd002700803033a4a00062080076d001e048054,
]

theorem S0 : RSFrame.seg 52065406000000 52065406997612 0x410400000510500114110514114000514510014414514114451144114015050115504011514104041545515441414514410510415110511014510500154410510104551014154150415015510410104501551554514544511414014111405411555514450555510454414151504514514154514115414454154451504115410500551514510014114411545515400154515445514405054554014111445014415500514515154515514514414114511454501515514510154510154054515505411514154414544515444110554115515054514510145514415154511504414515504551555555511555555555515555514551555555455555555555515555515555555555555555555555555455555555555555555555554555515555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555515555554555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065405991808 0x0 D0 7526 = true := by decide +kernel

theorem F : RSFrame.finOK 52065406000000 52065407000000 52065406997612 0x410400000510500114110514114000514510014414514114451144114015050115504011514104041545515441414514410510415110511014510500154410510104551014154150415015510410104501551554514544511414014111405411555514450555510454414151504514514154514115414454154451504115410500551514510014114411545515400154515445514405054554014111445014415500514515154515514514414114511454501515514510154510154054515505411514154414544515444110554115515054514510145514415154511504414515504551555555511555555555515555514551555555455555555555515555515555555555555555555555555455555555555555555555554555515555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555515555554555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065406 * 1000000 ≤ n → n < 52065407 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065406000000 52065405991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065406 <= b) (hhi : b < 52065407) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065406 52065407 RSData.cov b hb hlo hhi
