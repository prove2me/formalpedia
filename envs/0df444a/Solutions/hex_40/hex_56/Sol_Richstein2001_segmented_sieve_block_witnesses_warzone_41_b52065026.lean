-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065026
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:15:43.718478+00:00
-- url     : https://prove2.me/submissions/8c6e5f64-5cc1-4f93-88c5-dc9c0aee7e20

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065026. Every even n in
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
  0x16c3c0015a01ac940006080480102c880800c2928a800e40805ae500e6a0800e04628c002e08000c1046758801e08048cd0350ac80140802beb0009c4801c7f03a4006008031f7001ecc801acea3380004bbae5000144af1b80012080377500613c800c04172c0094080af4300294c84bc082ab6f0006e4809008001f31432a482b82678040026080062b1d6890806c080001f0d874880a215a81c00662f63f8001c01b630005c097ac8000608229a3000104801e0803ee102099080ae03400c00280800455026e8c80560800a6106b0a8800c1f3ee00010080012508005cb027301000e0aa1dc00100b54f4000c08198af0017ac802a0800fb35c4e5880121fb594000808016f700b0848040084871b0003cc800808001bb72d24c803a0e436000681b6170000c0805bd5001aa88024083c059000050801e08000c7a1eec4800c8d8fb400300806fd7002bfc9622,
  0x800f670489908044136388034c069330001a0801d39001634800a08087c700b0288056080bfa10002a48004080035903749481260800da3002b08806e08119a5000bb480c0aae3dc00060800b5d07918080642b1cb8001e0801e170106bc803067ef3c0006080062f00bd30804eadd9cc0048da79e40092080157d06e140835a240c7401e656fb4002ac4199780010080750700139880060cf2c4003c518b14005013c8ec001204f58000e2082bca900045c80620803749031f288052080009d0229148042080a1ad000ff080487938c0002a48bd6c001208b637b00004880140807e61000a60803a38e01400148936cc00766fea180024080543b0064b080780800337077ca0802c0836eb30001888370382938000c080078d014cd0805013fe7000b402307802280821e0b00009881fc080009d080019103ffc1002a08090fd00024c803e08016a90036708018,
  0x8052150073ec80c00800db7001efc800608b5d800a2080928300036c81560ef3280044080b54b000710801208ef94000c39833c001ebf246800b4152e10008a0800ad9002b84803a08030ef0106988090080220907dc2880204b2138007e13eaac008208356ad000078806c04c4d00054183e88005c039f10027c082bd4d00098881ea080008b02727c81e015642c0020080045d00e4ec8012080074b2d9b0080520326c4009808008e1005a04801801caec00960819b790001308022080c9b5005754801201df88000211434401320800ac1076f00804008000e51b6d80818e0803d97007ae4800a0803821005af0801454e6d800700342a8004806e50800242fb4d0000e080098f08612c80465990b801be0800029080014b3ca1cd025208031db01c5888196aecaa400302e1ed4003248387800100800ad9016cc8800e08323ff0000948016,
  0x8020ed002d1c802e08010a3011d9080420800c11002724800e08003d170525080284654e0000e08a9d1500001c804808014593134cc8054a658fc009094298c00161e7440005a08000653521f480180800d3f52a754802c05b45400a00804d2900384c80480198fc00ae04d178009c1b6660003616fb54033208005bf09875084380804a230345e080160c2ba4000e08585bf0000f880b4341470006a5a93b4003008002090164c4801a0800c4103c058800408036050068408008080010102e9f0800a0800337cced54801e080006541dde08014087d1f70000c880160a3d3eb00000c8002081e793000b98804608025d9002eec80a808000e5a29e34806206f38800540a96c0015a09d0bc013407b7e40048a8b7f4008a038c00008e08004fd01c584801e080008908000a70adb3900120356f40054081663f00015c809c6d578c00860800d69002c6881a2080021d007ecc81b0,
  0x800c2f0035f4805a080079f395d48800c080013d2d2d00802a083373300075c8032080023b0f5248815c452ef0003a080044515201c804208526670000a8804203b04c001e12a818007208020290079148038080043f00517c821aa5801000b4c2dac8015808024fb000608831808004459bed38806c53125000100800d8d08af90800c0823a1d0000788018175c3800060800c9500df5c808c0802e19000b54800a0800c910e2d10808404dbf800141800e00024242518000c77920000d208006cd481804803a0802bf3004d8880063e1984002408011ab00210c807a11c8600060bcc56000ac3e60e800aa08026ad000f648342080019101d57082b208068bd009adc801c0296ac005a082a61f00006080a2080218500c8c48050080438d000524803a08002930066188012821bbc008a080187d003030808408097d900eda88084080dc93001ec0804208017b3000d1480c20815e470016288006,
  0x80055dd5ca44805408012530908f4803c57083400b40808477011b14803c01b30c000e9277a8004e04dc24000c0800cc71c8e24800c46fc84005a080042558b398808832089801f202cebc02dc06320400188748b4004a548f38005402089003220801c4f008a2480425dfe5800a40d4cc00012028e8c009c081b11f00160480044b093c001a0800251082ef880060525ec000601e230001c01b588003e0ef614000c519f740016080118d043728801233252c00440816307000104807233f5f8004c08285f70000f080840a1ef8018ecde164032e092b500030080060d149f708062029b94021608722470000e0813e0813435000314804e0273f8001c830d9000184a2560006008023dd026be0804a080147100469c800c0800dd500b5ac8042080010702ce7080a206e6240010,
  0x3ad16000325891a4006a3ff618003c08009430470708042080001f080004f5aba5500124a7d08001401d1e000709df8000090080ae8f00bfa081440812f130001c88200082880d000d48837c5f076001e20e6ffc004c0801d5d011a6c8044080067900dec4800c080015b010d9c805a071a7000160800449a6b1a480503441f4007608012fd01a1a880c6098a84002411c09400300ab749500000c801491bac4001e080443f0025608012038be4000c08008a50031fc80460800a9305ca78801e080b50f0006b4801a033028005408007c3002680801c0814a3500034881220951357000014810e08005a722e27880dc081b1c90000f0834a0801f010cc644805a29dd28004208013670022ac832e0800dd50664c8809c080019901a0d080b008011fb000ef080128af1b4000a0802acd02f088802a0801933007f748056b878d8003a0803ea10007ec801e10f398001e06ed6c0024,
  0x2496a8003808c69b5000038801277292400700fd19400146a26ac03ac08000610ae0fc81ee0802f4b000da8800c6838f000700801b3b0a4cd0805a080052969683480140800e9b00140c801608000252908688068086369700006880161ec6840186c47160012637c614001a026f2000b408003b3da702880120c77595000004800a0803d9d014ac0807a1af02c001808000ad201b3c800a0c6618001a080013908001510512d5001e0802bf9006568802a08020a10018ac801e02237800309f73880004080016108001c902736101023dd9640006080577d000390801e08007eb031674803e080359b042a188078081192f000118800a0802b8d009114805001defc030008002330362ec837208002ab77a010805a08005b302989c8058080392900ce648066080031308003a9009f6100022f96cc0006c84d1000100802c3900111080720800de71d78648024198474003208000890800097063461001e2472a40022,
  0x1845a0003408003ad05f20881b0627f18045e0804d2f0171c480120198580232100824002a080155f00bc4080080800b7b9344f080046c9948004a12cbfc00a008006076c7f4480aa021b0000489ba23000280803d85000d20802c081e60d001138805411d56000420800b15001eec804c080009d080019906dc2d007a080973900a4f0804c080119b024348852a37bcd400282cc1e4006201e2b0000a080824900020480248b4274001a080909b001b80801c02b6c8000e086deef0000a48010050a84003e093fd000e8846b40036e0aae240046080008b08b7b8807208020890a55f480120802e6f023df0801a080cf3b00326c803c0800251047ca4801e03548800160800e1d002c4c802008002952a1d5c80420801d9f00416880a008003df023298806608024bb015aa4800e0806c8f00605080120f976c00c608001010186a0814e04f62c00ae02ff880078,
  0x800443003c308060051030000e02945c000405d57c005c0f29d400042a7a94001808004d5044f7c80800801b3b05a5b480460840e3b0002d080360439d4006c0ce84400b00f8254005a0800649007598810008000533ae6a880bc080ef9b00058080120667c4003a0801e2f01504880060802e0d00ed848038057cc400160801e130048c0802a0954b4005475d074006802f7340508080060d012444801408173210001cc80120800409044ba8800428a250005c17f1b8001e0814fad001a5c80a6a3dc70002c01f598002e8834ac00a44296340030affa5401c01281e4006806085c001c08014b102b44c80020907afb000038803c080059509181080101038300020080074b0031f08102080118300358480120801bef00d08880220806b950004bc806008094970001ec805a092eee700003080b419879800020283fc0012,
  0x800a751003e082763d173c001a06124000720801acf005d7c802a0800335007c2880e45adc40001008e8199000060802c177bf8004e080613900060480040828999000234806c08009851ccd4c80020800119080041901b3b900c4080c2030003c0806e1994d4000c0800257017c6c800c80220400227e1bf001c40804b07001ec88346080058f0027e4800c080aa35001464801208000b501d5208090080545f02f880842e1e00d4003c11a5740012be27d8009008017630278d880120800cf1015a9480341f0d7c001a0832ae90002a8802808007ed002c88802c828100000608192830001f4802208019ab234390805008501470001108018087ab3f00002080040800b11103f688060081d7bb000138801a080e9e700064c801c2a15e4004808051cb0028bc8030080a5a7000f0c80560840a570000d0859a0cc1a0b000004801008001d308003f100ccb500420800c610059b8800e0bfe24002808122710000fc800e0272f00100,
  0x8113ef003d8c806c08006fd4ebe5c80260804801001648802ac943340012080d09f00317080060815fd90004dc803684db980064082808b00057080780828def0002a08216080052f07ff5c802a041ee00144080101f126138802a099e1c0354b1519c003858db0400240c6cc4006c080a31f00077c800a080078d226ff880ce02f49400360800f672d2150804208004450638fc805204bf78000e08074a7008abc804c088a0cb00003c804a0800095080009d2179c1006c0804577015aa88198080046315a0b882460269b4000a0800ec3007c9880084d1bd800340a8ea0000808038cf037190801c080092b2a9b8880aa109c34000a0801e490326d080560ac30c001201c8a000ca08063eb0007d48042080023308003a10128b90008090a783000038825c0800f592e854081920816b3b000324800e082ea2d000100802e080563901740c809c08001670d95e480de08004c70635d08048022c20004e841d4c00d2,
  0x80015b030d54801c0818ad9000da480480810b5b0030848158bc25a4005a080267b000a18804607ce2401080d329c005002be8c02f4080078b0b86c481ae49a7d8008a320afc001a18b740000c0809725002fa8805a0803d330037b4802808004b100d3a4801212288000021170740016080004f041df0801a083bbe70002b4809c397a5400040823a830001ec8032019b580010080038b00dd28819a072674030a0802d43000c90800c0800425009dc88054082a6a1000b70802a08003fd00f99c80260800c9104d4b080ac080013303f9a88020067198001c01b120003008005150aa580800c9cad8800aa768824026405dbcc00948f6b1400f8105604003c0246d40088080033509a8cc8006080010f011ee080360801a51026d6c80180beaf4000e0800b89001498804e08000a705eb64802a08240800b203d7340054082043d000ffc8120,
  0x801fb50356008042085f3db00006480040808215004fbc801a25a6c0008408070ed01022880286f0138001a0f6b7400b4080392f00202c84f803ee540138096a8f700001c813e3786b00016227484005c3a306c00060800e1d1ba580802a0801aa7005a9481060800407015d2080302d51c0000c8ebb2800d204e39c000e082b5010000e8808eb0ec440018092e46700000c801e0801bef0926a0802c08021fb054ae88006459bd4003a0806785004e18801e87f00c002456da5c00241224fc00e67604f0004c981f48006c080023903378081500800b6f7c6b608234080a5f700220881387d5848007a08318c01900922140008080a0b70023b4805495ce3400d8080132739632c80e834f95c0132084018000c0805e6900ec40801401eb680036080dd8900791c806c06542c000608003e50bab4880341ccaa001d6,
  0x2df9a0003405f2f8008c08008230285a0810e04b17c032833f714002c08001cd01e1fc801601c4100024080113900d54880180810aff0050888026080048b3b4cbc80160808209008dc08068037090009a053f4c021804e02c0150080050300e7148094a584240104275914009408006c500369c808c082710900017c80040800ad9004a948054acc76400020800071023b1880540800a13002aa0803008001a31f85c0806a080011508ccc4802c046c2400820800e2f02a630802a084dbc000e08031ff00a52080600800445109360805e176c640222080047f0982e083f89c4c30005e04e7a401f228b5d000127a5c740030c0a5fc002a0350e800bc49a180000c080025100eee88054089f94900004080303da7a0006a076dac00240fd07400320803ae500ad6080720801d631a003c802201e888001211a9cc004a,
  0xad9fe000160b12c400aa9ae7a003960801a93165284817e08017cb034a58800c2d43200026080006b29e67c8072080125319d6908012080184d004c8480460800be10114c0804208008a5a5177c807e233640001839a89000d42bd1f8012004d2a801aa0801d5d0785e48040089bbc00ba0800fd90106e0801208000591aa954801e0818311000480800c01dd180074033b8000de083d33f00004480820e0640017008978e50000a0835a0d04fc00061524a000420d73d4000405efbc00425734b0009008027a700aad08012080711500048c80061000011aad54080fcbc0688003c01fb30001205d6cc00064fdd6000423b95d4001e08000ad15afe0810e3674dc003e74e1f8003c034f7000fad4cfdc018808073c900649c800408009850e9a6c801a0803ed70051d0808a0801c2d01979c810cb824140062,
  0x600fc00060800871d8f48080680800e7d00277080048aaf6800b008014e31dd068800c0b9e10008208013ed01d574801e080dff30002d0803e037d7400580491c40012082bb07000060804808030d70584d080b60ba6aa5000004803008003df080047f007545001e13b57800488d49580048049aa8001c050bb0000c0810dff001c6881040801a7b003650802e087a8c00980803167025a14806a08020ed000c9081ce081cfa30000b480180801421094d1c833865acf401f608053950052f881343b21e0011808005ab08009770029d1002c080042d0132e8803005d9f8000cc1622000705754c000301ab560009e2f23e4000458d634002c08001e744fccc80540881b4002e080149909ec408056081b4400283a58c4005a080009d019e90803c01d86800184f0158000e08013ff0044e4800a08627bf0000488038080052f0b469880ae080078b442a9c8006,
  0x80036d20751c800658b5e8001808000b502383880080800dc70043a880540800139038bf0802e10cf5c0072080c55f000f90804e043944002a084392b00030080120c77ac0014654fec02040411dc01da53c7680034080041b047cd080b408004450425e882481254c80108080045d14f6c880107be2f8002495a2a000063e32bc000e08001a5013508804c5c5260003c05df4800120802141000dec805a072930000602a03c00422000003502f80815e0fbdec010650b3c8005c08000a30c520080280fd59001146accc8007208000350d0bfc8012080252702ef80807aa86f040076b250600062080010f01642c810215de58000c0283c00034080d4890023e880b40801541005a3080140803d190030f8801e080064d1ff124803a0372a800f8080fc970046d882fe08001b701824c82c608002230b2be0814e01ed2c003c,
  0x42f82800440805bf1014560804e01d344000a01aa90002083bb500060088ddcf00011082621dbf2c003c46b5ac02820824ef90000f0800208011d72d7bf4807024555c003047646c00120801253108948819a072cf4013e08001cd00bde88016042b1c000c08006ad6a5d14808c080362300a31c806608025f70052f082b8081cc75000140800c1affd8004c080015b012090801a235d8c004c08002a100cc24801859e7f400da080068502132081d4100006b4d0eb8802a0808153000acc801c0800a7f1d62bc806608004816d5c60800808003470741d08064081d82700025880c0021768003c080613900fbd080420aa6a4f00000c80240800407009504801808009ef0021b48042372ed0007e080058f0f38f480120803bd7034e30800607971c004e0802afb02ca18801208071210006548012080235101b900804203018c01d60805dd3002110821008007b50128308034080172701fcc88012,
  0x83f1bb00024c801a082f8090006b8802808008e900f3488224079b2002be0800059080010f0b1d65001e2543d8002a08016db1250b48028a75c4400960800427007e4880260801d710088f4800a0f7788002a08000df05466c80440800bcf004c04805a080011b01ec588004052e60001803d170011c06c74803c6081a45900034c80821337e800360800185229f2c8006080013901dbb080020800a63138ddc803c2bee54001e0ffe38000c0800577967d20803402efc8013408000c799dcf081ea8a42b40096086cbb300003080249063a80006080006d04b504800e2296a000dc7a7bb8003ec86324005e1892d0002cc35318002e3e2644004a0800cf10015288016082475d00021c81160224b002a00800a3d030f708016080058108005ad005d3d0080671dbc00ca0800a81007e3080b009bc5db00001080280928e0002008000950208a0800a0801369001dc48072,
  0x1a2b0004208000c515d1c4802008049e700143c8034080119b0011c480320800c731f60a0803009cb8000a251ec3c003a08000534f9ae880089b4e080046233934000c0800191031d1c802a028d40000c08001e7d75e78802c080bd1d0031f080540d143800604b61180004235860003e08027d10011b4811817cc04001807ec6c05660bfc4801600808c99000888826008003b90617d880220802c87000eac800e08100070000e88048b0e6b8002a08000c7064204803008047e10003ac8076045648000c35e5300018080030122b7e0800808022f706a7308088022440004a08000e336401c801c08002d70863948002080107b0c6490802808532a30002a0801208005ab018894800e0664a0004e479fa4005808d84c002c080c24b000254852208004bd52f3a8800a08010e70010448024082a4ed0000e48018167cc4002a080b41700025880020199e40034,
  0x26e96c0076080010f080049d035341004832de10006e10687c00be080018d014d1880c0053e68003608048b90374ac806e081b6dd000350808208017f50032ac806608005cb047040801408002a5233228810c0805b970009008462a094ac0012036c480020228d28001e08166400540809bc5000c048024080078d32963c8016080e383000180801a09a9040004811be4001a0801e01163030800615ce74007e1e78c8003c5cbcf0001c463c98002c023200000c0801dc50a54788060080003d26ed788012541f8400540802c170161e4806608041b70079d080d646ee04006802e63400ac080cb170001d4801a08003fb07dcf8805e05a2c40042461dd800086827f800700802597087438803212b20405460801f1b002a58817290ac2c0090080d603000f6c80c208009a3006da08006a5214c004c08000e9080010d014c1d00142e44ec0052,
  0x80013308006fb010fb10044159548003a0802d430004ec81b835a4e400de080384100044881240876c000420804159006c0c800e1957600022080aac900036c803608007cd016fb080a244fa5400320809c0100ecd8801859f8d800420bda549000004801e27a0a801800855525000098805e080fe2f0004448050b190d4004e2a9860016c083988022a0816fa5000b9c8016080038b01a658800c080786d0047708032083039100004c80100898a6500005480066bd4200030080e833000180801401ab48000a9582cc01e2080060703c88081a8080e0d700207081c41675d80072378fa4003a0802573040d70802a06aee401860f63f000360803c5b0350dc800c080045d093c9c805c23ef54005808001a300d7dc800205e000002e080006b02cb2c802c0243bc001c08006530c455480440801a210012c48024080031d05d25480ae081fcd30000e880421295d4015c,
  0x80128f000e50801019bd50004a080264b00dbd4803408000a7046f1480f00800029080005910703500aa08103a3000dc08012030404000a021348002c080e48f00025080160244bc002c73759c000a081e70100019880020812aaf000adc807808002bd0b83e4800408029e90024e480f0080050b04dfc480540abefd700000c80200d6eac003a08006f125c6208018178c500050b9b97000760713f403fc7fd24400de0692700032080027707cb44800614fb00002e087e1c000e19af38002e0ffd7400b01b128c003008032b3000bfc800c08032e900274c8022080021d08d6f080320807b1700059c80227f81c800020800b3f0019dc802a080474d003fb080520800805074f3480321b0b6802040804859012200800c0801ad504c07882a00800d0f013748801c08000b503eeb0800c311fe8005410e630001e030dec0042d62570018c0800cf70079688054,
  0x806c400014080139100e678801608007f700294c801424c97c004e08074b1000208828e0973f6b00001c802e08262610002d0805a022ac4019abecdc800220b952c002408058a3002f94800e080175d0058608018110050001e4954c400641d3844001826a9b400bc0800493008ee480285d3a2c037e0547c80062a5ed74002a08be35d00002080064a86840016103938007e01a1cc00200804e4f0005b48034287664002408007d3002d5480c8637e74009c08040df00098c800408d1ec006e4d0e7000109a3d1000a435615800720800935002dd4803c08000ef036db483cc0800ffd01458481301ec0240090081325b000a748030080273500ecf4802c0d2d7c0028d945bc00aa0381e80208077b08003008053ab022068803e08297670008148028080155f00204c801208000c70885d8800c080f82d000a208068,
  0x800125065b80802c0816813000448801c080044308005ad0060f1008c08000c17deaf8800c080e70d0001c080f446dec80164080017b080031d0447b101d2038a54000c08003a115e4b48006220188010e13be3400720800a13004bd88002642bbc005e1300680020193a9800120f3d94002232922005fca6aa08004e1a3c5c00300919f03000014800a718f68006e03e1d400540a40140046040d2800080800dc90283d88034080007f06c870806c7a77380026080040700800c805234ccf8010a08a3da50000448070ca66740072879870006808006fb01dc20800c02cd580058b3443800360800b2d00284482580800ae7005fac801208000b308001c90c1639006e037654009a0d72680438022bd8005084a318003a0812f0500158480203a100c001808934510000ac802408057ef0019e4807e08000c1025f3080123854d40016,
  0xa1aa590000108004a7d678003208003cb022e74801014967c00140801faf001e04801e080069d003fe0800a4d4684000206cae8008aa42f84003c674d7400e2406cc800aa04411403460fe328010e0fc9b4044a0805243002e68811a080060d5dc54c803e5ffeb80028080406101cb1880060802c570a44848014097f40100001480280805461008ebc80140a0df59000014800c1ab72c000c1694ec001e08008053f4c3080180bf9200018cdc91000126e0c44000c0874e5b00005c80641a5014007a0901a8003c080c72d003800800a0362dc004a0806b2d00026880fa11bf1401ce0818b150007f8838c0839a150002f080060800581006eec808aae0710008a920eb401da092cd8016251c33400100809b950004d480120804ac501c740803e01ceec000408034ff02cb5c8060082112b00039c801408012b3017564806a,
  0x462c7c000408008290821dc80600800067080037108d90d0054080103f01023c804208014d502b9b0805a08018770b76e4800204c3d8011a080074f8898dc82f4086848f00002c802e180000dc7f2c0805a0b235c0018087f540036086a723000090801e08698e70000e48002939fb0000a084474001808025e1000e0482c60810c9f0027e0838a080169f291df4802e0802813000e1080080803637000b208016080078d0029f4801801d97c0056083730f0004d8800c080036d007540803c0806409002e4880107e83880018cb9358001e7ef624004e0d8ea0000c149fb800200801537094a78801280e4fc00fad8cc9000f23d87c4025608000490c3ae0815c7771f80014080033701e8c080400802b4b000fc080ba3d755c012e08507cd00017081b42c437801c47cc90000ae080903700145480040d06bc000c117ccc0072080be07001ce0805a1dd1bc000e,
  0x136678003a2b041c00bc08001193fab1483f60bd6100138081028f000b20815a0800dd52a53dc801e08004cd0f4fb08044080621d00617880100b4f18006c0801a2d03fe70800c029ad8009c01cb60000c08023bf002e0880da080247d000e2480520a9e900026081254b0002bc80d00804d05001c1480c808331b5000074802a08a7a0003c0800bb7015f68802218972c0012080a6e70009c0801a081fd6900016c815a0800ce50016c88206080fd31000e0c8084076fc4007e08021e902c678803a887a3c00329653f0000409bf58005c080401b000f708058207180000696b034007e081ad770002e88030080007f022ab880660cc87c000ebcb4f000285b452000ae08044a50007ec818c30c534018208008f924edf881960800493049c1480027fd9680030509678002a358034006007b8fc007e01e008006492f700000e,
  0x173cfc0064082f12b0007bc81ac08002690107ec8192090dd0008e0500f4002015b75c004608007d300b3e8804208129e3002d3c80120cb4c0002008001199d8280805206ea840042d340e8010a0a8efc00d80801613000dfc8034062b1400b608004a309c8c08012081a16b0010dc802438c8b4000606da6800280b0118002608012b90443e4800a0edbb80066157dac001a09322e700002882b288165c03f40809c230012248044080188f080084803a02a27000429699cc007203f288005008005db050c98800694568c005808057c5024dbc805a08306c10002b880c0252e28008c080cf370004408118a197900030032d9000140802f6f0005a8803a21b66400204cfce4001208009eb0a1590800a0800565c62154807808427fd000474805c081e1af000ea480a08f835c00b6087d671000088800a3ed4bc0026,
  0x19cddc00720800ceb0cfa98801a080033700bcfc804e02af280034a8c5a001c40864b2900006880820524dc001e081e2d100079880748ea270001615500400a8752d24002c020524001208267c50000c8803c0800be12b84008052080080501860c82ba080166f002738803a09c35f700000c804808003b904f704806e0800a810ad458810204879401ae57c34800980801d1b003728801c082033b0000c0818008001b7068340802008018fd00ee00800a086be73000114802c08230f9000254801e0db33800d6080077318b8bc8008562034014e0807ead009f00815814cef0003402a0a8003c1e5cd000980a0540016e08029e9003734810804d0140048080033d0800425007cf5000a0810c19000150801a091a14008e08008a505d060802a0800abd00a9a48060080035f1ed14c804a080016f068458820808004fd045918806cbaa050004408005576b2808803a08021d704131c8020,
  0x80107b034db480220cd9080218080017508002a1013ee90016087010f00005480020b9648002e0800049218b448020739bc40088b73624000606f8a000800a90a0002a089799300001c816c7bcb4c05d60800fe900be08800608107cb00011480480859dbb00003c80260800c310180208018043e10006c0a2b48003cd431e0004008000a30b21a0802c02c518000a0592ec002c0c357570000048006a0e4d0000615c4f4001808964990000bc800608005292c8f488010080586d0318a88068080de8003c14312000120807c0700b8ac80780d183c00ee0800827473d30805a080013902c4fc8014519d0c00462c4318006808002e77423e8802808248e100019880241af9a000180b4bd002ba033604000608017f5008c30803408003471c7b6880440800047080051105fe4100f613df54005a0800d79006760839408a57b5000078800e0983240010,
  0x83621500020080360c217c000c08503db000044802e081d0750001e0808a0804d2f000ccc80920811e9100012880b29e6afc00200800c910190f480a0033ec4000e080e4d3002c1880400256c8005c096e90010c76c7e8006e08095090072bc8058080122301f98c836e1844f00150080002f08000430df97140eab09af400340800e0900279c80a2940530003007431000961eecf4000c08002690aa9ac800c08466f300032480320800029164c50804c0800419233e08800e3fcea40040082f70500018c808c1d4d9c006666c178027a080029307659c80ae080149f051bb880500806673000ad8802a08043ed01cebc803a0801a21006de08036080e915003b1c80206a5df400f6094228005e08096d1003aa483326eed98017e0807d1b0010d480da0800277027328801c024180002c060718001e297b3c0024080119b012a34801c0803bad04065c801e08032b7003090807a,
  0x80164f0028bc80260803a5100a928801c080095f8f53e0804811ae70004e0801e71014c1c81ce0800de508ad0882ae052934002a0dfc78001e08005b3332b4c800409cb4c0008085268100028c80160800709008aa880320448b4007e0246f8000a118014009608039a102b36880120803f0d0005f4807e081d9530004f880ce0847e9700044c844e02acf0001a6b88ec002e0800e270062a0801e080704f018e1c800e08005990257c8805408019fd031520801c08003df4e6fd8808a0800c2f2927048014080fccd000734800a0930dbf000018803e05c2240070080f4a30029c481ce080079d02b0e0807808011ab003ab08038080005308000590399410018049c3000280801cc915f6c08006080127105aa14805408028c10158f480920377a800e808000ef02f7a8836e179abc0004085bff300006c801a080002f08003cb076c01001c01e88800560800c5b0015ac800608050ef02387080220800bdd0066cc81be02215000a8,
  0x115b9c001a0945c0f000028806408003b900924080c0080e831000540803e32e8140094039b04015e10ea60001e40a5ac03000800edb036fec821608000470cbd988010082234f000078802608709730001dc801008004ffd12d1c803608024cb0015008060054cc0000e690bfc001608023450236b88012b32fbc00b00800b15011714824a08046c70079e08086187aec002e803658003c080006d08000fb4e2a010030041b200020080031d075da08076039ad40032085fc110000708036095924009c08009070acb9480a008022bd108f6c80240cfe34013a097830900001080781c65800004084d0b10003d8803811f278004c8badf000300a24b00032080024b27e98c804c08019a90166ec82ae08281cb0003f88216080051502f4dc80400a299c00140801a2f01f13c804c345144007e042690001807a16000240804b07002bf88042080a9eb007ddc8018,
  0xe7348000c08018d70023a0805408003e500e2c8800e08005db02483c8010036f0c0092080028d012fe882d40800a31007dd082423fed1c00b2081f067000078800808252cb00009880840832d9700005080180800dfd003580803a08000bf02c46c802a0805a85009b8880365279040002080025108004c1007dc9009a080319f001ddc804a0803d2100e78081fe08031c300596c8054080cc5900014c811e0e53e0001805781000a208dfe6100002480082d1984001c1003ec00fc080008930fdec80f02390f404880800a93003cec800c810e540004080041900d56c80c007eb94004a080474b000928800a080016700bc4c80320804b0b0019708018097be0007208000a302b874800a08000ad829b4880f801af68027602a5bc00d60214e000620810d11000d04808463e0e4002eb7b53800ae08001f300f4bc804e19c98000060ca3d400740820fb100079c8006082aedd0002808022,
  0x801bbf01173c80427ee0a000180316b0001808246a1000240802c08005510ea2a8803408005b32ac78080180803b21000810802a664644002a080035b00466880302ee7f80044080091d0b5ac08054075dd80028113508000c080085f00de90806c08001d300d0c880420800c419d721480f21a5db000400802c570081f0809605aa2c0284080244d0088e481c6024c90000255f204003a0685f8001a08001c90112cc83a60928c800ce16ad7c00400eab1c0006080080505f8b0805407ec18000601bbc400380826eaf000314803a05c6b8001e2dfe9400082ce0340022080b65f0011e8801a352b7c005e0802e7f03f88880441a2330001c0800059d8e7a8803608000b308001a5038ab501b87d27d400a64fcd10010808018850b37008056089061100008c800a08005e73e544080140816c800726e1134002405c65c003a,
  0x80351d0118c8857c08000f1040260808c0aa108000609f37e90000148016080152b00309080500803565018050800a08008bf018a8c8030086b8c003e26b90000106f62a00024d46988013408001a3011090800c4fa0f80022374634001408192b500148480540896ec00b2080003b0f7260807808000ad015bd080260800f7f039ee48078080a40f0022dc8022080089b00e6d0808402dbe80032081e31d0005a4801c0808f9900126c8008080010701f5f480480800c9d218354800c07daac018002e51402fa6ae0a0000a1d8bfc04fa68ce8800280800e5d13c4b880120800557013f4480300800af30182048036080044f00460880140c7a900030080177b00e890801c080010d33b9b8800c1a06400014048ab8004e08042730030ac80648895b4000210e970003408018c700391880300821b45000138807808001e700e3b8801e0819d170002ac8002080fd7b000788800a,
  0x800ed1027818804608001d3080051b010135007e09ef10032005ddd0032e08008c33974dc80bc080793f000244801c08a324000e080ac93004a0880063f0e2c00ac34d4240002080963b00058080dc318b5800440805701000640807208008cb001f9c8076080215f000ed0800c01b048001a08014bd137fa4804e0381c801a40804f25011b4080dc086bb9f00010880200aa9d80082b8bb04001e2cb2a800780fddb8002c08009eb0093408460226e0000120282b4004e0549c00072080153d1869848006080004908008a503edf1017c2066380004085011f000030806c08004d5187278801a7e2c6c000608001390a6528801e2ac1340054080103f00180480485163640030082da930000f4802408152a10033bc80280800a7f0018b48060083d2230000b4800e01aa50001e02311400a8099bd4016ed65fc8002208216410004a4803c03b52c017a,
  0x8007c30b00dc800808008e111470c802ad66e50000a0dbdec00620745b8002a083ebeb000094806a0804a45002c70803c080008b08000ad0dc4b900360814d8500015c801417f2f4003009dfe450000148022081a0ad000900801808008bf4001d080aec107c4006010e9cc00b4082a31d00044481b0085836100003c804a03233800b4080446f01caf08090080247f0007908036080036d1b981480461952e8001e0823ab300018c8042080023902572880060800b030c18fc807e0667b0019e6f5a84036e297ab80010080164f1ce4c8800608002e7091734808c080ee2100029c801c08022ed0040bc807e080c1c300228080920805e7500095c80468da29000901224f001440525d8005c29069000960800841013bd4804c1aba1c0008a66ffc002a0801051000de8801808032d1000cb8807803147800220800d81002de4800e080065b002e58801006f8e80032038e240036,
  0x22908000607b33c001201d6b80008234358000a0897f1f00003c803c08002b3006b9480a803303c040804b6cc0026080c8030024d0802e592d04004453ff8c0042080014b00f68880280816c91000288806e0497d400180800bdd0335d4801c08004630cc7a480960800a970c244880021d8ba40046d58208002a379adc007e0308b8044a2344bc000616693800080800df3405388806608001a30e1b3c8010080016f00aadc801e0a9830003e080504002405bd54002208003b90f1e488024080003d0800053048001005008000a308001bb052161009c080029500aa98803c1b23900012047b240012027b78001e0557e400162c4f0000e4080240b06934880e00804ee901a7b881721fce9c003008823450000cc80020853c9f0000708004080ef4d0016c8805c0801cf301c61080cca0362801f808151b50004e8821c025450014e,
  0x76445400540837cab0000e480aa0813dbf00215880d6080003d7c809c808c2622340040080001118f62480a2080003d1f5d20804e080139100168c8014107e64001c08001d3c0150c810e0810a33000168819208017ff00a494801a08276b3000110805e086729700006c804e080546b000348801e38a5f4000e9921800072080645d0031cc80220251280006d2a194001e081f037000630809855e6a000360800577014b4c80100800d1300201c80863884d800126a330402fa080194509d57083940800955173568801e99b9ac005002051c00786c811c019c080005902fdcc812883149c0010051a44005a08031db06066080266f05fc000c066f14000a02ea5800320800f17008b34809a08012410029d0800202362c000a0889fd7000078802a08ad5c003208018c700200080a0080116900174080380205700114081bcad000178802808008c30176e88018,
  0x30eb80032080197900824c80220806ff7003ab080020804eb50078dc808a105008006408000d3859d108060729210019a0820a8900020c813e0800137080014b12cce100100808b1300d740808c08004bd012da880ba093dfb1000034800a0807e9d0012608006568074000808096cb001f9c806008002330b04bcc0360200c8005e2ace1c002a026e680018080122b008658801e0800bc3001f14800c51dc2c00de2c16d800020805a1f001264801c15837c0008082473d0006a4807625cf5003c20813e3100010481ec080671900219481ce8b6da80010080327b000708803608003b3006954803676c9e0001e080100f03e874806e308f380040046728001a080162500881c800c11b46c0160080374f000c84802401c89c0002225790000c0800815009a58805808001cd2b7c588008080f9770041188096a4cf440052082349b0001688080080125306b498800a020bec0048,
  0x80121f10c11c814a34c4b800b00c57c800829fdfec00380979ed9000014804002ee9c002608a8473000038808e06335400424004e8003208d385f000014808a0fa9c000603f298001080800251ad8c9081ec080238312996880e40816f2d000110804c080011908002a50809e900780324780006080082900ce04805a08000b50190c8802a08005c90404dc802402687401a601f72000c00802b3100056081900800265005d00804808006f10b7db0800608005e7744f3c8002080baa30009a080300806dcf000a00800a23634c019e49d67000620832dcd00005c80160803ba5001d40803808c8d2b000050802a080681101347482f4096ed4001ec8e2c8003408000111347f0808a0800dc7003f54801808001372c61848002081ed6d0004a880a6080133706974480c0080510d00e3f4817420004c003001e8dc00260835f2d0001b8801e16ebe4004008007610037bc812802590402f2,
  0x65e80c005c08009ad00277c8058204234000e08003f10cf5c08040080075108007cd002dc1005c1fbe18005a080147500e204803a080ae9d002ca0803e040b1400dc9fd40400aa324178059410f7b001320927dc00e408594bf00004480dc02f424004804227c004403384400347f3284001e080017b05247080360803daf0053c48072080037704e6c0802a08001f313137c801a08000c108002a10155190016080042703603c803c7e173400381dd25400160e8b48003217157400167516f800da15c30402f2080146f0fe2b0801a0800293026174801c08000c743b024803807ec64000a080153700642080500800d2b05eb40802e080006d030a5c84d0080038b1a676480520801c2d026760800e0806d0f0019548060100dcc003608017e9028048808e080010102cb1480260802d1f03c8f0800c08005c9032cf880161c23cc008408038ff000bdc80786d43940054,
  0x8007370b49d880620800959003c4c801e0807c9300f908800c08023d5007300800c0f8678000a08037f100818480560800119018508801602333400080801d090e605c803433af2c00321afae00036060a4c01a2083d3001f40803a6d01b028814208025e10074dc80ce09728d70000288036080011900fa7c806022a63c016811c2f4018606b260001c080023b00d57880ce0800a930210bc80180816b41000a6c800a080184300bf28802c08029d708e8b0802e080a9fd00228c801a0815c6500052080f61aa374001c77271c0018043c2c0006a4df00002a0802a01000654803c02844c003c085f09900003c8174080006702375480020b61d001ea04947c03d8080cfb3001d94818c083db9100009c802c29b91c002208000950d13e880bc0800f5300622080480802b8d0012b0800c0800cc718d7c8806408026650594f0800801bca00078c8fd100006090e240070,
  0x13af4800120800841031fac800c0801c8d0008a480043b37540024040cbc037e0837ce50000908014112b88002408392e90001a0801c08001eb180eb8804812085806020804d83016afc801c08007b500ed6c8002082009f000088800c080021d007e80802e080005303186c802a7ed5f000440803d73059b78802209ffcc008a08118e50003308002396e5c0060080085d41cc24808a080687100042880ba3ae0640010022ac4000e0804e190005688006080690d00035c80580f0c2400021000053671a88803408000b5014ac0803008002a101f0e0801235a38400020816ceb001888803c27b140007c081b619001998807208007cf93b6ac816808ab2770000cc80cc08f6340132080021d3f8b6884dc0980e0003420c598001e08009f70069fc803005b14c00f608005570370b080d80d7f400014b212a8001e08fd5c006001dd1c00365b1bf0004c,
  0x1699c0004208007e140d74c807c04c9ec0012060c60002608002ab08c03c8036080963d00033880240807d5900c9e080b40945e800d6d2ffcc012047c40c023c080011b01ea2480300806ee30002748052ab6570019808000c70424e080bc08021b300093880160801b2509d584802a022c080036483dbc00389dda1c000a080023b3144d881a408000653dbed0800608acebb00003c80620800083026420800c19ca08002a6045f400240807d090015d4801e3c4cd00040192ed000442041a8003a080127903e2a4804a08001670519e0821c08324cb0001a8834808092ad000548828208075070005448090114d04002e028728005a08002ab0133d4806c01c77c001e0849e47000150801a081cafb0008748052abe6b800480389b80014070180004203abdc000a2ac5e8004208001330194ac8054080591b01607480180801f6700132c807a,
  0xca7940096086130003c0801fb505eb488002732c4c001ca8192c000208edf770000288078080139302fc388046169194002c080336b0255f480e2034bc000fc08dfa803a41cac80001c08051b9000588801e0806217000804807e080050b002c70806e0800067026c2480160801a2f0fe2688078843708002001eae8001e019c0c004e080007f0aa000802a081fc150000ec8030021dcc002209cc6d90000188090080c7d5000498806630c4ec00980900b7300002c801e124090001e08b546300005c802e08002a50bef68803e0fe2cc013e021ee00228446dd0001c2f350800963ed06c000c07da3c01d0080078b39bf3c82a40800fb30102fc80a43e668c0042087246f0000a0800408000a305a1c88060080028325276880bcbdefe000220881865000024801e0800d2d3ed120807e10ddb4006008000b3045444802c03cb140006,
  0x7dbdc000cc045278005a18fbfc00160800a3d08dfd8809c080112d07c470809e12f7cc00361768e8001602db1c000608077a70086108054084f661000048802c4b6f50006a08053ef00168c80780802cef000e7c80120800a21049c68803c08004d51f4a3080600800d0181f21080d40843e7f000118805a080252700e7a4804e0e5dd80004080080f002d90802a06996c001e08000a3096c00806c0808fad00541880660800565017fdc820c080009d08001df08879d00e80e26bc0020081479100019480160d15c8000e082008d0000ec80ae08001b703ccb080a00806745008790815e080032b0dcb9481ea08021130195c0806c08008ef00769880860275a401728fa0d8008a082d385000174809e0860643000118806c69c9d0000a2f2824000c080009d17343c801401ed0c00660848a750000708042080037301891c804c089d63f0000248140bbf1140028046be40128080055700f244801c,
  0x13b274027008004cf00d2ac80f61a4b48001608004d5003e94800c2d2b8c002a01b5a0000642183c034a6a9cc00114080116f0266088004080bd71002f70809612bae40006083a7ab000588801408a2f1d0000b0804604a1fc014608012df0014f8808a6d25b4000c01e5ec00d8080644f00772480460800b8d001d10801808006532c0d0080720802309003fe480a20801fe700d818801e08004250212dc80080809b95001a8c82ee0833971000070800408115f100490880300800175010f68806608096ef001014806c087497500003c807a01bfb0042601f60c005a0813a69001a30804604755c0008080035960f67480340800fd30d6fbc8042043ff8001e08001991175c4801218af68003808010790573b8802e08008db041c1c80b60803e290018d080820802d3b0029c480148d7f5400163c9ca8000610197c00487c74e4006c085a7e70001a480c20780400180,
  0x80012508005fb01da01001208172c00e40800a131043c48020151cc400220f1e300068b4c040006a1ac7fc000e01b4d000040804831023e6880300801eef003f48816a14f80400b208024dd006db0802a09d840f00000c8008080098f033f0480360804243002f20801008050ed017ac08030111120007a117164009a0803b1100529881a4081f279001290806c050508009c01c1a00014080193305d66880400d0038006206b1ac001808014e300190c805a081a82b00167080400800c410016508002440f84050a08000b501bb98817408008830046d0802407b26800040e8ec001041097180070080043f0056e8804e08001fd05f3dc804e0925e0000e045314000601cef80058121de8003608dda4001208016b50043088054783f90003602eaac00a40b99fe900000480102aae3c0060780ef400c8080317300e8f48054,
  0x50904021c0800f5b2a054c8008080b9f9002e24800c02acd4003030a85c000c08008db09ce0c805806f3e4003808553b500002c8024080043f038fd48072080044f2d66a080d81bb350011403293800280801cf902f5f8800208004a30800649003a05002808085a9007674805608313550001a8801612da7c0084080b2490001bc808a01aa90020a0800e0906086482ee0d1400000c0381d8003208af52900007c8040080586d007be4816e086b8330000a8800e080d9f10001dc80720808d5b0027b880f60800bf50027148016080726701077080aa08049e1022dbc804608007cd48bf708012080025f919c1480500800c0b0016b4811208009c7001c38804408490b7000140804858ccf000c010a170006402b0080224080013318b020833c0801b83018d5880460198fc000e080448f0015808094080149f002748802a2aefac0042021480001408000df0656f8803608068570002cc805e0897f00018,
  0x3f2214004e042b580080d4c54800460bebfc006e0800eef0020508052680934002a0800709a8a78880c00801ca500343880540800fd308e1d0800c080a1410039a8807a04783c0042080132707480080185f0d10005802bb600080080201d0012e0805e080001f080041b1f0add006c0805e07002814804e082c5eb0005d0801e080188506f594805004c88c0078081c97f0002a48022026be00026088784012408351af00009c815e08051a70392508256080e5250017348230080e83100010480120802eb7033e20804608aa81900006c803e0830547000398803408cec69000030803e084b4df000044806c081c0e10000c480480800bcf30f88480040ac3d4003eb5f798003a081014b00024c806610f1580188086c8830000e88034be9d70001808001eb6b646080180826b2b000450803ecd7da40010158d6c0084193b6c009e080df1f004f10818a0800e8701389c820408159b30003fc81f8,
  0x1be1c0074a3945c00040801d4b018abc80021000025253fa0803408337ff0000488060080033d5d5838804a08005ad08e664801237618000301a6ce0005e053514007408004a3158b94800a0801a17085ba88090035178005008006fb0266188066495d2400401243ec003e01fd60010e080059f026ee48118080000d178d4c85b2080451300183080600804ed103981080b40800c7700595880620c0334004627c4980012087d1f100003c801e080e4a9001e788054086f3af000090804208000ad0a599c8026080083f03aee0800408008698d3048800215bb1c001e081c0910001d88096593f3c00ae080bdcd001910800608008dd55b37c802804c29c00421a5590009e0804bcb0066dc803c0755a4003c39d81c001808bc9c0102086c06500005084e62162740288080332f0091348016082b475000798800e051f8c001e087c23700007080100879dc5000030804e,
  0xb41fbc0042614010002a080413f000dd4801203bd780006080023991c41c80360800281c8c28080362e40c400260800a8506ae2880120803c3500791c80fa0804c0d0042f0802c08091f900038880580800d0105aac8802a9cab9c012c087020700009c80b6074bf0027a0801f0f0d9c2c810a0786e800b20800d2b22235481ac0d6204004ea8a4f000040800329007de8806c080003d2d591080960804897001b6c800804886c00ae0cce08003a0576fc00789f8634001807f67400261e1e08001601cca400060238200012a9aa6c002a08070ff0008e8800e9fe2f4001802a49402b608125ad0030f082b40811509000878819608035e703d20c80627a53d800d2bcd0bc003608053fb009fc880340802d4302f0a08018080374f02199080960869a9f000084800e2660c800100800e6b04cbd8800c080023b00e3d0803e1470740010,
  0x163d2c002a0684b000720802fab04118c800a080a1110062b8803c483900002408304090000a8800e4bf22c00880f32c40006080003d0800151085981003601b4140072082803d0002108066080340102808c8096a558980054080ef630001b0824e08113b70011ec84b008069a30005cc8012080337f000c70803402d7c800060be79400960800463b37bd080c00437d0008a080083308f55c80020bb3180030042298001c08002933e47e0807e034a64000e080125f1387a8802403a0400010081ec59000d20803c111d68000c1305f0007a01c384003a080044308005a7008149001a0ca693f0000048022045690006c08010e71dda088054080044904fd1080308e6cb0003c08032b70099a8805c0918d05000020805ea158b4008c08155f3000674805a1a936800062bb5e40028026f64003081f03c001a0363c8004c0f7c50004e,
  0x800ec30016b880761fd484004e08245c50008108006080065b0025a48014080541300b5b4800408004d5055164802a080000d2b6ce0c08058f7e00024568cd800240801bd9002f3080960804955001cfc801808005f35a91c4800a0e0b20004e08006fb00cdbc81be07016805568ff34c000e45440000705478600050572d80002a08004c10681d480600a5a7c000a323028000e320174001c08004557c0e84802a01ee7000f23af72c000427b34c00aaab1d3000220808dd300386480440809b2700049c804e56edc80034080001139ada0802c080078b03dd18804284e50400045a3fe4008a080183b0654488062303f2c026e08736af0000d8826c01e13000101f335000381335200406096f57300000c80500ffebc0082088b5c500003080680c87a0000c080048b003548804608003730c222c805008028070039bc800c,
  0x805fb300142880143a4990000c08433df000038803a08009710a943480c808004c70139ac80ae0827f95000538816c083eb6d0000608048080b43d002df0800e080368b00262c80c46b952c00c015591c0014058f6c00280800b9902bb3c80260296f801bc0800c9d06e6f08090199a5000ba08005db3c99dc80f45e4c1c0050029a1c01c245afd0003608033b9005024803a08535d30000f0800203269c001208441800ca9dc35c00480bc964002408084130034bc80120f5568009808646730001188028080c6a1000ac8803c080002531b3c0803cb308f8003c0855b230000f0800e0802359002ec4803a32a8400020035a80012a080427300041483867920e000360816d7b0006dc813c080033700635481da086b8130000d880aa08a520b00002c8016bb564800120a35e5300000c80784bc1440020080033d07b37c801e157d6800460800329017cdc807a,
  0x803e630008fc80406d2114005a08002f94a16d880740801777000f5080ae08013f900551c80dc1e57fc001848269400f2021818007841ebc8030a606cb4002a3740100008080066511b880807eb464ac00300806253000494800c059ef40094036f54001e0c9078003cc6ecd001b608010210059c480261a0128016c0828ebb000060826c1ba1a8000c0804b13001690804e0802911078d7c80060807b550032088016080146b002cc480621feb98002e14f40c02163e6850000208155f500026c80ae08017e107423080100803d37043ad0801e0d094400261dccc8006409d2c0038a0800be98669dc80320a4fdb10000088042080006d165d3c80f450efa4006c0800aab001efc80021f2e0000ea084647b00016c802a4ce898006c025f0000880996900044ba92c800940198c00086080014b1ae46c802e,
  0x8030d1002ee080d2080032b01a9dc813408003d70287a481c85e06f4016622b8b800121e201c003c080157d0d65248026080d811000490800a08003b98839a4800c08002d70f729c80020986e0003c0800293005878802808041ef026838803e085b24f00003480040a8ab0f00000c8018080079f148dc4806c38afcc007a080013307e938809c026560000cd8c728004808483e5000038828808004bd078488826e0804a89003d8c82f608006ad003160800c3238e8001693744c002611f150001c15d3f8002a05738400200ccb44013e2f92780046080011b1305b480600811cdb00015c801abfd7e8001008269b100007880c609975c000208007ed0038188016080844f002c9480ba0745c8000e096dcc003408494c9000264802c11ccb400460489f0004808000ad882c0081760828f5b00088c80c601ce8801d2080004908000ad12afa5003242b980002a,
  0xcb70c400ea08007d3001c78803a0801faf0eb80c802a088d3ad000030807e080a207003e7c800c081ee230006548054080005908d69c802c13a1a4007c05153404800809ce30002f4818c081f7870009248030080009d612c0c8002080aa950001b880ae4f87b40040089bcc30000248056081053d000700814808017f502c55080500476f0029208001b1046014800c6bc7b40038080026b019264800a0808a41010b90800208014e300f94c800c07205c003c03832c00120229e8001c08001c9080023b030721003e032a640016c0afc800260800101a2db048004220ee400320813cb50007408082a152e4000e0234a00078080144d001990806421d12802d609392400264c9610002a49a134005a0f09f800300814a800881a2ba80162080092b78033c82c608001f700ba2881360810aa5000d2c800c0800a8b0016a4802c01aa1c000a027c78000c,
  0x80067908007f70022e900ba0801fe711176483420654e003ca0800607002afc80540829e6d000ad480360800175067b188048027018001e08010a3001d7c801a658268001208046f901580c8016081d1bb001428824216f894000c08005d12f4914800a08000352eadd88018080904f003888800608006bb328584800e08084110003e080221fba5c001e080277f0ebb60803808a8300018783040006008000c101df8080ee080076d3972e4806608003f5049f688108802ae8012e362b94009a13141800fe0803941050204801058782c000e08002dd010300802803aa1000de3a032c0230098ef40072080083f0031f082c41faf48000c09099db000010809c027998002a8e573c000a0800409025f5080480874dd700006080680805671000590803408032290007f88054080003d061e008012a4bd0400ce03c74000c00800125080024100dfc100160803835004fa480480a2183f00000c802c,
  0x49a68000a024a740012080017b1abcb0814053f110005408002c50b82e882b0080015d00b5c882b20832a0b0000cc800608044830029e8802408008230cc930800e28a93c00161c86a8000c08002e3084870809e080648500071c80480800607226b8c8034080d577003834800808016bd00232c801c0807a230003fc805c08004a31fd0d4800c080143333d7b480ae0800727003ba88034080002530b4c0804a0800bf5058a24806c0806db10009bc82800801ecb000bdc800808002e301471c848608030bf0010d88018047fa8004e01b2ec003608024dd08db00804608bd90500009c805408029e900071480380b8d95300000480120800f0b006e9882a61985fc001e1899d0004608004430800449006aa5002026fb0400460802fe701480880305d22f8000e08001330281fc80049af74c003c8ee9840024705ce40054086f22100006c805a080657d016728800c08000a7030a2080260815aa5000a248028080195100bfac8056,
  0xbe2f98000608012b9017c74800c08b1f6d00001480cc02f5cc007c063fb40086051f5800940800a579172b0803e0816c390007cc809c08ac3d50000bc84c0080020901d6048038080024b00f53c8058080299b008f6480420800e1d5fca488012495b9400441d644c000c52ac8c0006080015d010b6880040803acd02ad80803c080085f00841880780806673003dc8803e080e767000184811e080ad650001e08144bfb6c800440800905006a3080f00803703004c3080a6042aec00980965b4005a0802803003ac0849e3eb03c001c080062f00774c801e42c750008408000ef080021d06bda900200800053080017b040839007208031c70007848036c89ca8006608078950067cc808808005f3003d2c802c05f5fc001c11bb3c00082ec1ec01f60802bbd0029d080300806647015f9080900800a2100333080506656b0007808917d7000080804008003738eb000801e048d2c000c096f3c0002,
  0x80026539702081520caabc00220800f294c8288801e05e104003208002331399e8806408027770034508140082758f0000708006040b8c004008006bb183bdc809011004c017c05533c000603fda0001008006d9b843408014080397d002d28801c08001fd00c6608020055d200040b7df200024a1434800300a0e1800060707dc0086081726300026080287948b00060045a5000800800647002b9080100801349003d50816a080134500ee84814e080035503384082f407726802ca0dc85400620801f1b000e008012106364001e0833600028d8ad100032080c6850042a4812413b0e400960200280020073b2800780a65e230000088006afe2a400167e41d0001e08003017c6aac801a08000f1018fa080360216dc000c0801ca500c6f4803a0801f0d03a0688044080b4c7000460800a980b5c0008021ba40072,
  0x4f870000220801c8102403c802c08019ed001e4c8006034778000c080378d0006408028081bbd7000a50802c04cb88001e098b9c0054ac6c340006ce14780024080006b0800335044661005e0838ab500042c8186559788001a0800eed03eabc80366edfb8003c219e8000040808cc5000858800c0800fb3208aa080480801a870025b080a2086971f000024825408069df01ec1c805ab8f790040e08003cb0056bc811e080041b1515d8802608058d50008b480281924d4009c08000a706323480200801b4700a744800a080004706c1b0800e04edb4003608001010800283058c59009a0803085007fa480740a11c4009c08002e3080031d00658500d6872268009c02649000140804337035fc8801c08004430045f0804e081ea430000b4803c0807eb9000f3c803c08002f904d274800c6f879c00380801813000bd480220a1c28002a0d5114015208005e706cf408082028f5c0062050578028c,
  0x800cf7015db881e61152f4037808003b36105f4801208068870003e8800c080aef5001f10801057375000020800aedc4c4e4803a08005bf00409880180c034800260801e6d009fc480461000053079b30806e124ef400e409a6ac000a080002f073a58805a4bf2ac004808001d308005950182050026080184d012328811808002ef0541f881aa080187d0a4334808a08007c3009750802a0801cc90a0704801e0800bc30314a080424344b4007aceb808000c100002f547e10800419de38001a35014400e2080f4bd000690836611e89c018608074e10072d881620800c31307b24801a08008bd03df4080160804aed02b9d4800208033eb01f3d080120805fa10008e4803411e50c000e15c7d8000424f2a0004429a6f8008408184fd0012b0800c080055d39def8800609c4185000014802a0803b5f023318804208096fd0050ec800c2cbb7c005e080416b001500845c084d70d0000788054080d32b0007208050,
  0x86aff8001624749400660800a810027c080120803cf701d6dc803006e5bc01582d6b8c0198080d8d7000eec80163c99f0001e08c64eb000024802401dff4008c02815c006a1cefc0005008062d7000860801c4c7298002650ac1c0028083fcb50000b480140804f3f000b5480640d26cc001e06d1a0006e08c53dd000014800c08000c51683948256080040f108d80802602b384002a022a60010c08016a9008b08815e489bd400700ea6b401bc0800af30676bc813e020e0800142a6f50001c01ff68002c08070c7015c80802808037f703f990802606b5fc000608003e50480c8808408bdbd5000050805a021c8c00ee240240011a1bf15c003e03a8d0001c113208003008043a903eef880aa08003a104e88c804604b6a8000208c5ca70000148034086425b0000cc811618000070800107395f81001808003470046d08054,
  0x88cd01000034807e17edc8005808177dd00019880a218234c011a04b2700012080002f08005cb06d7f50014080f44500274c803a059bb0002c3c9c0800580206e80086080c091006a9481180eb41c008008001c9012ae4802408001b127b8b4803641b34800300d2848000c0800517006bc0801c0bc2c8005442a1a0001e020d9c0312459c0001f808653b3000090803608825e500002480140cfa4c003c133c640046187548000208048130017fc800c080026b01a2948028080528100225c80444a53e402980749ac02220800f53012930801e08001850751d4809801e484000a3c0c90001408000c73c4d18c00c05a1d00004080628d009a688086080038b004dfc8064080057700d4c4804264bc90002c1ed838007e0800ae506c70481aa09d0f5d000008809008085d50009e8806a02c67c0302ba02b0003606f3bc0096,
  0x7eeb00006080e8370001ac80280800a8bd7b83c802c0558bc00300817aeb0009c4802201ac280012516a14002641acf8000a0800301080058f0050dd002a08234b9000ae08006080157d001a1c80c001af7c01e20810dd1004af083d208014210a18c480be08001f7013dd08314080160f2e0738801e10cc0c00240800833005d64800474c184000c02ccf400b408137c5001374802a48ac9800026a2fbc005a0801f850016108022141a5c00481490c4001e08003b900bd6080440821563000b98804c080ada5000600803018f960009c080033d0262f8804a076a54004208040df00317080100800a1f00a2f08012080cce50042fc801a200cf800168aa50c00b60467c0005203902400f85d548c00a672f1e000564058840078051ab4042a0930300012359ebc0084a6ece4001222a5200144086a52f0001088002,
  0x4b7b000008092df93000010804caa73d8014408002ef025e3080d40308c8001e0749a4003a08006f700247880ec08005cf080062300362100101e4c80001e4f364400260387b8000a080563f0024e4801284bac0001e0800ce302664c80021a8b80001c080738d000f788086046d740022419a78000e080a5d300052c801608022030028b08056084021900017c8096185308008e2a381c00140a2c2c029e226e7801040800761006fb0800c08b3c9300009880460804ee9001ac4807808004fd0392ac81345cc47404bc02027c002e0800083038b8080028953940010269cdc0032d74c080028080c6a900019880060ce31c0024080364f05213480360848b800382ffcd8003408008a57db830804408011a120a1e8802202949c00b08c576c01f8089d7c005e08002b308f058810e08050a10068f4805c3439c4002a,
  0x538e0013825be100048086cf17000120803c562308001e059cc4008a08002dd022878800802d1b80048032188002e09957ab00000c80368933d000563ca5d4000c0800151048044800c08021d7032b8480300813f0700367480c009d81c046c0827ed700084c80060258f000620803991004994807c0809037001b54803c09896400247c6d64042808006f100b5e4800a080044905ff70802402bf3800022b843c005412bdc4000a0800377005bf8802c0808fad00283080be0806781000534809c08ccdcd000054804208001510877f880200b6c08001e081aa53000314806c0495ac0012061ca000408c3d6000480800955013d10802c17993800060804393011eb480360800565239e0080700804e8502c2e0806208003370070dc82620800dd36990a884ac064e40003a080013d00fb34802640a380001c0809247000af8801a08000291596d4800a,
  0x29c5440014080618b000fbc81140800f0b4429dc8018071b54005a0801fb5000fe0800608132eb00037c811e8158f803ce0817a0b0027ac80183720ec006a067a58003c0a81800062080d387000f0480101a324400360236700038081361300034082c217e95c01bc080063d4a967c815e7b79a8000c080207d048fd080160800e5900204c8044080015d0131148072085a5f90000688010080254f0216d8809027ac08009208001d30411a480769d1058000e080017f00ce448048084854d000224802808006f70099b4801a08007730021e880d201ad4c00b20801529007590802c031e880094080079f03fb108020080fe1d0003d08012080078b287cec801c984444000e561f9802c20818d9d00018c80600801fe7000aec817c08291c70001ac82c2041c58001408e2193000050803408001670394c88044080005908000a302bac100120b14ac003c080074b0113a480960800bcf0104d880ac,
  0x803749012f0c80b6088ff0018c6a2da8007c0802065002e20809805f15001fc090e8800920800c310034dc817e081bc71000708801e0618b4000205d5680046664aac000609d140008418b4d8010e625f5c01da080006505b96880260569fc001c080003508000e504c89d002c090433f00002c8006080074f16a800807608002f90584f480180252b4010a0801fa503f83080360801cb702641481b0080396b008c7482a401ad24004a264118001e0800d3d4c38c48022080422f00a51880541bae00001a03332c009a08000c50174788044080004308001c95782310186ccd544010e41a0c80168b4624800540805c39018d10802e080f8dd0006cc8012824e50002a0805e57025ddc802a03f4c8006c08005d119a73080900870115000090800e06e65c0034022614006e06d3d0003c173f68002208012d100cce480781574c40018,
  0x8000ad042ccc802a07c380001e050154003ed2d6780030045128002a22294400066c33c800160c7164000c08009070f6ffc807a080049d0038308012238abc002a06e948001e0fb77c002811889c0068036fa4003608004079079d0804c080139f007668806e080157f0048a4807c080050961beac83f8080026900db2c82762877b8005a82d1f400400805d6500033c8020080a03900a0e482d00801b65000db4800a08006172862608038080047f265ed0800a08011fb00d23c804e03f60000064e9f24008608051970007d88040085cfd10000a8800608005cb0099248024080016761673480620802ee7053dd0801e080187d00468480460806a9100d96880480804067000a6880085e4d980016087e55d00009c807e0800a6f0029408008110b30003608023f3048f14804601ebe800a808005810192a880d2080091d00ea24800c0800cf7008a9c802002af340088,
  0x7f1d000380800eb100cee0801c0802851010b7880200839ceb0000c8802a08004c700da548012080115f2ac650801c080121d0023e8804245f1440036080035900bda88020b8472805d408030a30022e080481ec6f000600428100008080025108a640805a3fe98c00240801105017e04800a08379cd000330801808034d3016e00800225a47c000c080267b000e448070019a94003c02445c00c20811c3b0005088006080dd9b0022fc8022080064d0157f8806e39ca340064082194003e0800c9d001478801608003fd2b107c804408012b504b2bc814a079e50000c0af584300000880280800fd3055ae880200807e7100119880060802fb30032b4804014d7bc002c7e514c002e08000591d1cd8808002c28801601516f804b608003130826a482a0080e5750007748012080006d04882880140833161000050801202093c00900802ab9000a4c800c080acbd000fbc802408005e7450efc801c,
  0xa51100084085925100030880100800be10623b880180800683003cd8805008001f71bb8d88018ac2a5800184df338004e08000df080048104d6d5001208021e50166b8808807aa18007808007b505cd18809e080011b02144c863422dc4c03aa1970e0000679c33c0040080083f01a754802a8e9e00003002a360001a083c7270004b4800a08002e7019b48804a08092cb007b448004081e64002608006a38bc4f0801e095228b000014800a08005d5005460802ab223e40044b270b4000408000e308001cf0148750018acffa4003e080d265001db080342a45a8003c0809fa3003ff0802a0804f49030054806e080038f00d58080300804327041fe080160805093023f3480560800685007a088054080a5a9001be0800408000a3194f58801a07b2fc004208001b7009920803a033bac00423926b8003008029830dab0883d29516cc005c081b74b00037c803c0d4bdc002a0805d5b0058608028,
  0x52b9380030100002ba16fd8805208075b90012cc80128ba04000120806241000564803055c4c4001e78b28000a208006ad0039e4803e08072e30002c0807e0802eeb031d1480c008003590d5a8482be1913480078208da80246365e3c00720800ac10072f880d2080484701dfb4820a01fc70001c08005031007588042bba004002603c12800a6080006d0da0f48050648964003c0800d2d06d65480340800025d9fb84802a08018f50009a8801201b954000c0813cdf0002ac80120c41580066080cd0900042c800c080026b05b254802608007f7090868802e0803bc30021e4801808008dd117aa482820839c53000048822e0800a7f015e9480aa0b3fa80010081d9c30000a8809c080008305dba08056080f35f00035c80a802e8d400b80aa21f700000c800678d7b801e0978bb80020080253d007558800a08026d5002a6c800e08002b353d35880241a1fd00082031bb4003e,
  0xd695c005022bf1400583ce52c003808004bd0184cc800a08005950518708024100007f0e08f880129efab4002a0806227000ff0808008104bf00025081320c20811000004813e0800907213eb0800c080269f00d3d8800484e9100036080030102e53c80480496a4001a21e80000a0282e40004e88f32c00483422f40044594e8c01da08002a101ccb881ce08001a30e1f7c81c8080377505722480124320f8000a02baf40018026b140032d936600058378cf0001e034c7400c00803b21017cc4801e0800d030555a8801e08000710a0524802a04795800180803ae5000588830e02b35400960804d51027a10800a08005b302a51c80189d2054002405571c005407e72c000e08050fb0252e08040080090500516080066e3a9c006807184c0058050eec00ea080016f08001c107d881000608b074004408007cd3b75ec8042,
  0x84371b0000548006041d00006c0801e13194508806e3f8ddc001c0787bc0026080357b000ec880ae0800943087764808e080132d263a3080bc08023e3019888802e0454140002215a980066081355900011c80060802c2f008da0801602a60c00180800d2b001344806c024a44001403a2ec01ce080b38700bdf880c6d1465c001c0805215000fb480120801bd100084081e60fde2400d808745af00003c837408018f50174dc805a241e980046080037102cab48062081b87500120880be0804f810009848012080183b004e48804e0852f7f000114805401b7a400620811a23004ab080700803d6f000ab08098080033d0102e080242d2fa800461a4ce4004408012d101b304806010841c002801aa2400921649f001120296c400c803478400dc09a68b500000c822e0853c80224080023b25d50082260800815008c64804a02066000121f86a4001c,
  0x50be0003c08011ef0b9e38802ad17b64005c79ab7c00b408951b500007c8046080096b25b888803c080a4f300021080f801c240006408000b508000c5027be9006e080040f3c1d5c803008017cb01ba9480b455a12c022608d06e500007883c24d91f4001608037c9002ef880384f9ef8000ace1d140062080b609000c7080a00455d0005a084db27000144800602817000180347a0003218aba4003c1305140016080374f02857880800665c800180edcf8003408001a50125408044087d58000608026c902a1248088050b140030082893f00015c809c080022d01173c81be0802dc7008108807e2194f4001c11988c003e08078dd001748805a8952ec003a08000a708001d3029a310006065e5c001a0800a6317cf5080040d08d8007406dd80000a08005d10035ac80a406f2440484080166d0bea6480321ccca8022e084db4f0003448028,
  0xcaefa40012c90aa8008408003a1008c5080361dfdec003007426c004e07f50800720443fc000608019930020f8842608044a50007ac81b67cbfa00040080003d080004955eae100380800d5504c270800a085164700003c805c072374004c080150b015ffc80063e5680001a080091d0d1c2c8066d28a8001e608000c7085054802e0808f3f0008b880140802d1d0008f080540802861004388805e02a5ac004e0801307086f10801813620000c62e07c4001a089e0f9000040800a02c43c0024b842ec00420804f670014a080121c64f4009063576c03da558ce8023204e4bc000c080032b06d38c8026200000583b7208034080013700dc3880120806317004b3c800e369448000408002650800287020191000e08005ad05222c80585f2cec001208000676a140080a208274870003fc802c08003a101a0d480b408297c001e080b82b000c40800a8430cc0006,
  0x24d06c003c0258f4005e1dc1d8005006d43800240b04e00024c91ef8006401ebd000ce2c7c3400fc6b3ffc00b40800373129dac801c08282e500012c803c080e73d00155480ae0f7cf800ce53488c00c608032b3021e20804808000610800509078191003008041ab0402b0806a04163400260801af3004730814212518400861f4a400016080075700bd248036081a0a500109880320805bf30018dc8010311d0c001205ef8000ba08036370046bc800608013d523fa00833c080013709ec5884b008014e32653f88020088f8d5000118800c0800bdd00137080300803b53000410804e0800f6b22889c802a08001c90a0280808e08006073065ac802a084a0db0003f0800e080258d00eec4800408e555f0000248006d37b20000e61b4c4001c0800d3d00639c801e0801867022290802a0c0ad4001a080079d1619d880040270c0009ea878ac00280641f4008c,
  0x7c9f0004608f16c001e5f563800260801b830041148022112d2800240fd110002c0f87f8003c085a8bf0000808012080092331a1ac80100800c31003474805c080014b043ae4800c56285c028602a720009208006f7006574801e0801633001c00803609f2b40516086095b000028804808b87cf000038807012b5f8006e73ed9c003c45c0ec001c09f0e4001e0800565234870801e07c23c000c1c554c00360800e87003e70804208001d300a0d4806006237c00300831fcf0006b4802c08004bd04223c804846f13c004e205708005808006170033188018080011b07b948802c080064901a65082688da8c000c60851e59000204800c0db1a4007e16152001bca9f8d80092347204001619f248003e0d655c005e2839e001a408006d32bcff8800c6965400044080011b08002cf019739018c08029830006208072,
  0x800fef3ce4908056080037706afb4806008003c70fcde4805e2444280054034ce0001408d8180052dba71c00307df4cc00f6b83578001a0808fb3003fa480a80802aeb00cb7480640903729000054809c080008b08004bd01e235043808000a32c115c811a080006b08000b597a5e101d4290ef8002a080c1c30007bc800e08387f1000068802405a8c00054081669f0000e880fa469b54001a5fec90001203554c00245fffcc00c608023bf06b7b880580800773010e7880440a75c00036030c34006035e90c00040801a3f0087fc80d8080cc9b00018c8006082027500045080440801d950752088034273f6000f038148004d4081fdb30007088020033d28000cd706800006028bf400660f3128006008009fd0899a88138583bf801cc08009c700aaa081fe0815995002ae48008171ae40004019e3c0038b0f5e4000c2b6894002a,
  0x805db900084c8012026ac0008c08007eb003cc8816833b198020a0800bb9004bbc810e7bb09800b208010a31fea8c804e095fe800143b6e0000240801a6900a288804c0800c9d0ae420801201e09c00200803a7902e2d48004141a4400ae01c878002c081714d002b00803a047e14003c08003f10114548048081e0f10004148084080c71b004584801e0800a7b8f49c0801493fef800dc08004c100af20806e02b12c000a01b870009008024bb00c0f0809c08022e5029178830c08008ad001b008056035e6c00820800d1f011670801e0802f11001dc4803e0284c8002408003f1016cd080600e455000eed8bde401ac0800a6100ad0c8012031558001608018df003f84800e080c0f10094d080420803dc102c70481740806401005d4c80e41309fc000c034ec4002a17c110002e080349104cf2c8026080d8ad0006f880288d58f8000c080e377000b408048,
  0x271880016089ce1500005480e02440240358080b3c5002bec803c0a8b43300000c80423940e0007a08029bf000a6c801c1c34dc00300384540042080010101ad308012382884002608000490d3ea0808a0801f1b00151480220800c31005b98802a27c12c002408002694ac6948008212414002e080095f175c80801408367030000e880242bec1000041f6ba800361a80440092080669b00b82882ca080099b1b4a5c83180803e2303e74c801c08000f1080013d05ec7500cc4a27f400ce26ab6801d210b11400a808008f9020154800652f9f8000e08d4fbf00007c80281290b400300800d8501368c80a80b85e40002184958001e14eb1400123001b8001008093f7002628801e0801e17018624800e080b08d006eb08042080005908004690285bd00583ae45c003c08006cd0030cc802608000b30860d880ca08004eb002d848032c655a0026a44299c0214,
  0x34a6c00a008040b70006cc80148aea1c00160800abd00c750805c88d708007201f9f400a2bfd790000a45eebc0072114588001a08009710067ac80167fbe28004208017c900d254800c066b340084bd909c0116080074b0160588016791c040032080539f000a5880f608083e9015ddc80a20302c8046c08006a10a239081e20801ec500377c80a80803a6700131c806a0baf78000c0801981017070805c0803121000d1880c4080457701a0d0808c083143f0000f8805a080022d34160c801608005112a82f8806263d64c004c27e67c0012080c853002b38802402fa9000180814ad9002400802a07752c00b010efdc0022065688002c073ed000160800515007b84806808157c10001ac801e02b5380108100004f7390b8802208011f503a64480020818dcd0003e08078080014b1d2910802e66bf3403500804429002d948142cabb10005c,
  0x8006a106ed84802c451f4c002409d5f2700001481682cf63c0090391604021a311568015215ce4401da2e3220005e0800fef0026dc802408038d5009e9480140809b5100fb5c803ac7e900000c0802a730166c880b008043a9000b68812c1080b0012c0445e800760808f6500141c802c08080210004fc80100805e27004f148074089b24500002c801c024b7c0030be5474001edb3eb8017a029cc401b802a194001601e9d80002080166f000d048030080067908915c8094a8dd7c000e0805579000380817e13599c000608001af08002dd016ff9002a081205b001ecc802499f7a401ce039e40000c5ec09804b02b744800440800ffb0e8e40801e08000e308000e5043a6d00840800851001bc4808e0808df7006de0801401ad28008202a2dc000e03f6b8001808001c9080026900fc99005a11f8ac00523e109000380800c95003ca0801e,
  0x3c70c8005c08f395f000050800a8b536c004e08070bb0007208006055d6400180801ff3001d1c807208015970184808048080341900057080120304d40012080d18002601da34002ed27200001e3824c4006008003c70e25cc80545f62ec005acb48e8001a1126dc02261831980414080cb09000300808a18bb7400200801c0900442480a808009f7034234804c61ee04001ab200d00022026424002c2d8f54002e08032f30607c88002080033b52c81c801c0800bf5009f6c801e08015c5015f608032b5240c003404d094003208005f3019370808a0823c5f00038c80e208060d9006a9881400821b75000238800401c710005a0804ed70004a48036157b90003e080189b004e04806c35415400e20ab288009604b024001879c464003801a2b40006987e80004e0e7ed4001c1f359c0078,
  0xc87444003814ecf4000a03327001882192e002924d0c4c02c4080366d01766483a8168174003c50a984002c08041cb00061c80060c0d18006c09a5589000010805245744c000608216af0003c080020f22ac0024081013300091c8042046db000189fc8c0007008009ef011ee0805a08012b505795480b4080a2d7001fa4800e08017270062c8800429f8e00020080564d004e208078080ba290045b08084abce98002401a1e00040080035907c7a0809c0800611007428803e122ce40030904b140054080468d00dce4802406f22c0234276cd405460817a8b0002988088092db4f000018800c0800841019c80800808002f508004fd00fdf1001002f8b0004409f2a80102080260b00206c80040807a6501731c801a0800c07019028805a02edec0034080033b00c534801e080006706633080480800af109cde0802407cb78009e03431c000a,
  0x2e81d800060861345000094802208fd39d000018805408002770455a080300805551015cc0800203603400420801f490c075880340801c09004470800808000c701cb40809a0800b2300417c803008009430a65cc8066cfdb600062bcddc4006c9d89a4003c2f7c44001e5e8730004008001cd080044f00b7f1003202a94401f234e56800040800337702fc08614075d78001e0802dc7015e3c8022080142f00dc6880383d3e9800640806bbd00906080720316ec0026080013d0206b08028080048b205b608038080127d00223080401283d0000608001af707e7480c00891e8b00003c80960812ac1000f78801208002e3009804803253d3d0001805a380000a0805fcf001c148066080727f0146a0809c0800083080017509a3f9000c3c0450007489df8800220249fc003008002a5d72404803608014750686b880508d981800188e6f880028080098f00f0d88036080492b00b754800c,
  0x973f08002a081e3590000b4800c0804393027324801431ebcc007608019ed095f88800208002390800241016d5d001c14b20c0050959e9400dc0803d2d021e9481c2080002b054ab082a808013670074e081a208000bf0800371017c05018008007450ea2ac803074becc001e0811563002940800232ef54004e168aa00030160fc0000401c8d80014080220300a1b0808897e60000fe08013d90064f480d21000011693fe0800a1e21cc0038080314b032c9c8054080d8730035cc801008039eb0003e480ae08228e30004c88026084ecc001c0800cbb73c734801a0800869008b0080a80802c570006508006082ab5f0000a480a23c64a000a20baeec001c0d8054005a080024b0988508048095760092c08005fb002d28800458a7c000722e1004003208005517f7e188024083f6e5000110802287f51c000e454ab0003008009590234b08058c0564000060810bd7000174800e,
  0x741c0000808005991fd29080cc423e3803c60981ac02f85e03bc0078080067900a3d480080807ca30059148028a0d514005a027318002a01ea1400540800af300591c8008080d8a100097c803408016e5001bb4800e080bbf900063880040804bb30009008048042c3000fe751ff4003c080510d0010ac801084fc6c00140802c39044dd48196080006d1bdde880120927b91000024804a080128f04cbb0800c0824bf50000b88054146290003608079d5015454801eb47cb8006408046a9000420800608023d501fe0c80020800025080024146f2d1000a1585ec009608002ef050af080d22d279c016a61167804b002f7b8007008008bf5ce5d880c60807d450064a4803c0801c45001a4c800808017f50055dc803a08002693096f0805c08025270917f8800a380784001208edd4f000060802a0800449007bfc800e0800511003230807e0add2c01f2695cf00042094bac0022,
  0x82bf6d00028c800a03d56000660800805cd73dc80500f2f6c00040ab12c00080809d2700118c8010a71d5c002c09bfd4002808070190177fc8078019c14001a1fbaf0001e5bc4cc00f466e9ac0002080010f04d038802e0800a2100b9dc800c2690ac001a080035908004a900c6a10046080bbb1000f6c800ec4a9f80066082a12100013c802806038400fe0329e0038a882a94054411e92c002448d02c000608001d3011310800e080b32700136c806a08045ad00114080324072b4004e0804193016340800a08114c500011480020800b9b0b87d880780800b2d0085588036080790100a5bc800c0831679000064803c09f7279000014802808009a30efde4801811847c0030080483d014124802609b870000ca3f5f8003c08011a50027808034076d2800423d271400cc0a1931f00000c80a80808db50003e480140800eb90154848120080fbf300035c8142,
  0x76120005e0800b1103be14805a08004270d515080fc081325b000708825810dad8022e08010fd0033fc83ae0801327011df080020804b59004b7480a04e1cd4005608ea20000660aab4001e086b317000158801211534c0012c8519000300802635020a708006afe8ec0006713248005a0803299001b44805808001252998a48050020854000a035400000c0803edb008778802604598c002208089cf004a58804408002930822d080c0080002f08000efbe6031004c080076d011088803278619c000c08007eb04bc44811a0800ffd5a82a880a8845288000408016f70171f0805aa233cc008041ac64000608003a9618d1080180ca3c000120800049128c0c84500972bc002e080454900096084fe08115e7003324801826bc8c003217617000340579480026080d5670001b480460d0f50003204f69c002820d144002a2c14f8004a,
  0xc5c6400360b3400000c0807033000738803009bf88001208001b100ff3c8120032c6402840800c9d3307648048022fdc009006c16400e8080103f015b948030c90a44012e080010708003f1015861005408005a707922881980802f4b0409a882e00c2dd8001a03256c001c08002d70076ec8008080095f716e0c8070450054002019d794000a080c24b007e788078b141b8009e2b1a1c00060813e000040800cf1001458804808ed4a3000018806008010b11d77988354084900900036080da05f8fc001c0800d21006f2480320800a3d0044b0803cbd71c800c0247fe8005408011050c04f08058082736b00024080080800167025f30804e7f795400067924780024080047f056a4080043443b8004202e464002a08198af000ae080060800a6351c18c8006d91c58002c0801de1006a10809a0362ac002a080074f009a0880a40811a3b0036e08060,
  0x23da8002609969d5000014802a4a1da8006608001d30afa5480300804e4f0327d480480802a9d00484c81b6041ec0019c021168030214c17c0024b6176401de080015d010500800c08006cd023208802c0da69000ba08646eb000064808e080dd5300060080020811ccf00254c803608ee11d00001080040904d29000018807e0812d7300179480d4052e04003a065bb0007e02ee240006374cb8000201dddc0010bf094c0036080012508002e302e6390014080035b083750808a37d41c01b0080f42100627481e60804d95001f3080fc0808c5300b97882be0800bf51982e4802808004455839ec80620566f8002208001bb08003c700c05500a80801da5058e0c80060649980068080051b10fe68809408044a1005730804e02cf34000608011a50068b8801409a280001c17db88007a79cf6c004c02934c0018059f7c00360801d69045360805608100e10005cc8004,
  0x8767bc02160800fe90011a0820008003a9007ee0802a3debd4006c96f85c003a0821c8300030080de08001991338b480260410d800060803a4b0285c4804041def40036080040f04aa00802a081452100072c8050081594d0000c4809c080a5c10041b481423c2430001a08000df0146b48018087a8400121517d8000a080f779000a14809608c6b800200aeff800482c115800a60b8bb400306940d40072183c48000c088c6c9000030806008000bf04cb308036080738d0137ac811c0612340208080010f02af5482e43641cc025e01e1a80004086e11900003080181dc0a000660800a7b002e7480bc083c2590004dc803c41fd04001c236e14007a0802501099da8801c3ad7c0004e080673f0006b4801465970400900804be90292dc805803e364002a151518001e0bc36400a2080008bcd4b08800808005f3ab47c880a0,
  0x81159300047480022413e800640800ac1003330818608008ad00363c80b4080067908008230033fd0056080094309d8b080528e74fc00fe080179500b15080900801ef700365080280802d9d09ea608002080049303d34c815404868401ee08236570001a8804e080247f001ed480240cfbe4003c27fc1c004608e50270000308074035b180094c2a120001a1ded0c001609a740006e08002a505602c804e37c748007c080074f23397081280800371080051b00bc01010085260002e208028d500b904805c026014000608317ab0002f880400a180800307a83380038db69c80010021c18000e37f0940082024fd800c0080006103ce88803c08004c10674d0806e082605300080c83b80802263089514804408005fb0103c48012728e88000613b20c00424ab4d8003633a9e4001e0800e590199c0801c08001b70998e8801208053230010a4800e2c991800be,
  0xc80bc032a0800a75213a2880100802345000648803c0211e000209638e0012603e6cc001c5caa5c00060848361000090802a08012370267b480fe0fa240012602e06c026e085216300007880200800fd3006aa88024081580f0005308028080321702b440805408006a3bfc1a8801e42303c003e01de6000ee085b0030000e4803e20606801902362c800d204380c00240802c3903447c82700bdc6c002c6d250c001008003772fc124803208b6c1700004081121a5a1c005601b1d0003602ad6c000a080004319daf0803808001c108002cf01dc010010080062f006ae080aa093b5c00521619e800ec05b3f0019208025b1008804819e080fc9b004550815a08000e304778480720800d87012ca880080834cff000128802e024da400b608014a1003d40807c0a588800300416e80014057a4000120806d2500178480186618d40268,
  0x20ed04001a24aac8001808720350001d8834c01a7f0044086be10000a04b7bc000e0801a2f01aba0802e022e840012080a40f0002a0802cb729c8002a1f11ec001c0802f83000bac802440afdc0002086481f00005080a8085ef8b00022080404b7e600006080974900027c805a0805abb0040e0803803bf300022020a84000e08f0dc90000108010a8d7100032080033d004f3480400803d4300bab48146ad0c8003b28bc47c00240801e1300146480863d2ba80076080012509165c8272201cf800404e0918009c0819907001440818608188ef00054c802a08000496ba4e0800e6d0e2c0030437c14004811639c0006064bb80034080358f000ba08012100001d37797c800808008ad1b356c800a15a4b800020800035080019906f11d001e30a318005a08024df00141480ac080007f08001911aa4bd008a08001190ac968802a08011a500b274808c,
  0x8048cd0005c482ea0800b510043408024024fb8001808000c1016fd8800a1332cc0024080006d06b274802608432d900026080700822c210012c0836e0ceac401b00801c0900259481741af74400282520e4001e080011b01be10801a08010f102c174800a0808f1d00055880660800a970022ec800e0804faf000860804c080dae9002d78801817f80800320802db3087484811494807c0016080277700d860801e1b749400440a1be4001c0807219002e14809603b6b80018080025100c888803c054810003008033b903cff0808c080683f00183880cc08003f5037a80802e080224b000ce4846a080227f00ae10821c6f957800b20811461000bdc8086a92de800340800e6b64824080800800083021f4080580801993004fb080300811b370013508014080433900cb78812c376eb0002e08001eb08002410796d500120811227000f90800208008290083d4804008005cb0054fc8038080217d07c6f480760800dff0093f08042,
  0x1cb9180084080008b08aae081021598f40050192f8c007e080068508378080220800f0b035f7c84440800b151a0ed481b802611400720802c3900062080b8080016f4ea59080328d4e44005808085630056f480020802e5700b90880820800f9500122480263e208800cc49eb90009a124284001e0c1f80001e676824000c0800065080008323ec2d0044080019102516c805427f154006408e85e50000248048080051b06fe9480a808000290ce1fc803e03e9d800540676d0003608243af00012480d808021850085b4809c0af6c400a0087a221000024809c7151c401920393c0015e080103900352c823202eb60028405b7f800102fd498001a0806ceb00251c801ea43378004608006830021fc80360427500086080115900d2d4805a080044306f7f080220c249c0096b608e00006080be7f0002c4807e1cba080080084cb800e2,
  0x80130d00120c803c08a5ac00bc291a9c00165322a80096080037388b42c801801ffbc0024181884000c0273cc001e081f73300072080de09312c0036961188002c080041931c7e0802e081a3bd000204800c0801ff300288c803e3585d0001c030a98000e0813f9900220c803c089520700001c82d60800fa1152368800c43e3e006cc0968a8003a080a301004bb4802c090e540064097954300000c801801e684002038d52400460803437002238800c3d0b60002408493cf00004880320802c770068b480240830be90001348004080035f02e2b48006080419301f6c880062b2d5c008a0accc800060804e5f01df7c800e6994f000040802a89001698817a080c2d500012c80025dfb5000060803325000494800a08005f321c03080500aae7000040807ced0076c880e608000490800277065e250070975ef400e0081aa550000bc80841467d40016,
  0x3bf58001e080219511ebcc8030079a04041a080092b004308801e08061090003fc8066069300008c022a4800060815d490003a4800cca9d74000c08003df00a2d4800c3fc8cc005406ee540040085725f00008480de319f5001341ef328036c08022730469f080060e1914001024ac5c00020800761001e40807e0805471004cb4802a08001af016670803408003e504ad4880600598980056080035508003b3005ced00281f2ef4002681788000ac01ea380068b47b5800240e57f0002808039fb034740801210000c50f009c801e0ad820005a0800fd103749480500807eb9008374829a07cac802163ee0ac001608007db027a80801e0800dff00147c804e081d111001878806208000c1093ecc800a080050bc412b0806c08026f5095148802437545000120802fcf0059dc80ba0800e57001ed881880803481032ed880fc0800137080026908ccb10012ae430400dc,
  0x8009c70053e8803008003d70ca72880a242741c00120800b9358d3a080c0099de0003002e08000c006270000e003154000580ce61000262c7cac003a2d7a7000360661bc000c77ab340032080084100a47882342f0d80019e08001014bfd7c811e0634080138042a6800540800067080007116443100a818ae60000c2af168001a080006711cccc80640800427226e9c8020085ca2f000274801208032b3042f68801809a6a8003a0802f810005ac801a54d4500070080075101671080d203ba2401a614588002762685dc022e08001cf0b45c8801608051a300372c807e0801d7d0a68f080140800269009058801608000ef01ba44803e05ee4000640800fe9104d78806e0804625002024802e935640000c08001010800119163399002c080199702e4908058087eb29000060800823087000280ab54000e008008dd005800802808051cb0052b0806c,
  0x1776a8006608002c5011784802c0283640478433f5c006c0490d400ae0dbbd0006cd301e800200e762800060805ced0002e480160806a7b00cd80800808008bd028a50802a0813969002a748012080202700584880b408049d30018108148082913d00060080600800e2f58be40806e04c45c007e0800043041a28803a0ae7ec00a202dc3000e40800fef001b4880240812725002520801408036230523b8801057c3a8000c080167505e8c0805c12f718002e080016f36881480b60800b030406c081501a94e0023a2cb534011408032b701982c813216a12001ba08059890007ec80c6080078d00f96080300e58c00074682af80012082159b00047c806c08002bd010324801201edb80004080023308003290182710044080008304d008801604814400a20801afb20ae5880240801d41005730802c04f2c800580c70680008053c7800e401ea900034,
  0x8409dc0016080017b6494e8802c16aba0003630c3ec00180803b2d000efc8010a15d0400240a302c009c0800139080067901898500c20803173008c20807e0800e7d0bad9c804e146708012408001f3246300805ccf4e580120248fd801cc0801fd308b830801e08022a305553c802a0803f4100cae0809c08002b3040578801807f668001e0a9c5c004404a36c008e08072f50035b8814a08030fd0009e480ba221f70000e97f4bc0088080006b0c7d64801a080050b1bf550803a02b77c017a0b75e800a279eccc002401e00c009208ea8fb000068807808303bf000428809008009850129988018142f88001c080017508001af0e1961001821c210003202465c0006080006508000e926840100c0078b80008a082578f00058c805a0800b6fa6fa188078080432701d12880360805e9f00029c801e082da03000160801008006fb0eb50080de0ccd2c00920842d2d0001a08004,
  0x217054003a242c2800d2080037700666c800803f284007208006ad1002e081680800de51ed9f081f008006a323025081568a440403e66cfce80064c00b10003808005997c2dc080124e3b84000c1292840024064e74001c08001fd0df4ac805408092a1000dec8080035494001c08016eb0062c48002080008b1405a0801801c730003a0802c5707958480d208060f5000dc8801a44df4c000465586c006c080f2f900012c80cc08220c100018c80680800377017dc4820a086f23300002881a20805b2b0002f4806002091c0014081ed3f0007f4806c134bb401ec081e5570001e48202080d3a50011e8801408379730004c08010080072702c9a0801208002ef00ae0c800608051df026730805c054f38002208087b300020480b0080046343c3e48048d4bc4c008208016550a9200801e080028100894c805a08002a519e7b081fa08b2b8900009480fa0498d8021608001b7513e9480ec,
  0x8130450000fc80ba0802f750010b08026022174008a52607001a408aebb30000c8805a05ce7c005e078a08007209128c7000024807e08019fd021fa880aa0800ac13676b4803a0800d4f093a50800c04fba80050426b3800066c866c001616ffe0006c0a4e98002008003a913cf488010080189d000948803608002518f958c810e0800301008a608494720638007608001a57e81fc80201c07d400043ec88c002cc43b74003a0e611800c608040a300b40c804a10000350f90688088080032b06b1a8801408001af3f31a08070080004308002d70f9d8100146c67180072026ccc00600800407cbd34c807802ba84009408942fb0000248018057edc00c662b560003208007bb27f754800c01b95c004208007db00c560800c02fd280034d87860001208013692aea5480681542f40010082dac002a080f5b70003a880200802cff000d8880c6,
  0x800251007b98802860d99801a60addbc01b003305c00e4167fe400100810f33000a4480020800e21009bf08022d13d0c001a0800d2d3daa688054072eb0003a0800d8503addc81c8b3808c005a080017b0bdd6880a20801115001824801836393c00a80873691000084800813f0c400340d899c005c081a4e30000c480060807e290004d8805459c7d0003628460c00101001c400440a999c065a0212f8007801e5d80036080d4f50002d4802eac1e5000240807c73001c68801408412c9000080803a080589700dd4c80ec0800593008bfc81ea3d8c60000ccbdc48006e116d2c002a1019d8001203203c003a020e8000c082d700002a08001df080021d012655008a08098050035e88072080076d20fafc805008016690012bc801008004450074f480780800821001b6c8066093cf15000018804ed3ec6c000803dc940064,
  0x47f00004050e980005a080019903444c802408001f30bb2e480600802383030714802a303330001a5494ac01da080102b0206a8826409dcc0000407c3c80018080006d318d3880081bb9f8008408006f13cac7080d2065e9c053ab31c580016048654000608001f31ff7a0800c1cf18800080824235000088806a09ecc400060405d8001e688fbc004a03a528002e08156f1001a0480122ec2480024504780000608029a7001c5c8014080dabd0033a48016084364b000060801273aba4001402065c003ccdbbbc00be1892a002002ce72000d008098a7008ac0801806ce10004a3d3bec000601f5700058020ac000388baef000884ce0c00012100004f080011902dbad004208042e3003078801808149ef002c28804e08006df014e7480e6582500003a086d4d700005480380801b3b004d548222,
  0x8010bb00236481040803af300044c80280800fbb13707c808008a7ac00e80800107a3398c806ea5b1580022031c8c003c080079d002d9c80506ae29c007e0801723009650804e12630400fa080042d33c4e081680801faf0472b083b608038e30283b480c008235cf0000dc800a19ccb000540802ba90195d880080596980048080229d0016b88004080085909d68080c80811be7000f10809a049f7400ec061bc401180800e7d00de9c80420749100044080b91d001f78802a082f1d300020c803a080007f131a6080a8080010108006b9011a31005a180001f0a959c8026080044faa4130800a53cde4010a08000b308000e50b0579001e08ccadb00001c80300b9a74001c0802fb301a0048018a087440024213c84007808009fd0044ac801884a7f40050080008908000bf01f4550040088ab8f00006c84520a2a7fd00000881b44206300018080092f0b1d20800e080067900f1e4800401d34c00200b9a129000004801e,
  0x51adc003425fa04001e0803659001908800e0814d37000b14808208000b502f838801ab4ce2400420800bc3009fb0807c0912d800362a2d0c00c8080014b08007cd01051501c60801d350010b0835a029004006609297000800802bfd007670805434e84800185cbb0801e408000fb030990809e60da9c003a08097b7001ec0802c080c091007a4880120311b4009a08021fb021c30815842ea2000160801567000a8c801408bdf1d000014802a080427d002078807e5d9e3c00240806539005024813008019450066fc805632d0f80010080341901fba8802608924ad00004c803413f86c0044084a0c01a8080fa1300453c830c09bdd2d00000c823008703b700019480100807f330009cc804a08004271174d0802a080534b0017a480b80803611010df4801a082c76b000548806a080d52300012c804a080059500cef0801229faec009c082312300029c80220804c1b0021908038086e66900016080ca,
  0x27174007457817c00ea08016af001b988012048af4002a080017b01486080f40802d070544088006aa7c0c0044102ab4015c1385e40046144060000245800c0066092ad0004e08000e508003cb01db0500d208299f3000070844a08b75400e808247a30006e4800601afa001be0c91f59000004801c262704003e08001df013e50809a0d13f40014080faab005fe480400801a2301050c80060801d87001b78802a0a1f040018087969d0000cc803208015cd00ba20802822947000686a06c0005a55e9a4008208009fd005b9880980806e17009998803a080083f0d53fc800e08003f590563881fc080ecb90002d080e00236f0039c087ba850000b880d808020ab07c8c880c40800dff00ee20800225e32c008808017b30017f4806008000df0168cc81440800065080015d08ffc500480809f7700030c802a0f3c60000808003f102fe908048085e453000040803c026d28001e,
  0x72ba00018778d10001208022870156fc803c089b8c007a08068630002208046263de406d4023df401ea080b3a50002e880260aa3fc0018080443b0009348012036668000c08002e31151e08004033f48001a0f2734000a0800e7d00897080860378a400480daa34001208020e70057b0802e08012790034d4801e0cac68008a883d6400120800335032a008048083b6a700009080240803daf0029588048c92778002a092f34100000c80626e4880000c098ba8000a08001cf013e3c80c60803f3b000438803cbd9390002a0800025561e9480600838fcf0000fc808c08000e302195c857404b9540128074aa40016080002b09414080320249440064070f14017a08001cf00c8a08008086db170000b08004080029500b718800c0801a87157fb08036041bd400320803a51007160801093d68000300802683001560802a120e04003c,
  0x800a633b19788014084fe79000290800a080004f0744fc809c0805aa900e16c80663d9ed8000e08024d900d0c4807608010bb017a90807e021fcc004208002c516c5f08024614568002a0802bf307553480ec03d00c006a08023c911f3e8801866b7d8001e0800e4b075d5c801e592f20000e080041b00c3a481aa342fd000520823bcf000b04802a0802267019428803801f5e800420f68cc004e083152f000818800a0801ead000b94801e1a8ed8009c28d220024e077b9404b61472480024497870003c02e388000c080004f08001cf0b2b81001c04792800720800557013d34803208003d7116e008004080df99001ed8803608001190935ac80300863a9f00012c800c21b91c000808fa0bd000014800a20b4d0001408750230000c8801c08002771432b080d40803001000e38800a080521f000384800217f05000640606d800f87ca49800a20803bb700a9e4803a,
  0x800065025b48803008009a3001e48803201e2240010080041b0037bc805a08005090800565009541006c080006108000df02a1f90030080069d460b188054345d20009e0e39140064080fe4b00057c803008028db0007448018687684005635a7a00124080493d0383b880ec0857199000080817251fd5c062cb09f44000c080e46d00215c800c927b4400280c591c00321be120001008009350147c0801a0a838c0042080313900192880660438c40042078bc80034080325d000870810e0800161025d64800c080114501d5a4806003c09c000208000a7080011b1955c900045cbd1000263a5244001e9dc6a800067e85b400040801f3914a84c80620532f0003408022e5085b78805a01f674003008009eb1af874804e08005f3006588811a080025114c54480fe0b2063500000880e40800ffb00376081b60825ca3000d84833608008a595fc7881d4029860001e08017a515151c8106,
  0xba55c0005808003f105b11082b802e2600056080446f0108f4804208001bb00c2b0801e080033b004cf4803a08023c50090c0808608090af0012bc8012c66d300018099fe0003608006f72208f48042d7e19000120dd4ec0042a226680018c34a48003c631a200094080031d00868882a0080ba2900ab4880621a192c000c080159b000ff4801208028610e84188136080159102c1b480260800251011f008018081a7e50000b0800a7997f4003c0801d8913a9dc8006083d097000048803c023ac0001a086abf500010c8204366bcc00340805a1100123c803c080019108008bd008cf5003208045610245c080100800833057060803808361db000350824c0804393003f6880a80b71d803ea53284c002a08000a308001c90c00e100040810f69000228800608001cf022374801860a0bc00920800049080036d034d390028089aa81000018810a06b29c004e0800e950483f8800a0800ffd00150c80540802fe7047d0c8012,
  0x1542c800183f7f18003c15adf0000a080041b0ab2dc80140803071002174801c0801a69044a84804a08067030061e880300800b3f8cd328804e533c0c003a6a46e800cc527a0000263df5a4003a08003710324c0802c080049d03b8b880421a443c00ac080124701ded480f2a5a44803f408001513f1a4080d80800a93123bd080dab14244004c9e385c01dc04d1d4008a0845b170000f8807c080001f3dae8080020801f91013fe4803a2aa458011008097b100062880d6080019908002390291550018037b9c0006080064d119d00803608000fb01f16480020d22f0006008018d10b23908012080189d04e92c805ab55a88004808000891752c880520da34c00664814b803de080199300b3ac802c08004eb007a9c8054622cf400fc08008a5176e3c80460800eb10133c8800e080232f0015c4801e080ed550007a0801667553400e49730a4000608016e10211208050,
  0x8105e900598081720808a850057cc807a04d0f8002208006f703a1ac802c08001f70109e4801e029ed000d2080016f00b3cc819e09224e5000010800608000ef08f39c80161c80180012080060777c79c8006772908001808009230019088066080024b3fda7c837208caf87000018805c01975002f204391400385ca874005a8b19680028c0fa68004e082308d0006248012080074553392880d2b6d21c00200424f401180804d9b008bd480300800bcf4acc34801e080006d05c9b881b008079f7003468800808027b9029d88801c080016f08001fd01b181002a4c845c0008080029308dcec801e93b360002a08044bf000dac801808005fb7e3d648012c1ad3800a60264b400200800e6b005ec480d20800233080028701524901c016282804440807019002d0080c008001b1017280808c250b6800480800b11014af88022080141b00f7d48032080019900a250802e02906400060bdc180008,
  0x9227bf00001080286c64e0001e3153540038080028d08002ab0456dd00040f67a4008c08001c107614481d429667400e20800a670015a88540080007144b9688006d6b0e4002408003f525f0d48014080038f022d5480280832d9b0000cc8014125a74004c0800c95007cec807283c5f800180801529001458806899ccb8001208279cb000104804808014b10028f4803a080098f225330803005df9000540801327001f98805c080017f015f50804608002770b559c806c0808fc9001aac803e301bd0004208012b300625c800c08089db011534803c080078b00bbcc808a080006b08000b32742c90046081bfa70006cc803208010b1018718800408012fd036db0801e0805ced0002ac80aa08017e9085540803a08264970000e484e2080b56f002ae8800a080857b006ffc8012269a30001424ecf80016083d3c003e0801949019d80801c08029a700cb5880aa09d032900001c802e08037a904fae8800c0800d2d018d80806203e264001e,
  0x8051470007848696085b50d0000b880840bc2f000340941b8000c40395000129c5334001a080109d358028802e27689400260803c850004d0803c0802ce1000788801c08000830800293022ce1005c0809b770004b8801208024dd00346c8028080004f080022d24f57d00140800935035e1c80180800f67071eb4801c35b494001e0837b650000488008447488001e080468d0003d480220800dd300aea88090080042d7e2f8880aa080cf5500275c8004309bf4004e080003d0d674080cc08008a502f3e88054c45d800054bfed2802ae3fa68403e2d282080272083438d0001dc800608005a70051f8801c3e9790008c3366c8001c01a040000808003a10ad8d0804608006530038c4800c080050b006054805c221284000c086c41f00004c800a08006cd04f72880260807fcd0005448042080150b00833880160802ff500d6ec805401a454001eb80c08006e658e1c0006193a200018,
  0x5827680012108abc00d20800e5d00b7608024080005308000df045c49001808104f90051a880260a2cec005e0802069001b60802c080062b0024588034080d48d00276080261222f4002a0800053042400804e081195300018480160810489000438801e08019ab0025bc80261302d000780eb940001e04582c00280801e4f003d1480b0080dc9d0013fc81660817437000c18812008001e70144d8829608096d300169c84900804e400200800185013b1c800c413b6c002802769c000808004a93b10948060083eb210004cc80642892e400c008000650277a48018081a5a5000a5c803c080251901ef2480380896d2100008c803cd5b1140016080290300c900801a259aec001608022bd006ea08062318b14001e0802d1d005720802808061930068708018080016f1abb6080020803b530006c4813608031ff096bd081f22839d4001a08003cb1090d8803c080096b17f4e0803c0801ad50058b880240800251023720804e,
  0x38000037bf554808602158000762bf2b40002080017b08001cf015a710006b9419c007c0801f1b00075c802432ac9c00d8d75434000e0801fbb004b388024080032b05185084c201dcec022e080006102aad082647d13080028021f18002a22a18400244c9bcc0018c0f054003c08000df015e4c804e33fb28001208051cb002d3c8018aae554001408021f500179c800acb5518001e0810f0d0004a4806c01c8e4001e080418001208026ad0486fc800209c194100001080d808000434e45e0801008011f506d980801a08116c30004c480222cf118000e083e33f00041c8010094411b00000c80240800a630af3d48026d517d80064080101f002d30800c0804f25004218805a051144003c0804e67005e748044023e7c004008015051bf18c80aa0802da90007708214152d480470c0528800180bc03802d0082e6090001a880060ea2540022,
  0x800125462960801e0814afb000f84800c0371dc0050080023b04de94861875da5c004c232404001e0800851286f68803e0801eef16b86c80100803749000c9c808c07777402dc08037a900080c801643a7f00024080019105b75880480830acd0009d880260800d0307d49480540b89209000004802409f1e40028088ad33000024800c21deb4000e71bd98004c1022a00054080013d7be2c880240800617046f50803c08eb4800c60800f0d651924800c080232701db1480082d082c00825ea1c0000c083bf39000348800c08001192e07108048080193103c6008054080472902af18803e01fd7400363f6770002408000f104aa8880526c486c00d2028ce00096092d87700002480de9ef23801bc39b580009c368778042822e308000c101da000280b2e30004e08000fb08b554805c084d63f0002bc801e363800001e11240c001c,
  0x801159001ea4809405feec00c008018d9002fc4813808180a9000c3c80503ccdfc0036080326f05375880360801d090007dc80120802fdd00e3a880940824583000150802a1c794c0012080203301c248804208014990add84802c08c4a5700003480400801777003204804808050e300e37c8012080042d526308801a080c42d002354802208007db262350812008003f1174d50809808002c51cc4c0827c08006cd01688883ea0800b8d88b10c81860360880016080c6850006b4803e0466c000c40837ee5000258801e0841bb500047480308265b400020803be3004b28801608047ed00116480060800269044ee080180820e790015f080240d5978006655cb0c00960800259b894d0803e0f7504003a0537000018658f500014926728000a080669b00048c803c1eacec000e08002a1274a0080280800c310169b08018080025708003d7007381001408009ebd2a298804208001f300eabc802a0817a37002080800408003730148f8806c,
  0x800cb500176880060801f7b0a0ebc802a0801025017bd8805408011d101a140802e080006708334c80a208009d9006a2083de08003e522e3e48026080baa10001b880a80809b450001e8806a3aa85c004208000b308caf0806c0733f80050adba08002a0800985d6665480040811b810002c48080080a3b7001bec8016080397d009e10802608056150047ec807e080024101e7d8800a08070f90095dc80d827cf6c001e0800eed003ee880320a431400460800d2d0238f880500801a89005a38829a080008bb7fb24805ea7d558008008005990051388042d0ea64001e0803afd002098801e0806e89009d54809cbb1824000a65ca60005008961ed0000408210841c600012095c2cb0000148136080012501fd10803c08000950250f88044150cb00054081a91b0013e8800c08003fb0d06d080040292c8009691bda4005408030bf002b8c803008000a7018894806c080062f012504807a376a18044e07b0240050,
  0x490c8001a08003b93e402c800c08004cf004154800a7c02480020080c917007b08801c01ab50004e08026ef00ea2480300818b5700009c801e0800071053c588098062228000a08025b100ec048030080092b042084842608027b301cbd880180800f95001c08800808052430006c8806008e476f00006882fa080041b003764804679849800140800a6303fd40800404420800140b7130009a1c17e40006080013d016c5081020c33b4007e08016bd0032108002080badd00193c80fc0863ded000074801c0802d43000744800808030e505c7bc800a605c5801040b501000280803a001a60801a3500961482642adfe40010080032b0800827006ce5007208007c9093a3880b00802681044c388028394308001e08001a315fe1c80029b3d68002a0800065080006706570500ee0800755168528844a10ec0c0032083f03d0004d08004080005307927880021c6f1c002e080041900c0a8800e0504140012,
  0x800829005c0080722a35bc001008029ab062e748008431b340060090e11500004c80a60802e0703fea082480801edd00a6d080180802b7b000b20805808008f9020c1080140800dcd2e6aa88070080139f00163880980800455012d2880421410a405be367478001c0800e7d004500803803271000a6026d540030049c7400241fa82c00420e305800440800c910017908036d0d9d4003a080009d080049d02c791002c080001f080013d10406900462b770c005a085b1800080801e4d0023a88012080002908000e51905dd00540800cbb0c7c6c803a080555b017748800c087b83f000030808c056968003a08001855a17f480e403753c0054080114706aa4c82540801b47001cac850a080766f011a08802a1b7834003401ccec00868b5c10000410dc28001208000590497648030081aad30004148086080059f002d0880b408001b7022070801c080db6b006f18801e080148d004614809606b0d00054,
  0x19c274003601fb100082082ec130001ec801803aeb400020371680028080586f001d88800c0800c95035a30804817e98000420800e090daa84802a0dd958000808007cd34956880a80e1da800d20bcc71b000004801e08004bd3db9e880040807e29000c60800808228830007d0803401c96800060825e010009cc800e0803b590199408028022410001e09d3ba500000c806008001a500b94c807e06b4d8002c04c060000408014b70014e88092080087109acc4800a0800455016fe080b0047980001c08016e50262388008080ddbf0014c883b808001d301201883ae0800abd8181e480b01ee1dc00580802225009ffc80320d7f680022080094303cbac801a12da800004080215b00a99880085270d8005491fcc0006006e50000300800283bd99e080340824de50001688014080e807006310804e0874cc00360743f8003a0801e95000f3c801437931c0036,
  0xa8c55c0018080d7a7000a34802a0800e0904f1e0801804499000160800ae7008fac80c624b748000c1afd60003c080025925c5d880620803d6f012ff4803c02aaac0034080080500a8fc8030041394007a0800b9367c87080be039fe400aa0800b9b0bbb2083546d07f8001005c17805fa080227f000f0c800c080759701467c802a46be8800487ed968006c1c34d00014080524b019c188010080026500fb2880320802c2f006adc8070080021d249654800e080022d357148801e0d727c00189d67fc001008029a7000a2c8006080025100de30800808108af000700800c080b07b0001b8808a0803aa500100c801817b96c001c08004fd05706c80540aa32cf00000c80360805551001698801808021b300073880060569940018249eac002a022338001a0801cf9008714801229ddc0002a08029ed004b6480a80820d6b000c2c868a9c48f8019c0800595004b90801a,
  0x1f9fb4008a1a0fb0013c08003cb04ef18803008068630005b8802a2b1ea40036080090527b6e8800e1e09440034079efc0006080123100610880aa0800a67082d0c83641420d400240ff4d40026641558004608029f3003dd480503e459c00e40800a8b01156c81620f3400004608173f3001164803008005030039848024080c2cf00266480680803437011a8c802e0802029000de0801e0276240024080038b0800445005c65005a4853880140094dc80042bcd0f4005a027f1000d0084acff000090802a0801393007fbc803e019c4000a205d35c0010080083300990c800224fad8002e0802e3f00195c80560800aab00a27080ee080501d03b06485fc09a7440054a4eeec002a02cb000016073fbc004408011c300530c80222437c800180196c800ae0378b40060080283d019e0c8048080041baad804803c0568740008,
  0x2ed2dc006008e79e300001c80640800233080070900c9e500360806901001308803003f6d80020028d080232031014036c080348b000bf483180800cbb7f322481980394a4003623adb00012080025900a05c801a0637a8007e0d24fc000408092ab00d19480320993500018b5b1600006d1c2cc00526f8970000e16b2540010084d8b10000b48008033e5c00240882b0700005c805a0812bed002608801e125d740004191c7c005099aeac014e08043b50045a880e403d860002c084a48001284411400300801499008ffc80b403baec00222eb5e8008605a6bc00c4080040f1031f4808008278810001b480ba0800757002ef084f03031500024080055709aea8800652f6140032079648009602cfe40006080029508003f100d34100580802ee700e8b080361011540024080363700399c802024e834003c,
  0x84247400640813edd00110480de1eea480210732ca80048165258016e02916c00687a79a4001c08065ff00131480300800b1501a6948044076414007e080002f23cb00806c0805047000748806c28e1f0005e080ca75002fac801a0803d43047ea080180800abd006f508018081546d000200805208008e9533bbc8224327cac01c839157c0006cc2f18006c08001df08cda0806a084b64008610f1c0002808005cf2b1910800e06472c00120afcd000280804aef01da6080620801a7b065174809608009774f091080600d753000a80800fbb21b9e0817806cc9001f408011e749401880224d18c4003e21dc18000608001c90414ec805810ffec001e8fd330002408037a300a54880320800745049fb4801008f769900003c803208001eb05d3e08004679428009c0813b950005a080080586700028589980003e13e6c4000c,
  0x823a8b000d648006080039703a5d0804c0cb418001eb3a144009c080003b7e8d6c80020db860003c01f8b800a6cb80ec000e7ccd0000b465bd98002a1236140004080e969000b94803227f72800060800e1d0403b480a8080017fd41adc80a60800e71025ef08362020adc018a087b3370000d881080803d2d005c2880500df178004605b65c0014081b7cd00010c800c4cc90c003a0800dd50d2f48801a080c7ff00875c80662980d800a808148d50017c88154080c7f9000d5080180879c0003e06316c006408007516bb20c80ce080095900f82080fc0673e800120804c15002a1c80360805a01001348800408000a701701080320859a67000124801608089630003c080f00800175013ce08032080006d08000ad03828501fc08010fd31e774805a080336701cd1080aa08001d395f15c805408155d50000ec807026b64400060805363001ba88078080007102fe688036080788b0002ac8008,
  0x480f8c00101c047c000e071ea0002e08334c10003cc802c08109790028c4802264d628003c5da170002a080161b06ce34805043328c0046783d50007204a2d40048080060d00344480181a019c00b408c2ec3000024800e0b4c08b00000880b808009a302ac4882d211a43c00360801aad001c28801808011d14953288408081a25b00009880720800c0b1b7f34800c044fd40022225e280024080010102d3c080a8028770000601d5a4006c080e767000174800607bf0000a4142a48003a40ce3c001e02875800501338c80046080009d05c97c80180815119000114802608005cf026c2080b268b71c002c080031301f1b480f60832a8900039883e82f4a6802c6080116f0464ec80460804859000690800e5f8664002208038c900cf908036082e79f00006c801a0843ba30000b0801e128e6c005208002831a8470807206ddac0008,
  0x80445300e2108060080e243000190803c08006ad1dc10880408a3468006e0800a670593cc8010080059320c7cc805408010af02298c848626d55800f22e51ac00422be580003a0802be7012f24803c08021c100e0ac8032063850003408024dd001f6881ce080082304c044828808013df00524480080803fe900226c801805acd4001208095cf000b18801cd81980001a0803c85001e4480362239600018080179b010190803c081a3bd000188801c24ea0000507bff20005465d47800240800ae50612b080220506dc0008082a67300037c803a07dd48000c237a5000320675040016290d00001808eccbf000030808608083330004cc842c080018d148b4c80223f3cd80068080230b02444880a008000c501aaa88362080f20900010c801008001a301c85480180800095080028103ebbd002c116be4009c049d0c004208001610800277089ad1000a08011050425f4805c0801c4500ca548024,
  0x8c59f5000018810a219004002808001c9273edc812808026dd08134481a20801237010290810a09118f500001c829805dedc019408003d1080042500c44d00c6080e1f7006ec88190117858002a03d17c002046000c00460800c071f5e5880a4c03b5000340f0d98001e0800eef00198c803e04eef0000a080085908fbd480920801b4107ad6880060800371102cec801c0892a400200815a0d00244c808808965e300003c806801c5ec007c02910c010a0ee67801ae8365a401620800833123c1881f4023da00046080901700042c805608000e9080017529a5390006106cc4002808000a7017ebc8030080649300156c800e681fd0004208010c1052d7480c471043c00e40802a6d01b27c82241f51e4003a05c880002a083d62d0001a4804a25eb48000608002410072c4803a0f5ef8001e5c532c000c08004550c46bc8008ce380c006a2000a000c8,
  0x80b6330006a880840800cfb45e520806e2f9b1c000a5a04b00018080028103c540807e08027c1001e3c8036080060700d848805408002b3023b50803206a63c00a21583f80202038f1c00243154d4007a8252d800420c55cc0024080285b00487c805e08004451590c0801a16301c00226eee18002417a900006207deac0030080114503f4948012163828000a080623b000624804802cd6c012e1a76b8002a081a3b9000bbc8168080b9f900088c813c0800047129ef48030025f1400d20800a7b00346880240801a4d018690804e08008150151148258790e2404fe08011c3000d9880140829600054249998000697174c000c0c8ca4001208003df00f7d0800c326c0800100801c45003798804a01ab0c0034081b295000cfc804a080238f001b2880240823b8d0002608010052bc0005a0824bf500012c800c0800469274f748006,
  0x9882ec01ae0808ad70013f88240726d0800fc0726f0006801cf60000408075eb002cb880500a3e3c90000088018084fe8b00027880481cba5800220800fa307386c802c07793c000636acd0007201f7bc00168436c0001a081598f001a2c801e0803a15017a70800a08157c10033cc80020803fd3006cc880d00811f630043f8802c7c5d4000c608017b3002fcc80309f4f84030c0806a6700e43481f20802b6f000ec8801608406db000294802a561a68000603a374002a120a9800020800713171e448078080028300f5a4807008001070422f48078080259301491c80920801c2d071ed0824608171df0000c480700627fc00f804668400460800d2d2515388038080366b000bc8805a080316d00061480fa1456b0001809a7a0003008002690ba180800c1d65380044080346d0105e0801e08007cd04269484ba08000fb30c4b0805402c4d80014080049d130660807c,
  0x500f88003e244a0c05b80803f0b001d8483062e0c300016080160724a7c4800806736400460800905003468803c049770006029ca3000208f23700034410ef80014080cf650001a0803c6a19c8001c0784b00020bad3100006080363b02e5c4800a1568d0002c20831800162450dc0036051a20004267fcec00240800cc70a38cc803c0724d4004808007cd02d264802a0802e5b0a0ea88014025cd000045d4ab800360820ee700024c802a080023901ee28801e08053b900081c806208b88950000688010080014b00e4a880060e5e3c00062b7cd00036081f09d000f6c8042080a04f001fe08014080abd3000398800c08038d703d4e0800aa2564c00780800ab512e154801e069420030c37fa5800da08000c508001f3061b350016029d4800240807901008760801e15227400b60808fef001fb880ee100344002c,
  0x1e15fc00020800b232ecc30804c0800cbb00bdd880d20800bb701a34c8320b6ca74003408030d700c4748012061d28004a08005a708365c803002af1400bea226e800aa08034190064048034b0ce5c006008044d700b61c800c03156c003e080139f000f08802219bb04005001b77c000a440af0001e27855c001a0801fe10169a08448080078d663ff08032080ce9900071c808a08006a10e4b98802e04ab2c006c0800fd100408c80320801b2f0072408066080274d0030ec80e419d08c022215c5f801c204c4740036080060d3637e880a00802fed01daa88012084a61700003c801408212110003ac800a0800b47003408800208001af03312480101c233c005c08001cf009fc480182c434400220387780006080013d00dd1c80685806fc004664512000a20800a7b0dd8ec806c080234500377480484d9e8c003c6631a40020082248700014c800a,
  0x8000972c0de88024052a30002a08000c5080014b1bc8d500ba0c09f80028a416d80048080095f01add8802a0805c89016d348030080022d12348c80b4b50e3c00aa0811b15004268809403027002b2dba41c00140301cc00180cfacc000c05d98c004008022390045fc801a42492803f0062158015408432530002a080020801499178b04806008004bd116aac802a0803367000ea8802a12aea400100800119080026b04313500960800c8900205880140804e3500064080a008003b3414d80804802bfb00006080454100042c801a0800683002390802808005f30c3660801467a4e8001c5eef00006e08341c9000374805208082fd006d8082661336b40186058fb8003c02ac700028078ea0002a0802683002c4c809e6311b000a60800065213ccc8018080b8c10005f4800e08021350041f8805a080159100a7d4801e081663f0001788078080017b00c278802e080380b01c8e48054,
  0x82b5b500024c800e0800fb3004de080a0080007f2335e0800608129b5002f4c8014080a1ed0003dc800608003590042e0801e5cd97400364c39b800108ae5f800780811b310018d8805c3c7ab0003a08007eb9e94cc806c0804603019a4c802408001f3064f74801a024b08000a0801525049b9c80d22404500044080ca390001588252080095fc6d594811e2978e800a209e55c0104c70c5400b8136f5c006e02dd300006076e1c001858f54c00a813742c00300dd20c02343d1a1401f0080009708004c70289ed0048083d4450001bc80247ec18c002a0801d1b000a508012080384b004b54800eb8f8b000340817afd000eb88054326c4000020801df900a384808266db1800500807bc700e038801208bacc011a03fac00094080006b080006d1261f9007e16a64c01ee784cc0018a08152a1001b248024026f1c001e0804e190175f88038,
  0x80e6ab0005c88040058f68000e08013eb13184c808226ab2800382a4738002208004e10aa7248048080006d080016703267d00080804423001484802e080036d4616e8800808019330084b8807002446800d27b53ac01da0807655017940805008000c1022ae080060c8314003a082ab5f000060800c0805d4f001818801e0800871003594807e0800d030fe0108068080006b07330080a834e37004021cb25c0078025f84005a080007107779880480804a6b018cb8801636d6bc00240804a7d00069c804245be80007e01d574003c080015b031434803e5721d00058080aac5001fe0806e03e60c00480fc5b4031e089158b000028805808141a30002e88006082c4ad0004a4803c0986c1300000c80780565ec002421b13c000e080060d022d50805e08044a101fee480141293d400a68d52800030081032b001320805a0802c0900a92c80f0080089f5bf5248344080727700163480c4,
  0x80549d0230c4847a080098516ef18800e01d30c001008002a50077c4800e4361c0002285bbac005c61aef400661e8a08000688fabc003c6457b4000c0801a89004cf4803c08014d50bac5c800a0800511324ab0800c030be8008c019e20004608019a30019d4819a0d396000ca0801c8100260480e008011810766f481cc92a024039882e4e4006404ce840002080068307fd7880300b1448004c080215b004500805002cde0001c08074b901069880140b7800006a081c585000c0c802c092d7c00ee080002510ba088036083f1eb00014480080330c40006066230002808021fb0958e0802a08050ed032e7480c8bbb32c02101734ac00ca100016f0ab1f88096c489fc0002035248005808aa98003008000e508001330975d9015e080877f00055483e82bbd8c007e08000890ce94080240809f2f000168801485a2f0003c,
  0x80248500a41c80140858573000034806a0819517000120803e0801567017f0c804813ff94000a0800e4b008dc08098d8b2d0000403d1b80036d312a4005a080094d006fd8800c0807dcb0117f08056080ef6b00067c802831ab8c004801c6d4003e896e18002444cf00008201ad9c0126080028700b0d0832008001610b7e5080280802add010ce08090080003d08000618d420100365446d401700d979c005e0888ec500013880241eeb50002a08008833590c4801a0800ab500819880400804a89000e58804408005b307c2e0800a080042504086c805c05c27c0030080371b0577c4811208008f9029eb081d00b4d1000180800b89001d008010080092f0d37a080420804fa9000da48056089fa45000050801c0806f9d006be8801408052b1002ab080f408007d300271881aa080326f000624808c6dbee40004080406d014964802008026150b241480220800a670029d080aa080062f008e7c804c0872701000144803c,
  0xa1ad5d00000c800807a74c0016080033d00b958804e080135723c81480b69a304000a201afd4035a0422d8042ccb8810000401ae68000808006c51b98c8801c0a12200030080156b032f40804202fcdc00187f3ddc00720827c41000138800825c948001208cb36f000034804c64eda4004e0cb04000ba0868f810000fc8006100017b00aa408026080035b023554803a08017ff0061808048048930006027c5d0002c080017f47bd08802a035954002208584590000c0801a084934300034480240801e1300e4ac801e42e758001c2cdcf00078080004f080033b02dc61005a08003c70720e4800608010c900e520801ed07dcc001a08002f9030bb0803a5f433c02a208006175418f885fa0646e40012a9be60003c08000250800151533b59000408053ef0258608024080472f01de98800c080708700cd80800802bd900022080015b00f60c802c207adc007c,
  0x808d9b00bdcc80c208152630027b88142081631f000fb480fe0800af12167d88210080a397006008809c08024cb000860812465380801e2040e44001608008ef109008803c1c1670002c168e08000406c69000840809b51007ed8804408005c900524080100800977021060801a0660a40028623ebc00560837bf500023080700800fd90be110800608109930000e4805c080006d03370c80d608000c10145e08122065a1400420671d802100800b470016e88178080135d005a1880788fa58800140811f0b0003d0802808043690004e0802c031fb80034080004906ebe0c00c6f304800c8080028170df3882bc081c20b000180821801c8b0002e0e6fc4007e01ed98001e7c1154001415b1d4004e08116590002c880540800115013030803a062bec0134080458f02f924802a08001df01b9e0800c0804a41007678801c08002dd81dad0800e080a37900173c80220800f43054a508036,
  0x351e58029001f438018603c83c0024088884f00004480ba08e0d000580800043037bc08060139500009c08052c7020d78805008014e700b8d8805808048ef001638801805bd58001408012b5033e20804c070cf800063c9cfc0038234a4c0030150a6c002a2e3b2800a0080006b1d1078801870b828002415b3a00032080166d002a1c800a0800eb9007e18806c144030003208005930d709c8336741f8002620469ec0008080043f008254802e1c6d100062022cfc000c08096d1001634804205b81000580801915004440805001bfe00004080024100a608801207362c00484fe15c001208004b1a664408014080026b00e1c8806408002e3022470802a07f25400980800c950dc14480ba082293d0011088004080413b03f9f0801e08c569b00002480720811c7700015080140800c5f003428803431b1e00036050544003c,
  0x8009a9325d4880fc52ad10007002f0700060080067f007350800c07c608001a08b078300001c802a080a82b000af0802208066610048cc800e0bcad000820803941001aac802008014b108c08c82ac024adc019808014cb0777c480421369400016458f1c002a080028d05364080440802cef069cf88012080034708003fd00b745005e086ce80024080591b001dd0805a0898c2100006c801829823c000636d0e000060287dc001e0808bf7000468822e0557c4011a0800335076668805608029830030ac81f8cd0a0c003008000e93e4b14804696c3c00038080134500d1f0814e87ee2c00300800199080044500cc9d005055fbf400d621eb6800420588cc0062080050b00df40800c06cb380016cce7fc00080827721000154800a081505f000258801808001390c2ef88044080e2bb000220805805d1b000f2082736d000ac482380801a6b1b2b8c804a080227f00d1088058,
  0x800eb90daef0819e08004ff1181fc819eaebdb8002e0e52e4006832fd140010056cc4003808083530012a4825269de280252092474015405ddd4000c439dac0012082c70b00051081200294f0006c1fc0680018081d755000588800c080016f08001a302d0910042080283f0058d480120801e9511395880141af020007c0806f8300022880444b316000040800259008d488030035bf8000201ffc4011e0294780096155e14001e072e7000fe874ab40024b1da14014e080326b00a290816e18c504002a61f740006e080529d00b69c8024080210d000a248018080035900d43c801e640d5000280307200020794860001c080032b1f72f880080803e33059e4880d008058270002b8805a0800851003b94802c080732b00025c8034077f0400360800565a01628810aac350400c65b38980288,
]

theorem S0 : RSFrame.seg 52065026000000 52065026997500 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110014510000014414504504404514100110514414510414104500410104500100410104104114500100010114400514510100414500514414000511555114110555514454414550514511555554555445514454514454554515555554555545514514514515554515155110554555514514514555555515511414554554414454554555555515511554555414505554554555555515515554515515515554514554505115554154515515515451554554515515455554514555515545554455555514455554514555515454514555554514555114554545514555114515515514555554554455510515514555515515554554555415510515554555555515454554555554514555554554545511555515441555555555555551554555555515555555555555555555514515555454555154515555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065025991808 0x0 D0 7594 = true := by decide +kernel

theorem F : RSFrame.finOK 52065026000000 52065027000000 52065026997500 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110014510000014414504504404514100110514414510414104500410104500100410104104114500100010114400514510100414500514414000511555114110555514454414550514511555554555445514454514454554515555554555545514514514515554515155110554555514514514555555515511414554554414454554555555515511554555414505554554555555515515554515515515554514554505115554154515515515451554554515515455554514555515545554455555514455554514555515454514555554514555114554545514555114515515514555554554455510515514555515515554554555415510515554555555515454554555554514555554554545511555515441555555555555551554555555515555555555555555555514515555454555154515555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065026 * 1000000 ≤ n → n < 52065027 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065026000000 52065025991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065026 <= b) (hhi : b < 52065027) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065026 52065027 RSData.cov b hb hlo hhi
