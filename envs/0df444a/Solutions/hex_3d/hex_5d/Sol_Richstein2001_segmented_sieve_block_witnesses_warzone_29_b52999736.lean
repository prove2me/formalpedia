-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999736
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:44:30.21958+00:00
-- url     : https://prove2.me/submissions/0f382085-3298-418b-8d52-8d348bf28ec2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999736. Every even n in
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
  0x825f1f000f4880800a99580034434010006e0802b69038f5c807c082bf2100009c802a08000c51ae3988048d69d5800d2064a340030080597b00029480260801223008768805204374c00d20800035080006b0861010014080018d456488800a080025108006b9006ded000e080540d00375880a008e8777000048803806c4a800ca6b13240098085b4f900009480c663c75805dc080061101ce70801e0c4294000a080a0f300cd208012080006108001c916ad3d009002e71c004495b4b4001c08001e702358c800e24668000220992fb300000c801e080017f1bfc008048080033b02d870806c12c918005a080990d0034748024061d9400080bb9c400063e72800034255738000e08016f9006c7c8004080017b080041b01a55d00906dc59c0006339cd800380801df5000e4880182abca8002805b1880018b7c198003e02680c003c080207d0129ec808237bcf0145c,
  0x801d3900af3880bc02f6c000f4061c9800ec0aaf0000c01d5b8000660fd8ac00100810b2f000b04800e0c2a980030080152b008668801c080005908000f10f3661005410b348005608002693bf54c807004c43401825f59a8029e0960e9d00000c801402c084004208008e15700408058054f3000a208000ef055a4c801e0805c6f0023708042082dd67000474802608016390050c080240827827000ab8807c080065337218080020800c9504318480b4080682d00105480460f8688008653a13c00044fd30400060800d8102ab88804408004e10fd0a0803420a498003c0800bdd0c24008042036984000201a258008e35655c00120800833006288803e70011400e408004cf03e7948390080664701259c81de90b4780032080062b00307c8046083596f000228804808315730000a8803c080dccf0011a08008080076101f1f08052081736b00081c802c0bbc84002e,
  0x8007d3009998808408003c71c1fc0800a080058f03ed84802014f084001e0945500030032b30004208003f5007d74800c099d040028080011500f4ec801808011a1004a3480420801733008250800808102df0003a0808801d8b0009208002510800373033dc501b0080e38300087480b208001c103a5488032088c54500008c8012042320001008006fb004800806c08741e500004880c6084bdcd00021c81a608efddd0000108102120304004e11881000280807a4b000420809c01c2480012081f9fd00165c80bc0801fd301f9b480cc081063900025c8030724e3400640800905d149b480480801445006d8c8032035168002803ddb8001e08104a100044480620801d3f03a418808e0806bdb0074dc80443d20640118080228500140481880800a7f00158c8196080ef63000348810e08019a3005b2c80a2080dde70001c88002b12104000a08000d3af9e0080420800b8d03c294800c080a2230025748044080030100bdec8052,
  0x9a244b00001c804c041154008a029d0000480c8af0000c0803d73002a4880260b8bdc00220800ae700ce58800815749800587368d80084080177b001200804e02bc1400024a18e0001603a2e40060100002b0d749c81ce0805e49002388821c080052908d12080ba0827ccb00006c80fc080028d0123cc80720800751003630806808017bf0de68081ce06d9fc00f00800a8107790c800c049cac00060801feb0165a08018146cb000b2545d6c00320800c1100c9b8807808670d5000028801c06d2c0000208022a30018ec802801d75400020803fd3013528800a0815a1f00086480b008066eb01109c80542fd64c00c408010e700e64c8006080016703c7c880440843c630000708034080044f49fd28801e0809c2f00375c816e08003371653f0804808030a3000ae081c8086bd8900009082fa0775ec004e0800233080026b008401003c3002e8000e649fe400060807883000a60800c,
  0x80e53f0034b880646813900050604970004c080007fa4e0988008080279d06f6e8800c080175d0016d082e28b83f40268374c1c001a0704180048035978005a299264002e080489b000e28801ea4ac2400140802a01003b6c8090080031d070214800a036570007858faa00030080004308000b5055c810080085353700008080f4022608005008002f509b458801c080002f0c33c0806c29f3b8002c08068990025f0801208005bf02fe5480721627e800300801d090996f8804e0800dcd54fbb48130080247f00804c855a08009250184788012226e14001c534bac004808001df67e834800c2dc2f4002c0632e4002a5c0eb8000c23dd10002808006d30080a0801e421dc400b40803ea1001a94802602e450001e08059f300079480300800f7f19178c800c4d1f5c00340801a050026f4805a080015d03dce0801e229a04000808007e10024a48054,
  0x8002518242b8800a066e7c002a1bd8000002080f5d10037ac80281da3cc00321e7138004e08086b3001084807e9bd3b0005e08008c3001fbc806c7b861c008a0803b11007fc88048080005307bc78803208000bf5f59c480e4080bc7700973c831c03c09c0062080d2b30008b0801e5542b4001e08018e518a2088046420b04004e080016708003fd03c4b1004a036bd400182f36ec004c1be2a40006080011b05c8c8803038f808001e08000650bffdc803808023bf001a84803c0801fbb0015ac800409b19c0090080015b1858a48002080027700a1c8801c2a2b2000320800f6703b5b4802e08000b31705e0814c0801b9d0195c8835237e89400da04cc9000400801bd90477f080f6067e0c000e97fb68012a0c8c1c000e696f38005808077e90011b880480eccb8002608007d3003ea480824a2ea8003208014590fe3d4805a080045d37e6b0800c,
  0xd5504002604b478000c8de8d00022adc9ac0048085fe370000b480c2080020b008218803a082eafb00072c803808019b504b34480b803dc8c003c13baec00480675b400601029e401a40800dab03f71481204803540096080595d007ab8831262751c003c187d9401dc081e5c010e080575f00cf08808408001f703a9f0800aca6404001a08000ada6aca8800658fe2c0018080058100358c80160f0000002008121750022408030180920007201b9bc001c17b1f400508cfe84003a08005f30539d080de029db40128082856d000394802e0800d2107c8d8800605f244001208067df00ca3880c0080035b00c558824c08173ed0001808068038e300016198144001a083e04b0001908012080006708002770251cd005e0800de50045308074080775f009418802e025c8c004408008234a36748276080127d04cef8808e08017c9154944801a,
  0x80098500a01480261d17d800de0807f31000f14800a08000bf0602e8806208000970c85ac808e28165800181b70c8003608000e92d582c8024948f9c00568234f800ae1ee55402a60802303038ab083e80800b650047a080f008000a71932c0800653cff400240805bb100d02c801e08002770117908030a8ef7000624d1c64003c080017b02eb1c80120803e0501585080100807f13000210802c0803bb70018688006019fcc0064aaf34c0032d331c0004008001cf0207c0801e423b1c002008001af0c3f8c800c2173e4002808065ad000f8480b6060f70001010001c902c3d080aa622d0c00d608097eb000270819a0b846c00120866e4d0001a8852003532800ae0221c4003e062020000c08001991d1f9880160800d01007c44801a15713800040800fd303582080387a17f000041ce4f8001802770800140f7930002e,
  0x699b400d807a01c00500800053080010709257d0030a5130c00280803611018f6c80ce080b467005b308076080470f00d0ec804e0800e590577388014080b755000aa0804602e2fc0014080f47f004ed4805e081cb710002108030080eb0003e080751f0020d480060800b89004628801e08063170228bc80d608018c1074be080420804b4900102c801e080554f00aaa08072b92a4c0060080058f2cfed482b2080064924dc6880720809d970001d480f60a02a801ca585b6c00220801c2d0d3f5080ec3f63880010080006508002ef0762d900320800935024cdc8040080013700f3e4805a02d8a0002c1cf88800480808f690006588012082b87100010c80280800511a1637c807e030528000e14f2b4000a70033800140804b2500151082800479d00140025d30004c08000e502d0488192082d245000834804a077da0002406060800a208b07830000a4804e080003b08002d7056799000402caf00006,
  0x80916700130480540d057c0100080009701eabc80f00800869011b148014080353300046c801e08000e30264a0807c080de610004688008081259f0004d880180800101025808803a083c101000084802031a734007e08013f901808880ac08001cd340fe0837a6f950c00a808027550007e48232973ed800063fd7f4004a080c719000d888010273b58000202e054001860fc7c0028077c9400060803dc10008e8800c0804f3f009e10805008d9d001180800a631f31408020080045d063c8080180800199011330806446b138007e1dabac00860831a2f0006808016080e02d001dc480da120aa00016ac0a1c0648030d74005c0251fc0016080170900ae0080120800a7b02fcc4801403668c000a080127d01f4a0806e08182e10001f4808e0fd1280002080074b4c975480280dfc5c002c1c1ddc00540e2514000608021a107db788004189540002a,
  0x83d59b00014c80100807eeb00f6cc803284d91000280805efd0005a0802008007cf007f60802e06f294000e085f183000068802a93d55c005e08011f50014e8800c179580006c0815f350002e8800254d24c00360801a87000bc88022165534002a080017b08d720806e0806efb0002bc803c0f5f3c00220e6fe8002486de40005c047cc8004608000b502a00c80622ec598007c0800ed5029dc08032088348f00007c809aca35d800860219d4000c049f6402f8080023380948481e608059b10125e8823a129864000cb667fc001a08394d9000098801e0800907136e94802a0a14c8005a3804640046080010d06b14880e004ad980012dcbc7c0006080028703099880283e6bf8002c24a8a0003008005ab08df40801608070ab000414806608000b3103368801217490c003c080021d0abbac803e07af900054acd228001e,
  0x3a188000c0244e000022c9324006008002d71fd6b4800408095b70009e4804a08000c11f8080800408024c500424880140807f87000dd0800a0d9b54007e08002b34263c0806010f08000f008003d70233a08018080549d0010b0803808067bd003a008036080265300196c802a061940030a083e5c0024080018d0091d480243a86e40020080db8f000fac8024080405d0004e4809a3a08600114080006d061e7882521862ac007e4739580014045050001608000ad08004070212dd000817f92400100804c150244bc803877ab14000c080ac4f005224800c084d23900004c8006080037110b2d880760803e63000bdc803209f188001008013ff0a06c8809e08e03c00062fbc3000362f6974004643420800380802f570289e8867202113c00460804b8501c518800608083b100252c80260801625000e0080300800175017a2080180800971014e9080180800223028ac08006,
  0x114d000042032df4002e0819a890001e08002080655f00037480060447d0002a5d05fc00b4156b0c00dc080800b00047480bc03505402aa1aa270039c080d6310005e880184a113800420490bc003c0b1bf40030080042d0a65e480020811c710004b88036081631b000bfc80360801127064df08088080510d004620802c0812a01003a18801e0800edb001244804c071d3c00b6056d88006c080933b005330802408005d500d508801e01e484001c080240b002844801e08000490419588060085783b000108801e080028102c1cc800e02ab60008a080f281000244802a0802e25071fc88058083b94100007880260b94549000004809c08000ad019a448288488fcc047408086e90002d4802e08001d30fc150803c820f0800146b3030000408003d138bf68800c0803d430034b08008081a5970003a0808236d6ec00c608029030c5df080785fe920000852a27000ac,
  0x82bdd7000078802a13b48c00380523fc0040577c8c006e0a1ac80030053818003a1885d4002c2865940024080259f03709480600812d91001dcc8006081522d0014788018da47e8009027d2280022080020b00f7d480488ec11c0012080009d08002d7057ea1006e154b5c00060c19d80036083b5c100046c80429362380004a3dac00026a18f9c000406eb140056080024b02314080300cc620001ecfd78c0004080044f07f86c80240801931000b4c80fe0800c7303651881de0801b3115e7e48426080051b04fd10809c080ae9b0007988050080678500030880700e0cb800120a288a100000c809008010af09ea9c805008003ad042484800a098220000208003f103a93c802e0803e330003c08002021f14000cabc154005e080083f1b616880920800cb5004f04805e0c8e98001e0a59f2b00000c80aa08021fb01dab8802808009a30649088014,
  0x800125144f30806c080040f1de5a8804ebdb76c00020674780024080016f01ed908010080cce50007b0809eb0378c00340242f4008018514c00d008017ff063dbc80860801a1702cc60807c020fe80002a6528401020800acf0ddba080100915c000740935a0900002880760800239017c9480a40c9d5400460800c070041e881a021596800de0800ab52e417c803404220401b6080363b00589880fe0808d79002b94806408005cf01518c800803262400100808e7500c5dc805a080062fb4efa080200c6020003408024d900d87880c8071f1800e80800a1f001c0880e008029a7000838800605309c00040b47d4006608a6957000078808409fcf0003c3afe48003826571800040811a3b000300803013f920006c08001fd01a508805c080ecf3000230803a08012bf00306c80e008001cf0119bc804e080009d0800133074cc1001e58ff0c003a080002fb723d08624,
  0x80045d0e31c0807269758400080806f17000a6c804e1ad0b0002a0b761c0060081d8bd0003bc80340801b91004344801e04bbb8006e080abd70006048004ac6254000608eff80048080008308001b1022f69001419ecd0001e3cc6a4003c42efec0076539a30003c08006fd002b98805c080001d4360008286a40e1401b0080009d429e4c801426938c00a008000ef21e2748054080035f00d914801a0370f00054116b78003a086724001e0804a3902bc3880500800871023f3880b2080472301d4fc828e0803a030011e88042080120d034c74800e0803481018f588030046d78001e080a793004c9480120802d6100f488801e0d055c001e01c700005e08009710099cc819a08a0b85000070800603415c002a081012f0004308012856b6400302b54f4000a0814fab000228806693f06c00080813cdf0000ec80660a77b000480801dd700d0a080e8,
  0x811e3d0002d8801e9ac244000c02879c00a608041bf001248817408010e700504083f8080012505351080360806c55008414801e2cdc28001c081abff00069080180884f8b0000c080a4da32d80034080eb09000a508048196800008c35454800a206911c015008e5d5f00001480160800f4d004488802a470e5c00420809b77001e00800236dd84001008004bd01fefc805c03b81c00120ee90001c6080040908005c9008c050012080006dcc8a3080140945313000028802a11c6cc00520800527013770803608008a50b7e64801a08011e71756f0804220121400160250e0000c84bb6800f013d688006e08992b700005c808808008271a64cc802c080060701743480d208011a703790083b44712c8006a080364d001ee4803215f3a00046081085f001d1c803e0800851015298806c08114b9000380804c0800e2700f828803c080c70d001170807e274fd400081a758c0052,
  0x8000ad080033509b989002a080325901586480d24eb7600006022e6c0074080c349000bbc8010080a0e5000294806808013070083e4801087cc9c002a7e649800060801feb00a8248128080556300782c804008002e30093fc803e08000d3023410800a08052bb001284804a083b43b0000e8801c081e3d700045080120801c73015c84801802939401b6022d7006c0080051510ee108020080132d2b55f080a022545000026ca0b40054080a81d0066ec801079b5f4002402097c0008080047f00c23c800a04e768001a0800d8d00d39c803c03fa04008a08008a5005ba88012080ff4900015480281aee24000208001a5c564a080100cce40001a080063d0368cc8022772908003e01c624004e08010c1000e5080160806d7b00c7ec80300800259163af480020802ce9014aa08012081340500010c8016354210006205a004009604bf2000ac080071f0250f88002427c4c001e,
  0x8006b9019104802c483994004608001cd037878803c78846000120800a576d4a3c8122080013301230881d4158150003c0a35e800160801bc500d1ac800c32b76400060800397b74ff8800c0aeed000c80800c2f009460801c0ba5b800a808000a708000bf04dcb90014073ab000460800af3955fd48098480cc4018a08001f709eb20802c053e78003ca8a3100022273354000647ca000020143d4000049a4058009c080b59900078080320802ec3079cfc80be080002f08000890e9ca100b608012531694cc807608002f90129a88014064820002808003d100e3d0801e0824679000c6c805a0652200002085230300002c8042c8b348004608049030004bc8050080166903dbd4827608086ef001b408312ae0df40058493ddc00320808c5d0028d881180801855004fc88044080269f04f330803407441800740a210000160569dc0014207f74000a,
  0xa36040022080002f0af9c8801808007c9210fa8807e6efa0c003e9a3e4000d00801f4b0a0ce08014043888000408006fd006510806601e624006808614150000ec8048081e0c002249da00003008074dd019da0801207740c0018080013345495c80248fb4ac00182f3f04003008005d10066fc812e0a8d58003027a6d800960ac43c02ee080e2750042b08390397750000432f0b800020807d9f00d6c4800a08047c30020d080366618e4006208052c30020c0803004c5e0002217f724001e0800305007c20807e084df2f00003c80c80803191025c248016401418001e0f7614000c08d5e59000024803c0653f40026061a90003a01f194001e08002ab005be080620800a6f00644c80184bbbfc000a096c780066031a940042080064710bcd8809609324db00003c8062224968002a2cdb5c0064,
  0x800eb100c48c80ba123e2803b60808f450005b482bc08023a7002ea4801808004c700e43c801216a880001e081fdb9001524801e1824a8002008006a31c58088064047100004ab0056c00400801fa50b049c80320809497006a2880340800c414ff32080bc08002f5030de880240b956000c05befa0003c593d2800347b45000008c8f4b0003403dcf8001e15a83c004819d424004e082751d00006080780273f000e60803d75026ac480c608016e115b5588202d4e9a4000e08023dd002018800402db10001e084354007e08009f503a4288048025968000c0227d001b0080010dc1c0b081340842191000038801e0988f4000c08aede100001c803a0800d131fecc08008080154122a470803a0fcbdc004a02dc38006408141410003608030080004708002f5142801001e0800fa709a9d480f2081b4d90003e08042083ad3900070482fa044c78019e,
  0xe8d6c003c08014e70011148096080562300dee8801030a578000e06eef40052080e507000498801408120b3003040800a080059f0ec22c80fea4645000c053a9d00052080051708005e7006085003e2d8ff0004e11c014001c0803cdd06165c80020800aab005c188012080bfe10001cc805e398058003c0821125000de081aa080020b3543b4808c0296bc0016086a67f00004880060a1d8400420895e4f0000d882e20298bc005001a35c001c0800233021b4c803e305ba0029e080080500552c80e408d8c6700003c80080800d130316048046080021d07b60080140800c5b2d3578802a02074c00300804513004e7c801e08004a300440881800802e2d0156e8818c02e7f0001808026b3000ce0801202856400341709ac0032dba69000580800e8f269d00800c0800d0f00a4e88002080062b00707c8022080477d0007208020080004708000c70f5d2100460801a2309bf64801e0829a6b0000788036,
  0x80375d004a34802a0a2f30001807fce0007e0800053080035f1214350002080139d0066e0810c086193d000078801885bd38002c494d80003608055a900055c800a0312000012029f04000c05facc002a080a5a900bf7085c60812aff003a9480120814f47000140800408012c10101e880363094bc002c08a35fd00001c8028080250700186c806008001c900f09c80d208000950cfcc0802a0800ae50c2e5c80082eabdc001808001eb0918ec807e080048b010610803c08040bd0528b8802a0801a3f03f23c800a080036d1cfe308014921b980030268d98002e080214f000b4c802c22ae9c0028080041b020fc480960452880032439a24015a7e9600018c081190500052881760eaebc01e6080004f03d81081a2080050902affc812e0806295000cd0800a08003ad07ea2c8002044c08001c038040002c0805815019c78809a08015830019d48018255dd4008a08000df5880908002,
  0x6334540072290b6000dc080019108003f500f40900fe305f540042080006708005a703cc690046080124705d09c807208026c900841880ba080871700053481404d9744001c21e694003e0960ccf0000108046024bdc00387719c403340800397023c9480260800af300d7e0804c080a493007b18804a19ce1c000c08025970080d4800a0800853019398800e2e8974004c082991b0000b4803011f484005608000e50800593010649006008013193d1288806408185ef001a40800c24a008000c08277f3000210808040e9500012121ccc0012080875b000e6880280883ebd000048806e080460301e5ec804049b05401c40800e59008e4c83160407280314598cc00012080003504a45c801e0800061026a20803408006a3007ed8804404fab0003408014a1014e9880089ef4f8000c8cffe00016c15cfc006e08008db00c93880240800481006a90803c0801ae3001dd880180974a80022,
  0x6fdc90001c08017bf0b9d7880021250d40004080fad900053480360b84a000420800a99009fcc805008004c70040cc80040800e8f08a72c8074039aac000ac162d8007e031bb4000e08035090674e08012122d7400de083833b00004080100afe60032403a848020602e7b401541d59140014084db4f0002248058067fd400020390b800060800b0342bd448024b1b5b4010006a2fc006206c1f0000a18a74c001e01a160006608004a90800655006b1d004e083e8810000d880b6087334003a93c6d800383d266800ae0802cff00ada480ba081058f001358804c080136734d640806e09f1b400b20801ce1004500805a4a5ddc001e127890001408027b901235880f4080004f08000f18a96010002280f0400180800071bd2f2480ac0740f400720855f002040846975000168806208024f70007dc80282e305c0098,
  0x2db280024336fc0000ed32394002a03b05000460800593032a5480780b0c94001401fc54003c16b4840006080127d0010b8807c0801393060a5080428db09400141a7a0c004e080028d0800827007c7900c40c65a001a40edee8045606cfe4001a0801ab90b0018800c0800c0b5454e0801264319c00e812bc4c0032080136d004418803428c860000e08043f900088c802e0800aab02b1588026b24a74001c080098f04bd5c802a08014d50026d080444837a8001e0657d4003497a2ec001e08113801460860a6100005c80240f62140028cd940400063dfc9800021f795c001c080cb17003444820008002390d9064826208c317f00001883b608033a1084dcc800c0802e2501f214801e08002c5030d88809c08002ef8108808012080a295001934800491e6cc001208003012fdff0801e1e837c000e1d31580024,
  0x2d3010003a087b0c100018c805a08001f31638d880020800943029254802e0253c800080803cd100071880100822da7000dc880140802345001a30811e0803e7700378c80aa383560008216dd0c032c0817ab9000404801cabe85c00180224f4000e08100b1000700802a0803b450010f480460804ed7017ca0802a7236e4002a08a55ed0000a880380800e575950d88022083048700015c800e063398000c302a5000b407b3b8000402892001260800493080052f00312d003802f3a400180817c590000a480101e7d4c00080b356400c6080032b11df28800a080421f0005dc803c0803a1f0249b4802c0800239080026900bccd0046080160f008da88038080139f002288800a0800bc322a1b4805c03295c009428ff14049e080203303763882c6080a9310097ac803a2f875800d208af41b00003c8008088548900003480101d07b4006809a64c000c08007790026848030080d84d001e348022,
  0x413d800400801f67038a78803c08008a50418b0806808046d5016ae0808a080476f00058c84ea0800b29005cb8800c0a19a0001444d298005808357fd0002b8802c06335000280802f29000ea08014080c8390003f8802802d7c800b40ec3400186090ad4006c080be7f00021c80360800bfb023c10804e08013ff00d3bc801a25456000100800e7d18960080383f17900012600cf4009c08002e30225f480460812d6f000e28802604399c00ee080003508002e7079681000e0803d9700f2b4806c032b94005a0291880064019e9000500802b8d002a708070649890006801dd4001300800e9b0e166083b6d69a14000608102170028888036080425b0005d4806408026cb0217a48050081d9ef00014c801008006fb05e5cc8006058a88000e081284d0010ac8010257bbc00620a10163000008804812825800041eb970000c0800c41041b6880480800ad95c3388832c,
  0x8000ef02308c80fc085077d0000c48010a01ea400720800277014850801467cc28006a02a8ac0048080d5310026348086080129700153880e4080754d00aed0811e0ede1c0032c38530004007b69000980800e2700200080b808003c74d97308084080010f1a7d6880080d16a8001671e29c004e08017e902c370802c7a94980070096f753000018802c0642e0017408031db034f588172041c94028a08001cf0391c081721b2f4c00024eb8480024080074f784850806408000351f6cf880200801b91025be8809a080055103330c8018080073707104c8018080105100168c8024144a2c00360800503002dc0803c080570700c8e8804232487c00c2080003b080024135edc1400c081799f00014880360809fc10035bc801023013c002c0800d4f29d0dc802208006cd17fa0080140801183022eb8804c020f40003608006a107181480024005d0008a08069df00d47480160801597000b108014,
  0x2feb540024080044f06c1ec80444ae664005e08abe6f000030801e08002ef017cf480844ed7040030080a7e3000f0c8002080038f0b2d088030938788000c169190004c04b078002a0800a9302d8dc805a06db90002408001df0313388066080b449002f94806608038a7039390805a0802d650921cc805a10b318009658d19c002a936678002c08000e93ef51080ac0800e2f0052f8802c08a9445000020833a045ccc007a0825b130000e8809c1a258000280800a7f00dbf0807aa50154008a7e4fa8002e08008e1011c7c82129938c8003a07fb3c006c080040f03681c800809826c0006080325d0081408040080a543004140803277e8ac00161abad0003c080095f001f6880fc083464f0000c080140805f5701ff48801208000df0337848016080430f04e37884380807381000cd8801a14a16400ac0812961000b04801408019db00193c801e08002f9017228801e,
  0xcfa3c001c0800419003b948044179c9c000a080017b057468802608ba18d0000448016080017f03b790800e213d7c003a08007db002fa0806008017d500bfa080c2090ba403825e31e80044080121d06af308010080015b6d4fd0803c0495d8001e0916ec001221ce58001e08000e90361bc801a208ec800066877dc003a3d8828001e58215c00060836c5f0004e080201767e001080827c0d000070803c0b2899300000880060800e171f6634800408022670012b48012084cfe1000360802a0893aeb000114804406d85c00a810b31400de100002b1412a881d4543fd0017408006b900ccf880d80801edd0066888228080037701d8a88252370a2400a8175604006a080ff85002460802402c7a80006080004708000df30ab25002008004c7067864800a0800b8d022668803008001cf2d8c2880360694a40012080684501aa488030082892d000d98802c087b5c3000070800a,
  0x80102b044de8804014a4c8001228e3e4007a03d39000c00808d41000a70800a086f1c0236582910003c08ef1ef00002880820b1c9c004e2332f8001e0fc81c004a13faa8000a02c16c001e74a0a8001a08fe37500002c80ba08007e1002f5080580426c0002008000ad803a8080d20abe7400a0bf862c008c2fb31c03a208022bd055ac080d0706aa000380a6510002208008e9266e4480780a9f8c700000c801e0800985b385c080303b9160002a0810dcb000174802a088038000608007730ef48480261f0de00034080089f0039a88054080a943002d30801a08004ff064a8c8022080007105c4d8800808011c53deec8800a2103b400500328940082080af75000210803c08019ab0c6798804808002f91626d8802403a5c00078080808f003cf08008080795d0007c0838e0801bd1000bc4800c0802669067b9c80540aa9640014,
  0xb0afa9000008801e0801ec100877c801008883cd00003c800c080335f00075c804208000470de39080060800aa923813480140b99e51000004806408006fd0306b4801e080009508003f108b279000e7d83c4001e0800097155c60800a03dbfc000e080033b008d5080b2081e5cb00012c803c08015b5001be4803e02090800761f9b540072080001f080051b085429001808003370168188042080b939000a4480d2080016f08003d7010711003609aa34008608019ed0b486880f61844a4005a082731d000b388082082166b00153c8020cf349c002a6e5d80003489f68802f408002b30953d0829c080069d00c778803c0852799000080802481eab8006c0807f79006b60804e08632fb00008c803408358fd0005048008082106d0001f4805e3bc670001a0dfc3c009408f3c40006082b87d000378803c108030001ac641d4008e26022000483a67d0007e08005d103cdd4805c36835c011e080adf90073e0817c,
  0xa2a3800c8422ba8002413a740005402b6180004080015b080017500c931000205864c001808002ab013124801ecd7ba000100801c81073c8080200801f970658c080c40808423007e78803826129800043fd740002a080033717b4ac802a08001c900a9f8801aa37d74003c080a7b900631c80106056ac00c208001d31bf1b8808e75e3c400780867ee500003c80c2080025900c188800a08000b52fd8f4802408000350e147480840dadfc0008081acdd00008c801c096abc008c08005e71bc26c811a01c0c0048004bc40005a080214910c814800c35bd3c00040822ad700024c80181dbf5c002408013af0380dc8048084ce9d00003c804e275e0800180800a39003f1880ce0800833009e3c80040802eb10023048002080c90500293080a008000ef164cd080180800ad9018f00800c737328002a04ece40002080015d0b47f0800a4c5d8c001805f7840272,
  0x803079048cf4856a080c8e3008b5880c008005d1048e18806408001eb009ba0800203680c001008017b3003204801e13c2000098083f5f9000050806408003b90949f880305f0a48003c080649f00e85080d2030414003621132000480804bd9000e70804208006414f8774800e1cf6f000b20eeb84002a4f8618001a3afbec003a0800eb7001dd0801a042e0c0054c1a42c00340809a8b00189c80480d6b54012e08101810018e0804e083f6bb0000bc821a709ef000eadbfc3c014608126f70007d0801eba9014005a08004270193c0804e0801169000cdc805408006a10ad41480160800d1307d6708014080d55f0005d8801c0831f7b000270803e1dabec0178080055103c3fc803c01b51c002a08018b900f6d8802433bc7001329983ac019874b41c009c0800469028824800208032c9008660805409ec44b000008801833b99802da59fc64007e,
  0x801a69019414800a08b35090000c0819208004e103aaac826608a9b00328080586f004c8080060801159004a94805c08003fb06c764802a1fcb280042080079d00de2c80166f7278001e340a94000e147a60002e071d54003e06ec78003a048b34006c083472f0000e4809c08051df00c03c8092645320000c080410900828881420894e40026038468004ed0078c00520809b1d007218812c01f620027c10438801b008058b500034881a4080001d08000491188c1001808010e7048330800e1b24f400043b29ec000ca0fc8c0012082277b000750800c0800a7f0020288014020930006c0800f0d00501880420801d71012f048048080064d6a8704805a02b070003c06c1d800f0080016101b9b8801e0801813044aac803c08b444f00001480280800d3f04c0a4804e080f2ed000a98802a081e1070000b480a45e984c004e01cee0004247bedc0090,
  0x7aea000a80800ad944399080420800827008dec8022080127903ae48800c0807b010002108074020b4800ae0801a05000d7c8046138ea000620800bb942279480a202c34800820800dcd03312c8008080027732cc0c806401f08c0026080ce4d000190800c1571180034080141b002430806801c1e0000a2321f400060832b1b0000c08018080a9fd000150800e0800aa90063a4802a08000e922aea0808808019a305f370806801eac000e208120d300369c808401ab14010a0804b0b0011e08270297d0002e2081aa7100008c801203e9480034080610001e0268a400320800f170106d08018115ba000220804a0f00af5c8024080cde500018c803c153c9c002c080269b004eec8046912888003c0800fad005580801e08e16400560800989b908b880281f0ed8000606ad4c001e08001255c580080cc9460c800083d02f80028622548001a,
  0x804f8100056880100808e1f011898801a02767c001208005d103efc080340801d71000e58804e080033505b884800209692800240801e890050508040100000bbe76108018080001708009430c4d41003806fe90013c02d70801ca08000a308005ad01bf0501541a51dc009208c58800120861d4003c0801d63012694803a08006bb020148802a081f66d000084805c080337f003a4c8036109f70001608061ff0008ac806808008e103af9c80a6ce7c780012c1d604001808017cb012ec48020080017537657481da0816f2d001de08072080164500c8ec8028c1e8ac0048080052734fc5c80123384d8004e2fb8cc000e080051b01e1c08004080015b3d22b8804a01d9a4001617eb7801502207b80012a9a70c01ec080013d01aff483a208000710225d880140802f570005f0804010deb0001a021d04005e0803fcd00198080080800151011bf0801e90e6bc00280829b6300024c8002,
  0x8014210a099480c04200ec001e0800265080050b00a271001e0e7cc400820800cf75e3dd0804a09ba86d00001c8006cd1ab000181c9ac0004214b91c001e08a0800012801ebc001608001a301c7d0826615754401740f1a2c001c0ea924001e0807115000c4880360800b7b07e174800294b5f80004080006708001010fddd10014191a28000408003df44bf208062ab35ec00040a176c00120801bd10a98f0803808006d36dd00080460802d4d05df24803e080085326f4f8812c1275a0002a08068630049b48138d7ddc400360800065122bf080042b5ca8004808000ad08001af1922b9007e08012230e25cc854e083d5d3000040819c02f418002a0801c33004cd4801e564df80092087914b00002c804c4dc6c4003020cbd40026068510001c080151103b2f880b60800fa30331948034080004f087da4805a0801f51000ab08048305940003208053f300565c8012,
  0x800e6b001734802ac19848003001f8d80174cc2df0019202ee84007808030e500243c827c08000bf0131dc810808e2aab000054802602873800780800a8504494880a008011630105a88002dc5a5400060809023010b08800c026b700070080040f0470108026643a74001273eec0001840dcf0007808c2bbb000020805a0c0e8c003c081714d0007648012080b9f9005db0804e080058107001c800a08053ef008160802c036c080040080b8f700190880b60803feb001aa480540800bcb0699d4804c12ed3c003e0806c650003a0800c08002830969088042479e9c003c08dc0bd0000148036080004f076d60802e7eb79c0054777a44001a08003e5004d08800c08a710002a08070ed0186948006080009501e190804e081680d0009bc8130ba93e401740b256c001a08002d703f6888018080b6330027c880280800ad900a3f88006080908b00099c800eb984900012,
  0x812f490020fc80820f43b0009c0803c1f000e888050080007f08002cf0a1ab9012412d2900396080050300792c80080834c3f0001dc80062b2dd80046080011b05ce44803292766800760ce3940014ce4b5c0024ba03dc00062bbfd0007608066eb005bbc80a2068ee0000607ce840018654b6400800800f170b14e4810c08000e3010914802c08012470011148180081973300011c834808003e50569d482fa080013d40bf50800a08002f538d6b4802a08005c91687c8800608003d70611c4804a237c9800301e5578003a080827b00600c800c2715b4006608075f5000b708008080062300302080282a8190000c0221b800060801ae30bfdb4801e080ea190016b0808c0b7dd80034080145932a0f080200366b00052080040700b214805608028030e25e0800a083a6fd0004ec800e179f9000c608005150254748070080238f0121448060251cdc0036081d305001c0880f6,
  0x2954800062885bc00700fc864002a0800137034e4880a208010c9010cbc827208035990007d0812001a53001c2080051b005cec8046080652f00060080600e2d400042080e54b0001a48026080d8670013f080400cfc30005a0801ba7000bdc809e0800065080011504a601003008000e50315e08034085790d000078801e024d74004e20f52000861c7e6c00060800653034df880ac0800d2d003570800c08122ad000f18800201d48c003c080aef500470c8004032844001808ecd400662ce06800240f519000140800bf5003db881ae0801e0104c20c822a089cdf300003880d0379cf8009c038ee001c22f83bc000c080112d000ec48020080b5e700113c800c0802e03001594803c01b9ac00120471700048047140009009cee0007c080155f0085388038080f56300050880b40802fed0161b08010367bf0000e070b7c003408009f7031d1c802c,
  0x3e5338002a0802345002d24803801f784041e080025103da28801202a03c0014087b440016080391d06f69080240800493004d58805c5d52d001320807d530092b4801e9a9e700028044c40009c081a78500019880360d863c00ae080007142a440800c163ba8004a08058a9018bbc801608040df004128801e08001af04dd3c804a120f08001845ba38005203aee40084d33464003208009ef01c5f88078080491900b078807e028cc40060080078d08007e1002e3d01021bec0802500802479006ee8820608031db0009148028080015b28e4bc803004e00c0002081154300261880c0525668002409ec000034080006d071a1880f210d35c000a0d0620005005770001a20e03640014087903300002c801208001cd021f708004080008308000a7488dd9007e0800c8306c2dc80b6080006106eb00804c08053ab001cf8806608003a10a17848014080020b08006790107d500de,
  0x823a7100016880f24c837c015601bdd800360bb5a4002ac58988002a7a20f400840426ec012a0800161080026507fa290050d8d22800282d6e58004e02eb6c001e21534000980f751000fa080137b000e3480f608046f901191080726652a4001a080108500a088802a0ceeb4001e080052703a4a8806c095953f000010809a0808a5f00033c804e475fe000cc082317f000d6881e608001612485ec82dc09d8abf00000c80060800989a271888054910890003e7cf69c006009c70c003008022670063ac800408000bf068b4480080803059035d7c804e2fdd40001e1fdd14007208015650018208048284c50000620e34c001608007f70ff2b8801419d27000ac080215903bec8802c0801e4f06fb00802a0800f310fed94805277ec08004208039bb01152c80780804d8d000324800e1c67f8000c080024122e560801808026290039b08004,
  0x6ffcc006c088fb4b000054801ab221a8001204e76c000a021060000209ed1c002808005c905360480300f16a4002a048138001803604800fc08059f300b130801e08003a9938604801202dd5000ce332b0c003608055ed0181a88018673e980016967be4001801db740090080349d00161480625f86d801920808d9b00028480280c76ec00325c5280000a08021410a5a2c804e080011b2ae4f080202c5c300010027b70006638bf44005497b41400c2b7bca8005208211a9000bf480cc6a57a4035a3a7868001a080346d00050c80220803091080190808c08003b9026858801e1921b40042080b989003038800a07785c00020803a630015e0800c0806f2f0097a880ee07911c003c10cee4028e037c3800561ce47c00540802597001084802208000530e4f00803e08da6ad00001480be,
  0x8003550093d080480808c9f0033a080122b091c00220801d4b06c7688078080010d0800617019c99000e0800823d208248036080ce47000a40801008012b3003ae0816aafe2a40064084225300003c8002080021d186800806c060658000c0804e4f01b19080340802f5703f82880380801c0901920880a204dc0c0088080b94700786c8278082315300026c81e003300401f60801b9d000858808c665330002808004c70e9e20807a08000a70279048078080819b01763c800a080d4a50004688008759bd8000a2d144c006079461c0024080c541001494804e3697e0000c043c980014080b17f0003e0801e080052905fdbc8024080013300f0648022091548006e0406540094083a3210000848008091c8c7000014800c0807121007e348046084353d000060803802c2d0004202660c013c12663c0014085efb10001f480220803feb01e6d8800608000a701898480aa0a15b8042c08039eb0020508016,
  0x5ef5b400f6080007f08000c104eb1100140800989006fb8807209a4b40012080033d0115c08034040d88001e01bc6c002608e930001c0803605001c98802acc8acc005c0801d8910166c804c0802cb7006b9480020806c350012d080060802f6f001e34803c13f21c01360800049080025f03be81003c1bcd68003c0800137021f9080200803ae1013b50802a0805d31000e3c804e13d26001062f7d5c000c02289c006e08040a9040d608054105f98004808003a9037f28808e080023b0941648042041c88002c080d567005270813809244000720801e890009dc800a080164f041e98800e0902d400106f8cdc0042027e58001e0800ec300767481340538e405080b52fc000c08000f1080017b0127ed001a0800fd12620a8804c08477a9000390801808201fd0000c08086080a691006574800a08011a13c3420806008002590085e0806608016f9148764800c0988a4000208037c9008f188024,
  0x1fbec4009c0834fc001a08ab480024057da0005e080045500612c8044080100f15b45c80a80801b7307dadc82200801ad70190bc802475d71c003c080065317369480e60803847004c4081600815145000900828208006652801ac803201e368002260df2c000c080010f12d284800e0802135005860801208007d3114c8c802a8b07c800060f29a40030080c37f00100c800c08002810acb5c807608009c71130e8822a0802185001864804608000fb08001f7014cb9001e081b163000354806c6c483c00320802027001360800c0e9fa8020846b198006e080326b000e84806a08000b508001150e8669002c0803749004bb0805808001f308002b300780100440802fa502f638807208018c7064c54802808037df001884809e174b480018a543b80132084a48300008c805a08000971bc4c08040080003d080004f340741001e080ec6f0013d4804e01fe18002068a6880076080085109d17c828208018fd0bf89882e22f02a4000c,
  0x800cb302e38c802408041bd04089c801405e5bc0130028fbc02b82730cc01aa0802a6d09b1d880d24bbb8c0032847ff00036080657d0049b4801008126190002c4808a08001af309270800208717a100002c8072087c21700003880180801229397a1880165f388c00080812239002b4c80060800bdd1899b0806a083028900069c801a02ba4800580801871001458801808001370325688026d8e65400180b68cc00c608004430440008030080276b0316a081120801ea102f07c80c60802f450065d08326080008309037c81ec2c0f9c000c082924b00013480c408000ef5d2fac80021c1c68002a0585f400465e21c80024080003d056100803c031ab8000ed28ef4004608008bd00f42080028a76c4001c080ea850001bc800808094a500f33480305598d400525b8ab00014080026b16a918807c08a4ac50000308008c63820001c061e18000c5ac570001e,
  0x52b448006a0800097133ecc808c16c2f4002236a3c8006c04ee100048029640015208006cd223a14802a066748022e080092b0174d4804238a21800ba0812373000404830008002dd00f28c80a60802ce300b1d8807a11b4bc00040803e65000f6c80120801e2f0210a8809208c8afb00004c801608001af08003d102f0590002032e6c001608002ab1d6148806c31b51000302f02b00012088353900006c800c08004e10174e480023a2ad000580801bbf000960803c0393780062080510d000c5c800408005170dcecc811a080b07b0002b880624f4d4c017e08037450076f880b008029030619b8816c32f9700030081437b001fb080f208025ab003544802808b386300008480060b1d50006c76d86800542aeaf000561c8fc400367f41c8005a14992c00c04c94bc010c08004453174fc803e0d3eb000425801240030373dec0040,
  0x65a6e400140802969011f6c811a57849801b40800a8b03816082e4096c98004c055ec0027205ac1c00522a7818001408006850062508006084d1c000405991c0020219d340006081393f0009b0803a1494b4006608010252e6ad0802c0811b210004e8801c08000e50176a0803234f39c00060804297024f50801610e30c003e085994b0000f8807008002f50056588092035cb4001c09d55f700000c80060add00002c0800463009cc8802a048724010808021b500685c83480810e47001b8c8126085433d0000b88268080089f0793688030080bbdb000d68803c41cf40003c084c98d0000d8800c081a975000210805608007eb00d084800a08055b7003b10805a7cf77c00320800cb31ceb98802a1e49b40070024a5c001e03a2a8001a08049d3037d0c800a0803a870005a080140e78d800362ec4140006080bee50005008022080071f03a0148032,
  0x800bcb00763c802a08005db4cc25080043bb5a801a033ace80198084298035e080227305213480c80800f950f157c8004080b27b0009fc800e0800161286198807c17c1f00066316d1c0012080078b363d208006dc51ec001801eaa400126a7ac00036080059900342c8006082e3a300052880980c79b8001e08029e900272c801616d9d0006e08056b10002a4801010000133ef3dc801208027b3002430802c0801db703ea38802a080335f002ffc80ae043c78007edb2fbc03a205acc8031209575b300001480840809bb700bd44802808bfbc002a020cb8000e3a330c0016080017b6d0dd0803008001cd164bb0801e0800d1f0049748024024bc40014973ae400cc08030df0022b480220ab318003c08072ef0191d08078080047f00f8a08048082604b0001b0801a68b0dc000449b6cc001e455aa80008438428005a2875640058,
  0x81fac900110880120800ed12043648004080060d06173480a24bb0e8000608093c7000b0484d0081916b00011c803c089e2ed00001c808a08020fb000be08028023eb0014a080011503f71480f008395ed000384807a080eaf5000178802e1d99340032086b2c7000038805e0801e490018848006080058f018360800208000c508681c800a20abe800800805a9d000aa8802e01ffbc001a0802e97006dd88084dc83d0006a60a65c002c02880400421b410000460811f7d0000e4801e086d3a9000198801e08040eb01686c8032af74280114081b557000a90842a08000b31fd664822a02057800224bf8dc00141fb64400060800853003350800408005e7004e1880202a17c8001c0802e19006ed0805409022c500001880140e870000880800313c0bd3080363075540060a67e8c000208020b90085c080180800905061270802808016f90015c08054086fbe1000048800c691680009e,
  0x2bec40004080137b08e6ec83ea68e2f00288da3940001408dbe6f000068805208002a100704480440800a1f00367c8042088468001c4c53f0003c080084121f258809c0800d6906c600802a080032908006fb0092f540aa083082d0000c8800c0800da30052c0800a24e9ac001a08000bf6d0048809c022e400082080346d000a44801a04ee08000c5f08f000100803637038fd0802c080025108004eb009d29002a080afb70002cc80b2133740000c0801a8900f91880c20817dc100059c81c22898a002b601a6c400ba0caec0025409e5f35000008800a0806971002ba4801a080b7d1000cd080120834f1b0004ac802a39104800040808e7500fe70801a01e3d4008aa6c3a80034080010d11c2e0804e08005f30ce724804208011ef02a900803c18f01800082a137800b20816c03002364801263b4300006080046908db7c804e080003bbc0dd880260800655335b1c80460800bcb19df708014,
  0x21c0bc008a1238c8008e08015f7002a5480500a9aa40010080105101a43c819a080035503db58830a0803cdd00d1dc803c27be2c001a01be98001008002bd0a09388062080b8bd0018d4800410a7cc002a03b0b80026080022d012c74807008000e5080015d084ded006e0803541002c00801e08492a30000c480820af2c0001808108c1000150824e2a38cc00f008007799b2a1480060832269000338800a08001af169a6480120805117012a5080663558e400380800a390286f4800c080650b00037c801208023f301bd7880d0081573d0000a88042080079f013494803216285000f005d3b0001c080484700db18800c0807439001aa0807808127250002708030468f900014080052f05c4e8801299f05c001808001a5010c2480880801543001464802a0800b7b43bff0802408000c52d586880063122dc003c08eefc002408008ad02cde480780f4524002c080013937e80c800a080023b95400080aa,
  0x9ea04002208005c90c9f0080300802c9f0b9be0803e08023450568ac803c080acd9000b0c8006656ba00016080000d26eecc801402231c0012027db8009008001b107a7588010217a88004ad6281400700e9ae4007e0801633000ac8800c0800527002e20800609f7df100000c802a080014b08001eb01d1010018080cd3d0001b0801808019fd023520836c0800e21071ad88018785dd8006e9a2d840088080033b080074b00579d00e434647c01ce0802ea5012eb8805008001eb00ba28806c05fb10001608002930d3a1c809c0801d2300abcc804a02f5b8003c0801a1114c1e080060801d7b00b144802207f7d00080731a10001e08da0c009c08299990001248072a12828001c08002690fac80800e080055701c5c480060ba568001e438eec002817f19c0020218c2c004e081039f005c3080300ad350004646253400669f1ed8006204bafc0024,
  0x8307f70005d0800808204290001c080420ee9c4018c08002d700cdf481d20800aed02940080801f6700040258bd9c004e08184f30027e08030537a000004080184d074088800601b9cc008c082c3bf0000dc800a0639c0006c08124ab001d2880840801c7300db6080360808641001224801a0801021162ec080343be8780066080043f008cc48006080003d08001393453010062125bb400160beb9000440803059039ec880a2080a4ef000d0c810e08040db01cf488004036a20001e04341c0036034de8002c02ea200016080090500a04480a809c6cc00060802b6f03c108802a294d5c0018080891100027c806040c194001408000a305e57482e23a547802ee08006a10023cc800408001010379bc803008023ef0a60a480080fcdc4000404f23c0066080007f0408c0808a1ef7a4002408007eb0028d480060800e59045cd8801e14bc8c0018025f5c0014,
  0x2f760004801f9b001821bf6f403220ccb28005c2134d000241dc6380052080048100bf7c800e0812faf004198801c080332f003e7080245edad8001827f46800060800fad02b86c802a0ec838007208000670376448114a0e6b4000808036f7003a04807e081f9a3000220802808008bd0079508036ab2a2400b608016070014c880840800b1b0020f080b408001d3973208804e0800b11003b74801c0800b7b00912c80840800a2100d944800e383ef0000a08017630175bc800ec7ca6000fc1273e8023a0802c2f006cac81844f097400c008024670de51c803c0808d850062348008080035f07804c81380a5b54000c66e3bc008e0800b8905034080e60301f400ba08000830800827028781003a08006ad0025d4801a7899b800c408003ad082d70802a02b0bc001208010b1226ed880680860a1b000128803a0939d6900000c8038080a939002464802e0802077001038803c,
  0x8084e3001bac8004078114000c08358c00180617ac002008015bb046654800c0802a6b04f2ac807602247000209804b0002e080003b0efacc8410080ce150025fc805a0539200090505600002e082a9970000e4805a021f3000486c7320000c02fad8001208000830c597c80e0081cc9d000364800608490cd000208800c08001514907c080484b3050008805a960011c315118000a0817689001a648026080009504344880280800e35024af880120f2b5c003015384c00600800065080015d0f848500c616df580474080259f004200801a08008bf0912a4c00a0800a7f20c41880ec0803127000b20809c0801a3f01cef880c05b1108007e0bbb04001e0a439000280800d7943cc20803808243730000d0807c082f2310000a8802092bbe80016644f040044053ee40004080003b040be4800e4acba0001804be300070081d2850001b080d8,
  0x1d5cc0012085d757000050801c01d86800b60802e9d057c4c805a0800049080010d051159001c06e520003c080ae8f003468806608005271572b4807a080024b15ec6880240bc32000d2080d21700761c819007f3a4004205f7180054080013702d090801807bd80001e15cdd400380800fa70c41248022080039793c930808a076c140008080027705d164806408004493fa47c80020800e2710bb20801e159a6400484eb6e40246085b67500008884ec0a87300024850fe80016080025939a6bc807e080016f67da00802a08000f10e76e4801e0f96f000480800e7d178ce0801a0800bfb0645ec800c08028bd0e377480dcca8dd4000e058040000603cc9400280800be102394c806218e9e000100800469012d80801214e6ec00ba9b19d80002070ea4016c0328ec002452f38c003c41e1dc003cd9119c018608008bf380bf88152,
  0x80055d0279988058080013901eb2880246ebb6000420937c8f00003c800e08230d50000808006098e93900001480e80818ffd00042c802408034690789e4803208062db0243f8802408059ff006d30805ea41c54000c080335f0022748188124534028295af280144080115f088640812c083c3b900005880a0088264b0000d8801a6f3d3c002408001750c6f34801c04be04000c0800277d8129c809808014990232f4803aa76c2800780800a630025f8805a08034c90092f4802608041330404f8804008001191ebc28800c747690004408643800100a86a8002a080052f78c33c802c6b947400b40812a2d00014c801030762c001801c2fc001813f97400a22d0690003ec8db2c02460576c800460800ef92cca6c80309a6e840044533054005e08007ed00253880380886a4100002880a0081e7eb00007880c244faf402bc2626bc00120800d8106265880aa,
  0x8001b108002d700d43100a008177110000f080cc083544f0000a8832408009776f201080180800779008fa08002080748d00037480062574700012080a7b100851c80040800bf5382284800802167400400802773000e64804a0800905005a808144100b6801c2050d94004208001995008d08154080016100fdf880ae0b5e9c00381ac33c009601df3001240a999800e4077f40001a029e6c002811091c004a0800fd3039628804c080450500075080120800167127ddc8020080050300b794800a11cc58001808000d302164880c04f0e48005008002f906ba58803c084490004065eb300056081943b00017c80700801e1700faa4809811a4dc00280800a855053a4830890caf4005a085c000016080bff300095480021fe0d000221d172c001e0801feb061dd0800e08004490046fc8178112d7c01d008003710175f4803a045c90007a081701500226c8012,
  0x8034ff01539c802608075b900e800805e03732c002a01a9100012034d7c00200803e0900112c80420800f5b004c18800408000c502ca008038090830003a080a2b30016748056080af43005650800a13ee04005a2c905800620821ab50000a480be08011ef08b698827808013870f6508810002a64800080801cf3033f08804208028db0d8274822c08004e10030fc8008063634004c0bc9ac009003444c00660801c8d00b478803e08006830650fc80069b3290002e0814275000264806e241988007c01c440009c0be068006c929c70003208020690008ec802a0eaf98004208000bf08004270440d500c6279b9800100a7478006808240f70000b8805ea0208400b602e730024c0a4d94f00000880580c49c8006c0a383000540804df90302888006080008b080011b7a025d4128a44314000a0800511004c3880080f4208003a08051250031748032,
  0x800133467fd0805c08012d1002338805a07e664001c2fdb7c00200835d610007ac804c0803aa901bf8480481163f4002608009ef00209880060802f270016c4800a080ba2b0051a8801e39bc94000e080500005e0800049080033503b49d001205cee0007808046d3047e5080f008047050248108264080700f0003d8832070a858010c08002590647d0806e08064ab002c9c804e76b14800240845823000070803008016ed0650508024081b6a3000428800a0802b6900093c80240d979400ae081aeab000090805495e1e8003e0c461c70000048010080132700648c80143e092c00220800ffb0073e082e23b895c005608039b3013b70800a503acc0038767b24001e0f82d0003a04296c003e080bc03008cc0802e0815c40018202aac006039a314020c0800a8b9554e4812a8ffb98003008050ed00b1a880200806ae10004e8807e0800241013694801808002930066348238,
  0x3136800b06187a80004398ca000326fccac006a01df88005a030084001e01f7e800201588180078d19018000608a10b7000034801e0800edb0016008010c8c820003c67d8c800fe5c389400ca0c541800da0800713003b8483240800cbb887504808402320c007e3275f80166074274003cc76944000e08004690b5bc880280cb2680048830aa800240807f00050028370007c10ea3800080800b7b2f5f78803c0801039011ff0802e080b1b300566480549193d40006a36f20006e05f93c00040800fb30439d480d410b704002e0869331000078818028d4d8035606b48c003608d1d1f000020802e65139c00020802db3000640803c08002dd01f5b8801863e218004243d2e400900803af302028480580802b9702cbec810408023f3000b44805a08008a50022e8801c,
  0x8019511828248016052b600014062d2800164ce45c00328782d800120d65dc00660804e5f0002d882c2109c44003630eec8000636cdec000808002cf0298fc804608017f5016fe080141ba79800047cd370007a08006c5070f548012131788004205c4340004080af6d0010bc806008005d5003fcc801a08016e5011bd880184da9e8000408852c1000060807a03fddc001c23aa44001a1ea2400022095bd4023a2cacd8035408000251589a0802c08bfb80022080445901008c80480863da500005480442f04c40006951b600016080017f5f8aac800802c53c007805359c0036085705b0000888094080007fd5e760800e024ae4016c08000ad11cf3480b007c64c0018080857b00208480c40eafe400380c9cd40078022e34009608000c708001d3012cc9005808065a100094881b0080762d0047b88018,
  0x80081550c44c807808021b30249448006080016f2b4738803c08009a300389080180801e070027e080880c7dd0001208003fd115c2c820c049c840304033bdc00f8125284003a4648f800140800199151d00800a13b834008008000bf1e00ec804808076df00062c801e08012bf087320800a080025900f6cc8026229e40001608000f12b4bd48090031d4c00560460280040080116f0013c880c8086b8bd0000988012080042522438c812a08047170003c0808c080023b373c288040a92648003c63e2b0000e4ba10c00400802cad007df4802021a36c0006049f48006c065230002e080611b00057c80322010d0002e08031c70066e48102155370029608093e500f9ec8018081855f000784806408085a9001b0c80300802da1002ed480140823c6b0000a4803a080089bce68508294080046916e10882de082bbc700007480181a0204001e023de0001008001b7049bc0801a,
  0x873a0b000198807a08000ef1668d480060e6ac800540a3b40006c0803805007b38800c0800f2506fc10804c08002952354888044080015b0429b0801008000fb08003d106a7d1009e0808c7b010034801e028798009c0800209cfcf2080720803c170074e480461a22900524080136d01bb78800c72f470001208017a5002dec80a292484800a0080ca7f000438802c15b630004608169a500042c801a02afd0000a0800557004344803008c04910000248078080109100767480062ed0a000380732d00018057f400018080230b00a7f080de02d2bc00405c991c005603ca780058081014b00490880240805a9500ca508056080566b01b9a4801608032f30176b88066080008b34c4dc8042d27ff8000e4273dc020202a5880048080028368aee880fc080042707e5a0800808041f90032f08018065b60002491e088001c01e8a0000208142db0002e48016080072703d17080b6,
  0xa9eb5c00061fad9800700819b6b000438802a097bfc00201e7bdc00460704e8060c080151f00723081a60a264c00420800565633ee0800c08297bf000248800aa3f9ec0014080a5a300c754803086fdbc000c03e374000a080f697000180800805c3f0000a398ba40050021a0c0028080ae4d00021c80020808425002bb880100425280018080b9d10010c880240e3970000e5ce2ec00ee08008530aec18802cc6d580010e231fdc00ae038a2800c465f58001e8084b89b000070821a080267b02207480140511940058525b1c00240212f4004e0803191046a408282ab3774000e0800cbb525160800c08006790121d880481528480034080014b4d7b1080540945661000018800c08001b100e97080180801051003420800804e8f0000a0a6454100000c805008b4f070000ac80280a67940050b0be940082,
  0x8da2d8004a12f0bc002818c8dc00381a8a54009a03708000a2cb309400ae0801b65078360808c08049ab016868804008009073c99d882605c9e280018080029507da888006097d9c50000148018046f1c00043b62ec003c090d1400140804f4903dc5480460800305318ee880540800e5d00114080de03f4ec00fe0a84a1900000881540810ad7000a2080b0080043f414f808076049c5c000c07758c00bc08111b300016480420800e7d008a80800a08001eb0982d4800c080191b000b7c806e4008f800400803b2300bc28806801e54800721b73ac00c60803e3301173883d204cb4c002808026cb004c44803e080472f0058e8802208071150002ac800e080990d000fb8804c08141b90001b080120800f0d00a1dc8038080214901b6148060080bd67002ca480060257b00064084a521000078801408040b1001400800a08000e3080045d015d75000c1d62a4002a08000530fcd808116,
  0x11b070019808233830001c0802a080588d00215c80700800059080040905eced00842a690c012206314000a808022670367708016080044327356480189ea6b40042080222b00105080c8085734d00008081da0816889000274800a22ffc8003c18b7c000a202450401ee1a21e000240815871002468800408000713e3f108012081b5e7000f0c80a2080545300cc78809209709ff00001480a82ff414001e6faf58000c08048310460a0803002b94000040877d7d0000a8802601d4d400760807591000c0082045b23a800184411080050742e8800340800d0f002940806c0803d73002ce8810408015832ef0a0805a0e1854003633cdc0000a0800ce301fc8c8044088dc1700006480ea54d43000ba0801b7f03f0d4809a08008a500a6f88186159dbc00a4080708701855480f41f08b400025145580004082d69700012080200815ddb001ea0805a43752400b2,
  0x80481d00977c80c02910a4004c0801f1b00a2fc804208004d5432e40808008020b1033140801c080007f080061702a0a90036094dca300000c80080800f2500d12c8060386aac007e081c8530009d0801c097fe9d000018804e08019a9021444800208000fb02189880702a87d800260801565041bc48024080368f03797c80e8080018506b79c85fc0b86b7b000004801608052970086d080544610e800380800d0100c398801c08016f71ad540800c02aac8002c14ba30002a1159f400a0080010d16f38c800e088e1f900002080cc0288f80028080007f080012502a949000209c2d400a2080090512f590801608006a300e16c800e080385f000508800a1b7b2400020900bfb000050803c082cc03000848803c080028d007c608028080040732ded0828e538adc003c06ad04001a080ceb7000c58800c022eb0000606f86c000408003012c736c808cc691dc016605764800aa03d8c4003c040f4c001e,
  0x8006a3c69eb8803e0803df300236c80300801ab1007a448106080074f0363008026080067f3efef480400811e9300026480a808009a30025a48078099d68f00002483800274640016080014b2ada2880e00828ad10000f8807c073e30005608009c700a91c801208004090101c080e80809fb30007508008666aa0000a199af400143e401400340834d4d00006c80cc05f34c008c4256cc007201adf800940800119012c00801208000a31d0784807e0807f39000720806841cb30002a0c0094048605d9b000060d6e0400100801e71066ef4800e1132180058080036d1050488048080118300d7b8801e08001255f039480260d2b20001c080004f07456880260805d0b020a3482dc28729c01200bcf440016080032b398e388030045618006008031a90077b88038080348101baa8801c082bef5000750808c6719c80046081bf3d000084801e0815a55002f10800c080064d057738806e,
  0x80036d091470811a08005ab03a50c822a08005fb693c08801208000d301f2a480847ed19c00400802b1300c48c801812da1c00bc080022308005d100850d01b0021c34002a0895f030000e0806408005f31db8d8800e027f1c001e08017cb00a540800c28a39800720ac46c006a42bfd0005c030878003008001a3071b8880220800869002a3c80080800af311857c8046345108004804e768001808000c108001a5018d690042168d44004e08000531cf068800c0800b8d041b8080d2173c7c01982045dc023a053e380272083879500014c809008010af0175c4808416d8f4006020000052d66f480461bd6e0001402cee8000a08006b906b97c80080804e53000404806423a72c005c0825e5f00006480ae08002ab0aa2b880220bfc1c0056080137b0259a8802e51ba6c006c5d9ad4000c1212cc002a01fea800f6083299900051c801e0800065080009706e401000c,
  0x67c32000260807a7d001084804208002810de1f0801c9e8308003c08000f10800119128761007a2d6e8400182482e400286130440002032578006c0801d71000830801808032990039a0800c03e61800100800db7042798800c0e36100050080457f0006b0803010fc7000fc2e7858010c080004f186780809e0801fe7054a1c8048080159b0483148084a5699400c4037134001a08000d3011570802408068ff000848801c348b7000724f00bc0122029ed801cc080afbb00309080602af4b000724e6e4c00f00800aab0edad4800c08002ab0092ac805008000df080022d052515003c04e2ec001e080172700cf40804e0801b41002e24802401cc0c001e03ffa0019c1edea800120a6a940024027324001407cabc005e08006fb069a38801404c8d0007e87307c0018080132d001634802e0802d7101a718800e0f07ac01ae,
  0x2388c001a08074b9000548802232d65400120800065080052903aa7100360817c65001e0c8008080872f000314801208002a18ef5d080300800cf7001e7080641fa7a800980804b4300075880520800089127be4806c081b91f001cd4801208011c5078b5881406079b8001608013370201fc80300806b9f00036c819408016e10044a480fc1fc15c005a08006f70354c880e208077410033cc835c0805a7f013c54804808013d500136c8016073c2000060800c836971ac803608056ff000af8802c080102b20dfd0804c080d8250028f8800e081356100016480b809343dd00000c80420bfd78003861371800582354e800620812dcd0008fc80120806719010ee080840811087000898801608772e1000084801e100e3000740e18080186080098f1b55b480d20809841000658804c0800f9504674080d8044070004803d0800198044f700306071934001408147dd000a6c80f0080074500fb74801c13902c0012,
  0x827c0700007880200800cb355acd8805a080154928ada4803a0815af1000c308018080b5010046e0801e2af294003292398000240800e7d2d0de8800c0809a130021a0804e08c28810000648004031dac006e080291100722081320802acd01050480ae3a1de005883c9dd00022ad031c000e0812763001e10803c094e68004608030b909a5cc8018080922f00027c80960800dc70a55d080500800139663a30804e84f92c002a01d780004c0855f85000048804808001990a5528801edcbc84000e0801ca5064600800406d45800060827c7900006c802c1398bc00400800373080071f008c7d003208000f1071f908028080259d001320803e0e9a640046080031d9bffb880060805deb003714808a225138002097740800160802d40012079c9800080802d07001268811a0811a1300206c82620a6c200050cb7a00037e02959c00e2023dc00158480a7000b2,
  0x2c204000401b8940054080065307ed2c80063cbbc8001e5cc3ac002408011d113205480660803a5b0011e881563851ac04be0831117000950804c924288001e12522c0062b4a4780024080033d0049f0803602a0ac001c0816d750005dc80780b5a7c004a16e21800420801bd9000adc800c4b635c0006081af5f0007a080060835531000124807808009779dc564801c0800e75002574802457b22c004206732000423f13440048081ca5100141c80c83403fc008a080003d069c088066ce23fc001c080170900f6cc80029f2b60000608009ad00452c8052080e7170002d0802a14dc9c021c0802a55000bc4829a0818e8300039082fa0803e810014dc8032085b80d0001b8803a0be944000e030b680012471364002a28ddb0003408000c5080028d08ec69006e08011f50168f48022342d98001e0802dd3000b4c802403dbfc0006,
  0x804e1d000348802c0803c6b0034c0802e41b46400140800593002cec800c0803bcb00133c806a080be7f0033f08060793a70002c08001c1ce8468808e0800a6f11ddd48062080cd49001408806aa5957c008a08029ab00129080e6022154002401a984006608053630135b0805e0806f1100372c8006080017b1d9a48806c08001b11080f0809831c54004500fa3600018c95410003408022e5010428803c0800c73001b30802a0807b4f01350c809213fb58001608005993a3824808418fe64003c041f0400201171fc0004080178d000a5c80c0080187d0b5af4803208006553b7040800a080020908002f900ae9d004e742650009c08001a30800617009d6900da08007790043b48066bf2948008a01ff3400100809c2b004284805a080063d06b790804208008cb0048cc803221e0c800180806f1f001f58804608023a700ce34804208016190a474880180800347033678804808006f702a37880aa8c4cf40078,
  0x8004631667b8801408002d7009af0800618e8dc00700802be70031ec806c0aac3400321b2968000c04aab0001c08010a50051d880ae0802135049eb482780274f400060800011080008b14a141002208002e700ffcc801a59544800160803215005d24804274d378005a0800d1300b4e481940802cef000904810e0800727032260817a26393c01541195a400188b298400360801b730156d880ae080052f15f15c80a808069e5001fa4803e080105101774080ba080553d00794c803c5dd8d40018081e9770000c4800a0800095239eb0801401b268004605121c002a08028210dc878806017da680026080512300470c801e0802f0501bdc080c40800f4300169881c24d0f3400140849b2b00003480120843d21000328802a8da17400b20803cbf023f1084ac081abeb0000f88084862bd00034080474b0484f8802605e6dc005a02bfe80016080595d0165b480060801bbf06b430800c,
  0x8004eb0b54ec80520800449b001a8803c0813b2b0011d0803e08043c701799c801c03384c00680800e9b0050448018080a24d007604803c051854006a02db700182080a9df0044d481d8056ed401520840580018122138001ca250700098080015102f1408010a1dba0001e0805e4500d23c808adca0d0007e080051b1708148134080051535480c81b617750000340628f8001a1465dc000608003b300df28801cbfc0a0008a08344c30000b4802c04445c002208008cb069ab080240849e01000468800e08020b1003fdc808e0801a17025cb0801401c4a800f408000670772208032080025f4664d480d20802923006868820808000830b18e8800629e88400620800fa700d61880160808bf70004ec806e076bb000d603131400180a0c51b00000c807e08005150042d8808c2e1b00020873d55000900357900056081c13900028c8024adff840052,
  0x80179f00da14805a080058100a150805467bd480018151da80078080004708006110920c9001c080028100915080080d078000360e0e6c006408020ff0db69c81560800bcf39cc60810208077b300213c8032080052f018db8801232ba2c000a08002dd05a0008020107bc000d20800cc79489048016080a91b0078908014c16d68001008085f90033188014080c173000280803008023630408a0809a0df6d400b610a98000ea080118d00641c80180800a8501101480160800a6f73b7b080140800bb761ef08804608003b9018d748056080009715af9083a20530fc00940320c400ec087f4e70000a4805e08ef50001a0800c6100658c8010080002f080010f079f2d404808089db0045e480020800c110dda3880280803ee7032e688006b5854c0036080122b088bc080ce31ed0400220800fa300a7a08024b2fea800d4ace070024a17f064000e080013d02c140802e28bbac002a0800047080010d03ca510062,
  0x80006b73aaa0803408003b30a20d880e402f670008c075c380094355f5000fe4bed5c014208001190e9b5081e8080ad5f002fe0801008000e552aac080361c7db400383420640004aae7ac00080808b0d00049c803a0817e430024a8802aaeb7e4022408054c50023fc80ac18441c00020800f47008060803008001eb008980804008000530800161179a010008080006d121990809c166208003408004ff09e430822a160034009a080010708fb088032a8d72400880455ac0068080051b004cfc80a202fe4000940c89e800480800905116e08804e01ad84000e08010f1001490806620e8940094080068553b1c4800808111fb00367481b602782000cacccc84010808000c103ebbc80964464f00306026f1c000c080003b0617c4802c08003971c6414806008f8f4001208023830026308070083310005c080366100713880160805315007c2c8014,
  0x800047081be88060080052908005db005c29001e08001cd080023900825d01160cf1f0000c5560d8000a080560b000354804a01b890001e080096b07225c8052080079d00b13080de03f9cc00e6080024b00fec8828008000fb01462880120819d59000dd480260818f55000268801e8684bc001e080ae4d002660802425784800100830eb30009d880840806157002af0801a5639ec0022390e88009e080106900ae7482940439f4011208019ed00207080422036f400361da540001a972afc0052080c3c70001f880b6080366b000d04802e6979e000020801345199e14802401d12c005a08001512e4de0802e08007790749c480d808691b100003c8354140cdc0002080263f0243b8800a0801b3b00faa48012322f50002a0812bbd0020ac80c23927f8001816fb6800120800241006bbc8084080a427003f048016087ced7000150810a03c424009a198cd8004404f5800030,
  0x80529300081080200810e89001a908058c40da000060802fab00131480367f210801a008002b300b9d8800604f27c004602da5000020800af1004d54800a0a7d480038610d98002a081b34f00206c803a53d000001e02a0fc00420291c0000e08127130007b480d212538000160800071080029504617d01860842a670000788302080003b0d9a44804601e618000808032b30015f880465b3c5c002c0801b7f10e82480be080008328207880269b198c006608018770367d080300801c810054b0804803bd40001c08002657158188002081328f00054480a604879801a66b3b04001c2449440042a6ff50003008006bb002790800608050ed038634801e080033711590880383587f80006080fdeb00328c800a08073c1002aa880b608000831cebb480a00804d8d0073ec802a13018800bc08011ab003400810e0804f7b01af9c81ec08ddc2100002c804008002510c7a04805a,
  0x565e000260831e0b0001b480a008001191e4b8480b6080346d0188088084310d60004e738a84000a08001eb0206708098047840010208256f9000a3c8034085aabd00005480140800c9101d9e480b2086e4d700007880180ce958001e02076c004208a9a800620307fc008e2ec27801c208004092692ec809808e268100002c81b4085f7fb0000fc800c080b32d0051cc802a08258590000908008080013701efa0801841b7b000e28e694400540801d5d024a8c812008003cb0083348006080cec900508880140800f6b0b297080dc0802e970835988054081037f001bf0806008149990009f0800245383c000c04c27c00c00801391000c5c80061fcc78002808003a1019848803208174a9001aa480a00800493004bb4800e79e8380054080ca25002810807808032d1008c6080be0c216c00f6080033b01534885000806a87004d7880783f5ac80006083de850001f4801608000675a7c508060,
  0x6d15fc007008000b50c150c8026083462100024880a63b0304002c080b53f00019c800cc6189400184f4b1c003c29899400120800a7b009e60802808003050051f080621fa75c0036080f27700026080240801229168d4882da0a9e0c01160d9bc8024684ec8400540800065080008b4ba57500e20800d3d3b93408012096f6c002403a89c00da0801cb7003d60812002aee00018080ebb1000350800a080023b00ab0c800e080008b0b0000802408013c301c8f8802e08003f1041fdc80180cdeb4001208388cf000288802408001a5019740803c080c893000b58805c08019812244d0810c080009d027a6880fe080175d000f34800649b190002e268e84001808057d3001e0c80deaa5ed800fe1a68040346080049d037620801e080136d006354801a0d0c30000a0878ba100005481321a785800c208021b505649480160e2ba8002c0837d0004e01c39c003a,
  0x802ea5000b788052304e54000c0823d9b0005048020080cb87003c2c800a18c6180038080199723eee8804619fe24002679de30001008000a31a5b908006c79a34002605c54800400800509084d0880560564bc04480806a9301c374821208009f7a5d8f880901e7628000608006d3002a74801c164c4c006208004cf002f30801e0800167919c7c801e01bf580034083ffd7000570806608000890e4aec8054080043f00f9b480840800265016cec80360813e970000d88024080004f080005906ae01003e01ecec006a0809b45000210802c080f60d001f48801008001e7756708802a080082307d0648086080187f0119d880180804c93012b1880040808edb011ca080e6082fd89000844810608fbd17000018822e080298f000f2480a220119801200fac3801321d2a94000624b478006c080bc1d008e2080080856203000050800a08022b704b384804e080023b6758a0806808002cf7160f0806c0800e171092588012,
  0x80a22300027c81b208121f7001178808e08002650083948134030874001c0dab74000e08aa29f000070804c080089b03a9f8802a356a6c00381d683c00060800f9514627880a008168df000138801e0a499400bc08021970f951480d87c05f4002879788c004a080223901c1808024048e98002a08022850134fc8070c7c68c00963403380516080501b005184802c03759400700800119076854804e0802ed3001e4880200800edb0013d8803402f5b0001a2a1e0400dc0802351000f6c8096080f4ed0008b8803c080007f73d6a0801408003b336339880180266f8008a1f219c005402ae8c0012081e743000368801c080006b080010f0761110014080317f0006b8801208002570129d4801e0803e770009e8809c2038f0001c6bab8800260803347018d94803c3a8f04002a646160006008083b90060a0800c0b2c28000c08057ef0002f0800c0800b150331188018,
  0x801f7b001f2c80363a9d58004a03382c01da080006713d06080060800d2b07f0b480400805b1f007284800c08018a701518c80e047e2c4002208000a703cdc8802a080043f038dfc80623b5120003a080006b1abc7481fe75c8d002006b21b000280800e6b041a60800804d530010c1b8238009220d2fc0004a9a7b400380801a1102417c804603e370008c08090fd0003688130080692f01b4388020080013d02dd48800a88b9cc003208021f10e07e080ca0801e2f0d13ac814c08002e30081ac803a2b47000006080058f6a5b3480960801fff001b788014bacce00006080028d02c9548060080357d00dc3c80de900d88034e0688b40004080017b2a4104803008004ff0035ac80780842b8900003c80e410236c001a0a1f13f000008801230b35c0042080063d087f80801e080d3c90007c4800402661c002402199c00b43437ac001419ddc400dc,
  0x1259f800280800d210550c880660a1f1c000c1950fc001a0800c31006ef0804e080467b000344800408000bf04aff4801a080257300f5688024046db0001c080023b0497e88024081f6f9000bd0802008059b10075d0804e0800bfb02db74802a0800139080042d029e0100700805827000ae08080053660020a031ffc03c60f6080002808001d305d3f0807e02091c000808013df0022fc804604a568003c08006ad12972080120b4f3c001808001c908003130125050096cf20a0001808000b5080015d03cf9100180ac74000240800565a048c880420800a310359c4800e0806d0d001058802231470c0084039a8c00303e757c008001bcc40004082192f00093c801e0a0ff800080333c8001e080065301118c800a0801b4f005ce880120802da100a8fc80bc08759a100002c800462f6640048082b69f000174806208030a3000d308198206b600028028230000217a94c001c,
  0x80065b0871108178080100f01c02081b008394000f0080038b0188a080980844bcd00007081f8080085919b940806008052c90004008004080059900df08802c080170900caa080780800db7106b5080600bec9000101db830003608001fd00f624802408001eb75defc8042050988002008016f7005698801e50ae5c0024080799100406c804c1a418c012208050ed000718801008047350064c882a80802065007d78801c0280b0024e080a2290009f480040804be300138c801457ebc400ca86c250002408002c53459188002080349d000ecc8010080139f002124801e080069d5a1ea8800c0782d000020807bd3005a4c80b40800a210135348124082ffe700006c803608015cd175ad08068080bf0b000740800c032ae800ae081a099000f1c810e821210006a082908300018c806c0824b1d0000fc807e080133704da48800296c79c003ab28e10000608004d5003654818e082f8a30002c8813e080cd93000884805a,
  0x338a8002a033ecc000480cdcc00060316e0008c08d5c800040800f5302880080840800827030d688020074f78003c0a3dc00030080061f0e6aa0806408000e584faf880a80800455031188800c0801cc9000a5080fc5ab7d8014a7216d405de0e90d80006080510d010cfc803a0801471072e8880684f37f8001e0801bd9003b6c801e080031dd9c4e080060806ebf000254806a0800b99005940803c08000df0193f880066944ac0026316790006a8078f4001a080018d02e29880280800b6f2adc088026aff8bc000c04e0ac001e892a3800a0056658003c7281c0008a15a314000608056d501ec6080ce929f3c0054d89fd40028d5d17c006e6ca190001c0800089b7d87880200801c27006368806008228c5000c08803008013eb064ad88036058c9c0016d8fa8000322c67d40060080632f015a048126,
  0x844a8001611b29c0036080051767b5d0801a1d8c0c00460800655016e30801a0832a6700015480a20804e530134c88042080016f09668c804068664c0006082f16d0000d8803222230400180319540028818a3c006c08027c100120c81940e2d14032a0800af101111081c20ad11c012c0800517297a54800a0805e27000fc0801808043cf000db080061c089c003c02151c008c0a8874005e17eba8007a08000712bf214804008005d50a82c48038080058f29453c80160805363003a688006080078d0a794c800e0800a6700248080120806db10021ac8022071f2800380223a8003a38175c0054cb360400080800029066a9480b8080952d00024c81140bda74003208005570db38080eea1a45c001405e3dc06900800b8d01135480160802051008bb080260230540022080149f38e0208050080007f073600801608011f5021dd480240800db700c2c48002,
  0x8001333744788050077e780012c4922c001c08028bd001eb480c004041c00240800fd1000e7c801e0942e65000018802a0800b8d003084800214cd40003a08017b9004d94806c080281f00ab8480360801ef700ad58801e08004eb23379c80920807f390007888034022740013a28c264004001ae2c0234080033b080037300a375005007cae4002e6d85b8008c0800ce50011b082e808542ad00010080580801d2100ba90801801c1a000600802383014be08002082fabb000254802802ed04007e5c3d9000b602a40400520c6000004423ef8800302d29c8004208006a1012014800a08006070800685003781007402f968009a0bf3340036627b28002c5f10a0008e57b76c047a051db0002a08000350856d4808a34483800147d5000000c08004ff00beb8822201fc54003408009f7018b64803008005a706bed4801408a7d8b00004c8036,
  0x809caf00d99880540800c1103d740804ea0b144006ccc6804002a08178610008e8815e080079f00efec803c08213a300035c805a07a35000ac0800b1522cdb880420800c4100d4648128154bec000608003cb18486880340f96900020a4fd5002947daaa80180242158007e080de7700025c800a30f1c800120804db30031bc80260802e7f0007a880ee08050290002f4805a8c0fb8004a164b3c004ebe39a8003a0926dc003608006d3011718803e1673240082080043f13132880d875f648000c08000a308000df0cdf21000808089810009b08058080059f0048608024080023b8116f8801e081013b0002ac8012084a1a9000048807859c958003e0805437003dfc8082097386300001880600804879002238808441250000d808014b7004410800e03015400ba09219d3000040832408001b701595880840c4430027063785000b4080390106ec988072080a90700a5bc8016,
  0x80128f00484480820747c0000e032c5400128bcd00009c538a38000c08033250174d080cca001080094082a0bf0007508012080002b08000e31d5fed003c080041b5410148102080016f02d9f081760217c4011a1c64b002623d72bc00620804ec100059880583ff40800f80c003800cc134b900028080023b07d8e0800808000e3523ff0803c046bb800122a73cc004c1fd814004e0800623096540806c0828e4300016880360f9f84003808053db00373c802208519d90000d88024080001f080003daff50100263634c4002a10112000045e70e800188c6ad800cc68625000e698917401ba04239002de0800185009d0c816c08322b500048c80200800eb911d1b48010089444b00003c800c0801fbb02c5bc804408002090800295012b9d001e0805fc5007a8080846a2cb8001c08001eb0111c0803e25d5f4001c080173304b7bc800252b2d80010,
  0x81d740006352fc8005c0802bf30697f0801c080061f03d9c88098080a3e10001e880badcd03c0018081fb7f000094800a154e30007e03d3d4003607e1c8009208006ad018284818c01ea2402e203681800f00806f53000ae8820483ae800028036630005408002230562c8802610417c003c17daf4001c2a7fa4008c673db4000408131a1000f84805603eec0004c04dfb800240801307004ce08030c6888000361563fc0008080097707e644802808003cb07f65c802a03c120021201ed640030095424300001480220802ae3005fb88030723708005a04335c001e0800ae700940880060800a13004a1c8084080213504895480ae08000c508001f720116900600800fd900fca8803e080366d073754802e0b1b400110a920e0005208039a1000ad48168082e52500026480e608042dd022be0800c08c632b000038801008001d3336cd88032,
  0x282a84001c08007270092f4801813f14c001a803ae000a808002cf00daf08016080044f00a35c80360790080014080eabb000490808808002a122038082fa08005bf018a5c811a0800407005c8881e008013270cf49880a40801345001d50800408016cf001ea8802427720000680801da70037708042080181d22fc9c8006ccb2a000240800d6943ccb880dc08000c192aae0801e081c44700029480320800ceb40f600807802021000340bdf7800020800b5d14231c803001c4fc000a080bb4b0001508002139864007e17c230008a40f8c4003c14e054003408001150132cc805008027b900b0cc81a4341624044a0800347067540808e0804dfb013a4c8002208ba0005808014e703f7508002081c73300012480a204578800122663ec0030080793f001964800479a304003608011a71c2750800c08021dd003228800e080594500230c8040080023916845c80062fab10001e,
  0x8043e7002964804a8fba6800283a42080368080bd610085e8804808015650212f88024080020901f5b0804808002e70053208052322c1400120800151080041901bcd900360866faf00005480600800bcb5b68b4808464a70c0122250360005a0a5a4c000c1f1ee4018033ea5c000408002a10054fc800601a700002413d17800421a56bc004ad21b2000280802bbd00e4f08024080026924b328809017fec800120805f6301a64c8050080f2f900010c85d069aa1400de0800af100171880240800ae70236808004247de8005a13f1c4001a0805a7f018a30800a084c4210003248018025cd4004208009c704f36880660818d7300201c80120708a800660803ec5000ec480809dda2c002e080183b0158708006054114000c080065b00633c80142a09640078080732b00d16c80160cf768004208000350b250c808005bb4c007c569fac00c8,
  0x80141b0401a080260800d3f0e395c800c37549c000c0808eaf00670480100800ec304632c800e041c6800302c7568006c057bb0004001c5f0007405c7680028066f18001a423c1c009c09dfc9300001480660e878004808e888001140802c69098dc880180802ba5000c28801cafa8500012080170f0f95c480184b2c64001e0800a670031e0801e0800c2500383480ea080076d79f29080740806a8d0104a8804240bfdc004008004cd003e4c80060bbf08000208002ab00eb0c8012080060d00a190807808002bd00e240803a080ba6100024c803c0805fa1000abc80600290dc003c1bfa1400361d25f0000e0804d0f000c8c8010098b1c100002480f601dd18017a0801d75017a5481460800f673040d8804c080554f001a7082a20801ec70f218c8006465c20007245044c004008adf2d0000548062082bba7000118803a0815d9300066c801e08593150000d88006,
  0x80079d01f23c80180800dfd00228c800231cec8001e0801c55006eb48046147d50004e07f9ec0042038a30023008103f90003508396082efcd000404802808017091d90c48122b6eab0004c0800049073728801a08015c10024448058080305b03c9e4802008002d7023dbc80100db18c005a219a80000c08001e71e382880080801253004268801c0781200066080015119f974800c44ab7c00487f66a400800f06ac000a08007cf022b18800c01cf80004e08005cf007d1c8038080b051001b2c806a7b4b60000e14af7c005438cf14001608002b3905610801208dbdc0042080664700c5e8803608013490dddb480025971180024870d70005a41972c0004080195b00311481a013ea3401ba0ce8e0017c072bd800ac0801ec100a1d0804e08000df1c85c4805a0e49c0010e7db83c02b8b71f1400240806cb30133748006,
  0x5177c00f4080cd5b001a34805608005d1016c2880221bc50400384e511c001c0805e690005ac8002994f7800120817fa50016c4801e2b21a8011e08007270bddd4816a2ebaa8001801c5f8004603156c006208004b1008558803008035c3029f6880fc0802795019c0082c85c1510003808079b1006e0080162d60840002157ff000240800551032ed88082080007f03e01c803208013eb0024e08054081f11d000098804608008152f52e4804a0803899054b18800498847000c07e273000120235a4003e0809e330010d0805402aae803480819e2f000ba880360831b0b00031480303f7fb4000c08010c10fe15c800a080085d00d80080380800989606f7080f030cc1001320ae41c00068d07c00004087222900004880360b916c0018bfdabc001e0353a00026080166904cacc801cbdcb04006605c67000a20353dc00c0,
  0x11f44c006a0847f8f000078809822659801000800277006c788302594e5c000a080102b20d480802a0573b400200ced1400243f01dc001810351400480bedd33000004811208003fd014c40800608044650107c4836c04b6cc000e080058f0800745004dc1002230135c0014080517901fc6c807c0801f67015a14801e08000bf0bc0a080020800d55041e6c801208012470012c8801208028f7000604802a07498000b2080082723cd3c80080849b110003c4800608000b52600008166082390f000d44802601e4880070046038010a0801a1100163480e20b95b000b4157c0800420800b1b0150cc802c02fc5c005a05111800cc2984e0000c0e7bf8002a0800d2d0690348064028b9c031808868c0008080038f1ca774800a08000c70239b88080080166d0062488030080a001006ff8800c080119b028d20801c289de8005c2499b00058d9f500001a,
  0x1ec9b400aa08005cf0491c8813e01dcfc0466201b4000782c42d0000c01a838002c29636000a00802ce102ef208018b558d0004a0261dc00240af214004c085659100009c801a3af22800728297fc005808001371d2cbc802408091f300026480420800a971e0d3880a40800dd5002f20810eb0d0140010081dc6b00009c80600249b400900803ea100134483260662d802dc082119d00010080dc08057af000858803008004451309988008089a7ed0000688010080bbb1000738803608007c30074c4800e080544100e3b0800c0a986800060800b298b8b0c801c08196d50001d48032080344500151080641c58e8000e1bf3c40166100001f5a4ec0801423c5580004030990003c0c1c68007408029c300113080160b46fc007e01a3280014087f70900002080063c0f5c004011e62c00a20802027117330805a080167518683480e0,
  0x80195101b4b4801e080050b03d898802809c138001208005fb0126e480200c68cc7000004803c0b7524003008001fd0c9bec800a0ad538002a332a9c000e1c6748002a64558c00360800fbb03728880244bdc00002a04c79c007008695770002348014081490500039480f0084da0500029c80c4080009d04e26480de080a2b3008b80804e232ddc0008080189b003364800408001670251dc807a706ac8004e080217d005d94801608001a5008f1080141a90d8003c0800d010015d0803044951005080800043778800800c0800acf38e96880120801f0f006edc8018080867d0012b4801a01f22000e40834fa9000068800a081d785000174805408004270365f480c608002bd2717d08026080823f00183480243dd30c0028080ae2b002f0480500423d400600800949003fd481660801b55001740800ec0acdc003408001fd016b3c8012072bb8008008021950020a880180800e210017c88046,
  0x8000b504ef3480160802983000a988060050ce800240a200000240805c7d01c63880c04a1498008a0802867000834800cd210d4005c0819b6700011c811e08007b501777883c80224d801140950353000020809c080fadf0004d880405861e8001808474f1000138800c7a2ce000a893ce100006081c23b00180c80360801f97000e588068080280d0047488016080033b29ef2c80064670d000e64f94e40052080010d826b6080380305f000060809469000224800601a4c8001e08000a308000b3076e9500305b7dc4005208004c100cfa880c6083143f0007148006063cc0004a1b578c002408000df0ee61c803c088abad00001c804c080150504ef0c809e36bb5800ac08006d30b9640871047c8a0000408069f700c0d8802a0800ae7036dd4803069f5ac005c0801b73007f24802408001a3133724801c1e6b64000608000b5583b608014080a7b10015c88064084a2850003f0806e,
  0xa4d663000008804c080013d0faaa0800c080417b0262f8803005e5d8004e08002c50c5a2480e60524c000c008002cf00794082ce081a2eb000f54812208029bf05de2081680805c050152f08028081b59f0000c0804808238c10000f0801e18000074ea5fc802a08013ff00fea0800c44a82800440800aa955cf0080be08012c10138848038081e87d00061c800a080031d00bd0080d8236af0000808103cd002140801208027a700d2dc8034070914002009ef9c001003267c0018080fc01003d44807e08036e30038b8811609bddc03f650e61000e40800b652c3878802a0800b5189d1fc800a080078d2c8020807e08001df00f93c8084039594000e0800107344fc080220800a575c50ec800c5d4314000c081ffe10000fc808a49aef80008b32ca800460800089040ecc800c955d1c0072082b6000605df2a000361fd19c00c20297b000960942f0f00003480061cfc580042,
  0x8022e505b4508046080341301b3b48030081ecc70001448018080747b00b6dc801208045e30004b081080800805172200801a082545100085c81b0054fac027c0804e1700172c823a080013700c100800408052b1001278801ab5fdb4000408002591de8fc805a080ee09002bc88048080648d0002b8804a08153910025fc801008023b100105c80060809d5500052880029bade4008a149560005a0a2094001e3c6d100064241ff8001208007f700c45c801801f47c001a093a60006a069ffc0080080049d031fdc8012080e695000a2880fa0805a9d0013ec815c08021b300510c816e58d3a0018673a5bc001408018ad0dc55c8100080006702b05c821608001cf423a80812808000c73470b080480801b23000f20800a0802b3f000a748006395b80001a08021a10246c4804e0801087017350802406dbb8002a26726c00300803cd1002cb480225cceb000380801669001100800c089252d0001188018,
  0x80035b0ab3bc801e080a1e3002ec0808a099ca7500001c802e03d1700002052d8c0256080f9a9000de0804a080018502824c805208203800060801edd0030fc80081dbf7c006a021bb800120807dd5007d4c808c0800be9379094809408005f3005c1c80081bead400060439d800d20a6f34005807d3dc00620805a1f0004608048080043f080048b007431008a37247c0012039dd8001e0c05043000004801679a310002a080db31003384813208013df01c33880140802cad01d7d0841408002cf0058b8832a0800a85004a54800a01aac00026080490300035c8034d6d934006008021af1577f480240800dc70c66b4801408004fd14014c80040802501033dd4801e778908000e080de610032fc8016875790001e088294300009c80360803bb90006d880420800be101748480e0080020b2a413c806a090210001409033800360800c950023e4808e08001f33a8720808c02a058003c,
  0x8000b5023e8c80260801a4d1128f880820802a6b0025bc805a01dd300014080032b005de880160800a9f30ee74801a8bc3780016088f35100003c808a08006fb3fc0d88056080681100943c80c6a317100066595f94007e0803e1d0012e880a247a9d4001c0800125080015d00cabd000e0801dd700ae70803a080189d01563c801e196e600050080e40b006f808076868a94019e023d780152846ea4003c0823f93000094805a0800ae500bd5882ee0c610c0048080918500149c80420803aa5006428803a08001a501251c802c0816e05000724802a082481d0004b8803c0804ee9006b0080223d75a40024923f7c0012080008920dbd080ba080076d0e1ccc800c38a6e400128f0460007801afd0001a1e0724005a080332b002d58806008006ad1880088028080e25b000348805a080f67900657c8126027a080090cdd29800cc080002508000830ab00103b4080009707c12880020872dc900004c800c,
  0x278930003a080021d1963d480a8080006b22caf480440802ff5003c2c802435db3c004008944b900005480208d638c00be02b98004380807c490013b08036082625d0005348008115e74000a01b48000260800e2f02cb3c800c081c0c90003bc80f608082d50004f0806401f458002408000a30b1ae080381be630010803896000d60a653c00d408009a900a6f4801608063ef000660801401a578000a080010708001391e5e45003e080346900044880300ca568001c052cb0003208009f704c3c4804608022a30193208012cda7240020080eb9d0002bc80340800bb700831c808c1bca0c00124c02e8000a08020a10008ac805c0804253002aec800a32c11800020800e7d55b97c801208874f900011080a01edb9003e601b45400b20800359147660801e0802947015ad480d4cab05c009a09873130000188026081286b00014c801e080364f0016c0801c08001a301cea8802a,
  0x2f6b0007c01da78002005a5c800180800287026608800a08005e704b5c4875609f468000202a3d4001873505c00160899aeb000078804406850000160adebc000e08000ad08004b1057489009c0800e2101ec808058c50910000c4c0ba800660803e05051d4480263a0de0006403b808000c0cc6c0005012d82000660801d35015dac80360a74980040029b980006742a0400320801a1714489880180802ae30015888106338b2c00360813a3f000390800e080038f0067c48012a41f500028241bc0000208002810156ac802e080775f008a6083b67022fc00ba08072d9001580802802c07001ac5d8b48001008016b50087d8801a080010d01ff9c806a21615000b60761cc01720403200002080051b002dd480100800151013a4c80320601a800f0080026b007a08803a0804b85000c24800604b8580014,
  0x8001cf037234803c01fd3c002e21dc200008731e700046080226300cf0c801ea4d0d8001e9d446c003e1e77b000122433040022080035f0056e8800c0821a0f0010b08030080062b673a7080380800161835a00801612762c00c0080910300e2bc8042080062f005bb080481020c00054080374f04d568800602c13c00260800e870e1a408034062598003001a5c8006e0809133001bac8004080093534881c803e08005bf87ee28805e03d4f4079e08037030298e08014c9e7b8000c080652f013f60801c174df8003608611a100009c80380806a87010244804ca776fc0014144464001e0800b290022f0803a0800ed1050fc480620817551000e388022027bc400240808e1500189c801e08000250e8ad0803c0803821043968800e08075f50011ec800a1ae3f8001a08083dd002a1c801208018370044f080160800e3b6bff948002037120001204568c0036,
  0x13d0b400b808011d701da54804e0a51e0005c0800133080079d00e69900ca023fc4002c0254e4000c080051b0060a480c60800b99014678817408055510118f0808a46b764000a0801931000c788048080622100412880a808005e70098b8806e080020b07c79c80220807973006d68801a04852c001608027b3000d9880300802a5f00de1881040809fe5004b80829404b278000408049e50055b0809cd41a080042080041b006b048050080944b006cdc807c17870400140a56ec010608008db0db4988014080486b015fe0801e7a36540004049fa4003808039ef001cac80220275b80054080042d020700801a0800503008554801c080010f0e580c800c33ed3c004e0800e8f012ae080240e32f80066080e0b90030fc80c0080055d015594803c080028302060481100edac4053a0800191080019905c54101360800b11001bb48038080063d2ea4f4804208025190084e0803c0800851011ae880280800373005e688032,
  0x515cfc001808003350622c480301b174400b4080388f0249bc805ab8a91800a80800683107228806c0802fd1005800822839fc10008a0780c4002e08003a904f44080060800151069d5c804e3cf6d8006608139690024cc801e08628cd0000f0804408019ed0070e8800617072c007c080026501062c804a1b0970007e08328550000d480060800e2f4a27a88064080010d080022d0151e100302afcc0004e080238f048864803c17dcfc001e080012508001a30a1c71033c08022e500f01880b4065670003e08142870001f4810208009d92913b080600800397004210823e2f5f2c001a16226000120800c6d01c5c48024080161904d434809a080016708001f7014b81002008003fd025f40800a0a0379b00000c800608000c702d5a080d21dc1e4000c080103d00135c803004c11c00260a80529000008803c084265f00034080361160ec001612da58005632f384000a0800281013c6880861577cc0018,
  0x800a8100301880260801b4f0d01748012036d1800480801ef700df4880223f71c40042249960004a0c8dc37000004802e08083b100069080021061b4000a080060701915880b40d5270004208010fd01d2d480323ac4180202020994004e08077e1002238802601b91c002a04a4e80028080042d029bf8800e11408c002e08041090003c081760819c1b000ebc85148a6b94003c0352d40044127984001e0800c7701dd50801203e42c00183d948c000a080089b001c6880123a3674000c0801915000abc800821a7a4001c1aa6e4002a6cab900024045078002008012bf00e588801e0ac954001c1ff44c008c080055d012f1c80d8080faab0001b4801e0832dfb0007708088080521501de2080c8080003b1137d0822030fc900012345714001a457198005213ef0c008c0919f030000148066081cde70010d0804e,
  0x806f11000adc80160ad5f800f008005b3007f388080081d82d000a78803002dc38005a028b4c00c40800bb7057b4c821cc3d6a4002608001cd1cac48804e4c59dc003c080044500e27c8084080153d000cd48094ba525c017c88ba9401c6c48e10001ece10fc001490e7ac0004071f1c00720296a0001e080044f0136bc80d8079df400320857f5f000070801e080268f06910c806608023e30013d8803636021400184917c4004610000174ca0a0801e08000e3b5f71c800e081eeff001078807e06a0b400640801c81000894800c08000531b10d48080586ea4000c047f5401980801f4b005b248084033e1400940806d390163d480aa0694a000340241f80072080476f00042c80060800f3100f52880720fe9c4005a04b330001408025cf000f6884007a7cd8001e0801e4902e5e48006080026b25fec08054080644901c5d88018,
  0x8075e5000200801008003710f186080b40a36380306080062f0024fc8078080391d00b57480a8080006702df54803c08041bd00669c80b4080b24900b244801a08017e11b37d8807e080026509332c803c0800f5329b7a4801808000df08003fb01fffd003403285c00a20d9b180006450ffc001409181c00543bd0ec001e79ed3000840894b77000058801e080049d00e3b480fa081b7bb001878803816e29800f0080059f006ba880ae0f2dd402bc080326f02df9c828a08f50e3000040801008001676b61608012b9133c0002ab6d2800340fcbd0000c0460f80024af5c3000500803ec3062cf0804008100b1005130804ecc546c007a08043ed000380801e0810f7900010c80040807a15001b9c802408001d3008394801a037b4000280800455031470803018b31000024ecb2c0094348204005425895400f2175ca8007ea7501c002a69a0e80012,
  0x82421d000f18808a03141c0038080259d00928c807e04ef580030213d4800060806f650054d4801e08016db01a0208010080057798f280802606f074002408023510030bc801001bf540038080010d03e7c4804eae5d40000a01e9cc0092227f3800583f1fc8003e131234004e08aca69000040806608beebb00004c801e02fe780030a59a18001609b07c00c2080276d003b988372080136700e894803a0801aa702d1b080600b5e90002614363c002401aa7400a60800a7f0f411080680801c2d00e7208060c41660000408011fb0cd6f88032561ed40072080158f060b50812a080161900182480180800a49212acc80b4080229d004fbc800e08025ab0018b8806413f500005602c7c400a608007db143958800c0801c2b015690800c08010bb004c0880440801279045e9080340670380024080003b697620803e0f583c01001fd1fc0092,
  0x801edc000c080029308e83c803c0800f2902925c80305a3d74002c080042d0e1404801c0800bc3003ffc800c080052f0034a4825e0448c801bc0800241015d508152080198100422c8004080001f08003011484350006080058f20b818803e4005dc001e9a9d00007008001b7020e20800e083d35500013c809c0801319015a9480462070c00024046c080062080877700032c811408a272b0000bc818c0c853c0022081a7f50014108042d3aacc0048081c3b50000cc80140bd2e4003a08ac000020aefa40001008054c5001aa0807a0800a7f005b5481ec0752d400fa5f0b200002ba515c0010080055d005c9480261f7f9000060804285020e84800a1c0830000e02625400100809ce30077648006081569500052881fe080ecf300012c837214d5b8009c56bd10000e0506d4001c02fa6c00262a8ab0001e1f6964009c27389c000a,
  0x8009a30025b0801a080587300c88c800c1ad62c000c08026dd00421c803601cdc0000a13c08c007a96c3c80078085869f0000c88048c1c94801aa169f34034e080234502b6e8814a0815b890003dc801c02a9240042200fb8004808018e500acf8804e99387c00060924c0004e080089f0085bc801e0f2ec80006c707ac002a08849f7000078800c0807969000ab080c008034af0365708006cb53a400180fa02c0030080156b012a8c8030080904f00f92480020800293103690803008037750016d080301000095032db080288674e0002a080010724e58c80140801e13000d34807c0849015000054801a0800649007378801e22702c01302ec2cc00240801843018f24800c05ca3c000c023de4001a059dd0000409631b1000018803802aaa8006cca3a6000ac853ab8006e080637d0030ac800a08008c369688880300800ec3062148801e,
  0x42457c0006080429d00065080c003a430020854eca0008a083331700009c838a0841c0f0000d8801a0531c400181c0e74000a08167690027c0803c08027af067c68800e081ed8100023c801608000a72d1e00805a0800d0f00909c801408015490ca5448066080229d14477880fa43ea5c00f266c280000a0803daf04035c800e0800f29179a5080dc0247f8004813a538004e080020b080048101f88500364bdb0000627bb074001e080008308840080120805c510271cc804c08076b70005c4808c084872500048481ea0a7538038a068c7c0072080018d0800283011e2100140841d1d000088803c085940001c081dd3d0002e88170392fd8000c9e2810001e08005e7164f3c80600467d40010064ac4004a06742000241690e8002408061390014508016080403f04f4dc802608020511062388076b175b400a403a1d4001e08419cb000038800a0ddd8400a2,
  0x4e01400185cbf6400340803c9702f9348062084f3800c00804ffd02e7a882ee04c89400120dd7f8009cd13980016e028c9c000a081c35b000150803602c19c00020806c5f0030208048080011500e410800a0dcc140006174270001e080018571a4ec802408000c7080032b01bbf5003c072414002603578800760800611012f0c80ae08021a10110a081080a3770003c0804b31000c7882f008227fb0004888252080037101ed2480120810da50003d0800a49e8f40012100006724f108800e52e454002208002a12b3368801a081a0cf0003a481bc02413400ae487f9000480800833008f80801c1aa1c8001a08077e900f0a4806a08011630075c0803010e7e000780984f00008796c600090046cc001b4033d3800120802bf900090c802a31a6a0001272d8fc006008000e336258c8006080022d01ea50802a08049b500d71c8050,
  0x810123000138804a5a994c001808016090016fc8046a605a80006086076f00011480c212ad380028699d98001e08004d500b22c801a080d933000178801e080020901abfc80060803d0d054220827a08009437b55ec81a608017cb0074e080d6025bb400720f7ef0000c0800241007788806e0801c3d0a9f9c80542f66d400180f3b3c00160f9678004808015490010c88228080050b0591a880e00d92e8005a08000c10800397021b85002a62e5d0001e080220f023dd480700c2c4c003e0800905004388803a3b37b4001e1614d8013e16d60400126cdd28001a582f1c001e01cda800100802f7d046848800e080299b00299c8018810db400820842a1f0000d880148597c0004003ccc00006080244100096c8020080002b11e75c80840fbf6c002e0800be90646b0813808003377733a08044084b51b00009880b80803ae50011b880d40800bcf022c008036,
  0x803bd7000ea08548080103d00a4f080100800c836180f0800c08002e7005b38801204ab8c001e0fc918003208010c9003854802808075a1007fbc800c042e94006c36aa4c002a0259800030081363f0005a0800e0805ddd0002a4800406dbfc003c08002bd031a94804aa300d000760cdb54003602509800120800dcd03e8d480e60b3048001608005174f5264802cb6947c0034bf1594003209f0880018120968002408001cf0415a0809008a8bcf0000408036080040708007450064fd000c79c46c000a024e28001209102d500005481400dcf9c00ac0815b150007bc8018547d940054092ae4300002480ba082965100006080c8061e10021c3966f80394081b2ed0000f0800c1826280002080020b98dd248024038fa40012815e7800b40e1200000c34d438008208000c707a364800865059400165a9d080090,
  0x2dd6b4002e0800815004ec080126bc5a4000c08546df00003c81260802225005d18801e080123700162c8042080004f1471988002080033501d734803405e6d4006e02cb90004208d1e4000a5114b800020dcf4c00604b5f4400608fda3c000608000a308000c126eb99005a0800c2f08c5648046085305f00025881020800841023acc801a08fef81000010809c05192805160800fd122750c808808002e30efc1c800c0297fc001401b9a4001c080023b0080948086080157d28baa880520804a030141b48038039224004008047990062dc805001d3cc002e0802f7503c34880840800d0f460200802613a894001208929570000d080160cda64005a484ef00012080004f080016f1946f5006009354c000e32903000542b3af8002e0d1e8c00022d58e800a0080050902f328805c3ac85000b2080160714213480024cd13801183ae4c8003c,
  0x4b4a8002e1b6ef40014081a2db001024801805446c002204bbd0001208165130013ec8096b5590000440902c31000058804c080357101272080aab9c894001008007eb018bdc803c52efcc003098deac004a082b0e1000100802a08a2bc004e08002c5aefc10806615b05c00102e7a0c003008008ef014d24802407b36c043e2aa80001d40813b79000138801442f910003c079f48003c0805789008ec0800a02d39c005608079c9001580800a0800dff07553480689e0e3c00601c4a6400226eda6800200812d9d001b58803c080648d00bae0802a080dfb7000be4807e6693d00010080052702ea1080120801ec500e49c8020088146d00016c808a02afe800244c7cb000361cf6040052080179b0084608026038c3c008e0802303003678801e080026b037a4c804a4317f8023e09384d9000024823680b2800132,
  0x80071f02114c80160804fa903cba080380801acf0085f0805a3995ec006a0f7158002601d014007e08095e9003aa080060800f2500883480127a219000300800b1b0c5cb0801e1d176c00d208000a708001753dad110034081c0e10001f880d4080843b000920805ebc085c003801a12c00060561f8000c0eb4f0004e0810c79001aa480160bb7e8000208015bb0027ac802408005990062fc8048155ad400d03942fc00505f936c003415681c003e08022e5000b0880f40a6f20002c0802d9d000998806c7e0d10004e0333dc001e082ed0300015881b00f3c28017208021c7003714800c114e04002a080a64900a4b880060801625006b9480320822ccf000118808e084469b0004bc847a0812e6900049880c208007579f05cc801608018430e0bf8800808001cd0f12f880340800151031f80801e081c2310000e480c208001f303644080060801115179df4802e0800053038b088008,
  0x36b7e8004c0801e6d014550801808024b50306008006080087100981c801408025ab0036ec805e276150006202899402fe085b43f00003081dc080490300131881687c8b3800ba34349c003c08006a300350c808a080059500adc880040841f570000c080120924d0b00003c804408032c900632c80161225c8000803a20801726dd5140020069dfc003402958c003238df68000a080003b080014b47f4cd0062bafe50008208003c701e56480080826eab00067480a6061d70005a0801951017ea4801e0489c00006080008b102f84800c080020b08003f5012aa5001208000c501c18880a80800da3009b8880f008150430032b8828e0825bfd000d8c81d408003fd00425480780805713002364800e261b6800cc07892000423514f400280800581005844800e0800ae5003a30807e08005db0078a48042080155f000b90800a0800dd5001af4803e0b4c200024080ba79004528805e080ba17000a448008,
  0xc1b28002e2a488400c8080a7bf00c07480060944eff000010805e0817b5d0024fc80240809fc700e94c80ec0802fed0028648244118f8c02842a32d400a005b41c001208005fb032b2081220801d4111c6ec810e04ce40001208006230086ec801801a72c005e0800dd35227b08018080c93d000480803e0802b27009cac809cb3d6ac0012082e8af000838805a39eabc000a085e600078034950003c08015d7059ec880ae081ef4001215d3f8001274a51c000c080163d05a65484a0081786100214c81f8080112d01c0048006029980006a0223bc0054080d76b0002c4803016e8ac001208227990007808018081b7bd000d50803c4db51800267194ac00162e5d2000bc0800371053e18802408092c3000d60802a08056ff00116c80160d77600026080064900422c8046080030101c8188030806b9800e608a524005a080835d0119388150,
  0x8004070093f0805008005b3003410800408004e118f468800c080014b02535080780800293017e808002360b0c000c0802bcd00298c803c98f3ec003c080098f003d8480280802089000c9c809c08002570521ac801e08020ab03d590800e08068390004848060080010f08001e71589d5005e034de800fe0e363c008802afcc0038053354002815f1bc001408000b3021e6c8136080017f014f2881b008000fb167ec8821c085107100006080a808002f5022a1080a80800115278e80800e077974007e3dc238001808001af080024102859900300800515007058800c080017f0db5c0801212c9c400300800a6f001ea4800a037518004a0417040042080e77f000110804008285d30008d0807408001011156a880fa2de8a4005c0802bf900295480ca0800095080014b490a59002408000e50af920802002eea0003c0800151080015b09b849001c08001a583aa50800608043f1002ed4801a298330002a08083ed00073c8048082ddaf00034c8012,
  0x46c01c004e2382b000040800d69043f68803e08003715ce544800408003d7b2dde480420719400026080a29b00998c801208ae0cd0000508034080013300c70880242197e0001e08531400600d1bec00322d55c000ea080040f03abdc8136056280032c0592180028056bf8000c05a84000aa080a3010017bc80fc24e77c00e20800199082b9080f008008bd015450801808007db03ed608038080f2b9005e10803c0800f0d003ea8804e0801feb0019fc809a0800251026ce88008148c78000a0801a6b090bdc803c0800bf500918c80540814c6f000bc4801a080028300c17080220802c9300393c80080807ded001a0c802841cbbc00380800449bd323c82dc08003fb00800c80780b1a1c0328080018d252f0c8018080026928dd0c8050087af2f000034803c08c25210000a480520800fd90428b8807e465564004408350b700004480280f126c0042080085f024de0801e0806aa300a4f4805a,
  0x8017c900755480323a3d78001c080038f0047d0803c080006708002bd043de90002080b1d300016480fa0800097517e008072080230901350c800e03850000c608001b701a7d483520807d750004b081e00802fd10013b0800c08d1c35000018805c86dac000240800b6f01fec8801c10000137ad240803ecf277c000c080532300728c8006046ba000dc080004729959880240cb460001e1c43c400120801d3f0e10c0812208000f102257c80f608004a300535080ea0800c2f349c04803016239400720852a6f000188802805eae8000638e80c0026a12990046c08016ed15a068809e7ce0c400180804b6d03a2c480467f3200000808009c7176dd080dc051c48000e0f799c00640319440024034ddc001208074b7000ee8800c08002d7007cb08012298c8c003608003b300aa4080322d235402ce8fdcc00012086afe10000cc804808258650006cc802a08003130065288026,
  0x335e80001e1aa6cc00360988bd50000188048080125312a8188002085c2090000c480dc081ad4300071480388acecc00420223280046087f50b000114801a08041bf004588807008111fd00067880440800a7f02cbf0806408005cf1d521882fa106e9c02d208010bb2e3d5080100395d00086080155f02a40c806489775c00602de48400a40805ca700061c8006019f78005208000df08002ab02d96d00120804bf7000b408008080be93000a9080a2080004f0e48a4801c0802a8900114c800e08045550018e8800a0df5540050093bcc003c42847400820800e3501edc880440800dcd08462080522d0b940300080044f00e0c481ee0800b99001e20806c0c19480010d78a58005c08c87002bc6b9ec800140207b0001208004eb03f884800a08003a90125b8807208150f10001bc807808002c500a3ec80620823c0000c082487d000098802e08004251d0afc80560652a0000a,
  0x927cc000126cc354001a080011501b09880a20807c93013a9c806c082cca50001248016080041b0041a08188154f3001320c2a1c022006c3e40152ca802801260f5f840006708410000c0597c800480ac64c100000880180802ba301d068808e15a6bc003208057ef00cd28803a16455c000c080244d04167c804e080015b051510802408057a1011b388044080044900416080960957a6f00002c80820224d0001208000c708000e3038b45006c080152500159c8042087630001808156fb001ec080360805615000c24807e08112990028088042080019108002cf01de8d00c8080010d0f66a4823e080059300e6588356081f6a50005cc800a17b518001208003052ad10480269071c80022141ef40032cb33f0004e0814065000ba480221c305000900839e5f0003f080062878a4008a08002690407108002081638100168481bc5ce9c400280800ad900207c802c0c778c0016,
  0x81c8a70008ac80180803fbf0025a4801212a4100008271be0007808004c1012890803602908c04009b640c0038446c5c00062292c80072080024100abbc8012082c06b000880801e0803cb5016d5c806a08002ab02f370801a18e09c00b20800871016038806291b194005429ca6401dacb934800160220ec0032084aa8006c080045d0fd910802e080474b0013148054080011903549c80181beb74003c0802fab02753480062e0278005c0942a0003408634310000488042082254300015c804899159c001402669c00040800d6903789c8062080abd30050b080102e599000360800821002574801e08003a100fc4880060812dd3000324803e08059170154a0801e124b5c008e2eea08006e3fc20c012adaa22800120800515257d84808412726c00b4081370b0007448050080458f001e8c80ac07770c0062080609d001ec88004,
  0x6ef0100012080378d0142bc801820a8ac00b44ccd4c00ce080d62d006d888016416b2c00e60855bfd00004080b202a9cc00182168ac001a702da801a808008f51bb17880120e8b9c00a80266c404384ab1f40044bb996c00286bb4dc001e1e8910006e913ab4001e05c498001808bf5800480293a800540242b0002a95e7b4003c495b74004e03c4e800060806d390002248060091ba400d006f5dc001e08002930161a080b401d0b8005010e1780004118ad0006c2c5998003e080218504a5b48094080034700f564803e080059f07602880240902c53000010802a0806b89000c448004080013912fc2480420800bc30022b08030080017f027db0807a0801b3b00b734806c081ef7700011c80a00801a8701824c8258784d7c000c7ede0c00020800aa9002b18802803fe280012,
  0x8004fd019e90801e081c175000d748080782bf400f00a18840442084b3ad0000308048080259f0055208006071f340012080003b17db108014081354d00038881561ddea400a2080526d00d718821408008bf003ff0801828d100003c0da74800500801d41009b988016080001f08ec74801e08007eb24f180800c056ef8001e080033b0800455006a75000208009ef50af088018080bb61001c5880101702980024110df0000c08004a9015ac88006080246b061a04804a0860475000038800c1c9b40001e0801fff0009148064080042500a82480fe0e5dc000b8093a1b500003083b6080036d21286480b415c7840150080079d17f36c8088080895700257480860800083080010d03a64100f608000ef08000f107595d00040a623c001a05f468002e289a4c00120589c800020dc8d40016041ec800440812f350012208034080495502f208801e0800d85062fc4804403767c004608001330a5168800c,
  0x806fbf004eb880a2360fec00d0b5b5dc00b0249a940004080157f006594802008007d300355c8046080050911ac6080c208009d9009f2c80600829f5d0001048034080575f0166ec8006080074f003af880aa0327c400360920d800de087b65500011c82ac87316c0066080a28b00066882e80b0d98002e080009d17631c803e08002f9092ce0801684a11c00120e27d000427dd6b4002c3edc7c002ed96cf80090374ce8005c1800011c1ff40805808015c100147080023113b400280dba44001e02a600004209342c002a080017b069e58806608000b301cf1480060811e730000f0800c08004a3010308809e8dd394029e08063c5000b40800c0925c8300001880a2080076d0050f48006080026900994880269b098c0004d6d5d400140804c4b0004948028cfb79c00260829ce1000140804898fff00006080103d01970c802aa708f00040,
  0x685a60007084f180001a080102b001c1c8106133440002cd1e01800780801ab9003bc88040080021d016998802a0818c710004ec800c05097c003e0804429049850801c0806c73002a18800808000a325faa880283a7d48003c072d80003eb8cb64001c0812193000474804401c184000a02f7f00036086d9c005a08011a101ff50800208007c9099044805e08020ed00207080201746700052084fc1f00009c80321ae2b800240800593014bc080701586a000a203c6fc013209f4cb100001880de080338305bcd4805c08062db001424800c7837c4008202a2b800443f3be001de0803ae500e13c82760350e800e40803be1060c90800280a5fc001e243d30000c080313904619880100802231066d38800e0800acf0289cc8048080ca2500074c8012302008005806907800306c7998002a080854b000654800e0471980018,
  0x8003fb0053c8801e08008f5455d7c8018559f6c002e0808e8d00144080504159a0005808000e5017130806e0371e402140808ab50147cc807e08003d10089d080440889aeb000058808408003fd0263e081360b8524017a080061f439980820a027ccc0032090e76f000028806c251ef000ac03c438000e080d7a70005bc8036092290000c13274800300808f830005188054021fb0002e24467400141d599c003608004b1004b408058035f70000e08001919d80948040180e7c005411db94001a02eeb80018080c905005008805a080037700cfa4802a0941ad3000020801008000a325d640803c08005bf924618802c399850007c0aeb880018081181b0001f880120804273000654802c1325ec002208c696b000018809208214ff00133c801e08064150039988040758b0800aa025534001808e76a100002c86880881b93000084800610000292236988014,
  0x12e29c002a08046cf002ea0807627ee440002197ab000d82cc240005a0855e430002ec8084080009715872c80ca01dbb0015008019db000cf0834208020c5000c9c80240800071064e6c80c84bf8e40034637554001e0800d8d003b108014080387100345880220800409183ad481b656acd800440800287628c70806610108c0006080a98b00267880062095e400c4082a7f700012c8020086cdeb00004c804e038888001c0e49f000548c527800383a96280036035e3c0030080366b03da2c800c0803feb000464813802a7b40018bd7bf401a8080371b0093b483781ad81c015cb366dc00060337b0002c080326b046978804c0731a000380803aeb00163080540626080042020d1400360924b80028080046909ee68804a08015110043dc804637ba08007a61ee14000a023820002008016bd002420800c,
  0x8003290eac288034083b2990001e080aeb4d70401dcd54ef403f4080029308003c7009cfd001a080892700455080220801619056ab48032082af770000e880302a7cb8001801d7e8000408229eb000090801e01a094001e0800bc37dc598802a4f068c00267d9e18016808018d916427880404b514800060850405000234801810a6c4004408020ed007594807221dd20002e133ddc000e0bad7800420801993018524800a0804b43032af0800e01a704003a0d0080009608000d301932c808c0c9153700000480e812975c0042084c61f000348832c93491001de080033500eb8c8020080380500101c806a31d040000c08001eb05b8d8800808028d5000cc8818c01e8800018091b339000010805e080195109f2ac80620800acf082cd08012b3cc140004413e740012080002b100002f07ff81006685ac04001a0cb1800004c21888003e01d23c0024,
  0x5461000a808001f301aa40807608007370094ec80180816fc700020480121f5900008c36071800182094f80036080228504b824800a32d378001e08001b1080059900a47d009803b81c000408121cd00036c80084d801c00ba080048b00904081eaa8111c005c082739d0004c480a00814c6500012c838c08009f704dc5c80820800e6b0031c8817c06746000040801a8700f40880202ec858001e08003c702b5ec803c0535b4001cb5be94000c080048b0382ec800608003a1076f9880681f1218004608022e5090564801e085fce70001b080aa080f1fd00011c801808008ad2b22748132082e2050002d8805a08a5c7f00002c800408004bd5226e4803c0815ac300063c80720801a93108bd080260800d8703ae948270055a9c00580800b5d005a0c803008015411251248008cef0140010a8bbbc0008024514002408072d9003314800a08002ab015678803c04bf60007e36cbac000e,
  0x810873000208803c080210d014c30804e19441400160802ce30028c8807a39e894001e0800377658918802e0800ed101a5748042080ff2f0006a8802608f8267000044803a047fb8006626fd9c009811e1a400b2304b7800de16983c02300806965000a0481b4080148d0017ac8030753fcc001808015430027b481920235e0008096cd6000240801c190863d8800634f91c005405002c0090065524009608003cb03c688803c08063d9026920802808001c1031f50807408018b30009f8800608088d30002b4804c08028490034bc802a08a7dbf00003080b07ecb9000640803df3002868803c080ad5f002010800204b5b4001e080ac450004108058044a6000ce02d84400040802cdb001c7480562807f0004005bc500066087713d00003c82a207748000e208002b36fa89c818e08801bb000020804c08001cd1abdb8805a08032d100cbdc8056080b3ed001c48800c,
  0x287640060020fac000846f3f400d20800cf1065078844883419800a20800853699b64800e8929d800762f0ab40024080091d05cc94803e2d1a6800a2219e5c015c0970add000014809603629000281386c0002a1718ac001201a0b800900800061091698c01e08001b7063d8c803254ffb800580800f25035f28803e08123bf000b248088081f6ab0007bc803e08005cf37c6f08006709e340010080326b021c9c80120801f6700138080060a1334001e136248007a0804e2b020a4480d208000e914a0a08076078ccc02586cb2bc004257138000180801625002130801e080107b009a5c806e21f65800247f2a7000a04eb4f0004a810794040208000a707c148800a080628d01d43c801a08001bb0448908016080b39b0004a48014081e20f0001fc80640821547001404805008036f70601848006081851700078880ba0ca52490000048006,
  0xfcf2400560813a41000640800408097b7010758809c08004b100438080fe08012af06e2cc81f008074390116ac802008003971d21ec801635215800180801ac905b6c880501483480084080003b080035b0604a100280e88f000aa3acf64008a203d3800180800d8768a6b881e608001673689248024303d6c00a0920c940006a26048003008002ef144b5880b4083b627000210801a08003a9282ca4801010f914015e08015110067c080e804d61003360edf84003031ec9c00843c6f8400680800347024dfc800a0805d19010e48803e967cc400124462e8022c080429d005ac080440360c8001e080142100a1e48046080758900123080aa16afb400120805ba30004d880b212e2440050080913d006244802e080013308001af135f490056080166f04531c80160801675020c40801e0c480c000809eff25000014800a0800125014fa08002082feaf0000f4804c080329f000534803c,
  0x4b36b00030080d55f005dd0813c62f8c800ce081ba1300033480700973c990000248074080031d6eda6c801608000e3116688800c08009fd012ff0801e0291b4000808002e30086ec8052100026b156d8080060800eed055d1c8002573af000a86f3fe0004cbf3e0800680800c0b006a58809017d548021c0823e910009a082560833a01000654806209c3697000010802e299de4008c235d14002e01a2200002082bc0d000314803404b17400a8027ef4002408000670800097109ac50002b687a8007808000ef0800175150609001c0228f0005a08009efa24b3c8024dd7c6c0042222450002a08029e300e28c8026080c895000190820a332aec021c21616c003a0801acf1360508014080288103a3b880340800175014580804208002f502e6ec80183c3dbc001208038050027d880620800e5d0073f4800496efac00420981a630000188072c0062400320335f00052,
  0x8007f71bad408164156b380022081028300267c803008002ef90432c803e0f5e1800b408bcf0002a24134c005808000a301ec9c800c080094f00284481b6d8148800260802a6b01aedc800a06f1f8003018f558002408001010800233067ce100720801f97006024802c080817f001db4800c0800f4d00648480a6d14fc000200823cd7000200815a47c63400ec0929bc01e608010af003f9881661a309400561c4d10007e804f44004808039a10005fc804e06713800786933b8007c08052130004e0800615bd3c009e9bb0780082081cfe5000f9c800c080023b01c7dc802a081360700079881201ac1d8002a4f1724009c0800e9b17dd2c800610000ad04d790809c08001fd06475881104d4cf800e20800d3f00ee8c81500f0b3400182aab240056072e08005404495000ca08001013d809c8062080129707bbf880540419300030,
  0x11297000961d059c0520427fa400206bb69400460803dbb0337f880320229c40096096158000608e88c000ac9ac9800c225337c001e080ac4f00bd68800669f49c001608017ff00e4308056310e1c001007f3a40018456e1c00740230ec006a06a1580014080092b078f508078081a53f0000a080165f5c5c0038030f94004602443800320eec1c00c406e4e40006080034700b400800c08001990800259013339008a0800223015a2c801e8b7ce8010e080099b0068c480bc15015404300362f400443c7fb4000608a370001e08025ab004f54809a1e8a6000060634bc002408000590340bc8036081222f0008a08030041580006218ff4c004008023d5000ef48050074efc006008005cb00d7b480488dee54000c0804d810011ec800a0801e1706636080180794700018,
  0x8000bf05a7248012033e50001e080260500062c80d2100001f0d859081860801a0300f6f481740285c4000c99013c001008002ab15f2ac8012032d600018080341300afb0801e028ca401a0080150b000c6480160800949d00638801808007cd00367880260bae99d00000480100800f070735e480241616340044097f1c0010666edc00b003fc9401bc0516dc0010026a3c00b0080715101deac8040365e14018e08010210022b880282614c800f60514ec005a21889800b6080037346c0e481c00800edb00a194808608a26000d0501cc000080805aa101169080c01fe19000700800191c2733080b60cf574000a307dd0004e0818c6b00036c8008080236b051d2480527cde8001dc0b487800040803d6f000fc080061e8724006804580c0010bb94c400200d1e34003408065c500492c801a03c698000c,
  0x6ce5a80082080083f1ee22c815c0b945402820828e710000788020028588004c0801c4b0016e0810a026a44036c0800f472d481c805432563c0012080018d01be3880340800e5703d5c0803008004ff85f9e080140868663000088804835f1e800100862df100016880020f38bc004e0800ae70fd4a8803a14025c00063f0558002402ec2000680800419008350806c08005650dc148807e0806df7008a8c80fa023a4800960807faf0019748018080214904f1ac803c27960c001e0817761000b58803c117a8000f6a6bcb40038030dfc00c4aead1c001809cb4c003006440400bc08050b702470c803a080fadf000120857c0801af3018cd8802601fb1c000a0800047080026903b0890018080263f001878802c080058f006ac080100800337049da0801e081863d00018c800e082ba5d000218802408109930009808030032c20001c0800097080019102d16900300926d2d000018804a,
  0x197e88004208df583000014801c080023300c71480062e839000260c6b6c000a06e970003843a8c0005a2b60ac006633af40003608024c50006ec8024082237f00017c800408084e30030b480960821ca70012d88024080181300a05080fc0808209000ee8800c0802d61010b0080920800a6fc5d3d480ac080094d00621c8012080db850001e0800e0810549000944801e04020800b208009ef023c4c805c08039eb00059c80720412480070325758037408056ff000c4081de080e161000bac805003ae040046086012d00022880200801bef09dfb8804208ec93300001480fa66bca0006808025cd000dd0801014f730005413bc18002408009a3023dc080e61569a4003a026880002a08012d1402a2c804a080051502eaf8801208006791f186c802e0913471000048800c0802659012c00807a0801511001cb4802e080834d014250800e01b17c002a4425400004067e180020,
  0x38d6f0002c3ec96800a0029ef80038024388003a0856af10002f4807a24f400003a0800b3f046c2c803808062ff002e24809a0800f6b00253880385ec70800360c7ad6d00000480180887ceb00004c804204da3800160f812400a201d8c8011608e51c04a41476bc0052034350000e0804c99000ac480580802e6f0201e48008080556f02c18c801e080009d080041b041de900580919759000018800208131c019202d3a0002a02ef4c001c082b6610002f4801a4c0a60002e155214008608001c100b45880240800e2f0038f080060800f0700c1fc80120800c7303fc40804608000b508001f70354cd0006080085f00f1988024080003b080031305ffa1000c02ad3800a808011690f5208803c080004f08002f909fd81002a03db3c001e0800bcb008130809c293b9800248a3a5000180cdd4001820cc1d9700000481120ed76802e46fb830025e08000431468f4801e,
  0x80028100f348809e04016c000a0800f6718e538803801d9d80024080e1890007d0800402aee800680801f750019588016080036d117f2480180800239080028d05763d001a0802d65000b1880166b6db4005a0800b15006288804e080047f6081b4802c04cfac018c080097100323c823e0352e001a0081a1070015e082ec1256e80078083d6270000a8803e08154d90000dc801207f678003421ac50000c080694f0002e8800631d82c0002203668000408007eb0136e0800825d3f000420808675000b74805e24ef70001a08042e3000de4807c02739c00145c608c009608ad30001e080031dcf455c801c0803637007b84805c124b440070080f01d00026480260f76a8034063d3980374080258d0012d0807e0800737003a4c801808e8ec001e0802bbd000b48808204d574003c08000e9a2891c803606ef40003e09fecc006407c0140006,
  0x655d8000c01e350000aa4db94012608000290c7b9080c808cc26b000020801e08003b9007edc800401b89400b4080035b00cbc4807e03157800560808be100133480960807c49007060807e206b4c001c080328d0015e48006080016195d960806c080a427007428801208003d101296c801808003f5a07c34801a0822a2f000a00807020dde000fc08001190642d881343cde400240080035508003fb01c541002208008270032c4807808003a946683c80260800c3100d84080541bbde80010080188507672880120800fb500240c822a08002830f8380802e08024f7000984803ea949f80016ceaa8c006c0800f4f001914818844bc0c00c00805c890020148058080016fb4ecc480b62b2b38000a47e8e400264ef3e8000a05b53c000608b79ef000018802a0366b400b40802e03002184810402c7f4026a02ea2001a40d27b80040c2c9b8002a38d39c0006,
  0x820f9300007c8028080055d2795dc8008056c5c00348c5e3c001208dd380096080be1500873c805c0801bd70c55fc80ba7db8e003e2646884006008033ad00054c804a080bc77000ec8801608001c911370c800e082ba6f0001c08046147a74000c22d97c03a202dca800480efb68001ad1a98c0034080017f2c67e4802c0ee09c00240812079002314806408584b100003c802008075b901537c80967629e8000c0800293bfe1c08040080021d1c5e40806808002c508e31080480800d2b00efe08028107790000e4a0d640022080003b098cd08062bdd51c00720c74f8005a03b55401e60800ce50020f8816c08ba8350000308060080094f4f2bd08002081e0a90001ac80a008089c3000abc802030146c00180800cf100ff9480460800869b4e430803e01c4e4009401f404000e080026506d85080be01e954008c080030100d48c80280fd6bc0032,
  0x4eb1000ae5cf22c005004d0b400f608011f5007d7880be0c1b24013e080154930a71080323f8294003408000a308002e3023605013479fd1400180801b370210c4802a0800685002f98803008004931f08b88042234674001e0800c9d0074988010024ac80024bb251000120499a4003803227c00364faa50011e08026150654848030023034016804cfd401fe080cd5b000a3880120ace540062149a4000420546d4001208069bb00231880a208fbac038e080001708004a90cce59003009cfd8002401c0500048080003d0800269065401002c087a24b0000388010028fc8001e08005f303e88c80780808da70004748002080009d08000c10e2b89008a11ae5400480808891001f9c800c6365cc0208080370301206c8014080771b00046c8022080509300156080fe33404c00ba021650005a02cc8c0034421ecc00120909300086,
  0x8000e304dd8c801e0800cb5118028814ad126940040130e24003021b34c0014113a74001cac803c0018080153d003774800608000e90225d88020083a19500029880ac3c39f0001808110830009c080200800065142a80802a0819303001244800c0249740022084dfb300003080aacf39bc00fc4aeafc0220414dec00d808000431823c4804808003010290dc81701ef0dc00120800fa3055900804008026b3001f808092080b07b0003c480700426e4009008001a300ba2480c82a08a4002862913c00060435300030080250108865080501ed3d000249f95180006080ebdf00053c810e0800301008200802a0819f7b00061480f00206e40492081014b0000e8802808035410030788024d264b0002006d6f000460cf8dc000208003d100934080163135cc0006073fc800a808003130a9668801e2292e4002008045410176248046,
  0x803ec9010460800a090b34055a080015d00be88804c08001cd01a040804e0297cc00420800a49009c60802c4b53c8002e5932d400360e65800074069a8800280801b7f002d18802408001390c6c00801204c254002c01e04c000c08024670f1d5c801e1eb410005401ae18001608057d10003fc803202028800b40846639000050817e08000d308003d101a8bd001a3a33a0003404d508008401d7f0003208001a501a92485160a322000460802fdd00323480a421f52c00ac27ad1c001e04d8c8002604501c0040317d0c00320a0c48006014e0580016627474005a0802359007c38803201f5f4007008030550053dc806008133c00cc0804e3500258c8008080524b00139c8066080f3af0001308010067f50001a24f974001202e0880046062a9c00ecc258f40312035ad0016e,
  0x6526c0000c08002810361d8800408066d1005b20801e0d3c2c006e42f93800880800a9706e41880442abf900066080014b1391b4802810086c00320802c770284308036080cf1900118c802a0800d01001f908064905bc80018026dd8007204d37c006808005a7002fb4803408022b7002b74809e070be00034080526102b488819408003d7053ad0801008040a900105080e4080148d00aa888020080396b004328834e0801d39004a2481bc03923c003a080707500042080481550700038080132d0172a0800a01da9c002070793c0016081bd3f0017a0801a3d29440052080e983000288807e339fcc001eabd050002ad116cc001e024180003c0800b510e5d5880080805f35001a48800642cb84007c6d9cd400b6043148008e01a28c000608001990b74e0803e0bf05400360804625019b08803c08090df00d100807c1b57a80074,
  0x8287c90000948024080022302c44c805a09895d700001080e20802c59007b54824e080050900d6d080040627d8001808032b708f4488084082225f00027080740800e17128ba8804808022670090b8812008061c901a3d88018080015b1c05388072245fec00a608003290353e88008d3e608019810010801740804633001af0800a027e1c0042080045506dab8800c08000651aff40802c0ab716b000008801008018b3257da8806c138ed0003c024a0800b608023d50427ac8058080030531debc8096081f49900015080360801391002f04804408000df06ea6480b2080139304bc48828a080260f001024802a089e90000c12fdd8000a0801aff001f5c801408002774eca3480120803e870609288016080a9bb0008c480140999ac00942edfc4008c080098f01c1748012080a9310032c0807091dca0002008000f1128aa0802a08b7e4000a080222b000888803008176f3000b8880260803373009fec829e05b7700188,
  0x30274004e031f1800120e31d4002201e9f0008c08005ad01ab1880967ec33400060800137c501208022081db3d00048c8032084658002203081c0018080ce0b000594809244cda0000a0eb4f4003608030290007e0808c080534101e2c88076080a09d000ce4835a080064100349881802ea0e802e208001d30239c480204a5bec005212c900002608083690005ec800a080006504e36080060805c1d0172ec80ba0800c0b006d2080440801f0d0141c880061cc27c000608001fd008c8080a00bd3c000320815161000d7c801e08e060001202d8b4004e103f60001203d0ac002804bb1c0002080076d12c66880a2080003b0463c4804e080365300a02880940801a4d00dda081a46bbff800d20b85e4000e0aeb34f000008800c0800971049240800a08007b5003edc808a08058a30044b88030ade788008c08033b9008a2080040f79c80026,
  0x800a3d02de7c8012080001f49e7b0804a080ecb9004cdc8030074dd400700a226400260aa7b00012808d9c00960801f990876e0804e0802309007bec80100800d2100bd0c807408002cf01eab4801208025070008a8800a0800e950028d4800c93489c008c8c0c6c000a0800029080009516f80102c0080465d00358081500859e630000a0800a08006c501b60c8062208bf8018008012d100974880161e0aec00e6063590001c08140d10017b8801a0804219000434800c0907f4002a656a38000a18a2840002dc5a60000a080055708ec2c801e080007f76aa9080ae080e35f00042c806071e89c004203999002a66d4f1c020c0800241080046301d58500160801253003f6080543d26a800980800e8f0058e88012080103924713c805e080a0330006a8807422d90000401e4f800204080047f26bea880aa01be2400340272f40032b78798006c2d21800006,
  0x97defc0012082763b000088802208077e90022448024118ca4001e148fe0000e08052ab001c0480460808911011268802a58f92c002408007cd008ebc80720801183064a888062084010b0002a4800a0800557011be080300800935a7bd4080de0cff2400c608006fd0e6988836e08387a300013480f015336401e60802ecd000d1080cc134e78001608000d30800209030e95002001a23c003a0800ffd06d998800c0861a0f000060800c1cf8a8000e081929d0006c4805248feb8000e0bad54003a02c9b8001e44859c005c0805fe30007ac809c12c44c000a08004c7019cf880020810f0700536c80160e8b7801200c7758003e08002f903fadc80b21319e8006c080f2ed000ff0842c0800c73132a98802c09635830000208120428ce000400256e000a8080003da05bd0802408013af0015a8807270a514005c0803ed7002d1c8006080d427000320800c0934d49000038800a,
  0x800c8300158c800a080025f02ec0880180a82b800080a9bc8001805e5b800ba01f57c0012080137b005ad080240804e2b016f888370586bd800240800065080006b1b5b21001808001b701bf9080600800107080020b011851003e083c6fb00056c805a080149f003e00801e5768740006099478006a134c4c00080800cbb0023a480460573a8008c06b8300060080038bd69130829a08019ab02a49c819e080d19900020080043bb788002408f774d000030805408006c500e2c8800c0428d0001a06d574001204c378001808c499f000038803408160a90030008018080085900dad0800c3985c80084080595700291080240806c91000948802c3f479000460800f2504ff14800c280fa4000606d92000f008000bf080043f01ba8102a8b33b7000ae08013c30825bc80e2055b9000a8080856f002f4080ce08024cb0053b480540801933006df480788d668c00ae0800647004b108012,
  0x82dcf1000b3c80240504ec003608001f708005db0088d900360807ce500df9480700dcf14003608001a50b7ea080065d348c001808062ad0211d480120807d1b001380807809dbf000144b6fc800280463f800500a689800a60800b11001adc803c080103d000ef480d4080013d080020b04aefd0160bfec2c007a0800b3f196208801202f30c006075f13c000608042cb01dd688022171da400241e6bf40008080a2a900928480466aecc0008c0c18f8000c1d8070007c193a280036082e02b000354804e04eed0006c0f6648027001df58005c019e20001c08001eb007de8802408028d907a8208066359db40044145abc00180bbb44007070f98c00a80814c8d0000cc8038080010100df1c80240801c2b00189480240800d2100512c800c01a04401720800059080020909735102f408007bb01a3e8800e08006f70050448012052aa8004e,
  0x800d3f035470801c9d6ff80020080a72900081880224c65cc00360c68880002080065b0034dc800608e6e800360bf99c000408003fb017c4c802c0599740016082477b0009008050555f200012080bb3d00034c81200251fc022e0afa200124127848010e029c34000206b0d8002408107ef0004d0809c1e52b8005e2c1714017c08000bf3d1f1480480803bb900067c802808000651c032c80b40bcebc004ebc9fa000b62eb7c4002206f5d000540811c17001a288038b9b9d8000608174f700026c801c08e6c8d000024801a024820003c08a26800460a1c4c006202781800a6ac46dc00423374e8006e080c707000f44808208001bb137ef8806e080100f28a60c801008ebd0500003c80a408a922b000044805a02f4b000420808cc005e08a485700003080504f189000903a7bf00312,
  0x8009a36008b0800a02880c000c0831d6900080480382e0d5c0010039a5c032a2b72e0008c0206c8001e0801d69076bbc8012296de8001e080f445003f94804c393b64003606d278008c081b2e900025081aa33cb3c002a08011c30011f8808a080127d020dc4800a44e500013808008053cba90808a18aa94009008011a5061164802408016150792b4800e0801697005af88148080015b08001b7117df902820800b8d04cd7c8110080451301135c801c0dfc5c00082d599c000441103c002608013d908a7b8803a66060c00320c8870004eb30dac000608002f9042178801c4b6e7000080801a05003ca080543d2f5800d80801de1120b3880a00800a8b0019c883d809ded8000e0859240006080240500d87080361691a4004008068bd002cdc803208001eb01d320804c0806b75003a388126080031d007b24819208007cf00eb9881dc07b5200018,
  0x80065304b3308048046500005c05288801c807c4d800a0032cb8003608006adaa2074803208e11801c008005931c83d8835c08b1d67000050812c082a0b900048880281e84a8003c080055d005cd0800e084c4bd0000f4801c0808d410082d4801e0801e2b01fec08008080321d000af0800408014d50078488032a850140006b4908800220319ec001e046098002c080a2d100b1a0810805bd50000c079d08001c2f0700002402167800020803d7b00521c804608001610800199064de90008b6d7e800220806e1700072c80d80965f4001409ce2402e6080031300c990800c08de66d0000488686d5dcb400120800a1f05edf880042d6f60001408036af0099f880300224180052083672b00009c803801cc64001244c42000041b7968001a03833c0034092d240014081984f0001cc8052080059508008830032d100480800107080015104ce610038,
  0x31b118000a05607c003608024df00a42880301f76b80056090064006638aef0009a3123e4001e08013bb025380800e2212ac006406f6b4000c077b14002a354c900110080176300c07080ea7a5cac01e608f435100001081f27b935c002808623e3000144801e08043b501f2008080080afa3000500802202570400120826bb700040880380658e800489076a8003a0800d0f002bbc8006086343f0001c880240802af1001590802a02571c00ba0834357000048809008012410011b8818e0a1800b000014800408001af080025f05d3b5001e08001eb0a58888074080062304a920826a08010b100338c805a08007610022e8801608004930baa2c80182211e400180801ab910c284803c0306b4001a186f2000060804d41000d0c807c0ee3bc0012080f3c10024a88006083ecef00057c801e0801b91024d50809c08026830a3698803c08087bb00d2c0800e1b48dc000a,
  0x95012800769092f40068081193f0017cc8016082521d000ab080080beca0004e08086c30019b4800c0bbcf400484d8634002e5cdb40001e08004cd42c624805c08003013bf9bc802e08013d9000c9080028d16ac001608011c30039c08002227384009408cfc400fcb5001401b60811ce900015082b40c1eb80196080582d013b3c80961144500002080026901783c80f6020000007c1008780008080201114390880300804b8002a248f24000408000954a433c80360358b0002c0810181000188800608112e5000e5c805e08100490007508038080096ba32f40809a05e644004803eb74000e02c1e0000c0803dbb0230c8803608003774b9f44800604b410000c8a94e8001608015f7006984801408008271bc2448036080d099000148801604d5bc0170080017f012f4c85045113e40012080b867006040803408003cb00b1488008,
  0x683f38004e0d471c001608000c101371080ec8d1198008e0e99ac02be08002ef017fa0803c1af5f8004408020510535a0802a058e14005a066778002e0803167007134802a08022f70026b8801a08012793c13e480720806ef9004e5080120810189003d04805209d9c80044080a355001180801e097f185000014809a9a497000780802221001920804a0a258c002e080071f0215d0801401e0e8038a043954017a080006d0f3d008070080010f3768608032043d8c003c0800c77005f3c802201ad00003c080c9b500217880ea081e611000b64804808000ef842f4c8008d0a09c002a08001bb0628408052080e4d30007a4804225ace8000208068ed02245c80340843441000144801a0800e3b0c6cf8803429559000260d4b7c000c941b64001225259800340802e07002760800c080016f08001f300ea7901282b49a8027a0235d4022e55efd800c8,
  0x9279e40206735008005222106400504af45c007008071db00027c803204471000de01ad1c001c30dddc001e10a700005019dce000660800083080010d0327f5001208005ab01cc70802a080085900235c8028211824006e08000e5080021d0654110004092551f0000188098033248003608008536f916c824a14a70800e457531000542cb9f801c80800925006558809210a6fc0078728104001208005b302e28080280800e2f03d29080300809053007350805a080004312cce4800e080011b9a8e00804c1a272801380b10d80026083fa010001548018087de4300003480ba0800f07073168801284f6640006,
]

theorem S0 : RSFrame.seg 52999736000000 52999736997094 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010104100014054150455004555450104515504515104155141401515455155415545555414555111154515155144154545155454555555450515554155155555545054154555505554555555155555555555555554555515555555555555555555545555555155155515555555555545555545555555555555555155555555555555555555555555155555555555515555555555555555555555555555555555555555545155555555555555155555555555555155555555555555555554555545555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999735991808 0x0 D0 8562 = true := by decide +kernel

theorem F : RSFrame.finOK 52999736000000 52999737000000 52999736997094 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010104100014054150455004555450104515504515104155141401515455155415545555414555111154515155144154545155454555555450515554155155555545054154555505554555555155555555555555554555515555555555555555555545555555155155515555555555545555545555555555555555155555555555555555555555555155555555555515555555555555555555555555555555555555555545155555555555555155555555555555155555555555555555554555545555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999736 * 1000000 ≤ n → n < 52999737 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999736000000 52999735991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999736 <= b) (hhi : b < 52999737) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999736 52999737 RSData.cov b hb hlo hhi
