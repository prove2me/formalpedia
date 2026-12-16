-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999786
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:55:47.127717+00:00
-- url     : https://prove2.me/submissions/01746296-d96a-4e94-9f01-2619f489dae8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999786. Every even n in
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
  0x1cd04001e080c0370007f8805c08001850e174083cc08205ff000cb8806008036b902cc68801c46b75000021464dc001e0800043080041b14b631007608056ff000354802408069bb0006848050080169f000efc80c6080033b082db0801c0807e2f009fd8804a0af64c006a08000df080014b02f2b10020168dd000287712a0003805065000160800dab03c6cc805408200ef0000e4803008000e50216b4814a080da7d005bc8805c0307d002f2d6d424003c29ae3405245424ec004008021950354cc801a080493700b49880900801f67000ba8800c08009f73a4260805a0802f5100058c80120d0678002208002e719b1148012baa4a0000c0801ea10310c8801a081715f000d5480645fe7ac000c08051df00dc14800e08328a90000b880880e0538000808138b3000248807c0a9140001e080a18d0022a4801403b5340052080161901fb18800e080028701e2a48024080e1fd001124809422406415da,
  0x800acf1f74a880020440bc00420802cb7080e60802210fb3c003008001f3080040900918d003e0800b5d04a140803008000ad034b20803c3e77b8002a9ec254002871c46c004e03bbc8001208000c708005f301c015015e27c1280334080013709552081a008006550c88a0802e0ede04006c0800d8702cba4801a175df801a24ee874002633ad38003c087613b000050803408c8a61000048814a85b6fc006e0291b8003a10000c51e2db48014080388f01f2ac805e08038cf02298080447a8a48001208041b700805c8040080e83d006e3480c60835141000888801408008ad0066a0803408141d9000108800e3e5604000a0306a8006008004a9433188800e044114000408001e7014bbc802a210870009c080024b080ef8803c08001b1010c2081680800397014af08224087c96f00012880d20800fad0325cc8040080486b004c5c805c080035b0800593007a1500fa030be8003808031270016a8800a,
  0x801c73003cd08186080541900059c825e08045bb00171880e412d84000a8081307f001090800436f82800180b3d18005c080003d053200800402f958001808036590541f88018021ee80026080058109af4c8028044f3400de020dc000120800137010f2c80300801a6b01032c800208000c733a6588004094cb0010491173800461153d400240e7f54004a0800c0b00374080102ba520002040f36000340803bc30268f8803808088fd005348803a11db1c008479980c002a0800e2f0116588024dd8530011a6617dc002608231b50000b086be0857f4f0001d48050080074b002464801005f42400440322c400600823035000bfc8022080f1b700064880ea66fc0c002a805080000e08002e309440c804c6ca254005022048c005e01a3d0004809d9e00002108304001c0800bc3a7b5848012080016f118f80800c,
  0xc1a3c005a0f10300006084ca4000c25b5fc00460cf8a0002c0808207000aa8804201e06400120800c110052608018116a10002e07f32c00243df95c002c026fe400ca0801591018f60806e080102b39308c80040b42dc00d80800da33ff78c81b647a660010e08011151d3b448020080395b00706c803c0803e63000c9484cc080181313b1448138470d9c0018080289702d594806808003df009fac801e0800bdd0021b880160803acd000744801403361c003608008c30392f880720821cd10005a480540804eb3012f6480d20b1b8830000088034159450003c071b0800aa080063d113144806a11de10001407f32800120b7364002402d4040010cd080c0066599af00050080008305269080240800985009bf8802205e3740012024cc000d2080d23500012c801e08030fb0005a0804e083c93700032480240800b9b04560c8356,
  0x29a5a005e80800fd100f4b0803c153d08000e1bc11c001208033b900ec48800c8cfcc000280800be9001b908014084d0890001a8802232817c002a089e4bf0000f080142adf28001c08002c5061d7080140800ab5001cd8803c0634900018080958900148080428551040006080003d2575f0808a0807255014444800a08000b302f7a8805c08014211fa1b080880800b6502b20080142bfb8800488025e8008808023450026b8807403ebd003a808000c756e000828c14a4f80110080050b063c88802e080603700030c80180816fa5002d6c8008b6e534006c080244d0066bc803c080028d0e261c8012119ca8002e06bf7c001e080017566cd2080420803aa5000c6c809808c492700001c800a0822391000978804208057af00036c800c0801393024144808c01ee24008a1d0390001edc2f7c02c80d95e40062080023901070081000845967000300822e08042dd014c348230,
  0x8b85b0025808026590035608010080044f03de00809601c1c4000c080092f20b65c80327cf1f80034080025912375080180800b9b01adc0804225f8840038080018570aef4800c01b22c00be080e68001201f3ec004e08de24b000018803c0802aeb02a00080145e52d800065ec10c002247e27801229f718c0124083073d00099c802c08015c10d1fe4801e568c280042080cb63001ff480040dcb0c0438080078d0308c4804404519c00a208043330004a0805e050cf400d20803481004a4080b61191bc000a0800277a8a5c0802a032bd40020036f8c005a12e2b80054080bbcf000d1080360800b89001604803003a3cc009408008513d38fc800e18ff400012080055102998c806c086e851000074802208081a700288080200452c000304032a0004865afb0001c25819801fe080118d00e58c80420d0c68021c,
  0x4b9c4000127fcf34002a852488014806c6a801d6082af13000b44801e080033700f130801e09968c002808023ad02c76c800211fbc000226b4abc00900801d9900207c82dc08003010074f48252080ff070001808062087a6870000348006353990001008000e54d14b080260800cfb35aea4800a0800335080490807419650800640800373c70980803212ccac00c4052944006808035bd000b248010bdcd8c006212376000a808bb217000050802a080096b0238c480060800e213ff6d08034080058f10e618805a08ee6ed00003c8002898990006c080120d07eec8805a188cec0012080018d080038b019b21002a367f04003c0800acf068bdc80300c5d0370000048082080047f0207f081263ac4ac01ca5d589001e40801cf3019278820c0967100004ac8918003e0802605000854801c080055747f09480080802dd300107c807c4523dc0026bf57600048,
  0x291fc007a6a9390008a0805aa9001b5c808e190860003208011d13a649c800408009fd03630c809208002ef01f93080900804045009d1080340800a6f022c68801233daf40092809380002e080109d009b648084d808f4020a70501800bc08048b900097083fc0806d2500216881387977f8005e097738b0000248038a078e4003a080045d03d5a88084457980001e90681c004e08003d7289ba8802a08015cd00bc04801813cb840014080678100209c8010080411500edb4801a5ae678000a0801b8301fb6c804821081c00560805117000998805401a050003a08005fb3320ac800808006cd0030f482c8081315d0007bc801408005ad00c90484a8ac0344003e05622800221549bc007a08cb90002808057e50088e080180c303000ce08007c9002abc80161b8538005625bcf400162d22b00020020a70004608015bb001d7c8062,
  0xcd0fc00340a1bcab00000c8018034c2c002004f04c000c14cf74000c08030910052fc802e0801a6b061440804aae46fc004c08067cd000384802c0807e47010fac817208003fd757548801830b598051e04409c001ea9607000ac02b368016a2031ac005a034450002a080a39f000d64805a116b180078080026b245ed8801e22957c003a0805d55004a2880120801b9105f604803208002a50059608052081a19b00036c80060903f000200800bcb085250800a2cfa24003c08000590a1cac8078080098501e0b480140377bc007c0cf75c004e080010102a1388080080008b08001eb0235790036087c97b000094818c080496d02f40485a00800139080032b0203b5002859e8cc004815f3cc00020800b89195f70801012cc30006c019f68000e0800da3561a04804c08259d900114c800c0272f4000e1d3e30000a081557d0000fc803808043f900ae748034,
  0x8022a31297a480660d6f68005008060df00f50880400874fb1000048807e08005934173e4802401f6bc00e60284d800640792c000200800c7700f400804609f24c009c2cc42400d408006170e8ef48184080026b080059f01214502840306dc003c08003d101c0c480c405280c0146020cf8029e0801d690987cc802408002ef00585c8020073d240034080486d024804805073f04c000a1000347014e68800e0324bc001660eeb00014077308002a24b23c00120b4af00016100000d4edb3c808408035b700806480ce3886a00052076104007e080006102664082a0616980001e08085a9005244803c08037f300056480f85b1fb400de0800e1700bc2080ac356e08049e01a46c00240800b470175d480260800c830071f88042086afcf0000d4801808011e700574c800608005d59e5c18803c0800bdd0149c0801208006df0505fc80305e54fc000c,
  0x8000c107d830802e083825b00011480120d5ab0003c08001a5bedcb8801ead7204001e080033d0b15a0806e83be94017201f6e001f2080147507272c824e24856001440802033073d1880640800097032bb0801404f9a80090080f4c30025d8800a226944002a048c60004a76c2dc00040811abb0002dc801e080082703679880060801ec50190d4803c081764b00009c801e0803b9b006828802c08012370bf8308018028e40003469de1801ac0802f4b09c200800a14f844002604b460004608053fb02fa6c80f25cb5d003ea08019fd00142c80be05fd60006e05fbb4001c0804021002ebc800c080135d001164801e07ced800260819ab10017b480763681c0001e0806efb0070bc8084375534004e0800301c9996080080802fdb0004d08036080026b0f0fa48046080393d001218817c080089f03a060800673ecc4000a080009708000ad5b74c100ec9b645800b2,
  0x2e9670001276bfec002a0812f49004108801208007790297d48012080a0f1007070807e08033a30415f4802808002c505487c809208174a1000140816008006651f3800836c15a8a8007208005654a04cc801e33ba480050051868001c080055d0654f0802c0a7e815000008807801ad98006c946a90000c80c158005408097a50015d080060880d8900010c808219d1c0004208006ad010fa480120800191080058f00fb59000e08007eb139b1c80a80800281bd561480580801d750011ac806e08002e78b1b6080a63ba15c0144082d629000864817c08098b100c554811e6afcc80026080102b0012dc80d85fa31400b4cebb1c01c8090b4400060800b150172788094086fe53000030800c27ac68000c080017b73b9c081520801bbf000f14803608001d30123d0800408013d9020ad8801808004cf01b1c880740f38f000181669600214085fa8f0000a880923b697400ac710a9c0056,
  0x800d13005a2c80960808d0d0004c08088574dd0003644049c003e080096bb978d8803c113ad000e20803871033f54800c08a8d8500006c80128c3250005008096fd00041080220800137080029507221d009eb53990001c08002ef01fab8803208003558c977c813002165403c6081f9070017e881ac080335f002110810601e3fc004a095903b00001080060a989400180248140018080291100101c80a2080e4d300398080960838a8f00033480663254f8002e08001330141e48098054e0c00640249b4002a080048b0a97a0800208010af01ff8480100800071047b44803221879800721bed140036081907b0000b880280802cb30293e8802405ccd0009c08001251ef8e8817408000df080013d0432f101be080d5c100037c80fa231c6001e20805ad300100481360805da3000a5080fc03e9e80174127ef0001e0803bd7031c5c800e0800f59002338807c08005c912a080804808026830153f08080,
  0x34172800462c97b4016acd4488003408010c109d740817c145058001c0800dd50d16d0803c319788001e01a9ac00120806c5f00070880141004f0005e08000c108000c501f53d0102080e87500021086180800d210a2ba080560812ccb0012dc802a0bc020000c0801ead002348802e080161b0015fc801e0806d27009db0802c02e50800100802b4f000858800c1f5720001e1c62cc0026a513e800280806a37003bb8801e080950500072c8002080121d022588805a08032ed001edc803c083775700071c80360801445078a308004080012502a8b88002025fe4001c080909b005f4c8068081396900092c8012080065312554880042c7a5000180800a630039c0801e21f2f4008c1d576c00de0806f1700253082ca081309f0001dc82400858b4f00026c815ca05a84007c081bbb700009c805a431fb800060800a8bc0c0b48042082e7b30005888026089fb9500002c8042080944b0109b88036,
  0x800923966cc08012080035b0097bc8024080f7cf00273c8074080114700242c801c08a86a700002480d40800419009efc8052d91808026c2fb0f000887def80001a0802c090007548022120888002003da6800040800f4701ddc0803c08176450000d88078064d58001e0800b1b10983c800e0823c510007008010080e4e90019e080240800065a1e0c8801293429c00f20248b00258080136d0029e0806c057818004c080157f00879080060800eed01a784803c080159b04502480685bb4dc00ba4337a801ec04405001500804159002cf082b693e8bc003008000df080049302727d0030364eb4002c080ca930007ac801c1589ac000c08025cd00183c80140d87b4009607fd98000a06335400b00995140084846c64005805b01400180803fcd0007ec80440801edd019ab48028024234004e0854ec90000d8802a89027400181bf84c0056,
  0x84c8e300006481b608c38001242350c8009e3d240c00180800923002b54805808001750131dc809808009a30051ec800c0adf3c004616759800060800b15004614804801fbb4006c0801b55006234806c099d7df00000c8024130554005a0801a05092a00808a08307c100033c805cdaece4001e08004eb967c288012080732b000694803a0809c2b0005a08206c4aa44027c080eedf003b1481da081666d00023880be080014b130fd4803873d59400220807d090004c8804806a428011608cb9400f0081517500020c81440800c25012d4c800a084e44f0000c0803808004d5008770801608000ad08004b1018f9d002a036f30004ea664f400302c3afc001e3c1b48002019ec680004080074538b290803002ef50001e0800287011e7480440800f2500dad4803c08061c700f17c800a0801b4f010fe0802a060c24004404ef5c001208012fd1eb42080220801aa700a95c804e,
  0x25bd7400660800df30086b880c20a84b4005e0802db3005f5881041176e0005a08027b900140c807008018431aa99c8054080026903da4c80020804dd702936080b8080015100db3080364b069c069e1ecba800100659880038a668e8001c08004fd030e40803801e8b0001008006f731e510802c08389d5000058801608053ff0007bc80868fc1200040080050348132080062188d4001414c4dc0030232c0c000a080016109c4f8808408000890282f08260054d70001602546400504940b40046080006b33e4a880860bab9c002408be79300002c801ea96b28002e080d9a500021c802009d4d4000ccd462c0090180000bc0011c80821b0b1000fc08478cf000078803601dea40038025db4016c08ccfd100002482ac080198106095480560801039039c40801c080291101d2c8804e0802b6900830480620804445005a888006080002f080004714766500d8,
  0x191a44007c08147dd00024c80540803a4b007bb4801204a1f00002089e0c004e08059b1002530805808053b9000720801a081c439000254808808007271fd574808c0801949006acc806483a414003608005d100b5b082e808015c10024c083080801f3903349081f008005f3005cd080c2080064903bbfc802e08001af05d1b0806208017f50076e4805a08075f5005888803c0802e7f0256008022294edc003806b68c00280807f5b00c87c80060800ffd0a35908042080321d0016bc804a08039cd0014d88024080008b080040f048df100b802ece0001a08008153479fc819c05952c00b6080021d08003c700e06901b60cd6ac01aa208fa800102c0298007209bcdd900000c80060800679005868805408e112d000030800c080678500043880ae080045500ae0c8086cea0b0016008043f10004b080142443480028a55988005008004b10048088072080574700775480040800fa30121d4804803159c0026373b70005e,
  0x802f81032f0080a2084a5370000ec80660e413000105712f000b401a0b80134350500038e64347c003e2782d8031e0b1d4c000c01e17c005e0803e2302d678809c60a0e000720800fad012b1c80320800cb9042a4880100800805083748801402f21000040806a2b001b48800608058df00279c80a40808baf00022c803608095b9001988800a08001cd040e3c801a56bd80004c02d8e8000808009770fd2b8802a1b79fc001c83844c00f60801181006de0803606ef94001e1bf9d800b00804fd9001d488046080c0d7000f9c8008080040700e674801208005ab012a48805e13ef5400f8110264004e0550f001fe01fdec010606d458010e080035b03d164844c081250900239c801608045530008b880800800be96065d88006080143b22a684800c18e78c003408583010002f4809e08016db01ebe080220dbc2400062bd310000e,
  0xaedca0015a04bfb4004808017270f2bec80380ed01400720800bc3011498814208000ef02a8f4804e0822c85000cd88002080de5b00755c801015aa040018c3999c004a08005a7007880801e080082300c3c4801808012311a86c48034086729500002480f60800373062ac08026080fb2f0037e4801843109c0034080009d020e148006080015b080026b054ab1001e08041590004ec8030857b1400860823de9000188804603108c000c0803f0b02f13c800608000a34270988276080144d00d7dc801803485400120800d03034d58805602efc400060bae8000a00809319000cc0826008009f718f08083e808001f306141080200933c070000108022057bf400240806791003924807e1304e8002a3f7b3c0038080029308003470073c5000a080ab4d003a5080480802f5100078080500271a00012a02ed4004c0800a6122f26c8008097eac00300800e8754662c801208002ef00c1d08006080429d0060748042,
  0x100002b08c5b08062031a9c001c084262f000054803c0c5c9400562199d0000608001e798c6b4805408016e5001d5c803092bcfc002478d484001e08089b900a598807c080146b023d60801a080452b004f1c8024080501b000e2c80369ab99801c8080197916ca7880540834e8f000080800a08007c90f7fa48014080742d0104d480244b300401f208001250937a885942f5490008408000b30227a8804c0801a93031b30802002ca100034c68aa8000c155df0001402fc4800042e76a000240800089059f28801e08268ff000b4c806e080051505080080100801cb70014a0802a080020b03f5c4803c9edd44000c09078e70000248054051f3c000605ec380054080922100f72080180dedb0005a037a0400c62a8730001406d538000a036aec00260803f3b0009b8802e01d124008c048efc00b40b6ccc010e08331a50009508348,
  0x800b892a6fa480220f3cd800540ba3000006083a00300032480022bd0900030abe8d0001004e5d0001e0800e7500231c805a2d8880010a080004f0e71948226080705101572080ea0800cbb1710b4825230f828001a15490400a8062a44006c36d1840030081d5eb0002ec8024a17704009041914400060b1ff610000088012089af4f0000448052080003d08001df081cf10030080033b080036d00e1910050415c90017e080055155743c800e080028706d258802241fde40042080a4ad0001b080200750d00012080079d03fc048018080035900577480de05e480023e08016bd20af84809c0801c2b07986c801294fff8001a08099ad009454801808004c1004cac80061284e80016080008908000f11f0645000e08056230004d0808a026fb40046080280706c4b08636adcd5400a208001c90172208042080085d4d91e4800208079f3000b0880101c7b98003c0801b47000d808018,
  0x77954000c40800eb7004ff8800213a77c0022080042d547bf080121fcbb4000803a96c00300802aeb000d248042127cd800d80f02080018082088d00042880a0082b06d00010881ee0800c0b00916c80040831a4b0000548048080d91b0024e480e0080586f01139c8100a5a23c009e0812907001be8802acf4a5c0022080016f05b830801e080075500471c803808127f70001fc81729b1ba001b80812fd7001bb0816209508c000a01d8c8000c080003b0cd140800e056cbc00220e8560002408000950394c8801eddafe4004a080a1ad00323880460801421064a94809608035b702799080860cd81403be0800d8d84cc188044c7058000482f5990000c08009051cafa881180800d2d00979880e40859fa70001e080a40816d8d000ab880760aba74007e08753cb00003081ce0c167400140827a57000e74802a4cf1d80030651b4800f03844880036,
  0x8145ed0000f880420803c890414a4803a08036230005d0801e0805617000864802683f018003c0800dc70019f08034080164f01eb88809e0811a1f00017c8030039c04002a08aa3ab00002880720800ffd032dec80d60ee9380560052d08007803372800ba09d2ec00220808105008ee0801e087beef0000848008af1534006a08001670f228080840800517003228805a0c11c400c60808dcb000c7880180801fd3006d0880140804ec10021a0804e08013bb000b5480760446b8003201bb8c001e36d6d800a60d71e400540803e290203ac802a312630003c080006108000a70a516900440a60501000010801020b9b0002c46f358001814cf6803dc08191710002d080360f39fc004e080085100529880660805723008f94804408011690e43ec800c01f0dc00042a08ac00980800251008a5c8036189938006a080022d040fec824608016af00bc58826a08005a701de5c8002,
  0x16983800708b3ea800b00800d8b0034e880180800e2f21d20881540d3bc000140800581064d18834e2ef1ec0174081039f001bbc80160683b80084080028d6e5fe0800608024410281f4802c3c395c0004b4b0dc016403620c002e0da250002004451000b208000610800119040efd009e080095900869081a856886000f8080023b08003df010e51004e08511510003048024026adc00040442740024080db9100042c8018080298300456c8006080061101f140801e0a974c00120256e00002712cfc004c0807bc700102c819408001c1080033704cdfd00c640855000120804e9b008c14803a080429d000768807e08075eb00054c820608008bfceedb08172a57734018e080006d08000e5251751049c08002513b8698803008044ab028038801e08127d3000ad4804a0801d2301eb08801008899c9000048803c080111501d2b0800e08018eb05c524801608005b30058388024080170917cfa0800208029750017bc80ba,
  0x800665079db080a008007ebb10b70800209d34c0066080e2fd004ca080b808054c5000750805488ca880006048d5c00b408008410021e4802cd24cb4053408000a708000e90408d501980812077000784804e1d69d800049c300000ba058a34001e08000df0222908014080c8dd000398808e080085300900c809c6f7efc001a01bd6000c608096a100039480102df84c0002a0fe100022080149f00228c80360860ba50000c080d2089e5c005401dff4001210000070800089d568d1400c080da0b00085880300804021021b888014080028d109cd08054055c180280143da80050135208004008005db009a088038082736b00006880400803bb903d758802a080fc010008ac81d02c7c1400aed18e2800b809cb8800a808019cf051018803c08011ab004bf083b4080002f08000c72515f90006035e74003214f158000609c8377000014803409883cb00002480084e1dbc001e,
  0x805f95023fe880fc048e400188026b700048039be0000a01b80400c669390000f608006a106957c8014080ec4d0002cc8042080170f0018f8805402644000a02c508000860800b9b009cec806a0800ad90fb460803e2e30c400e808009fd018bac8372080206301bff0811601aadc001008003550249fc805030bb4c008eccaa88002c09311cd000010800602a29c00523c31e000080fdb1000187b15a0002808008dd639270802c100001d2e4128829808003a908004250062b900ba0804e5f00966c801e080010d084d68801a6c347c00640803749001b2480620203080048080100f0d76d88420a56e78000408091f100060080960801349009ef4800e01eb48002a0803551001fcc80bea854a800480411d80008377d2800d6080008308002cf037b85015c03f2ac00920800ce30a5f40800c08001a5008ea8801808009eb09791880063d8524001e,
  0x8091c900d9c08022081fd03000e94806008006f70022bc8024080074f007ac48026104638002808000a3a13958812e2cadc400e40803e6500138484ec08010fd0430848034081fe8500008480300801c73007e3c80243144fc00321aaa58000c08000951227d0801c09a8007000018800c080031300ca808090b993a0001208021d7010d9480300409d400086beb2c006414361c003802381c006a080158f08a0c0806c080004708000d3047d49003c08040bd002d908018082b001000840806602cd54003c28ff5c00f80800a631cc51c8030509894004e0696100022087838f00006c801e08017b309af50800c155778002c01ada00046080025f24d0148042080011908007090164d10024020058006e0800e7d0088cc80ea0800a7b0033588040080613901c12880060800d8703a01480300665dc004414413c02b6bfc5c8001808021c1000a3880320597d4000a082ee0d0001b0812c,
  0x80184d001a5880c00801f8501c90880080214180036172d3c02c408002bd034c9c821408006fd009f6c8002080128f00a448800425d220000c0c56e8006c57c5d00086080315d048fd480ac08005ab22902c804e080f227000810800c076f08000ebdbc84001e08001370518008034080042d1d84b8803c08002b30e6fa081c202781c013e08d476d000060800e0821c530009dc802476c1d40042080ef6b0000f8806c08033d3005c208052b059bc000e08000711da320800a10418400320a0ed4b0000088070080008306fe28834a08008e12350e483e8080166d00a86c805a083406900021080020809d27000374803c01d19400040800089029484806608241630001e0803608245c5000bc4810a1cab600018731a500010aa9970004a27c1b400be08001e71ff800806e0803a51003ba48006086d76f0000288004080443f027c308006719274002c03808c0006695aa00030,
  0x803761002c10800808005db0cfe208112051a7400da08001df975f68800a08462590000b480480805761009bac802642e7080012080040f6bdf748034080157f293d6c801e07e2700008046400000408001757a69e880481d30e8004405d220002e057f9c00de0d8a68005c08019a3004250804ea5cae401b008a237900005c81d26ee230010a0801a2d0010c482ac103154008404a95c0016028cb0002443732800060802ba900953480420ed468015c0a194000a2080a8e500021c80141604cc0028099e1c000e069cc801508072080054030ce00004081bda30000a8801a05da2402e801c40c0018080025700863c803408004eb002f7c803c84aa34002608005ab00cf3880e4080121f48cdd081ae0e220c0030abef1c00780692dc000c0800e5738520c801e0cc330002608056d50022348046,
  0x80018dc45f18806e0800443057f1c8012080215b008758807e080bd95000ac4802209b3dcd000018803208002cf053ccc80368cebb8006a5ba1840024080020906678c801822f3a400200819e1d000c4480b408029830312a4804e0807d590009c8804c361fb00042086efcb00003c8080080028d02546c808e08004ff1b54908048080f2ed00180083cc6f1908008c08022250091d0849008251830000908038a45540001e66a78c005e080013300c2e880982811980022080041b1a310c80ae0803745048ca8801238016c0044080c011000454804c22998c000e080410b0011c8800c08000c52a3280802a08017b90024d4801e039790000c087125d000098807e169b1c003a08049630050e8805a0500340042080018d0134d0802404ce780152434ccc011a057df0010808048ef00160085c873c650001a082564000a304698001803c648001a08072710090ec800a,
  0x3b4d8006041f1d8006208033f10575d4805208000350800071049bc10026080c22f002ca48082090cf000480818cfb0001208026098123d00001c800604e50800cc1efd3000a804646000180a3914300001080e2080092f004ca48584080a4d50009448064080012508004e10129fd0012080061f0979c8800c080c2d50002a082220d56cc003804182400600debd40082090588004808096a90005b880d241ff0400082289a4001208086cf0007c080040345480026080268101f16c80546a6ad4001853065c002e0800853009f4880081196d801840800125080022300cc610014123ec8001607023c00c0080021d08003a1009a1500081c9e8c000a08731d5000198805c09767000d208657a3000134801c4000003a9e5bc80120807d3b00c7b084b2080105105dd1c802e080dccf00045080380800ae547c3c0800603396400227089f00068096d13500002080060800f1700727c8196,
  0x80042d15ab10802e03639c001a060c200118dc6d10000c748098008a08f8c6b00003c81740aa5ec0326080136d0487d0808230af440002082c29300089880ac08005e711ea1080b008000bf0515308078063be001c201b8740048082914d0000dc802a0800f43563a6880480745480042080115f011774801c026d2400541b7e9c00120800043080015d2288a100d2080fb1b00047480a2023e680024080489b00ec70801a08004a95e000480300801ff300076481022d7b980064b31a50004eb28ef400b6083c49d0000c8807c0800c9501a730824c117c7800b61dcb240022d1ddf800c0080026501df8880080794a800a0080490d03c288809008f2a1d000018841c0800ef9002aa080ee088744300006c804808017cb004a1c801a197a80001808032750005b0803c08005150e3398801e4f56ec00042fd77400020802c81001090803c08018a701a0688058,
  0x8004c79c320480320809fa3001c7080462ffb5c0014d8d664001209068800e805e9980080100000d3f25888024cf0dc0002808bed5d0000908080089d331000070815a08063ef00c99c82b4a1f7ac012404d94c00560813b8f0007a080341017d802460800a6101ee04801a080044f048b6880180804801003988801e02ce04001c08022310012fc80204ec1c4002a0805ad3002e0080040800b51028f38802a08124ab0005648062019ee0005a6c00dc000a0805ed90201a8802c080826f004b4080120a30fc004e080042502f90080700cc06000202b45a00154082392700019883c6080455500096c81a407e9cc005c0800265029aa480340815e350000cc805c07832c001e080052719ddd0806a15dc2c000e08189dd0000e080180c8330002e08085d3000a2c803808023bf00bedc801e06c3b8007c080026b1875f0801a08011c30ad5ac801e0800029464ec080a8,
  0x374e5402140910e6100003c80020487b8002408b173900007080d20801d6302c35480880a3536300000c80e6021cd0007e10e014004608007e126ae58801203723c000605f8c8004ebfb1c40008081c5e900094c800403b19c0014175db400223d7898000e5ea6fc001c167c7c00980800b153cab9480060812be9000ba8806a084414009e06b848003416d490008005ae5000f051b9500436d6563c00300810c5b002cac805a27edf00018080011506c960807e132ef4000608007552b19b8802c0829b39000400801808007cd0608f0801c080badd005d48806640f62c0314083071b0002e4801809c37c007809256400040acadc0002080019105d59880847556f0002e0800b6542e0ac8032080158f003490803c084a8430002d880dc16bd800248080063d005510802801b360000c080fa1300010880ba,
  0x8008ad1722bc80780801b7f00251c81ba08053950087d8846a3f1e74000a0800943004b3080de02e50c005678a3480046ca209c000e41b8e000120cf304003a08000710b5c98802c4204300006080045d021f5c80520803a6300d080800c080a6990003d88038080008904de188070081173b003558807e0b748c000e01c400011a01de04001008016a90026ac80c26d9a38007608046250004d480da0803095097fb881c6083ad390000cc80da0c53680418080015b014a7880c20800bb901d7bc80300810df50032ec808208007ed0021f0804e08005990057e480080c6734001008001c915882c8018080552b00147c8002100071f00bd10803c0800047213ce8807207f98400f411c24400240800ae500180c800e0800ad9004f58800a08004490faaac801e08f118001a0800295011074802e31c6080026177c74008803378c008608002c59adcc0845a087422100018c8164,
  0x800db70eb490800c064b88002850329800544faa00004808006b90a61d0814402806800803e59a8001e08024c5000d648046053ee0000c080df3d000378817c08006d302587082ac080085f01eef882d0080003508002a115476900f00e7b1800481f9a78000a08000b50240cc80264f73a80040664e4800660800ac1a9757480360516f0004838d6000048080049d0f97b08008046d2000b40711380016083989f0003b48012080092311758880140801c2b00758080be080028700ee5c805008025bd0829c4802808003a1007a94804408efb4002804f23c000c1bb55c00140802527001b448094315c3c00060806efb003258801e080dbaf00372c80124f53d80012080024101bc9c800ed574680022029a0c00362d0f1800600800f4700f3a880de08008db05e7048030080403f004374805a8e2be8005408328a50000c08038080c0d90022f0802a,
  0x80d68500099883c60be094003c6cfb8c002e1b0ac8004a48dbac000a082980005608161f9002e34801008006f70346d4804808001b10a17248030022ca400360800cc7001a8880180804de1012af8802a0801b2f051a2c806813181c0004717edc003c080006d2e047c8014ae89b400a008f274000e08023ad047200801c0804c0d017d18808a0801dd700d53c80a20801e89000c30804e029eec000c28a76c004e08001cd0420608066c4c0d40018080095f006b048042080082706a4a08014081be690001b8803a0800061080010d79c8250036556818032c0806f0d007640805402619800fa083355700009c82a8454d0c000c0829ac100026c81240800c0701c524800c837324000808001f7016384801208008f50022d88058411ac800aa0803d4002e048978002408001df0b7c0080800800419010d00807208006fb0498bc8124080752500a1dc8024080019902cf4c803e,
  0x1c2c00042148584000c0800d3d006abc803208021dd03c1c08082080404300b3dc804401f57c0036046978000408006d32fb7408018081456f00021081ac080754d0168c8805208016d300363c805007bbcc002a90e96001e602e8c40016660b2800323851cc01a208002c5080064d00bb81003e6edb2c0118080654d006a14819a08010930678a0808204fa9400260c8870001c080266500f318800c44bb00000809ed673000010801e0801b4f002434802808004c77ed5b480e603c5a80484080254f02b9508198ac8ae0002a09792c000608000e343080080320800fd3001784800c08295430001ac8006805ac8003436795000480800b1b002b8080088f741000120bc59c00342acbdc001208000c12726408050080129704ad2080fc827288000a0801d4b02c9348054a0ee94000e085c7a90000d080660809a4b002b0c828e0b9ee803f0,
  0x2e2b0000880297f0013408e2e8013c080e22b0003f0802008051a3000b908040080f1d50005d0801a045ca40018080bce1000314804002b6a4005a6a300800600800c11002a7880141f52b0026a068d740468ae7bbc00400809a4f00078c80ce0930d0000a08013690c20c4800c6f71f4000c02d024001e09efd0004e05c424004e08353e7000258807808008154c18c8800208010b1007d5c802a0a4b8990000108040081d6ed00009080320805507002a64801608000531fa400802c0301580004080007108004eb01f7a1007e080164f008e8c801408046b1015b8480101e0924001e080009508000e547ee61002a080b69f003eac800c08055b1008db481700801ad500280c802a27488002da20f03401d60811f33001f60803a04aa0c01e2665638006a9c8844001e0d9698004806b38800140811e4b00476080129e1e0c003c0800445080092f0035850022,
  0x8000250800133098ab1007608001390f891c802c082e77100005c80785685440046080c27d000210802c3634d8000a03693c002a034710001403d01800180cc638001e08000e906622c802e08004a300f000800e0951c40010084416100038480c8080e16100251c800a080094d0036608026073b1c003c2bc3e4000c44d43c00940801df5012024824608011050692d080200803cdd052ed0802a4a06bc00720804bbf0006e880480800d2103a4f8808276b5c400800804eb3002e9c81e0114a6c032e088b7f500004880440851a970000a0801608007570507248006080089b0e6fb8803808012292e28f88024080586d001db080402360d0000e815b1c002a081f9d90005008078080241700073080b20803cdf0496bc800e08011450031f080162c29740074080003d4f980480340802735000e34803e662ed8001208042c5017fbc802e1cc5a8004208000f182898480441787ec0006,
  0x8000c78852e88048081b865001fc8809c084586f00015080682c7560003408001c9080064d00acc9008c08000e50c4de0801c502908000208015cd037d3c80360652d8000c080025f08d5e080362bd3bc000401b30c00c8080014b052f5480dc047184041016577c0282080010108001f7021701001852867000180945543000020802a11af4400300800269011d04800c0800af300724c80340800be925e63c801208011e700ef888036080082300f96c801e08028310b6460807e080051707605c801e08061cd0023288104103060004e036364000a0800581018870804808002ab032820809808008db01ab70804604f824003c08001850171b481aa0806c59002358802c2818c0008208066c500942c8528817674002608003970127a0806c080035f04d1388028af38d80014132230003c080221b003938804c080006b0ba6c0804ad7a12401080807ebb0005248082912c78000801a3d8000c,
  0x805e07004b4c80420736a800a015c8880006abde54000831987400101a9694009223d9b8001c0800a39044220801e168cb400ecceafbc009c5e4e3c006c080058f1a8b34800a0804bb5013fc8847ad04d0c04a608080030008788016080019100b8ec801e63df80002c4ab9b800180803143000628800608007ed0f127c802208082850077b880480ff8e800147de6f0005208207e9000714805c19e08c004017a2ac00142d950c00044e873c006c177b7c000209e08e100000880300839e570001b8801e08016e50085ac802a0801fb5000c68800c0f0d000028080229f005610801a08014e700580c817208002810120488296b4898c00dc49b144023a1941c000240319c8005a080102104c65c808c2309cc007e0801d7d0120b08036a78a6c00180800a615ad7e4801e7438880016086e3210000e480ba,
  0x800cf78a8fe8802c08075a10174a080420803235000f4c80480802e6f00c7248018cbc534001e080003b080055d0ca521004209abe8f0000148030191b0c00a0671a6c00ccca197c00c0080002b0b9d248176080035504c1188322082674f0004ec81940803f8b00cafc804c1667dc00c008001a3530454806e17c588002457d670000481c9d8000202434400280800e3500a02c801479bf740058080059907e21c80088db60c004608056e7006900805454b9b800621f10fc00b20800059214530804a080bc83002eb48012156cc8000c0929200012080982f0092bc8012965438005a0811f870037b4813006fdbc00c8be277c02ac0800049080022d077e1d036608071ad0018d0804201e40c008a43ffd8001e05e444000c0802c9300abac802e0803e0505c7d8801e0800e5d364c8c8036080059302e1a08012094031500000c80600342cc00600800a9977055c8080,
  0x8027b90a72108028082e12700096081d008238b500034081da03697401b0085121500008c82e240bae800160804735003d2c80840be134001417a39400660205c00058080b7cb000cf0806c4fdaa8004e3c0da4001a024178003a080b9a1001e8480c8080492b046094802408012230321c48078083cec00160800c951e2580801e080215900558c800c0eb5e4005008c484f000094803c080083f00740c801c0802d43001be4800c0808fb300351c805a08020770082b080f60c2f34016e0800287272d78825e2de1b403ba0889a9d00004880c8176788002208038990040d480c20801247002140802a0800ae5044ca4804204b11800460339b4001408060110051f480040b2be400360800011281ac0803e08001bb234934803c3cb7d4001e0423b000340802e190061388014082fc95000100800c214fe8002e080504700369c8044080023b01f7bc80180809053005764802e,
  0xa1532c000c08057af002004804e08010c10034e08062080782b002bfc801e04d4e0001609966c002001c544003a253ec00032082068d0003448016921f90001808006556f990080240806295000be880445fdad00078100000dc16b40806a080044f007eb4801e570330005c0800f312aa918801e0269e400c0035cbc002e16752000180827c79000750801e08092f300b6c4810a14b5a000c4080871f014a18812c0801843189300818608001f390420c8116080bb5b004bb882ee080044522f16c817e0801f4b0c90f080b408008f900364880360800bcf00138c8014080eadf0019848004080ab0b002244802607c7e0001608063c5008a9c80140807c7300c4ac8012080c7f900048880ae080006d08000e90bc3ed001c153f84001e0800107a7c98880d20800a135a46d4801a05ae80003cb84828009601f54c006408143450000fc80180803bc300cda4801e080d94500163880b40800755052d408008,
  0x6d99c0042567728000a1111740044b9261c000c08cbcc000481039c000826041400580800a7512e724802c08c742100002c80060800fef006928803601d73402680801a2306b81480021750780024091815d000010800c0800269935cd8802a13549c031218194003220734c4011c033f5c003c9d330400100e496c000808003a112d214800a0800d8b0217088068338c38000a061d04004e67ab3800180208f800080800833003b6880240802b6d033980802a08021b5000e9c801c08005175c0994801e01f54800187d85a8000c08003e53e4c3080180813e9100024080560803e81035ac48198345884001e169a0800a80addb8002ac04c6407500804c990060bc802802add4001208218a70003f08012437de4000c0ab36c009c0316d40006080013906c9f08006083365b0003848048,
  0x51a194003c080008908000d303e0950084d45df4012e01e4c0009c0800265080028704008901b608223910003c4802404043c006405dc54001e0854d3300003080240800517071e08802a027624000208011ab069cb08022036bac006e080178d0051b0808e5b674c004e030af8001a0ada7c002e0812c1f0007f8805c08228830000d0805807206000f00802047001e008008068ef000540802a650534b8806a08026f5006b64807808081df0017648038080015b0695bc806a0803ae10666c084b0080016100ae6082be0802dc500192c80440825ef500085c803608023ef00ab10809c0800e3b002c38801c080052973a100801e3da9f4005005fb9400364f12d8000c08001bb02326080120a9634000a5ecff8009e037bf4003408040910229148038164bdc001841e82c002abf645000420805b870015a4806c7cae040046080031d08004550051a9002cb99810002a,
  0x3dc158001453d5b00046094086d0000248038080036d0075348024080bd6100041c80582dd08c00080800ce50058ac81d41021fc005e05347800260221b4003408036b901c4dc8014087b54500007c801e0800c95211850805208d531f00002481ac3450d40376100001f762af880c0080215f0264a8800c02a090003e08128dd0003dc801208046c900e39080420800833001f1c806a043938009c13cc2002a605af84005a082e8af000060801ea3557c002020fc7400c008002093598ac80068d09f8000612d2a400123282f8003460a380004a08003773c9004803c03a7fc0096080011b4d15a88004080030501e54080780802db5002250808008002e302021081980809167001a208048169450000c2878b8004605288402c6081b647000920800c02bdc8008210000611f8c248006280fc8003c080503f0003c0800edd37bc00c4,
  0x8451fd00009081503aa190001e24fdbc001408019ed1e9a948006346de0009404f15803e408030fb002cd081f208002a1019494815c3111cc00900806c9b00d71c8026086c25d000058801e08008e10031fc801e03e450009cb9ce7801140209f000121147c400460802a730011a080260801d8700094c80180a451c0006080acf9003ea8804625a09400480800bdd00167480620802345010d388034080c0f1000150809223a04c00a009af44000e08b2b000120802e3905b3c48082176cb80008194cf80018080161901cac8800a08009776deaec803e0800d0f85074881a2080ac8b0003b48138c81204017a080069d02c8b080480800065080021d1c2a210080bd6e20007e081ee3500007c8018080023301608480820570f0002608006f705a44c8012b416c000720801c33170c54826e0a4a00021c0342a80054080f42b001920802a54180c002a,
  0x80098f38d1d485780800685061eec800a0802309003a08807e41d1ec00b6080020901a3c0802e044eec011a08000df052ad0803e26d03400420804ac3010b50800c08005f30079b8803c08013871ca2a0800c0801d3f049fa8804279375c00461ade88002423a7b0001808000897042808020490fc0001c0803f910003d8801e0808af50003e4806002def4001a02fcd80034080055702f6d08104038f7802100801f4b024ce8801c086378d0000308042080050b0b94cc8054094ec3300000c8002205120000cb5c238005a080015d01beb482f4081a43d00010c82a008073930005148094082e20500060c803202b8a0002ecc339c001208002dd02c220802a61562400680802f410041cc80360800d8d018a90803408b8db30000a880260bb70c00340805df102bfa4807e08006cd0281b8801402e310001c080011908006c500f5890036d7745c0024080059f008e74801419fbec0046,
  0x2d0e000100080001308000830ce40100187081500008ac9e4000963561d4001e083ea830000888016080021d03fe4c80300818233000c3c8014917f2c005808001010cdcbc812208001cf013510821c100006d024bf88022047a3c00920800d2b005f50800a2c004c002a1d7378011008021b301a8a8821611fd940228080139f012e44801e08007eb041c3080340cd6f800ba08002690548dc8074053aec0010080283100c7748036353880001e02670c00183347ac000226a250005408093970007d8801e03f014006a02ce9800686c87c8001c08004433123f0805a19868400660800737c2e77080500800fd900ceb0803a31bc3c000608005d100345080063b3574000608154930007f8800c087b6550001808002081f8610000ac8018083a98b0000c4802808020270dc28480023cfd48000c05b8e0006a08000e508003ad0307bd007a0800a3d0e021882b6,
  0x8dd7400b6649940022e0815a9100026c80180800c41005314806c050c3c012408069e3000ad480360803ff1000558800c0800e750033908018c6ed60001808046df0048f0801a08095750078348076080024b943230805c08002c503539880ee08006072f4e1c801a08006d9004988804605e0d4003202acb80040180af8007e08001330115ec801e08120d300036080f004f440009802873004240387480116087bfc0010191ab4001e080949f005940803c08000530f97c881404c33b80012083044f00041c8046080bb3d0006d880420a9695100000c80ba084bdf3000060801421627800300807a230014a880060801ce10356cc806608001fd2e1bc081720801dd709153c81161999100028215fa000b009d90000b2361f44009608004b1068490801e0800869005e8c82a6dc534802d208000e30d9c6c80480800a6f35738c8022080587b02c9d0800245c6940036,
  0x80c3b5000c8880060816d2f00025480a016c2b4004a080015d01f6e88004061500001a0827cc000cda5e1c004607e1f8008c083e7d900023080640800c2f1dfda8800239b08c02c40800b4701afa4853a08006ad0108c8801801bea8002e081dcd50002ac800c08059b100909c800c0a2d03900000c8024080103d00b60480920914ddf000020805408152b70008c8805e568ee4004892883c00540800853001c8c810a080e7d7000310802808000e5080047f015ba10014617558003a0713c4000c95be3c003008000b53bac6c805010e82401f2080195109c56880040802dd3006780800e08200e10001c480a00804643014754803c0800a7b001e84802a0800017080002f2dd279001e0800bf51a3a24801e7eb3a000724d43540014080c2e30001fc802e9e3bf8002a02c334002405e23c007208007450ae19881d61815ac03d229cbd800220301d40006362b080096,
  0x9373cc003c084802500013480842add5c005207a28000320964e7500002c85520ea1e801501b9b08015c0d7f60002e028a94007e0800aab2fb638801e1ae6a400200544cc000608011d101d44080887b429000120801867009dec800803085400040800c110019ec80600801a1707be1c803608343e500004880ea05e67400362a1668002408004fd07a340800211713c001c0800eb10017f480386893d4001008035e7028104808672eeb8005e0802c69005724802a08005ab003b8880360297b400920bd628005808001fd6b200880060b634c005481da4c05be080caed00820883181736580002492a6c001c080015d00dee4800c0413c4001a02a950006696fd0c000c135be4005a0b0f980034029790000e238d3c001808b3f5f000044801608010c12048b8802643397c0042,
  0x4a28cc037227b4f000b4069b28000e0808c27000214800408017b300cd7480028bd3800030179360001e50af94003008006f102b304803008002ab00675480720800c410d52c0801001c9e0001e0801aad000aa4800e39e2b8004608009550036e480060bdff00074080f1370041d8801e0800df3001d5c80180344b400a008007db01389c8024080394d00077480bc0800d030015748192080011b080015b274f2900422cea5c00d20b9f50027008034e1000ad083e808cb9e700006080d80cacb000480802e850099608048080585d01e030801808000ad0800443029761003c0486780038080063d05e14880300819dab001408800c080064700ba80800608007bb14f1a4803c0815db1000a3c80523fc73800b40800d3d0018908012080079daa292c80661000013080006db37f01009608077810002c480ba08016f700b760800e083c68f0003f480341667c4000e09cec0002e080676f001ecc803814c04400a8,
  0x26c930005815b34000380422f0000c0d0b380022859d4c001204bbd0006208004ff004d6c80040801993001d34800608012c1083fb8803e29f894001205f93800901ed8c800889f8058008c20bbb0000a080238f0902f48636080160f006bd0800c08004a38eaad8804460b7100036076fe4008a0802c59021a1080488da6a0001e0845f23000074801c08002b3080040f0120cd009c0880ec00560801f97031478805808000830a0a58801256ce440062081950000c783bd8017a02111c0060050914000406d3ec002aa0138800360843d450001d4809e092960008a08001b7053804801cc01284000608fada500001880a8181908002a92c9f400cc080268100453c802a080006508001254df7d9026008000b50800269018d19000a0800449cbf514801e04c4b800061e65c400260804c7f0074b08124554598008a,
  0x8006f10040a480420801d3905fcd0801e08037ab000a1480f208ee295000010802a080146f2119f4802e06b940000e08001a55e222480580803be100171c80500baf03100000481866ad2d80136080412100045c80f28a88e8003c08003df00b600800a1ff0d4007e7a3cd00012085875d0000548348081a8c30000fc81924dd16800860fb78c002808030a901eedc809c44288400440801c55002adc8048080a7e300d00c805208011c30e9748800c057870002c38c4b800100849de7000048801e080134f005034808a08038d7002ad8800202b07c00e4233e34001e01cea0000603fa240088080c41f000594802672ce68001608078850048fc805008003e53053bc804c0800dd30198fc815c0c8b7400500924fd300001c80483d8b140064080005308000fb091add0116765fb8038e0897bd700006c833808009ebb317b4802a08124750002d8809a08068ff000d7480180810d2d0007748002,
  0x82af5b000c6c801403cc94004e0800151080031302068100a00800ae503aa4080020800b3f080a348046200c100180079d7000f609d8b400fe080062b006f5884f21a0a7c000a3fd1d00018080a56d001da08074af6ec8005208000891a829c80120492f0006c0815bef0000a8806e080023380948c804837c774005e7fecf0002c08008210b651880040805a17000450806c983d48009801f208004e08002e3006964801808000a7080011902c6d5000ad71528000e02ab24001608001cd5a8ca080628c03b40040320f0400660800f59139650805687eefc0040080100f01d73c887808006df02987c80120338b0000c0292280010080003d08000471e3f190006080a4d5000324809208000d32b68088004080544900462080180802b3f00e2b0802c0f17c8004608b512300005480260800bf508f84080404a6ac0001a8e30dc001c13f35c000e08002c501ef588052,
  0x271bc000e08224b90000e0803608002e30090dc8078ccd93c02581ceb24000a08fb80008412a8a80024031a1000260803857001a0c801e08019b50036f880247cf4e0001802a7900018080069d05ed008010080694f0012608050bef1c0000408260cb0000a8803839fc280010019e78001e0801a7d008ba4800ed655300052075f6c002a0805d6502a1c8808a080033db38a1c803609d59a30000188032460c7c0018025c0c0004080268f00090c841a080a30900ed1883987979c80124080044f02c610800e080438b0044cc8046080630d00295880140801529001ac08004095a0f700001880420812839000774801830b544005608027550dfaa8804c080029501c14080740802d1d0007a8801204896400480809b51004de480cc082492b0000c481e001aa94004e080a231001cd0800c08098c9001c28801c0871f7100006080068ef2e40018283fbc0030,
  0x8029ab003ae4828208006cda99f48807008af67500001880020800493215f3c804c06d8e400a27b77b8000808005db03cb18802809733800080831cdf0004a8800a08016af1aa174808404941c006662bef0000825ed60000a0819a470001a480482348ac00440835abf0002bc80360800b03004348806a0800647010af4804aceada005b057e7c0012e0a5b84003a1e735000300813199000990801e080004703b49c803e080da0f001658816608005db04281c800c082111900047480e479866c002c0800b8901c114804603c3a80002080a53b005c9c80580a69ec00740802a2f00334c807c0824e7b00060c800208437a500007080300800067080009d0466f1002e081213f004914802a08667130001e08012b399dc003e080405d007d0080521928ac0132192ca8014c875320026e0801a2f001d948014080275300458c808e080064900f240805a15a344015e08001a5048f10800a,
  0x273cac02680800b8d009bdc801e08002d7008520800c0801d1b0b20c880480753a8003820c67800f00291f800281d44f8002008008ef008ff8800c0804e670004c0804e0800bc303b21c803a0806221000690800c51ab18001e03576c00980ee06c008a0517b800b20399cc00540803199038514815e080094d022d9080c4025e1801fe080137b040d94808008014cb000e5481ea080031301a898800208000e5113834801e0800b9903dec880160805da901dba4812c466e6c00da5e5b0000300803e81002320809c08123cb00027880064cc91c00ca029bc800020828d6300023c802e08007db009678801e08006f1017b7481521a816800340801d87000960801284351c0014080c25d000274800c08008bd00733c80161dc73001e03ae810011a80cf1c01ca044c18005a07beec00ac0547bc007208015d72976a8803e080100f027fc480a8,
  0xa555e700000c801a080187101fcf0802208058c002c083c6290001c4800605a3080052cc09fc003208001af056ea080a208003a902851c80101ddf0c00060803d1f0142b0802c0f5038007e080f9a3000284803a080015b08002770120d900122c676c00e4080154309bafc805408001df08002b302015501520803419002f30816608016450056c4802a21f39000500e53d0007c644148000608064f9001464815608b5c0049e178f740026080007108000a30256b90084803a50001805f900001608018c7058c8c80020800a7b0033b0802e080099b0b865c80b67aa238003a08002cf02eb5480420800373006cf08056078cbc00340355bc00329e966800240718f000c4037158000e0850e87000284802e08016f914c550802c0a21d800a23047ec0184063bf4014a0f0af8001a0802965000b74803a080132700585080242103480146080008908000f103431d0258,
  0x8105bb000d84806408001eb07b714800208001335075f0801c84bfe8000c037b6000740a9a4d50000088018083c41b0000588046080326f063e7c8002080106900ffb88012d3cb5c0060083bf7d00011c800a1a37c000060316ec002c0800a313e5cac802203bb3800620801a7d000b54831e08235c7000448848c08005db1dc000800608001b700a054800a9907e0004808001f700b6d0802a08111fb000174803e080004f850580801c0b6808001e08006df0032c4804eaa75d000200800161012190804c298de8002c080074f19d24080c408033c103dea8801e0800a8b062784800c08162df0007bc8120947c7c005c0544840018447afc000a080183509e0b8804a08c72c000432d654002a0801a3501a028803019c09800a2080080f02eddc8032a342d0061826d80000a80804255005170800a15edb4002a08002cf011fb880f0081340500085880180800481710bf8805a,
  0x8372b90004ac80b8058e0c006601db5000180802ba3008c40807408010910011a880180d6468002eabaa7c001240e3a8000e063f640046310e000114b0bc9806b006d948002a080137b00874c80a60618d8005c5402e000542aa568006c080109d0034a0808209e683900000c806208aec61000028802a0256cc005807155c00660800337bc7198803008004094323a8800c8c68500014080150b1431588012449d140004087794100009c8032be9048004c6e7e40006e1a479400280c0774001e0af0c8004e09c414700000c801808012af001d1c801208001a300c378803208007db58e1ac808e08037c90705d884e2123c8c0030361a3c03c40800e1702c274802c03191c002e081da230002b880740451a00022080f7810023f48026b9a1d0002a0ce75d9000004802202a618002a080095991c3148014,
  0x8002597ec87480040563dc005a08003f50043e0802a08000c708001610d5cfd00080905d400660807edf004390802e0ee32c00b6080023b0463b8807e0806341002194800c08002cf9647cc808429a4fc010c08005170075e4802645a82801420bcdcc03b4ad4e64003c08024cd0018b4800c0800125014334807a29c88800a201d47c0028080215b00af2c80800800f671bcdfc806c2f6f5c005e08016070029d080380d2be0005e0861a41000264801421be2401d28196d8003208015b50026fc80340beb9c003208034c9000508803037c9b8001c08001371f23f0802009b05000664e376401ae0d990804ac59f870004008004810214b0802609750af000014800a0802ed3003750801e080040705f58c802608ab4310000388048089c1cf000028807808001f70aef8880123d2a04005404345c0006080064d004570800412d1e800c00800ce3887418806e,
  0x54323800640805a5b001a4080200802383073c00821408007450898f88432080033500660c826408002590dd07c8080063a0c00044dabdc00265179a801420800223155c1c8012112830008c0a68880012080167500214c802408002090800641006e250028a7576400060800b89001ef0800e08010f30ddc6c805a080079f064400800445211800ba083e45f0005f480bc09bc14008208005030187c88014080024104a4a080466dd7cc006208f826300005080c00800301080059f00bc5100a8080122904a9c08118080059515da1080da74850400541de6f405321dcbb000020800e8f010394801e0804cf10027d0801e080f91d0049b4809aba14a0006e08011c500985c803406c44400020807207013c58802805ac180032080021d12c88c8030044674005408003cb0466fc800408255f100063c803e08000a3806df880281035d8000c0802a4f015990804e080159b23922c80ae3e9f28000e,
  0xad85000ba8ea43c00d40a26229000014849c15cda4000809215c0006080037304b80080885ed490004a100006504cea4804608014b7095c1080180631200006080cb99005664801e0348180014960f7000460802a01043f2c8006080007108001b703b0890014080013901739080340802e5b00fbe88060080009701f398801a080ab0d0059448046347298006c0802ff9078f90804808003ad1ca3a0803c0231480204080374f0578a0802008001cd007de0803008000a3213400801e08002dd0bd40c803008044fb000554807e07bf2800fa3e09dc03d42b65f40186242540003aac346400502ae594004c11d594005c1925440034184b54005c02581c0024385ff4008e31edc80020237928007c02a060000e1090f40060080006708001cd0ec09d0052080004720d9608032081c83d00044c8034080039701500c800c08b1971000054801a,
  0x4a2a040084080006107b48c807408000d30321dc80be08002dd00e070800e081027d001bac81d2080132d0878d083f8080202700d240805a08332c002808021dd000dbc80a80807721006bac801a055f48002a0801b7304e944800a084e3850002d0803e39a9e40042137ad000be02694c000cd300a400ea080340100145880bc08117a9003df080340825abf000108801208092c500384c801408013ed072b9c805208065f300af08828a1738fc0060080c5a700071c80648408dc004a0b4cb80436080fdc00b038c5dc00ca1d54e8003e4507c4002a08041f9000458801008012413c54d880180821e9300010880620802777000ac48030080233500bcfc80280687cc003c081910b00065480140a38040076080ce8000c76269000142adca8002a0802d0700475c802808214c90002ac82540834f43000224803c0801a3f017cfc81da1cbe50002e08062650003b48072,
  0x8032ed00807c803808000c7080042d0553fd01e008035410033f484ba0802db5008c28803008010c1127c9880140c0a40000a08000650de14480060804771009a20801408008333067d8801c083f24d0000c0803c08072a300e1d88020080098f056d68803c080064984bd50802208019b50a68fc800208017f3016c8880160800f6b0010d48006080025f1b3bd0800205aba4007008001751ccbb4800c405d8c00180800bfb00cfb480e0080015d5d895c801274108002ca08000b308001150fcfed01aa65678800480cdf8801b05203b8039c0800101793ed08046080138100450c80660b5e78000c08003cb315f00800236d514005e0b6340002007ee0000281e5eb0004e07cfd4000608018d11621f8801e031a6400120806a8701e768800811d6b800480800c2f4dda1880583aab38001e080025f490b9c803e0800851c272e08010080008b0800107022c81005a080e4e90076bc805a0801945000fa880a2089cf8300003c803c,
  0x2921f8000c0800a750073408024080963d00516880520800425013cd480560f2728000408028970bad20800244635c0060078a3c001608338d1000270805a0a2277300000c8008c92624001e080cf790086b0810e43e7fc00340801d7100105c827c08000710b5bfc801a0b1e00001e05770c00ae01f198006405d36000200affa0006c08587350000b883b208107ab000594815c1e64ec01200800d3f897f24800e02825000600817e3700113080180800d690033a08030092140002a01d2e400180d25bc000a0803ee1009d688014025400001008000e501b1e080a80806fcd003bd080240800355018288801e13ed14001a0800cf1564d18802e483a8c002cbeec740018224e2403760800757110f288018268b48003c0800083080051101eba1001a0c4d1570000048024080017f03f91c801208000ad06584080040805cd7012fa880420801fb500f18c8024,
  0x8000c103847880080b5dc910000088024037ae0005a0804b130007cc806a072858002c9578c0000a04dcac000e0803f7d02807080600801e1706b45080120d59740006080bb1f0045a08054a7c108001c051cc00018aa69d00038080869900032080340802f8100be6883b6080302300052482140800f5b006e94802c08059bd0140d4800c0224840052085ad37000090800808002b3006b80800a095b8c001808057610002dc801a08008bd0382e8808208001990f0dd4802a037350001e080051b05c1e480780800b991a90ac8020080fe95000754805ac0e3300012080063d100364802a01b6c8001008d9cbb000078803203bf74002808003e5032e74802608006c50030c8803689350c012a080026b022d588300080044904beb8800e1d2e3401d8721c2c000e080db670076d0806a85c1640132090d08032a14d8f40026080183503c518808e08008dd6e88cc8002,
  0x808cf30001c4803c08001f700d75c804c0800abd026cdc803c035e4400680e321c00360800241008ab0801e0800bc3002dac800c89911c003408011d1003a74800808156fb000b2c801c0800b2935fbd480de0802f83002850804e0804d9b00c66c805c0803e23001a2c844232101803c2085b9cf00005c804c01beac00500805f5d00b06c80462151f000540816ebf000888801a0800e6b006764804808068ef0038548036080052905252880240c26f000c015feb000100801ee3000db0801e080337f0057548006044cb8002c989470002213418400bc0802665047b94811a0800049251240802a080127109ce4480820ba528000e1157140040c72bdc0012080219505f988802a056d3c0042095a82f000030834808034e102964080240805c77000df883b408067790037b0806c08002c539ece880c8080017f0737a8807808002a1016198801608005ab064074806c10000178241b4800204b0b0001c,
  0x80e1c10050ac807809d423500000c8042080005979a490804808004090ec9a080cc08002d7349128810229475c001ec08ec8009208003e5009554847e11ff88002a080040f080078d0056f5022e0936b470000188036081893d00009c801298d2580050699cb8006c08075070149508034080092b034a5880262bbb2c0022080204d005f58800208c46e100004481080ab91c00181481e4000608000fb08001cd01f4690024088bced0000e0804207d9ec001803c5a400244118ec002a0802c170064308064023568000208016e1055ed48018080080f0d1cd480180f6d040012080003b080006b3c2801005e089be9d00009c809609f6df30000188158080058f00c9e8881a080d0a300018c804405cef40018a986a4001003d7ac0030085f3b30001bc8006080010d08002ef03a0b100265f858c000c080599f00068c801c083ad9b00009c80021acc900060903e9000160809e27001614800c080230300375c808c,
  0x816e050000b48020080d1ff00058480580800137080025f05742d0012146e80001a1b049400a63be20000900793200018080751f001650802a08063eb00189c800c080c03100071480120801835001860807803c0f000d408001910cdb28807008b3675000018800803dcb800840800b7b003f50801205a8bc00c41c4bbc00b01cbf34004c08009252ed4fc805408015c10012cc808637781800d608000172a56f4809808011ef01404482a6080758b00c83080340800ae5056fe880120436bc000208005cb6b5b80804008000ad01e300805a0800083080033507b54d002a080015b03d428809e07c234058e0800fa11f02208016b7081c0006080071300f888802c08008c3101150805241111400060800493909de0807808005f3006450803001bbd000503916d0004c08e735300001880440450700012080004308000e303b7050004080ae8f00312c80320ffbc0006008016cf000a0080220800af100cfcc806c,
  0x6df0c009c3453ec000a082d6b90000d8800e59d25c004895554400c40805615016134816219c770039c08001390f1ea88038039b08014e0867d71000054810a080722f00ce4880100800b1b5d6ee8800c0dd52000262f993c008408a2ec007e08221a10004f0802808000e5067080801e104e2c000e0800709006b78808808003df211f08803808151800241bc9200036064b140024080102100bcd4808e2349f0003e080ac5700505c8006080080f114fb880280847791000078801265ff34001e06f52800203819b8017a0803ebf00089c802208013870028e0800828307000521089e400260806f8500a1e080a008010bb07dfa081ee0382540252040d20033008001eb0caf40802208cb1400060801cf3001fb0803062b350005a47f03400120806ae1001e78802a080045d39650480060806b750005588068ad0518003a,
  0x27f84008a0801181032f28801202f04c007e0800dff016cf8804e08003770069cc80c60800ae70c06c0805c098938003008060bf015fb880720800241018f8c806c080399b000eb480300802333039724801203cf580024080032b2f4b6080546ad378005a08040df0023bc802408006bb014dec807e08001152f1980800a081723d00012c804a080b38100018880600c5e18005a080c8030007e48228080c8e30001e4836429868c01f80803ed700629480aa56ac58005a3eed8c005e0800259066e88802a080014b01c9bc80120228600036080e61d000894800c4459ec0006083d3670002d080120800185b7ceac805c0801999013f9c800a0801e4900df20801e080068300b52c809608100a5003048809e0801e13000a5480900803a5b00da8c80a80800f4d024d4c80d6cc46e000620886c5d0000bc805a080ca07000148800c081ff01000070807c0800c91003a08802c080022d048a008046080b39b0014ac803c0800bf50040bc8104,
  0x80871f012894805008345a100013480040a9b93300000c802a08b1877000090803008c97c300003080f208016db19c17480d208020ef0057b882e20429bc0010080285b055ecc80320812e390005e08018080011524d5d080342c2ea80044082236f00008080160800c9502403c802608007eb049838800c01c550004e08e6d49000074813c0800db72e06a4802a1622b800aac11f9c00cc01c48c027abf69880014080010d0500808004080143b02ef388012080554f000ec480c008006c50045cc802a283380013e08035170274a4801a94a5d0001e280ccc003411d7bc005c080bc41000824804e0a2a5800847829500196022b0c00e608027b30009288040080794b00040880560818af30000ac803c0903040034ac2bdc00b40800e6b028dac80320c440000780801f39001f90808e0796d4032a08016af0121e0812e080703901cea48022080016708001c1023d010066585da4000c,
  0xdf0b80324080b9cb000b2083c0229ae0004808212a100007080461f434c001e080417b006bb88038152ae80048083c90d00005880520ab7ffb00000c802c08004bd0569fc8070022b3c000c0880deb000024801e08129e50001388038083d86d00021880e80800851112128808aa7085c001808000e30b3f6480501b15c4007008000d308001190a1b7500366ca1e800840831ced0001e080081e0ad0004c0805e1b0007688068b3e478002a08002f90100cc808e08000970800359037a890066025adc001a08004cf00a3e8806c172220035e0b1864000e080abd7002b588012080496d00034c8016183528002425ebd0007203561c0146166e8003be1a50ec00061e15d800963020ac00063ee2c00018086d99f000150803808014bd0cb2a0800473bee8000899f6680006080039701e314800608017e913ead080220f645c00980378ac0058,
  0x6c7fc02380939b4014c08008330046c480060803341035b608012080c0d70048ec800a020448000c02805000627ab47400160eb32000121779e4001e9f39c0001a086897100010c80b82ee75c001808023c500fc54800c080a7b900444c803821c5140082080dbc7003a2080f8080582d0271d080280c3ea001ee0e9744017e01cf0801fa0802da1001fcc80120806ffd002b30804c6eafd8004e08262c900006c80740b99a400720827071000130806c4ae59801740800aed01165080de838a5c00880800065080008306813d000c0800bcf003594800c2ee1bc003008034a501c8fc802404533c001e0802ce1009750800e536d34003a0800089080020913b0010018099c90001e0808ec70022bc808008169ff002584806408437630000e480ce020890001008000ad08006c501fbf1001ea2546c001808017d5004aac80020801aad082fa080b208001c101133480aa,
  0x8000c508000ef01476100422a35dc0098d589840030089361f000064803c60395c007008207170002dc8024ad20bc006011ddec011c01f184000612e368008ad3de1c0150080175d0049cc80220806faf005070801e080015d08001df010165001e08039410139c88008028438000c0802d1d0116308010080028d08003a9029eb10006080119b00c21c8090080033b02fc6480f0080044304dfc485ea01caf0011832706000d208049b5016014800c048b640006043ff800b60853b0700004c801008011c5003204803202ad58007c2ea1f000065f22e4000205f320001203ac24002a23af280072081e03b0010fc80a00369b4001a03ff70003408007e1002a48801a08233fb00014c804208007d3002690805e0800b2d0a3b0c8072080002f08000496ff2d1001a7ffa8c000a600738002a0ac47c020002dca400e46301dc0348080062303ca3c8054,
  0x4528000240805d3d003ab88004916890001e0cc1a400540729cc0026080035b0a640080a8041450016e0801dc50059bc827008b05b100002c80a00804b3b01b87c824803bfe400d828278400ca09876000180ccf900030057f90001e146034000c21a89c0072080179f015c78800c08000650258008198084247b0001508050054eb0003c08028c106a228801e02a76c002e4b3c60001a1dc7d4000c0945940016262f080072081a33b0004a48020080013300db74800a0808dd9008bb0800c035508001228961401b25c4890007c09340802a0080232f0153d8802008029110009c8801208013f9030a84800408336c700009c803c08b6440056198a4800c60800dab100bec839c4562fc00f6a59ae800480829615000e388004085440009c0800133aa4c18803c485fd0001405d2780004,
  0x2be74002e080023913ec78811a26973c004808c3c31000054800e0801d4b000f88809c081c3910002e080544450280042083c81500012480401ce03c003608027e302e87880080d3ce80028407478001401c480007208d344001808003fd07739c80840802fcf0074a480ae0a9737f000008808a080429d0005a4800a08143470026a080740704480042121ae40018021e5c00721002a00016080095f0c5b448038080d8f50003ac81560801181005ee88030080033b007fa8801e0260fc0016021f3001ac057d78000401e630002c080be930055d88082082060f00084c80420800481005a3083502e1c30007008000df019590802c08140fb0000f88088081f6250000d8816e080023b0256d480720607680026c7bbec00300802b5500125c805e08000a703db008036080b9b70001ec80560805f7b008df8805e4d6e8c00920817c2f001d08813e0c2f0290000048006,
  0x2b16080028220e180074080006d08001010239c10258084d7bb000310832a0801a1700391480642bfc44000e08000b302f97880ac0800035097200804e080169f000a5c80741ac86c0034058b9c004a08122ad002980801e062194002208011f5003300800608023c900dd34802408004450bf34c805a3f0048001e080030500de6c802a2fde58003e08008e10057f480784136840010228864008c12b77c0022077e800072085f4c70000fc80020801aab0098a8807c08009d90085e0815e098ca4005808002c508003a900a045001a08009fd05bd0080360809f610002148028081546d0024b4804e032118006e08000650800281048455020807d94c04bc0808f3f000f6c813208048f7008220802408071cb0148f880063f1bb4005c08ce2af00005c804c080032900503480380462ec00060800e6b5dc640800a08019ed026dcc803008002d70800517005125000e0806403000bb080f608010f30041bc803c0f12bc009c,
  0x20f4c000216c01000960802c2f0005b4800c109d140088080085d01c74c86180801ead00180c805c08213fd000154803c082845900076c800a2deda80018083cad90003d880080802027000c3880160800cb9009fe48032080010100f1a88036080310301024c804208014b70a4378802408016f7001ea080ee05a0cc005608019b50045b8809c18e3e0000a08000350b14a4802c080c54001208001c1158f30804e0800283080033700a6cd00300adfbc00040a1ec5300000c802ad68d680006080fa9d00038480021d3c680024131da000240b04e970000088042082718d00017c800a233ac00002080094300365c800608008bd002f50802a2ca614000a08023f902f4188044024dc0000c0598a800a2312a84003008000b3080041b01ba9500720800d010201a080ba0d9684001e08240d9000370803c080006d314c7880f008075bb001e28800c0875bc3000080804e2c03bc009a7f6950029c,
  0x80916100c3d480040813bdf002fc4808c0800175080032901d8ad004001c614000888c64c00643d4064000c0bbd340006498588001408025010e5a0080b8080953900b2b0800609d584000e0809c5f000248802e08001192f07e480140801dd700205c802808000e3080013d05bac5007e0800407003a0880300800025b965388084080dcd5003ff0801a0cf18400280800083024414802a6b2f68009e08011a507849c81ea08004935df7c886740803ae10470208024080051700c9f880240804f19003c10801e6c577400241a60440022080d469001728803c0800577068cd0801808015670034208024029e080006a38f540044491e6c0046d81308005008037f30017d8805208008ad19fbcc808401d0640026235be000220802c0901457480740813ccd0011bc800408002a100564c80e408005cf02eadc800c27e07c007208247270002888156692b5c0020025514006c08000c505bb948058,
  0x23788005a03439c024a080ee7b000ea081c402cc68000a1e6054000805377400e208046cf000b10800833c920003a086eb9700003c80080801619005084800a0d88e800240808cb100150080366b226c00c20e7c100058080059f3fd4a081ca080a82b0001fc804008001510268ec8062080099b013268807c553830018c08062db00caf8814008f9a27000028801608100330002dc801a08024fb03fcf8802e10a0c4003c080399b008a6c801408045ad00313480221d680800740e43b000220800f4d0040448048080026b02bfd481260819c5b000150801e08001d306779480620623500048088b40003605069c000a02d240000e4497f40048089924700001c812c080be0700034c85100802f29098bfc81a227fbb8001eca6734003e08022390bbc60802a0801d3f06b66c80060800295007cc080040801c450009a8804e0800907277a048008dbe4dc0024,
  0x665e74002c08004b176a4f4804c093894d00000c803e08000953636e8801604edbc003e08092750002508076080599f02c19c80421062000078705ab0003ebfba6c0004081089d0001bc801a080032b00bd3880660807f190005bc806c080029518304482a00800eb11276dc81140800dcd0270f481149f77ec002e108d0801b8d069e8005408000c5080017f138a91025e0a0208b000014802208204fb00021080360800af30037ec809008020290173c480022546e000040aeb58000c08006bb63ba00803008000fb0145e0804208002695899d4807e14316000181d58f0002c08036f70024388022080d08100054c8014086a5c500007c8480083fd990005ec8012081cf800100800ed1001a58800608013af2de9dc8038080008b1c2e74801625284000aa0800e3500820c803a08000c7902b08804a0476b4002218c7e0001a080b46b0073cc812a08046df00ee388042d7f5d400c008006d31d9fac80b6,
  0x80069d00237c80620275d80018080a24d0006388076082308d0001448008080189b03a8a480ca0800a9704ace880d408005651a8b40801c1267380066081ca210002048168024a5c042c4d10b40080083675500058c800c0800e71005204801005370c004a09aa98008454e6c0016e47a4b4010235d52000160801c8d001a04801e5f5ed800140800b2902ae9080d008001612bfad080ba0a4a8400060d1b5000320a7954001c08019970138b4806e06a0a8007007b5e8006808005cf1622a8810208296b1000184808208005bf42b100830048d5000012080015b015bdc8036080061768eef080380803e2302e600805e01d61c00120a9ce0001421c578000a0829b3900012c81040271dc005407c2c4001808008e10019f4820e02269803c60800251d02924800c7c7b1400023859400022157d34001a1a43280022,
  0x80585b01c12080c6044d2c02a00c31b403de582b4800ac0802f2901d1c080560368bc00120821e2d0000b0800a1026fc002a0825cc700007880544258e000900808cc50051c0801e0800617020f34800636ea78002432cc10001ed18b84000e0806a6900711880760821cd100075c80daaf24180052054fb400020800277080042d0215510010116430002c02e858007611f84400503bdc0400160263a00030080002508000f14bed0100240801a110033d881500800061066fd880d2080092f0a71e4801a080013705a8c0800c024638006620de54002e08002d70b6d008078080bedb0022b0801e9bc3640266080413b000628824a06a91401223017900082080a1050003fc81580805e8b01573c803685d390000c08005950084588052079c2c0048082276500039c800e08000490800065127df900045b73a0001441f888003010e7a80016,
  0x80a6ff00594c81ca0805e85007f48818620d404000c080046913a2cc801c0813c0d000bc4805c0bcda4007883910400b208001390156908036080026908007b500941500200802eb1000874805e08439550004c88090080041b036ca8800c080009508001991ce15100360a94c40002080000d1180008036080ea4d000434802438659401120807a11004cc8804408f942d000020804e2536540084292d14010c08016a909ea0c802a047490006e080044300514c81a208001b10ac170800808006110516a081ae081c771001b3c81b208022730025a081ec0808cad005018802e6fd1dc00140d512400ca08003d70da190809608002833c1ac4805a026910001a0c157c00220669d800780803e2f00484880082269d800be08017b3004b3c80081a9a740052080010dc33318800c254df00002a15a8c00d6087713d000060800c17ee1800304698d8001a081048d000c6480100800a2104518c807a,
  0x801cb501cd90805e203d240024550c44000ea23bf0001c08ff9d100001880840800b23001f5080620259940070080006d080017b035bd500620800dd304d9c88168080047f16481880a212a30c016cb2c4940048045eac008a1dbbd8004a080134f000f04801c700f44000c08007f7d7bb3c802a08003a900a9808018080071307f230801a08020630d1aac801e0dfbe0004608003fb00743480b00e153c005a1d9d400040080026b072e408162088c4eb00009c85040805f27001584804e0800e7d11230880620800161049bd4802a080128f0ba7c0802a0802665000f348010080044300ed0c801e08009eb006930800208000ef01a234802a080142f001c88805a0809463001db4806408007d3044d84800c27b57402041a96040008823a6c007e08037f100b9b0803608011f51c1f6c8018bc789c00300803497069e9c801e08006f701b14880220616a400aa237c400096affcf400c4,
  0x23e3c000a022a70003608049450005f48012080006b080010d38b44100180800ceb014670800607998c000c0690fc00060706e000383ca6f000120e8ad40016080080f02e3e0801e083175100026480180232d4002a080664100ea608012230e1400380801871081a048088080c25d0014dc811a08009e30437b880d408cbad1000020805a08069a301846c801c08010e7007f5c8048088f2e700005480bc0800dc9020014804e080ae13001c70805803b220002a09a0ec00020800653002708801604704c016e08002c50648c0833e3fc71c0022100006156148080140f7d680010040f380044080d315002e108072080010101297c80160c01e0008a0f5544005c0800dfd0025ac8396215848001c080621d0183308036039b94002cacb4fc00ae04069000120bd934003a080b0530006788006080007f080008b12c96d005a096c2c10000188050084a97d0003088024,
  0xafd10003808030d106bc80800608016f9001c3480160c1c680030071598003c0800161080018500ed3100960804465000bf480202a19fc0016bd469800ce0842d8b000064800a5acbe8002c120df000d80882c790000a0823e0802db308accc8224035dec001601c05000426d0a4c000808091d901019c803404d4cc005a03c78000d40800eef001378800c08064db01774080d60800e4b14bc8c82a0080038f00b16c80980725140030081def10003348028081f1dd0009248084173e5c00020d36b800060801459031fc480400800833009a14804ebc544000060800b6f00ec6480860822aed000458803408000a3080015d08d3c100aa0840ab100029c804c2a9cfc01220800025069eb0801c0800d3f002088805a08a0b4000c6c1b3c00200800251049f54809608023030264e0818c041e2801080ae3280138049bc803a85eb0c801680800119080014b01f2e90102,
  0xa48248006008001f301096881d00809751000448801624930c005ad182d8004a0cdb05500000480120e7c40001008027530107a0805606586c001c8c289c006c100001d3b0b14866c080036d341bbc80b4093df6900000c801408015cd000d54801897869400161800005080004996162100a4059ed8002208001f3017b44800e4e3ae8002a028234001e0800595026c3880420e897c003c08015d714cecc803a0800fd9007548804a3808ac002a0330b00040b4aef000420801aad00804c8090024564002a080017500bdd880b615037c000617e5e00004989b38004215f87c004a6cd780003008307f10000a0808a08eb8c00de0801d99000cd0801c080236b00937881d03e6d0801ea14243400aa020ef0001608004c7006c9c80ecc594dc001208023290185a880de01d1640058024f8403442a9eec0022,
  0xb6c08800b4080023b0bcf7080c830f02003a0080048108592080180a06b0002408000c51404a8801a08002a108003d100848d0064080044f06438c802c0523fc015401ee3401080baeac00140801b7304d85480967bf968002426de8000843191d800785bee3800180800277013e5880061b8a64000a084e517000078807208022db0ef82c800633e2f8005416b06001c80807d1d002df080c208055e700173c80b408029030b1acc814802b8240282178470000e08002f500a57c806004853c009c080179f2bfffc801e080bf6b0017c0800403e298001a038374003008159070003f4813c0317ac003608001eb8925c080500800fad00166080d208008bd038104802e0800c2f0020a080240a336800500800c6d06e2a880160800641010f5c80440800623009a4c8016098178004e080001fdae38c805023530c001e08000434b6fe080408d70e00054,
  0x4267c800f81f14f8015c080158f01dba081f6080038b4c04348012965af000120801fe10087e48002082504f000938801cc726f0003c095674b000018804808036e9009fd880c20c09d40040077c4c001815a41c0042a03350000c08000d3024b5880200801aff008ee8810c575580003e088b4330000348046082920f000108806212c53c000c0b72a4011e19ed200320037b20000c08024d70221788048080006509b608800a7bcb4c007e0800a131a9c888014080079f00ae40806a25c62c006c0f02f400320cfb50004e081241300303480b8023f34007e0800065080016f68242900a4021560010207de1c00de180f20005a1048e4000a08004c100a00880360800c6d0151a4807a0cf3c8003408000df031170801205364c001208d768000e82d91400580bc19c000c0c7b2400120800053080011b03084100b4,
  0x87007f000030823c08025930122188004080008308000ad489a51005008000bf0800107140951002e08007e1003384805a082c9b70000608012080337f00432c80061a7810002a08013f9049c8c810808016bd045dec8018153b94003e0800aab00ef60800c3a28c8000603b0cc002e080018d1afca0800608002870f95c4800c0800d03255354805a04759800265eedf4016c099388f00000c801e03d1e80026080006da3b58c82041ce0a400046f20940134433c6c00d6080097705deb880380800101057aa8822e7f3cf4012c080022317c9fc80160800161031218803079c0c8001e08006b9005c048024080283d0046ec80240816c03001f2c801e0800065055c80801201e3e400c2aad1b8003a0802acd002544803c08022b7003da4804a080224b001618802226fc34004a029f80001608f9c400300823b0f0004d48170080135d00517c803408008ddc94f2c8032296ea800425e2d3402fe,
  0x8000c108002b30ec5b14024086dea100004880b6082df1d0001cc83280800827004674803c01b03c0020d201cc0004466794010a6d2ec8000c093388f000020801c080040f00ee98801408a20000180803307018170804c083bf8019e08006171f41fc82d008009350063b480cc08003b302451c804a081c46f0014b08042080122b00112c805e08032cb027990801208008a5006aa4802603e780009003b020002a038b0c001c080410b007c5c80060800eef001f9880069ea72c0006080be5d0039308014576fe800302237f8000a0694a40222063cf000b0021a7000300647f000d20801a87001dfc80540804e8b014bdc80de13a0c80004080197904440080b40804f190072488110080043f505b68822e449fcc016e0cc7c0001c05e39800240801b73044640806608003a900d0d48012281370002408072d90005e8805608078dd0004c48036080016f02dbf080d0,
  0x81264100476c803c08142a9001894808401e1c4003c08046c901b28c804c6faaf4004e6c4d40002c0805903015e98800a080006b08003f505b17d0002032570000a0fab9c004e0800ce54ed020804e07ffbc0320bbb214028e076448000a080af2b00072c800608002ab00b928804e7840d4002a035b380012abdaf40042d693b0001408002cf0774f8822208001a500b7d48120497b3c00060801807002578801202fb2400dc982ecc00120802fe70007f880500800313007918806461cbf000480800373109d408044133238004608095170032dc801405c95400b208a8fc10000608056d22efc02760f2708009c0804c0d000370800a01d484001e555780001e08036cd0102fc80980802b33001c6480281159440012080738500a6e08098c5bc30006a0b184c00200840ac3000064800a0800089080044f05b24900c644e11c0036,
  0x8243890000e4804805e68c00680806c29000494800a63da8800062092d4000c080134903003c805a08385cd000120800808048ef000cd080901ed5d00010034ad00018080004f030360808a4560e400200803ffd00bbcc8042038978001e08009070253dc80700809b9f00333c803e08003d106ee70800a50d7d40012080a3f100355880f60b3d84001e080004908001b10346b100200800083b51d50805a42110c001e2c452000400800b890613e0802408005ad30f31880980800a49020b1880e20800b290e58b481a05d2d94032808006850bd0b480ec18c41c003408086d100189c80480244ec000c5fc67c00a408000f1014da480900800557491d04801cb47cec00300926bb70000248014080b3770005d4801e0a49f800340802b5507dbe0804a06c0040006080044902134080183086b000720af9fc00fc0809b77000d0c801e08150b9000b68818408004cd0c1d1080c2,
  0x11051400243cef34002c08016d304ee148018080a2230061dc800610c630009008004ff79363080460809a57003bac8006080307d0284588132080051b10d21480140857d270000bc80180801d9908f29c85a608006c544bdf0801208044ad00a01c804c5495dc004a3b49a00010080f7ff00144080020a5a3c0034080180700590480421677300078080100f0082e0801808136f9000450808c025318013202221c009601b638006a0c99e4001a0a5a00002a053734001e0800ceb045b90800c1332e8002e0803c85008cdc800c1e1cec009c30dc8c0024080388f00429c80600807ba10007bc800201b2e0001c08043270079688018041688003008009f524fac8805007d0a80010254e68005637f8bc05640800b030015dc82ca0e113000100800eb70919508036081370f0024fc8086040e380016080277300e0f4803c194d9c0054,
  0x81887500034880660a1e79100000c80320800b11025c7880521edfa4004297fb30000c080cf19001f38803227029c00060801f1b03e10880780802f51024fe88048080d48d00011880040839e75000240801e14334c00a45ff84c016808001f301384c8286817f2000600808c0b005fa080200800139037f60800a080914500f2c4801204756800aa0a931c004e106da8041209207c00140800175080064900f17d001e326630001e0913ac000a080ad5d0005a0801808002e30b3d9080365b1ed40056080056503be18802484ad50005208006230d53e480240800b5142918c8020820d84004ed1f1b800460839b2d0000cc841c710ad400dc027eac000e38647000240804bdd0011f8801e080077974aaf480120800ce505a2988010b70738009c0846bb90000f080c0080321d007c50820030be100018080028d09a84080609de700002208016a90b92d48078,
  0x8002391431c080960811a25001d648002364d90003408007cd0035b880300801d75001e78802c0835f7700011080240804cf1006ec8803c08007450093d0801c080a561002688807e0800fa10048b48080066f04021c100001308000b358722500c608033d301bf5880843ecf3001320800a9306989c81f617e9e001581d9bd0000a55b27c000608001250800137186a51000c51aea80080898bb8007802cee801720802e7f00666c801e0800053047fb8800c082a9850002108006080062f010e24805c08023c5026c14803a02d3d8001a054964007608006ad3b9bf880080802ed30afd9880700812bbd0000d8801a0c16c9b00000480820801cb701c77082520801db3006a1481f40802e01003ed480420801f75000940801e0363040060080e17f002ccc804602620800240800151078690800e0800a49027e9c821c087d9c014e08000a70b970081644dcd380010080438d000ca8805a08003ad00f99c80082e891c0016,
  0x15e7600114080b0cf0014b8801a099794002e049548000c0800e2f029f70800c08366890001f8800e04aa7c00600808fb700122c803608019ab0345b080061793d400720800097022c00801e08078970001fc84e623e9d80010a62d080036080298300969c80660237600062945eec02aa1c8df8001adb3f94010e021638003a18e01c00e6080396b000e08800408002a52e3ad0801a0800f47211e7c805a080e629000ad8800608044d7007eac806a08002e74b0168800c0398d00012dd214c002a080276d0079f880120800d4f4ce7bc802a26ffa000b608005d1019bec815a22fb0000300800c5b031c2082820844dc500003c81340802cdb06ba1480220800dbd0021f08038080452b014d80805208003d102538c803e0779e000ee0801a4d02f1fc8008039d340010080015108001a300d825000e080464500879881cc0813ee50002a0803c0801bd700118880a4080644f0014208010,
  0x68c15800cc5902d001025d5794005808000e5080010f0266c50012082cef900010880060891e85000024801208000f11ba3f8802408022b703d080800e08000e908003f10596bd004c080046303d68c80f6080101f001ce0804213491c00120ce44800c2080378d016f7c812c0e284400a608517db00009080320801c7300205c801e0526d000220822967000ef4804208006b904fdb88020080e377006608803a0912b8b000024802a235e6000c208024d70055cc80280811bc3002214803608001d312a1a0810e080dabd0001bc80d48d9794004076431c004a08001070c63088016081326700297c80aa080031d3436b8811a02442403dc080e9d70023dc801e165c60001e08000c708002930143350026608ab8005e0716ac009808044650108bc82e0080014b08002a500f6cd001e08000970c05d080205ea350001601adcc00780800611040284808608029a10bcee8806608039bb000a3c800c0800e9b001094803431b4bc004e,
  0x6d71f8004610f6440054a03794004e58fff8002008004e1a7ad888022086e53f0000cc8024c86f34008a08013ff10e7988012080043f1be2d480020801b2500f7708016052554001a08e2399000050800a0801307098db480187f45bc00fe080044f0e735080ea0800529216b6c80a897ce94008e080bee7000ab0800c0406f80026d20c2c008e08004b102835080d80800823bd6f00805a1deaac02fc071b8401ea080194507608080c60813caf00015c80ba08009a919bd80800e0324bc008408001df08002ab00fcad0024080d261002e0480220835b0006008015bb0ad7f0800224466c00524c79e800440801af30009e0803002be8000160806011007df480080861f7f00006480ca08015670037b0805c797588005a1916540270080103d0fb65c800408031a90024b4801403b9cc003a02a6c0003209240bb000014814208001a5026d48833e080008906f2bc817a,
  0xdbc6e00040080064700cea080020470cc003c08004e1040f4c8016080559700856880d209eeec000861a9cc0076083a24f0000d8801436cb5000460803437000f54802c135dac001c03456c0062080004907aff081240d8018028a96b914022006a5fc03f2080975b000290804208040eb0014b480120aac96500000880160bd72c003002c94c000e4ad4c0001e0892dc0016c70758000e7893ac00523070c8003c08001f3b0b9e0800e0800d21010f248018091a5c0034082afd90003848098063cd4003408419e900005480960800989cd3488801208520cf000054802a0838d610003f0805009ec10300001080907e27d0005e1866e4006c026d540014080628d0015a4835a0801b0500ac00805408003a1080045500e6d905760815f0b002e7c8036080094dac4800800608027770018ec806c080875900219480340800ab504f3bc80260b7f8800c0,
  0x33dc0032a0803d0d028afc800608001af00f6208070030480002a042ce40078081343500168c80062e5b10000208000f1151f6c803601abc0003008003710274a0802a08008710b76d4802408000a301778c805808002a564f6bc801a0824b65000260809c08008050121d880b8080079d00f1f8808608001bb080048100a3250016080063d73500080b4562638004829ab88000c08005a713863080da08144e9002eac80b208020ff08f1d8804e0800acf080a5483bacc11e8007a485fb40004081daa3000144800e368230001208001c9080030500dffd006c39e08c008e07f6980044081729900133080b8080024b302760810a08024c50016b4826817b37400420800c890210488014080136d001f9080120801a4d01c9cc804c863664005602555800a8084ff090000b88060c790b800240808bdb0041f0802208003ad137994806e0801549006eb0802e08005fb06f84c805caf908400ac4d7ce40032,
  0x808a8500ff4c801e443660001e080266500172c806a080003d132f9080cc5dfa68042eccc514018a12b2c8002c089fb6b000070802808004d50370e08002080214900277c802e08001df05c580801428caa8003a063d14000c1e3264000e080d72700667080180ff080000c09657cf000028800a0800107093f6c801824c72c009e11bd78001c08005510096f0804a09ff64045c06c73c002a08000f1080010d00fe31002e0b961c005a0315000056080fee9000374801002466c00f20805d190036d080340e884800184cc9680032080021d044ecc80de08da1800be08006fb00a62c80123852780018080ce4d001008803008004c7049278803c0800517029a9081580814ee50001c0802e279f84008093031c004607144800140b66300064022008017c0a1d60100001080ac0ca0f8002006f9e800ac080024100f1808260,
  0x966351000030808a5b09140002080025705bf58804e08483c1000154801e080092b4340e080360820fa50008ec800a08013af0c4e60821220b9640334182124002c080557900040c808408031f702cccc801608077d500088880800813ba90000c880460803a310022ec801e080004f18e70081340801f01000748800c0804adb006680803a0801f7b09c96c8056080f911000560802e0800053080013702e91500140d13bc017a08152a5000178817e0802fc301af0480260d92e0014408197290026188010321f78004208000710432fc801e0805e4500262880c63df52400440802405003f3480a208003f10ba3e0820e392d9c021c0801843000f6c803e7e4c30008a2cc5240010022e5400060800239080050b007171000208003e58ee53c80103e2c8c001e080b2fd003e10800e0803ebd0016f4804608006f10cd8a8829420a96000e61592d4000610e0b8000c121e70000a100824007205ec98006e,
  0x810bb30000ec809a16837800061796c4005a0801e07002118801805e728000c0883f35000030806c08180490000a880480804ded0031f8806c082285b000210800208008ad14795c80060820bf1000320800a0800d1f0056048066080098904c08080302a6de0002c5558f8040c67be700002cb5db4003a0809e27000258804e08018d105ec74807e0d7220000808462970001d08030080262706815080ae080032b12bc9c84c0060054000c133794001405d71c005a08259e7000160801008000b52dc0c080ae03e514003808001fd520c64800a0805f5d002e20805c080486b005758803408046030057c084440800685d31628803008492bf0001088002b57924001211f8900042080230b002fcc800c08008f900391c802a151540003ad7c97c000e08005d10d5a30800a080042701155c803c03b1fc00500802983079fc4808208029a7000a80800e043c0400600c75ac012a,
  0x1b619400460810f0300040880cc04ca10001ecfe19c013808001b126613c802a08700ff000090807a081ddd1000524803a0801f51000a68806e0880b3700001c801e0800aa9001750815008005270ae070812650a614029208005db027f60803c0800d3d01ba08804e080043f09b784800e174f1000100800f5b02b29080ce0812c5300023c80060800a1f05a2f8801e2b285c0030080353300f7dc8064080575f000a2c807a6b54900214080046902fbf880da08000fb57b32c80be08025bd0008e8820a07668c00c074c364003c0808f9900255c8044080524b01961c80b20801f910ff3c0805a32b02c000808011fb0020fc816e08001f3028ba0815c01d5280006080555b0003148096080585d0007908010080da23001110803c0803b7b00e0b8802c09bcc0000c54779800ca083a84000208e976500001080220800e7502594480780867c4f00006c805c0809c2f000bcc823a1434d0013e1420dc01a4,
  0x8033470004c8805a080486d002dfc802c080030108003550192d5008e5001000042080268300864c800c080fd190027e48006057b28001e081980b0025ec800e080035963ca00802808c8b000120c53dc00300800af39f88a4800c1345d4003c32e77c000c080023908002ef042c55006e035c380046080112d02364c802a08002a112db78801e6774e400860cb1800016081093d000b7c802a080003d05a900806608038a70074c480420810e2b0020d0838632cdec001c6f147c003043e9240014080004f039ca48028080055d163e0c83f2048910010610872c003e08006070078e880520806c8300c0fc80d808038c90105cc8002089431f0000d0802a03010c00780807b7100083c80ba08000a7dcaca88012082a6730001dc8022081de67000990807e08003ad777474800602a6780012038574000c08013372a60cc8006080048136e160800808027af079c3080a008008e1009930802a6a78a40194,
  0x611580168080025700fd68803808001df008258802a08606070001cc8012080eaeb001880800a2feadc001ed9041000020800359710f5c803664e0400004080279d0059b8806e08001610143a4803c173aac004808003350221b480180d693c0018087c16f000074807e0811cb3000448801c08260050000c08020020e00003608109b700127c80062010b80036734edc00a014c424000e080682d00034080301036a0013617082c002c57ba64009409378c002ab6e620001a09103c013608000352e248080bc0f4918008801e6d801580804e85000608866c2bc010003403a3980006080211300623480020804513000a5880660b7a6c000a08000499842b8806008355550007f8802608002950112dc80180818a310012bc804cc91434001e25d388002408000e508001990507c1002c08004810a9928806602411c001c0803eef000954801e,
  0x8003df00c65880120800851550ba4801c0855999000054800601a4300018131e80000c0800355332e08801436074000286058b0012e0806fcd001a7480e206e2b0001ac4c4ec004c080002b08000bf05de1d403e02f7e800700803b8900082880240800b2d018f6080de080962f000bdc809e08024cb059948801c0921fb1000030856a0802ee701cac48032080d1410002d8801c080006b3ef040803e0820c7d00007c80061d1b18008a087f23b00003480107e657c0060081be1700047480260801e9506f118805a080696b00034c8054082bfd50002cc805a0ac9e8001c08000c79c63f0820c080016f75788880a8080009d035698809645bd8c003402dc2400722c241000420804d29000f6c800e22e9b000340800ce3001428801483da600078921e9000120801b370daf9c803c080036d889f6c804c08049690003b481c2080c55f002bc8839604c5b4008c7453b40084080084114d86c803a,
  0xa8e10008408001a5080023300bfe9018208000d3080015b0173a500e8a31a3c0042075150000e080020b080052f00c125005856b40401862ac948000e32453c0012080519700213880240a225e7000010859a03a7a4001009e69cb00000c80182b4484001a08011e7350be8802a0ac774004003066c004408007d300244480a00800e9b05b25480027d71b8002e116124006e080010d660260804608001370b949c826c08e97c018a1fdaa80032080006d0a7c2c802e0abd38001e084e11300003c802608055e7016fa08036080bf8700262c80a60513a8001a0801aff0582f48018080156b000be480460800fd3052608805008015370011c8801608438490003fc802c0803e330005e48036080118d022b38807e150ca4028608003591611608080361de0000a0800305017844800608000c708000e92f3401001e0908c401164a4f0802b8a6f6e8006a290424001a08006a30059608084,
  0x80116914c6ac826418a224006e080052703a760806608680d50000bc8006027308000a082606300030c808a080009704c260801a0cdd665000004809a0800b57008d78802c095d70b000020804202570c007e1b5fe0032808001750431d0815e26e48c001c101d3c002008001cf00a42c80820c0258000808004cd02b138805808001bb196e488002080011519ae4c819ea0b7780040662bf801100888d93000028801c080087102dc00806e0c9b1400820800a316f14a080c8090326b0000108130080008b046a10807e08000b50d11e480c8962a04001001b654001a08004eb0063b08052032ea402f608057ef004c40800a1de23c001e37cad000a401bcf800c49a3da0001e08091d9000ec4801e08008291cc2a8806c08004430632108056080982f00c64c803c0284a4003aae60d8009808001f301afc8809cbadab000401b2af00026080066502f5f4800a,
  0x3fa240001608004a9003b348096080150b00c078806c7c88100020080028d0bf050801c0827e41000198801a080aee900022480403d0d64028808016db0042548018024ccc002c038efc003c08b97cd00007c8048080160f00e3e4802a1c2fd0000a08327dd00017480ec01b334002803a9d40084c223ec005c01b57400c60800dd300b24880e408016cf01e5e0840008005e705d720807a08043a5000a94803c0b8da21000004800a044820001a0bbe2c0028087b98b00003c808a080074b367b7880240b4fc000b0080016175d0a0807207969c00068b78100084082f1410009b8801008855950000a8805408086cf00ca2080440804897000cf8800c0800aab004b8080ac08003a901087880143b8a000006070abc004e080013d0b96d8806a080003b15de248018080873500b01c811c5ec03400461e705001ca08005030134848094080521902415c801a1680e0002e,
  0x80178d000d688024020d00000e02fe9c000a08008bf024b1080ba1f96a4004808006a11552a4801208000c108004fd01ace9000c08043bd0006f08008080233311ff80808403af180016130734001a53bb280082a659b4007a35ee20008206ad34001e081e7af000120801208002f95a3354802016e7cc00106bb6d4004a1234d8002808001df0a96f8802a0800a215798648038236644002a515f20000c0d5848006a080094d42372c800e08318b500008880cc08001b102ac4080705f4f6000fc08018a7008298808c080163d07f1f08060080037703ded081e40f829805c44bcb40001a08019db010c24801208006a3040ca8801e080289f000d9c80120a0898000c15cc70002a0c631d70000048028083e3cf00060c8050040b2c009c80cdd400220ca4100054080011905a37880600801cf9019ff8800e0800f5b01c774801832380c001e,
  0xd5616000debf8204002a08f1979000010800608cfb27000034800a4fbd50007a0e662c004e080b4170005e0804601bf840042020bb0008a402a5c0116080005304187081120838a1900036c8272081059d001b58800416d4c0002c127ef8002408025970a55208046268dac00143d4fbc004012c174016a634d1802c411e2b000160800089080023b09045d008455c68c004208002ef00ca388048080214100070880a208000e9038f1c800208001510225808004049578007e080082308573480060807e47003cf0801805ea400008080040714a490800c080dc31006638802208201d70001d480180800b9b0017f4800c085b7d500026480080808c5d004304802a0800e71097ee8804c08006f100735080680298c0001e0804bdd015f8c802e080011b93a3c880c80812d8700011881b6084215700028c814a0801e25002f6885a6284a7c001c08099ad00042c806005925c0006,
  0x80052f003904807e0800e2100629880d208ee3cf00001480a205b6a0001c0f8b38003208066310255bc8058b80b6c001e080025f8b1808812608270400240801a69000ad4801e0802197000cd88002074f54003608009eb00e69880040815787002c708006080214f012e64800e0800bf5001448811a08298130002bc834008074b70004148386cba928002408006ad003f20800c037d0800461c43c4004208000e52b9f68802c086aa000280800ce300237080061ea14c00140800641073d54809c121e4400120800071031b808060080a76f00d6c0803408000b508006a101b199000c0c81c000129f3fe4008408044a502a1ec80064475580060075e58018e067d24000a08017950bd19882be576c6c001808007791a1d2c80aa1e8168025e080d0810014d481c008104ad001ecc8048080ad3f005afc8018082ad01000054800c08001cf81d9a480aa08000bf051590803003f5300078,
  0x2d89c40062062368001601a88c000c08001332466e48086082f06500012880240800e3b0073908004045c78000c080001f12b0108096080127302736c802c47a5ec00220800d81001938801401f00000cc08258802280801a510092f8819e080ac610003ec801808000e3080021d0201bd000a08041b7002da8804e02349c00de869040019a0aedac002e08015c10151b0800e3133ac0184046b5401f26fc6780014032d8000ac08017a5048eb880785e12080018080040f004f68804a6aff24003602e1c800a8acd66802da68a63c0072081d3510013e0801429bda80006104564003011ca640024181fac00542d0034001e0242e000a2080946d0013248066080009512ce9080160845ea100018c80b00800d0f06c3a4800a081bfa70000f0808a1475dc001a080094f1815b8804e080050b383fe480244f2adc0060,
  0x45e1c0078076d4c003c2f13b4003e07783004ba0809b6f00a17c8008080455300259c830c080838f00eb9c801823f534004818000076f14e4806c82534c001602e290002606f9c40034080050b0a59cc800e18412000a20dd05400160800a6301e8d080020bb064002808008a5c02f048044096515b00002c802a08007db292240800408005f30169988068045608000a0575640012282d5000320802beb00143c801208094c300044880220611dc0032080f9a3004780801e0800f2903debc801c0813e91000474800c0ec904005088f364007002bddc008a1800013513ae0803001d100000e0813c39000c3480b810da0c00ec082d00100083c801c080031300fe1c821e080033508005db005909005808000c70800191096a090096189c54035c3e041402e008042cb003a14805606a8980042080158f0025e48112080092f002280801a081a1d30006a48070,
  0x90ddd000360588fc002a040dd0005a0b9514001e6fcfc0001e6f14f401160805293015fc8801e091684020408055b70007248126082cf7500005880163e3a3c003208036590040888034086e563000030800232b124002285048801a6180002b06c19c800a0dbee8004a08111170015ac80460804a41000978804e0800a3d0b3cac802608481130000a084c203fd6c007e9b04e00042081466b00076c800a1696f8001803091800606a510800020780740138080b9cb007f04800a03351000ba083f04001e845b20008408561e30002b8802412a470001a0803eef002414807e08093b5002620803a09d743100000c80481e49d4000e333f40007c08000c1080017501ba6900a22128d400800801e0700907c8070080012508001b70738fd002c081abc30000ec802e02dff00026080060d01740480401e56dc007825b2040060,
  0x8002d71ffe54804201f4a0000e08009f52c4d3c80ae080025902bd9881360812dcd0003b48270357c24007e080296500ebe0800c0821563000168802008b81bf00003880460cba9c000208914b900009880940535b00032125d94004c06a32c0146bc8b680144c6694001920abc5c008e0804639000a80817c0640180046318aec001a08000710800137930ab9002218c00c0024080650b004494800e08635210000e08030080144d130c40801c0cb238005c080005908001cd05f4b100528e9ddc004404c34c03840803565080354801c63f234003c028824005a082577d0000d8805408064210007b0807e08001251e762c80660808bd9011058806808046b100333880b20800ac1342c24802629ccc800362fe424012c0807e35000ebc834c0948f6900000c800e08005ab803ab0800a08061c700447c800c021d1400066cec88002008007cf0cae28801e08003470f659c8016,
  0x831241000114803e08043e7000478802e080158302c754808c080569b00f71c80b408000f159b2bc809027375400d008000e901ad0c80122580780078350d18000c080276b0cae0080660801ab900a7348042083e50004e0800c9547d3fc8050a40f6c0042490f300060080dff10014f080cc08002230baf3880dc080124705232080f805ecf000127a8b7c029e05b3b0004e330f9c01640810429002624807e6ce8f000644133b803b00801e4d0079a8801c3333900006080003b08000495ddc2d000c3672fc000e1300d000060803f6500184c800a080122b00177080300800185095a9080b4042c780002062084004608005c900859880260800d550152bc8004080b4c10002dc807836362400b051899c0090081a8c30006ec8444080068300598c805e0801163037650800c08002ef014c5880362dcf0c00180800c4100755480020803c8904fe98800c0805e9f0091c0808e,
  0x92f05c0028080513500c3fc80060801d4103ed1880b60c5d14010c0febec000e083541f0008a880de02b83400dc080169f2dde9c82ae08781c90001188090091918002203adc400142cc0fc00d2080153d06aaa8800410fa700078080017f0202808020080062f002a40801e0848ff100010c80760812280014080068365e850804808037c9034d60802e08018fd025e548032047c20008408001013e9d68809c08097150001a08214082b0e1000078803008011f5002388801a1699e4006008000670e5b8c8072080049db60c00806a07ce0c00a2080092f003438800c0c3ed000427878b4000208007db018838803c0a82b000fc08008591a4958804033f73800020800b8d26df7c80040a4a0c002608064f1000e008070080025701a6a080420357b40020020f8400340805d0b0006b480cc08000c7076e3c801e0800af367ba2084288c4370002e01a46c0018,
  0x8005a7040404809c28ee3400020887467000020808a080775f000244801c1136dc004a0808acd001fc0803c08013eb05bee880340800dab004da0814a080009d01c71c8602082dde5000178800c080835300065080640d3de8003608002931bf3fc807408003a932dd34806c080296f0692d48030081e69700017c802808006f1019f148048150bdc001256281800080800d01040148807e0812f8f00032c8042080057703d10880649bbe0000440800aa9004a48809a0383f400321baa6000640970080038080b2010038f8804604866c0006039b1000921b3974007808002e3078dac8040086c9bb000174810a0800ab51b258880ae21887c007e15e9b0008e080006704bf0c816a41d22001a408003d1b7ec98821a0b7504016a2602100082099e9a900000c80180804e4f01c824802a080160900df9880260388f40016082decb0004b0805a080017501cd7c802a08000e901276880aa,
  0x830fa1000364817a02ca38007608022630095ac81080806377015804806e0e4d100088080008308001f3100921006e020e840006c4cdf80042082899900049c805886223c00c8080017f0dc6dc806002659c054a080067f003c60803e02d4c4000408035ef081e1c803c0810543002514800e08001c102b768801808008bf428638803c08022250010a080484b7930004e2d2d1c004e080f8210002f88052080392500159c801208055d9011850816a94d05c00ca0811cbd002fb8800606561c0032060478000a08001b1080036d01a00500120800ffb14da808002080138100975480040801459014b44805471a7ec00020800d5500188880760800b5100c744806608196ab00069085e80800eb10e01c08102080024100891c8014080068313063c804608013d500994880620801cf30ffd6c8006080016f0800257088689001808001afa5c388807c161fd0006e0801837002b9c800a08111d300066080200800773c76ca0803008032350008008052,
  0x80160f00cca8800804f178007c0806b870127e08012080630d0029348048080042704544480180803a51006fe480020842aeb0000c8806405e0b000ea0fa37402ba027cf800a208005575bc52c8112080017b0d6980813a07220c03360b88e000f6080496302e2ac800aa61ee00032171844001c080154100135c8002081108100140080367283e4005e50f748007e0389c4002401be7c000c0802969002fdc8038173ddc0040c175d4017c5f106400163e47f800060800d2171cb2c80140803eff0005b480760800745519978803e21df5402340de98c00dc0809c4900fffc80e00b8c9c00727c13f8008e08013c3013cbc81b6080260f04d88081f208005991c14fc803608002ef3baff08026d162c40118080176316014c800ca7deac0030250e9c0008024ff4001208065c501653880040801d2108310080500800b8901a32080d2,
  0x2130a00022080098504f02c811044a57401722098f80072064af4000c080008908001070dc62d001e08010910fdf20802008376030006a081140801b5508b9588048a7dc58006405da20007a03b6d400a2c2084800364306b40022105828004801f8480056080a153004c048144460234040e02d9b800340801d2300501080560e1c44002808000d3a207ec80540800a1f1501a48036032d60005a0806fe30014f48002081157f0010b8800a4d75c400a20d947000060386640042080a6ff0003008006116a8400fc11841c001a01dbd8001008afe170000188072080177b024354814a0800bf5006a5080180811a130003008020064840009c01c8b8000408000e508002f501878100060db18c000e260cd8003a082737300078c801a0803b710060d0814e080222b0238bc80020800025116d70802408002bd0054888046242ebc002a,
  0x4311b400aa81e338000a0801619003eac80301fe054002a08f910025e080014b00c864835a0793e0002a0800047080027708bf750002322358003a0802cdb000a1480020800515010cd080d808069f7000260800c09585800180ef1f800060bcc3c00520801c8b096828803c7da810006e5db4dc00e2080003b08001e7063ff1007a0a8994005808061c900771c80061f66e0003c0800bdd0017b8802c0800283060a308070081b2f30000f0805c2ada08004c08187570011a080f242e12c01904664dc001e080007f0a7b20802c38003800ae080dd17005cd4805a0a7f3805ce0812a4f0036cc804446f9f400060801525135388802808007f70853988098a81538001c080158307bc90803e08001371de82c80460803979000618802008032cf001808801608018710a79ac804408058270089cc8010024894002c086714100003480160800e2f00b670805408003df3cc1c88014,
  0x80020b3bbd0080302463a00018081f2710002b080301bee7000c609c10ff000014809408000c10b2704815e087ab690000e082d40801445107388810a0802b3100813480180921fff00002c8030080094301aaa4804002c87400600802f41009f9c80840803143020664829c1c9c24007c0802fed0024e480da0a19f800100806647004248800c0817245000870807802c100000e0806c6700b42c801c08104210004a4808c081dc5d0009a4800a08007db009a8080320805107011494801c821c3400623751a000486b1bb0008a55223c001e0800a7b100e40807e0c19bf900000481b4080017b080042500cd1500d408001c101d5cc804e08013370cd9888234080089b054d90807201a1ac004008008f5020b8c802616328000040829d4d0005b8800808015430b744880640800dcd00daa0805008011d7001a00805808089b30004b08008080690b0086c0804608002391ea284802a080017530a7a080c808060d90019f082b60944a61000024803c,
  0x2c257c00341fa5d4000808000df01142c8028080d979000294803608001cd00ebe080240800d7905d31881520ae4cc007c080326b00bbec81f20805323025e188002081235b00163480600806b2300722c8010080031d009dd48074080d99f0014148018995c0c00820806607008ec8804409d45004ce081de870015c4817a08043330132408022c2706c0030080060d7872fc80301188fc0054039bf40038080023b05431c8034491364006e0818827000f2080100aaf400060080013964a5808030080102b0043e080da03e0440054d62e5c00460823a2f000ee880143a67b00072080ba7900019c82a00cd76c0112080172300217880180b7c48003c8621a0001e470ab400480801ae317e224829c0800e0900ccdc80fa03ad28000623988c00060478b000480b9580005a08d4f0b0000248060080127d00104480420326e8000e08cf9c0036,
  0x2217c007a036f80000408c368f0000488072085977f000084802a0800b652b86c0809c0800827026598804a080377f00439c80360802b97000548800a8a417c003c0803d9d005d54802a068448000c1dd8100084080cff10009a8808c0ecd700090408e3000340802063091398805a08518cf00003c834a080004f07ca2081b00800d5500e2c080ba08005170a4b3c802a081e2630006e8801608000ad01527c80420802359001c9880da4706d400600f88340082231cf0002419f93800184e949800547d2dd00024080305b008a788006080011907092c80080800f4d00223c8034080f9a9004b3c801208000df09e7c08042265eb4004e0803c8903a4a081dc08022310019a8808808005cb250f68801ac1e314005a0246d000940806f83000648803808af6800f40d1850027808004ff7fb98081260800be10032fc8108089c2c00fa080013308001a501323100980801bd10023008096,
  0x8000ef07fb08800608046d300046c815008002ab15a75c803c123784006449c9ec00081608ac003c080157f056c6c80160800cb9009d088008080109d0012f8801e080146f1352e480420810601000698802408296db000910830c0862f5d00002881560801ec70173bc82a6be2800002201b90c00120804229028518807e08014e7002afc802a822fa800200800923001a38802a08013690bb58c804c08007d353dc8480120800a21003528803c182e80001e2e005c0024080044303bdcc800e82f76000040397f8006e18c4040024028a5c00be46ee880006080004308000677d223d001e080848b0061b0804e08001cf00a19480600805035039414802a9a3bc00144080715d00022880260824cb300007c803a08000d30800265019669008c08001070bf720800a08006d301a8ec8018081694900243c80320803bcb005ff88010080204d0c9c48802008024050332a8813864cfe801260efef402d00af8740004,
  0x6839280072080619d002d24809808004cf09ad3c800408046cf00167480240801f0100e49c801208001fd979ce080600809b9f0056a080140801bbf0196e880040808ce9002e50801e341d84003c0800fef006774802654cd10002205e41c001e0800d3f0bc67080240800049080021d152fe9008a09cfa4b00000c802a0801f490ead80806e080013702146c803429373c02f00802ff500109c832e57ff0000360800b2300afa4800201ed90001c0811f0b00010880da0804d5900049c80b4043cc4004608105a1005370803e8cf95c0016747cd8004a080af57001c548010080060d02eb9c801a7b1060006615abf4005a08000c70162e080580800007393870801408018fd0616e88054080374906f260814e16811401867cd68801bc080a52900990081fe0800c6117da74823c02f63c001c080063d0836ac806e17efd8001c080023321bc40800c040758000c08019cf06e3d080780809d5b0089a0802c,
  0x8006d30020a880cc080ee8100017080100800f1759ca908020080135d003eb0801e0be49b5000004800a403b00003c080664d000d688024080007f7cdc4080d8086962f000030800e0800397005a34802a080041b18326080300800463020740805a36e95400f034bd9c0220066dd4001e080efe900033080a8171060055a080100f00986c808e0bfbb000320570d400520232c80012086c86f0000fc802a080069d00309080620b8ba4003a0800607038b088012045ef4006608aa98001e7925ac00200205b400521adb88004a5cfc8c0024080224b006e7480281db68c000e0805945000b8080160801d2309dfbc80260d7eb80088080004f08000531377a900300800fb347923880506fc3e80066133c7c06a808075fb004a2c81c20f51f80006081230b000464805e02faf0001a08319c700016c80100e1384001211e038006655de440012,
  0x39d6ac0006082ab35000130808408016f700d1d880481017c800b2073adc00083455fc00d21000047244240809c080038f080042d00a23900821c1b440090080d21700527480183cbd54000c080f68900078c80140800443751c94802208037750005d081b00800853003390801e5e1ba4004403405401906154bc016e1e15f0012c082100d000198829a080640301dc7c80300800515022374800e08007791656f88010c30eb8000c08001f7080045d00b4f1001408008ef0102e8806c064df0000c08fc0010000288102074e94000608336bb000098804e88e0bc00100b850c004a0a7eea900000880120801949000fdc805a0802dc7003e80800ca5a748009408007130f6cc08048080006d0a719081140911e802e807add800749ce6f00028080048103bb8080c008000c501c20080f208057a100262c805a036ce800342b83000008691190017e08001d3a130048056,
  0x801993014410814e0800223080025707f98d01a408050530156b4804e08e333b00003080060800d3f0091ec8024ab0b0400546c9dbc02646aad2403141a6984003c0619fc000a137778007e05f9dc008c6a4d14005a080c49d000170803a02ab04000808024d70995fc8058080083300a674800c12663c003ecac748005a080575f00046c808a080048b2ecca080ca08010252f9d54810a3c2ea8000c080a223003020802a08008270159bc805a7cb0f80094081066d000690802008006ad11a7708028080020b5dc360802008205b10006a080dc3452580134beef8001000807039016980805c0801f01001fb883240847d0d00008080780800a3192f0b0804637c074000608113db0046c8802008010c1073a08803008032c90521488028106b48009008980470000d8800608000ad0170ac803c70b264000c08012b300d77c800c7c0b8400728ec9b001b20a9c940078,
  0x9341c400f23d6e20007c0801a2f03ac68800e01f93402aa186b5802a29deb8c015408000590e730c81b0080015b09324c801e0801ba71e8250805008066b90005508036100003d0d07bc800a082bfd30001b08008d28500004c3aa1a80020081c1450004d8800a68cbbc00c008089ef0001ec804484fecc00820810c79000618808c0803d1f0014f0801c04b018000c080180702fb2080020c0cdc0034b578ec004a04d360000a0859c7b000054846e0800295080079d005d310044080016102f4b88144080015d06b06081500800c0b2cd800805257270c00120801a23001c9880080809985004988802406c2200042080385701eba4803a156bb8014610fc24000401e594003e863918001819a8b8002e05e1dc002608003471fba008022561054000826602400842bbf64004208a6f870000e08010080061100300080c21c897c0066,
  0xb098c00280807393001a7c801e080007f080009d21e5f9005c08080410002b080062b471401420970e00014080052f04b8488040080a17d0030a8805a01c22400320804c2d01046080a8080064905a590804c09f22ed000018801e0abad4000e081f98b0003e08024080013908004d5023af9002e05ad7400da08004c70491c88028080708d004878804208007b5003bf4800c0801f850012fc800211d098002419f3f000048ddba8012c4d7ed0002a080121d01e3b48108080023b00a854809c08031f700108c803802abfc033c0807c37012cec830408000b502e824803e0cd5e8007008038c5000648803822ac18004830c1a8004608004fd46509c806c0801e7101854c80320df34000285b8e70009e0c2eedb000004801804d3cc0066831f8800400f7488000608016cf0022bc80cc08027530798cc803e03365800040550b0005408007cf185aa8803e1140f40034,
  0x70e2ac004a080028702f860801e7745ec0024123eb40066cba410000a0637d400c6080042700807080e02330b005920800301008afc80f237aa08002a080006b02bb0480122e361000dc0803bb702cbf8800608000d3017454801446f2340028a939ec0072080038b019a70801408073ab000c38800a183a8c0050a750cc001c080460900e484806601d9d0001e0809af30004d4801e040a2800321000b4003008000c74886a48016bff5c800480da538000608887590000b480844c1d84001a0965e890000108004080059f1d0418801e080177707da9c8024080836f014b8c800e23abd8004e457f54013e16cbd000280804c0f0151e082ca08003a10099cc83da4996a8003608005510523248114083bd250002a4804808009230a50dc800a0800eb75b4be08080098cbbd00002080fa0d4f7c00320802897003238802208004c1797e8c8008,
  0x8070ed000f60812816fd30002e0803aa50012848020901354003459b98c001ed29090008c0eae180102080552b01267c80760822477000078817483e92000bc080950500d688820a0986bc02ce08013d90018d8801e6f552c00083a205c00062aafa00094080008bbb8fd8804236b3c4004208009fd5a1e908014076c1800ba080013d01895c80640800089054024802c57eb6401620800509003730802ec70a340014080067f0dc5a480580805fe3000e7c803c269acc000201bc400012080019909758c802e08000e303744081826b16a402200800f43003d8c808c0423340018080468b000cec83f40cb004009ca86f9c00da080003d18f6e0800c035ae8000a08052c9024dec804e08006110026b8808c051280003408080210007088032160774001603ad58000c25d9700012037644003c08004cf01e9848030,
  0x9ed54001408c816b000064801818700c007c0818f25000d7483080816a4014809c8ac000c1aa1d40078080099b005d2480f6080009710876880663cc2340026081876f000500800403c228000e019e7c00105be7140018083ad2f0006e4800c15615c00145dbd1c000c044be4006a082cff5000060804a0833a8d00016c80b43a501c00fc08549e900034c8028080e7550011f48096084cd45000090807406c95800460804b490169a4812e08003fb003d6080600553a0000aca28f40090080159704134c800c01f5b40026a79c38003a080009508000f10d9ecd004404d90c001e08010bb001850837e085bd590000d480e408009a302b71480580a06e1b00000c824e0330800034080f2270038b8805c09aae0007e0805383000394800408003970150fc800614d090002a0803dab0005648026080062f01b070805208000d30304bc80a408475990000bc8112,
  0x80024b03d5cc81444c565404c408009437b8f2480a0081e63d0009fc8104020734000409469cb00000c80b0080010f00ef3c807e15ba80001208005039338bc800c04ba3c00b208018e50255608002a200bc003c379b64000a045c90001408002f9406b68806c080fa990058d08022080051501afdc8060080d58b003684809c0803ae100366c8030080031d278dcc801224d830008008230810011b081600800dc900e1f08062082a1370000f4801601ffe0002c252d18013e08001fd00fc4c861e080110b0048108016c6f69c00142f7f74003a08004eb0131e880020801c7302a01c80040800e350018e4808c0802c23000a7c801c3337440024080144d005b14801432dd9c006a01bfd800060c8a3c002a08000b5080013d0a9c0900d20800581080062300321d000608a93870000d880023a75dc00041ca6ac004e05ffd0002407027800aa080100f03ebdc82140804d8100981c8078,
  0x269a001521edbc4004e0800313020c20802810305000f00353d0002008044db00203080280800d0f0d70a08008080044f59db90801e1aa37c006a080d6c70001808014437dc80006080010f08002f500e72d0040ddff1c00140856de30000a480b402824c00b2483ee8027808004b102858880a6075a440080042c7c00a0080062fd55a5480140b105c001608020650018d8804408001f700e68080a0082ffbd000240802008003cb7a5d00805e08002ef00768c80d807641c00c2080ed41001570818c1d724801f20800f17175d0c8036458348001c08001a3166c50802a1c56cc0014080229d001ea48012adb3d0002208002dd01fb248008085c04001cb8403400a20800db712210080c008002e7010080804208000830560f4803608001df0f8c7080243c8c280032083ac01000334804e3702e800180c0e78005a0809c670001ac803a29adb0005a,
  0x3423c000808003970936ac802808002a5d43ba4808c08007cd059e3481e408021c70b1b04805a080215900b88081ac080bcff0028b880ba2117ec000408002ef005ed48132080149902191880742547e0003c081045d00053880300b537800060801843001ed480461b681001040f41d8017208005990136ec80141f367c009a09d4f85000018815002125800689737d800465e173c003c6344ac00741cf88c03400804f6d0031ec80020803ba50127488028080da7100358880780800d81001ea8800208010f300c53c81720801f0d02f220815c080006b0573488020088864500008880229adeec001a03599000180e260000547b4cb8001234d1040030080154313704480100800b5d003a7480140804c4b0008ec803a0800bf5185958803c08012290082e08024197a48022a081a07b0002d4813e2c6de80136d0a37c001e0800425006360805002b3400250,
  0xc68ee001700807dbd009b808076063ccc003008a31bd000084801a08506d70001008036030db4008e08001070800151062e0900860804855006844816c081f55300090c82c0080009708001c102180d029e0801ef7006a98805c080042d7ecb208100100003d07d0a08012136f5c0002080078d039f088004080008357b73080380800067024b808004080823300082880120808db50002f48092d39d90006a08a7d4002c01ede400182645240082080074b014d908048080fe750060c0803608020a100e3ac805008005db00c79480100800e0907ec2480ec0802359000d3482bc03adf402420802bfd004fc0804614ea1c0002087b15d000050800c082f1310000f8814a07a86c0024080ebab002674801e26798000160806a6900882c809604ae9800bc417110004614541c002a08003f1022830802a08006fb123f3c807e0800935004f80801808203e700063080080803be10049c080340802267000918804e40db5c0264,
  0x80031d1451f4803606dc50004e3c1a34001a0243e000060883c510000348040080207d00f60c805403b28c004e08123650000f0800e59a5a4004054ed6c003608059bd018708810a08095b700578c8168065894002a08001070176b08028080002f08006fb076d41004e33e01c00240804c210005ac800677835000140800f170936e8800a02817c00662d5418015c08957350000f080aa0800c6101a1948096065db000300378b000280b08e000060805ea50007ec80c8049774005881f8c400080550b40058042b4c000c0b250c002a4fdec8008c81965000520801d690dd994805421327c009208044ad0198e086c6081eea7000074814e08004c71d5968801e3a056c001e0805ad30006c080140801dd7004468808801ca88002a08000a30231cc801808413e10003e4801a0fccb0005a0800fd1000e74802a080a943001b688034,
  0x3e84bc01067672f8005c0800935040d9080160800d015377748032947cc00006080010795266c804e080281f05d428802208031b10029948056080c3d1001ca88036ddcc6c01c20335d80214083f48d0003f0802c04e1a8001e0f57ec001676953000080800b89003a40807001de2000860d014400122bcf9000709c939000a8615d80004e34775400c21088e0016816943002ac080580f00c3688046080033d00ad64804267cae80006080247d001cd4803025719c001e01ed80000609ab84008a0808b5d005ca0801aae19e4005208000e30251e88026080095500a5c4803408018eb017fac815c01bb0400140800acf001684809a080771b00084080740fb31800fc0800065193520800a03f1ec0050081385f001c348004078c0c000eae82e800b80ed408026c492040046808afd45000050800a,
  0x403b4000c019ec40016082354f000198811a03d43400cebd49a8004e0808f8d00082481381249cc001c08223250000fc8018080958100483c80120d33b0000e080002f08002410be82d002208107a5002010800c1b92e8005a08009a30071ac80320730a0000c086aea30000b8803c01c190008422dba8007208000fb08003a901671501f608000fb6114a8801e080038bc019bc8030019f5c00740231bc001e0e9a28003a08000bf023754803c43b5040422080005908007c304328900820802dd300e484832a080010f05ebf08036d090a4001208023590019e0801a080428900aabc8036953f0000600749c000420eb39c000ac17a1800080802635085568803c0454a000605280e000220815401000b6480020848f05000368802408005270043d080a01a3f10006208034810011a4804208642f700017880541a97a0002a04561400ac0806a3d0005f480b0,
  0x80025700b5748048885b1c005408007e1ddb3bc85b4080741b000cc480be027be800621dd7f400d20808f59002c30800a03153c002a0800d0f0ce8688012063bac00500cc88c0082080007f07bb40800ca80798001a67451c00cc5a23e4019e085150f000160802a0800c9103afac8058b07a14001e0801837005d6080240800e1d00271880080671180012a43ecc01a8082c5670000fc81b60807d9f01129880500801df504967880580800871006b5880840806f3d000cf0838a080015100f6b481740800eb101e74480200b114c002a0800c7764f34080280819cb5000270803208833c0006040100008208001fd0210fc801272358800b62443ac005a0800a97003cc8800c080446f01c9a080062cb16c00ba05a56000306cf040001208010210018c480f49cbd24032608001b7080029303a6d901fc0597300006080f08f00015c80903b15ac0014,
  0x58c578000c18e0d0021c080020b00bd7880200814add0001e88024080074f03b830801808004cf00ade080240801727002648800a07fbfc003208000c1080017f04b46100480810aff001390803c10ec28003a0800b6530431480680807dcb0002a4800a0813e77000a808062081a9ab002194800c0800853012dac803c080155f00275c80960863eab000100813c08004c71db0c8830e08003a1374fbc806c080006b07fbac810e9a0bc8005e080d56500270c8006080016f3880b080080800455008260803408488bf0000788086080c28f0017ec801802378c00100881fe500006c8024d1685c0048080007f0800097b49a8d004408012c10186648064080553900288c8036080169f011718801413db600004530bc800420ce814006e08002bd0073b880dc080327700f900813a0371b4001603dc20002a080026900a944803c080074f028ca480260802f27069c58801804253800540800427171b308034080b0fb000168800808039410169e88082,
  0x85351900007080180837a00166b4b0f401da08000b508000c1079aa101c8080079d004bf0803e4e089c00120804451000eb08012080335b019abc802a08e058008408002bd040850802808000498ae8e081e80800089020d50803a145704002008582c00721162a8005a08c847700005c80940827d39000d1480961bf75000201a1cd0000404e49800383c69e8003c124780000608009f7003f34803023df640060092924004e080006b049b68807008148a3002088806eb6dc14004208001ebd160c880163ac4940026af7800002a0f994c001c5b8dbc004a01be2000286b8a7000c63da24402a019d34c042c03e1b40014b7fd64000c22ba54001c08000130f44f48002080bdeb0003508028080007108000c50aa221006e3b14e4001203916000d208396a30006d4804e0804219004e20806c059f180070,
  0x501090028e277b9c01da08019b100c600802a080026501343480140801db704b35c801808033fd01bb7480400800b518834dc800e0801c99032b588030036b7800a20812ea500254c805a0bc0e000240804fa501cf188010080660100f6d8801208b194000c08097370025ec801a08004a300467880cc08039cd00d4f08090,
]

theorem S0 : RSFrame.seg 52999786000000 52999786998124 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500110410004004514404500014504400514510400510504104514000104500104410514114014500110410114410410510100514410104014000514514414514004514514114514514554550555554455554555555515515515155555145555554555555545155555541555555555554155545555555555555154555555555555555555555555555555555545555555555555555555555555555555555545555555555515555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555545555555555555555555545555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999785991808 0x0 D0 7662 = true := by decide +kernel

theorem F : RSFrame.finOK 52999786000000 52999787000000 52999786998124 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500110410004004514404500014504400514510400510504104514000104500104410514114014500110410114410410510100514410104014000514514414514004514514114514514554550555554455554555555515515515155555145555554555555545155555541555555555554155545555555555555154555555555555555555555555555555555545555555555555555555555555555555555545555555555515555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555545555555555555555555545555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999786 * 1000000 ≤ n → n < 52999787 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999786000000 52999785991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999786 <= b) (hhi : b < 52999787) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999786 52999787 RSData.cov b hb hlo hhi
