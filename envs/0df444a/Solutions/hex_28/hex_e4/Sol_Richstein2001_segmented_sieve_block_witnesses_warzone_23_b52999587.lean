-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999587
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:24:09.881968+00:00
-- url     : https://prove2.me/submissions/799fa351-11c1-44ad-b380-b7117cf0056c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999587. Every even n in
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
  0x281c6000c00c386000220848c730002c480024207e8001e0803055007bac80347e58bc002408102370005c4803859f7d4000402dbc4000e8f8528002a088d96d0000ec800a8705100068080014b1bfbe0812408016070225d8802c08085fd002b008046667e6c000802020c006a08004bd175fb0800ec86efc00d83d86ec0034080002f050eec803608003b302307081080809a550019e080aa080085f29068481080ede44029e080133700114081560a8ce7900000c820408000d304ac0480141115d4001232e340001808553c1000170802e08006df52bdec80382436040040033654009c0a0fa400900895f7b00009c8054088cad3000024800201ffc00012020e4c003a081e589000078802a094518f00000c800c19d4fc001a08001bb00a98880180800d0100bc08803a0805ffb000eac805a04f2f0000622f08c003216fc401624,
  0x71724002c7f562c004008001c90257dc803e080001d08003050adf0101c8080009705ee70810804d7a0003c0805dc10217b881da7eb62404aa08d1600028080207d002370807e08004b100303c800e0801867000ce88028c51eb8002a463e9c00240800191258a8c8030160344000608780bb000060803603567c002a0801fff002ee080321071c4004803bc9c004c5574240006068bf8004e03291c0006080047f008460807e02e944001225fb00000c1a6a78004e06c93c0008080059f004aec80f4080adf30001ec808608180a90002d8806448768000200801b2f00dfc080360800f0b00208c801009075cd00003c8012084d5cf0000308090080276b01221080380800269009a0080060afa84005801e06c004208388870000c085b8080274d00093082e208005e721b1b48018080181301fc148014504424001e0436a8001c08005090039c08050,
  0x80003d0b2b308026080bb0900086c800a080125f00ac508042556aac00686b4d1c00b458af8c0076081640500133880320800cf700c83c80301cbe8c00d608000172020088242080c317000424805e08011d70174d8808c08018f5000f808004080092b00f888809c080105106e1c080b080c32000d60a3f7400060800119065dd8802c08092bf00655080224339bc011422c5e400ae08008ad00208883921054ac00462b04e8001a0800e2f03791c800692375800180806809013aa880241d54e0001c0846d800380d79c800400800dd5005d78817a086478700003c8386080026b0356f8802a08008e100518c8004080460300cdbc80d8195da40044135884000a08001370170d08026080bb9d00035c802a203ed000dc080e657000318800608035ef01026c80ec080032b0b1c5c8012080e449003cd0800c080074f028598801003bad8000e4dc294004c063b640018,
  0x38b1ec0052145cf8002608000e5018854802a0802135003598800c08016c30110c0824a3dc344016804a6340014080011b0b0534801e0800241097e88804c1015200044085e7d700005880460c96cc0002081e0a90006988096081a0a5000aac811801f58400600800f0b0060cc806e08e7b0031608002a59403a480c20803d1b060a608004083e6ff000198803eae793c00169fdbf0001405b25800600801849034a98800a8b76ac007a08042b501e5008018bada90001008000a765cbb0805008003370ebff08034da5f08001a1e40640028080785900816c800e08056b1002038807808000bf05e7a8802e0809b3500b37c84460801f910dc15080341288680068080ca9f000ec88010da9e9800140849cf9000170806a080b5df0003fc815c0801c0900516c847a231ed0000812ede00006090eedb00002c8024080187d0039c480180803b3900110c805e08004a3099ea08048,
  0x193b8c004c08001eb00d56c80420800aab00d8a8803808013c305b298812c080130d031b50808e08121730000fc800c292434015c080034708c87480d84efe4c00fc0673a400ea0803ec501c4888068021008000c069be0000a07e41400200803b110087ac8010073a940018080062f014db480920b7158002a08186cb00134c805a08501b9000050803a080004908000973896650014768314004008000b501785c801a080433300f980821c080281b035d888270c34fe800a8084d5af000118801c0800a491507e08002037ba400520800fbb3a1dd880aa03e11400e403145c017407d804004208011f5009c10802408012b9001178803a0801d710a8b34800c083c5d1000624805608001bbc2ebb0801c15ed18002a823944008a081d8a5000270805a08008830641648126080ffef0001b082060800fad280f648172080051700672080de30009c00d46cdb2c00827117f8000e,
  0x8069df0175b88126450ea4012a08007ed02ccb8806c0800d8100d440818808220af0007308004077aa800b03a6448000c0800137024970803008006a1179d50802209f40e700000c80f008010c1029f348056080002b080008919910100520548c4002a0805a1f006918805a08001bb02ad2c80361fce48013808001c177b66880a808007c35357888194080076d00200080a60b963400980804bf1000c94803079cf1c000a221c70001a28c0840012bdcf880034080019100b91080180808c0b00d860804802fdf00134080204703b6a88070080c775000258800e082068f000c1480cc0bc90c50000048112080142f004ad080300801e95000c3080f208a05430000f481ec4cd9cc00a80800a495643a4817208013570391e08210080103d00d200802010000670721c0803008188330000a08004137988004a087b99700007480240800eb161f06480b80801bef000a2c8072043188005c20bc30004608d7ec0008,
  0x808c1d0026d080cc1808b80030080095f00f34880780392880002084614003008113db00026c803c019f3c0046080001714a00080080d2c100048080028700bea0803a0800115148c2c813810917c002c08008c33382b480060801a6900f2a8802a08008711468fc8094080006b22ae5c80087fa41c002a0800e4b006e78806408013af1b891080260a47dc0036080008308002090261c9003c0810c33000c40803c08007eb0d92c880283c1cc80026081320b003afc80120814db3000ba8810809d67801600801c5502bf38819a05271402106f1cdc011ac29b30002426e418005208002930fe2bc80627be300001c1f7088001808063d90005b880785b0c08009208001fd02686480d608049690008288026080065b0c9b44805208013ff1967b8805c080ecf50002b080100800f67004830801e0a0bcc02ba08016450eca2081500826ee70001c08022044964000cd3fcd40116,
  0x8230440080081abc30004f4803a0800449011058800208050c901b8bc8028083bae3000054803801ed9c002a08001eb038e0080220801e89040b6c804e0800047c368a0801a0256c4000c023294003c080415904b6f48142080038f080047f0133c9001e08007f7cde054800808322cf0000dc800a05de58004a29fcb400dc080d19500042c819456189c0018116ca4008208001df007d1080da0701fc005a112d08032e08047bf000b6480d20a5a68000e080411500038c805e090f91500003080f808000673aaf208012080a247005dc4812615ac90002a0801223001c0480100cfd14000e08021b30205a0801c50fbf8008a1bbfac0078080017f04bd5c80080800bf5021284803408002f917b4ac80120dbb58000c08003fd01f5908026080235901df6c8070080025f069b0480720ac6e00006080277306516c800c21962400022bf948007c0801c7300108081a408003cb3d0db88474,
  0x8016e50641908028080439300aaa080440a8edcf000008802a0833aa30008fc82c40800607088ea4802e23166002180800b99032ff08124080034701096883000800c9d028488800e1ed16c001008001b734c25480cc31e5dc0008080143b00bce480603bb8bc0022072e40001a0a40cc007016e9b4000e0800cb5007a50804608002a507bc84803c080bb5b00113480320800647032ae8801008220db000078800c08009d9032f1080600830d57000390800e095aa8f0000348064080020b01317c8020b7f5bc009408066d100540c8066044298003203125c00f60802a0101632880340801b830128a0801a088362700009480e80802867067674816a3e270800161ff074002408000710f443481106ee0b400106d521c001819838400781f59fc006e461bb80118a1017800420801615000e648480081656b000294806e311ca80036309c2c000608002e707d9b08022,
  0x47fdb4001e11b69800260800da3018acc80d0080183b0032dc80fca4178c03d208003970fe010812008bf5000149d0d08002e085e0c006e0800a99034b108012076a54003008108ad0015a4801208001f70315e8807ec87014001c62595c000c24c57c0008080634f012e74806c0807a05004a74805e54103800f0065d7802e408000ad17897080cc08020fb0033888018053e2800100805c7700c70880ce080332508c59480105485bc004408003a90042d48010037e0c003c0820c530001ec81220beb0800540808a4100b30080d2ce78b401ae0800a3d0036008020646040003c12c5c8003c0883c87000050805e080217d00c00c8018081328f00330c801844d444001a0ddc800016081b7db0000b480540801f4b008ae4802c083f7970004ac8024094eb3500001c800a080008b352c68805408008210ac9b08014081a69f00008880a675f5040056,
  0x169a180048080230b1049c8802407b1f0009008033ad003190801208000e5080018d0169f5004006db240014080b705000814805a62fef000b40d490800122c31dc003006845c0016080006b08001b1167aa9000c08516bf000060803008000d309a2c080026171740030028d8c003a0801c2b00e8f88014080055100794080ca0800083080025702906500fc0806ca9000504803c08f330d000024802608004cf048b30801e25022c010c089c2bd00003c8020080c5950001ac801c1bde9c013a2010b0013c080121d0aaf2881da0933d6300000c818e32475801560801e25001dbc80240ab5cc0090080074b16da94810e0521f800be06b6040030098651700000c80260808663001810801e08004070bd43480160809e330002b8802604c234003033860c001008039bf0093fc8056042c7000e8080078b0fdc2081102feb40001cdad7c8004e080cb6500021c80c80800119132d4c8004,
  0x80340f001c1480426218d0004402d368002e0356ac000608001cf080040701ed21005a08020c315de0c801e081ad5f000c3080300800c9500711080060805cc30069cc801ab26d30001c046188000c080001d080010f465001000c08007e108e21880203bc78800042524e00056256b8c00040800989005f1c8048023dfc00540490ec00061d9958000cbab5b000600829ec7000150806632fc940426080039704fcf8835a1b9b1c013818606c000806958c005a0671b00004080002b080003506e5f9003004dfb8006c1800005080015d3db09100440fd4c8002e88cc4400aa0853f8f000088803c0809d5b001460801808086a5003ad0805a10d08400283b688c003208004e10ace9880603c7bb80040080024b576fd88020088776100011880180800b5d83d93880060800bcb02d2bc801c16adfc005c0777f4065208000ad2ffd48807e0800469adec8c801a,
  0x1a981000d203bd7c0096085b56b0000e080100801459001200802c951bc80006080008304c6f4803c08019a9020f84801e02dab8003401ba80002c0828f31000a488042b96f2c003a08035d501bbd0812808008e107afe082e201d6ec01b60e173000464b2e2c003c1dfa9c001e08004931f239080626b7e8c0114080949700ffec81e6656788002808002570a4e98804802800800060800a1355509c80503656a4002808426830000cc801ad0137800222de0dc0036084c48000c10000d30f07e080060800bdd008d548002080006508000e50ce8d10024080094300db68802e02c78400ce03089000340806601000c18803ea4326c0090080063d28078c86cc242dbc026421b2cc001c08016db00a68c803213b070003408001f30800445017689000e034b1c004601cf8000620834d3b00082c800a1629180014080477d0324808016,
  0x8033790225f0801208c97ab0000848008080483d009ca4805a01b0f8009408002bd0273c0812e20a6ac000c085f5310000d480960800f0d000ee08052d606d400c2080755f005f08811408015110123708094080317f03961880f00802fc30009488596080142f03f7f480b210000ad0f71e88002065e24005856331c006c01bb7c00242556cc0024080254b02162480500804be5009664801e0f3d400036080b79100269c80126089b00042072274005e080cae5000db08078081680d000900804e1bf06c00201b9ac400240470440004080033d4b3bf48128163b5c00100792b404460801e010012b881a80ac128002402cdc0014a02a924002a0bffb8000807c7d8002a0ab20c00f44151dc0030bc9b8c0008080007108000b5056145000c0800427200734801c080253100ad3480a4080042509e324805808054c5004be4800608036230004f8802c,
  0x8021fb098b1484440780540056078dc00022080dc3f0020ac808a0801709007f6880060abc32b00000c80242a62f4001e08005a702266880086587a8008ad3cd2c008408d57400de0802f750017f080a80800f7f1a1aa0801e054964004208002ab08004b1015461000c279ae8008295d60c0020080189b000ebc804e20b4a80018be03b800120801da5015e54808808b4040002080353300140080300804325014fe080361000053197eb4804607de98006e05b604001008045e300590482ae100002b35e690c204080004308000fb06cc290064080285b00078080360561cc007e0800b292bd92880483314e8002a0802bbd097c8c834403c44c007c080055700447c800608026290162d8800c08000c7022350803c08a05fb00001880380b217d5000008809a8e53cc002a0800bf53d3c2080080816811000170803a08000e30b52fc803e0803feb0003e08030080433900d8408030cffc200088,
  0x305e8049ac015640250080026540ab14803c08008f90450248014081351d0003ac802a01ebb0006cbc23e800b208004fd0170f4801e101358001e0c618c001e080061743db808002080da0f00691480160800935ab831080200800dab0011508010080132d17f2508008080031d00a3a0801e0803341004eec800a01e75000200802c170007d0801e1fa98c00b2083d300050a79ab0015a2a0da405b41ff5bc00243301e400a008209750008ac808405c55c009c1038fc008cc7ee9c001e061c18002a72455c00d60801307001368801208026530010bc8026087bc6700002880168919cc0044040484000a08238450001e0800202391400120800d3f00110880482b53e8005a0caa9b90000048078080107901b94c8060084e44001e051988004c0c3750000608903950000b4802a74a6f001ce0810d89001d648120,
  0x4c7e801a61f66dc038e05c2800026837ebc00824ca310001e08048590005dc800e0e7ed8000a080009501baa4801818e2bc0014080830b00e584806601bb20004e0802069000d3c8060080094f008bfc8006080015d03ce3880e80806253002e38800c08087c50051f0804208008c3001a0482ba080a12f000218808e0800509069d5c804a080541301ebc8801e01f594000608013ed04aba0807608153910003548054080062bcfa61480140804fbb000554802e09a86b700001881b2080bb69000ea48066087aebb00015881c80803aa5000848805209c2a4500000c80b60802849001c18808808000e908004c7045b2900361962b4004e638be0008c08004092461a880460800d7910aea4801a0802a83007fd8802e198c9c001802379c00a4110f0c00ca71d5a00006025a94004808001f705682c80320802209001d20802e0801a17019ee4802008000f1201afc80c6080146f003718809c03dac000c4,
  0x809e8f00026c80360839a4b00023880120800dff001aec804c3523a4005a17287800140999b0d000010802a6f854c005e080079f0028e08018571b3001a05d82d000d8082d9d900050082aa080058f2c2b848212109d18006a085e94b00008480200800751061f1c800408003138c63dc800e080013923f8f0800a38fb14007806564c002a08004cd2e3038822457fb3000c41dcb3800380a386800220800137080025906441d002c0800d130cb1a480040800a8504434c804e1fb37800bc0800fb5029c0081140800cbb379508804c080006b0e4840806204f0ac000606ab10007808004bd169a808022089f355000084801e052b00001e08000f1022284800c54ef34008c080240b04efd4806408ec83900003c821208004ff025418816041653800200805e9f01abd88082058bb4003c05b9bc00740807c73009a9c80342a488400960802cb302a8d08014080b6a5005b8880d0,
  0xda90800f405fe2000782fa15000920800b2923e45c801c0803d850008f48060080e09f00110480240844f3b000384802c08616b7000124800608000c708001510be2f9007205a7dc0028080102b141f0c80260842c6d000038805a02794c003c0800bb90013e48030022c54001208005810b951880a60d75ec0014072ab400060800a637b3568800c08334d30000e0803c0800e9b001118803a14b3ec001408003b91fce9480360801933049d60801c291d3800b608005ad009be4801e0dec8000cc080024b183ec880040d1b20007a080ded70024ec801c083d2af00009c82540802581008d34810608000ad018600803c15718802600803eb90472d88088062c58016e09d7c4004e06354000b6080036d03bdbc805a2de1a000160e415c0008a5715c001c11b62c0036080021d026f4080f60803497013c14800208000b3016d508012047f8400ae4394b0004e,
  0xadc5d4001a0210b80060080025704503880640800125013b008140080bb3d00028080be0a10040012321660000e0800f6b108634807eb2cfb8004608023ad034a7c8074329bcc0012080245f0214f080d8040780000a08000b3080025710a1b500969bafc000180802c5700ee50805c080056500825884064369140014d9f60400040804625000edc803808899cf00005c806408000bf0ae1a480ba1950f000f808000250ca78080481899d00034080e0f90008b880740815d930000e08010080142111a4808008080037701c67081960e80d4001e080025f02cc5880540ac4a0001e08003b300858c80420802b97000c60807e0803e23007b54813a7e821000b408013ff010cd8800608397af0001b4800635629000220802ccb001bfc801a2f5fa8001c08001913a0b00811409087a500001880a8082ea8001a24d694059826a354006607d4480006c8de040002,
  0x64950001a100007f4cf6048024080033b08004bd011595002a08991c30000408006293fa4004003c144007e13813800200801b4f005bb881127ab404000608000a724eb688020082e11d000ae8800c0868900010080ce470017708026ac57f400a20d0340000a0fa2e4005a08017e102fe688054451950005602c0ec003006c77c003608aab8002a092714002203564000200804945011800800a09245d700003c804808015370dcd64806054e13c002c087a63300003480300bd6dc00c60228b800ba081770d00014c821c080016701433c81bc073bd4014402d0c400a80807771009ed480160801127002a90806c0800c11037578805408028d9001410803c14fda8014408004630b7db080840800aed274ae880080832845000058806608002c5006c348028080028703431481ec1ca10c01221375a0014808008a50197d0800c3098e8007e,
  0x3121cc002e0806d3f001d10801e0805b8700369c800c0b283c002608001b701c93080700800a2100ddd08012080089f6320f480c6077b80000c68d918000c786c30002a06894c00181219ec004a03d4f8001e10dd640042474a88000a3e5dac000655f12800080802807006f28804c18a890002c0802acd03d41884e41c1df000680801505003740800a0800acf01c824800e1c90f0003a08000f12b230c8054080040f01299c81b2097670019c0800f5b0029b8801808007f70036a88044080ad050010a08052080079d06188480080808b9300f92c810008012fd23592c802408045ad02247c8030084bdc100009c8006927df8001a03b0e400605bf8740012557ce0000a0800fd10a46ac80020b2c28008206afa4006276d5c000220807d8d01355480560800665128c508046b3ebb400c20807d4d00094081ba0cbdb4055e,
  0x800313019398803030f888003c08415000140800445003b78801864077801480801e010dc1b8802607a46400660ced1000520438fc00327f81d80232080095503ceac8056921008004608002a500c684803e098fd57000010830a0800fa30f0a8c817a03e4d801be08421cf000044802408003c704edf4800409f084001e08014a10019e08008032b1000700805bc9003f30801a41fa8c001e080027700e240808a080061f34d0cc800c0801357394d9c801608053230008588030081d07b0004388012080008308000fb051775000c08041bf00a4c4803e6b8db000300814ce70007d080d2a954ac00403977c4027eda2450024608008ef13369c801e543ec80028098eab5000018801a0216ec006608000d30136d88006665d5c027c3128e40010a49b74004a080184d00bf80804004c8000066080009d0251ac80440820a2500147480721ca00800de,
  0x8899c004c0443f4000e081e0b3000aa8803c0804bf10281b0802e0800c9d19080c80200b332c00340809d0100642c80bc08002570201a4802a05c600006a080007f080073702522502de0800a31787250832a252d340148080565f02979c803c0c296400260800f6b009bc8800c5ec3d000120f3a0c000abcb5d800a80800dfd0135188020080139108dce8805e59fd5400d811e7ac003e1cdf00002e080325d04b2c4809c080577700144c80060800409018420803c08002e3128568800c08150610006308056044fb4007e096f38007e1fab6c012c01cbc4032208001a501da3081644c064802b8080909b000b788082222f0c001208013ed0181b0802a080080501ba8c8018080080f00b604801a16c7a80012080011b04f96c8078080b48b002a7c801e02cb18004808002b302fc98802808155570000a880960243e4006808031190041fc803608009f70b9020801c,
  0x5ed000016080037300bd2481680d3f2c01401aca3400641ba74c0012080a1110003d8801e08004ff04fddc823a08066eb001ff882e408002dd00fce08136080138b001ecc802c246cdc00060ac2d00034024888004e0800cbb0b082c801a080b4e30017a88060096938009007ade8007e085551f00008c803c080084100add4800a05aa5000180dba800030093a20001a0800fa100d48480100461c400e02a7d24001e081df00048080015b8698408030080201105b96081240800cb936ea4886a40e4a70005e94b4440036080164503dbd8801e080510b01f4948078080293f00096c80b4080006d058014803267631000060808e7300f7c4800608000b502672880160eab94008424caa400302474f400aa1578b000420564a4005e066450000808017a503eda0801801ed10000668f204002808026c3011db4802c,
  0x80e67500126c80540800503080052f0081fd00ba0829e8b000480810a08001df00df6c83ca0800b150014b8800801bde8005a8e19fc00580800b1b86e8cc8014080dd170008d4802808000ad47322c8026139f6000dc11ac48002008007c39a233880580801f9706e38880ce081212500013481680344fc003c1818a400100c44dc007808047e102ae04802a08001c9037950804e133a1c0212087f78f00005080463ef904001eca8348000c080023908007cd00aef100120803ad500b8ec8014080ed1f001cac8022080118100b880804e360e64006224da600030080612d002a40844e08009d90160bc80e6080410903aa98801c0f4e6000320578fc005411d614006c08059030006a4810602d510000c081aa4d000408807808016e1008658804a08002ef0b5ba480460803dab0005b8801a2680c400460800029c595c8801a0800409003df4800c6041d4001e08000a704bac0801247507c004e,
  0x93aa9100000c8320080363100070482b208361e70003d080be08003ad014f4c800608004e100c1c8808608085db0003ec815408012730017f48062080006508000c50a8d91002a080135d025124802a08006ad0034488042085ad5d00006480b20800209169320818008532000080808321008ed080042a4908000ec78dc4001608024a101ab80800231087c00160464d000740800337094c788028080003d04acb880de080059f0ed80480b6a0bb5001b4169e780230080017508004a90101f901f20800eb1003e2480900805d47012fbc800a079ad000660afb0c00560801fd3017d688078027cb800120801d63003704801e27be78002408010a50cb6008082080064700579c808a4d8c68002415186000060ddafc0014086a4c500004480b208010515bf4588056080067908cc7480100dcb0c001ec519000060080015100dd408032080bf5f0021ac82fa02216800283489a800446df6f0003a,
  0x819eb3000830840c08006cd05b6388068622ad8000a31d7cc001808027c10087e4804e01ed98006e192b5c003a081f7c900022880aa0d1ddc002e080089f0bf26880e601f9c400ee080015b05034082a809e1459000010804208006df01ab7c800c1f363c001e08005cf0b0c488028100002f077bc8806808003f10077988046086d52f00018c802408542f300021c804e023778000e08030d700730480160803a51022140803208013f90911ec80820c33a8001e0801e400500804b0700091c810820f0b4032e0801bd9042a50803c2314f8002a08062950009fc8114524964017030b0cc0060a4812c011438e4ec001808000e901f5bc8058041d9c00ce082a3dd0000f880186e7f28004c0800409210ab08056a8e1dc014e24df98000c0800be1003930806810d0e00042080353b004b6480220801b910168d8801808000adc255a8806621d7340084,
  0x69acd8027a02b5e400380801d3f00b9ec80060801d9f0611d8802e3d96a4000e080022d008a1081120ef25c012808176b300160c80280d0134010e22c1700038080122b0604008004080015d08002cf031d89002c0388a000060edeb4009a01a3a001080834a810007b0807a173744017a0380c800120871e090000dc800408007090048848044080013d08002090ff9d5000c080280d0009dc801c19b06c007a10be5000580808ed3002dc080487fb15000ec0800fa300b9c88118080017b7956a8820c1beb90005e13047c00540864d8d00006c80300809bc5001dc4806e0fc49000340800f6729e548806e08047170004e4809c0ea554001008007b500414c80aa0801565001e80815c08000430c19b882ce16740c004e94daf0000e080df99000814808208038b7078750802a08001a505b704808a71da080038082053900018880040803383010050805c0d24480054,
  0x807ebb003e1c80a40807c810031dc80c408008a5003da480d4d5287c00c408000a708000e3b284a504da08014b70502f88192167b740008080534100152c803659d77800360803541000914805a0804735004e28800c080007f036ec0808e1d243400301ce4a4000282b5c000300801df500082080180390b000400803b7100b25080200800641c802d0801e0800551003e44809a080c197000480801a080002b114004801808073c10040f480400802af100b5bc81c803de8400aa08008f50ccc38804c081059d0001e0810408000670b83a8813e0805afd004e14816e080009708000a3024ec1025e43bc640078080091d11bc64801c08c91c00541cc50c0096082619d00010880c0080109d0039d88018080c58000c01af40000ed0bb6c0046125e380068080bb97000358809c08006170030d080cc08174d10015e88052080015d08001b701ae8d002c08c9d2b00002c803a080017f00f228800c08059db000570802408013eb00fd9880f8,
  0x32d5bc002208018ad0029d0802a786d1400720805e85001ff880180b90580044089fbf30000a0802208098150003e4801a8e86b800180800f5b0022b8804c0b9be0000804b850006408001d34a4ac88006080c2b3000324800e08028670042208022086c71500009c800208014cb00137880040801b3b0017d08084080017508001c106ac9901041340c0004e0c17cc00520800133080041b00f00100184e4e3000181000025b7d3e0801e081a65f00020480aa080195b08b310802408019db1b93b887c01f8eb800180800aed5a8298802a01b9b400603116040036082598d0001388026c314e4003008021dd001054800a082686700106880140681500028080026917b56080020800977010c04804e0800a9f00c940807c08a0e7700001881400800fad03e06880120800059080044f06952500341ade1c00380802ab90343dc801c080024b0a9bcc800e3640b8003001b96800a20b9da400dc7c7b8c00a8,
  0x8000a3040efc80ae0804819001a7080180800011586e00800e0800aa915a81c801e5c44180012bdd6ac001c080f7810003e4800e23ad30000a0e43fc000c09030c008cc8bae4002e019f50015c080005908003710cb9b9015e02d1e400dc798174004a4f47d0003c0802d61003d88802a0819729001a44804c08003f1047a54801262b488000c218130011c0802bbd003ab8804ca77060005a03fb4c007208000e327aff8804208000475c0f9480f0080ac7f001a7c80020802717004ca080d2031084010c23b4dc00140803a8700233c80160e2bf00042467d54000e317d70001c080a6f70070f88054814b9001d661954c0058aaf1b4053c02c5540070080013900b8a4802c080365900089c80b8080d489000f6c803c23ce5c003031680c005aca7718004e08010f1001a4c805080020c0034c5d7440008,
  0x81d7f70000e484040864da1000064843005f91c002008003350800425005ac5002eaf4bc80018504198000808095e3003ce8801e0806c6500d4d4801c3945cc000e1d8658002e0846e41000384809e08006b903c6d080f6080871d0100b480124ea460006c01b8c80004080207d002100801e4d58cc0014080112d000d1c803c08016f703350c800a080006133beb0803219431400400800fe900a11c804a080b69b0004788094080755f000870803c0dafe8008c03b7e00058080080f00ecd080200800db701a270800a036d44002a1c0e18000c0800dff4c023080060802c390017ac803c080013d080015d073f8d003c0802a8b02b6ec80085d638c007208000df013e808034080463d0003a8801807d688007e08034d3019554804208013ed001ab8829c08009f7533210803c08006cd1e8e8886f6a4dddc000a080008b2bd478800c0604e0000208018eb002edc8028080434f0006e48036bfbf20002a,
  0x28f6f400300807901003d3c85820ca10001261421ec02a608b66bf000028802808008bf4c4e38803c0800061323160803c72c3d80048080118100a818802008000c5080028d023a990006056374000a3883f8002cacdb60003a0839cb30001d4801a3cbac800066aaa1c00240801f990010f4801c30650400060800b6f025aa080cc080010108002bd00de79001e0800db70bf2a4800208008db067b888022051b4c002402bf5c001e08032cb04dd0081f208000530df254c5340802f2701d4fc804e0804fa9009738801408088ed005890801608017a51614e48078080187f0214bc80b40802e8501476c802a234f78009808022a305ba48808a0800c73001cf4808a28ab40001604a01c00020470f0001c080344507ebe880440811069001bd0802a6ba7f4000c08020fb002084805401e7c40066247070002a0800b470016ac802e08005cb8d384080200cda000046080335f0004ec800c,
  0x80243d0f3c74805808061cd007d6480686995fc005408008530569d480ae08078e500078880c00803f3b001228803a080024b01074c801208471110000f0803c08001af05d8b8c02a02fdfc002408000c701e27c800c0800abd021624822a2399b000300802c2f0022f0800c04b5f80004080006d0800449026491001e09f4f6b00000c8042080477d0005708018191be0000cc6c708006608018e514469c81bebd1c4001da83cfbc02a402841c007a145af0002a130904001608004450049b080780805bf30008a080540800761003468803e080371b000f1480720bbef8000416d250000607c82400ce059df8007608127a90009e4801408037a9000d948010080684b016d0480141975f40028080062b006444800e329c60002409faa8001c080010d07446080ba96c99c001a01a63800761d5a3400a208047170003d8801201c0ec00480801e4d000eac8038,
  0x11833400f40800d8506101480e408098b9007f1480260803d2d00fcd080b46a88f8004802caf8006408024d911d630804202a324000e080077320e010804208493430001ac802408003a108003fb007c95000a5df09000d80801a050459c0800e08036f7019c24807e0812fb30002f881a8c006780140423ae80028080834d000d68803690981c00ce03398001000a7580013e080823f0002dc8216128e6801c208024850075cc8020056e240022048e10005c080069d014b18806c24a240001e08010c1004774805246b3600014080359900c1e8800a0a58ac00624dea2000dc0346c8005c08001df0800527008891002a88db9c000c73754c00d0082789b00087c806c33c4bc02d8081f2dd000a848006080006104e130804c22a628003e0be0ac002e08206fb0008a0800c685d5800366eeb240212030a180030083afeb0000b88096,
  0x2b5480054403410000608010b103b48480200240140058080047f04e8f48008083d34500029c800c09a6f9300001480ca0c0b580032080069d0d5ed480160864d0f0000d8801a092c5c00189b8e2c0094080020908002c504ac4d003c24ecc4002a0c2af000085071a0005274277c006208557510001d8825e02a9dc019e949280011a0822fe50003dc83c4080025708002d700791500200801e0b01eb2c80224673400042238aac0008020f1400049c6a8c008a08002ef008bb08048080017b11340080080275b0007c080082152a86880120800b6f9ded4480064eda58002408000650d7e80806c3bc4a8004208004cf01214480ea038b5000323b0ffc00780c2aaf300000483182ce514012c0837bd70002ec801815052400460803341008538803e04b1cc0004080d1bd000144801e2064d8004e1b49d401e0100005356bb5480f8,
  0x800fd90293d0800c114888002a08043c702a00c80801fa57c005e01c6f801be080022d04890480b8cd0a940086072a3000be080a493000234800201eeb00028940020002a6f3f3c0008080457d00080c801e0a1540005a3bf45c000a080c56b000258800c08001331e9660838c08083570001b882d00978613000028806c42193000041e4f68001a02688400420807f19004990802e01f374000c080382100357c801a0802f09001e58805a08d983d00007c80ca0800943011ee08018119af0000608002410202748048080001d0de14480660801e4f03c768806c0815dbd003090803c990a3800060800fa30013d480a2080649300b56880260800335004c3c80360544f000c608002a505233c80960800529c90428867602b194007208099c70032888006080003baf2dbc800803ecd4003c0d3744002a0800d1f0077c080240803ee10055788048c788180058,
  0xbf2cac00462865600092113d74034e0f1d2002100801271041900803411f1d80026c48c7400ee55aeb000480800119554d60800203abd4004003477c001422b7540016102d68003c08036230006908252080228700d71c8060083637300012c802c080741b00025c80d208000a377e670800608004cd1f60e4801c08266a7000aa48006221b20001a0800373080046300c815001c465f54005c080170900c634814208782801044f81f000fa0a3ea9f00000c82240817cf30000dc8084b7304400121fc1d80004080020b01e6c08014033c28002e481df400683a69f400220804db3001cc88104080065b00c9a080403d0560003c08006070fdb48801a0353e4006008000c5056c14805a087e41f00008082b6080004f0c71c4810a100001348ca00807208022030327348108080463d00032c801c0801733024324802c0433fc00cc080010f0800233022625000a,
  0x36340000a0806f65001074803208003a90253a8805a08000a7758e84800a082668900030080860800959019f24809408009ef255e048084080051101104c807a08033b9009950803061aed0001c092478000e0213ec001008387010004ec801208000710f3ca8803808216f700104880720a0864000a0803577000990807228c8e4023a080591700da88835a2aafbc00aa0800335005230800a085f74d00003c800e01eb20001e4d5a0c00a8024a640006082babd0000588040082635f00040880aa4c37d400b4198c1c006c08089db002b34812a08013190ce2e0805a080010d012684800e0800373014530802a0800b5702b874802e051360009601e564000e08663801d2478a4c003022da54000c080c6f100012c80540314c40036080017503bd1880aa74ea440204088c36300005c8162081c9190000e88040025338000623bc44006601c6b00002,
  0x33198003810abb8004636536402a80345dc002e177bd0002608029210137bc8046b218380008138e18000c38f3f0009c029708001e08024cd00e7d4803c2bc9540046756078000c080007f33dce080720870f3300002480540800e1708076c801a080031308762080300800209020d4086360803acd002adc801608000e908004a3018d39000e04016c000c080286701e94c8016091b48008a0807b19008f3480c6027fa8007ecb9a24001e0801da5014d3080081bd52000283bf7300008c161000016080139103522c803c2bf1dc000208003fb1585288004080ec0b003c90801861a2e000420361a400423f7db8004e486c5400c8ddf05c003a086c75d0000788098080040f1aabc880300b74a80064080013708002e7011b21005012cc8001360801169229aac8170082f023000434822208018c116a1108310358e9000c8,
  0x8138c700140c803a190320000c0a0025d00001880080fd3b800720800125014ef480220280b0003c080107300a458800e082035d000454801205de08000ac80b2c000e080bc410008c8803a0816ab10012e4800808020b9000b54807069c5ac00061b9528000c50f0a0002601b85c00227c0ef000300804d41000e10801e1571c4004808013d53778ec8042026fa00024080d67b0001c8804e2ba694000c0809c3500405c80e40572dc00c61abad000360800043296cac8248055c3400640f54fc0222108168037a6149fc0006080010f00e1c880f0b93db8000c0bdc10000c089b6ed0000b88004cd7130003c080189d0012a8805447f9d00050080076d032110802e075dec00023cac30000c033f8800100241c8005c0f0e6000e4a95328002808ccfe3000018800e028594000a,
  0x807a69002fcc801c4e7cbc003e06d310000a080127d0028448038374b04005201dbc8000c0231f00006083938f000084804208000ad07c86080060a259400c00801025016e9c82be0df8a8015c9169e00542120b5c005212a728000e080120d20711c8004081aa2900017480380dbc64000466f45c00066ba090006e167e7c00720823de5000130802e9df8e400260c62d8001008003977692a880840ecb80000e08030e5001a8480040800b9312495c8014d33fe400060cf7280012483c8c00240801a2104a714801e039680007006bee0001408002dd02aa58808e0800e3b20fe148050081ed1900040480702922cc010a086314500002882e214e90400701fdf4c002a02fb50002408439550000d880060822cd300048c80060800b2d0101d0803e225ab4002e0801b37021eb885b4250a5000ae,
  0x8554ad0001ac80401dc6c4005c15e7bc00280ad3f4002608d611700004080d20801d89000e3c83ea0c0c38001608015b50413c4800209249800c4034ad00096080293f0ac134803203f98000285dd3b00018080002908001010a5601001e080042d3262a4810a17fcf0025008000fb08001df01a5b101860806ef900141c801e26aca8000ca10f10000608005db00369c800e0822711000b788046048edc00060800b89024db0800c0b626800125977d4000e1187d8002404399000541b38a8003613181c0070081eaf300092480660801dd7005fd0809c080065b06940881580800b93020498822208b50df00004c803421528c02c608000e95df9d080de081cc7500016c80b2080009d0595b08026080179f01cfe4802a08001fd03f6b081020258bc002e08064db006b108044080b1a9000188801e08027a700316c80280806e95003d5c801e020a0000442e2368002a,
  0x8000a7111888802c2827a00028080016101afd080382992a0003c08005810d4f9880b408000c154500080041b3288005a33978c003808bdf4d00002c8036067ad801c20803925064cac802a09929001260800dff016264802e1a3508001a0812739000c94800a080033501176080260b503c00cc104f9c008e080151f1d2ce08060080042d22b5a08230080156700118080300801ddb0031a080060800137080031302e845004c14706c00c608d097300003080ae521544006020382c016e08001df8f50c8800e64612c004c047334040e08023290013c8810213f86c000e080636700032880060800a67c49f64800c139eec00240bc4ac002a0804445024a188012080307103c6c480ea09c55d700001080fc0805bf10008a880ee01df9400d40800977001ba4806a756c00005008028970062208018053f30004e0f6cbc00161b2a48003608004cd178adc8074,
  0xbf68400662288c00054d330780004a5039000320822553000094803406a2b401a4080009508000a308d865010a080946d000578803008492df000148837e12e23c003a080013d04c0688030057888007208008f98674a48014134ef40012ce3128003a080025100a8cc80a206d65000bc080025f0800427005df90060087133f00012881e603e0bc01c0080383500ab2480847ad834000c080305b0305dc80d20a3398002a080065552cfa480148234840010218874005003fbec000402019c00540fdaf401884f1564034608b680002a41dad40002035938004807c4d8005424f3d0004c025a28004a01f5d4009c080135d1354c480a60800b938370c0800206790c0078020764001208000710245688046041fdc0020080a3f10016fc802a0e525800820452dc018008003a10128c48186,
  0x801f85001c08801404fd60002a080066500fd2480900fe224000408013070048cc803810da0401560be708004021b6b8001e08005bf1f650c8014081002b0011fc80060800c25132d88801c0800329301e60803c08005cb0a34888054080004f08000650dc2c10014215b780124d6479000060803ea1004bb480a2085b0000380803c35001fd081422deed4002c0aa4bc001c0a368c003c16ac6400a80800e8f1230cc80320806bdb00a2d082940493b8003008539e1000088806008001c108007f700aa390022080f17b001314802a0388b000c0416df0004408030d100b97883de08013690b721480e848845400120804e910174a880301003f8000e0800d0301b68c802e08029230056a0802c080e071004e088046bef254005002fbdc0066452b10007c080033500f4c8800608029ed000cfc808608013490e348080820804adb002a248144080032900e334808a0800dab06a860816a,
  0x80092b010ae0802808081430098d080020b4bfc002e082ca950000908092075b1400040800751027b948066239cb80018059c88000e91aaa400100800295069eac801e1cb570004e0814c750018e4806608004fd1fc93880360458ac00600900759000024800626f430002ad3c6a404e808004a301292c814e05fa9000300843f0000c8de3580002081e8650011b4801e0b86e80022028044000208001f3052b70803c0800b5700395880460733d4012208009fd004fd880e408004c70041608046080074b002034801a0800c83387a60801208001c9080083f00a05500300800e8701366480220800c2f0f72a8805a3903e40054080050307eb4c8002080004708001b10377a9001c054e40007e080fd6d000864871c08001f30285ac804ec80890003c080089f0ea1b880480876729000068800402dba00056111344000a08000bf9cb5e0800609c504000e0800859002ac88058,
  0x39884c0078831ab400460800359067860800c0800593407838801e0484a4001e085d8cb0000f080fe080887b000a348028080142f001a4c803c0801e3d000b9481701c8d3c02267e2220002a080377500ce648018054c0c00380802b690060148040c3afec001e0957fe10000308060080030102e8f0804236c9b4000e825430007e5aae4c0054056a1c007c176034006808b788300004c83125f5400002808183d900027080181201800012c8eac4000e092f15d00004080600805d1700028080340805aef025d58826a080d5ef0004ec800c3b256c00020802e390189f8805e08001150158f480920808d010001e881360801525006d5c80680800bdd001dcc80780816c400d23d7b58001037f4b800e60802149004144802801e5ac00240800359029acc80540801607000e3480600803d8505409c800e08037a301a5f08240062c5000843caf5800e4,
  0x574ec003c026f1c001ea47fc00060091b00001442dfa8000408000f1080015133ff31007808000bf01d520801a0a3f1c00540800b110027f482b80801625004ad480240801421000b2c80b201f12800a2087eb1500012c80120bda80003c080018508004cd0195490002cf18f4002211d9c000bc080fcb500012881500fcba801e47621200290056b4000400800259024b4080064e810c0066080065b4cb6488054080014b011640801208005cf23b8e48030080035503852c803002d9b400025358b8001802931800421818d40034085262d0002ac800608000df0800233047011002a0a65cc0072080319108b698808c2ec12002f40a8818003a08052eb023f04800205c80000540a0088004c0567c000200808bd90003808070080307900372080260801c45014194804608013df0027188012080018d00a26c802003c02c024023e0f401a4,
  0x2a6da0003a0810f0300021c802c0800d2b0d8b8480600281a4007208021d7018f70803c1721f800e20dde14003e08023ad0fcb38802a01c784002203c7e0002a2dba5400020801d8900c8a88016080074b0c447c801e082f731000120800808005c90042b0804c53c268003c080006b0460808264823728018801ef3800b408000592887c0860608027b900059c803a01d7c0001e34f3ec001208136070001e0803209c72cf000014800a08003ad117858802608003b30128ec800608000a71ab63080642af9780006080cabb00864c8026c20630003c0455980022080326f038514804208009eb4d09d0806e08020b1000f7480109218c4005608001b700fa7881240800a7b00da40821c081578700082880bc1bc1f000220801c8b01df04802601d500005a729b4401b00838eb700011c8180349c9c022c0825ea700051c804e08016cf000dc8800c024d200036,
  0x1dd7c00420800529011608800c0800ae5022ab0801c0809f230053b8803808130990006288004080122b004140802a0806e33000c6c801e08003f5113cd080441db6480016080026b17f6c4808001e63400287231bc0042210078003608000a70fc84c807a0dd018012a082a15500015c824e0800c5b0066b8803c0801aff003b20800408013bb00202880020800907062b3c810005d1ec02700801639001ddc828808007bb001e0c80c00800d8722ccec8030abb4fc00267ea748000c08007c30023e0801e1718cc002e08de88002a0800745005334803c0806443000294801e080cb05000f00800e8ce634001e179d98000a080041b03dd34800e3e06c80042347d14000608595b1000028803c08001b10b94b081ea08002ab080064900722502120805afd000e3882b0080a53b000fa880f608001a3046c2c80da080553d003da880100882d800380801a3f024f88804c08000e5056130800208001fd1768c48096,
  0xcdab70004c0800083049728800e08754570000ec80461cec30001e0808acd00204c80a80800067082c14807a020b3000b2298b6c0002080669701c8f8807e080040f0b5874803c1b47d400faa64a00045e1f6f0c03cc0a01cc005427917c005a041890000408044db02e2d88032527f84002eaa7018007202d87c00020858f0f0000a0800a08000a708003d708c60500480946bbb00000c804e08003fb0e6be08014080062f27f038801286e06c007c1727dc002a08000b503358880140ed8e0004c0800823a808b88012a3982400360651d8008a02e464003ccf40a4000c080329903209480240de90c004a080032959bd08803a119b44001808de69b0000548014248414005a0802287002d68803a082285b0002f4805a07ef30002a08004cf01ef0c808c08062a500192485080800175351714827608012b905f5688050672cb8001e,
  0x8011690157fc801e0804115025e40801c026a78000c08063d9000690809e3fe344000a0800161521a60801a0db91c001e083e515000070804602bddc001a08002f5035ed080362ac76c0082080067f08c70080ae12282c032a08034a5025e30827808011d1025c608040842ee0000652a6ac00440811e7300011c800608065b90028c080065d86e4001e08750070001b88070405a9800c05cf1a8001806967800c0085f98005008039010009388082081cfdb0000b4802a080006b0880b0807a080097101370c803c83383400780800b2d167194805e0800a9302a2e8803e6034340108083081100021480721eb708021c0802e9d00a0d083d8080266f06628081860802db303778c801c08000a301ffa4808437f23c0026058ef8002207bc6c0036080025f07342880a2039b3401100826f8700059c8064ba285c0012087348001208001c101f5b4801a,
  0x1595ac00203520ac003c0802353006dcc803a051eb80024218a600036112224002426709c0024080085d11e8e4806084d974005c76660c037805b0cc02980ad0da900000c80360816d530028208048080026b7e9a50803e0813847000764802e08254c9000c788084080191b04eb10803c0800bdd4d320880ea08108cd0001d48024080006baaa1a4800c26aaa400483492b400147a01bc004e087a61700007080125d7244000a080028d02dbb8803c1680000032080469d00f71c803c0800281017ee48052061c8001140800eb9001f38803c080059f06c720802c04e838000c0803acd0640d08012080028700f9d480e80800e9b00630c83d8080025909ea6c816e0877df1000030801a4195240046080003d09777080260800a970f3eec803c08001df008924800a0800679005238804a0800e87002ec480880815fe90008f480b608004632502388214080010f0800611012ea100020ad2cc0150,
  0x80115f01e894805a08021410121088006088c8df00006c803e07094000280800329124cb0802a0800bb904215c800818ce14001e0803833002d50804e04a42c0082080005908006a302c19100060802ce100234c8062983260003a08010870355d4801e08000b3015630800c806b0800440801c45069730800a080247f004bb48008088c78b0000348046025b6000200800137b26e2080b20802f45004b9c8060096b4f700000c80b0d85fcc0040364d34001a2aa0a80144080189b04c3a082ac080187d006e388024138dc0001c8378e8001240fe0c00f2bc83000016080052f1d9ff4803008006cd092574802403c84c00062c1360008c081cbdf0007d8800a73734c001a05c6c000840804f870067b8838a3ed0c40132033bc0002e08314a100012c801834f1dc00360803af302ad6880c227d4140058886f44002608009f5020678807801ca180022,
  0x984ec500000c80260800eb900e360801641f0f40024dd250c00020802bfd000e68801207e37400c00801af3003d848094080003d080035f216ead000201ab18001c29aae0001e08037c9002274801208001073312c080380903997000010812c07851800ea022654005208000df08001eb037501005025a6200070080002b2bed80800608076330184bc870a0dc96000289d79700012080e94b005724802404ed5c000e45bf480016088374003c18333c005c080dd8900128c808e081b6cb000090800e080033700dd6c8084080009d0bb15c80222d42a8001805bff8000c08000d34a5560804a080c3d30011848004723fcc00c208035bd021bc0804e080a81d000ab4801e08018df004718803405f1000014081157f0003c880460818be3000144802616d000000408026dd0023e8800808132f7001598803c0801c5502c1b087505e7e70005a3700e4008208007b507af88804e,
  0xbde1f800126121e400940804b31004e84800e08000714a31e0801211762c003a0822b47001338805c0802ce901e0b0805a0292e402680800a7b0436bc821c064bfc0084080539501200c800e080051b002db081ae0800a85002a5480440c967c00c4d4859c007208006470095a08042026874004a080042700c278801c08000e9a2e8b08044050648000408000fb0c810080260806fe30176ec804e074c78002480f1d0001802d4a0000608003970ecda480040804393000d4480fc080205100fec480fc080158300aefc80d264e97806b008015bb0021f88090033fe8003c080077304db00801621de3c0080081f0d500036480220803a7904c5308014b6a998004e080673f001e6480045d6e4c001808003cbc1b6248038080c30700614c8018a8d2dc00243964f4001008092d700bacc8030086398b000024801e091110000e03d7ec00240800949bb16fc8010,
  0x1ac8200062061ad40016026c10000e0803cbf0115648072080109100b6f080ba0c79371000004801008002cf1be46c805620cdd0005808053e900084083ec0800da3016d1880fc0821f53001490823e080010108005c900e94d02b4074f2c000a080026508002c5013c690008108fe800066fc0bc0018081a3090009448004026e5c006e290c18001c0800095cfb7f080300800d4f5d52b0802a12ed3c0020080476f006074804e03188000b8072b10010251e37c00fc8182d400080c577bd00000480820cae00001464aa68002408379090004308018080655f0003a081cca554a800de9e3334006e08020e3002c30805e080946900053480727a54d0003e08002b3829c9c808a0800107017000808a0de79c01566d0840000a08016f70030b480620807bef00237883b4221c000010357420001e3b09dc003c0817489000ef48012a869d80020,
  0x80035f0311f4803608000df0114c080240481f800540800e871413f080026bec9c00061e7e40002808000c70800301026071008c460ca800ee080077300be5c837208003d101a8388450080ffd90022c880e404dc70004426cd98000c0808483000d9080823550ec001e5b7b5000080803ab70008c080040c3c18000e08005d11924dc80062c9770000a0834cc000804af8400062e5b6000186444d000963d6b8c01c208008f5296980801c46543800140348a0005a0d73d4005a06a748000a7dab04002ca77d34007c0806c830016a4803c04a67c009608040b7032c70807a0a7e04005a023f7801ba80d45c02760925f802dc0800dab011cd0801201a04c0026080043f01298080845d30880012082a4c10007948016080007f12d1b8801a08036af00322c801606c5e8001e1820040036,
  0x800407037e28833a0d8ccc000e0253d80064081ddfb001920803008023290b6d00807817aed000020800eb7006a6c80ee08000c5a34490801808000b5080011b0378010024030e58005a11252400620abac00042080012508004a3017b85023a0859f6b0000f8801008001bb04d41880440805297026960801616cf7400da0290c000c402a2b8003242dc1c00040800ffb001614801e08005cb004230802c080d0c1006328804c08002f56857a0802a7cf7f400cc4477ec00620800a1f002ef0800608cafc700002c809a04d790009c01cab800b608040db001cfc81540811a3b001fa4832a080017b00e3d080080800283296c0082b8080025109de5080126d0ec4001e0835c530002b0801e05ffbc008e080cedd000408807808076030094c880300933e19000018801e0949d7f00000c80320a960c300000880160f5f0400300296c40032358a7800820800d3d00c39c800808005a700c364801c,
  0x925e1300001880141782d0011e71cafc00240800577002e5c8044109f1c000a0856a1f00003080ce28a7f40204233a140042080095501439880a2289e1c01f2080059f0a50a08064234fd8002a09378c00620800b89027ec08004080254f003168802c078ca0006a390744007408002571b0cc4801608035e70006d8800c7aaba0000608003d7443f7c803c056874005a62932801b80bc8b801900a0848004e6d901400ea08005e700ad88804812b958001e3b01fc003808097cd00454c8018120f74002e019e6000c207fb8c00180805cdd00c61480a6080015b01ce60803c08024cd0167e880120809ba10006848386453158002808006070360188050083c0950004e880240808333005780802a081405300067480121824280018083fb7b0000388006088975f0000dc80180279c40064080065300408c80180801d39005ae48176,
  0x507498002c173380005208004ff06bdb4803c08026f500074480780245f4002608104290004488066081b97d0001f4803c08c3fad00008c800a08002d704bc30803e0802f0b00c0f4802488201c000608101ff001f008018080657d001e10801e0808c1d0001dc80820800fad000f3080d20442ec00b00803ad500988c8064089dfc004a08027c1012490822072771003a40829b390002c8800a080bb09000f24804a03730000229f312c003c08013eb00258c8038475a14002808478cf00009c800c053304003c0800dab003b4c80260a1998003602b8d4000c1f3dcc03302881c4002814bb6c00687a320c005e231b88000c02cb5000020ed94c001e0200b000788fe72000e20ca644002a080094907726880902fb5a800084be248003a0800151080017b0814d50072080004905ac0080803f71000028430050003c,
  0x8000ef1ae014801808001c109150c8056080010f093850800c09e3380012080161b00d69c80c60797f8000c08018a7001130803a084049b00032480a405c4ac00e208000c508001a5027db100a208000fb01fd4c85d20801253085ef88058080061f0800745002ef9006050e84800504d3d080030c13148000c08005b316bf8080400802ea3000c0080020808bbb00071c802a03bde8002e08291400180308ac0026258eb0003c0800dc9093ff8801c080002b066de0818808002e7315470800a08263ad0003fc803e0807b8b00068080340e88d8000808001b701b638803002da7800cc01ac30005802aae00024858a380018080228700073880620804b07004f4c80ac01eef4001401acb4000609b90800240813c690006d08076080483100ac7483140aa26c014e083a3a300006083c608294890003fc80c03d9ca40038080f87b003bd4803c03b3d400480293740022,
  0x801cb70c3b30800c116858008208070a5000f9c801e0a1b680006080012504dbd4806808013690e4bbc803a08038330004c8800c0808fb3006750804e0800e0901ec9c8066041fe8005404734000f0041d60025e0800443008514839608000fb0222a8804808acd8006e082bed3000914801e0803ba500a45080040808ad10038e8809202ed84006a080021d0bb17080300800455059f7080fcd5cca80008080af7f00059880365e984c0006084a13d0002f0806608023c9004e34800a099750007808005db0d3c20805a0802a6503ad04801455d78c0028080011b027aec807a08002c5012c808042094708900003480660e2db0000a02fea4008c0800b2d0d5d7c80469cf3d800bc0804799001d008216080091d00f2b4818c0826033000cdc81eaa02768002a01f3ec001e0802f81001e788020086a4ab0000b8802a080011b09733c800a02e0b0002408004e1090fd880140801b5914e9c0800a,
  0x6b776400581bd02c004e08006fd004ce080841b16c801fa0969bc04c808007db01012c800a08017b30804c0805007466000645f968800ec0818517000f80801e4525e400d60636d80038b9a6f8000a08011a51ce5dc800e5136e8001e0802905004d548034425a24004214a4b0003e1d9ef4002a4b9e00000408020e700109880b042e6d8006a92601c001801fcec001a08265550000a08012080302301ba3c80107e90cc00180624b4002a435468001e08000c101c764802a472b1800080802eb10145788142080018d3164ac81220de91002bc498768008437ba50001a08018d701c5d4809008292550000c481daa815c800520c1d7c0018080055703b4e4802408130c10001a48098021bd401c81482a4001608012bf0947a08026979484008409eab01000014805e214ef00080,
  0x8b98f80042813bec00060807f5b0005c8804e08009a95f61ac800a080017b9da20880660800293005b2c800e08194c30001708010100002925611080680800e2f005e0080421a6b34003608304ab000250801204d62c001604a1c00090d5d320003e08020ff0132048052048480009807ba90001e34db9c003046e6c40042277850002408011270e9878802e0e813400aa0ac648006663043c00b208016450082c8800e5e9eac0078081d4490005248042048c8800c008003c7012ff885ee080299b0006a48004be065c0078510024007e080003b74ec08801e0800a9702261480320805e75014f788052080006b080013d0d5a750006b9161800d80800025080029316579901525252d400481940b40022080b11f0014d0801e083634d00039c807e0803aa9020718804a05ddfc000602c048001003c61800442bdc30003c080076d002e288006,
  0x800a570ae97880e4080570101e120802408000e50800191148129002a0806c05020c4c8002049e40002a0c8816b0000048040718434006e8a66b0007208005b301576c800c29434400060800f670205a880180813c5d0007b8802e385194003e044f80003408004b123e098800e0a444402260808a4f000810826c1f9d38025008000a708000ef1621c9000e0e0b1c00584b057c002608022e1000e60803c081c93d00011880340802ea506cb40800803f2f0001808032b3003800802e81c39c000208a5e0006a080b93b000984800e08004ff015850803008024cd001310800c09db0e700000880ee05fd0c00a8080096b016dc4803e0714d0002a08eb2c000a6c24a8005a0803f670018b4812834f2bc00f412b91c036c02cd9c0324161184005aa6ef48000608878230000248036325530005cd2e468002e0800c310687cc80500b183c0012,
  0x4dee80034507c60008c12ae58005208001193231fc8012223f80002c174c9800540800f31038780808e1e0c6c0278080062f045d248012080279d000cd080040800a991d0d4880a40800c2f004000801e082119300010c80100d5f540080084160f00014c80ba0d9730004205092c0162a3f3e803e208097d301067480060824b8000c09f600002a03ff3c001e2bdb5000083bbbe0003c0801eef07ed88821608077ef00087481da080009d08000bf01c359007808028df0006088034080004326e350802c080135d001508802408018e5064e1080ac08026c901462880120857dc0002080217303613080285daec000260801a030048bc802a02506000340800e21294948801e080018547f1cc8038ca8cbc003605786000a008003d719d3a0804e08003d1006864806c01c0d401942b732400e20809b6f00d98083180f99f002f408001c1022e788060,
  0x800cbb02359880fc03b3d0003e06b4ac00b2080055100861080840801b3b001188801408009230185c0806c05b888002a080030103d79c800a080326b025c8080a804353004d6081e5cb000b9c800408b4667000024807e0805189009480813803edf0015802fd20002408061ff0010b880224a208c001a0800f0b0744a0804e2450d4002445b8540010080042d011b5c808a080299b004bd8809203f2cc008808bf32100003c80300800089080030504902d00020800c5b1dad30801c08053ef007d58800e0257b400de080025f00e7a08060082758f0000a0810c0809271003ac88542086771100016c806402304c016e3d6260000c5c4fd8005c0801105007370801c280128001408381770002908012080132d08a0ac806605dc400006080035b01ed1c805208003d1014190808a081fed10005ac800608206270004508080081cf2b000610806a080b7f5000c24802c0d72c400522b9c20002c,
  0x803481001654827c545d64026408023bf013a9c80120801c8d14d0d0808e08009c70048e48036ac92d8004a080ca9d008314802223fd9000625c182c0078093bb7100001480e805ce1400c69e0e80001e080079f00a80c8002302a4000520806b5900093c800e08025e108fd808006080f91d00220c80d8025d14003adbc150004208214cf00078c8030080093501e5348006080008b0eaae080240806c350023e8804408002e310a05080b40804a0f0276f8815402b680000c081b00b00067880f00801b4702da0880541268a0004a09fc1400420800a93246518804008013ed00eb98808a08125cb004164803e195b9805100801a11000da8806a2157240078085d86b0000fc801208005110c0690805a9ae3e4002608c7811000050803408133cd0031c880080803dc100c9b8800a080048179c7dc803e14f968000c034b500112aaf5ec003804ffdc001e08102bf002ec0807c,
  0x7cdec009a086f96100009080ce081b6a300011c80365675780042083834007e05ec1800d6080a5a700683480eab8e978003e308d740030213d04004236ced800040800bdd09f8a0807e026ae400560806f6100c3288156b50da40016156ea0000e080224b020c0c805408029a701402c804e080035f005780801e080058f008b24800a08018c1016530803c0d81080192acfb2401dc080a11b00ea04837058aa2400f201d0d800580800f7f093168801a08000b5038d64800a64836000240ae67800120800607119d0c80540800eef09e5ec801417c284000a08048550009f081b0080028100eeb0802604271c004c0800bcb11007c8038074a1c00940d3efc006c0800049074874800212d778006a08003fd63438c80fc08009f70067d480080800493007b4c801608014590d9cb080508a47b00048025ea0005a19426c012c,
  0x184608000e374194003007204c005e023f10003cb900b800602450b800a8080010f068fb880b698ea2c0220080191b00105c8042041c58003608003df00422480f00803cf700b2ec83080e333c001808001af12ef9c80584744d4003201d558001008004cd00a9f8802c0241a0000c5c8918001e08015c500479c8036092120001e0ab10c002a0802627016fd080460d050c00120800067080007126c8e1001808021af003510806e161704055c0801d99001e8480120800115824f58803e4496a4003c26377c00540801acf00b114803c08ab0c0006080094f8d05488046097f6bd00002480300802065000ef480486df53c00a8041e8c004e080160900447080fc2994a8001a11710c00849c9dfc0034093a5c00b408011fb407c64803c0813e0100024c807e0802d8906082880f2080fc01004b64800c02390c00fc,
  0x80006134a5d082440808c1d004308837a08033a3006af481cc08018a7004d94803e08002dd01240080100879a5f000060803c93dae80036080037100b0348192055b48004a0800fb508881c80a63730f800440e5c7000120800a3d01a02c803005ec4c0006080552700ef2080100800029080011b0954c1001407f1980058080374f00166880200803e23013c1880460801091005d8480aa0b5b58001c0c4e90003c0815a99000138806e0ab724005e080345502bf808006080008308003a90a7755001a080038b0205c0806c031a4801e621d11405d68dc5f0005a02e13c007e78a7c000460e259c002a08002cf080085d0079e10012aae2240002080148d0283488028080010708001670117d900020800bcb001afc801601dd78006001bbe8003204c5f400b808b17cd000084808c0800dcd0462c4804c19bf54002c080018501619c804c10000a314de94800c0800bb70093cc802a01ec480018,
  0x80011900ffa88102066eac026a08002f9013ec0817618f0d4001e08a944b0000988030080e585000548805a067eec013e0800de500b518801ecd7c740004080184300bb148060080240b001dc4804408000df0800175033665001008000bf4c887c801e080040f0044a0803661f194000c08140110001a480620800fbb1676488010080008301c1b8801201e6b400840c98940006ce0b80001e080009505c09480862cdad800a80801ce105258885820800c83198e74801609f71cd000018801a08001a3210d7c805e0819b910009a880381a7728001608002ab01b90c8096026d00002a08007eb0a722c80240800dc750b194801e08000b3996858804a0817053002654800a77e080000608087a10003848050080309101309c800c08008e10295ac801c041ab400de0801b83000af8800808347810003e880b4080d04b0005f0801c08006df096738812e0693ac000a10d2680068102bc800120800a211c1c848012,
  0xcca0800140803b7b0085d0800c08836ab0000e880540803b2301d1708046665d24000208002ab0172a0800402d6d8003804cce8002a35b71400580800053080006b4abb55001401e4c40054036c14003c080334700b624801014823c0008024fbc0040080a82b0041f480aa0ad8fad000008802e0b4dec000608006070059d0805406bbc800720800a67003b64803e0800347008ff882e204744c010c0f998400720cbec8003c4bf5d00008099dcbd00002080167ba3740036080088311f47881c4c7934001e008475f7000280802208001cf01008c800608000950800101055411015223b96c01c6080563f001200802023ad400076080134f00dc44805c08000430980d48046081dd59000150803c080006102fe98801a082e5fb000b2c802a080fd0f000110801c0802581092dd8802a01ed14001a0802479002290800a0de39c005a0808fb70001c880c85fd39801f0,
  0x80159703d824802c0802033034a84803a0809d2d001188805c01f5700096cb261c00cc0e48bc00100801069007a3480182ba2bc0060388b540012080100f006ee8808c76bf40004808efee7000010805401d6a800882ac108001e0801efd051aec8044080125301234c803a08009a90120c0823c080044f0047d881de820d34003604fb60003614361c001e080050b18cd688024030810004408146290000e880e80817143000828839e08005ab177f14803c0800649c89aec800c077d34000c08400750004b4803a08028bb01da00805c5882f80004048840000c080152910f158805a0804f070003fc8050080281f00071c805e081183d002448801e1f6adc006e080028d042a00801807faf0002208025bd00069c8024080007108000ad0cac15002a0802b1300b310812201a1940046082aae50001e082dc08003cb0e8938865008203330003288010080f7eb000888809610fa4c0012,
  0x60ec40030515694001208037d5005a1880320800c7704a1bc802a01fdb0002808022390bdba0800c081040b002a1880021bd6240046a1797800e00b71e3100000881908fbf080194bf6a7003b808000c10e868080da07f3f40078097f1c00b20800709155fb8802c090f3d5000020804c080030508e5a88012080b6db0079bc802001b404001884224c009008002cf061b0480160800287005b688008080080f3ea2c880040833bdb0006f0802a0ff114001409df3c000a080020b00d50080140801a7d00c028815c0516a0006008212e9001420800a080cb090001448078080d5310020f4802a05fb6800480f424800200374c80004084270002a0d1e5c000e0800425042d408058027b10003008003553e8d7081f2b0448c01d608348250007a080ba64f72401867f696000464bf3b4002c0844bed00023c800401e78c0030,
  0x80045d00df9880140802807000dc0811864875000500802d1d01d6508832069aa4004808013270156e4804a5f18c8004e79b8e400461824c0000c902e08002408000ef08005cf0153610002086dfe5000184803c0801c33007f3c80484393b4004e06cba8000c08000a70800185182621004e0800c4101327480280805db9008664805a08021b5078300800808c2b6d00005080180234400060080501d003200800a08000b301edd480020800b3f85698880420800d7902dc8c8016080014b08003730161e9006616bf6c00386e0f0c002408009d90164d4803a0800be91c56c080080847909000230802a36a4bc0066080283d001390820808001c908007f700ba0101645fe6280234cfc550031ed7c4440012c01f70008209009c00480223ec000c0802ab90148ec80120800a612e0ce080422051dc00ae080041b00864080200800977592880805409bfa8005e08026290109ec806e080681101cc40800a,
  0x8c626300003880d2b0c284000c49f5ac001c0217a400140800a97024424800614fde0001211a19400660259300024080020b0be8e8807808326830002a8800a08000ef65d81c807a08015370011b08082375fcc005014cccc001e353050000a088ec210000248012037fc800260800557506564802a081d8a5001018803c08008ef1f9dc08076080298f01e714801428ea0c002a3338a800581d2ea8003217656401180397d403560801cf9002458804c01a85002f00dbbf0008a04f2c4008208015cd262d88801a9612ec003008005d10075ac800a08002d70800557006a51005644d314002e0834d3b0002288026080247f004d0c8046222f30009e080006b080025f0f7f1d00848b32d4006a0ac068003e2a439c0076080015d00c0908006267ad400067c5948002c67b520007604323c00328b78900094,
  0x307254003c080019108001fd02b95d004835532c0012091d125000048804a5cfb4c0066083563900009880dc8ec23000964ca2a401045e69ac0006168af0000a15345c002a08a209d000048802a08591a1000084801a08006bb0dd1808142080258d002d848548111b6c014e08001c109bbb0801a080bd0d0009bc80a60800c0700465080120800101128b5c8050151bc4006a080ddf50002e8803808001af624c3880300801f51000b38800c046eb0005a05dd0400ac10587c00601258d4004222bd80001416f2b800060802285001b448036024920001e0806ebf006e848012081a93f00218080880802f2905a1b080062549f4002401df4c02a808150b9000bcc80d27fd938000a0800b6f0a83cc80485a2c1c0048081d4050008f480780800b990bd0fc811408004cf0a8c3c84da0800337005e688012d9f6d4003ed6f6d8001e01d0fc0042,
  0x800277039180808008027af00c5808054080022310b3988004024f3000142819680010071538001a0829b4b000424800c08027b30572448198080006547f66c801e080c313000230802a3fe39c002808e0df7000024806041e1ac001404523c0010081772b00042c8026c335a8019608231a30002f480ae0800e09001410803808008150081a083f6083887f0001ac801e085a1ab00003880583b788800187da37800261f6f04005a08055670050a88454cb56b0002a0856b0f0002ac800c0800e17036fcc8012080204d1738e080200538600046085713700009c805462d12c0002af0d980136080006108003ad03b9350084080004f102234803e08000831d78c8805a080857b0008ec80180216140028080061715d38c80920807a65002de0818011f86001c20800755002ffc824008002bd00de5c80423578980040080046308e90880083135e80058080130d00f168800c0309000006,
  0x80011500f474803608007bb042b888038098468003c0802acd0433008052080b8eb000594800674c310004a07bf440042082f35d00005880600242a8002408053ef01c25080527792ec000606e58000a412f6e8001c04ce00004a119c3c025ed1b690065808018b3003000806844d230001608011a534731c804e08321490000a8801e08008dd23766c800e04a870001008000d3020730800c08079a3000528800e084ebd100003480720800f67001cb8804608006530025a480060801db70084c0801e093f15d00000c8044237d5400340844cb10000e48054080208900876c8014059c14002208009890036008032082eca9000a4c800c08100490004cc802208059170015c080240800d3d002988860c078f600336159f24005a0800b9b151140801828d670001a080033d080036d017e7d000608072ef000910801c080125f159a98801a01bfa400240208b400760c5cd00018,
  0x80cac30033608056026cbc0016084bb1b000258802cc7f3f000960802bbd00e7dc80460832b9300076881020f52a4000c6b4864001408beec00a6080004908004d503ff49000808091670032d8807214b354003a126240000c197fb800620800a2107e91481c030a89c01440805035005034823a080711500ee088006629c64001e07bba000b00802da100914080040801087000f48801a799cdc002e50f89800cc100000d79e750c43231a454001808017e10208d48038b236f4000608cd80000404d3e8000209e51fb000014803010b664001803254c000c08003fb16f034804eca6190026e080069d046b9c822a08013eb001000800c21d1f8006c080183502723080220481bc001a04da98025c2b49a0000c0f3dc8001457c3e0000a23c9ac0030080033d01aa6c804208194570015a8802008062dd000668800a,
  0x8001eb00fce0800a097aac0272080156b0058d880f6049c7c006c080d1590019e4801c01cfd4003035b92c000c08013bb0866dc80122655f0000e084606f000034804636c5e8002408002e7050520800608010b1347dfc801e080551b000f48809208008ad081f7480460801e25004038803e080838f0009d4800608001d30995e080c008422ad0000a082e608001d308002cf0118750222083a0fd00039082fc0800fb302024880c408019a9010fb0800208000d30bd2cc80be066b70005003e210000a172d340072155bc8002c0816c990004a080ae08001cf00f28480100802b4b02301c80200800dab03eb0c8028080006702727c8032c30eb00004080019103da58801e08994c00440805d4100740c80b208001fd3b9e80804a0460fc00120802ce301bec883d20804b770063c4800a2f2290001e080019900b61c801233cab00084271cf8000e1e8c2c005448f784001e0316d80004,
  0xa02f0400160b7ed0005a0c26640098080050b005bc4803008000f1d738f4801cca53cc0042058470004e080a3c700087c80781b3f6c000808040250017fc80281a4fb40020081eac900151c802a08006fb08a470805a0800b650b37bc804e0800e5d2fcc00803408569b70000d880180800cc73ffe28806608002a50ecd24810e08000670313808176145b5c01260800599bf34f8819008009ad005fb8834a5a1694009a08016750a812080240800fd100106880440613700064080067900391880480800fad128ce88002080122b02dfac801002fe8c004a8f48800012080001708001f709fca5403c08044bf00053c802a89b4b0003005d110000a082746d0000b480200800f4f0018ac803409c407700000c80ea019fe000180324f001c4081a5a50000f8801e7d5e14002401b79c00280803fcd00bd2480020f15500226080471700966c806231100001a244646c000e,
  0x2cab80012081b79f001684801c08186d900012c816a6b0398005a802d3c00e40a0d84005808314e90000fc803c080041b04c9bc807e08378ad00040880366065ac001e08371d7000480802a0800133bdf894800c0264b4005c082354f0000f48024086d127000154801c080016f0c6ce4800e14614000fa0b9664063808016eb00acac8076310e300014080085111ea98803a08003b30196a4804a1b7fc000720c11c47000004808808000673d1034809c08034af0006cc80ea6f4440006008008e106798080020d2764000608007eb01a4b08022899afc00480800281080045500e70d0008320714004e125890007001ccb000380804c7f0175a080340800f7f05c058800204ab04001e0801741005eb8808e08066290009e4801847d6840078080c0110003e480900731640056080163d00ed508556080043f0219fc80060800035046758803c01cd4000020823c590009ac8060,
  0x1306d80064080002f080006dce37610002054ae400180805d67008abc80724a3a98002a080006b08000830c398d0010080f82d00012c806c0803b030018b4802c0803b39001c1c82682474dc0156080006d05f2f8801208020ff001f14803cbe524c00560813865000fe0801c0800c730fb3b8801a0829099000bec8160bda86c00444ddc640036080817d0022c081f00800ad90083a081b8099be8f00001080340800ed102f418803c08052e50004b0802c0801bef01f768801c0801949002700802408003010b4fa880202517c800580a5d38008408032a700c6c080626ad444000a08016c30211f88020083bc990000c880180843cc700017880c43c40b0003c02a198008c60cf2000540311d8008a08691cf0001948150081c669000304803407af1c0126080005908000d3a4aed101d46a8c78019a080280300400c801203c910006402e33800e001abe800f60829e330000dc80346c6d5c003e,
  0x2e6bc00720801e17000d68801e080cc8b0095f480121afe3800388d6e380018080101f169c588060145a0800100800b290121688144239be0001e08011a700540c803208001cd01184080540806b050165e880121e9844000a13146000aa076e9400300800a9f0319dc802408120b3003cec8006080384100c7d8801612866400d421f20c0082080239501350085040806ca900bb68806e17fdbc00180800713213a1c800621eb6001140800ae5164eb8800479137000360824bf50010bc80500ecfd400121bf580005202ab04005c08001cd1df014802e0801051002c88807208083e900edcc8090048b6400d408000890f2ecc804e03a180028c0800871008a4880cc080332b00945081d008698090000b0813802a4400186044c140070042294000231c070014a080064d00b45c80280807d4500144c805403d134000c080043f1ba0448002,
  0x8002cf00f294801408077c500161c801c08c664000e2af8a800340800805009b108044241ef8003a08038570355d4803618b9e80038415f28007014f8f8000240cbd4014e08004250ba3788540beeac800080807b190173188022192f9c0042369a20005a0800bb905e59c803e3722f0006008402970000d080069d461400780800223390494800616ef6800640800df3084c6080500c7100000c076898002409baf9f000020807802a5b00054d6848800280820f6b0006a8800c0309600074023c080066037e8c0076080001f080045d1af401000e2512f40010080035b00549c802a022ad000020800f0d0066ec801e02b0d0000a0a84d400ec0803437008c3c80ca080013303c1b085f008072f5003eb0800a08013d50019d480620c17c8004e08ed9c002a037078000408003b312ae00804e041d6c015c,
  0x8024d7010b1880aa1f73fc01620804d4100097081b00831b6b00019080ea0800e1d05da5480120c92d80312080229f02674481bc038624002808571c0060080169f012eac801e021b70003c15c6480006080771d0086ac800608003fb016800800e0b824c0058134f94002a9d7ca0008608ad6950000c4800a0800043080011b043141002a098db40054becc8c00540d33440020069c94000a0212280084bc1fc000022c6bac020208002c5080041900a369009001ff0800c6080055d258834803608007730a52a0804408011450eeee8801008007bb00acc8807a080028d00ba7c800a0806d27000870807808276bf000f0080541e95e8026a080022d0c1614816a27f490008885dd60003e0ba08af000004802408000950642748022088ff800260800313066ecc8054258e84008817091c0014080258106683c80c00804f4900274481f00a7e74000c,
  0x8040430007f481c8081391900011c820208010f111bfe0800c04fd5800e6081689d000104800c13c6cc003a0cfb70000801b520000408002a10372d8803812645800b408018d9065d40804808063670075d0800a08041f9001a7c80da115ad800885bb25800720803c710173dc80420801f0d077850801478cfb8000643ed4c001c12b9f40024080694f003bf4804e5533200012080d427002454831e080df37000240845c08001c101d29880a8110a18004408002e7481cf0800c03b438002e080022dd4109c803c081414100291c802c080006792ed4480060800a618aa2208006080bf4d000614807220d590003601c954000c086604700004c803c0ea0f400a0080010d163c5c808c080570500061c806008139bd00017c8046080800b0002d0802608c1dd7000044802a21fc5000460802f4b00387c8014080170f02065c800c2e8d3400420800223080035f00a9a10004080f781001b488138,
  0x800281007b6080c008002ab08c82080261380640024080172700112c80100800425003714800232ee880006080b1730001fc8006042190001008004ff007350800e08001af1e3b3c80180800e6b005aac807013142400200d24fc0030080096b8701cc8022080103f00ebe0803202d784001e0864f1500010080045ac708005c0800469003ac0823408002e7017c68800408036f700d410806e080015d08003f10111a500accbd84c070a0800185015a28806a4f2e040002090bf4300005080041357f8000e02576c005e08013370037b0803c080024b0600a880389a11e8001e38a74c000a5fb668001e0805ba30026c4802a5070a800180f2b38003c4bf420001208011d7078d1480424ba3c8001a080009701feac803608115ff0003f880244f415000242cfe48001e9a40d400d60800059080008903876100da080207d002d2c80fa08700a9000048824e0801e01000b0c8114,
  0x80d0cd00012c800c0804b310003cc803c08346870000548014076694005a05d7c0001608b979500009c800801dbac001e0800cc7013958800c2dadf00022079d1c00060800b990112e0808a080161301209c80bc08000bf020d1486e2080097100a6b08050081427500275080480804f87032f60801008001eb049d40804401f7f8000602f89401de022f5000060819067000264802a61afd0000208f29f300001c80060800269cfbc808070043da000120800c0b01779c8038080de6d002efc80420818049000938800a8d1a9400c816a4f4002a080029556873080780fe3e0001008ad80006618000050800101b5c2b50018081a3f30000cc80aa7f58b0000a0801dd7001ddc807e5d4260000c37e1380030121a88015244854c053208010250242a0800c0800653035e088054080204702b920822e080016f0256bc800c01d43c002c01f6fc00c4bffb5c0036,
  0x8005fb0985d4804208009a3007770807a1ee0ec002a0823a9d00053880d80807c4900329880a608019c7037b8480ea08014d5056c288038080534b000ad880064dc204001648699000aac7f634023808009057d832c802a16126801320800dbd4de83c8002080010d040330804e441d54001002747400da0800cb346ae008030083b3c5000320807c080d709001ed882840800b3f001b20804c0805123008bf8806008001a308001e70e143900cc047370001214892c0026080098908e940801e080050301d27c802808d50400c608000bf0d56788042080e6d50048b4802c0802da102144c80067b88c0009c08007ed01c8b880dc08089db010770801808002c5271da08062152bfc001c0800337a042a4803e0800c0b00b318806c0807a7d00023082282e208000ba0800a31001c3c800a0802239002a78803c08021c100228080c8080006b080013768fa51021402311800b4080083f15a4a083aa150e240006080448f000b00806a,
  0xc850c00a640365001d64b375400c421f774002c5665340022081843f000180800c025f6800080dd34800100800167167e6880b6080066516acec8016080007f086ee08006053634005c10a20c00766e6d90009008000e9024750802408028bb010ed8808408000d3051180804a01af740060093a940490c92a5400200802861000fdc8076080076d04c920800e0806c5900752c80244f745c002a86dc380012080aa6b000c34801808025b1002bdc801c7e246c00900801de1000f0c800602265000540800d210f6eb8804208032f306b79c8014080438d00256c803cd93064009404461c0174080014b00adac80020b68d0004e0f5ec40030ce170c0028253b9c000c079f2c01c2110058000c070ef001e82722c000e40801d7d00299883120bda3c00180228dc007008001916befa48048,
  0x49be700098b0744000160800f0b2387ac80240801d4100c7ec80360800a810248a080f802537005c80802c09024d2080200845e5d0000e0804202eb44000a080a457004128802608011390f454480340809043001644805a081a8ff0001e08008083d4450000d08004060a0800380f3aa800720804c3300a39c82c20810b550005d0802a393834000e08000ad388840800408004e11b6e8880180800d7900451881d408001670b1c60805c109e2800ac0800e2728be70801a08ffb4700001480b80d9674008a1f0ed8009c0802a5f01a1608006080b4e300807c801408285d300074c80400740ac00180f8d0c002a5f79d8002608000ef33193c8016524010008c081bd930013b880900f04a8003c0801115034b8080103baea0030219ce6401cc080009d1a535c807208209ff00072080740800a61003308804e080babf000754803a0801bd10164b8803202939c0054032b6c0120,
  0x801849040a7c80e6099fa95000020802e09f12c04e208052c30326008022284b5c0002080169723517880720801dd7008dbc80cc0804121050cb4800a02a6d80012080025f0591b480140800469011d8c800a080074b5309588002080045500e2fc813208011c330d7608036061f0400ac08029c3014784813465a094016e08004810777c88028073728005a8ee78c007a08010790f33e08034086fef3000138804e05a744003c0817f210004ec80c008005d1003c248422341f2000300812f49000440805e080115f0571ec808c17fcec00a00800cbb0020348002080002b080006123a1a90042056c5c003c08006fb006bbc807208016db08933880d6027fe4000608009e30f24f080e4096eb800240801795117f00801e08003d14f4a3c803e4202480028083e51300007880720800f7f5bcecc80da0819e770005e080840538480130160b180014ca22f00018ad42e0002a0806341001574802e,
  0x8203db000288804208017410077c48002085da2d0000d0805808002e300582080080800199080038f01657100c408429a90001f880620298040010bd72b4003c5dfd74005ad22868001a080016104339c82101baf7c018608107a1000878806a0ff27c003608151ed0000d8800607fe9c0032080116f046d0880be08101270055bc81220801051024c38808e16bc3c03d407169c003408005770af7dc8024028554004a3c1820001e08649f300023c801c03c7bc0014080247d1128bc8040bf9634003008045770007148008080080f0038a48016d003c8000c70fd70006c08000e345b2c8801eccd76400322e4d28001c0800b895aa320800208033a300145c8070080107b000d8c80e0868a2c02d6080146b00e11080642ef368003204fb94008808001c9019b548048437e7400060f88c8004801f7e80002b4eb9c00d812cacc0004,
  0x8225d700048080060805e0700696c801a0800065080063d029a410072082b12f00010c802806768c008ac330d800203d29680178080016f0443b880eaaffc1400b40806d3f0002dc8122031b080046080792500d89c80e008247f9000e8480463519f0048e08002590ba844801e08016a9052988801020000056045788012081ae31000954802c0800b8d00a1e4800a29d4c800e408000a3048120802008062210003e0801207df3c001e0801675019f00802a05fbfc0088039b1c000604e8700044080058f03bc48801208020e7001c84830c01d3440034063fcc0012080247f005dc0801808ade070000908006080cd3f00099c805c4232ec008e0801997000930804a01e9440018080acd90020ec80300804dfb0272cc8028080298f007fbc805c11a694000608081b30002c8804009bccd9000018803e26a0f4024c0809215004a5482741644b40032080026b03482880220800611428064801e,
  0x8008330a03c880fc0809199000390821808026c307b98082aa0292a40138080297500135c8014080647500074c8018279e9c00340805f5d0015cc803e0b5280001c080025f00acf8802c0806c910039b0807c080098501465880ce0800d21006e248010081c34300029480120802231125568802a08005090b02d48020083992300004480060802ea303a858807c3d278000b609ce76700001c8006087c171000028805e0ec094011c0800fef02d29c8138c04f0400f00880a9500006485ca0dd69000160a122c001a086a73b0000508072c57d0400224512480020080483d001298800c08013670054508012080157f04cf7c8004080b40b0002648042080f5510001e0808a08026810175bc801e2bb030000c08000e5015f188018c589080024219e40000c4fe8880020088c68f00012880404a5bd8001a080156b07c91c80040800175080061f00d4ad000c031bb400121647f00006080031d0ce79c8072,
  0x800097034c88805408001fd025b408004080555b004e188018b5072800020badc6f000004802208003d13321c0802a52f8b40036080290300090080fe061c5400462906b8011008000e90212c882f808005118b21f880c80815a430000c8800c080051b019f4080480cd03002a6080032962d29c801e082d1c9000098804c08041350051f08056080485b002b94812007166c007e0c08a800460800283092e5c80540800097080049d06f8ad001e08039af014d18803c08003ad004140805a080040900e43c8032b736e800340805c4d007d40801e2454fc00241f76c4003608085db001470806c1947a8002008002ef012d28804c0800d3d001860808604125401d40808fd50045dc801e086ca5b0001d0800c080021d49e4e880580804e8500031880060800ddb0046ec80240801807000c9c801802748c0048080164f061a94806c08083290167f4802a0816949001d888014059600004608067450003848044080b79100014c8022,
  0x80023b00b7f8800a08002b317214c801808b33b300008480063f06a8006808016390b6c48807803a1c802940300b000307918f0000431381800540814d55002820803e080120d0044d4806408007730b2b24805a080029508002e7008ef900320800d1f06a52c801c0809f3b00f4a48042080181d0026b880420815a570000b480c80800aed22bba4800a0ce9a000ae08001fd0800265010e55002c082409d0005bc80520801de1001f688080381de8000a080154909474c80d82fc964014658e05802028d3b04000e1dc9a8000c02828000701003e0003e0800b7b5b8dc480060800b8d003cc880a80800655272f9883ac7136100024054af8003801ce580012ba1fdc00460800eb105f9588018080026b0124c880c60f353401fe56211000c808001e71502c0801e28f564003008b1f29000034801808121a5000d3c805808079070007bc81348c2b8c0286045ed00074,
  0x804be5006248802208008ad0aac7c800ebdb338005a6911cc00420800653bad69080ea0435f4008e080071f002b20803c02320800480800abd550f98806213c96401f2076330007008007db01b3f0804808000a708005a7046e0100d401cf2801660801df500149480120800cb5289e48804a08050ef0062b480a834778c00c40c8934021e080006708000bf7970c1013e0808c6f00614c800403204c00600800025080042710b93d002408054fd0098c480900832acb00036c809c0c7a0400c601d4900020080044f0a85908006080003d080018d32549d009a082417300021080060803623011b5c804484acfc000a28234800ce26e18c00363ebbe00010028e0000088aeb10000c0317d801020802e5b00577c8034080296f01b21c808a309a6800ec6a1680017e080179f000ec480480800b9301a01c809808008a544638c80180802c5900c62c80483938d401ce0800dc90389a88240,
  0x75060003e08b2387000014801808c436700001c805a5c8e80000a080233300234c801e080c707004950802401c7280266032dbc02ec0a03ec000c628e840036080146b28dc4080360e02ec021e0803ec5006788807c028260002a08059d100030c807a01b3f800060813633000b1480a0080320902198480920800119016ec88036080181d006e54801e080d2650029c0801655f6a400320800277035cf0806c08032170005d880040437d0009208246430001fc802454b3cc000a6b95b000c202ca8c0052ca4298004801dfb800920800191021efc8124080c6cb002364817a080bdb3000198800e0800b57006b2c804c084f4630000e481680808af100179480fc0803cdf001a7c80502731fc03880800dc97cc80c801e01a1f000561cf19c003c0605540072080521b0004a880be08048e501aa3c801e0803c530007b0800816948000340206580038,
  0x3a609400540801b05000fec8124263a54013808013270011f4808c30ab7c00640450e400241b8724001a261988007808012c1028bf88076080024b080036d006f0d0140080698301e2cc80100800757037cec804841a1a40036cfcae00032034bf401140812be900017c808e047da801fa123d3400de08e6a0b0000288028045df80050042928002208a4ec00320d8610003a08024dd0075cc80140801ca50e056c8030080c7570002e48040080092b0af5fc80420801f01012ed0801e080f8e7002db481580802209086fcc802e08082b10006188072080969d0051fc81760800151010648803c6b7320029a08368630003448040080413f006a8c802a0840469000438803605abac001e0800985002e5080780809e87000a80808a0526a40080080bf9300411480a00800a49272b44808c04c69400300800b8d25f75c801034ae44001a0800071080017b0231e1008e06ad340132,
  0x2fbc8003008001eb0cece8803608052e50041f480aa0800283020ae8806a0552e400a8c49224029a08d118b000060806008008530178e080900800b7b001d4080140801cf900e458803601f79c005a2970c80046036f5400020800139010dd880f0045f88001c01d25000a45705d80066036d0c006a0800e3b34fff8805a0803b5f0006cc80e613ab7800fa08008bf002bd4822a0ef360031208c97490000148034099b34000208e4f0002808050d500414080240800949d0ca2880025fc32400ee08024bb00ba18800e0800f53015e4480940777e4005c098e66300001c803008001cd9c662c80160801163036390808c04761800120800e59004bbc811e08029690d7a18800208006490172b4807c07fc4405962e0670001c0709f80030370758003e02ab9c001005b65c002a0c59b8001e08017e10084e480209ee76c000c,
  0x9dec7c001c08008ad08132480987f3a74002802067c00360802e2d000f30802018c590000c032288003a01a8ec0062080011b0800257028f610046080adc30002f480d80404f4014a037350005408009355b37588054080026b024c00806c05e308011c100001725abd08006080035f00a0b4800a08010f105bb30804802f340002a0804c0100051c805408077410003548072080337f01e4208030080003d0800053aabe01008019e50000700668a0024c080018522399881b2080a0db0001dc81fe0246c8015c031c9000180800139080017f097b41001e08b0540046080100f03076880cc02b32000e013fea000c00800fb50032e0801806779000600d4fb0001c0800101013ba8800608001a3080032b01434d000608004fd1b9f6080b408005d1004d288062054c8c0174967534004c772a0400c6080002f500ad8805a0802f41000abc801408069970049b480640800503dc827c8036,
  0x42198002609faaa3000014800c0825ab3000afc801044d5c4005a07f140001808000e50114f080300897c3f0000f08032065f5400462c9ac000620802e9d005df480f4080240b00a8e4813e0800c070034f882fc0800a5700fd6080180841ecd0000d0800a2edb7400181c04c4000c7771ec00ea03864000f6a0ddfc009e0800ffd0e1d5880300800821001d3882d4080156b001fb0803c08a2fa9000018804e0801085412a7c801a08013f9001958800c0800aab2e3c90801e08023590017fc8052080024b0800493009ed1002a080253d0990cc806e08020ef0054a0805a15cf04022e0800f470015d081542e50d800060800161080035f033445007408200270000ac800a0800049080042d0de1e1003202122c00cc0800251043ab480100647c400c608023e3044538810a0800a93013a0c81bc0802b31004ab4800a22e678008c080040f4a4280801c082b5d70008e8803c788f7000305e6e3000245b2a3800aa,
  0x1ef5c0006305530005408040df000e188084080079f0044c08102032b8403a20800e6b01a938802e1636bc00260802a5f009e3083cc0aa4e800463d839c00960804223001080801a08004a9080085d0040c50004522b1c0036080024b007398801ed36f2c000cd4916c000e20718800240384a0000a0802bf902d5648050031c040016080b2130009c0804408005110714f8801c0800ed5005b80801408008db3782688070080032b0133f8803008001c16cdc0883bc080137b08d8208058245b50001208001eb07c2cc802a08008f53180d880bc08001fd120200802808266230000f0815e2ccf2c00222b9f50003828000059ad2c0805a0800eef009a9c80288a2a3c000c126cb4001a01aad0001601b864001808023d506d92c806208018eb12551081a4080753b00fd88800c0873bf50000b0807208001cf00c64c80886b430c0012066d380048089b97d00001880a8,
  0x80009506b2c880140801d230056008018184e70006c08007d3017638806608066cd005f2c8016080374503300081f45354c8019e19877c002a08000830800119414999003a08175e10009e4800c15b1840020899a1c004829964401da080358d00554880ea060fec000c571d24001008000e908008e901188d002a0801999005dd8802a0803095000a2c801ec35fb80012080f001001a64802407701c00de0800d5500852082840800b3f1ec748802e5ed9040002080830b000bc880640801979002550801a319dbc00a223a208001c173580008468f808058e080f91d00060c800804f844001c1fa9c4009001b57c004e08000ad08002f90454990026089866500001c804c08009fd0cb2ec80240800185ad31e48012122a18001a08781510000448060264bd4005a08008bf40a1a08012087cedf0000448046080540d0006f08002167ccc008408026c3078a4c80fa0943843000030801a,
  0xcc98b8001278ed84001e0835ef7000138800c96da7000080ca4c0001e9d0de4002408136ab000814829e08001cf0081008080961c00003408009eb06c6488072080f58d00042c827608018e501a4488180080076100229880080822f8005ac78db40012066fa0000c688cd8001c08010510c6a5080484be1000002080919d00981480520800137024768805601fd9c000a085f9cf000078801402e630007c01b018000ec65a2c009c0805e1300037c801871237c004c2a93e4005a0800119080017509e5f900c20806ee900079c83b208001f319ddc0802408017e9002058803e06380c001e08002ab072a40803008001a3013ba0807c08a30ab000018824008002b3a3a68880cc080017b025dd080680805e75000580801602b05c0012080049d09aa70805a336aa401443043bc011008401f3000344800a28d94000080806db7017530801e0800de70012dc80a6,
  0x9bb407000018800811a538000a08002870bd24c800c08790b5000084802c08050d5000fa4807208027ef0006d080160a22dc002c080624b00041c8024080048b00737c80280800fa7002fac80320800bc3015b908030775490008407a8e8002e0805b0f0008348296081db070019c080f03951a0025e08004eb00db648250080009d24a02c800c08030d1000bc48038081fcd50000748004080ef6b002a0c806c0800425004704800e15b780008a0c9b740106019f20004208005ab0067d4806e094c0000480802ed300061080826f1c14002408002a11a57f4804ad63690006a0804df9002dfc80060800287006e70804e8891dc000c04f0d400140a55bc00a6343488002a08116410014ac802a1f0f20005a2a606c000e08005bf02e5d0806a08051490012b4801a081a880160080127147fd78800208008bd00218c80468fa88800e00801fbb000f088100080207707111880d8,
  0x800905004098811408063eb009060802a3b4e0400020811989000688800a1d8524001401d194003a0804465007ed880c807826800be09e673d00000c801e0800dc942b43080840f7ab800080804a4100267880300803bad034378808a0227fc07320800d4f12cfa080960800067080011b08785d00120804e850170b080540bc1980042080260b000f348028089e29d00009c804808009254dbe6c80020801327000e80800c08026d5010b8880640801b8300306080120800ae50c0d2c80380e389c00345d4c74002a0801ebb0ea7b080480878a9d0000c080d207ccbc009c0800af10fb00480327b6380004673dcdc00120802333053d30802a080833300e844807a0800b8d2c89e8802814c0b8054cc5a06003d80802e7900c39080420800fb300264c804808000ef01e294800827458c00280801181192b4c800206d44800540801723002390808a3cbd34001608f48d7000030807438d2680040,
  0x14df2000481753700006613db4000c081436f000cbc807c04821c002c0463940028080028d04b7ec80360421e00132080065500fd2c84bc027c54002603f2a800041da3f0003010e87000200eda700070080220f00171080260841f110001c480ac7ebe74001e080328d0023d08008080cd81002ec0806603185c00247eb954006604db600006d8da2c008402608400400800af309279c8038234434001202403800241125d000182a86c0000408052ff00079880de080586f0003e48026255f10004e137b1c00360f7ec8001001ff68005c4ec4d000960800ed12b98d480ca5fb350074008007550211108034834468000808001fd1087b8800a02b67400020800a1376c180802e0801d4b024bf480020802141009a60801608017951d6994802001a8fc002412b54c0112,
  0xc19d6000d06aaf4000a411d05800180b5cd800040801c2708b2c0802a080d4150073ec8086080043f01e920803c0814c45001138800c0800aa90c78d0808a08025e1000efc83240915d3900003481ea08041bd000720802608000b302948c809602a3c8007cb156d0001e08000d302ab1c809c0914c4004a2451b80006081ed4004608035d5004dd08090472830000e08003fb02593c802eb7ad58000657b55c007206d2a8007e0801d5d042c8481340fecfc006616f198004008003f1058308803008067e5001548800208099530006dc815c90cb7400340f48540068080636700af9c80220456c00030084be230001e0803c08000890600188066081d279000e0480120802c8100106880bc69f400004017d48000200800c2f0589c080ee080035900669c80320801a35028d00808208007e1006d2c82940800a6110491c8084133284002608addf70000808030,
  0x80085904d38480048ff8bc003c08034a5018384803e08000d308001a501c481004ed39ff4002a0806ddb000af0801e089d1650000dc801614086800068a4a7c010408416a500013c808208098bf000e708014170128005a124f340028058254002469c18c003006afec003e0808ab300074080043b4c4800240803dcf01d9d0804208016b503dbe4800e081a6090001f0801c0801c4f033918803e0a7c8400c608003fd097610807808003010827208084021d580072080063d0c8e84818609e0f6d000008819c227310001e082f62d00012c8014160f1c00400802fc3000b648060080218500f0b4840e40af70010e081e5890009b48056080217300380880060800c8300ae4c80340800fe900d2cc806609af68004a08001250800377058ab5000a0801357009c00807e63b64c00180801b47005664803607a118002615a9dc001e0f24e0003a30900c003e4ec1900048,
  0x852ea1000084801208010210c370880026e498c000a7d52f00066080026b00c78c800e0805fcf0055d880161cd784008408010a3159a74801208032150287d08036080c8a100015c8030daf784001e4912f800740606e00016c4845c000e04fbe8002e080022301edd4800e0806b0f001960801008016af1d9700801e0800ffd0d1934800c080006108002e30d47cd001a080033504347880640800eef02991080ec080abaf00161880d003fb58010a0be09400820807b370052e081760290e404ea035ca001340801f85000d78808208128ff0021cc801a08035810164c08010080032b1681e0801243c41c000cdbff24000208022db140260804601aa9c0002155530003602473c000c0801a2121569c8036c67520000413be280056080684b0082fc80180800581ac8aac80040cf9e4003c0236dc00da08003cb00813882bc080be2100249085660801147001a5c8084,
  0x80011b3d857084045d01a8006a0862735000144800c08e809700003c8030086a85500009c8054069684000c083d69300024c802c08011834e9614805e080001f09caf880c8081574f000308803a08e7ce500003c812c08070a5000744812c080026500648c801e51ed4800e611c70400300644cc003c080388f01210480181b82640048080551b01243c801e08002c5006ad883100c26e800ec08016b5001240801837c330002808654350000c080ba0806ff501b9b4809c08567cb00003c80440daaf4003408021c1010c5c80205bb4dc006a08035bf000630802c0859365000058805a5ef3cc00485bf94c00a8080346d01ba3c8088035364005c08002d7016fe4809608007c30037f080280800125131820805408ce33900001880621d54a4001608003c701bb28802c01a9b0003cdb86a8011e08001df08002f902094d00e07e3ecc017408005d10441c484b008084ef000a64802808104bd002ae4800c,
  0x48db8000a03e934002a02ce20001446b518003a04f8840060082457b0000cc80f608368090001688002080e0b9000f2c803a099660002c0800a750035f880ba02266400840800b9b0062ec80a008006bb0dec0c80e6c2e60000820b838c000c08989d50000248006080094fb39b38802c082132900008080580b84d00030080013d017250800220efb4006a4d7e28007e07f23c01a40804aef006d2c81ac0c22bb700000480d00835cef0000b481fe08000d31000e0804a022fe40010111714003602d9c000745f2558003a080079d00273c800e1194b80060080021d01680880342800003c0b8e0c050080017b01e500805810006a3018090829608003ad131e9c8072080a2910010c080600800c9d020a80800a0809b9f009f2480200801a2300ecfc800a0804603004a2880840824b6f00009080080800c83190c00800c08000e308001a501383900f008040bd0057b8807e05a44c014e,
  0x28158003e08028d900394480360ccc20005a0800305028354804208005a71d2bf8805802f1d80054080092f003690801208075a70023dc8020081dbfd00007c801c08101bf00012c804a01bd6000043dd3b8003639c744008052801401660a8ba001260801357003edc83d4080025108002c500d7a501f60800d1f004680801808028db000810803e08001cf057454801e01d7680084080022d080062f00f2f1004c26b068004a25d5f400660801a2d001d488040080e753001ed8800608007b5001d1c803ca205ac0056082c89f000208800c08133d900139080a20810a2d00155c8010082155900012c802a03a7b80024080222b005a90801408005090697b8807c01f650001e0800ed5003ec4807a08024d7000980803608277b500047c805a0876fc3000020802a071f5c0004106adc020c15e15c054a0801ec70009188012085881900003c809e06cbf8002a029b1c0022080139105f760802c,
  0x312ac016608001a5161520805a3496bc00ea08000530b90b884100800805002518827408057070009308048064980006c080c49d0017b88032498b54009617b05800121059140028081ce8b00021c801802133c001e08332870000d88086528614001005f19c001a0800517bc1ad8805469d870001201c1a400125aa528001e08002695c26b48016980b80001a080cc61001c94802401f85c00cc0815a5100311c805262f3b8004e08005cf0055ec8096856e00009808083dd000f50816c0238f8006808018ad0059f8806a0801a2100251480680830b9f000164803603bf18056408020e300de508010080476f0385b0800608002ef095214800808005cb0042d480ca080552b00048080082000007080002996bcb1008413e298002e57f95400e408016db04feb4800604bb2800ba08005bf00a1f4811c0804ac303ed44800601ce800018080ba5500a3108004,
  0x9858c000c08000494e93b480500802135033964800a0806ef9007a58801403142000408c5f20004e021684007e0477d80188bcbe98014e0946ecf00000c83240ed66c000c91dd540020080275f05ec6c803cdbb4bc00a80803bd7013c0480340803c0d04a6ac80420805e070049c8800e0ca6359000004802808000a3060f0c8014161bac002a080089b007960803674fb7c02b68fd5e80078080230b09eaa88038082af430000e8808212f6fc003811684c001e01ae580006080046300c83c804808709d90001ac80a6080076101c71082cc08000712db2a88028080065b0079c8807e0802c77001fa480540d4c94002c081b1f30000a4805a17cf98000408012290016b0803c0800e210074e8802a081b991000144805a0833dc7000090802402f0580050080010f01295880180802b8d0009c880060803a030471948078229dcc0004080fbe9001a4c8060080107b00e40c80d4,
  0x8007f7106920801a1324340004080015b080036d0405fd000e080297505c06880287e1b780012080147536ecdc800c10275c00205539c40022cd627800860800e1706f01480c012c7cc00b2080fdc90002b880140800455004be08100080061105f8e080c81fe290005a108ebc000a0860b8002008001fd1359e8802a080062302b75c80100800b6f0159e480920800e7117b61080305678b000c40808465014ce8811403186002b201a1cc024c0800d3d06456c800c080093500a314802618c8c0009c1d4508000c0b12b00048080478304846080124810ac001208afb49000068809a0e328c00b408005ab718c14801a080130d0033e880160802d650007bc80629fb06800ba08011ab00334c810e0800089217aa880100802e0d000e888062080050302581c805e085a5ab00013880b624471401e6080009d0800161129fd102ac0800599011d9880120892e0700001c800a080039710bae08006,
  0x801c2b00354c80060829cff000060802c053cd8005a04cafc006408ad3e9000084804a08002a500bb88815a0a7ba4001e0800eb9093f1880722adee4000c81411c003808006790082b48022080029512247880080808fc90002d8804c1caaf0020c08000c71479f880462f0f7c00386f9e140142084c33900043880de080374900171c825e08071210007e0800c097d8800140ef06000180d78d0006008001a5019a5080c60800b1b030e5c80700805bf1000b7c81e20825eb5000200800a08ca30900006c804408512c900008c806663f0f800be080538f00096c803e080bc230067a080220800517265b0c813803edb4014c0800fd10a5074807e08009559190e8805a06e83c00162eaec800800800d8100cfb8807e2803b40030080082705a28480460828ad100063081ce080028306d9a4817608000c709cdb8803417b92000ae082bc9d00096c83200cfb4400ee08129430034c88024,
  0x92a2c005e085d6c500010880120a9a16d00000c80620863c37000050800a0285b4002a0807c73000378806eb3c83c000a911448009c0803b1b0625e0801ab4febc0006080009d080025711c92100480801ad50051b080c0080035b0a567080766b5e6c006c08003d704250480c80294dc0034080ddab003ce4841016edac00120800481982150803005ee5001300236d0001e1cd7cc00300800bdd4c82048036083d46300064880565f493400a0895134004408fb2990000348018050044002e085231f000048802008000650753c880120800fb301b0ec80400803f590078fc803e069598006c083e42f000070823238000039ca7448050080025701082c804608000bf04e0008056022024029808836870000248086391bb80084080757700073082d0084a2bb00019080ae081242d0020d4800a0800a9f003f00805401cc080018063dc800240806c8f00252080180d48b00042,
  0x80010705d4f880260c5abad000004805e0803df30006f0800808001a316d500804608036e3058e6c817a0800cb300dc80804208064ab0003e4833c031a0403263f5df80040080002518b598801a031d540004537bdc000c0801a87017274803808001c95f07bc8046080016701e8e8808a01f86c0002081a3f3000230801c0803871029cb8808c497200003608027c50096ac801c08015b5004b3c819895ad74001408031b104c624800602e358001e08016690048148012287498003a1a4564000c605514006e17ab900028080064dd40a60823c037df800046e0b20007a0801675078a3c80660ce6e00010301980007a11a27400b2042648002058fb8800281413d800020801d391542d4806c35107400660801ec10623f081c00c549001400800827542810807608018370a12a4812c2b671c00ce08062090007908060780cd0001e,
  0x63174001e1f57c800861a876c00044bec6400021b0190012608228bb0010648060080211303e3848096080194507bc588010080028d03be98803208007bb01e58c803c0801459019424800a08003732b8978806608004430241d4801a09ce680028094e48005a02a23400180801acf04a8a481ec1b9f6c00a827ea24001a080335b000b08804c02bc8000080803703001d908006019eac00de0209180082398ab400fc1e1a3405d808013270029d4800c10c2140012096f40001608005db030174806e0802f45033dd8802a02375c001c0801fe701e4ec806e080034700569080ee080010d12de0c80921a849000720800cfb004154801808002ef258e2c801c08019a9040b3c801e0804555002328805464a6a0002c081f6eb0018e88022081003f00018c8002080009d01c28080e48804180046039f840026080254f000fa0805408019990f57c88010,
  0x28816c000c1c1e3401360800623429708813e080233500968480d401d1dc005e337e18020c150f80001608000a702880c80180811cbd0004a480560800a810dabd880120812b7b001f24801e01d78800180803ec90041d880101fb04800741e5260006a080062f003624800e0800ac1a00a9080e491a3780166b83a94002ab2f8a80014080121d03ee608046b580fc010a0295c00160306d8002b208015970029f4827808318eb00022c800c0811f6f0004fc8030024c74002e050298000e080c325001c94800c052b0400229352e00002081108700015480040804f2d00423c801e08005518d172880085576a8008e080653f00ed3c81ee023810001e7dda9402140801d4b01110c800c20e8cc00020814c6f0001f0803caadff8013e0800a490134ec818c40d78c02220804d290371c0802e114234006802668c0028,
  0x80047f00eb80803c080094300b7a88002080b91b00042480e4052124010e08003a1099da0822873753002a00372500120080028308006d300a69100120af5a400880810e8f00015c803608004cd7f63508002080f5b100170c801c75d11c00600a119c007218fed0001478ca88005256276401580800ddb00232c8064db49a400061aec800086080eea3000824801c8e5f3c0074046f9c0022080009586cd30801e13a81400f008659ef0001148210080022d0758dc8020161b0c028008002ef005c048152082315f00041080ee0822b590012cc80b6080098f012c28804e0800e4005208092c5000528801802614800140da69000ae080036d02fa5c803408001c1da7dd4802c08008e101626480640807c8100087c802cb2e43c010e1d17e800ac0804d83000d2080f80220d0016c0cf97800425678c4002a0800125019140805c448fd80006,
  0x2aba000420800dd501250480062cd8d00006081b2db0015cc803692e09800240801f970cee5080440800527013e5882beb818fc00400ff5c4008c4611ac006008000a702b5d48022667770001a08009fd00445c805e08075b9000d80803c0803e2901eb88801408042b503ffa0807c08e03e10000188236db382401fe05cc80001e1da8fc005e0800a6f0b5fc88036080280d00114c80120808df7002b988026c234ec0016080d1e3000780800c0816d2700031880300801613004038815e8646c400703596dc00200801693000e54801c0805a2f00270c804410093c00484ba5d402fe0ad2e0002a0805c2f00029480a20bf1d8004422f4c0004e08001d309affc80480ce93c002224c5100060029310002c08035e7001cb880100800239904cc880c00ff73800667ecb9400ce0804603040e70801608009850079ec801e1382580024,
  0x571f402d4047e4400c209ce9800d20801ec70016dc815408004634853f48188058fb4028008051b900b37c80d871b9d4000c026c9400260800b6525e478800c1be300001c080028325b6d88036049cbc001e0800257012c60804a08f89c002408010bb09ada4806a08017d50019508030189f30000208005d1017a34808a080022d0566d8804c080509f0388e0801e09a4040312080002908000670b9a01001408003fb01efc8800449725000c8080085db89240803c08005a73761c8804c0800287031bf0803606d53c001a01f27000400396900008651e000102313904046022a5ec013a01c978001c0bffd0005608031c70004b4800a0800827001fb08032081d66f0000a4805a0cddf8011a080477d03479c801eb92378003a08253b500008480fc08005cb025b84801e080036d4619a0808a0801051005ea48090080290300b85c805c12e084012a,
  0x80b1bf0033548050080560f001bbc801e0820659000118801c01fe90001e0d143c00900805297024f6c802a0879ea10000c080067966d400203c7574012008008334c45648022080cb990005708026772b4c003c05c43400522bd53800ae098a52300000c804a4088d802ce083ef650001a485041f23fc004e7a85d800ce244c9c003c0805245000e6c8010022dc40012080006d0bfe80800855cc10001633b70c007808111b30004148032080009708003b307937100820dc67400140808c890033c4804208001eb02dac080280800871007d70801a0744ec001808003cb0800517008bcd00220800647271128804e094674000e741f500012081e779001994800c0800ce30033bc800a080010d080017b1113c100621b8f54000608160f7000c508054080b1e5000cb8802a03020c007201a1100060020630003ad6bc3c00084da56c0046080018d1296c08086,
  0x81490f0009a8803e0c11d69000004801c0814c9b0000e48002080be9f00263080220236c4002c11c564004c03e69401e6544d70004a080a4ef0082248052220f38014a08002d702727c840e919c380282080045500f654801204e6c0002026d6800018226c90001803a7e0002e1de43400260905480012080109d08299c803008c8e2700009480180dd32c000a06db90000208004192246d480420897e4700002880120800239051fbc8006049fb8008a08002cf073cc4806a58ce300078080094d2e1520801401a45800228ea22c004e0800977151878805c0800b9b007f6080661ada04003c082159900151c813e0804d2700166081c8043790046c08006d96156488242083e60b000044800c080044300c6348084085a1b500013c80100f0aec006608c8437000078804a080132d0010fc80360f617800344af4c0000c0f93d80012,
  0xae0ae00020248920001608de01100005480260edff80102080044303ee34872a0f51300048080009d06c000801a5757c4001c35cb440048226dac003e08e2549000058804c0805e2700b9708038041a800004081d9e10000d880141ad9d00108028fc0003405aa98006002c8f8001808004b10c03d8803008062fb00b17880b61e6a6c004e080019109aa80805a0800071022264802a08085d5012a88800644f0d4001605de40002408001510198d8806605913c002c09154400280527ac00540c76bc000c2389bc000ca744a4012c4b2c940030080048121627c804413369404a201f638001808413c3000048803208018d1000a6c81e63eef8801480800d0357f2e8800205bfdc0012458090001e081fba1000194819c0800f7f0019d480060806aa3000870805c25074800120800565028ec48016,
  0x1dc9c010008146690005dc8018080028308006550076450036588f48003c08027d10b44e0804207521c004a27c938000a081165d002d0c804895ec8c002008006f12eb7ac8082a3e1e000440800f0d007cd880465ae7cc000e080012501ed9080280822d8d00102080f01c8d8000320bcc9ad000004807e0800b5d009e20809a222564001408071510017a4808808003fd22895480020b569000940800bfb71950880f8080d4630056388052d63d640002081df890000b0870e12dc64002e7734d80006b633ac006e080003d048530803c0800a3151fdd8805255d9c4001a08001754384c0804208068390008b4802214c1d80042487a640030084d6a100006c801e08049970003d8801433821001b4080151f00da88800608038e305dbac803017454c0020080bc8f00088c801e23eae000540802a6d000e1880be6c948c00240800b992f70fc8042080085101bd5080a8,
  0x8e1d00030087388b0000f080a208ca0c0020a2b6d4004c3a4184007a0800c7300958080fa08019510024fc80245366ac00020812ccb000140801203bd1400d80e1214005408002bd00622c84060e98f8022a09631c008406d714001801f04c006a0326880050039778002409cb300078080026500cf80801cddcdd80048080e4470009d8800c38d4e00002080006b08000951a23e50076080041b019950803e0800859020e0c8022a6107000140816f690000b8803c080b8850026f08034080364d00bdd8804a0491fc0090d07b6c003408002951a5be480260800dd5224380809603066400545e59bc00d8083392f00004c80040800935147f3c801a01e4c0001008013bb2a9960801e0dc0a40042080006508000c111b02100686a27100126080154900232480b4860e1c009a19558800aa0fb70403360800313006e18823a,
  0x1a0a0001852b4b0003808021e900710080040e6928004a07f52c007808022090010b480700de7140044081d6bf000e848034067ecc00360800823004878807408009a3158030802e08004cd003b4c80140800a490414ec803408009d90155ac804e081a2450009d88054080006b1fd16080442664b8002e0c75cc001e080824f0135008272d6429400460802e190077708006083d38100003c800c08000a30800277026c35000208b9a7f00008880400805da30005e8800c08018f500f8708048217d40001e739adc00ba08e25bf00003080ec14ebf801121da51c017c5af05c037610d49000089940a000645c8f38001a14c714000c080079f0044fc810c080084148e4e4801a0800067080025f10e5c100120801cf3000efc805a0801b370053788082dd3fac001448190c00c42f507400320800641323810800608837fd0000ec802e080cde50008e880bc0800db7007d308040,
  0x84c54003207762000fa0800b150bd65482a2080052f1de8e880760b070c0276032cd0008c080023b92844881ba080817d0029ac800206a7800046080116f002c1c8018035a9c0006080018d54ee98806215c1e400060807e7d0007888048484ec8014408004691cb9108004081631b000678805008005990ee88880040803a510242a0807e080137b061f5c801a080094f001af0813208014e301e85c80ae0801933147730801c5a913800600805053000378824e77380c01c6b87f1001980804e85000d2081d001cf400046080801d0051248042cfbf70010e073adc000c080187f0162b4801e08002954ac940801a080144d02d07480720a25780012b043ac002208022b7015240801a0976e4000a080011500f16880080837bd30002688100080069d00acc8803803fe0800ca080b6590022a4805010067c03d208727250000a082c48e0978002408009fd0089508118,
  0xf90a401bcc004ac05da1db668001e080108536b514800e080fabd001240801e080025f024a24801e99ee28000408135070006c0805a100018d01f35c805a080024105ef088048080086909283880901cb70800300800287054a08801a3f476c013209f4d73000010801c0801a21015618804e080064d00f8348014bc3a7c001e080004f10000e502d9890004080098f001830801e08099310015b480385cd794009a027db0012208168f100214480e41a99e406701b03b4000e080017f30bf98800a22689c00060801cf317f59880260803c71003cec8046610ef00066079dc4008cc37db4001c080091d13ff8c805a026940004a3028dc0058080391d00a35c804e1d7120000c0800c3100250880305d73f8001e080106900d0bc801e0808a77009570808c0807a650003f8800c08078a100d0c080180801f9d013fd0815008002ab3df130800406f768001408e78cb000040805e,
  0x80975d003bfc803408001bb0d94f4801e0801349001f6880c008008e1329ef8802a13eabc000e092ee800b40800a99001e20809002fb40018624134c009608552fb000088815a0baf24006005121c052202adb000245a7158001e080010f08001f700ed55000e080004344af5080069727c400420805f0900f0a08036d215bc0004047904004a08003df00fb4880705e7b380006080006708000c71f86b500aa048aa800342f4d500006080461301698c80aa080018d0216d08040048bd00038080160f153ca0800c0809b17004cb880160800089080010d57f3e50006032b50000608002590361bc80446dc72400420800481018568805a08030a90005d4807c18561c001a5a8a0800060800b034b1bdc80f0080cf5f0001c4808a054728004c08002a1080041b0153c1013853d9f000146b47e800040800871001da08014221f18006c08000df07e3e0808a02e1e400e4,
  0x2a889800bc080030108003970053b102e83d9d80005808007d3435d50807a080377f0046cc808808002cf16dd3c8060080013708003cb040945015c08000c10800595028a3500200800c1100493c804e08000290a8808801235a7dc001e26aea8007c083ce350002a0801a0800b230018ec8102522d88001003f168001208024430094ec8030080024b08003a1011815006208002ab00538080823027b4003e2e450000360feb7c0130082582900062480a43db0740016080006b0a2b408008080124110447080340dcc98001410b86000242319280066953f0c00fa08002e308de8880600545e8065a08007e1005b14809c080055d742fd4802a0801a2f004368805626e994000608001bb0426208030139d00001e08001a500d9dc80120861e350000a080ac045af800ec72e290000608008154d8fac803a36b3d00062100a2c0052bb6668001a080524300236c802a0801ead0109008012,
  0x8006f10f8c28801e75a044000208001df1b22e880240810327000530806405290800743557e0003a0800b1148fad4806e482990005a133844002a0800373041e788010080009710c548805a084bdfd0000b48008650bfc000c08002e71356648016080009d0194a0806e01c0e40468080065b00402482dc0887d2100001c8184c207cc0014082777b0000648016392be000302fdf00002aa3356c003803697c00280800097080037107827d001402e97c002808003f12e49ac802c0806aa30002cc80160395700030084f7a5000330802a08216170004a48024080032903d374804a11f1e000180800d8b05017080040803dab00523880b0a5a358001008001df15f768808a08149e1000264801a080f17b000520800a058644000605814000c2187ccc00160800aab7030508048080201b00c000808c080226700f2d8800601d1a4004c043d4c02700800b0319c0d481ce,
  0x80100301db9080761299cc00a208008c391e1e0809c4a46780050080ba8004854003803d6025cd4005c440e2400ba080abd300046081bc027e78004617106c001e0800c95014ca080e408eb5b500001880242496f00054048ca8001208002e3010eb4802a0801387001110801408003b900b43880d8064408003c082c5310007608054080e09f004ce8803a11504400149bd55c000a081c495000618801208002655ed52c804808017c9146004803e02b1f800840800185105f70801803542000a008024d700d1a0804a08005e7005c548034c551040030b15ed40038023cfc005e08673ed0000a88048080b587006948804201a52c003002a414057837a69c00f40800c2f0175ec804208000d308000e3117cd9003ea528b4001c0835d9d0002c480780802da903cd748032080281f01420080227e4f2c00da58aa9800d602c0640042,
  0x800ad9425054804e0846439000070802806d3e0005c038e78003c0a19f00048095b95700002080e20800e59001404808c08026690053e481ce080008302cc688070c8c62801a00a8a5801600504d801e20811d670001e480b2100001358a520802a929de4002a08009f7688158801a32c92c005a58fcf0008a08009a30019cc80340801f8500092480125aaa70005008003730517f0802a0801a93000bcc804008007f70081fc8026097473900001080be0801091007cbc804e0bd2b8020c082801300094082f80801223460cb08014086b7770000988022add9cc00f204498000162abd6c0042080153d32e9b080a20800061183e7c802c080692f0013e4801244801000120841b6f0001f481a8165e1c0012128598001a02506400700bdaec004408002c50453a4801e01cd6000360800955a9214c801208004eb286f9080700301500014585ed8003c,
  0x863421000030800c08004270654d8802c093050700004080840800935a1ce58815c080cd3d003b00800a0800cbb020e8c80140816813002da48040080004703b96480a208017e1009300809034272000060b1e34001802b64400360800035080032b1e9e29000c08062d5000660806c4a7dc8005608087b300514480100818a49000324801e0800ac107c2c080380805c290027b080ae0a4144000a23e4a00012080c09100537c80e40804d9500189c80c80800dc901304c8160083aa9f00009c81d4080003d1cca648030080a5d90004bc810497a18c0024c4e7dc018c02254c00ca080143b0ec2e082d20252f4004e0857e2d0001a0801e0afe34002e0807225000a38801e0801d3f001ee48006035100001409f054700000880041cee7000480800281af62c080080dc8d000640800bf5121bd880680358a8003008000f108001150332990016088662f0000cc80260800683b6f6c08046080792b00ea9c80020803b81007ff08012,
  0x5c10c0134080d945000afc802e08004a9031500800e14bb1400783d5ddc002a0801b7f0838608018080011b038750804c08009f514abb8811a07355401920800b473c2b8080c80800595080071f00323100b40b4eb1d00000881ea0532ec00da0803491000d0080d884cbb0000a7a049c000222ca68001c08055e700e700803c0817d0d0000d8800c01d3d0000e080273700425c80b20800fb3354f908014137278001c08000a70807f0813a2b0f7c0022082cb4f0001088122083774019c080b1e500182482e8066a2c000e037610005e0801613002c7c803c6e2254004209cca8001801a118002002c008002e3ffffc00c20800fd902fb888252b5e9d4002a0b3150003408006df006438800c08085a500225080544c1a4800320801df90018f48048080008b08000e915f89d00f00806e3b00b2348162096590010801a620001e08016cf002d1c809a,
  0x8196f30000dc81060a7ac000140617f80012080b0bf000154805887d5b400060818151000228805a080413500c054806e025048000a080224b0187d480ea0800427012e40800c080316d00ceb8803c79239000320802a73000d0c80d608000e30800233016fe1000e08bd8c500002c8072699260000a08001a30a86e480920fd828050e024d2c00384609dc002492a724001221eab000a0049470023c2c6678005e081b4970001bc807ed7f88000800800b1101e380803a080049d0098948044080626500028c802a186af0001c050718000c080ac390050a0805001d9c00018dd76d0000a0d3584000608003fb3f45308044081037f0012f8820e080343703c0e480da08e9e4500005881a208001911764fc800e10f348002408000e902afd0805808000b3180e40803806b29001a808011f5285a8080180432f0005608003ad01af74802e01e8280042,
  0x3d494000617e4b8000213681c002e0800277009d38801e080968f00237c806057aa7c0032080a83700207880580800377043a288030191ce8001809cbb8f0000188012652c5c003c13c8e4008408001eb04dbbc8060295464002a2f8ad0008a08015c504554c800e3c2de000646813180014027d1000120fb90c00940801733012e1c8048509ea4003e0800907004e08807e080032b02399c806476e33c000c03bf7c0006080071300f5108096100001d080008910443d0006080025701a6288078b70108001275cc24000608005510cdd288048080006d080008b1d107900440806ac100074080e212b88c001e0801a35000fc080420803a1f000f3c80b60800f6b35de90808808001d321e34083f80917f0000a0800d87002f4c803893100c00341a9a2400300801dc5009024803c080457d0039e48032021fe8001807d0f800d808118270003e881fe,
  0x19e34007685d0b80078080123700e2688048080142f0175c8805003fa1800280804b77000858803807655800ac9da0d0016a080098f46fd3c8370034adc00780495cc000208019a30ae2c880280551580126080e6530001bc81fa0a4528500000880ee0f987c0096086c7bb000030804e0802d71007d648008087a8ab000034801031470c0006080adc3007878800808156f10000b880840800259006c20804009f960001429f1e800060800b5d0986d480841ed72c002a0801ec5048b3080100485d000440fcd4801ba0dce9c02600636ac018c04c6b400ea080015b00b8a880f66f82b4001c134db400060458b8001e2d29c400665653b0026c4f8f08017a08003f10d964c80283f86640018080787900078c802004c2ec004c08030b902529c800e367ff0001c81c738002a0460740078,
  0xd8604001e025c4000220ba0fc001405de8c0024081111700029c803418f7a4000808001c911ee94803c080b9f90005bc8010b778e4006c080151f03e2a48008179314008208005571ec9908026080084116c5d4801008023bf005a54800e08015370042f880241337c00006085ae11000104801e08007eb01b6988004080055d005130801401abb8019608006ad3cc9cc8054052dac01280809ce900321480161424e80008080055101b008802208001e7080028d06b7fd004a4ff190000601c3dc002e081e751000168800e080023b010654802e038e50002037a3b0007e0802fdb0242b48126080334100ec78802a080030101e8cc801e0813913000db8801c4cfce000560a1894005a0800977071900801603267c005408011ef03c0fc802cb3e7fc0042028d9000cc080079f0a6448801e084a94b000184802e0bbfe000380807381018b508028080016705cb2080b6,
  0x16e218002e13be7c00ae0801e010048c0808408001dfc19518801408055390007f0802e080005313ae5c800c08000bf06548480060940d83000030800c1e36d8002c080050904232080366a0c0400180831a7b00079c802804320c00201a4f3400c408003c709d31480440802bfd0325cc80821de0e000206f0fe0004612d7ac010808001cd0367ec815c019e8402f00805a0d0012bc8396396c40002e01a4e4002008003b30147948022080035f0097208018080c7d50001b08038080041b0b9ec0801c08b1e8014a0217ec00060804f6d00f888803211a6ec0010081c05d0004a480060800a3d0053e8803ecc3dac001e08011c5001de080065dba04002216c050000808155d7000140804e08002ef00c2d4800c1ae8ac00580800b6f0188c482b24cbbb805c40801bc50104108018086640001a0809397005f74804e0ff31000b41329380006,
  0x82452f0001e881e00801c4f001168802808004fd046428801408039bf007d60800401e7c800200812ed1001e68801e031a8400460800a6700231080180b1660002c34fa48002813105800140807669000a708016095b82b00002480242b72bc004a08001670ab8088022080c70700180c80240808357002394805a0800e1d0be2d88024080008b569dc0801804e6300006080aa950047f4812e0800647002438862408051c1001660803a020dcc005a080208902dd38802a08631e50000cc8030091428300002480920899ec3000020811808042b50005d0802a8b27d4001e3368a0000c0805d17005ef880240801885000e4080067a9ea40032080c59500751080100803d970249f0803008000fb08003fd01e7b1008c9756b8005e08000617881548020cc7e4c0024080037106c214800c02a15400340821745000084800e94886800220267cc00bc0800527259a2c80d0080283d00c0cc836808043cf00c90484da,
  0x913803000020800c081a8a5000b688018080560f0045c8803635e99c0016052f8000261f7e340048080010d05378c801e0800e210030e880040733e0001e080d279007584801404795c003010139c00060466100016078fb4002a0f0b10001221a3a4000c08006ad04551c803209ed1000b208014b7002634827067e0240008128524006a4df568061a08005f324618480ca080001f26f280801acb8274000a0271980042215f4c001a080013d080047f014c81001808004ff0273b080580922e00026097144005e080006d03df08801a035a5c000a030cf000200cccb0001017f970000c080049d5957b8800208227330003dc801c16eb1c0014397c7c001c1d313c00ae0801a030062a08002081de85000d648096234110025c08069b500040881f4080110b0509508180082591500025081a4080107900369880d8,
  0x306474000c21fbc4001e0af5000008080042702aaf0805e080156b06ba0c80021715f0001e0800a9f005a04802e400a88007804f6c8001e080004f08000ad0dbf2500b608006b9005b0080b20801eef005ab4805a0201480390719e3800301bece8008c080006d080050b05c17100160804bcb0094bc802608001a30300e8803c08001c90f69a0803008106070001008018078e9000300802669000910805a130e34005208a3001000048808adbfa740192086624d000120819a15a7e4001201c868004e087e1d300007480460801fb50052208068022c70001c143fe80018080166f18e6288014be45000018123cd0003c080c029002978802e09896400c60800407004e3083c60800e2722c41c80060849987000318801a04c93c003638aad800420801aad005974809a080062f011e8080540200e8047408020b90579f0803801eb8000422f8924004e,
  0x318d8007419373000580810ba90001808012081d60b0001a48050080002f0a774c81c63f7e9000804adcd000240f33f800041579200096080399b0018cc80920834a8700035080060ca666900000480e4080136d0035ec81240800089022e6c81940800fa7004c94802e0801951006a5080122e8054001e089f251000030801a08011c521ac5480601e829c00040546840020080020b009b1481060800abd1287d8858a0800a6303c4c480480800df3002d7480281e858c001249c050001201b4ec005a8d9fa800147a6810004808000b30fa5a08030080157d001fc0801605454c00500283ac001c080009508769c805629633000d2c5ecdc014e0800517085a10813a08f220700004480ac5839ec0018,
]

theorem S0 : RSFrame.seg 52999587000000 52999587997456 0x410400000110500114000114100004514410015515105144001551510414154504554105555144504415554554555555555155144155104455514545145544115144145514115555515155555414505545110550555514544555144515055515554555554555554154515115554515555154515555555545555555555155555504545555555555555555154554515555555555555555555555555514555555555555555555554555555515555515545155555555555555555555155555555555555555555545555555155555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555155555555555555555555555555555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999586991808 0x0 D0 7636 = true := by decide +kernel

theorem F : RSFrame.finOK 52999587000000 52999588000000 52999587997456 0x410400000110500114000114100004514410015515105144001551510414154504554105555144504415554554555555555155144155104455514545145544115144145514115555515155555414505545110550555514544555144515055515554555554555554154515115554515555154515555555545555555555155555504545555555555555555154554515555555555555555555555555514555555555555555555554555555515555515545155555555555555555555155555555555555555555545555555155555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555155555555555555555555555555555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999587 * 1000000 ≤ n → n < 52999588 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999587000000 52999586991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999587 <= b) (hhi : b < 52999588) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999587 52999588 RSData.cov b hb hlo hhi
