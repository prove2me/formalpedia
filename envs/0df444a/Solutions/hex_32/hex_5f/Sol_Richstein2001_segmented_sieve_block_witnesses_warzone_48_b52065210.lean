-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065210
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:39:18.043207+00:00
-- url     : https://prove2.me/submissions/65911468-1501-4134-8e19-87d25ed73676

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065210. Every even n in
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
  0x801607003c008014083a2950000c880840292100046080282100374480087eae8c0066328ad8003a0800a394c3efc803208057b500041080341df328009e0c4b9401ba211b480002080332f05fa34805a0800e590f0ec08010080059377196080146781a8001c0abb400014066938062e08039bb000bf4803208be98007c020160003208006470a0d24801006cffc000e1103c0009c0804b770025588046080640900137480501ffaa400540a26c4001008083e7000b7c803e167a68000c080006b033800800a19ea5c000e080abb9008ff0801008007cd0752d080082582e0003a080009d3ef904801e2fcf10005408002830348a88018082c2390007c8802408002510159908008194d4000640800c410c1248804808e944100001880540278400048082f3a10002d08002374404004c06b874006e01ab18005e08014a107d7549602,
  0x80001f20b5c080c2080a39f0016b4827c0813af5002d1481bc080041b05a52c8046080107300c24081949ef84800d2030074007203a450003a186a14000e062780003c0b3618006a080142102bfd480120d9830008c080120d0016d8800a080144d16c7c4804a574df0008e0ac3bc0012080065b09f0908020080abc1002c308088080008b1898408014080026b012f98807cbfc760006014532000120800dd5005124807e183b4000a80809749002f70823c0808acb00be18804c080208900b5e080360800acf33a4f4801808013f9016c8c801e080201d00a548806e090471900001c80420f1cb802d0411968010c810690021c7056180038275918003c08004b100a2708004080113945bef8802a080a421002a0c801a64fdc0000c080025f394eb8807831254800940800727062f7080d208019b50426e480500800e210de8b4813604092000d40800e5d65e418801c,
  0x1b87800160c51e4005a02fad800b00801951006ad88024285010007c0b0f58033e08031ff00151c80345a3bc4000808623990000ec80221bba600042080041900482481869c627000500809a0f0004d0807e081dad10000c4801c08008272c6d2480aa0dfc8800162c0bec00260573d0001c079608000e08023f90279ec805a0800b931d97b8803608035b7002bc48010094e0cf00000c80381a11ac0262c1fea803361a411401ec08013d5001a3480080668e4001e3772e8006c0800b15348dc0808229c73c003e025fc0005a080fa51002ccc800608003a9008d8080240804ce10009f880245fc7100096061abc001c080a03300036c801a08001250b4908801c5b8ea000120801867207024800e082a7e1000b20800ada658c008a95b8a801b008043930244988026089fa7f000094803c0ade0400a0037584008a,
  0x92d0d800680881851000058809c12df9002380532e00018081b1b5000210800633f36c009c4d88b400a808008bf1008e48008088e640022083969700004882300a70d8004e082550500058480521ac0b8009c0804bcb001d10809e0801c4f02a70c83420800223013bd0802e08ba007000054800608cfe51000018800e08000a7015814805e17a0f0007a15a6fc002e0800aab005fa080080274100004081ddbb0000a880600861c61000048809208001a51cb64c80a834c12400f6080335b007c58806a0803a15070af4804a5a5380008208006f122913481220802581003d4881c60808551003e64803c02c49c0060080008b873e7c800e08003e5007c48800c0800035b9c9c0c028080018d0146d0808a9b26ec007e0802359020820803e679f1c03600800c11003e74814e026268001408004fd07c960800c212d98001c08018430c1770800c0803631009a388036080035b10aae4801a,
  0x8077e100066c8030100003509629480f209fd537000008840c0803f590122d08168080569b01200082960a2db400040801807010f8c800e8995f0004204e7040028080023b00a52480242006ac000208015370064308046080659300039c80125b04a000842c5788003e18038c007208069df000458800c025b200054081eba7000718815c3f770000120802593000e7480180856e40042081c3b50006b8815408004819d4b80810e080058f08e4f484be09d448005408001cf04ce40803c01f958008e080044300452480360801525063e40802c08000611908088042080191b05b29480100801511002184803007a7cc005c08016eb00c7c4803406699c000c08007c3008b1480140ccf14002408009710029a4808407a87c01b408002cf2b125c80240800e7d1ccaac80500805da9000574801c1ecce400560800bb902c800802e080080f05358c806c080036d08003cb00d28500bc0800223017b2480be,
  0x80009d0800593016b310024caace8001a0800851003344801c0801fe70029dc802a402c1800241ab26000e0080a3210002e0802e08021850e97b480c20877b01000040802e0ff8340012080102126b5c0808c0802719004c48805408072e300e90080464253640044080013902ed7480ae7419b00054080052739c758808e0983dc00cc080044560132c80622f921000840830bf500077885da0b268c00060d0848001a0801b830046248028080006b086ebc803808023f303684480660800653035d088094080009d03bc40822408001b70e1308801018dde8002608012bf05c87c803c067a24002a0801445016240803c0800757004ce88012026a1c00580800b890077c480180800107012c9c80120976e0001208001cd0f5a3c802608000970599b0800c02c6c800280acd28005c0920559000010801e1613d400300802a8908e864807c4f4c340008130fdc000aa75de80096,
  0x80115f00b3548042061ef8002203396c00aa0806227000920805a01f21c0028080d5310008c48048080d3210003b4804408050b703241c8042080d2c7004a008108823d3000fc08007bb00d7a883fc08007f701e200810c0811fd1000288810a07198400780d007c002a01bcb0000402dd3800ba08e414f00003c803009746af000024809c088c34b00005480720800edb02a85880a2080006b02c40c810408119e9001bbc811a1530f8003408002ab0065d0803c416868000675150c00200219d400b243d3e8004808024a10b260880060800f310316ec800e0bb3700066089e09900004c805e078ee8021208002cf0d8e54806a0800c7320649080f6063bdc0012080049d4df6408020080015b08001a3122f0100280daf70000c0806d99014b98808008021dd003bd881b608148010008548078080023b541c9c80cc1e67cc0244b133e400a808000b32b23fc81a6080032b013a808028,
  0x2501ec0024081f14100080c80540c23fc000a08018770018008032080349d00046c80060800527013510806604a4bc00f6ae3fb803125f97bc001801eb7400fa0803bff013f5080a4048ec801ce080397903b21c8004021b34005a08fcfc5000030805608009eb3a53ec814a08002f904e47080100800bb9002df080666dcd9400240b6ab40072376b78000c01a880005a0aa5d1700000c802677ea8000701a28600056027ed400660800e1d00b308808408006bb0042a0801e0800101080010d010745001008004e112869480a2080003532808081fa081700b001844811e08003010064b080cc0803f79006a3882ca069d4401f20815daf0003c080680800b9b258c70800656354c002a050a7000605f171000283bb8000020080031d0305c0809608000fb01f8c48022080166f192510806c0800dff09f558802a02975400ba08240650000f080661cddfc0014,
  0x829b0f000498803c080202717487080141104c80030080629b0114888046537f84001208000470800133083fb9004a08024f501822480584d9cf404020824b1b00039082fc082c2930003c8801e08027a7002dd480f002fb3c01140b3e1c00065cda4800241af860002a0b005c0048080b1a9001394800abdc3a8004e0805dd30007d4803008474e500003c8018d97acc0006049a70002c08023dd082be8809a101f7c002a11de100048a19e800138c650100038080ca9d005aa0801819f3f0014a332bfc010e080036d865540815a0800d2b06c00c808caf042401920800565012f5080be654cb4002a20e500003685c14c0318080c5fb000474806e0806e750003e8801e0801505000d8480520801357000d3880a80800a8b003b8880841ac310000808329a5000140804e30a2a400cc080ebab0002ec8028206eec005a080085303d9388002,
  0xf2a2c000602ca50002e0805cc3002784802608005930108f8801c080655300267080022c29ac000c080af330007b4800a14f1c0002408006650241f8808c0800af141c120801608478eb0002f4804805748c00ea0800907004e3084b20801b6b0e8c9c80640801aad0094d48152080023306ac0080462fc2ec016a0841ba30000a08022092d5cb00002480f8080038b00633480640800c5b00573c8012243d80000e68966c0012080a22900034080060802ec1000f1c80640800e210e169c8078080cde5000324807208003fd3725e880140803ca70291708058080009508003ad057e41001e095394000c021744003e0802573000bb08450080170f042410828e0be749900000480300bea8c00ea08001df0caf00800415ac0800e0035a08003a109bcc00021d2c400082080064d5354dc801e0800043416880801e080150b02c5148092080044f0657a0802e5ca6e400d8080038b004ac48018095788900000c801e,
  0x45db4001c080061100a8fc800e0835e090000708018080135700ede0800a0a70be900000c806009f366700000c801e080099b1c743080180800dc723e7a0800c080c455005f28801808005c901276880080a02fed000008802a05aa7c015c2345cc0010080768b01989c8200080032b01408c816607671000420800d815931cc80120802b7b00c108818c08fb6d100003081460804dc9018b2c804605227800800803ed700f4a8803c0804e4f010780819c0804a4100bb9880904fb108001e283bfc000c0803277002b5c801802202c00062e042800860800f170033dc8054062b54002408036af0008bc801c496b0c006e118dd8001c0800ac104d0d080500401f000124d742400160801619004920835a080050302c99483620bbac800c40801bd703f2a08036084e0710002c480120800b6f4b0270805c6b0bb8006a0623f4026628244800240805c39000910800a15b97c0020,
  0x80040f00d014809e377698007c7062c00164080259f00138880040d071000960802363000bc4800608016090143e880800800d3d03b8788048080b9990002088120080e4e9001e688612080004908000e509e655000c08717b300005c80040800cc7151c1480180800e2f23bf8c80240804207001b0c803e0d9b70003a60225c005a083220f000048802a080350902574c809002e6d4004e08005e702935881ec0223e000ba0637a400022837d8003a08018ad00d6ec8014080156708701480360808461006560803008089b900814080160804307006bc4800808004eb009cac8066057ce800788452a8000408003f1498fc080060a1a84006c0800a1300f1bc801e03a1a0003e089e16700002c807e08039bf00f7a880700800989019ab8840e08007cf0026ac84b828682c004008005cb002f04803e5476c0002e3236c400320801ca308458080661262fc009c080157f00b60c80a2526fe8002a,
  0x2d65e0003a100001179afdc8014080c70d00415c800ca646a4003011e934003c04c804004c0802c93003654803c02364c00680802fe7002fec8024696bcc0088080e02700774c805a080158f03b9e880a208002cf00defc837a08002812c0d7080e232e83c014c0f5bf4002a578200002808011c33220b0802008003130193d080220b496c000c996984008001cf940090d7608c000643962800460802627000f0c80b00800cb302191481305078f400d80805c330062f480140802aeb09fb2c803a08025f70092d080320801db3006794800603f820002835c790010a0816e410001fc82ee1e93e000facfecdc017c08139870000d4802208012df00b9d0803208001d371eacc8022080018d033c188092080032b02db2480a2080c6cb0006e080300800373033d00808ec55404000208007b54e2de080700ddd00001808000431973d0803e08000970754f48070,
  0x863b10025608009d92e2d448012080010d0137408008080015100b05080220801163001fbc8014080f7f1001ae4801e08025d9006fc88012080071f00e4d4801c080020900caec802c09335c005208010fd02dcf0803608414cd00045c806e0800bf512d738802a08006ad10b74c8022083c1ff0005d08342146184005069908c02be02adf0003a2f670c002a10fba8002004658801c2a857a4012c08079f3003b54802e49527000381c14800004080006d08000970e6809000c080037719abe080083164f000244edeb80006080733d00853480160da3d0004208003d1005724802a08003fb033d38807208004250329dc81440800d0f00192c82840803c4300199481ce08004810af868801c080037100ba3080120800c250038f48032080142f0013d8804008029e300dff880060801da7004254800c96f71400201e3a94001cda7abc00124ee6e8015208059b100038c823e0e15880134,
  0x555bac00780811ec9000144808a03d3f800148139a0002e0e1e94001a272cf00006080038f2ec03480a80802be700340c808e0801a930141188230080838f00b978819808025bd01b15880ae08040df0004ac8132362318005408029d701f2e0806473d6b8003808003cb00819880060214f4002e080001708000f1608c41401e0895bc004e338fe8007e679c440012080588d001a28801a080bd95002c8480106af35c00442c7c040076d76400003008003f500b8e0803c0800a931539d8805408001cd48f18080200800c9502d04085aa0f1ee4001eb990700024656aa80020080462700096880a631f62c00a2080143b001f6880305754d8000e4c14c4005808020fb02277c801205bdb8000c080c989006bd0800808006f716e820807008060cd025440803e08019310009d4805a080041900d990804608064f100144c8024080001d151614803e0800e4b0033408018,
  0x1ed94003c06388c003608001250f54f88042096c7c001c08285710005948014081e5570001848006080b11900155880060800dc900e5fc801008000ef0800137030e1d004a08044a50026388012080022301738c800a08004c100cde08020084522d0000e0800a0b0de400240800841001d4c80020819acf000400804e08b623f00008c801e2b87e8004e0816c6100034c80ca081741d000f7881940391f00006129c74000c08003cb043e5c801c30000037707ccc02cca1e8400ae0586c000360804a870016ac802a080ddbf000100807e053e1c013e0806d930004e880b42cc42003880806ac1011d908038328220004802b9d0005a739d4400160a5c90002a08009ef6241bc8036024f300006080949f004d6480180581f40036021498007808002e70102a880300800101149da8803c10000292a4e00800c0800b5104d658801a0811179001dfc808e080086902ef6882e4080975d0007d08022,
  0x801c270eaf60800c08001a31bf04880260803ae1001324805e36a50000b0080015d08002081120803ebf0003b48038871f040138a79f8c00241182ec002206b310001a08000e901849c800a080004f080007f4f393900540810c5b001620801e08012df000dbc8006080060d006eb8805611fb1c01f00800d4f031b3c823c1f754c001e9feab800d008000e3c740e88156078d2c02f0080031d05b77480046ed06c0060081209500024c801208107fb0001808024080404303f01880320800ffb1af83c80245419b4007608001fd08003ad008d6100da080006108001eb08b9fd000c0800db70504048024a24d2c00541badcc00060805053000388804c1f4f40000e0db55c003604e71800100806b5f000d08807e0a81d5900000c801e0808a6d0019e083d802bd100114100001f08000e51df56904140800ffd20f2208072097a99100000c801a09d528003413f560006605e9a4001a080008b0329e080ba,
  0x8018491f8c6880ac080028d080052f00a83100a80807bf1016620800c489e580030080015d08002e70324d9000e024c1400b201c668001a94c0f4002a0802b8d07ec20801c0807dbd002ec88038023fa8004e080f8ff0003dc802a080137b051b1880043ee380005c0811b550000c8801801ab78009a7b63fc004a0355f0022803f2800010ce892003f249717c004e205660046c080919d0014288012269c94001e0800329080036d00a1e900028f4c7400040837b4001e069de00008080263b012170801c0848865000078800e0abf5c0022064f38000c0800047080020b0565e100142724c800e819f968000808000654902c8805e01e9e401404fe1ac001c080015b02f31c800208001b10f4d60801207f2dc00881617e4035c08058bd02aa2480c4080030508b50c82d8080684d0004f4807608001e701e0f0800c080188f042f78805c1928c00010,
  0x80bd6100077480a40f6e24003a0801ec103103880b6080018512c25480a60800059080026b04224100c20dcf4c007025436400380802681014cbc8004d744440018080193305e764801e0810cff000af8805a02bc74002a08001c9008d9080a40803991002798807e081cce7000dac80d0093ea3d000024821208006ada9eff8820e038a3c00fe057c50013c02a498001a08005f3003d048072084159f0001c08006080005305396c800a0801069010860801e19026c00300800e75151b2480a4269464000a6f5aa80026114b6c00d2080b50d00228880d00800449b6e728810411acd0000c5bb96800580800b1b00e56880200abce8005405b3a0001e08020290021bc8010080065525eb9480365e19b8001e09e8bc00380800a49003a84802a027b0800ee080005308000950fe31d028a0800aed00b888822608599dd00003c80840803a5b02a6248182040690002a08017d516691c805a,
  0xc774c005a0809ff5000ba080304a8f80003e027dcc010c080049d08005cf0039e5003c0804ec1001a0481400803b7b012d5481d805a3cc016e7a53f8006808236f3000bd882f4081c1450003d0800608005810052fc80540804091008564800a08002b3276eb880060234e400061cb33000027665bc009603a8a0001008121e1000180811412a248000e100002b37e25c80480801cf300c2ec802808067370004ec802a316008002a2e484400aa0801d4b00b560800408176270006d88176083243700079c81660804be30032a080845490d80012080137b005e748032080055d05cd50800408008f900ad288036026d9c002a0800287006b58806e08010210ba2d481c20956780280080013d01e6188002118e8c00960806bef000e48801c080012505c58080500823201000be0801c7082b800920800035080020b176ce5001e08001f300d4d8801c080017500abf080ba08020110022bc80920a91980022,
  0x80668b0183a884c428bc20007c0405780030060858000c223e30003608018b3000cb4803c1fdab40018b33d9c001e080413b0152a080260800449439414801208383b70005b08006025dcc004e03c1d80028080080f009a68805c08bfacd000040803c0804771001d4880068611f4000408010730adc9480e40801feb00d56c807408036d100a81c809a080fe09001650815e08933df0000c48058022d94001e21883800180801915002ef8805408013bb09ddd0801e084e2d500008480de01e1680174080b599000210801e03f414050615b3480042080390100694480ae0800871005998804808000a3042ec8801e0801c2b0053fc806608032290008f0803c08000ef01586880100800fa700b6288006098d55900000c809c1a1c2400080800773008bac803c0802f05004304802208ce1f7000048809e164aa4009a08036ad0026b880aa0904f4002e7c44a8000e080085f00518c801c,
  0x8003131b2b348088080078b1752e480680800ffd294fa4807808aff8b00001c801008007c30dbf3c804208011692915d0820007bb3000b4080179f021a88805a0803a1f005b8482be0800b1b0cbbe8811e2bb89400361cb27000320a31b4004c080003b19dcdc801806a5b4005a046c500026080ea4d002194802e0de9a80024081e0c5001380801e4226dc005a0800e2f0d707080687be24002460c907c005808046a9049d3480320800a7f0398608022080332500a2fc80565c939002fa620f0c026e0802dc702a72080d408000bf1c0748801008002ef03dba880182adf68000e03de04000a080c551002718803e3582d400300804faf023344800a0800151010098800e236d7c012a4f891800621bba6400521693b000180240c0005a08002c50303fc80260803f8b01bac080ee080263f108a74824e0800f17002eb8808a0809941004dfc80b404f6940052,
  0x8772790000e0805808016a9009510801408002a53612f8803408006f70083a080740800d010384f880160804bbb01a43c808a151158002a0b9fdc009e08524050000f88066080473900105480b80803c1700066c807e0803ee1002c10801431d2d80018080065300c20880e4862330000a080044f025974805ac426a80032081aec1000efc802e120648001885b408002a01b02400184f254c00aa08004b14ad34081b408011450040f8835c0808ba900152081da081330f0009a4807e080035902941080be0828dd5000084800608000a7080011b1ba0090044080016f01f0a080365b3544001c08097b70001a48018991374003808213f100053c80dc080015b08003ad013e85005a3a485000020dfbf40006042fa000461630ec0006080254b008388804e08018a7008b5c806e081c41d000c50801009f270001408138ef000368807203a204007608009ef049bd881e20c4c6c00a60801b5500c8888032,
  0x8004550343a880ac3c81f0001a080210d002a1c802a0800755002b18802a05ea84005e08073e7009318803c045120000c048288007806e6b8001808058bd02494880360807e710010bc80740800f6710cdbc81a2a505d0005c0801319000d7880a8081e83b000ae88016080038b01f6d4842008016af0b0cac80080c51b6b0000048006080138b0013008012080155f04ee84801c08001b1017e4480024239e0006c17d658003c039670039c2ecd48001e02c23400240802d1f000c1c8004080052918f4bc807e1c0c50000c0800191cbd07880140a1210000c02a1d8009a06326403426f6780001e16d04c0026080f241001ec88046080044562a4bc80025354d80016a2912c009210f018005a05ae7400462a09180008080906d004d4880a6080040701fd34804a080080fd65bd880b408008290dad8085880cf830008a0846e17000494801e,
  0x2c64c006c08001b70199ec80201e0fac000a49717800383402e80036080067f005fec8106080017b02250080500453a000dc080a693001b7880380804451007d78806612e0b400d80299840010081df1d000d74801208001d3080033704a9290030080013d235ed8803ea8ba1400460800b0311205080260eb3fc00ac08001610ca1f4811608155570008c084120978bc700000c82ba083b8450000c880403820f8003c245f10004a08005d5006afc80280ac245100000c802c08149cf00022c802e0801ba7018ac88014080102b01e1d0803417725800200818e830007788052080028d18947480180800347529f8c805a08009052ad44080200228800016080201b016944802a0810bbf001500808008171bb000200802a0552c4003c0805171010fc480d2be5ad000a8cc6f40018c09af7803a208052ff00df94808808045ad00095481820a37f0000408005d5025128802406f180005c,
  0x1cd2bc006207486002104800002afbc82c36a0806d250028d4803008000e338c37c800c2e04c40012080024b05aa50801808002a5010aa0802608358b10000f4801c0800125217dac805a09e598000c08046c7000390804e855354000c0801247003144802008086cf002c0c8004081dff5000114800e1937a8003058bad802cab5867401c807c114002a0221e00048b9371000300db2b0001601cd64000617b7b800320abb6c0058080c81100018c801e0804f6d000c488042080045d04a0dc807e081ca710003488026324a04000a0801d9f0008b88024080050364c68080364afa0c0036088dba10000d88002265d3c004c0807bfd005154801e08084cd000870801408007c93d4b1880ac08006d3003e10805c0327e806580804c7f001fc8803c0800f6700ddd080060801faf00087c80060441d8001408012c10045b080361fd62c00100803e650443f48048,
  0x80521b008c2c804008007550020ac8024bded24024e08059f50076588006080929900ac3c800a0c81a8001e0801f9d00f09c8036424860002a050c940002080049d49e0b880240b95c0004c3a8d080024031ce000620800dfd68eb5c80060431f001d435402800461da2c4003032f24400660abc30006608b3c6f00009c801808012c1001254807aa27c40003a04299c0006080d68700024080129f0abc0066080009709f2d0801a05ddf402200801f6701f5b4807402830c0036080701f0053f880900802fb3009ba8837e080503f0345d4811a02da8801541d2a1000260801655000cdc80780803d2100533c80580803d9704ab14800e08043250107a880400803a270372d8802a80415c000e070a38001c01dd60004e1d88b4002a080285100279080781959000042080169700d0ec803c02e344005a080059f00b5b08036,
  0x8007ebd45f90801e0804393015254812cb3c294037608000f1112650800e01b104001e080220304f528801c08001010800269037b0100244d3dd8003e3f5fd400520801fa50050b8806617814c001e0805a7f0075f0804408326b70009088292a0b0cc027609f9480032080005330e74c8030080022d0214dc802a09aba0001c77c868003e08005db21acb48016080a3a9000600837a16418c00ba080099b002a2880e81e71e8002a1bad04003e1e35c800100263b80036c2006400363f7e00009008725ef000120800808138cd000370801e080bbcf000fdc800c3b4e8c005a0830799000058801e335474007608017d5048c6080142a866806fc0800b1b06a88080900800125041ba08016021edc002402c04c006c15489c001e0800089080010f03e3b9002a2c3184004e0dee88000208006410e4e6c80280800f1700d1c4801e08001bb080023900a7590026,
  0x6f39c000c1383e4000808002ab0237bc80120e1f68000a080046903fdbc80b6080092504a128811804972801440800dcd005fd080181d12a000147a99a8002a080179501a734801e08081190002a8804e0800ae5002834805a1554f800545a6eb00010063b10001a05c59c0010080051100783c802a0801b6512c4f8805008001af0261b880c0080351d0064b880040800a21037a40803203e5c4001097a8d400300801cf3002304820408179450000cc811408cbad1000024811c080cb0500013c81b0080273709a40c802267161001ee08167b30010fc80fc38d344000a02c448000e08000830207bc80ee080385f018690801a080103d0012c4805e08000e908000ef04440100a8080214900a4108018080062300e5808024b06418000e04c63c004c15a824001216abe0004817b29000264f67d4001608001af080025f014f29003e226694001c080076165b8b4804a,
  0x3c67400c008169cf0003d48022081e6970005d080b4080125f0024a880ec08001b701f13080460229d4000e31007800540a150000d2080927d000a948066a72970001c04f278008c0804b0b0281c080243986780004080e9ef00183080240800d2d04f428800e037afc00160800dc95087a080180b57d001e82d14600118311490017a08007570184d480f80e661403c0081ee530002548006080b201003bc080181460b0008408b9e800660800305004aa4800a39f8e8004402ba20005e0737c40036565c08002c2055a00070164c4000120cabcc0026083d5a100005080340802e850012d880424a0db400320800f6b02230080220800e6b0370d480200803ec50009a48012049808001608006837f7a548096080076d060f0081506f73e002f067fa80000a082243f0012cc80740801c1307922c80c0085e37300010482f8,
  0x802ae3084b44807001a0dc000e4c6730001008002c50223b080305b18b00012080046907e414804408675290001dc80ba06a7500018080024b02dfe080280ecf7000780800281556560813a133b04009c080d4e7002824811e24103800ae08072c70004a480600807d3f01671c80aa080763300086883ca058164001a194b00003a0801a4d0450fc804214bff8007279cac40042080021d0b08e0805a0e45940062080fe9b00104880103773b800540809b590029a0800827bd70003042ae70001e0806b05001d8481c804b41c010e080098f00c578808a081dd25000224811809d614006c7c30bc0014080b2a90062d48016080041903b7d8801a080014b22e81480460c1c3802720800bdd230f0c80c469e48400260aa1a0001008000b3036c00804405aec80010083672b000108806e0947ccd00002c80fa461e680194b61ee00006,
  0x3163cc002e0876f000360c3e34004456b4a400181d1a0c004e080285b00deb0800c8f9078001e0800d81009d648006080da0b0019f08052082452f0001748008ad9b840030080035f096d0480cc2556ec00100800f5923f82c801e0804f67034638802c1fb89000780806901012dc080660813faf000e1480460800161137808809e0816171001a748030080067961ad8c80c608023270158c0802a080006502308c80c008008a506785c804c814fbc022a080005308002dd044e010244080095fad3ef88192097b5400545742e40002084db01000118808408086c30004a080c0aa1b20002e08036e9004fec801208004638ba1608056080522701fafc803005852c00340800d8b01e5f480aa25cce8002498e8b000340547f80026080067f5e7edc80520f397800b608032f3000a9c81020801f0d00509881ce0801e1700232c80d842043c01da2104d80040091cc8000e,
  0x815c950013e8800a8bbffc00120801eef01d88080300610e0000c080048b01006880ae0801d7500134481c80321cc02ac08004813f9e9480500800abd085e5c801c03a0a400080839bad000154800a0803dc9001f68807a080134f02a28c80a80c38fc018a1f893000182daa4000680800295080033501631100a8081df75000320800a132c0c001413fd4400a8085557f00014c801808648c100016c801c1686cc013a0952a800543f9bf00018080071f091a608060080004f0800089155f61002e08021a1037d1c809c084217500003c803e8a4610003a080e4490001a48054131f4c0212087cd810000d0809a08001d301527c81ce30480002700800a1f00f720828808008f9005250803808d8a5b00002080060803c350007848040085f8d30001ec800e01f8f8001008c5de9000048802c0800097020980804c08013c3001968806835c638001208e91f7000014801c3801fc007e0800223028a4080da,
  0x39c228014610fbac006a08003d71a1be8806e1bae040172080194502f508808c5c7ce000340d1b68002a080017b4c856480f8096c23d00002c800a422fa0003202e11400820803af3007308801e08001670460748024080068501a6f480d20800233089e50806808005a7031640814a0cd9e40106d9f920000e4632ac0006025f280004080198101fa7080600857725000030801a83e33400d2080006b039788839601de0401fe1d08f00090080163d039d10800610b37c000408004c70106a480380aa5940004086555d00002480607cb6fc001808017bf115d1c80a802d384000e05f0f8002804dad800561354ac002a0230a800343855f00006ceed3400c06a320c00c6080018500bb08803e02320c002e08016d910a58081d626b4e4016e080062310f078809ac0aee4002a080438b005910805c,
  0x8046d30005a0807a08043e102a22c801c83bb84001208008272fdc90803e9692a4003c033f2c009414b044005008045bb006a9c801e667fe80046072b7c0002152b88008408001b7051940805208109670000e480060803cd1007710803c080ef6b001d88803e0820f270001e4809408003130694ec8014080064d05be148084193c0c001e08000df5430c88336080102104960480640822d11000f0c8464080095919c9e4807c0815d31000594801a02f2a0000608005e702e2ec8072080044300c19080280823f8d000de080067ce72c002601d0780034080820700dfe08042080124102b50c8098028724001208000c5b02ef8800c067330002ed62e7c000c0800287008ebc8012087a5d30000488176080dcc700499c802801f3a4006608003df00e8b0806208019db000dcc802e7a05b00006038dfc003c080062f080092b002845003c080127105d32480120a20f0002a021f3c0252,
  0x8023c50014dc801408011630b1d3c80040800d3d00246c800e08026d506c8a8800a0843d81000324806808001392e854480520800b2d00c780801208025ab0bfb8c803010a52c0180081172f0000cc80420803bff0134e8800e07fdfc0004637674002c4951ac0034080fd9900039c802601f438007805b708037c080bbdb006660806e084a5990004048040080112d063edc8006080035908003f1013fc900aa05551c00ee1054f80282220fa400320d2ca000760c8004004e080069d9a21f88032080074b6214ac801e08170ef00291880540804fdb002f908018080009705ab2080104d7fc0002c080c8f9008af880460800f6b0e43fc8086080cdf10001d080a80800abd08cf008048760790001207bc6400340800515016c2c803e019f4800fa65c78400423cbc7000e608000e984e98c805408286430006c48136080048b153270827608001a308001c1008d0d03b6080024108002650097a900402a98b8000c,
  0x8006830655208012080086901c2fc802a08329b7000138801a080535d00071c803c08193f100152c80341826dc002a08001b7035d0080120800ed506b9c480f63749100290080141b2167f080103d41900036080010f05bac480140c810d3000004808a08001a503d198801c08000b5040650828a0823c5900107c81ea0336a8019a08f3173000014800a0801d1b004560803c08090df000528801410000530ebf008052080177b008394800cc871ec003208000a7064360800405f1480032080094300e174802208695dd00003080264e9094000c0801f6701c1bc8030c4c03400e8080f805002c94800c08000ef08002e702ef4500440800dcd00289480b4080043f2a447481c0083dea700003c800208096c1001ab081140510280040083fd0d0003d8801a60d01c004007c1040008341a3400480cfdcc00300800b5d0018c4808208031a908fbb0802c08011d7111e7882161b59b4007808003d70c07ac83e402ca7c0010,
  0x800c6106a37880300a0a08000a19173c00960bc05800383bd65800102c3ce8003003ee380006080026900ca2c802c87983c001c08016390707c4800208014e7001c28801008050c9000eb88036722ab40008112e34001202e718005208011d701a7848012336ed000200802c93000cd08022080055701aeec807208001e708009fd007ea9003e83d84400340930cc02120800a3d805ae080c0080305b06fca08004080221b0a1f88809c08126f70022e0822a026fe403303b97f40006b9db60001608283a3000d748026080004904fbc88022d8ab9c001a08009710ee070804608018f50c5cc4801875b0640080082bba7000c64804616ec78001ecd3b0c001e8ae3d0003c11f988007a080844f00356c8058297984001406952c01e00814c3900020c80240bd1f40016159bb8002aa3e7d4000c6d22c40096,
  0x71335000180b16a000063e2b5c003408000e902e3ec803e0900e95000010804204a38400f00803d0d00176c80700807e6b000564800c5f334c00420800abd015b70854c080132700727881e6080158f03bcf48030800784008c080f56b001754800c080f84006608041b7001f108028080b5790002408012080048bb44f7480200364b4006a0800035073368c01e080374900264c80022fb1d8008a0800d0100dcac80241ceb14000408029f30005948036024e8800560800be963b2c4801e080079d334510802a080003b7c0984802a08008e1005d8880a6414474000208005ab0447288028502c38002608007cf00a214802408017a509d1ec80a808070a500066480165066e8007208031ed0014ac800c52b624001e0801b7f01a4008002034ad400a608011a1000e708018080004f08000a30db181003c0800fd30c943880440800821023780801e0800527012e6c80ae0ab30803d8c871780678,
  0x801a2f004e8c82d0085cf401da08000b32f99b0807008007ed0575d0801402e3d803420701a40010080090501bc24807808003372b87d4804e080059fc99a0880380802113000c28801c08003d78f96d08006133cbc0006103908000e08126d70025c480341d3d3c005c0806b9f0027dc8046123cf0000c4d81e8000608011d1004254805008003df62de148004080476f02e0748086100017b162ae8803408000650654f0803c08a1fdd0000788014086bfcf00005081fc081c2650001f883ae0800f5961605c80440c14c79000004801657d0c80078215ef80036080378d00057c814a071b0800aa11a4b4001211270000d00a686000020800eed06aa74801e05f3e0000c080050912a108800a028b6c0006080751f016e18806cc641100014080036d005638802a059e340058090ea51000024810aa05bb0008208424c10000fc809e09f910004c5acfd80014,
  0xcb0c4007a080036d18d5a08046080031312f0e48054035a24002408001af080023305a15d006055e36c002c080080500def48030087456700016480581eef4c001208082d50020e880062ca2ac00420800059036ee8804408008bd020fc0800a0801f7b002ba4803608001c1041c40806608003fd0397d480ec0803d1b0003d481420800bf538806881680800c9500a6c8855813a088006c0609c0001a0800821d5377c800607670000220c2f9400141106e4008a080015da88380803c29f828008a080032908866c80165c47680012089361300003c80260a68e800040800419005df080020403f400100800af100a53c80260801597001a6080480802a6d00a55081ba086497300008480300801e6d017cdc8014080a6f700706c804689cda8000868d898001608001cf908cc4802cb9cbcc00180800e0901f2ec8042aeed8000249d71c8000c20182000520800bc300b40c808c,
  0x8089ff001298802808000ad03ff48804e080189d00e91c8078100065b03aeb48036092051d000030806608014e3006bdc810808006d9003abc80e6080de4d001da88006083f6c001e08010790025a080429c4294062e080113901b00081ec0f6348000808d5e2f0000688030082c9f50000c8800c20fce0001c0803c0101cf98802a0816c7b0001d48014035f2400581aa23400200801e4f001a8c8082081f9790001f8803e02acdc0006080020901513080484e50e0003008121b7000280805e033924007e08005bf4e5598802c0517f000100810a330002d080cc2df0a80014080038f08006d9006a71001c08000ad08a528803c29d12000063eb71c004a080ab89000940815008005ab002aa081e608021d7040f3c83300811a95003c8c819211a230013e080629500f794802a08002c5088880805abb8e5c00103619bc004208024a1001278803629da44000608003ad00bd90803c0364f80012,
  0x800fb30097808072082bc21000354804a08065c500086880700e08680074080006108000fb047541004645504c0012165750002a0952a400840800223080023301b4ed001a080002920b400864e7aa4fc01900ce55c003cc79d6400440800265011e0480280800dfd02ec5c8008078c740006081328f000fe880ba5fea9c001608094630008288032034024002808000b308001b7020b8d001a080070914dd70800a0804c67003d74805a080083301e91880b60803fe9032b54800a7301b8003601ee1c00060801c8100a05080660a7711500000c80129e8c2000bc08039290008c8806a11757c00ce080c41f000988842608c0c4300005c80060285e00010074640018c7efa68001e09f27c00a408002d7080035501dfd5021008018a701ddf4801c9c27b400bc080040701033c803603f268002a0801025027034801008016db004b3c800208021b3006370800c080093500378880280d10e80038,
  0xbe4788003003f9f800be081456f0000b48374080783d0006ec809a7e87f000b60813b2b000104801801cdfc008244409000120e88fc003c0230c400962f620800380803b5f0127b8805a040d0c0034080f0f100021c8048092db400c60800119022ce0806e080146f006644808208008a5045240806c08001850466c8801e0803b7100080480980334dc005e08025431086c080422179ec001208095b70014e880fcda44e0001e080059901a964800e080f4250002788012045d6400788fc1d4002a08020c5000760844a0805f7700a33c8300362e6400b408329ef00035c801c08004ff03819c802a0800133013a8880020823545001244800608017b3002a68801631ee1c00662c2cb0001a0802eeb03f38c800402a354002a0804dfb0087c0804208004cd12c4ec80440ca6b400d8a80a9400223e40c0001e068f04003c080024b0330e48006,
  0x3881a8002808007e1013368800202b0cc001008002816e42f4803e08001a500d6188102096cefd000014808e08000831859b880260800d01002c24809a0800727031d888006259f2c00021a63080016080572300f2dc8032300f88021c08001df3625c080a8c035300646080465d009564803e020698000a1204bc001e01baf8002a08000c7080036d074a0d0012080042706e46080140804561031ad88018080364f0022488060080074b0020088052081ed810001ec801e080b25b0001988030571ae8007a8708b400a005384400080800241009a4c80660613e8004c16a52001080800907005fd0803025bb10002004bc70000608114eb004e0480040b08a4003808034c90090dc80340267b4019402872c007e02c06000fa08113ad001e3c807808036cd05274c8020080833300aa2c8042080050902bee8802a261ac4003008019810040ac807e0866d270001d88030,
  0x1e1500020084137b000050800a080076100300c800e080068501070080c6024afc013e080327b00a2f8807c080000b08003fb53880100aa0814b87000364837812baf403a20800f470091a880240800047033dd080400806bdb0003f080023a79cc000a207168000608000b3448be480361f272000cc044d48007a0813f0d000b2c80160f6ca8001a080220f08a2448004080594502ef5c80660801c3d00daa0806c08326a5000918804408001fd392600806c080988700035880221a187c003808018f50015d4800a0363600014080179b000a18805e0800cbb05130c80c60802185023910804403134800d2085568500021482fe080016101daa882700802e9d062bc8808c023ab000401906b000380800119035ea0803c055508003608052c900f78480661fc7b0009610bd340046086a1450000a880c6bb79f4002408061e100356480420622e0003208282d9000d3c8058080033d0571bc8032,
  0x8007db0024dc800c081429f00080c803a377010000e69ff2c001002bb6c004a5f8100001608019a3005ed480723438f0007e08070bb00315c8116080875b0047f88444558640032415c3380028080033708a888801e10000b5053454800c080ac1500576c803e01dab801060d93bc00060800c950927c08048039ab0005008034d3001370804647b434007a026810005e080110b01a724812e08005cb0336f8801208c66a700001c801e080089b1e0f888004bbeed0005c0e28e80042080037115674c8094080085100248480541cbb7c00020810ca3004780806a0801db700f7bc816219114804140800fa1025d4082ac6162d800740321800004073008000253084c00049c7bb4002008004270ea704800a08018d90034f8808c4000002c17e10c02a080026502f9b4801c0800fd90057e4805c8c7cbc000624aa30003c0819a93001bc88064,
  0x80a229007664808808016bd0168b4800c08ecf4d0000548002080028d08ae00806a08008ad06aa0480500800067080049303c3d5008403cefc01d20801327005ca08392099404006c080904f002ef48082081e00b0014a0803008028bd000d80800613a5a4001405f36c001c0bfdfc00245f2974005a080013308004550179b900d2267eac00f208000fb4006f0806c0944d800724e59fc001095aa2c019437925c006008002413971448004080092b00b76c80480ac515d00000c8018080152b048bc480200811aaf002c74800acaedb0004808020ff0007e0801401b11800520fa7dc004e08004430800821004579003e0364cc0042080007108001250318f9025cbfc100028e080139d003c9c800c0806d0d00387c8002207578001011f7a80204153a20009e081a0a70006d48024129fa4002a01e5c800300e1428014a084a8c700004c800408001cf0692f48012080b4650016088026,
  0x5af384000c0801bd9012d1480500800ed504ddac80340807efb00edfc80503802b4000a0820207000be88024080016f6b79c0800e27f7dc001e13bd780010080044500d54880502e452800d6029e5c00fe08002a10ce000801e348cd4002825f7940060080560f008d6c81160720b8012008003a90043a88084080023b022dc0804c080f3730038e8803602efd400440804333002b3480dc1de944012e08073210032608046080ce7d00041480080cb50c00e8080094900e424803005454c00780803899000c6c802608093ef0009088018025b68006a0800751033eac82b409fcacb00001481da16b8980154085fa890001508012200dcc007e0811183002730803229d3d4000408147a1001cec80b0080690b00149c811804f05c00326a9f10000c100000ba9ca688016080285b049e548080080481d00076c80a260d3180070080ab0b000798804208012313972cc811c,
  0x8008dd069bac80600800989067944808403b3dc003808004270083d4801808009430a5454800608004fd5fddc080ba043f9c00465c9640018c68080803a20800185009b6481f208006831f980080320800115080020901a41d00de0806dc30003208030083a58f00008080ae08024410052b4801e37e848008e08012b90029ac8026080059f34898080dc73c158000c084d5f7000030806c284118007408158350008b0800caf48a8000c08001a30186408058080bbf70004b08002072ea40012b9fd980016080da0b0036e4801a0d68b8001e0829611000094801007dbd4000802761c006c5f5f64004e03213800160801475038f7c802c2c3fa400ea023c90001802abe000123cee0c004608007f7ace630805c035d8801182040a8037a8f2964012a080c15b000b4080c808008bd005a50807613dacc002008012410065548072094765900002080e2,
  0xa3548004408041350048a0809a080e44700024c800c080207702eee4801e080003b27799880060806085000294802a5c179801220804c010029ec806c0800f7f0caf9483160800035143bb0818e05bfc400720801b65076310801c080c7390040388066082774b00035480260802fed000aa080409493200092080550d008ffc80480e890c000cb4351400be92cb6801a4080928300687080ce0bdf4c0072086be97000110805e14ef44002a0802969053ac0801e08001af1d7f548036080273700b868813a080015d00ea5c813c0800c731ad2ac8146080d5b9003f2080b2080028d04e474809608005ab05a630807808baf3500006080c0080003b03f2a0801e2a176400623bea60003408007b59df00880024e6944004208005a7065e70802a120fac00c0080153d000c4c805208012b300316880240800f950195f0803c0800db7002e6880200801549003038802408005e7281830807008045a30013b0805a08000890492b48054,
  0x818de70000e8813c0826f650007508056088248900001c801c0800d690266948096dbe10000146651b8006a0804d33030a2c81a408002e70070ec830208212b30003c8800a4f7a3c00b00550f4004c19e36c003630d140003223c27c002453daf4000401d51400120800da30332588038080026b041c6881d8429e880294080011b0efe20806608002ef031824800c03f054001209e5e0f0000188030b8d328000eaec04c002404c07c003a01cda00086080179500127c8052086fd0003c36b1d80008080172302d478801208002e700b84c81da0806d5d000fb08004083544f000858823060b8b801860a2f2c003404f2cc00320867639000190804e0803e33003f748010593fac00ec080b7f5000d3480480bc8e4011e01c470001808004cd0210008008039a30005808011a5008dc0802a0800251080033d006aa500e608000c524fd6080dc,
  0x800a8b001f20801a08007c31b0b24805a4e0fc800220846ff3000084801a0801933004b4080060803b71000ab480220b83500060085e30000e030c7c001e1ceb08002e080085d434d24800802929c003486ed040030080da7d001c14805a0828387000570821c080143b019f9880f608002a105af6c81620b8cc8001468e9a000420bcc6c009c10714c02f80802f0b00128480f01e35ac01800f66cc001214cb50003c9cd338002608024f700404c8034093f82500000c800208000c504670080120bc4a95000004800c080078d05680c80960433d8000637bbe4005a0804de10011f8808208002ab695d8480b61331c8000608000b30159ecc21408055fd00765c826c080ae610003ac800a18fdf800080804adb0013e880063b8c84006a0bba58000e0801675002dd4800a806418001407b80001180801f1b000990812803bd8000fc,
  0x8052970008cc80960756b80168081bc7100069880040800a3d1546b0803008009d909e430804808000e5069fc0800625d8ec0014083fe6b00007480040804369004b9c80a808001b7090bdc80664ad108003208009f5003fc4806602d8d8018408020c5127650807e0803e570027b480200f5fb40016243078003c08005e70bd5708066531d1400081594340096090a780010151338045008065ad001b7880321e2e84002408073c900335c800608003f5289450802204e03c004a080002b1989c880340b8cb0001208033c1000f6c8012049cc800145c5c60001c08709fd0000488002080b2b7005cbc80845dafb400c403c024007e113b38031a080006d1a4914804c0800db701cd948024080b39b00bcac815e0748d800c00808dc5000368844e1c539c006e08199af000970805e0800815018d5c8014866eb4001631a100002c4a8e080004,
  0x68b710001a2c837c001e0879573000020800608000610a67fc80360237680024040ba00018154d30014a080091d09b66c803a0800fef07af88805c18bc500096080018d080038b00949500460951177000018800808236e1000268802808002ef080033b01ba390014080529d00053080880805a9d0095a080482d2a300020080037328a650831e234d6c022e01fac80040082a16f0007c8808410d0d00006081958500099c80800818140180023edc00c4081469900036c80720802c59013bd8808c0a0a600148080a58b00c2108012081d201000f0c802a08024d7000618800c0800035080028d054a8100262fcb6400a8091b0e500004c802e080b885002958805001a488001e17674c002e0810dcb0000f0803c53cc580026084e31100013c8016080050988c3e0804a08003df008864803a0806dcf00c678800c082440014455cf68006608000490800595049df50050081f97b0012ac810e0800e1d06a09084fe,
  0x80260b000c088028085ed8100007880080805f470039b8805201fb6c00147dbb44003a8795e80036080570501b6e480082b1e0c017208007570039a8803c08001bb08001f30519f1034a081458b0017b481ea08142190013c8807808006cd00e778801208008f9002c4c80bc027784005a0d38c800de0801e13129224802244b848009628f7ac00b00804c150009c480e408059bd00046c8004080017502fc348002080e2ff00014880360800065028b8c80060a3870007c0801229000d38801a08036350149e4803c05fbdc000608003fd34ef40801209d60400100626dc00560800f53001e5080ac0be608005c080103d0a8dc080760271ec06ba03fae0000808007cf4595508034080654d01ee28800e0805d4f0006ac802808002f9004d7c80025f82c8000408118c70036f08006122a3c0048085abf300008480a808002590082148066052cc800a8080018503a9f880626e158c000a,
  0x8046130016f88050223cd800c008014a1067798821a0800abd018dbc8036965ec800142b5940006a09b94c004a0800551004478808a0802be7014eb4802e2f8a5800180800989016a8880de08074b900dd648042091488000e0b4284007e08003a1018a6080220830be900015c801213f098004208016d301c6bc800ebb40c8020402737003c0108250004608004a303bd848002082dc000040b03b8001207e9840012080116f309030800c0800e7500ca38803c19b2a0010e0800a85003ef4802697bf0800b20800ab51eac2c800204ae7000166b694c00841eca2c002c1b19b401c8308e9400280800607008724801208027b904968080243659b800240800d85348570801e0805cbf00336c803208002e742c59081360802ccf00054c801e2500980044090b6000e80800a611033508006080189b15237c804858a40c0026,
  0x80097718bea4813a02345800520836c6700005480c208001d3008170817e043ecc0080b61f7c0232b2fa70009605f2bc000c0801619010ac4800608023e3027ae080325415c400040800f0b0bd15c8014081066d003f14802e05175000d20849f4f000054802c0fd6ac009c01d26c00180800e1d0023fc800a059e38005c080883d0005c0806c05178800e408069c100afa081de8399f4024830b92400600801af3001394802808009e3001c4480660ca5a80072080015b025fec80140802cef00226480066668e00072a30f9c0010080247f00f654805008009350072ec804e080d37b000e208444051d880040067a2800500c38c800049f50d00036080bb09002e5c80120805b67005820801205187c0066965910003604dafc001a08017952066b080a008002b3bd24f0804a42ffc40028034b3c00240800425046974801e,
  0x14974801ca6d496c005a127be000d604e654000808005290c914c80100800c91001d64802415300c004e080040711baa0801a0869f5b000034801e0713b000d20800139080031305ef1d0130080033b04aa5481d608002692cc38080f60800ae70192f4807e0807fc900069880b808009d94bd5d88084080002b5a4560800808001fd7c8050800608008f9023a94800a0800e71002d30800898d9a00294080a0b500cd4881ea096706b000024804e1b92e8001208012b9006a5c802a0800ef90066308078080519700726080180d8a50002c281ae80010080416501ccf88014c6077000060800fad011e5480580805d5b00087c805a0834b7100006081c408012af002dc881ce0803a1300394c8138383f2c000672d300004008028750e6b808042029e1400a408002572ca02c802e08003d10b290882468aadc4007a0800cb3187fe880060800aab01fa2c8028020274002a0823cb9000e28803201993c004c,
  0x807c8b00c1008060080b269001f4081440800e9b0368488018080893900026880100809e510016c8806c0800653071cd080ba08057890007a48122080092f0c846881ec059b0000b20aa0cf500000c808c08008691a8da48010080018d08002bd013a6500060823641000078806c089280001a02b0e4001008010252df83480720800f2915cee8804408001bb035ec08208177930036e08299090004c480822bb6f0000e0800ef90021f480104e6bdc002c0fe264001c01b744001a090ada90000108016806e5c00720843c002405c4cc0006e08011ab06f64480188f8f24000a080bb9d00072080500800259017080804208008bd017cb481429fccd8000203b774000408011a1087ad4803e3923300048080569b001a208094d128d8020051e5a800ee08009074c557c8302080014b080015d08d299002808000ef01a658800c0d7e500032080066502be5c8048047b3400460804d0500363080e4,
  0x55ab1400060bb590001e080149f09048c801a0410c000280800fa10102908012c103140026081aa07001180803a0801d9f001a3480020802881010478800a0800c412062148026080312d031c4880880819c390000d88018098298001808350e700013880300800595019de880187b2ad8003808055c90007a880460328d402e802add4016e08001c1044700805a68c43c00321939a8003a0803d3700401484b008001df033b4c802406674400080801d7d012b848030080e7dd001ff4803c0de2240018080a309003634803a3cc240002406c4380014080119b003050802453de3800940801849001ce0800290dbf4001208013190070d88006080052700310c80228fd558001403134000840821b7b0001d881140814099000b9080480800edb035600803c08078d300029881560800a3904b96481e68e5490004606f57c003c1999d400180800a210054e4806e,
  0x25eb8400ca0802a89003498804ab97ee400160803ad500ade8800c08018b306b70080120ea894003c080221b002b5c800806895400189f1f3400ac08016e1006024801e0f477000ce023f8c019006480c0488080042d015a7c818a0800a7b0052508030080006d5067908056067c3400540800d8b2d863c800c080059300425c801c0800b994d924480080801c45192e54806c0455fc002808015c102133c805a08009fd295740805408001c101135880ec2ee5c0001008001610247e080500802e1f003680803a0a5730900000c803002f2ec001e032190000e2ae09c001eb30d8800460805d65002ba480ce080c99d00767080300800d03001d90851028ea7003a20800e7d01693c800408001192cd93c80ae080800f00a0988012c575c40026080181304766880160adf34000808002e700a934804601d730000e024ebc00106a419c00a2080004f0a8cf0c02a,
  0x82f3a700011484a66d509800480814b850004b8809a0492e4000622b378000608001c11beb44808c080077300233c800a08038c905f370800808001f300a700800c9148a8006408104f90005a08096581a9c002008003a100416c802a0806d7f002860801c106518000808000a3080017f0cc5390072080a8c1004c94804e05375800880957a8000c172d7000aa08008db00d8a480ae0834400040122f40003c020838002a083d2400622ea5f000480812c01000320803a08df9c00020801df9006298800c0801b4700103080d22d01ac0796084d5bd0000c08032080047f023cd4800a1047d80014080051b08007c3004a21004c080025f0f3228801208005db0032f48002080118112c32080220801bd90114b4805a08b1b8004edaf9ac004e080041b0246308048080eac7001320800608003553b970c801e08001a3053cb8803e08095210001f4803c08356390001cc80cc080f7690001fc8030,
  0x800e570282f8801208010fd3a004c80661460180004106f200008375ef00060080043f147e5080060800edb005074806a0cb7f0008c02073800220740c400120815065001d708032043114002e0800e87001f50805408000bf159048809c080fad9002eb0805a08004fd1ac3ac8002977458000c2e198000a608451010001d4803c08da5c0096080005902d570808c081d72f000098800a0c3ef40066084dc806b6a2007400044b561c0012080002b1a4000812608000fb02c85c800608004497021c88098043e9800780800a7b4e18e8800c04acf000044144c8000e08008ef01157c800608e9c00046080b165000c8480180801acf000eac80380802113003794804036219c009604b678019a0806c31000d64801e08001b17f19c880240824de1000110801605670c0002091b80000a0801b230d781480800800209028d848058085fc9b00009c82ac,
  0x7f1d400040817e370000cc801408085e100094480040f647400921985500018daeac0006408003130800517009289002408015bb0a4490807e080013777cacc82b42055040046160a40001a342674001e1a1cd000a03eceb0032c2b22a8004e027634005a08003f12bd9d880040803bff0017a0802608bc2130000648058085d06d0000fc801414f93c002a41b83800040851f35000060804a0834a8900028480a608004b103e700801233afd40002247bc8001c08001b116596080e60212fc014a2a014001242c4c4800ba4d8e9c002608196e10016b8801e201d3c001e080049d015640803caba0a801b411be6004460805c0b015c9480540f0904002e02ae1000063d8414004e04f4b8003218225400820800059066cc0806e080c3cb00938c80301d8b5c00468d01f8007a081bc3b00049481b6,
  0x808c3b000408804e082adc00a40a239400220806d390145e0802a080b95100adac802a042b280030080006708000d3767e39008a2b44b40092039c20013608001f7080024b022e6d01b20802b99006f50808e2cf6dc007a080032b1e7ac0804819dd500358080048b011580818e0800373381644801e084f90300003880340800d0300bf40805a082d5630006548098080d069004034801009b205700000c804809b334000205d238000a0802e7f03e7b480080818289000bcc80185b73ec004e046f88004608010030014ac80e61241e000060804f2500629c809c080029501b3a480ee0aa4c0006e08076f1001db4801e0802149149578829406db8001240800083047d188050074eb800940801b910333f0802a1929b4000608010a3001950803e08013af029cbc800c101614000a09f5e800060800d1301a52c800e02914002800800cf1081e4081e808096e5000490800a0802e3f00057c8008,
  0x4478c021c080684d007e2c80ae0806079013e2880c408007bb06b2b08018111d20001ad4dc1c001c0343a4002a01d2e0004e080026900fbc48024043a7c005408002a1012a44802a08004c7016f80801810c5f0001267de44001a038d08002e393e34001e33cba0000615014400780802947010554805a080033751b670802a08064f900546c805608006ad0049308010081581d000e70809602d6b4001e256c6800e003f5d80016044afc001209e8080054080023b307e30804808038b700f2a081d0579dc0025e02203c00060800dcd0fd7c8806c087d60005208006fb0daa0c805408004fd00306c8060081534d00173480660800161124758803e120f1c0046395dc0001203150c0066080059993dbf0803c080042700d4e88012080008301f3148006238b78002a427b9c00080800925b189cc80060856b010000888058,
  0x6fa344000c08003b300af14801e08000bf250f80803008f0a00002081b7d9000dac805208003550078a88020d18228007e0801a3f011a94815c302ad40052083990d0001e080200911347000020802817a150002a100bcc001a03d10800045108400060aeba00003e0814f21002c3c80a007cb2404441182240234385794017602a638001604d1e40008080037306e1ec801c08003770260ac80440a275400400803413067c2c80a2080000d1c39f88060083d541000168808c080006572d670801e08001a51fc5ac80120ad0b0000c0861a6b000028803610f684000a080078b071748801e08001bb119574806027d92c002a0be12800080800511141ec8801e25754c00040801bf700a32c804a0800bdd24776080040363d801880a551800540234e002760800a1f02875482b80812e050000c4802e080263f0b97a8807a08009ad4ca5c480e4,
  0x7341b400fc080280307f59c801e080035b0087d8801e0800fa7047a6c8024080afcf000354802a038f400002076a9c00480804d9b005224809c08002f5029edc800c080139f30cee480423d36d8006a124ee40056080015105142880cc08070630016c0813e29383402ec0816a9f00030c804a08069e500027882fe0a8b4c001e088860000c053268002608000d301e71c803a08000fb080045503a489002a080010f0b0e1480621b9230002209d6ec01fe0827d4b0003308002064274001c0800cb916d19c800208001af00b410807c0801835089da8800e08023dd0459c480308d6c7400123256a800066a65d400ba0bf608001c080029503ada0803c08011050011e88002039f9400300b371c002834c65c002008016a90098e4805454983c011e3543f001d40933ecb00001882a825a90801aa084986100025c803a0cc450003e0d73240040,
  0x801ff30184cc80180538c400660807e550007e880940800b655bf6e080500800295011480802ebae1e400d40803d75000f1480220801acf0012a8802c0387e000ea03608c002e4660b00020080f40d0034308022080095f03fdbc803c0908fa90000548416b33648006411db40000e3347ec003a06303000aa0808ef70013648010082ce49000a74803201ab28020a03936401da24fe9000e407437800b408053870040a080120802f6f00d1ec800a080034701ace8800e034f0400040873e2f000024806e0803745062258801002671800180800e7d00547880187a64780006764dfc002a08016db000d98800c03e1f0004284636c00600801e6d0d8654820c60001c02b667af28001273010400120828d5100006080720801d6900600c80202c2c94002e03be2000b45440980048080011b1232b88164257f2000ca,
  0x80166f2dc0c0809c08036e90052c8804408008510b2f00853e057e9402120db3a0005861f5f000262fbe44001c098664003c2a318c00483b7cfc001e08003fb08f778807808030b90006188030080045d00349880321db45c00400e78f4002408011ef029b1480060803d97038a608018080855d012990801a033d640022080122b01b768807e12822c00380800c6100f44c8012087757500005880540276800078080021d4cbcd0803408199ff0000a880381060580058121428000208044530053fc8054019984005a080ea11001058806a08001b70239c483360800dd5008d788524080086923c1e0800a0814369002bec801e09c1b0007e0804ffd01c134803808026b300b504800a03ca50001e04770c004e080052f009a6880240800f0d14499080180802d43000c008050105820006608012d104054c801c0807c49000f9c80560800fe914c0f08030028b100006,
  0x5902c01301a6f4c00a201ca2800263b6e64011a08000e949b78880fa080061101be948108080771d007e9c80363e0fb800061bdfec000208029d501ff18803008e969300006880064a9dbc0010ce6a6c0032bc1308004608034ff002a6c805a7f7448000208002f501bca480c0080210d00140c801008000a7cb7c6c80140800e3b00733c812a0801709082e188002913cdc000a0803eef0011d0801e0801d1b077a9c81ee0800233a22fc8822092cdd805360351a40024199e04000c05e5740040081b9c5001614806e0657d00010080031dd92510802a0800bcf13ab2c80380800edb01188480060801247009d408004080227f000828802418f7b000784ee280002c087e51b00008880600c5d58005e08ca547000054807a7b329800580800bc30026b8800c08002dd526e308066033e04001e08000df500ad88026080280d00eccc80c6b4e3b00028,
  0x2f5304003408006d30095348026080100f01bb18801c080023b030a208018507ab0000808004190108e0813201b55c02b608001b1012870800c09d278004282f104001813a6ac006e0800d8757c7888064087777f000060807ea6b06c03b4080010d09d0d481c808012b300170480260ff0e000a6410b5c00561ee2a800182759d8001056698800260fe51c001610c1a000440800f0d014788800c08009775a69808018092fb0000aa8549c00202af3dc00040247140012a0233001e2b9a524011e080001d1a17b0808a08fe39b00005480540802e250036cc8044021d7c003c0800b23004cf48012080023ba74c50802a094ca4f000014814208007130032b882d20828b0b0006ac822e0db658002406dcf000160800b5164cd64801e09b6b8005440d04000420801b9112555c804e080204700c1e08024cda8f8000e,
  0x8000e502aba880160800bdd115fbc802c168284004e1eb75800840599f0000a080076d0116dc80bc08178af00130c809c15059c004008011d10476348014083ad2f0003a48066081bc5f001da8809a17207400200809aeb005b54801c019fbc001e01e33000180800be9682980803c2455f800420802d4900a0a4805a035b5000021b4c0c00760800d8b0298e081e208c84d900001480ea08002090177988006080d9f7000b2c80820801c0900679883a42d707000780825a65000100806008010790077c08034082beb900043880540cc090000e08089230002fc80220872a4f000030801e0801ae300381c8056614c38020a085794300017c8028080009701efb480c64df26800ea080025f61bc24807a048cd00006115634000a0803d79002df080440b1cc8002a66d294008a2025e0008208006830069fc80d4080676f0013c48120ae4aa400220234f00032,
  0x2d564002a080110b0227108008080029308b42080120201f40124080022d7b429c815c0807c370071f481501f875c000e241700002e7133ac00740801115009074804e0f5f20006a080aa81002a84801a08000972a4bf881c0082bb59000138820c0800089aaf380804c0ccf18006008002411211e8800e36054400840800853002f6c8022720cc0008a0800e5d0f848480d470387c00cc080425b0305b480d208bbe801380f8bd80076080d2350011c4803c080007103f84c80c2080260b0076d080a83f1a60002208000e30117fc803c0808b2100c294801808001cd0272dc802a0800b5700492080681e37d0000a080163d0940ec802c238f64018a2601300254080ddc500045882d408007d3cb09408030080127107a76080300800c91002e8080840801d990062e8802612b73400360813427002cc0804c08007ed00a098807a0830227000424804002ceec02cc47bae40012,
  0x80258d04ca0481220273d002280804e35009d60814a1ca8fc002e08014d512b61080240800443026118805665e9c4006c11a704008e172a28003c080154307017080c6080033b02ccdc82ee02dc18003cc2a690000c180858000e080316d0357a4806038da24004e080199713bfe080524fe534001e2a42c0006c08028ed0a1328801a1c8ebc00120812f49001d90807603e90400bc0800b11005054809abfa258026a08003297a169c8036080307d000e58801a080005903b704809608038c500ec18806c08cb0000240816769002db880180801aab0072c8802e0802fab0021cc80e6080fe4b0020e080760a37c404a608003c7003fc88016315084000860049c005208030550120788044080170f0160c0808208486cb000054806c080049d10a34c801408492bf00044c814e080135d01f02080800c5920009c3bddb8000c0807bfd000d70801e0801b6b18b5dc8028,
  0xaa6c7100000c802a03b5380020080026b00af18801608030a30014ac806c080036d0513cc80060802f810049388060080285b000c7881940a2aa7300001080660804b31003c1480660800167080038f04df79032a02f53c00480800a6100247480281d3fc40026080078b083c18802e08002c50206948006147090005a0c771c0018080a5430028ec8090081659500060c8032080067905571882466251fc000a08a7f690000a880ba080b9f9001b6c802a57a02000bc08225050000c8820864543800660800259020c34806645abc000320800d3f005ca4803a08abee900004880324d070400881e519c001814ff7c004e0800b3f4d6fe880204cda98002e08095b90016d48002b73fb8009a026dfc01080817cdd00066c831a176170000c08001eb213c2880069bd8a400646464dc008401d91c0006085268500009080aa26f4d400d8080025107f3f4802829517c0024,
  0x823f0b00041480e00a016c027c080026500f314852e392fb00012122e0c0022074fe8001e1032e40048059fdc003c26907c003c028bfc0012080051b00409880064c0e840006080013d04b03080b408001f7012be880260803167092ddc80060d8fb0003408040f70008e8801275f3cc007e666ac800502a22880046bbd724003006a7c4001e01a100007a0800e9b01045c804201f928004008019a3001278824c07479000f80802beb02dc8080281f4cd000200c563000340801ec500f76880a408068e10004c08162080b98300036480d808000fb1478bc81b036446c016c7226f400360ba9a800720628440042080051708006ad0039c1002a1fd1b4001410dd1c001c09cdafd00000c80c2043a380006022234000a0800f0d0028f8804251ecf4001a080024b3414d080340800115080015b0ddb390006,
  0x805aa1001dd880701c08780032080029502912c804204b04000ac24169800c603dd1c03ea0802605109a28842609cb72100000c800604a3100018081cc49000480809601adb4004e082d34900007880020801541000fbc800c0801087003ed4803008002f515abac800a9376680080320488002a98972c001e249158004208003370072a4807c9528b400389931ac002a01d58800180a7693500000880060801fe1007684804608004d5006bd080020804b1f00ca04807608001670abea0815c0803ebd007998814c080003b08000830bbfd1008e087864005608265af000db880d8080060d022f28809a45dcd400b00800d3d022ef480a611c808000c08207ef0002a0805a0d12d4001202f238008408003138805008026080c06d000c4480fc8a38cc0066080074506b4b080cc09befcf000008800a08003550066fc800c026214000c05c61c001a080013d080034700b6e1002e,
  0x8001750800293041801000a0800ffb004e6c801808097d90001ec805c04a534008a0804f910127108060088cd0002807266000f0cf4b00003808031c3001ff08082cc876c000e60fd9000162b62cc002c0808f2d0061ac80421457f8010c40a850006008010733df290803008046030075f0801a036df4001e0806e29001940802e13ab740032081d143001c00805408ded8007008000171308a8841c309740003a084e41500003c800c0808a4100341480327e5030001207194400fa0868a5f0001688008169828000a080f87b0059dc801a10c760004c0852739000078805a080057701dcf481e00805e5700263481a4080035b00477c805c06e4dc00461d0e080008080017b13305880300802fab000638805accc70400360a8038003431ca7000180260a0005008038ff0317808040080068534f20080380e5f70001ebc015c0066,
  0x814855002da482e03c08ac003e080032b0080b08010080402b008670811013c13000300841c470000d08010082473d000450801e1afdfc003008015433237cc801a103180003608066cd0042bc802e080048b006bb8818c11cb20011406493802a6aba26c0048080008908001c902538d00542ca0fc001a080017f0800419018ec100760e4eac0014080b4c700043c801e4100b0001e15eefc003602c5e801aa02059c01b0076cb400d008018b910f76480025a91f0001201d00c00a20843fe50001188012089c49700002c800a80c8b00054080015d04b828803e0e21b400040803cbf022b6c80ae71c8c80078034d88003ea67d8c0072083f035000068824608039bf000a3c823e0800a672c1f3080248a7668000c10aeb000621e878c001e08020e3009a10828c08003d107a598826c080b83900016080c40804445001cf8808408005930037508008,
  0x82303500008c804821ee9c0052302b9800068d63b4000c0807877000fcc808c0800223042a1c8064332784017408b016d00005480c608000ef012540801a08001d303741480224cd838005a0d979400141279fc00240dd1d4000689e71800400813dc5000228823601ac1400181114b400060a0e0910000108022080107b018e4c80aa07cac8026e080a35100ad3481bc0801fff00b1b480267612e8004e08b53cf000014801609561000021b851c00ba044ae8001808001a359b058805808007ed7ae098807a116cd400b20249c0005a0b0d0c00560800c770a35e0802408058b50002d880dc0800481133ce080240806b110026e8800c692b800062081b37f000244802808005ab372f6c8266080c2bd001a20804c1ce91800260801aff000e8c80de0820879000a00807c08059e9002ec880a481df40003625487c00480aeb2c003c,
  0x1485b000d80228e00094083938f00028880f209371c027a0800883015f60828a3cefe4004c29775c00328a92900088080c3ef0003c08026080035b040ffc80040802f4b001b9c802403075c004a0948a71000010800a08000610aaafc81020800095bb564880360806187000864802608006cd078a4080580800f0b0c5fd0814a02d21c001407d474006c0801a89000d3c805a08008510246b880700803e630183a8839218e134001c34ad2400060800409954a80805c13800800ac08001c10ec550809808014d50014c0819e0801d4b00a3cc8150080374506b2fc805a098b10008a17a80c004c0811da7000324800c08000e5044304805a080fc2900499880620806283004564801873179400162930b800080ed278004208002870c0ee4802208247a3000e40803e0803457001afc8004080142f027ffc8036080004908001e71868d1000602567400960a7dd800fc080010f014460855a,
  0xdfe5c003c036514000a039810005a0aeb1c02220800029080024b09766900b4081714f00075080380805beb0018e080062d2e54003408011f5007d7c800634a520003c93a4e800500800eef143b488004077340001a05d434001e028250006606949c004e080185500432880ac0820ec30000f0800e0805873018c64804c6b0f94025a09bbabf0000088042081963d000374800c06e1a4000c0a3774003a945c0001a6843904002a830f6005a0080006b168760801c08f4d690000188024083baaf000060800603ec1c000e049d980022113b14002001d7bc005a080040f0ab440804008002772856c080180800f6b5d08d0801e0800a6175477c802a0800d87003600805408016af10db98800c080087180bec08018ba1e30000608024bb007f44806e080296900674880160470c400500801b651a8a0c808e0f39c000ec3f56d8006c,
  0x800f5b000f8480140f2fb400600345440022188e9800301410480030080008b093eb8806e0801ff30cc0c4810c09c1ec01e2080003b0aef1080040f637800140800d135d1a00803008002771f98e081500819c2500010084ec025c28001602a15c00187285ec00420802e37045498805a310d94001808000111e011480d808011a101b8dc802608e3d8000406012000060bffdc0024080314501431c800e565030000c01c408003408035bf000bd080120fdf5c00aa0235280078080004308002410b4cf900a00800cfb025e188018c55b18002408017b3104cd08018081a50f000f608062080033b0219ec802a04a51801000804b1f0007f8801e0f26ac004a86eb2801960800017578c1c81580b380402ecba01a400ba08005cb4ef8d0801a14515c005e080015b1bb220802008006bb53eee08028131730003201c6c40138,
  0x72a4400060800e270022e0801e080059900312c805608004930210e8804e08013d900ac7c807c2a720c00b6211a18009a0813d57001d7c80cc491dcc042e080481301ea90802e08008bd3b556c806e0801bef000f8881cc080022d0b94c0807e0801f7b0008f4807433fcd400542ab5dc002804bf0c000e3f0d58001895dd8800060803611005c9c8070080b629003264800e0800cf105c630804e4d50f4003c081632500104c803a13d05800080807357012bc8801608007cf086b8c801e08018b3033bd0806e284dbc0106080003d047bc8841a3012fc01862ad63802900812649000148809626a58c00460802c690032d08068080bde3002ec0803008003cb08004a900bae100300c920000420802335000d2480122f4868001c08004bd0578a0807a0801307002c2c8034027534001e0a38a8001e0800b9b007eb4800803139c000c080d04f0003f48024080136d00cbd48004,
  0x800251025b48802c0b27e000360778b4006a080062300342080140804b0d00125880cc82c22000241e914800100818b9f000348802a08011830a8054806c293c0400323d308800340800e2100a800803844ecd0001e08044db0099648004080038f0081fc80080800cc700d5d4800a0a45380062080549d00b89480880824fd300051c8078035814002c0801da50021bc802e71751002660470e406c408024b500120c802c08046c900070c801c122e5c0050022444002802df8400060801d3f018e10801808022090052208074232268000c0afd2000180805deb00cd90803a0801fb50038dc801e0800641019440802a080f44b00510c801e08016b5003510803c65c26800320801931002f248076042c78004e7e174c0002080e2af001588801209350ef000014803407c7c4001a1c2f08001e08017d5000a24800a081365b001b4880f00492180096,
  0x17d880000617a43c000a08001f70b52608090551c40001e08028bb02c0048008298b8c003408017090022448042035148003808009a9245cf880580817321002268801282b9b4039208009050ddce0801008001850340808446080abc5007444805e08000e3080043f015d09000604341c0080080207d12fd0c800a08001cd00da88803801b0e80022033c6c0012c2754000960807577000ce4803c086940300003c802a0839dfd000048801e13b354006208011d7479258803056dc88006a05f0ac001a536ba000b208003a901140c801402044c0010285ef4004a0331a0001008004e101878080ba0812fb3000f3c803e080122900169080160801e890053f480060800bb79dba9880080815e03000368800a080065b02724c809099162c01f20800b1ba3c050806203129406c6079e20001601dcdc00089c553c00280a73c40024364cd4002a,
  0x6b346c032a08007d301a6a0801a0e650c001c080085d0050ac80020b0030004c01afb800540365d0001a7bd2d400541ad10c0006080016f089b488072080a0bd000e2c80726cfe00002808008bf034d70802c08001bb069f88800c021bc00076080594b00af7480960803fd30011b8801208e29c0008a09c6c00601830dc00640832a7700090c8014080690d000374800608beea300002880540807d8f005b10804e080291100569c80242e469c001e0db53000ca080013d05a834806e08000e9296300819e080335b001544841408005cf00377c80de080470f0393a080d21ebb1c000c11bdec00640806781003504806eae7a80015c08eaa8002808070ab003b88806609678c001e08016cf002130800c14b218003c1e38a00036045dd400180800aa9003774800c08012bf00185480ba0ef358009e02870c01bc241bdc01c2,
  0x20d70002808002ab5682c080140e2d980006109114000408029830a99448048080010707dc1c802a080022d077be0808c080017f044b788078141ed800468e647c005c080315d00e93c801c0800277724bfc80300811f4b002e2c8026087670010808e9b25000020801c12f7c800300802ee7001b1880683262b800280bbba800144d1c80004608a57c004202217001a0b8da500376357dd401b0080199901e5f480bc080247d00265c800409dbc6f00000c805008003d70117f48006b2af4800720801517128044802e0807879000f788018080025f870fd8801e0819d290020c4803c0811b15000714808608000d31a64f88010080038f007488806232d224001e0801a51001d68813e080aa3b0002bc80364dca80004608bcbc003207223000181ca7e0008e08410ab000474806c0800df30352d48060395124001a08011d1083e7881060451a4045c,
  0x80099b0036b48036090bd000060802f7d0481148006087db1f000078803204fc04000a0745e0001803dad00044080332b00a1a8800a037f44024ebd98a8013650fd3c0050080090722da4c80123508b8007c080113948c9f0801a0350840066021d30000c0804c1b0006088004081f769000f308372082c32f0000b480620264880028080018db0fd7880209dcc180172141fcc00964e70c8015e0806ec005208f2cb9000018805608007570516ec80044f8da4006c0800a810cbfac80126cba18004a08001a3019264802a900490000602f38c00340812e8700045c82064b72b0001c08265b5000fa8800c18000051000011496da14014092996100002880c00f7838007808331af000628801e08001f30bd43c822e08000970a631080fc03e0c8042a08001e703e4248024025dc4004e080011508002cf0a9f81001a02b6940004118704001a,
  0x8201550006e480300803a510179f480420800ffd17eb90801a59519c003601a4b0003c10001bb0bdaa880ba080588d00087481300800133022dc48246080055d3a2f7885fa025a1c000e1045a80012d37f14001608004c70706f8807408000a3042ef08034080217d0116b8800212aea400180801ead00319480047d2efc00067012e000140805c6f0191a880a203e33c004e0d16980028080040703256880aa080222500091480348c88cc000e0807877006e90801c080107900a81880740829767000070807c08003010ff198801a2b01fc000423bd1c001a0802fcf0004e8818c06e7b000d008008e900261080200801a4d000b50803a08016bd00adc4806210aa68000a0945840018082e25b00008480e60439580292365dcc023c0800709d0066c8162080128f086b88809a055dc4006e1512f8001c080501d0007808002080a3fd000854805a8f87d80016,
  0x80103d0013148036019ab8001ad50eec007e080ee4f000718801cae4dd0000c080059503532880620ceee400124e8ef0000a08003712ceb248090080358100ef0480c208003ad00a868820208018eb0a860c80bc1f318c002a23a788001c0b80b000ae0800b8900797480121434900026658a24000a08000bf02049080543a99080054085aa6f000060800c06d8a8006208001b7080085100b62d004cd4b3d4000608012bf43e360816208002bd0170dc807418590c01540804e19004344804a0801f99014d88801827bba80072073d3c0016023fe806fc08028f7007200806e42f67c001c0800233209cac8002cc73280042357034000a0810f1b000330800208052db00350c8018083d34001e306160002418b398002808000a33d8d088014057ee000ae01ce2c000446eda400180802bf9050c4c80022c03d8000a,
  0x815e0b0007e4800cc5817400a008014b7027f3c8002080073736e8c080cc02d0b8002473ca60005a294bbc01001a618400021be9a800600800d4f0057288190abb628002408005d502070080920800101040a9c801614d0900038087eb9b00004082320800665061b848230039a94000c0815adf0000ec814a0801ce1001010800a080563f001224802412f63c00780801e1700c2ac80cc08009f50ac974816402417c002202c46000800813dc9001360802808009ef675390803c08009551e151880687329c8001c08003b30062108044076868001808172990003b8804208029650106e4801602d1980006080a56d0085bc8056080011b017ab08064aa2938009026bcf8010a080074f2b264c82040b5324042c04d854000408010a33de114806c080010d3f4b0c805a066300000c08004a302e3688006080042d019584802c0ba7a53000004800c0800de70010348004,
  0x5fc0d0003c08010bb0b4528812002b578001426d250002408004bd023f98801c08049370009f080b42d76380198253fc800e6080ab0500c274831e080005908001a306821100be2ab9c4001e2927b8003e026aac005408301fd0000f4804c08468d300003c8062041b2801bc0240a0001c080013308004cd017959000cda99700008080141b06a900802a080f83500220c8042c21928000c03c910000408003770119e8804e56955c002a088fe610000d8809c0803dcf000d20802a0814c2d0000fc800202205802161104940046194df000e6080609d0066d48016972c78001811188800060198fc000c0801e4914e38c805a082a5a10001b080426ed95401ce0800f5902f67080a802cb20025808002a51d38b0822208acf7f00009c8050c8735c00060803127004c4080180800d3d022f308054081008005e08110c50005f4800208003d704cd988006,
  0x8013f300129c8054080006b0b184c8074051134019e08008150b9ab082440800ae7031728818608028210371ac802608018c7007a30802a661004017e03e2e00392086bb450001c480160800dc9010ef080208a7cf0001c081708d0008e88002080073701be9c802808349bb0002648024080006723a3e48002574ce8003a09000cf0000548006102e28008c0803e33000ce08054080037716eb688016517944005076361c01060801b23008be080260817e430014b4802808000970487ec800c080035500f8f4811019666400b8080119b0011c48140070a7400481eeccc00ac89a90c00f88a1c540078783994037204bef000d802de80000ad6cb9c01280807c070016548024299c440016252ac8003e0802c17002b9c804608028ed000a208012081c1870005c4801217db5800783bc47800360800ffb334254800602cd30001808001f3123b4080d8,
  0x81afed00016c801c080f293001f2c806e080035f0f75d0803603245c027a04c5f0050a0802db30283bc808c080e695000f7c804008021a102a8048074080253d00b114803408007c9006cfc800807cc84006a0801c810435f0803c090aa4d000018801a18266c000c94ebe40016080002b1e7b00805403490800140800c5b432f50800c0c58280012028f0c001e04439800480a197800de0801b83003c5c80de1e02f00022196c14004a0802a7301e7e8801618794400420800d0300ade881400981e8058c0800bcf073b90814c08045ad006008803a2675dc000e08014a1000d78800a0348240012a0e03000560a1d5c007c08330250001d4804e080008308000c52e9b9100140213b8000a783b4c00360800a57076518804a1da8b4002a64d020003a0aadb9100000c801a1df9f800580800e2f0157f8808c04acb0004e080aceb001414801c,
  0x1851a8005a08004550272ac80321064b0009c034c5802dc080457f00550080ae0808c9900985480601ee68c00b2080002f0bd78080060807225005b14803c042594003c081a1cd00009c833c0805873011e44806e058e100100080003b0800053221431403e0203140040146b5c0042080630d001d10803008011152226f080b612b27c001e0815767002008801c0801e0701ef30800c0cd0c8004808051f5004e78805c021c70006a1b27cc003608000c5080068501fad10042080624100747c814417139c00e0bb5c04015a08074e100081080fe08132ad00016c81e023c1dc02b6090f14d00001880380800191080028704b339000c0605e000220808b13003954805404baec0002088989f000050801808002dd006c80806c086e58005a01f8a4001609e54230000188006042d740072080015d080023b02908900720803aeb004ddc802a080006b88e9608096080019104a40c8020080026b6abc5c8078,
  0x42f4c00b208001c10800241043891028a080299b0044a4801e080063d6c1c008016080629f013a04800ead6098001e08046c7013d74807e081bb59000080800a08e965300002480f6080f2ef002580804e08c364001a08593650001f0803008009f7008bd08028084f7a1000300800c0277f800d21e79d402a61c4658013408003f503b15080d00802e7f00051080060800119017694802c0b60ec002e08018a7015e10800ea3612c000c080737f008a5c810e02b2a000ca081075300359482b4935b9c00363bca980010080f2db000be8802c080622100130080281f9cb0007808087470042c0803c080015d0201d88002091b127000014807c08005db044b8c828493ad24005a0227f001d2080035b00e2ec802c13a8b4000c08004bd02ea54801c614364003208032cf00d5a0802803add0001e0801e7100126c800209eed000760859bbb000174802a14e830008001c8500004,
  0x80358d006b8480362235e80024080004f080035f0b330100fa0e9d6c02f0080017f028fb4810611b4a000b011734000180ee850001e0256e4000c080019903294480100800b11003c3c8096100001f4e813080840801c0900d3c8802a083ce270002c4805a19a160009008001b103d5c0808c01bb680022080d17d000da480140803f59007e44800628c250006024c910006a030ad4011a1046e8018e080a3c70030d481f808043e100c58c804e0e05c0003a08000e908002a503fad500020c43180010044028000e3ea1e400d03d674c0108083bfb30000fc81e8080c487000df48078080017501243c807616413002600800bf546c970800c24af18000a3571a4002a0882e550000308038083ddf90002008040080037706f780807a0817e8b00257c809408490e70002c4808008003f1003df4808e080017f080041b024f4900060801ec507de8c802a4e6a3800780854c7300034882a2,
  0x80069d07ac24800a0800239024b588012100006b19176c802c0819ab1001174806c091bcf1000014804e0800b99021b68806a0800e7500144c800609490800180275b8000871f678000c042dc0005a080c4f7006afc80c4069dd4000208013ed03fd00806c08001cf00b1088082140ba4000808029ed00c4fc8142035bb001100803ec900061080ee080659300065480080800fb50b517480480242d40004080d70900081c80540d66ec001a3898d0006404417800140800a9900d360838205fb5c01a60a5e23b00001080fa0806efb00024c8042023d48000207360c02260805b670004c8824e08011270022fc80700663e40006080e80001e061b0c00620804eb3003680800c0800199097fb8800a084eb2300012c800850d844000a0af6b000320814a470014d480182cd704001c0805c4d00434480260803307001e98802a080005304494480ca08366e300009081be,
  0x24d44002aadfc2800ae57e6dc006c0879357000054815c03ee2c001e08017cb00aaa0802001e6a0002a080094f03a2c480240322940310105c54005a080007f08000c1199cb1001a52798400182e495400360848e0002a08032c900364c803408004070a21148014080028d080089f007c6500e408000610aee0c80720225d000226ef43c00064c41c0004208006c552130480120a5ee803060806bff001b0c81ac0803199028c6c80820474f0009608008290056f4802604007800040801421001b908020086bc050000d08030080108500457080064f9684007002e194010e0801763017a488030082a673000378845808082430010b8800a08033a107c95c8072080017f1503008042080026501c854801e080006708000ad4815c100021b4684000c08045bb00086c800a08011a51b9ab0804a665d7c000a0800b5101da18838a760e2400d8080078b011724800c08004eb1816bc8008,
  0xf7b78000e452884008408010690016e48012176a200046080018506ea8480023676300018080006721e020800641d3a4005a349ae000a201e914007008010c900b454812c5f1d140140977af40076d3a988003808098c3000bd880040800b99972240820608000bf0584bc803c0644ec012c8e059400186819ac00040800623002d6c80b4490e24003627bec80098023588000a08ed4c0044081ee930000ec80de084a3e30003d081c802abc0001645db9c006c080cd570025bc81620800d3f1bae78800e080d565003cbc80220804a3901a59880620824b47000dfc803a0ad460002a08720350000b480800c71fc00ac19f8fc002613e2f80022082556b0000cc80d20800ac107bf00806611e29c0068080fcb5001a6c802e8ef84800087500c80354038c500028034200004e0800be1007cd48024,
  0x1acc000ae0800c5f001514802218e5e000bac680ac000e021e900018081bc370005e080160870e4006c0969c4500000c804402b82c005808003f5005ea4802a0800641006bd080542db328006c08091270003f080420802615000cb4803808008e103173c806a029838003e0800fb3001eec808e0872e33000090815008001c9022290807208000c703c5ac80902652fc0086067040004e080322900ccec80360466a80030080107b15b1f880a02544a8001e01aa84007a61601801723019a4055409744d900002c8006086e1df000110803604465c0066088afa3000028800c313700000673780c000a10062000064a514c00146e6b84006a080ae6700afc8801e0be9ec003e08008f90081a0800a08157c10001148060049464001a139a180100ad36580116080085d86c2f4809a082f1310000a881b6080173302916c8072,
  0xc46a080418080121d06a998800208a106b0000648004081427500015c808c2e4d74009008359d70000a480ac08000350800359043fbd002c198964001c0800a9f0414fc800c080107b00ee8c801a0451f0006408015f7003e588030082de030006d880744b9200003008077e90005608046054b9400aa0425c00030cc02e0001c02a1080066084c9c0072080161900a3f8801208000970183fc804e4e5a48004409337000ac080134f2a94c8821e08697130000f482ee05044002b208729730000a48136032850009e04b1f400160800745027c788012080019135f7b480360805df100ca38801208033eb0708fc80603f377400480801105008e44801e08046390088688008080013d0336c880164774440026c418c0000c08023d5017db8803c080075507f3f080b80801e2f00e7c080140d7498001ea8c844000408009f701ce3c827811df1400f48d9774039e,
  0x1e4908005a081140b00015c80b63b6ab800420800713018f4c801e08001510800167054f89000a0803d9d000b04802676a578002416f4f000280828085000300801ab06774004e080f7bd0001108010560b5000440d42780052080186709e8d480f676dec80066080084100e16c801a089da5100009880b41fda500064063a6800900800f67053e68800201ba04009c031b8c003653b700007c08000e927d21882ca094f52100000c8254927b840006184c4000466b2a04001a0800c917da500801c08006a1cdea98802a080003d080047f0efa2500360800e1d0012d88014080103f005b608010080ab73000b40801808048e501fd70801a080268f00071c80ae0827707000400814a24480400e40dbc94016608013673bfbc8801e03dd4c00187c89e4001805da44003e080018d022c4080400800a61008c40804a078a1c0016cbd18000bc6918680228,
  0x1df4c000e0211b8004008007d323d738800208016d300535c8016a05f18000608092e700a3ec800c0802d1d029c3480780801087016fbc8266c0650800121c3f4c002e0a30c8003c080023301a940802c1511f80028080035f005b38802008027c10111c8801c08032170274e080960801c4b006c9c802608031d5014578804627036c00d20800e5900124880781f687800fe064c0c001802227400100855c6f00006c801439198401c008008f945956482960286d80006080056509509c80120851ec50000e88018055b3800ba081758100014c81ea087fc001aa080010140db1480440802e190007fc80060801dc50063688006080010f725f8c803603a820008e080358f006a2c800208003d70595c080460805453000ccc80300801c0900fec4803c0800287010a7c802c03714400720800b3f01172080b8080078b007b3080782f51400122088c8c900002c84ae08004cf1e32a08264,
  0x8002d700e0b88018d021c8004808011ab02032880480800683254358807402fff0003c0a68db900000880060a712c00583dcadc001409202dd000034806a080002f08000e53c93c1005c080040f01ddf880120803f670428bc80400800107080040902886d024207756001a20c9294008c080254b04bf44801006b6940080080917b002f54804687d8d8005a0a446c040409144f9000014805e22e1e0005a6110c4001a08000e9022d08806611483c00340812ff50000cc801e08001a504048880cc0205b0000201ba6c000c0d83bc00280549540026023398001c080002908040080ba0acd5e700000c80086bb15c006a080fd85000768825a36d0e4007201b970005801ae20007e081a94d0001ec80a241712000304bf24000140a2f01900000880c42c5c50018e08336e300011c804209f6d1100001082ca08023630009a481f208012bf29e7a8800a,
  0x800ed1021d9480060803e6501a7c8803408128ff000ff080304ee790000cb9638800120800ce30402b480840801ce1020f948018019d64005401a6340042080a53b001dd080546542e80056ba3d54005e46bf0000ce0885ea9000034820208001af026460800c080aa170003488176400804041e40d5e0001a073ae400540c7129f000004800c080040928102c800a067458001886d888006c261e10000c0c169800080802be7000d78801c08007c33bb05080080800e710063e0801608dd98f00003c805a2027400156130ecc000855380400280809749001eb4800208001250301d08006034c6c0054059fe4014a619da8018c080652100a61080dc0ad838016e02037c009e080357d028480803a08926a700003c8008084bbc009601b4f0001608003e500cc248168080018dab875481a62888c8006c08003a10264d08004,
  0x80c3e9000290802208001a503f74480a812690c00cc09c508500000c80300ba444001e01a9b8019a0800acf04204c808208dab004b808008e104a3808076023db40002080026b08003d7007a3100a87fd2400006081834300046c800a08000d308001013a40a100ec845cd800b40800e09014d20813e080187100103480060800f6b0b319880606dcf1800220d5cfc004e7ac1a800120c3bf4001e7926d80002080e2c9000b7480161238b8007e080226700371480548d0c6c012c0803299017064809c0e1dd4002026da9c00ac0805d0b000594803c080022d06a9a48120080048b053b2c8170080064d007bac80d6080f499001a888018049ed8002c7fb770001c0800d0f020058800e08127330000f4801e080c99700020080420800455009de48070082469700014480a8bb53b4021e07bf5001ce08002d70351dc816ed60df8015c08aaee1000020805208022e10e61cc805c,
  0x80004f04a130804a2fb954006a05c3b8002c080492b01427081b408021b30020b8829a56b11c0032a922500036043fb4000c1411e4002802b674000202f978003405fa30001823d960005a0807a15006bac8002129d7800e4bfa320000c08007b5027e48807020f86800e4080425b0010e0800814a1100004080d1c30003d88002082076b00007c808208007cd0033c0802452da78002ac1d88c0056086082d000068818627bd1c00ea08598c30002d881d202a54c00d408045130082dc812607a780013e03517c00420800223006980801008003a90056a080540800971056e98801a08006650095b4808208008ef1da1808044080014b0e7268803408004c102259080060805d31012444805408932f900006c802c068d4c001603e6e800844c4850001a073574001008062ff019944807e08097f7000f0080020639c40006,
  0x4205400445399bc002e0888a17000138801e9a011c00540819b0d00053480cc25347c0006025e00005a02604c001e085b82300015080502b2650004608601cd0001748018cd8f24001216f8f0005a09261c00980808465008c54800608003d100ade080040803bad0083588008dba678001604d64c000208031030103a880600807bef0008488004080153701a07080541ea3c800185dcbe800d81d0c5800d808587800300810cd3000948803c10000252830808008081d185000230801208050530025248010080009d217344805a02d738000e0802dd30008ec80060800151080016103adb100dc0b24b8000e080d4a500016c8004080e6ef000f54802a083b02f0000608060080052f244aa0801e080166903735c801e080139300b56880327115ec003409495c00d808013eb026334810808003a108003d100453d016a08012af08535881c00801ab90009a8805a1848240042,
  0x8118a90008e4800401fbcc003c080052f0117cc80a2080025f047c7080120806e450008c48060132dd4006c080ba5f000a5c8030a2c5c4008008005290ea08c805208009073b5650802c4f7ae800dc57768000420801d3509414c80540809d3d001224804a08011d702fec080660801f0f001b9481383f6ff401fe05694800c420dc0000a20800e3515b88c8014080041b037384800c0804b31000524800a08005adbae59880080801bd1002fa882e6dc0c1401e2057c6800100803f41032e38800e0800fd3010c04800608000df049e8080a210db54002e628b60003c0800c9597a4a8802001a108001e08022ed001054801e08000830666708028060720002a080cf0700036c80660815bfb0000c0803802f03000700800c5b020310806620502c00a808074b9000d2c811609f44801da0c7e8c00280baa44005408158c300231c801a8eb118001c0808a19000b708012,
  0x80187101253480720806221015198803c080009dafb2d080240801a350227b8800e14ebd400040804d0503e28c801a08000ef0190d0801002ffd0000c080365900aa58805a1f5774000ccd2624001a0239d8003c0800af10242c0803a08093e5006fb48020037e4c0018080089b009be4803006b7ac00ca080031d012bb8813a7d9b8403acadb884005a01a62800b4c2658002c00f8900001c080fc43002c88805a08014b7003b4c80300f827400ea08000e544d5a080920801f5100281c801608a39000261ab61c00063ca7680046024024008c3e1e0c003a0635a0000c260448001a254324008208044f9018ab0805008013d5013d30800c03186801f20fc3dc00b409601400ee080009708001330230110072080136903e39481460801aff003f808072080319f01388c809c0800ddb012fbc8066080386f0031d8830005a2d80042,
  0x80028100aca4803808527ad000184803c02773400462c6ec8026c0800649a9e13080100804297000cf0803c0829c230009a8800e0800dd30035bc804801d54c002808050a1001284802637d6f00040080788b002370811408002590f88c8801e0804679000894800203d978007c080373f01a0d0802c20d3b8000605c8ac00060800c9d56504080120806629001bec802e08017c921e040818c0804c1b00115881922c9f1c020a03531001ca04c01c004c0802065063dd4802008368ab000794803608008e100d38880100841dd700007880d40800f170070f0803009ac90000a2cc4b4001408000c10800515019d5d00460800a1363f76880141ef28000ae05f24c021608021850021f88046068e4400140a00840040080bedb0057fc801e08122f90005e8806e0954f40064080015d02dc0c8030be67ac014008001c1217ce48282080560b0011008262d87704004ea48260005a,
  0x2aa1c000a0800755003fc080860801a6b0257b4801037341c0144080371b000f5481d61ca0e0007e33ebf4007c080032900bf1c8080213efc001c08001754bea24805a0807eeb000780803203fa84004e080236302b28080dc08000b3080018502f17902720810e53000e1480240806f4d0004c4800a08008c300214880020801ae3000a8480160807d450025c8807e0572c40014ba384400b208049e7014c10800eb5f33400060808c6f0002788096080008308001c9055e8d00ea08001a313485881b631fccc017408057af005c14803a080014bc19da080666aa28c000c080052f0173c4802608003ad007e50801008f8d65000030809206862c002808002b3009414802cc856240034080016f04f77c8066086c10007e774f5400a28c4e7001b817fb600270080890b00440080221000011100001f32a0fd00142d5eb4000a0800329009a8080961a39dc0018081c5a30000cc800c0d640400a8,
  0x20c46000360e4f54002a08002a16d7d60805008031c701fb8080b21631c4002c503f14016693c76801940800aed075370803611a28c008808005170112d4806009aa4c003e0801b230032d8800a080094d002b2c801a0eb01000040800071091ba881680823323000e28844c0800d55122120811a08733270000ac80583a86b4003c0800853024ef4801a08013af003c108024689248008a759344005208001fd04c170801e08169b1000534802440095c0032080004708003131a042900cc57d63001e008162350002f0800608007cf01714c808208003f1410280803c08001af013038801eca3f1400786d743c005010b72400220800269017a788078080085f0064f880b00806ff700d138801c08000ef04e7b0802a03870c00aa0801ec500a708809a2aca14020608007f70869c882f8027dc800240801997009390800c01bbe80008080040f6182c8801e08018351b03d4800c,
  0x8030cb032b9c82be080a87d0002008244080289f00a8188062080021d119a44801c08000590800095235add004e0801675004b60807808003d10eb2f0802008024cb013510814eaeadc4000863b324000a22c8f0003e080004f080078b02e33d003a1b2700001208000d308000ef7d876500260800305054d90800408001df0449288026080022d011314801817f5c4002206f58800420c1f2c0072080184303cde08054080146b07c66881280802135007fb8818602ccbc01da4806c801b008002dd01db18819e8534bc0006480000290f7cac01c1bab780012084eac30001a480020987ea7000020800a25389c002a01b8e80006080002b122d84801e086a35d0000f08054080c979000558803208002ef01b334812a923850002a02c19c00180802eeb00207c810e0800f43002010823062551001b008006ad01793080700e9f100062238c64002804ac0400362ac990006e110c5c000a,
  0x80691701509c803202a1f0003c0803d97000c2880360890b1500001c8010080277f00d5b4800e088fd000fc06eed801202eaae8024408007370045f0800e03607c000c01c75400a0080060d004794803208003370c12b880ee059454006e02930000a001d640005c0802c9f035d58804c0afd70003204d42c000c08140530004cc801008068e10002dc80240800565046ca480180801fe100f4d4805c080215b007ea4809008005e7006c648100b7654c000c08011a700bcdc829611f740013002f22000e0080109105ab60809c05238800060801b3b004bbc80040810dcb002ba4804208001bb018ff0804e80b3ec0014080e23d00025c81b6084503b000460815c0804e95016018803c7d9d7000900801c4b0198b080ee06822c004a08002691542208022082715d0000cc801e0676200092080615b002b64802208001c125ff68802a41eca4000c080472f00101480c8,
  0x800a4902148080260342d400c4075f2400320426c8005e080032b1989b4843e1a54700024046668000211aa34009617dcf8002858d26800aa08ccd07000074805208012df0028b081f40a86843000008812a0805e39006d4480c805d6f4000c01b40c004201af6800280f61f8008c08001b701108080580801d1b187dd080200800a97002350801c102888000208000e50100f4806601aa88002e0801b5500381c80920f6698021c0803c1101435080b808bc72f00006080d2082ca1d0003cc81ec4e94a4006c082634d000f6c803e0b5bd0019008000e501ec3080d20759cc00966c642000a80cd2f0007e08013670027e4809e470cd80012080006d03d0048030081666d0002ec802a080013707814080120332740064080068302166c809806a43c003008a7e4b0000d48022080018d0bf58080b605e3cc0024080085d01183c807c,
  0x800989001f1c80581445c4007808253670001a4801e08471050000f080080800313004840803c319d4800060801223003664800a02fd480072080f50b0004bc80329b52e0000608018d100b794805403de4c002808004e101cf8c802a082cd23000ac880a439d04000ba08000b301fbbc800a08005515185388014034c10000a0b6d3c001225c0f8003808002590800623007b69006a0804b2500e6dc808602dae8004e0212cc071e0800125080039700d23100c24112cc005e020250000204f474003a0801b9d0476888096080092f0020c4803c08062a500c2948012086dd950000f0803e080041b0a129480160800a211591c8802410000495bb6c080144d6ea800223e70fc0006c5d528001e0819e7d00173480aa080984100da988040080017b022d28800e08003e5014dec80180802273032e0c801008012290183fc80061122c00006081387f0034448002a2f9b0002408150fd0000e88034,
  0x8001df422b5082eacbd7c403900800469da3a7c805208041f9006198804808004e111b2a8800808021b3000c2880f60a56c4000c0806c2900062c8004087a4b90000248042080017f07e5b8810e081518d00012c801e0806c97001590804e01e60c00320818be300125080fa0802ba500093c80508b0f7c000c34e43c0052081bf8b0019e0801401c8580028080630500ece880263a35a4000aad4558016a0800b890053a4835e089c36b00004883c80804fa900233880d2080015108001b1053b85007e08005bf0224d880221332e4003c5197a40012080018d08001df0151f900141c5200002808038dd020df0800e0be274001c1102d400263dab3000520916245000024802a782c28000e080181d254f248070742584008a080571f0026888020033bf8002208030c7006b348050491eb40018080061700b65c81e48d845400ba080dcdf00286886182f3808000cbeccb00002,
  0x8424c1000110801808b5219000020800a08000494ea044803808316750001b480287bd524001ad11608003a0800a5706f564808a06eeb000485b2d80044408031d5005dd881443e8590010e080099b020a5480a43f6a64001e1480d0006c04562800042ad590001408002510800617007ee900180206f8002a0800ffb07b32c8012168ee00024043f8800bec2481c00080800de5001ad4800c0803f79000544804e0800fe9005cd880c404e090001e16467c011008a53fd0000dc8030085c3e70000a4802e0813427002988800808015b5003a78801c080038b0bdc9080e60b4dac024c080b21f001844812408003fb0084e4802c0bb135f000004810029e26c00180801a9308757c8026032db00028080015d0509a0805a09fd74001a080aef50003b8800c0800dbd0c832080220801777035b8c800e0803761005180801808017c9014890801c08000e9282eb8801e088eb5300003c8066,
  0x2f50800080804159001178804008003051004888104291230032a9de03400a2080397d003248807e089bfc001c080e78900642c802a080016f009ab0805a0e2e3c009808003cb03448480280d34040062294488003a0803a2b000f24809008001f705fe4480200801e0704bf4c82d0a2f3c400dc0e9e8c008608002ab0596c0800a02a8040042080091d429eb88036080d169000144803862183c001284ef9800100801fd30012d8801e0800b2900276c8006080042d00f54080060a9434005408009490158ac8054095aa3900000c801e080010d0358c881140801e89000a8082d810d41000ca08014b72c510480f80c15dc00341e5a8400060fb298002a163a7c0002080041b387580805a23ed1400120800fd10017f88016286e6c005414540400aa0800191838e80809c074e18001c08011810028b0800208103ed003424800a08001b108001df04bb590194,
  0x80325d001a4c841a08ae463000030801a0802a8b029ffc804208a9ae900002880120671fc002e491f2800060801f990070bc80083e1824004c0f66b4004a22c3f000188f32600006350efc00060668f800580bca18008a0cdf1400143e83fc001c080198100ed0c806e0a7c1db000008807c340dd0016a081fa5f0003ec80820800ed1133d588050080102b003a18801001cea80044a1599000403ddd900008067160006c466ca800f001d9f804500875023000098810007b168007408002dd013820801808070330075b0806406b478000c3a4490003632b74c0006080044f5abb0880140801e17000d70800408021c70007388044035ce000606042e000165436fc000c0e7ffc0024080015b0984b4810e080027708008ad006ee90002359ecc01669e16d801c80807735001de88014c115d000c4,
  0x42e8800066f9c0c004225f1e800320810993004574810c0256bc0018b30334006e0802a650b6b4080160800595009f54800e418d7800705ee7c8000c08023e30f240080e4034e180020048e08016008039ef0014b8826c080ce000240800959004f8880163e9b5c00449d2b14001c5df90c00180817015001f5c8006089820300003080482b25a0002a4140e4004e0800dfd4236f08036300f24001a080085f0365b0801c08079d50056e8812c0800f0b011ac082040805b3d007d58821681d05c005406834c002608bc26d000028803607afa40012072aa800a808dd88009a08017f30ee7c4801408008bf00e1ac809a080007f080009507204900320806ac100040c8010170a3c000e08096fd00054880661bd15400b40812ddf00152c81443691dc00220c8ec800de9bb824005a08054490008e8806e03a69c01fc,
  0x2a6300612089f737000024803047f5a4000eb2ee500012080008b0df6b4806c0800f25005bf4800a213360002608090b9000e3c809c082e01b00014c803608266f30006d08018297dc0006601a2040060080169f0f44848012080081502b9f0807e080e431006574800a08000472e98008006080078d0abc84800e080f96d003c8880b23be9a4001a080055d01bac0802a0815a0d0027ec8046080295d01cb60800e11ffa4000a0800cf1075ed08024080093501e4388008080136d000d7881120800233007af4805c085567b000214800607c6f000540800107014d68801295538401547a4384003e080008308003f103b20101960806a2b014ba481b8080aa3500114480ca10683000020807a69012be4800608061130044c0801608007c9347ebc805039cddc001c0802a0105ce2c800854d664002a085d659000208804808f438001c1a06d0005c0800905080e18843e02be4c000c08007790028b48076,
  0x4e78c000e0a88f1d000008809070de58002a01b224008208000b508232080120800a93aebe2c8006022c50008c0802329004228803a080065300cffc8014080044500ab5c8006082f4cd00013080160804b43022bb480205f37a400640806c9b00069c8020081618300016480060800053145eb0802808053830009608030080004708000c7571bc1007e0800c7706044484d408441d900003c80300a6e59700000c8516053bb0000c12f4c8002008045a3000b988030570dd80096080a8e5001e74802479442c001803770c00064c8658001008016d3003288801402dca0001215aeec002e08002cf080031d0128a1000e294afc0060080011908001610e438d0022d899c000080801a8700c8508076085458f0001bc809208327d70002208024080181d099638801802396800060cd334003c03acdc00f01a98fc005202dba0003c10e01800d8080538f02d588800e0805cc90013fc80a6,
  0x3409c006008017e9037ad4803608003c7003b188042080061f002cd480c4040134009c080d0990001a4803c080127d0073148002080101f003c08804c94d580004a0801cf90008bc80e23065b8005631c49c00220652680014ac2b300006097592d00002c805a08008710a03d080400800745004c50820a0b877c02a031a88c02b80801c19004f5c805c08145cf000d848018032a5c001c64fd4c0062080ca39000118800c5ae350002a4ba5a40028081614700060c8050082543f0003c4803038c11c0046071fa0003c08029f303c37880261266140028038d9c003c08030b900fb04807abca860007e08152d70000f48084080828500814c80f036b80c01ce080aa4d0002e080280800827127710804e080074b566454801e08202c30002588054b508f0022470f76803ae0801e4f09d78c80b808001a508001cf03387d002408005c95ffcf48018080baf1000dbc8048,
  0x80797301a288800c2cd290000a1fc8fc00060802e57004470807204fd6400063de5a000180743700012109e6c00060806f0d010200800c0800aab011c888012080052707c0d4801e08011692f9a488024080043f035dc0809c0802ae30007f880b603bddc0094043b84007a082d17500008080606b9740014410c47802380808321001ba88122080472f000ba4800a099ed00036080011b0646d480600870ef100003c801e0800d816094388054132a2005468b8a8c001a080033d0164e0802a080074b00e41c800c0804193000484800a080006508001eb090c61000e08b53400222bf14000080e74f000040f79080044a88260001ca0be28001e080055701278c804e080021d01d670801e08f31c00020800d8b05f4b08084088c8450000b8824408000b503aa408218080032b011cf0803603acf40148080035902592c806e08011270013d8801c21450000fe,
  0x8846c1000120804a080010f08004430354ed001e08000f13893b0802a062c3c00780802d4300053c8030091e0400240292cc002e08022db0082c8850a09333c0032081ac0f000370807008000ef080045d016951009e022d6c003608719dd0000388006166bc4001c805e24001a0800dc90090508022080259d0006b480200827c9d00008c80123128a8007ccba8100042337ca4002005a1f40016687e4000a82ed9700002080521f00172c800608002c5019a2080d2642494004208015d7128f08800409579970000308014b47388022215e69c0054188b0400340801567000ce4808603cf6806a20aca14000a435510001a1e911c004c08077f9000d2c80420800011080004f276001000c0802e39003c18803e0800eef00961c802472310c00c608010f300cf98802293c00c004e037938003601fb54003004ea2c001e0800b030086d08014,
  0xd1fc2c001c26d68400062ee6d80026d4c474016620000037728608084025d580044080002f080017bba383100220689dc007408078e50076fc8174ce0e7c02da080fabb004b48800601a57400aa080063d0196a8803c084b4870001f0816820582000040800f9508ef688030080066536eef8804a08124790042d4801808086e90086b48006080046903ad988094066240001e086b63500009c800c0800d8700629480121347a802fa4dc964001a083787d0000a0800c0873547000058807e083a549000164803c04a854008803d7dc000806aa8c001046164c005a06eb20005684424c013c08001150f666c825a080ffd9005ba8811e021ec401260801a11001bc08062080972b00076c80822bf18800020801cb7002ad4802a499d60002209d87d100000c800608028f700063080727dedc4003204860800e84340b8006c1da6600240,
  0x801639005a0c8032080143b08df108090025f7000b456c8580066025de4008a124a4800a6080043f0d1274801ed1e920001a080098f0019cc825808001f30093c4826a0df16800820cdc2c0006082f19500040880020803a1f0161d48076080045d00c7688086080743f00112c80b208001cf0f34f8806615b0dc00bcc07a24000c210f14004c11562c00420801a7d004140805a08dfcfd000024801a08046cf0004888118080019108001af02c8f90002080121d001154803a0800e09033450801804518001200710400212080d4e70006d4802408014e700307c800a1989c0008c0b4fe7d00000880040800377248b20802a0527340068082801500014c802803e52c0390036eac004805004c0032080025700cb08800c083313300010080540802cef010fd881141b131000420802c41037f6481367128c00008080008908003cb0278f1004808004eb6de7a080c60de71c000c,
  0x80310900915c80aa0803899001190804208236710000bc80281da0b400241840d4000e0800ceb0073d88040032fe8006e0a225c001808014750011b480122ac218002248c6e4008a231d50007a01c0e40022cbb6f800020806d0d000334802808000e3049c8c8044095b84f00001c80ae08008dd0086e0802e080009777862c802403eebc00cc052fd4003608008bd00c2288008080cdf1001798800a08008410032dc80c8080055739727c803003b3ec004c04268401da08167ef0000a884740800dff3a6b30808408004271467488048080a58b007ea880260800e4b38d0ec801e0b3bf0002a32ffbc002e080005308000b502ee61002c67ba280006080094d33911c802464807400460801dd702917880b008006ad7b5ae88028481548003c080007121d6808020064240002408013190053d8807e0236140030080b7350061cc8124158eec007e071c280012,
  0x83ded3000438806808000c5012ff8800a0930c6100000c80140486f4000a0802209001998805408014992fb3808002080089f025094803c08013690022248004080055100312c80a4080364f0048a480340d0a34000206e698008a08015430bfbe4803a0804787000e40802a203244006c2fdb34002a08010bb004ec0803008001250bc76080e608121e1000574857c08548c50000ac805808047c300074480360802a6d00060080e6235774000a7ea6e000261d434400b20595b0006e01994c019e5e221800d053866800200816b1d000518801c35db4000120224ac00122fa1c8000e080120d00484c80101e3504000e08017ff051ca080660319dc005e080002f05734880740268d00004136038000e08001750c27448010907e0c009c08e0ec008a0804369027c60807e08055fd004a9481b8053b6400400a8443100000c85780234140010,
  0x80cf550023248082080102104e618809e0233fc00300241ac000a08000b3033b28800c0804ce1000a5080ae2b7c7c004a0804f810025a0807008000c111f1c0806e080fe4b002abc808e08007cf011ad8801e08105bb0008f4810e27f210001434a248000c1125d000040bdc78001e5843c40024080134300411c803031eaec00383a57e4000c0800a7b01f69480960b99b002d408008f5132af880300800a57002598847021dd48014408000e906f8e0800a06fc6c001a08133690004b88018086d31b0000b8803c0a1d00d000010804808001f7009ee080100807cdb003480800201a024005222dc58001e03c80400120803e87028f38801203f714004e080fa25001ea8801a0803581002af480280803383000a2c805601fd38000a080279500119480860853aa9000068806a0a3c14002c372034016808081df00045485640800c5b00165480040802c3900a05c802a,
  0x829de300084084020942f7500000c8372080227f066738800c08003130bd0c0801405436800dc5de0a0002008778b500002080120801639008bac800c08000c720babc80720800cb3766d00804c25bcd800502900f8002808003d701c42880920804f9102150c80347e08ac00380c575c006017209400068b05100082080011508003e50430bd00120545e80042080057715689480620800565004040801e1c3094000608056ff0190e880060c3d3c009608021e90482c0805416cc88001802e28800e41f73e0021c08010b103e6988108080243d0164788190b92398045283adc4005203d6500006081516100014480245954dc001e465060000608009d923d00c804898d204003c080065500d014801a03ef780016080d603000d5c804e0554d000320803703000c14802e0601b0008608001eb00c1cc80420801e4d003f80800a21996c0008,
  0x800233017fcc805405a7cc00ca21682801ca08001b1080043f01cc6d0048080009d706f6c805e08606bf0000a8802029e9d800180800f2500ffb880040800c250013e08002082a353000514805e07bae0001a080599f00d5d4802208006fb038148803ccd6f500054080467f00643880063f24540060042234003e50b8800102080425b00062c8070080011508003fd02e80d064208481c30000d8800608a619500003c805a0812ca100403880b40803605000690808c08005d5126f8880300800be1040d488040080065b021ac88002114b84000a080a10b00c0608054990258000e0800b8d009fd4804e0815787000c8080363f27f400540800aa904cdfc8034080007f08000b5904df5000e08004cd003608808a0813967000f948010080008b0c0f5480de05746800086ce7f8002a08002ab022894809a080028d00f360802609e4ac005806b814004e0271680038d386e8001c7de320002a0800cfb8659bc80c6,
  0x10546800241294b0000c30d7e800a22780dc00620800b3f015ef0865e0e4da4002601bd4800040800f1749ce00800208002ef0e695c80060bf59000120981ec00040804ed70189248042102e4000480800175b17bf0801208076b700fb94802008136210008fc801c08018b3006594809c080040700d8b4805a0803cdd0257e880260bbed4003c0800a31024d9480be76ee280030080094f00fd988026080074f002e0c80fc0fe77c0004082e34300053480141901b4004e0800493a4361880ca6c809403bc081246d0003d4800a0801e89002508802a0a386c000208028d5006500807608001a508001f304067500060800313080033d00a81900721847c400740805a0101676c80d60801f01003030802a08a60c006e080018d0d4ba08202b053d402360804a7d001b708054175ad8000a087a0e700006c800c0800b03007e54802008026d5011fd4804e696f40009408023bf0031c88032,
  0x8001eb08002a501e1f5000a0800b1103d1d0802c08006ad01734880d609f32f500000c80060800083096300803c689898001a0800c5f16dd3480760801c3d005298806e404bac00281f5e7c000c9b77ec00140804c670085ac800c08000e501ebfc80d208013673830c08048080025100a9d0805808000473477008236081212500019c8312080095506133084b605738c000c080663100919c800c09f01c003a0800cf105e9e0801e08056b100888c802a080cd9f000450802408000e3080020b03dba9002a154344002a032b200026080c25300030480160678a8001e178fd40008082bac90001dc80640d3bcc0008197e04002a04237000106c6d500006173ed400060397380020080012500e428803008083dd00020880040804de100ba308030081dfd70002708066080033d0838d4803cdbd7340078066ec4001804035c000c08048b900990c800c020cf4009cd1d3240036,
  0x8002ab082e00806609810c0002615fb0011a22cccc001808004c102291c805e2c6d90000808000c108005ad01360101c02b9380066208023e306fe24804c08ea0ad0000248018062784002608002ab0944088004090d2000120800397494844800808058d500060480822a86b8003008015cd07342880483528480048080127300f228803e87b9fc00245f846c004608000fb080017b00ef89001e2c8a94004408013af0111c480c008aafe700006480760803f3b002f88801a08000ad08000d3064afd005e08007270027488038080015100f418804e0802ddf0054d4802a1873b8005a14c6ec004208046e5013e208034084d0dd0000d8809808004bd005978851a080003d08000a33902c5000e0857f0100006880062e2e44009401cb54002c08465170000bc81ae08085d3002f10802608005ab0100548064080061f49b4d480ae085460100012081089f9870001408077f900ecc8803c082ffa70004d0801802d1c0004e,
  0x800cb50079ac802e08011e70d33b0815601e51c0038cdb6c40024b6e6ac000460ddac000e0800e1d03eb58807e1b106402680802eb1023f9482a80538dc00400801357006f6c807a528b1800720819dff0020d48076088cc11000048803e08141d3000314821cad8bac00880801223058d0480440800755b68e5c80342bde14005008006ad3e894c801c01ebac00140b81997000004805e035fb80092080204d000db4803408305530004ec80128cda380024080e357000240804e0816d750008f480080806db701444c806408025430186b481d60894c210000a083d639e88c0080080024103488c80180804f2500ca84802408053f300364c8030070e7400823abca80006b70b94006e069890004008001910ce97080744820f800365ce7440010080141b0af254803608041770178b080720801d3505ffc4801a080378d0011488046080011b080013707293d007403c4340022,
  0x553f0001003cc90000646a6f4001408f23c008e08004cd005940800c081505f001bd88032081ab8b001ed4804e080051b006548800a0803c6500779480840828e2f00006c8060080134500954c80185147ac004e0801b3b000900805a0805cc30272c4807a9e0f380148080cb3b0004c8800208065ad002f248018031bf4015a080019101d8e08018063750001a1ed0e4001c080006d15251480800800aa9004e5c807203e3e0014a080b13100655c82c40800061025b64800a18bfd0001e335844002408001a308002bd009175003816a4dc0046080de29004b9080e008915000167315a4005a028f5000803fcc500004080173303406880bc02a170010208239a500010c82b608020330454e080b008018550284c080160833f910005dc80200fe504001c0801e710120fc800e0815d37000100804e103cdc001c0806dcd000fb4802a024558009c0ba2a0001a,
  0x807f7900022c805808002ef88863c80e6080074f00c14880be1cb114002c08026b300443c800408000bf048144807a5f38b800e808003cb080065500691902460805ced01698c801a1ecff8000a091c44001408002ab1083bc801e08007d3055780805408015b5106748802808e21801fa0c1e1c00be08222d3001068813a0800175daddcc8088080009708000bf0659650302080092f012250801e0805117000514800c5cb88c002e272b2000060846c2d0000cc80620a1c85f0000108066080060d0f257c8094080074f004a94807824bafc008a0800053075288801211a03c002a0800d130169e0802a3ced540008082fc9500071c801208ef17f000058802a03a714009a0269100026080aeb900112c803c941d8c0096080206500196080100385800056220234013e080716900734881c275d4fc0528c911b4001c02cf4c0066080078b023580809608034630008948012080009708000d31a66710080,
  0x8009430044d88018080aefd00272880460800e5710c38c800e4d8180004208001af014054803c8bba54003c1c2ff4006a123618010e198b04012818ddb4001e0ca99000a0080015d0112b0800e080539500160c804e0809fc7000218807e2d6ddc00a0081302b0004bc811a08012cd3e893881f45f71c00018087ca11000130805e068154008cb63d7c0216080023b033dd080d017ff700008080214114fce080400803ec30008a080500800cfb0f89c0805808002651aed7080480801c5502c70080c002bc800012234aa4014008013690037c48042066da8008e08000ad080025f0f44ad00aa03a9a8005208008bd0d65b4800804c00400588c28cc014403d104011601f090000a02628c0062058ce8041408005ab0330b080300800c5b01fe50806c621d28002e08015c50026f4804e02b320004225faac00927454f80012,
  0x8000ef020940800e080065b019aa480900803dc900f97c802e399df800140f08800046080574d00221480428f8d10006801b220006a0802359001194808c08102290000dc8028080872f000654805c04a00c011a05300800dc982a40004208001fd02277c804e08010031531e080d4d5db5800704f612801320445a4006e0814dcd000e188028081056700013881280800b99017308812c08014a10023208076143d9c01ca0800d217c4f208022080049379e69c80245ed01c006808009e30017e48012081647500022080b4141fc80070080205102b99880c23e657c00b808005e708e23c82d017379c00200464cc004c05cea40018080092300572480d802fd3c0032048508001601eef400bc0acc24003003c6ec0018080243d002dd48034080006508000b509d795002c102a9c00fa080013d085800823407cba8001a083f26300013c8006,
  0x7cd94019808bbaff00009c800208003d710d6f0801c16aad8003c08007cf008d00802c0cf8a8002e0800101080051b01c6bd01fa0805f47001b6880a89f19a804b60800335065a3480a2082835d0007a8805e081941b00042c805408138ef00014480020824fdd00019080120801ab10165f4803408004e188e474803c041334007206430800307eb62800260525bc0054080fe05001b2c8022c61950006803ba2000e202ee9c001804011c002608001eb0082a080040801e95000ee880b008013430298888070080295d00c7f88110080044926caf8806408055b700033080ea162c3c032a1a6da8019e08491810001ec804208009a93464b8801a08003c702902480ba08000c708001a3015d610016080878f00066c801a642f400042097c54007e08046df00974080de08015bb0019e48064155424008c04dc8c0142080bd19000360828437c2080078080cf5f008068802a0f364c000a,
  0xcf790004c019d58009c080099b0039c0808c17af8800120803a3100af84806a6de69000200fb770001e08017630114a4818a85a76000c8275b1001e408001f308003b3029bc90326093eb402b00801ad701023c801a3ccef80054a4a5c0001e0816e7100032c804608002650800337006859002a08002b3018d5c8012732d80001e022fd400200812d9d0002a48012080b587002ae0802e080340f00066c80320800557027460803c0993e8000409c120008a0800a6140fac4806e0205d0021c0813d510000c8808209773402580496ec00300803d1b00507c84160ac47800a00813c43002778805aaa52cc00b4094628d00000c800e01d3c000427338d40022081378005a079e54000c081caa5000294802002fa4c0006718160000408002572ba5c880749af5d00018a00340001e03ba64003034aecc00a0,
  0x9d1e30001207fc3400281d7a740050080067900df3c800c9dafbc002a0800577136670801c8168e8002008012b9001d98804e0800607004754805e080b70d000ea0814a90a3ec024e0804d83008bd080962ab9cc01fc02462400560801e1302032080c00415a0004808143d70002f0801608017950b62a4809c08001b1077664803208625450000288016080077906963c803019baa4005443ebc400960800dc70102a880560f869c01660812a85000390806820c4e000240ddb18002e080626500321c81ac080130d003c1c801003e22c056a080136d051e70801a0800c2503df0480400803d19005d5480080804dfb0004ac801c0800ffb00927c8068081d4ad00010c8006056068001c08001910b706080062bd754008a08000c50800161235081001e4eef34001a2d3fb0007008017090020d0803c087b15d000078802c0801279018da0803037fd00005a048d4c001e,
  0x80399501011c808a059670003808012df042500803c08001376944d88012063fa4002e08004e108be78807206374400088f7e74003a080014b00dfe0802408098c900028880c2082e96700010c80420802af100f1f081fe53ecfc009a082731d00006080184cacd000500cca30005208012230010ec803c0af674004431546c003c0474a400e4b3d29c02203d21bc00ae4c41f0012208096a900ecbc8106019c8000cc080118d0a0368800815fe1800301b09b8001620ac8400300d0fd400140c394c00580808ad70007a480143a52d4001608000430fdd408036230814016808020330006e48026080027703f068801e080cff10001c4801e081fd41000c40801226f94400a20ac70800c45c12d002e8080008901ce00803e088904d00005c800a08057a9007890804e039624004229e590028a62ad1c0066,
  0x826d5300009c80309466bc002a0805cdd0010b080600802267114270804a08009771ec0ec800608005d500bbd080360d379c00100851ea700003c801208016b51f5f008042080926b0011dc808608011a70021b083ca0a4264500000c809610d25003c20d846400183baf8c002ec08be0001e08040250006cc8080081656b001474801008023ad000d4480420801229005dc080360cd8b4002c0c7a611000004816e0800cc701e760808a084aea5000074800c0377ec0006080327700b4288012080a5c10012a48052080317f001860800c01ebe8001a8d40cc0052b63af000482a3c600014080031d06e0a8805208010c1087c2480e602f948020e222c8400440855a0b000034802a0651d000044d03580006080006b08b344802009a03c00de080015b048a0080044dbe48002408036ad0332d08092a0846c0450056ca401a2038268000c0655b00006,
  0x801cf9000b1c80140613ac004c01a424004808012c1042dec8032198ca0013801f6f000f64bcfc4008e475428001e0801297001284803208003a181bcf880a8024878000a080849100cad4805a0802ff90005d0802c1000011af8068805a1e526400a0054abc00600eb77c02300311bc03cc08001c900f97480160bde40007808005990162f080601eed9000602cc370000621087c00080800be10038fc802e08182c50000d8804e09d077f00000c80600802e8500af748002045e480022269ba40042080016f025530805a0436d40032080e46d004088806408003733eb110806208001d302d90480520828205000348806c08035b706585080180802735018660800610503c00560809413001a788054080033702d8008046081e15d00039c8036553f380006d839cc0014098ffc002403016c0040034344000c6523a40018,
  0x80061756fbb080b40801f0101a5988032080b3930008bc800408005a7004f2c802a170a78001a38b18400300659bc001608001615c9478800ec852c4007c080115f007c14804a417c80001e17a244001c0800b11963e1c80aa0813373000de88078256138001c08025ab0067b0809c080010d08001990aeeb9001acfb76400341d238c003c08007731f2f9c80984194dc0054146bfc01da08001d3019c2882d011d5a805444825b000181cad600026069374000608002599b52e8802808036b902bd28801a022bbc001019d6c4000c2a17f4005608032590272608040080060d8e3fe0804208412c003601d6d0003015063000080b0ec000406399c00056080cc2300013480ae04728800520802add000fcc800e0310b8006a080364f01f9ec80860ffa580100086508026c0800175014740800a086e2c006c,
  0xb0108007c0cabf000080812c250002c080b40ae3980190080024b00a96880148b19f0001608002690185f4800808091bb00432480060355b8002808bad13000048800e0800cb50b4134802e080017508d60080788f36100090060c90005c08007bb050df883ac10002f9007b6080e60bdabd300000481a808089cf0007ec81a608001b190c298801608002cf069b34802acea2b8006e69bb4c00360801615002ff0801e7421bc0046080016f015438800275a3b4005208001a308694080022a0eec0046080bfdd0014d08018080328d00cd8080420d362c0008080c51b00520c80060800293018d6080062dfacc0064658b9c00240659dc01c4c91f0c01cc0801c8d006ec482f044f77c0286196ab8001403629000362f681c004e08169d30010a8800c0800133014ad080100800f17647df0802c080bfb9005048805e080365901adfc807208007b55632088024,
  0x80049300ab44840808851f30000ec80181d38e40048082ad4900008c803401a4e400a20802875006a08800698e554004a0800259026b48800408071330007b080020800463025684800a5dc70800360224f4001802cc64001804a85c001a08017b90febd88088080092b003d08800e081d471000284805e0819991000750812008e350007808045f50007808002049e74002a01bbd8003a1bd85400b008168d10011fc809a05b6e000840445c80276080dc9f0059dc822e080566b005a90825a08027b90435ac807e03cfa000b2080039701b48c800e020860002e08007cd26f16c802a0802ba3003b108002b779b40012,
]

theorem S0 : RSFrame.seg 52065210000000 52065210997742 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500410514410514514114504114510514514514555554114515154115514415514514555545515455555554510455555455515555555515555555555555555551555555555555555555555555555555555555555555555555555555555555555551555555555555555554555555555555555555555555555555551555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065209991808 0x0 D0 7582 = true := by decide +kernel

theorem F : RSFrame.finOK 52065210000000 52065211000000 52065210997742 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500410514410514514114504114510514514514555554114515154115514415514514555545515455555554510455555455515555555515555555555555555551555555555555555555555555555555555555555555555555555555555555555551555555555555555554555555555555555555555555555555551555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065210 * 1000000 ≤ n → n < 52065211 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065210000000 52065209991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065210 <= b) (hhi : b < 52065211) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065210 52065211 RSData.cov b hb hlo hhi
