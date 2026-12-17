-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065430
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:07:10.00795+00:00
-- url     : https://prove2.me/submissions/63bc35db-6449-4f13-8522-2e9ef6db1d1b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065430. Every even n in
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
  0xd67ec00460cb9100066d4958c007208000896a48e080240ca36800080bb4a8018c0800ae701b0108144080538300038881420806703008ba48068389e8400700803e110179948012080fb170027f0801a1a4bec00100800593043d64803608003136296108012081a9f90000cc8002213c5800360a75cc00ae107860009c023df800ac086bdf10000f080c60802e01000d44843808996df0000cc82c60801d350043b88042033dfc003608034af027aa8808e0800209006c84802a9301080014193c40000a05703c00308c8d0400180770f4004e080051b8ffd00808c0832957000098807e080235900069480100cb34c000e09da3f700001080060802ff900e75c807ea4efe8002887b65800020805ae5000394801e01d648000a080002f08000e90667d50012131820000e0800e2f00c91c805a24ebf0001030efd0006c042ee81610,
  0x8227800120888ee500003c80087f760c013208004a3023890803c4b19e80204080087100f7d083d60a0835100000c800804c1e4002208114b9001cb0806e02c6e4001e038908001c069a20000c0efa480030080017508001d3052219000208057ef011a2c802808002510914f4800ec138f80096080094d0177bc8016597720000e0dfa6c0046080091d00ab48803603e694005a08000c508005a70213d90092051c2c00460d867800306b56c8001a080206501c0c4805a0417e000241214f800fa03dac4027c0800779004fec80c608005fb01d220803e3575b4003608c308004c08009e30e6fa080a208001cd0afd7c80c60807d9f0002d083ae08109930000e4802a21ada0001e08040a3000c54801a0219d000366ecc540006080188f08c708806c08000a7080011b01bc210042242abc002408000b50553fc80180800a1f00214480cc9556540018,
  0x8003734c69b080b4112c980002080e37d002f448052081fd2700024080500809fb3000ca0804c07f57804340800f53007d60805e080024b00e78480cc1d15ac00b040dd34003498d474003e0818739000178800c08006f1238c7080042c8a28000c08000430476d08002b14114000608b7c0002a08003d13d5e3c809634364000843b82080070080026b080041b019a890012080040f081e1c807408000e908001511396cd002a080011b04035880a2083b13d00028480d80804fcf00043c816c20cc34061e0859b000f60807a2d002394807e69958800626df1d400240800ce305128c8018080e42b00019c80167c4ca0002c080b131000c68801208006f7011e6c801e0a212e1000008801c080f02b000ff0806208010f1001954800c080649f020ddc801e08004cd0a49488016080c5770001ec801e08578ab000150803894c54000700803d6f000d2080fc03e0e800620457cc020a149c500064,
  0x398b80044080706300aa6080762af7ec00a8b6156400420855ed70002a0806c1f0c080024080009d080016f054b41006e080032b0800599009a6500100813bbf0027e4807e42cc78002a02e41c003014f514006208001fd00c050800601a83c00ba0800a930151d08094100001dd7d8e88038080595d018608803c08004c702bf4080280db87000540e2f98009c45a350031e69720c0024091ee401500800d1f0b32ec80f60800067029b808012061c5c001408132eb00357480ba0e2240000a080296f078f848350acf78c00100800dd34d654480320ecb28003608250f700038c803404d40c00aa08004c11677a080280b65b0006208024c509053c801e08043070179508060083bd4f0004d0806008009d901a65080d228b53c021a0805a670002e880060800679175be4804a08144ad00026880100b78e8008c12bc6000e208037490140c48120080015106ebbc8006,
  0x800e27012afc80640816a7700030c8266050d2800640272a0004253e56c0044080042506203c8022158a90001408151150033f88042189cec00289e754c000c080007f08001370d10c5005c774004007002442c044c022ea40256080041b22032080488c48100038081531d000aa080cc1138d8006cb79c50001c0813faf0007f88026083e9e90005bc80281c7f34003c021bac0018080010d02172c80421c37d00054080faed001878802a24513c003c0804423004e6c8044080eadf0022fc8030080ca3700535c807608017e900e598800238093c00120801391004b808046260a54003807918c006a0807ced000c308012080026523ee5480d4080742d0020bc800c080098506cc44802e2367f00038080006b0559008036082234f000074800a5db2800020080020901dec08034080397d03c7c8820608004b1057fbc82a00805c87000d7c80d8080079f03061c815a,
  0x860da500002881d408208e50002208216080195b007d6c811e0801d6900a0388006084f9ff0003b48012080d5770022c880141056a000160800107664f44803808007eb241f1c8030180e6c001608015970793388036090be6900002480e002e54c017e0d60b0011608037d503059c81a40327f400343d58c4013a0c4d80001c0806c5f00ae4880120800259043a94800e152a08004608037f702c8d4803008006a10a9c5c802a06b3e800680897e4d00008881f650bb6c012e08000e5092390803c0fe488022e080049d01a11c810208f3a80040024b28001e20d2f4003e0b1d600022706fec001a1c1f1800be0805a7700150c805001c24c002208066eb020388803c01be70004208033d300045c807808004ff008244819a03638801da181c4c00165b5b58002a08067df000504805a0800175160740801a080010f08002c501594d004608000ad1848008002,
  0x738864008408011fb0018fc801208007730906a8808008005cf0110a881300504a8009c0800fd129739080800bd6d001320575b4000608000f1062d4080540ae773500000880060813fff00107c801c08184df0003cc806009b66d100000c806208195ef0003d08082080013911af24809c0804643001254803606b808001e0808fd500249c80320801d9500e918801206037400280800cbb0024cc8002080013705ff3080d0080017f0e7270803208c80c019209e4680376080229f015a74803c5523fc0006080cdd90017588056079cfc0036089608f000020806a0804ad501bc2482e803f60c00080801aad00089c802e084e077000090804a0800bc3008404800608001b1033f508016080085100290480500800107d8ebf4801e08006830183f88094041400001808071c300147080260800cf704784c801c0804cf1002304801a080416b00a408803c0299e000040802d3b003258800e08001f7080041b008ead006c080496d0105f4810e,
  0x8037f30006c0813a080050b008edc815608001c9116de08096080006108003290c998d000a090f60003c0800e2f0080e880500802e9d0066f8826a68da9c007c509604003c028b6c00e40b679c00900557f40044080087108963c804e26234800580800f2533a2a8800e07c0b4000a063ac800240425d0000611115c006e081251d000598805e02aad4026616df20022e1a75fc003a0823765000270800612084c001808002f5004e6c8018117054000208043e702a2e081da080bafd0032248126080a9fd00166080d808004555bf150805206f0cc00621292f800640359400020080555b0104008078080020b21557080dc2bccf8004e0800b7baab50c801801e204000c07dbec00081d56940076311208005c08dd40000a086e0390000e4806694356000144ed468027a08006a300296482e408233d5000bec8004,
  0x1fe7400060835857000298804e0800a75004f84800a0303d8005a08017c916bf9c805c49b80c000abb6a88001208026cb00186c80c008001cd00f5f480cc089643100005480980936340028c2d6fc02b24bd72804380800727029568808a08700d30000fc800609e7d8001277b8240074080efb3000a9c80180b102c00120800445587ed8805a0907f2d000014804e0ce8a800460803277088314803e0801525027010805a0971b51000014801e063ce0002a080007f064fcc802a06479800fa03714c003c47099400863e3600002e0802f8103894c800e080013d876448800c080013904ca908022081289b00011480444ca6cc007e02e528001008ca74100001880140d04200006080085d0050b4800c09bdbdd00001c8010080024136d374811419a73c0014080028d54ff948018051884006008063c102101c80780800e591330fc813e0800f43008d7081d8,
  0x80470f000524805e0802b7b0011a080e6b58cbc00700813027000294800244ae9000600fd8500052081eff700155480260800abd004540802a0800e71005794801e027470064c0800185039228813408015cd060ef080461f098c002019c3ac000c0800295006ea4801026e40400320800c071c518880480a36b8004c0be4a0000c6b4798003696cb0400c6080039702e8f0806e16d2c4000a12c2a0003008dcc000300810da7001da0802c0d2e08007040a238009ea90294002402f62c00066706b8001c080892d00216080662c106c006208016ed070a9081f2080279d009e0c83ba0805cd1012ce880d012c5b800fc0806f110017a0803c0812f49000228808a084503700033c80380415040018083d19b00061481783f62ac0024a6a754001408030c707b8fc800a0a8e40006c080010101039880080285c80012,
  0x80102106795480160800047080006b2502d900c806ea2802926ac38c005a11c4000086259ea402c208002930145b0829a108d740012509e6800260802be701223c8004080038b00ad94801202a720002ab8586400242fec5c0008c9190c0022080010d0293d080320e5814000a9e23380002080e5210007648042080325d001810802a0807ba9000d0480c608008bf032c30803c29bbe800be08320e90001a4802003f34c00a2cb66f8003a0800c07080f948026080025101cc2880160800eef0011f48060082f5010003cc800e3d6130015c081000f00011880040b1330008c08001b70b3138816c0daa6002460c5db402dc080085112963c803c29754c003881cd94002807596c00cc08019ab000a5c8138080059900780c804e10000830350408020080094f001880801005ad200002747e74004e08254f5000dc080366f487c003c,
  0x26dae400120a31d800220800edb07a84480380800f43001b1c80121146b0003605bf640030513de400460800823110058802c1cd4400028d3e2100026080a4750001dc80c6c9efc8015405dcf0013803498001ec036378002c14fcf0007e01c9f400120800f0b1c6af0800c0ea898003c16276000182d69d0000c0810e7100011880120804b59000494806a2eb2a0000e8c5abc00480c8bcc001815cff4000401c5cc001a05e868003a08000e5392b5c8020080267b0007ac836a0800e75046740800208005770041b480a808043af00068c804813a024001e080035f04376080700801471003b40805608002a50092448040477f6c00480785c4003c80b1c400b408029c3000a448008080fd6f000734803472de0c00f874c74400480918f39000034803a08001c90ae168801a080259f00d61c8078,
  0x800dab06af688144080486b000fc0820402947801100a686800280800d1f02d3a880080498b800660801f0f00182c8048080050b0c115c803a080163d0151988362087be6f00004c800c08043390024a48004080c41f009e1c800881115c00c4080425300036c806e08028df000dd080e8166d400072ca1ae4001aabe1b800b22f2df401e60801567010848825408006a104a0b080a2112d0c002e4d1f3000180801c73000c008006031f440014080116300ab5c8018042a6400240800a3d001b04800a080199700324080720822589000264804e0800ec31eec40806c080169f190f38804a080266f0155d4800a0802d6100774080b602987c001208069bb001a50801c080066500769884227eee5400d87a451400f601e6b8003408017230c7710816e11f304012c0807ed30001d4802a084a54b0000788002080307900211480466c8da8015c0803ed7009420807802ba700002,
  0x80013dbd4b788012c9e79c004808031d5001494800808000e308001d30ada75002a080116f006dd0806466ec5801ac15cc10024657cbfc003a10797000320800af300274480305b7b4c001c01d3c400140806403011804802804f02c005a08002ef01db6880960c093c016209ba9550000188020d64cd8004c0d2b40016a082274b00028c823a088958000c09341c1000020801c0da0b8008408000f1040320806c08221b10003a880200447f800ee08007ed0541ec800617a8a0001a08026dd00cb8c8028081764b00219c8038080e29d004c7c8058ce300401281a93a400c6062960004c278c5800022103f40004080064101a9ac805ab25708003c08072cb01125080420800af100459c802a081685b002e08800242233c001e08001010235e8800654b1a40076080033b011040806008000350ae000802435e0f8001e082d625000924805a,
  0x80d177003cd8803e0938d9900001480a8741d2400161a0e5000200800a3d001a30806a22eb04005a080b443007518802c048b90001c879df8002a02febc005c2f74dc0024080485900071c802a08242b70000708034080045d028a88805604d9cc00580573cc007453bedc02a4080509f001c5c8026080006d09a430818008029c3000a9080c66dba3c0210163f4c001608004250048a8800e0f344c00e20800bb70036d880080800059aedb0880040634e0001e023cdc007e080069d3bdbb880667d3c640200080055101352c806a0802861000c48807e039174003008002a502898c8026080033d05596080900801d35001b40800a0b8584001e1f94700042108984007222ae6800302fe2d8009e08007c3034cc48058046284001a18294801b408000ad443d6081ca06d99400240867dc012c080ae7100050c8082,
  0x801253000f0c803808078250102f4801834a294000a022db8007808003cb08008830041e9014008002830135c880c64725d4002a01d918000653dbb400be0800ae5001f20828a08000a701966c8388080206901353c8050053d8c0034095b2c001e0800dfd01390880ba080017f00fbf4801e0800e3b42655880260818c6500019c80280598ec000e0800f291a5030803a080125f0f021c8036380af000300c5430016a21d0e400ee080521500702080780800fa1090990801a08794c900004c804829359c000c0800407015f1c80302093240018b3ee5c007e0800a310168c8800c0800c07460790801c080143b001e78801e0801169061f44802a08028db000a38804e08000e503690c8026080078b010ac0805208002d7014d0c805003532c047808aec4038009994400760800c73021ea0801a08009d9013ef4800408ff1c00480803bd10041dc806e080092b0200f8810c0800e7d12bee0803c,
  0x98bbc002a033f18000c08845e70000308008060c20001e29746c001c0c00fc002c04e40400280800df30059048056038ff800528967b4002a2b19a0003e02069c001008410ed0000b48020080ae2b002144806608005d50596d88088080033dcb2fc880aa08020e700b57c80e80b516404e80800a13298a84802a08003ad01efa0801e0935f2b000014807c1363140050080045d00d924801008101c90001a4801e0800a7b01bf30800e0803fdd0019e4808a0800b5d0cd4c0800c0497680046080a03f00060c80541e26f40002040ab000840800ae71022d88016080006b0e1cfc803608002870800425006c310164080b82d005b5880100363a8018e076de4001008009f51bfb4c828e0c26d001100255d0000a150aa4000e080130d0218c080a608686c500021c801e0809c7f00025880b4089c19f0000f0803c080065b0109c8800e080bee50035b480d26938380076,
  0x80009d3e14d88048531bc80034083f10d000210801e0800241b368a4824c080051702e73481080800a390034ec80682f7014002a49a40800a8081afdd0001a8807808006539b36a8811e0801cb7000b348014141074000a0440d0003008008a53436b080f00801e89100050809208009f718e0a48006080871f008e008012087757b00002c804203a49800d80809b8d00cda881fe0807cf7004804810c505b6c006208000c50262f08076080038b0047ac80361083d8004e08001cf38f34c8012097b7800569bd65c0118d0e5f4000802bd44001c06b1fc0002b2de70014805910000d408006110072f8806c11cd8003180800b5706f730803408007cd0f4db883601328e8008608ea840010080019102b86c80840805579002ae4801e080067902a918800808000a303c8d8805408003473f6200807e080119b00866c802a08008331cecb08034080052f1e57d880a208052ff0048b48054,
  0x3d02c004a4fd188001001d808006612f57c0032080006508004090392f900b2080022d009894800c08002810061148044048ae4006c08061c900029c802a01a9c80004080080518cfc0801229dedc0038080289f02a86c80c425983c0074080067f002e04806c08007f74f3fdc81500800455010d2c82b208024fb10a1e080f69b693c00ac0801d7b011ab4800820caec00180801381000ca48018080049d005fbc804208004bd22ec98851c080178d0037308016078b9400082db21c001c080006508000df0506f5000c080269b0011dc800c08003772ae514802411574c0048a619dc001208528350000f0802019a1d0000a06ea9c002408055fd0002ac802a0800611022920802a0c22ec0042080098912d2788024082fdc1000540845208006230033f4809608cb90001c062cb8002a080089f0150cc800e0720c800186ceba8005208d1e9900003c800208402530001308024,
  0x80038b007290800204dd94005e08013ff0bbc50800c040038001e080040f0291e48096082ec03000a5080da084684700013c81ae080035fcd6aa0801409c5be300000880527b5994005a3d9e600020023b6000580800013418e3080c60806f6100354c8104c3e87c01f608038410004b080fc08b470f000018800238078c000a27126000500801849023480804c3e9bf8028a0813f49001a5480189b0044010208002a5080042d005b61000c043d68001802b538000a0800449003f24802a084a0990000f0803c8891b8002a3e16b40092080161b0d5d008172052dc4005c0800e5702a29c8004095a3af000024800e0805c1d00ae4080c4080067f002fb880060806c970007bc80860e1560005817f01000960800191bf5aac807e26665801ec6f4d7004100804c1b031b5080040800ac100268880320801aad0c0b2c804208499af0000a080040803707000f188062080015d00c17c801c,
  0x800b99012cc080e40803775054a38807841179801ec0800305080045d00a831013e08051b9000b04802c080328d051eec800608000a308f4d0801c200ce8001e080007f08001851209cd000208001a5012868801e3fe74c002808023a704f77c800c0801bef001e2481b60800ab50043f88300080008b080025912a0f9003e0801ce115cdcc805808069bb000d2c804a08010c1004ef8800cb777f0003c0800ef91626f8803c030400002408030cb074f6881a20e36dc00380d875400586bbc2c001a0859e670000e080060800ec300118c80600508ac000a08001a31bfe40802a080146f0352d48050085559500019c8096080082700d36080d008000ad359580805a088c30b00003c813408002e705302c80240a08a4004208003f1055a78807c08e2c5b0000608434a2ab98009a08019330008c48008048aac00a6021a380056080a75900019c805e080023308003e501fd41007407aae8010208030670017cc801e029f0801500221080004,
  0x3ffe400620858cd3000050800c08025730006388046bd2b2c000608004cf0d40a0804a0821e6f000284803047570c00300809f3b00113c8022080121d002c5881ac0801c2b00d9d08016080040f015654807802076c00060fa99800c8022168002e0800c1103d4c480500b393c0094081ce8b00041482a002d32400420800053080005920af3140140808065010a1880960672dc00540801247000c64801c08000f1080051101c045003c4cd634010a08008410508f0806002407002980801693008ee0803808000a772f730803001fe7000b408006471f578880d208008e9080096b00190d013e0804ed1000b688078080016700f7a8800a5a8c64002a01b270001a080061701933c806a0803fcd0167288090162528007e0800f5b19641c8026124d8000dc081387f001968809608001b7026e5c80200804ea10044b4804623067000320a3e1400d20d02b80100080384b0009d8803e0d954c0046,
  0x80819b016860800808c095300005080403b9010002608064f9007214808a0800fd9006a9081f208083350007b48016dbcae0000e05a8e40022080c011000c008038080020b08003df00a8d100180800119c2962080160883f5f00003c80c6c51d38001e10000299c4fd480061882e0001808986db000030802a3cb96400180e046c0006084347d0001e08008080832d00cd1080f008004453a4810833a0800779002afc81021609f8013e0817d2f00047480360801bf70009308012080074535220c8060080087100942c80240802ac500186c800e376d080042d9deb40078297b8c01720800c7700a650818c322698010e08013eb0125ac8002080035b080036d00f5190042086ea170001e480060827aa90002c880300349780030080341b0106a8803c0801f9110c7f08028080099b0d7fa0805c0334a8008a0800ce5009f7480ee080010d08001cd01681903840803a130018f0800208002f50b1f4480720bc6680024080004908000b3312b810016,
  0x19b3000320808b93005b948016080019907428080360800fbb4bebec8036080959f0011288078029958000c22f260001a0800c07001e14805a01d85800a008002410800335040e49000c080074b00ab6080300801ad7002d008048080028d010e90826008149530025d080340806ebd000768800c0802fc30104108030080010f0145b0802a249e9400260800e2f00b5f0804c0f68e8002418e3d000440800d690068a880f07769c8008a080611b00049c833c8ac5cc025e01af200040024d2000140db93800160803b4500d7dc8018d0a09400a8085242100005480020801445000d188042020cec00120800c83484820800408047bf0274c8805a8957f4001e08001510800557014f5900660806d73002394801e080d8ad0004e080600800a97094b60812e01993405b208013d90064a08034080afab0011e8803c080004f08000ad1e54c10044080ce8f00426880160cb634000c080015b080022d0c249d001a080044f0053c08070,
  0x800a3103dfd8806a080b74700300c80145d60c40078191a7c03e81a6094044680eb50007862dc800010080063d00b9a0803608000b3080033502519500060232f80008081005d0002d880103bea5800360800f4f003eac801e28abb0001e08007ed13670480780758c4008c0801fa50040648004080095528cd048060080024b6d0ddc800c080358d000dd48008201cc4002402209400040801c3d0e90948002054e4800c0082930f000328807008000595cede8806c080051b190dd0800662511c00180e3d24003e081f421000158804006da2800660807c6900585c814408055b70101ac808a08082df0004508008305de00012081f8670000bc801e022cc000185292b001a208001c9080068300e31d0036080023335df60c07e07de74006609b53800b606a39401e0129e0c015c0262ac03180807d3f00136c8006023708001208047a50003748022,
  0x8087cb006c48817cc187c00120ac808002340801583001f48853208006fb021d14804206a470001e0800f2500284480200c68a4003608004636aa58880102a55080020025598000c20c050000a08004a31139ac806208002a50809c880060800f7f004c84800a080122901372880600800fa701fde8806c08005a7025d40802a080062b43d97c803c08000f10437348014080205f0285ec800a044298007808001f3449bc881229df11400300478f4003a080072704ffb080800bbe5000700801ca50177f08108080001f1f8fc0809e085418500012483ee080023305cf28837408003a108004eb00dc41006c08008f9d4a508800a08bfec00842788d4005c23a9bc001c08028bb05031c8002183c0800103d61e800f20800c950012748042080501b02a5b0800a08017ff0033e4802c08027370069d4801214e9c0000a08006d968e50c8036d77b400012059454004803ab8400aa,
  0x80f4bd001b18805c08e7b0002a7c091c005a08bce806b405d820004001bd20003827f1d0002a080018d00abf48084081273900013c80100803ed70011c48024080009d080013706528d00a40376dc000a087f1f3000090803c1391b80042080044f003e4c807809514b100000c801808138a70002ac8038080310302048c800a0737100030082f7d9000390802608001af08002570226b5002808000a301bf6c801e39c498015208027a7016e34823e15f678014008003731007f88028081ff390000d88044080067faf898080945218f801281a541801cc0800251039b108092081273300364c805a081eab10001b8803a08029110266dc801a08002e3080034700b87100820823ea30001d480500800107b164b4801c133d1c001a10cae00028030c900078080181300d5608024b1094800362171dc0002034d78003c08016e100113080300803c4f0208d0805e0817e7f000114801208002ef00f690803c,
  0x8008a51518cc809608015f70014d08006027294006008007d301041c80082febf4002410ea6c00060801591026ba0805a0810bf50038ec801e08046030018d080061df63c0028080299b011ae4805c01a3cc00880801b2f01e804802404dde400720afc2000cc07699801aa080950900150c804208005c922fad08008080817d004b208016497484001403694c00884cad9c005cc79aa400ee0800133080026502014901bc0801a2d0994b0812c08003ad08005bf005179037e08000d3140cf4802007f86400120812f710011d88040080006b3383e8801a08018c10c0ca4802ad9fa3000b808007db3ab000803c08012cd05a2b880264861e4003c02decc001215aea000128908cc007e0801e6d002780804c08092cb00025881740804f2500360080120801bbf0e2b6c8134080033b35aa7c80ca0804205000960800c08060370016c8800205e6040024080122941c38c800c05d884002e,
  0x9e7ec4003208fdffd0000288082081638b00012c8120080a5c500d13480200801fe7059fec803010000e3261d84827a03d830008c0804e4f00960880160fe45400563b56a000940d89a803301615c802c4bb713000020812ea5003d94800412b82c0032080f5470012a0801688908c000e0800eed3810b8801208bf287000074802a170960003c0874533000038803008079f30005388006b539e4003c080341300046c80ac027bdc0008081551500028480a00340ec005408039dd0085ec8020080042500cc7c801208000c10316908088081484f00090080860807e4100a4cc804c40131c021e080495501fea0803053a64000100800fef0604e0801a03c7940030138b1400340801d3f1686cc801e080020b35af48804a07109c0030080040f2f947c8150022994063c089d4c30000a4801008001d30204cc808406eebc002a0670e000061ef21c000c,
  0x7651f8009c14e890003608002514a96ac814408001fd526d94815c3819cc002c059cfc00a60836fd90001e0820c12056801b40f5fa00036a1a21c016e0800e5935f59881c204c98c008029bdcc00360800757004018807e080a3b7004cac800a8703d800020801acf0905248084ab41b40046178740001a11aadc001840c76c001208275230000c8803c08002ab2123c080a20801475000bec8028184f440006080606500162080548f0bf800380800b8906dac8802a080082100bd7480a08a339c01ee1228a80316080004f0471cc80c20813b1d000808829a0b38c40022080016106639080780800c61065580802a0800283006f54802a080062f007668801e05fb5c001201b378003e08b98c700004c8058080002f3fd98c803e0800287072a908052080044500b8a480080800949049274800c062c6c00be01db380018094c380066,
  0x800295006bc080604aec00000a0801c2d00119480204d7e8c015a086797900004880500fafa80022080017500ed5480381ea11400700831e400360800c9d0037388096040464000e08009fd0051b0801608000d31ad2048030081dc5d00008480ea28da30004837d6a00008974890016e08016d9040da4809a0800e27007e008026035174008e080591b007308800c080010f66318080260b5474001c080023b007a948012080878f001278801e080026b0101c4816e9f33c003200803d03022180816608045ad00042c82180270a400040808baf0002dc80080803143005884803c07f24c003a08007bb107580805009e36001aa237104000a03193800a4025cf0009008015290095f0801208000f10261ec8012080074f002cf880900800b99241598801c080366b0013b0804a02ba14004c080486b006234800e09e79c900000880100802ddf009c18800c1547100024,
  0x801867001d5480287fa3ac003ccd677c003208001371554d0803a0800b6f7b755480020a8d111000008800408002571c0950803c055e18007808107290022f881a00800277049d7880060e338c0036080158f018910801803b72000040815a21002a48805a06d1ac00120800d79759cc080de0802c87001314803e0805449000e7881a2021f54036e03653800940e4540020a0821ee1000564807a0eb4f8001c08002c500a500802a08002b3013d6480200262240096020840006c087bddf000068801204586c0040080195101f074810a0800bb9026b10805e0800b3f300fe4802426172c004e08494f500009080020a346c001e18d85000040a7a48000e41582c00341dccac002c0870a4007e1b5cb0004e032cd400223468f0004408009490bad8882e80822ca500014883a87db3d8001250a4f4002208060bb0003008020,
  0x446bd80028080107900523880060802c2f000da4802a08002ef3f2e38800256aeec002a28fe200060080c509008b60825801f09002f8043f8000f0080abfd0005a0806e04054c0028080016108002b300d5fd006613eac80192080035502468480740802275013984800c082216b000434804e0449a8000c385b10009606745c00069e9ae800ae4c933c005a0acd3850000088048d6c95800287b7f08003c08008db0035d0805a080340f017ff4801808420cb00027c8056064d60005e082b27100005480660800139221a7880a4125f90005a39346401da0800c07004828808401f220023e09194b500002480180801d0902559c805a080153d00cc0080380804d2f0003b0816e05e4d40168a835cc0064039e7c000c021fcc0050080e027001fc4805ad46270003a0800a753ff3cc80b412ac1400c2080015b305b3080044f90080056,
  0x100001d080006d277bb5005608012df154c3080161ea674011a08001e7da3910801e0800e270057cc800608016b5043878802a03b12400620800a2101d47080042b01e800aa080842500087480580800611003864806c062d5401b20885e89000058815408009233846c081400cc5c0013608000e9080041901682501ca1b0040001664cd94004e32839800c601ea1400205b3fe4001e0af990001eae47ec002e080019108001bb03538900020801f0d003b74805808003a9131b8c808408053810038f4801208039a10029e8803e08345e3000104807209064fb000038816c08009eb333fc084b608015bb067bcc8036097788008cbf10100006c0d63400180211fc003c08006a3025474808404f93400ae080637d007ca8804204dc2401d80800e590022d481102e2ac4002e08006d9621588800e05f90c002408001cfa1f9b4800a08006c5b5f3b080260840e1300004c805e080010d06bbc88050,
  0x8014b7002378803403cf900024091e529000018800e08004630b8624811e2180d002660869cc00d2087ca7d000020807013f0800032081150700079c8046c6a3b00036409b54002abf51d000781c7fa0004e2e64940036031cf80026080038b08003970147bd0004080008903cf0c80565952b800a04becb800680800223008bb880e4080d631000200838a080582d004fcc80661761a000a20802ae3008ef4801e0806317002860802a08000e508006b901e455002ed37d9000780801511013b0080180931ce3000030804e08008710560ac8048080be090003b4805a0855103000030807e08004e17c95fc800208002cf00e4d08052080384b006e4c804a082e619000568802e08072c7000534803008016d900171c80240806f6500176480a202e59002060801a890281448168966404009c0800bb901c4a4803a080009508000ad052669003e8127a400049d01dc00060801ae3006678800e0811abf0035cc8010,
  0x8063ef001608806665cd6c00260a0910005a08006d9022934805203a8d800420809c01001b9c805c01cafc00b40801cc900c4cc81c208006df0064f080e4110b7802ee74ba2c0016080c81d0001e0800238bd54007607f71000a8080363b002d6080361fe27c006ed0bc88005208011470094a4803c09b01c001e08006a1002880804217cd84007806dc2c001e08000e5080013902571100540d4c58003c0804bbf038490809c253848001e08013430b43fc80303c4974003608000bf0a06b0804e08003ad04b99c80c6080158f05b788801a516e24001008032a700c1d48030026d0c00020814927000f508004147ca80018138e88002c0815bfb000400801c080009508a408802c2b1f300054080716300402880241fbe80004e08022db0f9ae482f402d8e400a64a265000721c0c74001a346708003008003fb0070888030,
  0x80095f02984c8004080138b0130d4801a0803ba5004970803a16929c00560816aff000170825e08ed1a900006482fa02c12000305df700000a2b302c009e080f1930013708046d0f70400180852ba90000548012080001d08000e958809100f00838b6f0000f080fc08052ff007a88803204fdd4009c083d9df0000bc800c0801cf30103c48004080112701137c800e08185890001a080b80f0030004e1658dc003c080411500515480020844fc300009880280815893000af880c608004eb08009e30031ed00bc080684d0022dc82a408539b10002ac848e0a5e600004080094dd808b880320808f6500bf3c801e56f498001c0800029141c0080200eb540000608173a7000dfc80cc080b14d0003448042081411f0012e880402e9368001e1571ac002c080821500b4ac80640800bc37f7ebc801808006ad002a24803c0800a6f0089f4801208010af236310806606978c00ec080063d11944c80a206c8180082058fd4001e,
  0x176df0024c0918a9900001881980802405086718800808013d501aed8806606ea640054c89b1c009a0ab21000423ddea400a4160b7c00540deacc007e13f18000480804c21000370803a0802bf906783c80180800a8b00321c802604e2000004150eb800320801d3f1bac3c80b808002830673148002080038f007ee0800c01da680010205bd80108030198006008008efba1cc880aa0829e7900011c808e08011813ecad8833c22ebd00282b5cee4004a0800295080061700d2f9003a080036dc7d19c800856b8640012080bfe1003f108072080cb090006c480429b5dd8002408001e70178c0806c08030010019d8801c0802051006db0802a7d2df4000606beb0008c0cf388001e0800d87003b2c8060080041903202c80360811ef3000c1080b8080a55300dc2081a40800d3f007db880780800125080017b02e8a9000c081234d0021f0800e080015108001eb011bc5001e04f7780066,
  0x803e41004cac801c0800dfd020f4c80020834ac9000158804203c33400de0817daf0002188024ad3710006008122390001d0803a4269b40026080004f0800347137951001c08000ad03eb68806e639be401c20800b5101e1e880460809f23000984800c08001fd4239848102080227300baf08072022884005028cde401ea049068001208787ff00003c801808008f502232c801a0250d000186bd86000a80800295251150801c103c680276080316d00209481ee08045e30096108042082637b000104805a08000c78de9d88034089d97f000030803c01d838003c08370f7000300802a080042700372c80680856fed0000d48022107c88000203457400badb5f6000727531fc003608007cd006850800a080b96300105c8086080100f06691080821f7364009c080fb3f00018c80fc03e9f40174080715f00e2bc800608000710800623020bf9000e08001bb35b2148024080ecad000754805a08008f9cfaa508100,
  0x800139016314801801a46c00060800469083298800808001f308003d1009d2900180800827003158801008183a9000408800208001c900995c80940801c270324e4805087ca0c000a14ef080050021f38000a0800bcf7bef4c8024080157d011a2480240d320c008c081d81300008c837ed983d0033a096564007209127800303d52880006080107b00923480aa0801f49000b9880d6a9c9d4003030edb40030626bec002a080075108007cd002f59009012382800382735a8000c08002d70d26b0804614928c001a08091ed007190802a08003b981d6fc80180270ac002e0804adb001770801e080a7d700576c801839704400142ae9a4008208022f700c7f8827e0c0b3c005a0805dd70009c8823208009ad00c00c81500800c1113a664800c07179c00d80a6944000238736800480800a930317788084027dc002260565ec010808000b50503f48038,
  0x80074544280480b808000b3230d3c80980bce725000004802e05d390016a044d14033c080682d0039bc812a0801127004cb08032021b8c002e08018a7001d708030080d09f001230805608018ad0168f4804c08106bd00042c8096059e800054080061f1f516880204ce75800360890fc002e0379b000ea080158f042b04801e04c8c00014080051115fc58803a0800e1d0091ec801acec9b000060b82cdb00000480460959ddf0000188152296a740034037ecc00f80804bdd00645480480800b3f05606c803c05d0dc000a080013d5ffac0804e0802615001dac80240845a750000fc8056080288100385081e62689b402e6ce473802f606c50c006c08f884001e0b352800fc45c5e0003a1150a400360801a05003cc080080800dfd0027108016437634001208015d70439e0802a080d15700096c8048080010d3e9fac806e0801733013d6080880606300096,
  0x801e0100277c8136024cf0001e01eef40008080f521001444801e04b0b800840800b470040a080247d115800280831721000078802c08003d100b2f080b40400a8004e080097700d2f4805a1fe568003c0815683000b00802808020ff0408f0800c080136d003ca8803c035460001a0800ec30089448034080458f022b9c80420ad10007be03d144002a604d90003ab3496c000e08022090f0020800a08013eb00e5bc80440800655168b148076080c013000168803629102400360801393036fc08036108d2c0026081dbfd000398800a0803bd70003fc8036080010d08006f10146290050408ed800240800bdd08ec608018a605d00018cba8c000240806343001da88030085a2830002c88024443e7000ae0c0b8c001c097c5c000808048f7036e54801e085debd0001108016080336b00d3a480d20800161080017502b7a1012c7f5cd80120080e25b000888803808022750006c88036,
  0x8045610009fc80080809d9f009fdc801c08040eb002814801e08026c3023e38807a0806a93000cc48064bf3a3c02be0802eb7001f8080ae08024af041cc480320801bbf097b40802a082666b00071c8046105ae00020340f6000a644252403ce05a30800884135380024124860002c080083f042f9880640873dd70000c0800229c174005ec907800024080044560b6e8808009e9aeb000008801e080006b08372c807208249d30005d88094080d58b000e10833e080139f006bbc8058080004f080033d086d55402c191534000608060df000520802208956810000e48062047d38000a83ef8c000e0393080046080382100530480060c8af000780800d0303a3e080145c6cc80012912d54003cd8ffac0070080892d00bff48080081c5bf0001648568080021d6a356c809e0800329012110800c418df8000a0801327030e048062080033b327800801c08025ab000a688038080010106f908801e,
  0xa2548c002405d0340172080001d0891c080026f916c01aa05a058000683acbc001c0290ac00020805f3b01e22083d205fd14003a0802ce30179588044157400002808241630008108038080b6090098c0801008005db0187e0803c0802239000d98800c020e500098080103f032c6082880800cb50fa030809601a98400280800be900216c801408035bf0021a4800a141cd8001a021e5c00467ee568003c08000bf23eb60802a08001cf02f10c801e080038f023730808a03b88c01c4132cac019e08001b7033d2881c2b3fa1c005a0840e9b0000408058c993f00012080015b3484ec8084080617900249c80ce06537800340b7de0006e0800cb9041a648046080008b08000bf06d999001299c2340006080753d00262880123bd57c002a11d570003c68e3c800a81a4dc8000ccaa7f0000608007d30279fc800805b7cc004c,
  0x287bd400483e75f4003c080a301000eac802044e8d4000a84e490001408005d54043088004085d87d0000608074024c8800304804280024273610001648975c00260c755800ac08001bb9c5f40802c0800071038048803a080010d017b44801a08001390608c08028080013700eaf0803853e400004c0399180050061a0800e84be14800aa080062309139480660801393021e98802e0822f250000b481560801763003690821273043c052008629890000848006080042506252080125e9524000e383120001c080004908005ad0314e900181908a801080804285002ef8801808000ad0511388014084db8b0001f080120957913000014812a053e68002001e0c8006c08030cb01a9c080542a7648001c3764a00026329ecc000a080076d016980800e4bc754001e0804847000968801e8ba69c000c0800a7501460c807c080114740938c8038,
  0x8025e1073f00802204ba44000608000d308001a5033db1000808d9200040080037312bbe0804202a96c002a080ef8001408002590988a08004c18a08001896d038001808db4c3000048807e066ffc000603ebb000180807bb3000a808066080049d007cec8080a3a32400220c861000120801f7500abcc80862f39c000c4080071f03022880e408000a708001190178b1033e1e2dbc04a2083b36500015080380800fbb00fdc08012080963100ccbc80240cb6a400644f54a4001a080001f0800059519b69401e08004c1309b0c80520802f5703d968802408c688f0000308018080013d0c9600802008017bf0061c080880946b000364885a400188829cc00180800c95001f14800809ec3c000c074854005aca167800a608132af000504801a08001251974c8811e081005d001dc4803e514750000c22127800a00c9bb804460c8c5404dec3f1b00042,
  0x801549006774803008000f1326964802608014e7368dd0800c0911fef000028805e08002090220d4801403c04c0010080023b0d80cc80c608bd683000018817c2c165001f8081d5eb0005808076080007108001bb024c85002a08081c7003b40801e08089090001d48002300b00000a0804a8902cf7c8042080003508003a106e119000c192c90005c543a8800220801c2b000e7c83ce081033900029880b40800a75028b508058080012508002a502ec21001e080051509e73c800c080065503bb2c801e0890c010000908038080bbdb0001a0803c0800eb9002608800c0f36b0001c08001676e0358808455dbb0005a0820c110000b4800e14b600000408002f524bd488108080f529001d28801a080fadf002d7480480800f0d0c128c801e395eb800be08004e105d00c80c20822d690004a8811208078a10001ec805a06add0006e08000ef08002dd040035005402050c021c08b7cb300009481b0080142f008c6c812002ed1402a608046430004d8808a026af4002a,
  0x806227017d0481cec0a1180228080762d000c8881200820d801380d4e48001c225ff00012279f84003c080089b006c848008080125f001d848016088bd77000078803c01da600066080153d096c548030080009d080028d05768500305e29fc0006845718002408013f9088680802a085e84001e0fd710000c08004430409688024071d900036080083305c1cc800808006fd0176cc83ac0de0fc024208016090138588004080059f0321f08014cc9068000404b6000014041ae8005208000e592a9b48140020fe4003604bf0802a60901cc002e0801ae309e0a0802a04cf2c00080840f1900016c8010019af4001e08004eb00dfe0801e3644f400060800923597d3880b608009eb018afc802a077618001c080badd000a208080080017f52efe080220800101080017524ea6d000e02e3400040080c547000540806c04d8c803f2087af5f0001548124,
  0xf85ac02b20a8098011a02898401d40801dc50274fc807008248d50012248006080024101b2a0804205397c00182da98c00240804a23001efc8018d606ec000608013ff3ac698803208003a10079dc80180bdcac003c0aa68c002a9d25d8002208012fd00753c801a0801591031d30801c0800e2f0de31880cc070ec0008a08000a702e20c809e0813f610017f0804c08100790032b88030129258004808ce08011c0805e9f0011b0802e08245b9001164804403692c02a40bb914001a3d3270000a0800097060dd48090080004308000c534a31d001e08006a10151e0808608088f30002cc830a0800277006cc0801402d938001285f78400b806a434002a08000438d79b0804eb898b400064e6318003c4f25d000240805f09013518801204227c00440808b2100058c80f008d33bb000014813e0813b490001c08054080138b04fbf8801ca06c20006e,
  0x8067030002dc802695b82000a20800ddb004ce480f0084ef0b0000d4801608028bd00075080ba16cefc003008277930001d48020047e3c003a11071800141afb6000340e1ca8005a081f2710000b48014080434f0448cc8078080060d07bc14805e08001250e1750808a081966f001ddc806c08295690006cc8090080037100a50c81e6146ec8015e09bcfad00001480e4080008b05fd1c8070099804003e08032cb0005d8800a0333b40038052d540024258a940400080472f0185f480d8111b34001808006830130d4800284c308001608001fd017604803c0800ffd1711448020081aadf001fdc80361c1c78002a0805b1900051480724f3d800030080013d080048103056100060241c400100773c40050083263f0000c480b404294400a6080103d44b560807a937e0400600800943028e04800a087daad0000a8801802d4c8024207a42c00c62af6680066,
  0x81284d001be880d0081865300064880f603585c003e08011a5001040800c0dd878002e0804e3d002b2c800e0a6ab0900001080060ad20400cc6431b4000c080028d02cb84818a08001f314fe20802a08005cf003f84808a0800b5d00ec8880d8932928008612627400be0800aa9016140803208132050000bc805e08010b10eaa20805c066448001eaf000c00a60800bf5006ae0807227f864006208002c505b7d8830a08000470800125052ecd02300967ec1000014802a08006a10e783080240831931000508807c03a710000c083d6af000048802c0800ed518c1c0824a98640c00800598ac0012204388000408146150037808030a739a0004e03b664000c1043c400020802077006e1880040857bbd0000608054dc0ea800122c298c002c01c15c05880800443005f3c8084080134500c14c81fe080576d001b8880460801a21175bfc804e0800065043800801e080004908001d303a855000c,
  0x8044a1027184800a0795c0002a4d3d0c000e083ef450000d080e4298778002805d5b801a40d8690013208022b7003b948092164168028e080dcb700023c80a0044e74006e0801ec5001bb080162f9cac00020806fcb01a9808058080083f444210803c04675800da08004e11e23a480062ef8f8007808005150066988030a1ae38004c0801e8f055c508014080160f002638800a0872b770000fc804808000e50800119016b85002014c4dc003c080127d005c54800a08166690007c882b84d9ef80086080ce1500014c812a259e7801440800337004bc080d28b3824014a22dd18023641245400640800e4b0303cc802c08001f75a5aa480360805bf30006d080060800b15002884807e4c97f800702c1d38003e08086c5004d74801e16c2d000180814b0f0001c0800c08ad180004080229100b160804234a3dc012c08000c7049df4802608013910129b880d8,
  0x8002b325c3b0803c08006d9040ed8800606bdb40020147ba40010432bf4001a080102b03ef1880d8080368f000c58800408000fb01dac0804408044590003f8805208000890569c48044086b87b0001dc81a40800a6f0067cc8010866e5c0024080011b08ba948024037bcc000c6d24ec004e2ee1e003680800bdd03f77081780aec60029652743400400cfec4004e080314b0005b8800c080cd930006c08012034e24006c0902f400180800359120a74801e04ab08003803cc580022540ce4004a15d9d0002a17d0a4002a080215f09831880243680e0009608af28900001c80a008009770022bc803606cf780042081110b000d74805002000c00244e9f34003008c07550000a480b2046cf8000c080037720f88080aa08025130772648006081f2a90001a0802208026c300b85c805ca8778400363dc0180064bafa50024e,
  0x802635001038803c3918f0001e0803d4303b1848078cfd6bc00600804bbf0034ec800608001bb0b8548801a081a73b0002bc800a080307100c5d0801201bd4400903002ac0134a1d1b401440807d390164bc806a0800a67018d08801808005775bbf7880a8080336b00064880064bafa4001e06be8000244a9dd800240803ec302e1d0803c08002e3037ed881345d6230018015745002f409fe69b00000880521800007bcd2ac802a10df70000c1ba398002408018c7000a50800808000710537408022087f1a100006c809e1edfc000a80914569000010802a080de19000e74801c080114500651c805a080028d0a14308024211db8001e0800f4300ba24807804e654001a1c3a18008408011c300dd00801c081d9ab000078806c08413d10003308060082bf0002c0344d800de03fe6c0016635190009e32ca44007c081cc2500024c80060800cc70683d08090,
  0x9f64a7000014805a080062301996080783af07000300310d00090c58bd0028c01b3480158dab9d802b6080028707a304805a0801609001218803008000672758f8802c081d1bb00115080060804bf70008d4801802c5f400060b2318000a0abc84000c080848b0017f4807a07aca8005a0299ec003c81c44c0042080246b009ad8800c08007ed008ce0802e0801bc5006ce4806008060bb00242480189559ec000c0800ad9006fcc80501d688400181f6c84005e08343b7000090808c08010790d4408814408bc100138088056d000160850402cf08004c080a30900b940804e0804d0f000ccc801e9c6f18003c28f8f00074080012505a1d881440800b15232480802a0883bf9000034804c082445d0000b480020803eef001e10802e0807685009e4c802422e27c004e08ba9a10000908048d412400036083882500057c806e3543980042055f1c0076,
  0x11def00028085fd9700006080d408002392ca26881480811c5d0006a884bc081036d003b10800e01a3e4001286393000060801c73071efc8010080011b080015b02082d004a05245000cc3964b8006a5260bc006008004cf4be094804e08001bb1345f8812002b278014408001b1011ca08042c7833c002c08a991f00002c80281e59dc000e763168004208007133aeb5480121804f000120800e3b0011e480cc540d3c0012094150001008418090001b080b008f8700006460fb4000403f8ac0090080539f000444807a0800b57005258802a0ca3ac00786be46c00e208e62bb000060822208119a500060c804a4ed2f8002e08001fd00acec8038080019108001af02141d008a0eab98013608025730134c481c2035b68004a0800fb300124c801208013df016d00801204e63400060803067000d10802808144ad0001808024081f35d0008e8800c1aece00026,
  0x8002cf006d988014080076100254080900801a87005620801608043c70093cc8072320bb00014080009708001c10dd7b900660d663c00040d1a84013e2e4448002408001af00c33080844d3898004447a94000960610f400160806ee900061880020b5f94002a08de90001c0801f970cca688008080010f00d318814e03a92c038c0815343001d5c8010080134515b04c800e080153d2025688012081c933000154803c080230304e23c801c11396400140801d7b146614801603435000680808cab0011608090080f21d000a40816866577001384ce50000b408002c50b9bb8810c1bd3800002045934000a03103800aa023014007c026f1c0006080f68900159080120893c4100009c80920801dc50457488166080cde70029dc8026080015d044a70802208001eb037cec805a01ca5800248c7d500008bae4a00034393528000e080a6d50046048036,
  0x394060015aa0f08c002a0fbef8002a080f535000144801e08026d50057d880080902d8001c0801597133bc0803c080100327b0288026089c440084086815b000154802208000b508e0b0804a25a6e4000408152050004d480507a511400340800059029f34803804e214002a0805d670218a8804c6b01900024080085f0044b8805608003d1a6fd74800c1563ec00940802af1046bcc822e0805aa3007920800c080e053001d8883602d2838034208046df000b94801e0800acf013fc8806e08075a700039480540d6f6c006c08348c009a080890b00bc58803815b0f8001e0814183000104800c08003f50283e48042080010f0555d0807008000df4cb3f08002071054002415a4e4003602ba68000608221b100013c800a1061580006081544300153c8008080b0690004ac803412b9f400f6084af9300016881d064f32800d00801b3100d038830208bcfc002e,
  0x8121a50032d4810e080179f0450208042819ca4005a035eb800040801c1906a1a0806c0360d8008408014a100408080240804f6300292880240800a6701be708042081103b00065480320802b7b0362188048153848001008019fd080028802a1000047a7bf5c80a8048f24006e1115d800660800b110041b48046080004905b680821208b08a900008c849c05ee0c008608007ed005d58803c0801615006a60800a080067f128304806e0802c17003550803a08277cd0003b480b4987e64001e0a04e800661b5e140012080294702026880060802fc30006b480cc53d54c00268354780012080092f00232480fc02c4d40018026e0c0010080139f27405c8026080006539dc008022080010f024ad48084cbfc94000801bff4003408000e908000ef01ee1d002607ba10003a08086ef007134801402560c0058cdd1cc00741726b401840802ba3000a4486b608032990006688054,
  0x8005930f24f880ba2fe7bc00f608191dd0001188058080002f37fc9880d808016330e61a8802c16c520001026ad8000500a13e00004974dd8000c08027c5057e40802021a880007806253000d208068690002a480580801b3b01d3948296081de21000250806a099146700000c80d40a470400280800d3f047bbc801e080019103865880180804963002898828a2c6fd402ca2591b00028020a6000b44286e80090b56bd8001a08040310008a4804608002e30377e880060810691000114804a08060e9004a788090080056500c51880d80769d800540813751000680803008020330006e080160800595012a8c81380a321f300000c801208000a30fada08030897600003e0905ebf00002c80fa081fe4f0009f080140802485000c98821c027490003a3080040012080042d00e98880180800617003fd8802408000e508002dd01e2a100680800dc969aa90804e08000890800191068ac500ca08b8a030000608032,
  0x4454ac0026117b20005a0805dfd00ac24800c080085f513c74800408250db0000e4809c0800293090bac805a2bf9e000c6080006d080023304281d00a8080565f000b7c800e0801d39055538800a080030103c4148006080ed3d00043880a2073fd401e008002870058ec82f66abe18003608000e5029bf48004080510d007e2480240800043080006b8c02a500621eca480028080158301d238802a0846b6500006c80cc080d2f100075c81040f4fcc00b80800af12f8fbc808c061d44002a0245a80010080023b0090d8800238bffc00fc0823f53000164811e032fa000fc078fd80026019a1403460800115024690803270efd40072080111502f58880600803d3304c808802448acc0000a0871f630001148032139808001008009c70fc198808c08002b300631080760d20e4003208049690004c0807e65430400ee056208008414c82000440850d80028081ac950021788128,
  0x806221003c28803a08171e50001448042080555b005520800601a694006e1dd3c801a25aaf2c001a14fb00001ec9344c0204080024b0b0fcc80a020000112feb6c802608021b50015708010630870001e08006b900417c80361d137800420800209008ea48072080f51700150080b6080003520c59c802208003050127b080f6080ab050001a4814c083dbe3000574835e1d85f000080815787000200804e0e296400160807d9f015dc880020237d40010088a32900003c8026043ef800c4025140003808000ef09641080d219616c00f419f65c008a087f73f0000308006084481b0004a4802a7cbe10002a14d05400080816c0300017c802a080363700095880a6080e401005574803209eed9d00000880bad0126401320cc4700082080009d01efb4801208d5880084080080f053ca0803208016eb013c04818601ddd0015c080c0ef000a888016084bc1300003c8090,
  0x80035b005cc08082080189b11753480500922eb100001c80c608001370389f080120ca5f61000004802225126800300810b95000168803e08002334b056c800a02fd48002408003551431f08014080283f08b05880040801933061a4080084f0d30003008000e908001eb04f731000a268aac001a080522700e158801e684d4c002e08011050291308030080048b19d370802a032604004e0800161014520808608004fdc28174806a08005f302b8c0c05c0471f8004608002a50088a48078080040719e5c48036080468d002be0801e01baa400360806f1101a4488066069654023408271310008c4858a34cbd000640826e69000948800204f3540012080108507c1c0803408029210ab288809e7bca54006c0810e8b001acc80180800aa902eb6480e42f3414002e0801871013d70801a0805dd70015648004202b24000c0f04740018021c6c004407bacc004813380400760800b5d03f1088008,
  0x1ad02800640800565594420800c08008ef004e18806808581c500005880243c4630001208002d7006fc480060c58c000644d5c68006eb3e65400d823b984001e06dcf000c67cb9a400e4d2fe9c000408003734b54e4801e08310a5000588804e884bbc004e0800dc91465e08026080385700258480287e5cc4001408029d5000c74811e3866a00012060bc4002a319878001e080349d01a7548036080358d054fc08098aed85000160d899c002ab6361000242a8a7800140474a000841d5a68002404625000060c76f40004080025702c3ac803208014330b8e38800a0801f4b00ab6c80cc1acacc0012080f9a3001ba8800c081546f002c70807a02eed4006408005110164ac80360b9b38025e0800e5700107481f426971c04200eb67c00c60807dfb000b4880220800923003b0480060800fb500346880a4,
  0x805e2b000b24800c080268f00ad5c80220801273000cf0803c08000e501cb78801208017cb006fe4802a4ef9c0001405910800249175d000640800d2100769880320b91f40016037f980042080002540790480ec3669440006080aa47005c30804e02e2ec00040800ae70cff5480080a24a6d000014801c080566b00084c80480817c6b00021c85f02088340262ba8b50000c052ab8001445e830000c08001df08003050096590010080098f05da9880a808005c9112338806e08013bb00918480be106e30002a066b34003028bbac004a08173f3001528800648e1a400042dc324002008018710702648040080022301e00c80680800593013514806c0241e40036080032b28d92080040800977007608803e02641c00700499d4000204b6280004132c30000e5e4e4c00e219d8b0021c0800a67007398816228346400aa081dd23000080830c,
  0x80032b11d5dc8012080009d0aba50800208098a70001f4807608001eb0216c08002b68474000a03b808009e08007131134a4810008acbeb000024800e0804be9000430806a080970f001764808a1d3ec800f25986c4005e4061880006093928f00000c80180cc5940060345ccc012008023dd02f61c813e5b7d9000201d519000520800de501260c800e04f93000d24206dc02860199e002040858c090001688098080011b22ce5880300801b4f0020f8802208004ff0a69d480081b1abc00060800125024db88024086f3cb00016080240801f0f00fa78810871c2e8002e54ccfc003c1a177400f80800665031fac82207c8c3c00380800fd91e998c805242a770000805e1600022080119b00a59c800808004453d3a2480360802947002b608064081f867000108806c269640001208006556c6aec80a408044ab000c7486ca08003054ff8c08014612db80006,
  0x146f04000e08020890115a0805a080085903edc4804626bb6000260812a5b0022f48010080a3db0023c4802a08002a1818ee0802c080122901c0188010aa9448008c080010d290db080220346a407100807f430023e480160801b3b1e150080501d67e000180820e550004908004080017f0146e8800208036f7069f2c8022078c6000320800cb322fe2c80100800b29079ca480062ff0d0005a08003f1177474802a022cc800080801367002c3880663a9994002e080050308c1f080140801039008f088016548f940012080ab4d000fa8802a0801a690009248012082156f0007e08042080013308001cf00d92d001208006f70b42e880140803ea10006d08066684f1c000a1a5d70001a080025f2757f4804006e46c008608002bd04d3908130038f1000260805aa9011c748384080f6ad0036ec823a08fcc80270080bdcd001f28801208005650060148010093758500000c802406c2040018080170f0c444c800c,
  0x8000b3080013303bdf1003215ba14001c08041e7013d7c807a080082743400080f00fb1e0002412c7a8004601d844002c6bd1c4001208059ff014f30803a1a9154006c080915100018c82a82a00dc003c0800ffd0050d4802808269a10000e4802ca97d64001e02187800340e121000927d495c000c04123400580800443b5d7cc808602a118001ccb94c000300855ce10001e0804401ab48013008009eb01ecd880f24b68fc039408000fb36306c801208001b7080021d00c979003e0800dd5073e4c8012352738005e0802a1300ccfc8030c3666c0032080138b11028880042091600254335c9800841b515000484a1520021c0801ec50f08c8802205499c004a0808f53009b30805207476c002604df6001e625219c000408005e70056ac80120808dc5000348805a200ae4000c08012c109d3a4802408003774c0adc800c,
  0x80253d012130804653d45c00260449c8004c080205100a260803c0800713004fc8806012433800501c77380004081131d001080802a08a35400b4080011b1c08cc800269dc400030267e60006402fd7800e42d2b50000208003fd0049ac809a080475d0169c880260801b3700889c82a6083976900050081e0080011500d840803abc457c004a09b7e800580811d11002f58804e299f34001e081198d003a50802c080017b0e8258801c08045c700f5a0804e080124101268480725f6460000658788c00a40865abb00003480101c239c004207f998001813261800141bf1f000b4392e880004080065b56b92080a8080144d03ae30802a602c9400480be674003c424cd4022a08c2101000020801608051110021fc80900bda5c004a0800679013c00804239fcbc004043d094008401cd7c020a088eefb0000608228,
  0x4edc240040080058f012f54801e03b6b8003ca33a70005ad2bbd40002a217180006728774004016bb340036080160f0188a08002080d21f00051480d20399680028164658008c05d2f002b6082efc02b2198300038408023ef001968806c0800d3f04eea0803808045050058d0800608f52bd00002c80400a04f4000c1e0dd4008a6d7f580014080b119006370803608002810ddb2480640a2b97100000c805c01f564001e080e171001cd880401708f8004a01c07c0010065a9c000e08003130fb8e880060404ec0006023cc0009c080118d0037288046500b2c010408055510004c48094080155f000f6c80926f8f780394023a00004e0ae504018c0804ce700110481b80829b870004fc801c0801a8901bb64800804225c003c080085d07cdbc8054563b7c009a08000490800097045e41000e08002b30419e4802a,
  0x98372d000024802a0265e00014034768004e08c8b97000044800608040db000430806608008598ebd0480049f9f3c003011979c00d204d478020a1e6f6c005a080075500543080600810979003ed0809e3e0e9c028688bd6801f40800805026b00801e096e3c00640290ac0060080020b03af5c800e2c7fa0001e08014b7000e148082254fa00006847efc002a0800b11023b80808a089a6c0026020fe00036057244001608000c5015408802c01eb500018080307905f300803c33b228000c97d030003020f9f0009676029400348f4e34011c01d89c00a00811f6f0000e483ae080026b0e9a4884a05db138001808036bb01a668802a3ae814000c080149f12f20c80107c6e0c001a034e28007808119e90001d8802408006fd2b4e40808a085664004c080201d0edb64800808007b503797c8060,
  0x6c0dec008a0827580014080006b032c808018080042d011090805808038e3000a20807e0801ce110fa4c809222a48000244ce578005e676c14000e0867a00064080429d0003d880d4023c30015c0800c910082a8803c7217c000401097400212ba641c024c11973401180800a630578dc800e0a2d7eb000008804609717c001a08e19800340800089080023903105100200800a4903811080040800c0700280880540d4220006e4f3f04008408070c3004d3c804c08040f90209f4804a3b61d000045f1828007e08000c141a3b4805413308c044c05587c00460800bcb0d80c080742f2108002e080305500693c808c0a4984002208069d30016e0805603ff3400ac02d15c0308411fdc00100801d870195cc801202ef08001a0804a7d01f0e480461400b800020808e1f000cbc800c0800d1f07dd4480840da54c0058,
  0x801d35018084802c0802fd100469c80b4024f44001e0217e8002440f39000360801fb500550c801608007cf18b11880660366cc005608051e30013a0800c0801af3013178801603d3a400060805e1b0010b0803212386c0006cbad600054043b88000c3e42200054281e88006c096ca0006a0eb8240018080015d0382bc8020080291109fa0c801e08063e900fe2080060802b4b01507c83463e722800f6080079f041f1c81401726ac0040a7cfdc00a40804783000dcc80be080013d32c3b880561f7c5c0036034640000c0807e7100044880120801bd902783c800c08022ed001084827426fc04000808000d308000df01dd1d00280800de50df9bc80180801ddb09c54c80500448340010080142f000fb4805a27ab0000628ad0c40034082a7990001a4809899ef240592080004f0800335030781007212e4b40012080014b043ff88044080015d019f30809a,
  0x8001bb008d1881c415625001d408004d5018628c00408031d50446a080682746d00082ac39bc00f2b5c138000a080091d008214803e08089b3001fd8802808003ad0061c880020b023c002408dbceb0000148022511ae8003c08020ff0136808038870550000a0819f9d000f3c806e02daa000721065ac010c0802e07005ea480843695940102080008b0d3368843e04fb9c0368b0af7c002a08000971fd668801c08005cb01be40800e0dfbbc002e0800905236b088026470d6400429988a8001e0cf13c003aad377800380803373006a88803c0800175018860801001cec000240805179000348801404baf00028080000b08000f11a1a8100983412d00012080783500314c801c05435401b0528f3c00080828c870003f480280806a07000c5480866eece8002a8971e4007808168d1001a6c800408004fd16596c85ca080003568242880ea,
  0x87c9af00008c80720801b25001d308028bdaaa000ec080358f001c4880e80609d8000808001b70139e88052080061f0037bc806689c68800503d764800d80800257007aa8802a0800b1152f474803a1b35a00026021d6c00ac29868c002008dd7c00166d4370005608069c10006a4801c080015b01b354805a08015290319088054080036db20650803204c124017e080831b0001b080505f3f50001c1d92f8006c080001308000e52cd30100980800fad05e09080520b03ac003c0807187000684817a081fb5f0000c0801208032f3003c3c805c0800647009a54812a08211b100087081d0064850005893924000d80801145016dd080ea080adf30073a4800208009d902a428800608002950986d4801808495c00360209f000060802d610020cc801c03ae24007808000673720fc801a55faa8000601a95400368a0670007c083bca5000498807a08002ef2c276c8376,
  0x80848b002cd480cc08016e1007b7c82680e50d405220800c910842b8801a0800955001fb4805e0339a8005a02328c009e080748900020880120801f91013e7c804608b2ea9000018801a17a82400100808333000f3c8018dc1d6c008008000df02ce9c8016053fb80008358e88000663656c0004080a9fd00399c8024bd7a94002c0800e87033304804e0800cb304aa88800408286b1000060802c0422c80010081288005408008f510728080561e739400180a205c007e11a6f800a8082f92d00009881fc1933e0030e15659c004cd875e4002405befc002c0c1a5330000048442081c9f90000a880380844fe7000188800648772c00580a79dc00020803c43000b6880220801e25002c948008019d24000c09cbec001c03786c001e08186430015788066080007f08001cf01d4b500420800e6b25b9a88020081bbd70013b880460b91e40044,
  0x89a86b0000208262080025701a1b48296b16f50006008151750009b08034080026926f7488014a2fbe0003005654000480800aab026ab0802401a308005e0d1904001e2bf59000d40806e930016b8807c080159101deb0800652f17c00c608001a308002ab054af900120801aff005f648078080055171dd74804a78905000280894fe70000c0808c01c568000408000ad04bc6081220fe834002e23478002a80885f550000d0842a0800557002db4801e1ed020003c080b327005028801812ebc8002616decc001e054c100016132e04004e08014b1225528806610001390a0e0c808c080026500826c804c02072400301bb3dc0086102c400010033de0001a080de4f0021a480100931d4003e4eb230006008006d306935080109a3d10001816c8c0001406572800045101b000142efc2800780805c750061788042,
  0x807d8f000c3c804a5b8368001c08df90004a340874001e080060d009640805e2824140006082668f000558805057af78003005c8e800166313bc002c01f304005e08005d10846a880a80d9a58000e0ac8d4008208027730015788036080097100cb1c800e08000c50509c080100804fff01962080425d479400360800d4f008b50806608000470794dc80c662c62800fcbb90e000360800e754b4e54804208003c714bb30800808002dd0c9760801008002e36ab8408290048620030a100006108000c7031045020c080049300770c80160800dbd09f1f88078080204703523880140814e5d0015d0806408214d3000b2880147ce8c0007e08000e3028ce4804e08001610108e88004080fabd003f6080260800199124684800459967c002626b480001e08096ef00063480465a706800380b7058002808002093a8eb8801e28923c0020080058111470c812408054b30281c480aa,
  0x800e27001068812608008bf03ae0c800e11f930004c08040a30004c88050080727f00aa3880cc02cc600018080026916f6308030080b569002350801e083eba300008c801e1149c800164cf58400060800281196260805608370130000ac804c4917cc0086080029307ac50807c0800409023fb8800e08001850204d4805840e804002008068ff013f648064081dcc5000dec808077bdfc028806fcec015608340d30000c88054166c60009a08058d3006a8c80680e9dec000c052c6c0076b94a98003808c85800220a9fcb300000c8012080003b08003fb0fd5c100a401dcd8001e02585c003a0518e8003c09dc5000060804bf1000b1c82000800c1181a9fc81120800fa3003c60805a102b340078081297d00044480720803cd1002b68808c080c91f00148081bc083266f00009880a20801e0b04045482c408071db001f9c802e19bd2000ae080d21100023480a80803be3000a8c806c,
  0x8032290006548036047e0800083f1e2800481186880088080360700043880e41431000084080013305b24884380800fe9157ea8807a08068ef001604800a08002573c4c808044586088001c04eb40005608025f90440cc802408004cf0183bc800c29d214002830eb2c00240808023016a04801a0a27fe7000008803a080043f00663c816e0800a9701c9c8819204c37401520803b59000e30802a08021c10291bc80180b257c003608002bd030320800608012fd009e14805a083ed9d00022081909b7c0001ac5e86b802581424d8004e0802e1f0079048096023f500030080ebed000130802208001cd00b9348006080cf9d001380805063c62000100800b570068408072b736cc00140b740db000004801e0801b2301a138800c08164650017208016392c4c00300d580400200952e4001208001610fb4508016a9fbe400d2698460053a01fa04014a,
  0x80465d003ae8801c01dbe0009c01f548000829979800764f8fe400262265200010080103d01c08080243d53d80096027dbc00ae080a09900e910806e0c51bc00d69b30b8000e08008cb03982c800a4390980014a51b10001e0813c91000734800c080062f0903d4803a047058002608105430006048028bab01c009e08013d90a47108046022e9c017680a7e8026a0809fa30002bc8046080f209000348863e1998ac001808000830698b4801602dd80004e01a79c000208005292877a0804608001d320e7c4802c0800517004d2c80100802531001efc8008080ab4d0001dc8028082752f000dbc801ed629c00020100000d52cf00800a08051df00708c80306416dc004407e4dc002808b86c00120832c5100009080063c04a4003208001af0702e0802e08001cd010f2c80723ba3600030080010f0800209015d810048082287f0002708006,
  0x840ab100003c803008008db9f66b48020371e640426081ea9d0016c0810214c68400340800251636b4c804e0807e2b013218804ad8dc3c0004062e5c00320800239038938802807b9d8004808027b3002d788048080035b08c50880200808041000358805e020a0c00020801f85003278801c0800c5f01dc10800c08003f517cd4880a4244310002e08205c30001a4800c0801da500dddc81c40800d3d00334480640800287056994800803623c004c0d3b9c00cc08000e304aa5480ba08062dd00040883f2082e07500007c8106080335f001d8881980804dd7000fd88128224e18000608016ed000b54801c080716300026480240804e0b0035dc80960800a8b001e308026030cf400120ee2a0002a080be21001d6c806008054a90336c4802420512c004c83f3c4000c08006174d49848042b40d50003e08001f301bddc80163390d800b61122d40166080023b009ed081340800bcf04bf288438,
  0x804c570057e886d01186f8001e0800a9f09cfb4803e0800b5702f170800a0801e0b0084e4800c0800827001b9c8044080336b006af48004080281300525c8014080077906ae94800a097b56b00001880b008003970601a8818008017952003d8809a080555b002c04802a08003730800377005af1002c0966380010047838000c072cc0001e08008e11b2814806e0846bdf0000b8804c786ed0005c092d6c3000028800a8b7c340002080756b0002c08012085423f00015480300803bb700976c8006b67890027608579710002b482020801f010de24081ee08a27403e4109dbc00161495b000020801085003d1c802a0800551004bf8803a0a3836f00000c8026080027700d318802208000c7846fcc800608147310007f8802090b338006408002390bb980802a08021e50181a4801e67e15000380800a13001b8080d00d9fe000605e1520000e086f7eb000044802426876c003a0807ead0143b88008bc85680046,
  0x84c36800a0080116f111378806e02625400426f9e3800120800e3500b9a48024030524001c09726f100000c801a080708d0003d0802a02498c0034080dfc7001c448024084db690000fc8014031d1400520800dbd029b8080080800c8302a2908006083078500007c80241fc19c00840a19540256442cf8016208002ef00606c847a077790001e08000df08002090227f50008c24c4c000c55a6a400182aa214001c9d077c0008080098f0913ac805a3ec920005a5a18ec001e305b10008a0802ec100838480460800acf011910800238890c002209b70bd0000188078d054c8002c0800277015100806608018b304135c8034082b019000114800c080002f968b4480060800107013038803008029690024d880de0800cf1002ea480aa0801b6b03c0c8808405fb1000600810c9f000c7080ea080501b0072a480be1bc4e000320209d4007008005cb15468c80aa,
  0x80aabf0008ac801203015000020800355ae3bd48028088e7c500003c80180808fab001d64801a078e38008a0801369001f2480a608010e72ad54880180531a8003c080013d022350813a08008db891454801c08004cd08f7b4825a03247004d8081bacd0002a081fa0807d3f000314802a29e6b8001205f60c00040800e7500e99480240829f230003cc800c0802ac5025134802008037f3059ddc8042044488001e080164f02d1b4802a080033d03c6b880220810a2d0008048006084ec0d0000788002da5634001608039af002388801a0800bdd18c554800408037c90005948014080620901224480240ab34c000a08021490d49b880720814c6300054c80382c73c4002805b55400ea01e480003808015bb0075d08004026b08002c080f3410004f0802e09a41c01ac02608c017209201030000188408080084102f26880f006d63801981b0858003208032590009dc804208002ab023cf08024,
  0x8038570065a0800c08030d1007e1880204653c80088080b27b0002b88020028f2800900801f9d02052880dc0823a710002a081fe08000df02dda483da080152b0034d080f00c35f00058080009768d06081560800bcf1cc53c8030080006718c00c804a0800c5f137200802a039f8c001c080052f023b7480320800425006970806408000590800679067699003c01dbb000502cda9000dc9c61f800d20385bc001e0818f6100088880200801ca5016a98803008016b5001c58802e080010759eaf4801a73d2580078080013900bd588042630d1c00640800e17001374800e02e0300040049cb0032607b19401620806ffd000f8082980802e25017010801a080310903c574803408002b306398480200222c4001c02b5fc005a080f72d005e388078083b76100034880980805bd5000728818c0800b030506f0802808000a30222008018080238300207080660800dcd0066b4804a0806d73002b908048040e200046,
  0x80279b0007e080d40801e25000778800408abebd000090800c5b3038006e08005ab00786480ea019fb800d008a4863000018813828dd4800e408040f900039081820801e7105c804806a080011508002ab027a6900381c24d803e8058458004a0808c6f00ddfc803c080451300163c800604fe20003a12b994001a081061f000cb8800408173ff001cb080240775f8000e049ea40004add4a4004815a1ac001e081ee1b0004088038a84238001c0848d0005c08006fd00cd28808e080158301ab8c8164b186ec0172464eb0010a28ae3c0036136970002e080015d1b53f4821808001a501c2dc81ec042d0c01fe081a7af000250805206decc00120aed980042080085d00759c803e08006cd104258803608fd6b100001c802e0801d230ae42080020372ac00666daa70000a08086f500498c805a081da6d00067880127b987c003c082e5250005ac8006,
  0x811c230005dc8048458934001a080a5f700245880700d00980048080067f038718808a08009a3009d44802c3f184c004c0803b9f0006cc80086259ac00a60222780090080010d06382885fa07299c024609ffd800140a3e80001207969c000408013490107dc801408136c70022f480240654940052021fc000a80cdbf0000e080076d0099f4802408011fb027a64800608005b3013a808028080b37d0003f08012080427300045c806e275870003c0b46c45000008804ecbc4c4003a665ce8001a0800265080044500d75d001c0801ba7000ccc8038c4a074004c08039e5001e5482d83625fc02040803d91006eec80b80800b6f239e14810425b24402564e3e2800b60ea514002a885e0800240801efd056950803008000c5080015b014831002215bbbc0056080038b00440080480801945015ef0801c08002e30e113880b401cd10000c2c8ff8000c,
  0x298364002427415c002a0807ef10052a8801e898064003a234d380056080040f1577a480120a213d7000008806a08033cb0012b4806808084af00fb0c80120804b070006e0803c0481e80300080009d28e338807c3dd91000f011871001fa0800a8102825c800c0805e3900206c80480800ab5006b14802a08026b300ed20801e1617c4003c080685900304c800a080060708f7a8800e080010700e4dc807c08000a70c77ac80500802231000e5c82dc080757700055c803608d73ff000040804002cdc000600432000048080006b0363308036037b9c00060800b3f001428801443c1f00094024ee80024088f30300012080bc080028300f69883ca0800e350017f4802a08012b5259200803c60e0e80018321bb8002008016c3001478805e76278c001a041618008425e9e00034094848008008002e7243d8880240812d51000c108066198f5c0058084c1c500027c800c,
  0x80014b0d9020801a79925c002a08002a109f6c880340811b67000bd0803ca9bc1800840338d0003208001390262cc801cc1ea7400080839b400462a82080012027dec00540806f7d00350480260801d630262a0800c02fe58002e01dacc001a3f54b801201ee368000c0dd060001e02f45c00760807b190121c880020800c110076048004080095901e9cc801808004071d9184806008006d300480c80560803d33005470803a10d7840042080c665000198805a0800a7b001b0c8092080b2c3000b00804c08000e508001f301a56900b4020d00012c080109d024c48859408028bd02ad8080508d9860002e08227b90000cc8018080033d4ab404807ed5760800b408003770281d0808a85baa4000209128f1000038800408000530abf30800e020bc40070213bac001a040f6000360d36340018dbbf24002e08000ad1e41b88134057d40001e,
  0x81bc3b000144813461115c02d619dab0000409c4f8005a0807e91003a44803e08022630308f880060250e405f20800c9501da78803e02539c003c0804b49000494800a08001850b9160807808003054d325080060534e400320801ea10008c08046082ec5b0004ec806c080c8530004148014032c2c00160801d69058188802c7438900022080066503a7f48036406680000c080205f0457088038080009508001f70e41d9003c03278000960804c0d0003d4809004dfcc00780801fe7005b4c81b40800c250053ac8252080958900fb2881021a952c0030900024016a5bfa000082080040f02cb2c8098168b8c00404d52b4005c0800053035df4800a0800d4f0a1b808200c84280001002c52000aa7d821c00663b9840001c64d8c8000203898c0018486f7c002e080094d2650988104080694700023081b604fcb404a8081328300021c802a,
  0x2a47ac002057257c005208001b10348a880385e4138005a08d7b5100001480fa08003b300438080ae080804b0025ec8144b4078c0240b74adc000608010911f5810805a080001708001f39ddc1d003208135cd000a28802214f64c001a1ce58000660907deb00001c8012082e6ff000730803607cef4001c08018e50082bc80620805b1f018268805e08020110059048014089a74000a08211af0001508026080a2c500cafc806a08144850036f080e0080069d00ba50804208000c509dfc483eedbf4b0002cbc0ba800064ff93c00126d09a800160801ec1001044801a05fed800fa0800c071f51bc83c208001a5d72f70802e0804625007d0480481c05fc008c080bb69006cac80360804c990033a0802224267c000e0f2240000a08046df0005c480083816d4003c0def44004608001331a9f28805a0800e7555e18c804e01c2d80090080022302671880060957f6f00000c809c,
  0x80025771be448006080058f25af90803c418b58005a784f64003a0274b0008ad814040108080184300114c813418e3d404bc0c0a7c0178080081526b4ac801208026cb00b7d8803e08007cd02614c80f0080321502489c80640255e40080bf0744002208007eb181290800810000c7123680800a18f2f4000e0802605002c30800a3c79d4001e0bcd0000320812ddf00082480360823987000250803608000ad04a80c80645062a40002239a6800d008001a500ab78816e028824005c01c44400ee1ac29802040800d0300132081460979489000014806613dca8000c080a7b900c37080300268f00058080006708000977df8210072080074b0d3c4480c89e4004004282b29800400800265150948806202779c02860818235001a28802c0800b9b004b40800a080015d10aea48006072de0009c82cf98006003c258007a080032b3255d4801c,
  0x3c060001340805e9f000b08801e080871d000e6c80100802419000b64802408030550059948012aedc5000080afb40001e0800bb70102ac801808004e103395c801802b064008408025cf072b1482d02c5c54046e040c60003a08086a7000cb4804e080085f07f8f0801220da44000e19e4d0001e0845efb00037480160803067007ea880300800a675071f8800808012cd009c688046080df4b0001a4800c08003a908448c80060800eb90fe8688014080611b00652080d6213f3c0066041e68004e0aa44a700000c808a035598015ec14bac001808000b501b96480400b43e4001a0250d8004c0801ddb12ad408140080095f0053c08118080014b04ecf084bc08014bd000b58803c0456600006080062f01035c803e0ab428001e080abd7003a84802208097f7000228801a51a43c00b2345600000201ccdc00948aad340032067a500006255c5c0054,
  0x80088312e2b8805e0829d4001e08003e50114008024080095f293ce8805a082342b0001ec80424b618000120808cf300999c804a0226b800e408002656c980080700210600114052e78006809bb28002408012af35d0a080780814a97000310809008573000762084c4004808495d1000174804e080156712f7c881b0025cf8043e08858830000cc801a036608001c08b62bb000030802a8b0fbc00565ee250001e3a305400364fa518014e08002d702ed04820a1f9848000207f28c004e08024cb001bf8803c080007f102200800c0aced8d000008802a08520cf00010c8036080222500eaf8803410a040000e3e9f8c005a0805d170014b0803c0708b800121a2ab4003c0800cbb00335c80cab8da48004a080c989002444806608a83b9000028801c1c29f0001e0805fc5001ecc8014c25274000a0804723016ed88050528418004c,
  0x1f764002a080059fa5f7808144793488001a08918af00006483a6126348007e78ae9c00300866f400240807e61001014806811db84005202ca60000e0801d3901b77c8006080004708000a304daf900720860dbd00003480604f2d9c00180800d8700fc04801c080ca010002dc8050082e4400ba080058f0028a8847a08012b5002e1c8010080b10700021c800cc826a4004208baac30000a8804808024fb0a0de881406491c8001c4a5f20001a08000679da9fc807e0802b99002ad0801e0821eb90006048028080157f27810c80300800d03001f74800e080ad45000e688024081315d0003e080600d73e0001e08c7f400be080004308001bb0bdca90024029d6000ea06db6c0012080021d00af38802a080179b000f6c8026028d0801148826a001540800aab003ca880fe080a5350001b480ca3e02980038080032907f4188276080807700051481680801541012b24806602a61000fc,
  0x391a84000c0801d99001454801008006fd00ec9480de0801a3f05476880721a8a7c0012081cd99000450801402baa8000a080009752f2cc801208001eb0110d08020080c1c30049f0802e5ae184006808015c1001ffc803a053070003212005c000a080150504d8c886c6158b74001e0807901002790800e04d464008e0cc1c800080a71015000008800c08005770064f08064080401b0155b8805a08280fd000d5c8030080039700b1b4800e3c88a8000a080074f03680480200847777000074805e087a6800c208177a7000bbc809c08001b702be04800a03ddb8000c0800185080050900f961001e0a5924002a49077000da0803a150043e4802a080f3770005a8801208002e327499480520801807000c00800808013af019370802208003fd0242648056080062bd5f700812603702400b403bb7c03461143c0000668ced4001a45158000640851b2d0000488042089499d00003c8030,
  0x805cc30002648038085b1cf00002c82700800e2101489480a0081b6850011c4812e08001c9039b98843c080dc9d00234080a49e13e801440399d0002e10431c001a09839df000020801c08028df0a5fa8802682e0ec002a0506a8001608151a900018c80264e5330001c0250f800120806155009ef480a20800251006f90805a0a8534000c08081bb0018b48098080290300142c801008077e10005dc802a0360000042080032b045bf480e60a78100070605e50004a4ef4dc011230000034a655880e00803c1f000c388070025f68004461d89000881d84a0000c6c18a8004808050c901cf68804e0805f330034bc807808029750025bc805418860400120803db502d66082540824a510004a8846208003d710ff7c800a0e89e0001408129470002a88058023bf8000e07bcc4004c080ffef00312c801a170d20000608003fd01eb548046080002533c5e8806e,
  0x800d8107094080540c7d180028097d28001a628d74004808a134030001deac001c09e784011c08063b302668c80eea6fe78005c0810a7b00070081980800f31007030800a080219700c2c4802007d0bc003c0800b4700245c80160802da10033d8807e17109c000208008bf002528802808062ad0161b8803e080075100eb24800a28888800183566b800200554d8000c0bc5f0010608032f3027fb48030d64c0400f20802329016a2080d608005ab00737480e6080f0470021b8814e31bb940062080b1110091788118080121f00241880540802a010072308180081609f002190830608022f7002fdc80a230e0a000500801cc9094880808808002c508d630800808005e72d98608010042e40003808eacc10000508012085c1ef00007c802a080619d015608801e08003cb04aefc809408bfbc0086852418009c8e48300018530d8000125d5bc4001c,
  0x8039eb0199a08042aebc9c006401c2fc0018080e4eb00039c8006098d74d00001880140807f87000530807808000b30b09c0804c0da4a8011a019b240002289370001c7809a800208a78280078b5eba8013e02192c01201252dc00a00804325030d2c80a4080138b1246cc830616d96801e0400258006409e6d0009811288000120800a9f0902e480340806703011544805a080260f0012c0801805e890004a080f20900679c8018552c1c0010080006b08001c120a5f500d20806e89000318801e02be9c00240801df90068ac80680803e0f010e1c800a084d13700036080240800869004f9880a4a92410004616dafc006008012df2b0e2481d60801a510012b881000899e51000078800c080222b0853808044081c05d0000c8804005509800080808867003b4880700800133080035f00d3f90030080169f001bd880f60354cc002a08006d90044e88002080c00500014c8012,
  0x8004e10461a4810603bbb000f21f5e6c004c0804f85000f3c80360800fa70164888044080341901a56080784923d000a0080289701bab0807e080363b02a00c800e080e447000da88010080166f042f78803e0b56940040a4007c0072030768003e10f6e40570080019900997c807803f4c40076080a6f10005a0800e0801a05008ce4801e0803f790056a8800601e244003a080051b0148c8803c0806dc1000450802a0801b9114ad5c803608014e70010b08036081e8b3000444803e0a0ac8014e08016d90bbe8480300805341003a74803e080862f0137b080940800935051678808404c5000018098070000213711c0064080201d03df2c80082cfcec006a0837793000060801e08031b1005f94814a0f1410002633dd2c00120cbb6000a801975004b4080004908000df040d894006080835d000354804208018a700541880625e334c000a080010f00e3408074196918003c,
  0x802abb04daec80180803a8700119c80520800407c8a480803211950c00ae44e540002a2152dc00c608007e11461a080b81be370019804fec0025808050ef0011d0800c6a009800202cc6d8004c08005a790cea0801408054eb008a9880a2031cfc0190080095f4e939c841c0802777006f348004082ad79000114803c4d855400020800b470b871880289effe8001405866000040903ac3000018805408028030b721080208300900036933c34001c12a824001a1d85b8005e0800581003c9c800c02d63c00143fb764001803173c00362a7b800102352fdc03340800d2d007ddc80140801a87010b94801801db0c00400805d550041f4800ccfa56c000c71cc7c00061f8f00000e062ef4000a0315300024793b18003808182c90000b880360268e4019c08003010da304813a0830000132,
  0x80999b0002e080a60805171017a0c80b60802bfd00e00880242dc5e000ca147e7c023401c19402843a2cdc00286ea714003691e2a00024040ea801283ddbd800e407dc000210080004f080026b044de100580801af3000db0803808de739000040800a4c77fc0024080037101647c803620ac1800300801a11027078800808013df014ca88018080f773000d5880121b037c004c0802ba9001bcc801e0819579000420803e258dac001e0802773024ba88012299b9c0046062b0800740801951029dd0843c2584f802b80c5dd8018c0800be13ce3d08054109e480062069e44004e080109302b8b8801803d0d8009c0801511010360802808005bf4e7b908080080804b004db0802429fdb8005844410800060802d71001efc80600800d69014db4801442c8fc00060cf8c8004e346ff400660c4c70001c0d42f80032,
  0x8026d501212c80367ea9f800500805125014c188078037c880088080006b0cb65880123c8364002608007db002878800c08247af000f20803008004490091008048956b3000ba0801f85131dbc823e080052f02a4808174080189b0014b883960804bb3032c048110080036d007da4804c0801159002454803c0800025080008b72b8d500300813b95000324803202d838008e082bca900012c806e07508000282ee4b000320804541007a44807c080017b01641c800605a5280008021808002a01cb4c001808006d363268c803a08013eb0057c081dc0806c7700062880be028ee400fe08dcdb30000108048d708000064085681900013881a0081201d00228883f6a97e24005e0820357000e70800643dc0400140e5e44006a080069d037c0880208333980046083ebc0012080023b443388805001eed800220800b510028448012087f8c7000030807e080017f024564800e199d38000c,
  0x8daf0000a1c0e54000609aef0000c080041b10ccc8800c0801567007560805c08080ff00c63880120303dc00100806791002acc804208002e3142860803c080118100448880260a18840012080032b03851880463c3444003c2c4c3c005c08170ef000214803c092a64001c13ef0c008a0800833101628802475d7100026082ada30002ec8076897498000e036fd400ee1e180000120323ac007208018b3000a98801e087f0a900002480260443f0004edb4bc4000408008ad01c134806208021410143f882586d1b2801e0081ef3d00015880100810f570002888006080d48d00714c804203c078004e7055340090bee68400de08a222300003082fc168ef8000412ad70008c5b9aa8011a080763d0004e480940800e5701113c801208002dd7bee6880140889be5000050802808008f9009ba0801e08002810a09ec8008198f940010,
  0x47270c000c7103bc002e2dbdd80018866b98004e0800443007af48032080366d02c61880160800a630e409c801a01b6e80046082f6db00038480722f84b800240822717000960811c080059f1ec66880d6083b8c000e080dbb900062081b60800599526ebc802a080396b0651a086dc1e1a88002a01ab4400020815ed10000b0802808001e7080035b012e4100120816f7f00083480480292ec00200e50dc003645f46000220a9735500000c80020abe18005445f3b00010080024b080033502331100060800f4f02385c80c2080055d66f7c0802808a810001e025e8400308bd0f40042080010d026850800e0805f3500f8a480c0029aac008803a2b4003c5fa744002004f16c000a08936290000d880b00801a03001718892a0ba68eb000004801805e03c00f40803b210005c4800608123fb000180802c0800bc3001df8801013b5b8000c08000650a6ef08020,
  0x8000a7031374811022e24400542d85040072731b280034080028d0d9fb0803008005a7003e70808a0801aab00954c809608079070002d080841308480042035f9400022b1560003c060bf8001808aba8007c08004a300a98080f601a12401080b22e4032004d5f4007c081ae2700008480e6080092508ff808150210c2000903989c001981ff63000ee081a7e50000e48038857404003a08185ff000ab0801e08000ad08000b34693d5002a024b4000143098a800061b574c000a1143d8005a0800115b7e454804a08013bb0063d0801c0803a2b0045a8802608003fd0168dc80b20806c5500763880a202eeb40018080469d007b5480860f470804080816105000a2881e4ccc210009c080003b1f46b8800c080075724402081d601a9a4001c080033d02ab34801408000610d3d24800c3d2c7c002a0800e75001288809c080296f04f5b0802a,
  0x139aa0000e15607c0094080011b05ad5c800c080092f014184802002860c00463a8b28003008006c500c498801202b05c006c08a9829000024802c080010f3c80b4801c08011a100f12c805408e58400540800257055e84801808000e5080016f080e2d009c080052705c64c802a08066cd0003c0804e1ec7a4010e0809a13001638805acba1d400ea08001190fcd808084a93ea800da4470340136080094d00367880380e38a800043b5260002a0801087007464804e080123724aad0804404e1d8005a0be294007208000650a9db080460802717014e2c805608055fd001478801204840c001008024f500216c801e080016f02caa8801a06f96400821762e0006e080009d01769c81ea080004756fa9080680761e0030a7f4db4007408086f5000a0480fc08efd4300001480e80800907a5507c817c08002c50335bc800a02f130000614e32c005008450e30004548040,
  0xb65e7c001808e4bf900004c8040080064d05b524800c08004b1004bb4801e08000b50a8930802a0801c8d0520d480481da8dc00382d15f40048028a84002a10926800100800755006a6880780805d1700034883660ea27c004a083d82500008883d80801741095188800a033c2400540961ec00f8033e140016511ec000b008001fd017560802208003d7080047f00f0cd0032080008304fac8804e07ccf4004808084110007c48010098004004a155ed800420a8cbc000c08099d70002bc802a0801169004408800a0bca2400e40800b51aa7d8c8020084a6530000d4801c080a72300bacc800c44b23c001a155588001801f9a800100801cf3008628805c08002a1332d40801602fd84014003f51402a00c904c018c0800b93666584805e0802ff500468080560803f6502f56c813e1a54d8009c0814e1b0004a081b6080012514e9b4803a03f8400030,
  0x46aa140058080fd9900033c8086082e06f00011080480801051037040805a65a5ec07080800ad9039c8c822e080055100b420801621039c00547381bc00140f241400460800b3f0087a8801e080060db5e7d480180800c2f00399c80320802f7d0004b8800605b2940048045434007c0801387006aec801e080500300a6c88006411d74001e23799000089c94a00004070ae8002408002bd0480f080480800a3d03cb40801837c5f00042080089b0aa94c8020080431f0007cc803a16825800484eb8c800202b1ae801360811b6300027c80dac0e00801369439d4024e965ce002080808293003c9081fe065274004e080015d0a624880bc081b7ed0002c080700800ef90178e0801e11c22c001e05f6b8002a0804ea1002a8480500802afb003d4c8012158fb0003c2c92780016080a6d500c29480440804b0b00fbcc80e4080024100c3348174,
  0x800209035d6c807e0810327000810808c4cd488000a050ed400200244dc000a15e55000260c16dc001e057458007c080161b03a5f080480805921001da0834e0800e950c9f5485580a72f9b00000c800c08009a3002454804802affc008a6b389800144d8c30001808000e5021500801c1977a8009609369a900000c80aa08034ff000d2880241d5c0000041711f800324eae04002e087e280050080022300b9f8800608043c7003554803608000ad080050b0149e10006080eb6100091c81320c2bf0004e04f6f407fe08039e5017648809008675b3000058807c08002e3113700801208017270ba66c80120801a690248e88066180001fa1223c803e086998f0001f0802a086ca9f00004c800a08005bf239f288024091140001808036d10396f080080800fb52907808046085914002a1fc1a0009223639c001c0f183c002a080009d20eef0803008002f501d6d08002,
  0x80026900cf7480100801fd300387c8032160fd000700bc3d0000801fae000ca04ac34008a08033a100afc8801408b8621000050801c211ba8004a40ab4c0066080251904ae2880b218f6cc03ae09caf80086080dc4019c080078d1f197c81bc080008b042bdc8036029250002c6d2848006c031420003c08086ef000ed880300464780118885ee8001e08016a902d4d4802c0808da70001fc8064048e64002616c150005408032f9009b1880120800611004c9480306a01bc002208002a1146e80806e08004d50231dc803aab2eb0010e080011900caec81820800dc900245081ec2ab098035a0cdc54006028626400c4080097700461480500800b9b0254a48018141afc006a08007273ed9d8801840f36800380ed00800540801a2d00689080220803d7b047c94802406bcf4002c0893a5700009480160800dab01fa40802a,
  0x818e830012e4800608001d308662880a808005992e15388024ba11d000565fee340028080025f4a21948096357d98001408000891b3a00803a0841fdb0002f4801e358c50021290f514018008ad9402100800ae7069ab480040b268c001a0c67f0000a270c54006e080348100bfe080520800dbd00603c8042080676f003c48803e08070cf012c648054080017b44dae4803a0e0460006025d520003e01c26401c208020470028a08004098cb8004e90f4440026080e61d0002308048080071f017da080160b0cdc002408000b308001750803f5001e08000e512e2b0802008017e100215080340db738003c080f2db000630801808066b9000720810e080e72f000d2c84708ee2440136110388009208000ad12839c802a08045c7006500802e0801d8900086480183ce8a400b698add8001c08994c70000308024095568004a5fe24c005a1a62400156,
  0x8225b900012c804a080386f006f20801e07e80c002808002e708003470297cd000608009f500ff78805a081f849000744803008d7f5d000084800609a98a9000018801408001c900c7c0800408007db1b88688036930bc400e6080fae70002008106084a5610001ec86a4080d9f10002d480900802f7500c20c80de10000473f0070801c082309f0000a8803808079ab0002d8802e03ff840032b29af8003a7d58540096080146f00ca988048080803f015978801e0800bcf43c254802008338170008ec801c08ecec00500431840048083ac570003f4803a080f107001860808008003cb080043f0067a1000a082845900060c80360802a1d01a16080620800067080036d041dd5001c080015d080059f00e16d0018aed074007a30bb40001c0805585000b58800848d988001e080dae900184c800c0806ddb000214802e08008db281a788014122f20000a08000e3086a6c8036022020009636b0c4005a08002e70060c08024080038f080058f005c89402a080dd7d0001a48018,
  0x811bc7000140803008003ad216b2080541e8708001263329c00960809b63000c588246081a4ad001b5c801c0800d01007224802011710400a004515c002a0305d000ba05141400a20801529002718832013fbb801b60801345004d6c8012b38a3800280804339007278802a877a1c00120801915002b8080200801499004c40800a080058f2bbf9c80de080308500c0f0803008019ab08a7508068080071300254080121e5ecc006608005b30206f08028080cc91000300804205dd2c0012c2fc88000e04a474000a08002ab3f03488116027fec001608020110111f08236082cd9b00037c839c65a3040048080150b0040dc80dc104c7c009e07ceb800760801675008dcc811075460c01200826aa30001048012a277f8002208038e10011ac800c08002f9017eec800e080345700fa40808808021c100153080140800db70097888004092e800036082cc4d0001148030,
  0x811e5d00166c805a08000839cfd1080180802f450013c080280c183004500855b2300003080de080038f00c6fc80200803703001b04800c0c5dd0b000004804e080c1e10015a08012a045c4001c080391d033da480f002222400de4c3218000208086c500fbd4801e3b4de800840800283057c2080361d0af4006008e8e9100004c80e4083204001c0801d9903d5cc804a04cc60001208109990013cc800c03b7ec004c080337f03f4bc8008080144500295c80060800bf503305080180802af1001880802e08010c1123a8c80620b39e0009608224a50000c48198080128f0164cc808208004c1051900803601b69c009c022344002a08005d500d0688188055a18003c60bd80032405765802e6080279b0006548078080483100288c800808000711411fc800a0fffa80018080009d2ce1588008082fb6300066880340729900066080207700e28c80186759b4005a080260b0018008020,
  0x10da980024020b3001184b444003f60800a3d07e8ac82c404cdc4002624038000a008004b102cdc08014457df800060824613000f948006080017b05d200801608018d118a9a4807e080048b18613880c008008dd0183a880300801b7300298880de0668dc00320801f9902618880c008007611ccc18801208003050099d4800a08000615b00e080e032ffe00012600574000c05818c00120875221000100800c01b518001c08005170053d08140c1d83000fc8ef85800f60ff17c02e836131c01442e0c54000a0800f4f0130208006080aaab00036c800e0804dc9005e28801e2c942c006ac0a848000608009f7002ea48080032edc00280894e400360829f69000060802a0803b9f051ad480e0080065301f684802e0801a23000ab0818c0806811012048801e1716b4004405179400100807f79001e9c804e080011b018708806c08010af525300806e,
  0xe5aac001416034c003006436c0006048ab80016071304002c080363b06fecc80c608000df435dd88016080042700536482de0e9dd0004202e8ac0006080089f0cb660800a080975b00ede4802c17c6ec00420347b0004e291a9c0060728f5c0042080002b092f908004080860900a99880420659dc003608023d50400c88008080095540de48808408023f9000940810c080135d047d1883980a3c101000008803a0849db100030c800208000ef08001e7069e0100060801ce10093f48096020de80046082ab1d00015c816a080051700e038811808000df08000e3023119000c080025100daa0808c08a4e8000c080079d33fb9080100694b00048080022d0fef4080120807f3d00f294800e0853c89000100809c499828001608012791349f4809e080098f07a12080dc0602e800200801b4f0059c8800c069f7000a86e990000e40280280058081a1cd0005588066b889cc0002,
  0x352800013808003a900c9308006418c8c003c08004cd053fac809e0825fcf000710806402d858000c1e2850006e09ad8a50000148012da24f000180842d6d000040800c0fecd8017804a178004408001152fdc5080a0080080500f8d080cc7f2f78000208013d5009f1c8010020ea4003e091d0800240801c2704eb9080b401e15800220800e755710bc803208026ad03596080460800d4f006cb4808a080004938acc08032080222500745481020801d75007318805408003f5778af0800602746c005208027a700690080440803ba701b6f8819c27dbc002b4080279b01bf6880640800745399570802a5173d400060801e0b0e03d080c00800ab51b86d0810e03963c0098052cf4001c084dad1000354826408001b102e7f4805a0801fa5021210800e08079f701423c80a003b874000271da90008a07cd2c004238c76800820802363005184802c095a140010,
  0xea2b000c007a7b00004508c380060131e3800bc019d3000840800c410012e8817461eca001c80800265197b308028080ca9f001800800c08010a502adc8800e0fba34007c080155f001584806046581c004e0801ce1002a188006086d9c00d8022ddc000808096a10017cc8096125a80006c29d128003c173b3000280800ffb01ed2080180800097a891b080b408176d70007c8807208124bd0014ac806001c6d400fe08050fb001538810686c9dc021e8f37a00030080068516fd0081ba033e4c0032320098008a01e1f400220802b3308edd08024080006108001910291a900cc080032b01c5f080380200800030b88560002205aedc00020836f0d0001a880900800095028a08802e785b4400120802e7900eb0880320800ce301bdc482c408001370800503020b0d0124080a2af00020480b40882bd70000e4809808000ef08002390597d5002e082f7050000f08408,
  0x56e8d00040080010f045ff080aa080016f0159bc800a0920a4b00004880241ab6e00072080125f07f64480140800ce5001ed4800c08000b50aa5dc80305e472c007c40d244028a082a0d3000a30804e0804d27035b2481a82878bc00ec07fd14027617b6a00016333f0c0006d7a2b8001a0816e9b001634807603e0b80006080046300dc448032080f56b0000e8801808004e100c8088024953f60004643473c000208003fd0800647003d91003a08008c301d19c803c3578f40006040e7800c8379e38002e080080503c9248134a619fc048a0800043268d10801808000717d388080120cdaac000c08021e906774c804e972dc8002005e0580022080003d08004a906095502180805cd100700c81980800d8d0014d4801008034bb001d34801e07bf1800200804fdb0020f88040a71468006008001af052c38800808008cb0019a8802853ee78002c08066eb0095f08150,
  0x8001cf1fc59880180a3175500000880720c14cc00060735080006072614002a023318004c090d66b000030801409392800420812f0500196c8022080a213008f4080920803ffd007d24805a03c3b8008864a6b80020080045d06eb288012080024b0131b4801c0b5e24020c9ed44c013c080055700df7480480802e2d09dfbc8008080d1030016848162080015d01431882285959580376080fc61000a8c8020080090770b184806c0da00c001609d8480048080181d0012d8801808d4c9300001880020800d8700553c800c08013370211ac801c08022870013ec80da0801d4b005800802e05130c000e0841945000038805208025e1018e34804e071e38002a022b3c000c08004eb0078848014023f5400242bb7fc001e0800bb900385083c00800287006eb080c008003b3038090800a0832fcb000744803c103a4c001808011d713260c800601beb8000c0cd6b00200,
  0x1d8cc000a7d4450001e1815fc001a0801675013f60803405ce3800242095b000183b3a0000260800c5b09aa74801e33f8d8005a093a19d000014823a080027700785085f434e9b8001204ae4c005208018d101c620801203c864001a080062b099cf8801e08002cf639374800a08015f720dc78800202c9d4005e019f98000808311f9000998802ec54ce4004808007090606e480b4080016708001c90aad850080080094900264480d204fa9000be12111c0032080079f199db08004082b6e50001c880480801951000a38805a083cd2b000114803c0803b5300671480120800805613158844ad5d2fc009008033ad000804841403a98c001808002b3028254800cc5649c000801a44400240801b0500298480060220a0003c08033730013588064080010f0533a0802608098cf0058b4802a901300001c9cd75800020e321c007c0cf5040002,
  0x804a6b0011ec801e080166d0595f08010081e1ab00015080566ef324001e279e38007e0808f23004f9c8034080006514f5d480141442ec000c0a6b740022b3418000380803cdf000710802e080d2a70050648012020310008c08003ad9cc4488034080486d0375f0817c109e880112364bfc000e08036cd0037b88018451f8801482cb39801ac0b924004e40804fcf006978803008197770006a8800e024a9c0042080077300daf88004796e30005a0803f0b009954803c080161500858c80020801c2d0920c080185411500048080002b129800807608076df000954802a08004cfab4140802617774c000a025b600002038c5c00306971ec027c080052f6fcf4c80220ceac000064ec5c4004e08001a3080024100cca900140802acd003310801608404e70000cc803877da94000c090c1cf00004480ac0827cbb000144801208011e701bfc08012080094d1ee574811c,
  0x81eac7000d60804808090fd003f70807008136bd001110803809bc0000700801ef7033ae08030080af2b000840808608003d102122480a808004c1027574810208a75b5000020872608cba0b00004c819e08021af015778801608003376b83a48024080025f0b04b4803e2cd658003408003e512d380801856c2b000062ed52c001208006a106bd60803c08011a70784988002190e7c006a175e300032080939701070c800c64ae6c0016080139d000eb88014128b0000a6b64dec0014095679300001480400801f9713469480540460740018027d14000c8d6fcc001e08003ad08006f1008821001a080144d000e24805208032ad00148880f207be9c000a08020e70a7cd083e6032c3c03f405211c000851fb8c001c01de5c00ae08000df080013901db39008c1166e000e2081056b0022ec80120805d4100076880240c9a50000e08015c5000c34802e210fa800060816ee300012c8020,
  0x80871d006268800c0800b6f006c2080300803cd100044080240800de500591882d008008230023f882260806b75002cf480180ab564001408005150077b48046084a99b0001088074034ac0006a080007f025d64811a0d0b18008cb813e001cc080076d035478806c08030a302d2d0803c08001990151f8804401bb900054080917b005e788198044d6800346a82700008080160f004ba08046080568d01f2fc801408e6eeb00001480cc9aab4c006a08000e56e424080140804c61006ab8801e0800f471a1314805209c7080038022f28011204302c00a8129d14037e08024cd05e548827e01b7ac00280804c5701d214802430e94c0042080dd690006c080742bf2280046174fe4003c071b74002a02b500003c080b66f007638801a05e5d4003c07568c005e0800e1d001aa080a20804cf300054c805008001672ca4cc80300800a3d019b7480481759040036,
  0x80d73f001060801e08003a93b93bc802e08006ad026508805a0800a97056c7c80a4089bafb0000bc84060800e5d4896c083260deb5400100d5da400620800209030b5080460841ac500041480ce0808a4f00adc88010022a88002c0805fe70016f08042080703901b9a4805a08241a900110880762343240090660e4c00060800a7b011fa0806007e1e0004426e688000c0369400012024ed4000a080011508004a3024a09003803ad48004c08008e1060c00803c0807e73000d088080080026b00d2e881600924d800aa75776c00c6039368046031b04800bc080249b0034308022080159b05d1a4802c0c44540006083af2d000098804c0800755003570801818bc40000e29f2dc005201ba80006c0800de70041e880e020a988024401ec60003836f73000f608028c1004c0c802e080170f0c2cb8802a08029ed0217a480260436e8008208029e900e5748026,
  0x2de5c001c08010af01deec800808001eb01741c8028262bcc005c090d6400121eb720005808026dd065970803e08006791b91e4801c02c87400740804297001834800408055a900a194801801b054001e020460008a0525e400120800c250072a8803202b3240028100004312dac4803e0800e09004e98800c08003cb00f520802408000df0132f880ca01a0f4004e08002932555e8829609347c028808034c900118c803404c98c0356719fd8014e0976d40006089c3c500003080303be65000128768c40036081f4990002408008661090001c1b0288000e8bb95c002e2a9900002008016cf0633408084c7a1580036080285b0032248036080e4b5001c60801c080025f0e1168803c2e3bf000de9c666c005a080086900f2408024080025107dda880060801139118d1c80240801d5312b22c803e11eac80012081ee1d00008c8012,
  0x8090430009bc80b20949f80012b60b44000e0804219052978802e8240f4002c49d59c0016080017f514ba88012080230b027d2c800602e9f8003ca0ecc0002008009ef07b700807089dae0004808071590043508038c4f9a0005408024790c15688094080427d00eaf080de260c1c025e081c7c900025880260800fa3001a8c854658000028fb328c040a21080002a11ea1c00081b0b440006048f7000ae2db564001c8d5694001423bf7c003aa77d20001a08110f5001294800a08045d9000ee88024080004f4a8530802608004bd1b46cc80a0105bac004a03289000960806155007edc800c505a0c0006080040f024220800a02ea04003c72216c008ac14c400036080004305bc8c802a15f7800050080059906e560800608002090fe5c4803a08519fb000060808668813c080e08d88230000188018416598001a,
  0x825d6500007c80e4086e85d0000ac801e080063d00c3d08060b5bcd000060800e3b00f70c80582dc2f40032080254b004910805a08035e7025784804208018770044f8800a0819c9300042c806008041150003e48042080006b08005d103fc0100a208053f500174c80201a7e1400105422d400a408f55cf000044802409912400847dcc54004659f41801520800a3d074f2c81427ff65001b8613ae001560857b8f00025c803608001f70563a8807008007c9003e58838695e054001c0821a7900030c800827c254000401bf0c00320817437000698805808030c7001c98800eb8b694001e5abf200060026de0007c1e9468006c082906b000330802a4abecc0018245994000602fdc0006e080df67001514813006cef400ea263190029ca8c2f80378042db80060089c7a5000058815a02a1d400020807b8b00077080a8080127301cfc0802a,
  0x80430f002b1880100803fad00043880542dd620002408e113f000078803c08003c710c3e080440a91b1d0000088010080835d000c7880f00800a61014dd8808a084861f000054801408ae8db00002c80302dc27400520712f8001e18f1d4009e0803d91001d60807c1a9c8801f4080023b343d008478325fb0019a08096d3000d2480729a6a48000606527c000a08a99eb0000a8801808113ef000a688014080009705d5808042080348b000fd4802e08001190ef160804a043f9c002e0800aab728190803c0381180018080293f00064881640800371019ac0801cd4ab88002003507800121d83fc00ac08002a524d89c800e0e75b0004608030910006e4802a080236b004830814403f468003c080023903b910803208c3c5b00001c803008037f700394c80340a43dc0644082b289000a1c8004100001dd9bce48012080014b1ae0508044090e38005203744c000e080dcbd0008f8805a,
  0x719348002e0808e7f00d7648002083c3b50001a8803008052c3000488801c08009890473a080480801c2d05ca3080500800853020d508004080064900d78880421154f4000208004e10034608006d38eec018c0804997005bc48036023170044283ac6c00060841a0d0000c0800813bc7000123d2304003608012b90207a0803008005cb0d0b40801e081746b0008b480461b868800e6487b0403b20800cb3001698802a08006df00a6a480440800bcb3baa34808e2a30f000440800209018e68804208049b5000fa4806008035a1061abc8076080128f0d1298801e0929f40024080017b0127a4800e080187f022468803c0801e13026380801608007c3027c5480b408093dd001e3c801408afd400520800773b50320807a1765f40094080432501fc2c80440570bc04a40775940280080022d0f66b4803e02ac88000c07ba60000c080402b0268888076242eec005a033c780020,
  0x8001e702c238805c0b9aa0017eabaddc026a08001eb3435f082ca084cbf7000354802404ea5c003608011d1109428826a0801a4d04dc94809c080254b007f74800e08e2e970000208042082ae4b00059c801e34ef2000b4057928000c080017f0a4f60806c02a4e800284578a8001a416b040042080a993008480805a08b858f000014801608000e3380160803c081573d001cf8804408043a9003020801c08009f50e5cf880380805da901f528815008010c103a2c880de081e94d000094803a0834a89000348813a0197d4002208012b3014d90802c0800199105db88046183fcc00c601b30003000800239356700800e080018509cba4802e082d6670006a880fe08839e700002c803c0801b3100188c80162b75f8005a08001af068364807208001997b675080020804393021aac80720800fa100608880101807680032da2eec00de2be2f80064080008308004cf05cca1029408004550b776880f0036f480020,
  0x805cd7000ef080420630a400dc0800425124dc4808a552ea0001e0810ad700066c80025bbc200060080485b0146e0802a08015c507865c8052097968025408001f30f93808244080003d044d18c026080258d00a2d4802a27ed6800c06c4658000a129054004808000832cc7b48060033e64000808018fd00299c801808075fb0005bc801646f098008c080abd7003df08090042f70021602e2440010116f1c00245d8184005a082f5bb0005b880060800281054024803c08009770584948048082599100026480320b0f30021c07b83802f4080094903733080d80e23c0000a0310bc0006080122b01d6a0805a079a7c00720800a9300ff18802408000b308001610189c1005408140e9003678803c080006702cee08032496b740006080008b08002690382710048a65520000628e3c400100800b7b03971480424344f00026080229d0007348040080158f0062c48006,
  0x55c35000a83aa280000e080183b000d24803a08015111778708018080576100ad40802c08003f513b3288052080315d0004ec802a0800d870eb590803008016bd04353080140800f5902d93880a80aa7bfd000008802a22036c0058114924000c49382403984eb86c0130020de4029a8c56680278577a68001e080a1ed00be248042080131900a2888004080008906f60080060825feb00009c80021c8a90003c08003d102ba4880488e2838001c03bb50000c0800de50012d8803c2894a0003808013490d3390805e0311c4002437edec005008036bb000a7c801602d1e0002a04911c007a13b728019e021784030c09644dd00001c800a08c760900003080020857140078085f2a500026c804640263003d401f92800fa8f2884001855bd44001208021f10009c0800c7d47f8001808000bf01ca88803e3f9ea400c6,
  0xd8d8c003275dab0000a02a0fc0072468a380026080dc99000244805a0812ea700200880706fe298008c321ee00034351258001a19175c06a6087683d000048801a0f538c000608a50800760991bc002402946c002036ff4c003c5c0ddc00220802ce90bb608801212090c00a81190f4007a0804717001460803403979800260815d9d002fec804e08011d104d8f0811a02888c013813c114000a08001cd039318804e398094002a0801f9d0008b880260800f43317804801002847c004208008331b12a8820604807c00060804031001ee0804c0800239925908808a0810aff00144c81143229bc03da0801c3310ebf880c60816b77001244804c08006a101137c80ae0f3858001a08077e100a24c8016080263b002238800c1f73a00026080092b7359ec801c07aba40020080062342f2fc802808098090001a4801e,
  0x80ecbf003284837811015c00220801bd1011a60801e65f04c003c9ff23400240800a971dabdc80121b4140002008030bf013100800a0802063012f84801408025430885f48052080195b00912081f40320d800600803ffd0125a8800c065ea0007847ecd00028082b4570001e080080a7470000a08fd84003c033834000e08002a1343e58801611520c0006081a8690000f080140805afd0031d880280800b471722a880fc08082430005408084b983980078080008b08003df02f0b9000ec24dac011a02d2a8000c04e0a002be05740c00120802a550016408570080047f00f0e080900802ce301a8c0800c021f98001c080079d096090807e08ae9f1000054803804c414000a080002f22551080120d1db4000c0318e4005a080214f023a00805a08953e100003c8066080002508006cd0a6081004802e410001806d5c0009215ce5400460800a49001c5080ae,
  0x1a81dc00360805ca7000798804e022a04001a11f0d802b8080457d0013b880ba08000ef075a6c8090d3603c001c08000891aac3c802a069318003605dc24006008000356a781480424ece88001202affc003680794800122dad34002a08000d302dd80800608016690027fc802a08046f900726080184f3d7000060800647191f04803020e50c0054080d4b10011c4800c0804d9500042c80420800053080006b3e9f4101520815b400de0800161080025109dee100641422d8000c08000c7080040902b801003c080101f0f4ba880480800c0b0085c880ea08093f700708c80ce080127302a3388030080014b074db8801002440800b63162bc005408002a101c0b4801008003a106c1ec80ea080139f003900804409f6680132080059900d57c801616be58005c01a9b0000a17052c002413c77c002a08002c5027d80802c70b6e8021a096189100000c803c020f7c01f4,
  0x801949104c58800e08020fb0515fc80721220d800be86514c00140aeb0c00e253d5700102080142f00e96480da08003130200a880180ac4f830000088078344468012c0801d9f1583e081c20835c1100012482fe08007451eea6080fc0d5fa800069cfe04000c08000c1080041b03ee2d006e0803457000d4880400800c6d70eeb8807408000c5474c80802817115000080660e0000a08005bf04929c807a02a6980028080016f056478800e20d20c0018383d8c009609f9a53000010802e073d7c00da08264130001c08012335b9400460f17700258080062f0023a082fc74198803be080e101000d44803203fa88001c1e1b300002080210d1126cc804e080014b13231080300a8df000540f43e800fc01e3b0001e3aafa400043d422c0078db5184001422e86c002208063b300099080303f5d90008a080889100e7fc800c,
  0x17655c003e08041b7004898802808c25bb0000188036080217d0979d4804208028d90082088018979ea80050081ed97000e08803c03dab000840805e750010b880720804783000d3c83e208029ab003c60814c157c2800040800d85003f008074088ca83000028800c04b2000024080ce99006848803c08005510800683005cc100280326d0002409a342300001880ae13f1340006087a8fd0000c0800808082b1001a30801607d31c001a080b26d0007d080300824cb3000fd08040044f1000300802ddf006450811008003fb92ec1080fc0800fa3001258818a1c467c015e450958022c080006dd1a03080d8080b2fd005460801808091f100027080600804b0d00069082d814350000704f5060000c038448000887eee800124c68ac00100dc2b4000808020c509ff1c80a8787a6c0018080181300275c803c45b22400583b47a4002a0802867003be8809c086e3710000f0803c,
  0x507e40080080015d017314814244223000b67767a4056eb18da8010e08047dd035f9480120aa6b8003001b7f80098142aa8006c0804bcb009f408054078c38005a08012c100649c800c5a7444004203ab8800540800607a30360801c08001cd08001d300c43900202fed18001811eb68002e0824cc1000774802408000b30bd02480080778b4000608015d7016c18807c08179f50011408014111ed8007208675f5000044805a728f000058080eb3f0013b080ea080510b01d3048026080a105009af080a60809991008c0484582f9c5c0076d7eb18003602accc0006080496d000630802008000493b7ef0804008093d70097b0808613c72400060800577010918809c05ce4000fa0800083080016f064f8d02480808551000284809a08024790026b880140800f250104208006080682d0007dc80cc039cd40016080064d080067f002df1000e2927fc003a174d800096,
  0x80089b0392dc80022472f8001e050d7c000a0800dbd0fe1a8801808023dd007db8803840a018002201b53400aea4dd980012c0ba840068d9416400060844257000398807c081070b001ec081aa0873f2500003c806e08000ad355430802a12f1cc00280802b4f006c6c803e0805897009a908046080065b0068948042080244d00276081bc451f3802d8087600900012880dc0aba80014c0803aa9005ab880dc08cec65000090800e0a2c6400840808617001edc803a08ab11f000018803867bb0800420802fc300286480180802ed30a3e2c80fa080020938d78080da0807a6500647c80fa0803941046cc8806c0267000036041f3400180b1dec00b6682ec8000c0800b510032e0801c9b494800360aa844003c060e3400120825a9b000060805a0ca41c00622f55f80058655818003e057094000c0835b49000584801208004e153d7c08046,
  0x803979001744800a0800b2d009ea08024080166f0719288054080143308b3508090082310d000330803e4939340006080560b0101a88054127ba000640807ea70002b8812208020ed0224bc811e080808d000258800c08220000082039b0001c6adbf8005403849000080806d2b004100801208009c700202480ba5e08c8007630b9f401dc080835100d74484300ec25c01220803a5103872080160800ec308952c80260800053037d98800c022250001608003c71c23e480422acba0002c080285100e60880940800b8d03a26080d804aeb000321f940c00280512f40018080118d003ccc800808003fb0593e48072060c38012a080317f00e814800822121c01601b3f0c029a05ce8000140d1d680028080152b002568801a080d0850001e480362b3c580004080059919b4e080800805b0100032080780802965016990837208045110053b4806608001152f6140803a,
  0x2af3a8002a04d784001e05257800241891b000ae0d4f7c00180804333000444800c08002512d0ec4801e29dc90001e08011ab3e24ac80900c8904005a10f1a000722775fc00200198ac01cc080585b000384800e5cb108004004ba9800660800137073f8c803e08005031790c0803003b1a0002a0800dc7058cc480a608003f11be1c0801802aed000140bc88800ca2cb524008c16d05c0210080f5290001dc808e06a200003225598c00c40220ec017c0809319000334808201eca8000c6f3c0000300801a930014a0803e0844d5b000044803a08008cb011a30802608063e900559c80400801d99003ce4800208051a30004a080407387e001a4236e0800062f7f0c00081a0854008a977b88010808002e37ba56881020beeac046008048e50008f48048380a3c0018080685d00285c8050,
  0x28b44003c032d44016608002ef0a7f5882960822d8d000404800c265a8c000a62b0200014a350880006080207d001a2c80dc04716c000c48cc3c05a808080470053d4803a154038000608003f10c63b4805602a3a0004e02cb6c002e080279d0a3128802408015290010e080140800097059a38800a08001610814d48068080008b08001250432bd00360a2ec8003408001f700b7c080443a76c800222c9c4c003e8106b8021c0be1c0019e081209b00386c807808056ad00b87c802e23aee800240800acf04b4b080080989e11000020806408001fd015dc8804835eb48002608000bf01b374802a124cd801ce080121d000cac82a6080016f1029808040080042d02880080780a6b9000245387e8007a0800e8701e1c4812c0257e40024080037318777480be08c77b1000018805c734b00000c0805a85009f98802e08001850ae2c4803c0840fc0036,
  0x80052901455c821e0817beb000d708328089c30d0000c0836c1d8ae8000e12160c000a080018501393880c06623580020080425b00491880161980b4001408099fb0005fc804236b5a00012080258107102480241d9c74000a0536a00018080568d0039f0802a080103d006504805008103a300292c802a0803db5000e7880160800a930a2cb48086057e50000ac610d40014081e34f000a6c809602ba38002e080564d01815c8006080011b389be0803609abe7d00000c808c480e3c012a082694d000dc883f28562dc004e04788800180801d0900155880245c053000040804cfd008118800606192c0014170c8c00d208002f50052d0827a08008f5346b8481942ce5bc00104607f40042089066d0000f080cc838de800300455580024080101f017d30800208055d9001aa4801e156350001801ba00003c08010fd0210b880b2098c040014,
  0x80042502c4a4834c080529302265c804208001611ef048801e209cdc0018080061104487480d4080918500071c8084274ef4004c0800a750d90d48002080017f00c080805408040430585c880a60802eb10018248020449f1400160802653025b6080122d759c0048147b04002c080040900925c800a080009762c4008050080013704aae0802e2c2adc00180414cc00145de3a40040080582d02748c8170080008308000c723ea9d00b430c0dc026208082fd0001e083f0080dc0003c080033d5bd328816e0e688c009e08009a304a350800a0a8864005635da1000640802195001878802a08c15400020800ae7053770801609ecc4100000c80143a3e5c004c08443f500021c80080edca400280801231015dd48032080028d016820802a0800989007724800a97cf980014039cb000540225580024af096000ae22cd6c001008012370108248030b9be9c003c,
  0x2c5a0002e08054f70180b4802a027330005a08005fb1d685c802a08001390179e880380ea90800c051a5b8000a0801efd003c3c806233c0a00034080217d04c8d8803c080033d005280801e482c040096083a9af00034880540746700194c16d68001608031ed01935c8008080149f000b4480fa086c7b50000d8805c0801b6b001220800a08dd04b00003c8086080069d080080f0037c10018084f273000130803c044e8800723658840226293aa801ca07554400840801e490245e4803408017d501413c8018080c919000edc809219f5b0008811d00001040800f4f004858810e0801b0518c02c8072080a7570005388040080157d131448808c0801241002f60800c080043f025eb880160819def0006b4809c080001f3c6f6c806826774c001c085fa1f00003c803c080410b002ea4800e080cce9000308800a080002b08004a31371b500781129ec00bc08032cf0012c4805a0810b95001e9880e4174ad0037e,
  0x801f9700475c8076080080f0097388006081f76900018c80020963edf00002880542d0b000046080003508002f905bd7d405453f0dc005407011c014001ed7c0076082506300061881380800133181a88804e023fdc0338081be8f000e3c8234081405d0035e48072037a900016080afab00188480620800fad0f98008010080040f892aa0801e01dea40038b64c6401320800503b15990803a091464000c0be014003e0b2a367000008805a08001cd2d4bec8198081ea6f00008c803408002c500a82480240800c7302a234802405291400560802d710008c080182652b0002e09cc84008a080035f01b36080360800f5901e3e4802a080025f00ace0802c0806217000458807e04c654006a10b648000c08061ff0025e08050148900002e3cf57c017672dd0800280274c80024073260011401c3c8001e0800ffd000f2481b808bf95300003481a46d81dc0012,
  0x802f2700137c807029e8e40116080e0f90008f8804608010b1010974803804c21c000608092bf0029b0805a0800c070058dc80245c919400a004482c004408cdee900002c8004082090f0000fc80026475400018108130016001c4d0026499592804fe08003590053ac800c06bd6c001213119000c8097540001c0814bb70001088060071dd8005a0807f610030b48012080028302f55080260800b57014e4c805491fae40012095f7800700802185000b288014af6570003c08040f704fdc88018032e18003603d364005a040bb80034080cac3000f60804a080545f00037480480802bf903aebc802a344a38004c080018500acb08068054dc000300801433008b60800408009a904c4b885360801ab900650c82260800e7508fe20800c0801e4d009ee88032431aac002a080047f003130802a0807225000d24801804190c007008029e30599ac80a4,
  0x90c40c001211df280012273394000a413460000208042610063ec80a29b6968004e08000b30a535c80300800fef0173ec8016080003b08001eb31ffb100a80802a4f01b9608024081dfc3000768801ab9d05c0048081cafb00064480c40800035080003da9a58d0266080093505c000801208315410002bc805e080bef9008820818e01f36c03760bf62800320800e3500430c80660812eb100048880229acc140012080014b08001a504398100200764c00046085724100011481d6386428000608016d900148c801ccd84ec002c06623c00880800a3d58b84c800c08001915ceb6c800c080d4330003b48056080002f16fb8080ac080008901e52880e04bf05801120a2751b00000c80ae01de08001e0813b79000b64805c08007510035ec804208147d10005f080b808022310009008060080023b069b4081d608002cf0c4a54822013556401b63e0838003e087c6b70000d4802208a00810000188068081d861000718805a,
  0x8008bf53486080367302d4000c31b8bc004201d0380064c67f50001215efac02460800175080025100f1e1001e08006fb00387c800208007578874a080120802c8700ba048034a7f7cc03e695d23800ae0802a650005bc802423f4c400c608174e5001238800a08000673f73a480540682d4006e0800239007c4081a4080f1930046a880fa05862c000c080083f0e27c48024cabe94002c08000b3028814804607aac00024080003d072a3880e008001c912a2b8802e05baf4002a080059f021498801e0803191000b4c80080805e13000a64804805c23c005208020ff000b28804a13cf84005204ddf00036033bdc0122380f60003c0c42680268080089f3e965880c803df1801f26b16d4004c080013300dd94837e0c3f30009c5a3d0800f00800c9d0eb4b8800608ea48100003c801202cec8002c0803bff00be70804608016bd0187148014,
  0x8297cd000a7c807208002412fb7c0802412e458000408011c5110e508042083672b00039c800e201d1000340a0ae8012c4ec3900008190d0000a2081833d001fac802236cbe8001818c7380012080047f00fd5c80500813d9b000424807608031a90006d8805c080102b149920802a4d77e400fa083ba25000198802a0803f0b01743c803608e8e19000048800c080008b025bc08012080c15b003414804208001750127f8804a23f18c0126080683b0054b88010612b88003c595aa0000629eb0c0042080161b0ba27081ec0800c2f66706881e21044940364080079d4ee99480b008100400520d4328005a080dc610069b480020bee5000420b7ecc0042080452b022b88801c08000a7080040f0194d10014bfacb800dc0802e3f0242d0802a080279b00063c80560804d830048d0805402b2b8000a15f1740062019b50007608000358f1eac803e0800061080013d03b0490024,
  0x3d2400010da8320006c0326280012080009708006c501f20d00080802eb105d6948004080074b1c683c8020087217500005c80be080021d93efd0800e03416c003c08000951fb44c800a7fd6e8007201c71c00d448124400ee08462a10000c080422ad914013208010b100127880080dcb88003a080006b080052f04d79d00440802e25000eb480360f1ee0002808031f7007a1082cc8dfed8006008002e712650883f6019d3c00e80ee32c0072029aa80008889558004209155c00040800463355d94807808001cf019704801a8d72f800343dc6b00054ce0b38004e2a7044004405d994001602c8680030080011b1123f8802a08000a308005ad02183500e60818929000158800a5ec9ec000804d594002a080143b07658080b4645da800d0080051b0632b8801e080933d00030c80c808048ef00184c83820801ea10ae79880d40b4a00022e,
  0x80006708001a302ef31001e088dfc50000f480522cc370001808004430455408054a498f8026c08015cd0112c0807e08016b500d8ac804c03423c008a080db43001878802a0ed444000e0dbe18002208afe13000024801208005a702c4c08096020c4c017608988970000988076080082100a83c80300800e1d01584c8116d959d0016e01b16c00f0080017b00fd4c80047155b400021902080058bf4468002c70e6a00064a1545800063ded14000c0e34cc009077763c001208247000625a238c000a01e8e803020800a9f0ef16480de09d6880120080066500f89881ae0800b650083048200088371d000044804608002e7b4e850807e082ebeb0009fc812e08002e3013498800a1a589c001e08000df01d4488044,
]

theorem S0 : RSFrame.seg 52065430000000 52065430997612 0x410400010510500114414114500045554451055550515554415514151455455455555411555515414515551451515455410550504554411555411551554455055511511414455151551555551411554511515515455455511551145450455411555511455514550455455450551551555554455154511555514451554455515555511555555405555515555551555555555455555555554415555551515551555551555555555555555555551555455555555555555515555555555555555555555555555555555555555551555555554555555451551555555555555555555555555555555555555555515555555555555555555555455555555555551555555555555555451555555555555555555455555551551555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065429991808 0x0 D0 7588 = true := by decide +kernel

theorem F : RSFrame.finOK 52065430000000 52065431000000 52065430997612 0x410400010510500114414114500045554451055550515554415514151455455455555411555515414515551451515455410550504554411555411551554455055511511414455151551555551411554511515515455455511551145450455411555511455514550455455450551551555554455154511555514451554455515555511555555405555515555551555555555455555555554415555551515551555551555555555555555555551555455555555555555515555555555555555555555555555555555555555551555555554555555451551555555555555555555555555555555555555555515555555555555555555555455555555555551555555555555555451555555555555555555455555551551555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065430 * 1000000 ≤ n → n < 52065431 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065430000000 52065429991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065430 <= b) (hhi : b < 52065431) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065430 52065431 RSData.cov b hb hlo hhi
