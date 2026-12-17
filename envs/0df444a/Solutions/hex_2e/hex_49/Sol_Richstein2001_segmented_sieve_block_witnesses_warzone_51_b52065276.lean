-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065276
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:48:39.681723+00:00
-- url     : https://prove2.me/submissions/90bcb255-f285-4090-ae17-bca7d6c873e9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065276. Every even n in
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
  0x801ac90031a480061ba788001e080178d25bda48020736084000612a400009a080052f4a85fc80749b76640036080092301f1c8805808674b900016880086e1d18000a08000a301fe0c801a0473f000360804fa9001a6c80662717f8017428859000e408004810066f886700800dff0767e8801e0a1afc00ea038bc8002411d5700006a3ddb400606a9cbc0014080011926701480182cee4c003c01a3fc006a0800e3b0049208030100007fc18a8080240801b6b1f6248804e0800f4f00138c80020807fc3002a98805e08004fd0a55f4801a056878005a8071c400120becf0001e0801b73026554800c08b913700005c80220469c80036021c6c00300809a9100a9ec800c0803f370118a4804e08034570007f8800220591c000a1f30e0001e08009350460a4800c080080f0036e480084c8214001e081f69700010080c0080337f00158095c4,
  0x80201103f1d0804c65b96800440800c31072890813008006650f02708084080160f2fdc4880600856b37000258800208006074aa00480241bc5bc005208007134e8a18804a080311900a77480d80801df905143c801c55e3240024080016f00ae3c801408003d101de2480185bd654007808034f1080edc8018080023b70d89c86286d54bc00b608000ef01c2a0800c025c58001608006176015fc804205c9b800020826bb7000554800ad25e80009e0805b4b02a6d48046080292300124880442677f0001608016af009e3480621ab0c00024080010101aca88078083e6bf0001e8815c0805a01002c9080100801345096f308020080003508004450ac2b10028080004f70a3a0800c17641800243bf340003823a5300054080045500347880820803c53039504834e341b6804d408040b1004560802a10000715e5714801a13bb780006089f97d0000948006100001335df4080460a74cc008a3b7ba00006,
  0x68514000603bbc8004a02e084001c08002a1044d3c802681f2e000360821973000494808202a6900092084acf5000244811808010bb3d1634808c0800bdd0194ec80520b68e0007e0803fad000b4c807a138ad000704b76b0006e08b995300007c802e0800ef916b49880b40e90d00050772f10007208010fd09f87480d206f80800d80802f41001058801e1fc4b4004c08000c5039a2c80d80800a2102c75484943b23cc0088105a4400180802113001764803208c874d000038803408002f9015de0804a02e99c000a08007090051a8802c08000d3014560804c0800269345138802408000b3225a808012080300100051c80fc1ebb5c001a7aef9000820800119040d1c80da08166a5000c688010080115f0040f88042181e9c001408b4e6900001480580806b410002348032080005904301880223ccffc000c087fd7700006c801e4f0200001aa4081c019e,
  0x180000bbeca1080200805e49001f3080301919b000428a8fec00a6046bc001ac22c26801c8080921500035880541f4ab0000c4f7c7800601915b8010c089bbbb0000c0801a08000430a2334800a08008e1006be8809c08004b10120c080181bb550002c08002d704a15880040800e1d0017d0806c08001f30153d8803c0801efd006360803c08082fd001248856605390c00460814a01000b708074085e23500009880b4087c6f10000408006080094302134c80123a92700070080c3710001508212032dc40090081415b001844800c08008bd04559c801c080824f0017f4801447c8ac005a083baef0004c0804808002dd5f677080dc0c77b800120800b150015fc801e70f578000c08006bb01d880800e0800aab56faac80180810d890036f48088053cac00360370f8001408044d70019708004080228505e9f8800c08000590c02d080683b9ba000b8080022d05eb90844c2c174800ca,
  0x80014b0433dc80120d9330003408000951b0cd88044285340002a080405d001e14800408001990c35ac805a080008303c5d0802608b5bc00a808a88390000648108085cf400a60800251006a68822a080236300b12c8006080296f01e8988046080125f01f0a4806e2d3a70007c3b1858001208010c101e684800208037f102ccb08064080730d000ee8804e020a0c003008075b50012fc800e02915002201f71f002a2035f2c00340800653ad1e7c81320801537017ca080121ddf84008613609000120ad50c003a0801393001fc8806e08008e103e48c806a0245e800560800df30547cc804608046130011d0820608004fd0e001480100800d8d02037c81b601f098000808014990ce6a8801608023f90015e4805c04a0a400060802e8500dd68801203b8b4003c077e1c032e0803b590008a08026080020908004250125fd00282a777c011a0800aab746250807e58860c0072,
  0x8166850001408052080dab30002f4801a0680f80060432ab8000a09cd37700000c804e080566b0136688084080009d019e9080605dc690004808a77d900006080380802077003b5081c647c1cc0048082c83d00005480e00817fa500262c82ac085da27000044827c33f8fc006a8a5910001408497fb00005880246c5fc0005a0805e8500053c801c081de550004a480180804eaf00357c803e0fed9800767c5354007808001010f816c804e0800ab5002df0803631a6c40032180000b08000711f592100c4777e28004a08007c3002aec809a08005cb010830803c080006506838880601d95f8011c0809d150006a0801008001b151048080080801a89005210804eab4ba40058080d4b100017481800621cc000208e906500002081c0d844a0015c080119b04b9d880c20801f850066ec80589942cc007a08009230086c0805e0800d2b007e24814a0807ead008a9080b45704c801ee0802615000f94806c,
  0x80007f0447a882a803368800280804dd70006d880560800949100fdc81900807f6300b3f4800e08000df024ec0802e2d9abc0066080205f0323e8800c036900003001a9a0000808019a90037108090081097900079080f00803ec500cbf082560800125a7e02c820608000b3145ad8801e08bebd700002c804209c368001e51c3dc000a080618b000558801ea5b37c0012080253d000d6880480801d71006ac880307edf68006c0800347109320805008000c7080010108cf01000a093754300003c802a7059a800740800313050c50800c080161b01358880460e76e4000e0802dc5003e90807c01c0c8000c08000fb41a1e08002080e5cf0006bc8240983c9c00ae081473d00020083005b900003cc08161210025b88030080092b4187c8800a8c91b4002ac98760001a0485d40004080299b002514802a2e77300012080374f03f7bc80060803653004320802a0836bc50003fc802a0da7a800bc,
  0x8000c1734e2080141268a8000c0989e1100002080345670180092083440500062c800c084ba6100014c81320800da300329881740800a9303403081380874c000822893a40032080030126ba188052236cf40026035b18015c5575d0000c08009ad03759880160800fbb375c9c80240800c11001b6c800c08018eb05e2248042080003b09caf8802c32bcf0001e384b0c000a68e6e000480800175080018d149851002c022e68002eb79a5c012208097800b26b4eac035a0807efb004740800c77d078009e08013f900d64c80a008004696e1cfc835a08001f300a9f88048027c18005001b4b8000c42eab0002a080f5b10003c48022032ad800a2080055d792a5c802a0800577a5a20080320800d0136de14802a08002f5013d18802483d100000c087b077000058804208012c1074174801808003d1009c748024565dcc005a080735b00b348806a044ab4004e,
  0x1a7840078080059922205480961d763000f80801cc90169a0844e08002dd080030500639d029c08004a300b56480060801c8d000f40800a08003b3015ad480920804633001bf880460806b5701287c80080892b3900001c80280215640024b9ab1c009208009a30390d0801e5c58dc000443c11c001a08012232fcd58803aacf10400140800293062ce48048080565f003d048028080152500dc14804e08b4575000060802a08012cd0c330c802c08016af000b248094080074500bf4c802a08009a9106de881be1f9ba4003617fe70004201b134003408394c00c008014e7089a24801a080247f001f90801608035330566ac801a03d4b00066080079d02dbcc80ca87cdb000f609b6aeb00000c814008017e1034d44801ecb1b48005e080015d010d94809e3e5d50009a8151540006287850005a04f614001408040eb018e5c802202d8d0009608008e9002f64806e8d0a4802a4,
  0x80051b2d7a88800608040f7008ab4801a0800ec33d43a8806409d8c0005a05c844006209d868001008056f30040f8809c0801bd91ce1b080420803509000c6c803c03a41c005c3508940102080ee190006b880348a00f0001a08060cd000cf4804201c628004c0800209b1378080480807577000e70801a083f8401240805dd3008d5480d20803acd000a50801e080235300693c80780bae64008c11b4e4001857eaec006c08017e90656d48228080e0e30008b4804e0833c830008a8822e0800d69028b2c801c13d6c4002abf2110000e0917fa900002c800a0e8380006c08e176d000018806c1a3b50011a1142dc00020934e8000408015c1000ed0806056c1f000ec0800329004e988004080017f050e50802608137fb000254804e08004c7020468801608040610003b4801e082a0fb0008a080c00800061028fe0800e0834b6500020c80183a288c00520242100042,
  0x9923c800d21b406401440802e2d0261a4800a7a22d8005408004450e9fa0800c08021af0222a8805a02e0ec0006080037100fac8805a080010f080017b051fcd004e034db80038a55b48001008001fd7cb348801211be0c00180365dc004804434c006018315c000e08011271107e880181a6d8800783482c800400800c250a45f8805a1317fc007a08001a3282be0854c08007b5016aa8814a0c48740016080a0ab008928803c0801b2f00321080380ba8e0004008002330df0e0802a5b743c00380bc50c0052192438008c080065b004220802e93f5c400908737d400145dc0f400c4027e04005452f2fc003e066550000a0800a8501beac801e0b8680002c8dc0c8000aa63be4000c0801169001fa4807820540400688d8354000a04e97801ca08097d300cd0485b2c08c300034,
  0x46b624009008001070127ec80200800611b0eb2c803402e4f40012140b680012a4a00c00200804ac300887c8040b55e7c004a080129700a1b0800c08000ad12cfc88054a047d00006080085905763480761bf76800240801f7b009270804420e5080028080efdb000138800c0800191014040800ea4550400540802d71002f5c801009d914004808055e7000c6c82c408000f106909c82161559e8004408040bd001450806408000834a053884fe08002b3006bdc801a08000c5080024b01f829003a0811bc001a2cacd0001e08042050006348022080008b08002d709d231003c081db3d001998801a6bab74000c0800bcf001bbc8034080220f0390cc8012080075500ae60800e081244f00013c8018a84aa4002402814400069a5880009a1cf824009e08105230004308006081b1ff001c6c80f60800bdd001e58801c6a476000740800eb915ba2883cc080203303f3e0809603c8fc0216,
  0x80122301675c805208031b100664881a40800ae578acb08062067fdc006a08198cb000318801e0802c390acb9c802c0808ad700047c8012080141b116f20805a080153700222480ea0b6b683000008815c0801433010be081d40238e8028c08004b1026460801a37cc1c00829e8968002408570650002a0801e08a26bf0000248008080024103aea4802a08006f7005800819e1c40b4002207de80002608b70d3000014807c1d04b400a40802b970283e480040b6dfc001e02703000b60800119205ce48046080016108003d100ca69002490c270001e080863f0133bc801208013c3009690805c080132d00a5288030039ef800280f0888000608004190304a480060800067080008b0834f1001e08000b302897480720817429001170802408000f108001f7067f99002008220910002c880b2080006b1acebc81b00806a0700390c843408784d900002c816e2e1320000408002e34e38b8802c042380000a0800a7f007914806e036730017e,
  0x2d694000c080277f000614832e0800bf501ff38801808e6f650000188056080730d0002a4800c48c1b4001208003d708006c5003b81007e08001af03457c803682eb08001618207c005a0208c800541c9470003001e090000608197cf0002ac8042080908500336080ae0f374401460836c0500005881b608211bd0002b48046080006508001070252c10008081090d000af080340832b250004c880e612c76400c608003718f7d70803a2548a4004a022b3800a808007cd11f69882ca047c2c00120801d7b00d2e080128c6e3c00161d6e50004808001c1015000805a0cefac000e1b4b1000520800c416a6e54804808004930bfa6c806c08107f90003fc833e0800083080008901c9a900220800cfb0081b4802c07373c004c45363c008a08006d988f0208014080115f0c31788012a6ef8c008e08396e900004880240800aa90108f0813a0e70dc00d00804c7f023604800e080002f08001c9110c810012,
  0x80092f0019008016083061d0007ec80144126dc00a2080028d02aef8804c0800137141bd0806c0817a4f000108801e0800fd300f66c805a08000711a0088802a08001b754fbdc803e0807af5014a388228080044f010b388028194868001a82fa8c000cd6792c0544123aa400020800029c93a40806c08000a701f1a880d208a3bf700008c80700c003c003c1281b40006080007f080009702226100020800cb302ee8c80220286c8000e0800abd006224800a0c63a8000c0800a2133ecd080842b6bd804521a8a14001608498610000788008d5908800220800af38a4ac480240802f7d0178bc800c29c91c0002080386f0007408076080131908217c815c080874700123c807808038c50008f4801a1e2528002e19fb54003eae14e0000c08015430a84e88010080e66f000ac880aeab80ac002c08047a500688c80d208005f300fc108022149514005c03f04c005a063020026a,
  0x38d2fc00ac080028d011c04800608007cf10e5a080480800f29005610816e082fb9700039c810e0801ec506ea1880980278a8006c335470001e08be63d00001c8052b08470002c080a4e1000968807e0800f0d013b8c8046080006b080015d03b79103600801597000db0825e5f7ef40030080279b024cb48054080040f050d3c801420840c00060801a8710145880520816fc70003fc800c080018d08001bb04479d00020800a61003ab88028080cc23001458802ca1407000240549c800540800c5f18bb008078080545f000970819c293cb801b60804d29013f4480b608021dd004600808488dbe8001215c3a4001803416c004c081dcf3000a148032cedf88002a1796cc003c085bab90000bc80061a9b30001808003a1014da0800c080b40d0001a881620810cb70045ac8178080191b003bac800e08027190306b8809a08005db20c34c804e0b86c8006803e75800a6095a9c00b6080ba5f0009208030,
  0x806c9b0026a48004614dcc00260802141000eb0801c0800119011e08802a08541c005406176400540800a7f06b9dc806008011a5104f04801208001c9013ef080f0084efb300039084e80809f61000ec080362d42d4004c0819a0b0001ec8032083d47100005880045f8530002a08012af0275ac804208010c10235c8803e08018130ef48c802a06ddc8008a080184908723c808a094480001c08011f50951d880240803517000900801a8bbc1c00c066743c004c70ea5c002008004450472848082080000d080003d97fd11004a08034d300386c803a04a2f800440483a0008408001d3008918806a0806a67000234832c08220df0004248030080745d00065c801608020770014a080181745700054113178007a0800f95001b44828c08049c002408009d9001cbc81dc082515f0001fc81861fb3d0012c8119e8000a08463c000e349e58002408002651b0f20801c02a0d80032,
  0x801ecb02decc801e0800151044440804c080220900a488802608445c90002b4802e25e0000030081034500576080d20742ec01d60c75500118081b9730004e085460928d2300000c800208a44310000d08054080052f0109b8802ab4e63c006c08000d30ed2fc80184e45c4000a4d07780032080023b141d7c80068d495800062af73c004608c2ae90000908024080033d0352c880200800e7d432818801c9c1e900002020d2c006608006070026e080be01b834018c0801c45008b7481100c2854001608001070f420080300305a000ec03f1e8002208001f7007854800225a980002e0801aa7025e54802c08010e742148481320824ec50001b885a00f2558006408000a7080042706d92100260800e21002834801e080006d080026508010900040c1fb0003e0804f6700131c804278db1000700767d0003e08001071ed3fc801008000fb0149c4803c080474d02cc048176135e300036,
  0x80036d246cd8811a085194012e08000a7017f0880ae0815119000394800a45e6e8007408028d50559c0800602d3d4001c255624001e08002e30a50c08020019a00003a0800a930109d480d80800e7d00147c8056acbc5001cc0688080012084d7e300006c8020080279d0009ec801c08016cf28dd6c81380800a130366b4801403841400460800f170254b8802a01b45c000289cf8000060807d33009f4c804e1d7cb8007c080e29d001b60842c080aee500610881e8084bd310001d8800c0c8e6000120800aab01d6bc807e08068b1000b80800a09adf2300000c80180803923030dd4801a0800dfd017e488018090a7800280cb56801e613e774003808007c906d22c801e080022d2e80b08066080035b01b76480120800a8127592080040a89d8003603072c0032080512500a808809012def8003a0811dad00030c802c0803f7902f6bc808a229978001608017cb0053dc8050,
  0x836fd90000a8805a487e54003054a94400300771b400721791f0006c0803db5021fa880fc0806b270083a080b008000c16dba0081ba3e1dd400b61373e0013609fe33500000c80240815e9f0001a4809e070b50004804c3600094080008b7973288014083313300011082d008e51000520eee6c001e042f90002c0800a3105e2f88082b22f6c001a6070c0004e080875900034c829a0febd000ee04faac00140811a13000a84801e91981000106e1750000e0800dc9001da48070080ba4004208002bd17043080f80801ae3009f20800a3a01ac00fe0930b0013c084b9cb0000d880e008002e300fd588346080020b010644803e08008e1006f70804808f0515000040801c26cfb8006008009ef0a8708801808001b107b82880125f4024003c06c5340008652244000c080061f004934803c49b86c00722991580268,
  0x8001158f926080a81f4bf0006008000e5018110829e083bff300015c81460806295003c28801c088212300015080202f26f000221d42ac002606bf0000ee08011c3013f748044019b1c000c1471fc001e080b9150002a88070080245f05a498804e080594b0031ec803608000c707386080f608361c0104c4061c0136080169709060081f8081561f001650804412a658001e080085d02abec80120804ce7000f28801820b438000a08022871273448062063c20003a08003c7050eec80ae08018df0054f0800608001072b6f7480540251dc00081c00f4045c385b8c01860c6d880024080644900098080040805b0100c858801409e810005e0a5534f00000c803008004b10041dc801e99d068008a0808d4100195c805608014d5067fd88018021c58007cc5187002121b4fc40138080089f00245c8064081ce400380803c1f0029a48052080007f032ee0800c,
  0x3bfafc001e08ff6df00001880241015500038080004904f4c0800a0937fd700003c802a08005db07baf880c006502800060808041000ce480480833e6b00005480aa3d91f8002e080040908005ad0065c5002a08000470541c8805c080002b08001010e2a0140520867e40008080051502ab7481540ba51c019a10000d31f9c70800a08068570002dc80087d5dd4002808314650007bc80720586c80036253fd4004808405ad00003c80aa2c1d4800520478a400080931d1f000014812408036230004a48050123afc00b208027b90f4d588018080044f0051a8801208053e90006248008019d5c00040802d8902a78c80ec01fe64001e0800d85085c78800a0876b9500012c80320806d4f0011308036080025108002dd0070850208080812f000b4c816e01cf98011c08002b31001c0801e078f7c009a08056d5003bd0802458cc6800740802af1091460810c08004c7047118800c04f0b0004e1606ec007a,
  0x353e00040080044303d7a0815808004a937303080468bd9640056300fb80040080160909f4f8805093fe38000a19abd4001808016af22b5c480b0080017b00f124870c037764000801cc3c001e0c84b00004080ab19005718802c0803173002950802e07944c0056398708002a08135370034f48046781488003e097d84003a1de8d80024cfe1f0001a0801697002ce4802e080005910a400800e074abc00580f2c3400424da4500002044da4005208025cf0015488132084f5d7000054800e09e8d80052080176302d7a481984ef8c401880802ce100091480ba0237d0000a08005d13f00fc8026064bd0004808018fd135ec0801e3fa96c001c09099c00060800125213840803cd73ec8012208513c700004c80d8032dd4012007bbe4016808031090420d481c80800b6f0276048012080373f009530802e,
  0xe48b800660be494002008147e3000404803c0800347074e6c80220c45f000609921f0001801c8c0001413a4b80096080cec900029c804808e84410000648118080061f0e41ec83c811b24400423d9be8008209d7f4008c5263b400400800133338f7c802c08002ef00e1ac802e375be800540800a571b49e081b808001330341508084080092b011b288054080184d09c88080100800d130058e0807808006cd1ff4d08014044488018c10cbb0003a08029a10016ec80360800161a3329080265a3584001804d6bc0010025b0c00a81590e400020800c89002c6080522382cc000ca14cfc005009514c00580800a130056dc803c03e6f4028a080b599001d7882ce080002b080040f054ead00c008034450007d4800c08009a300408c80080c98cc004811375c0046091d33700001880cc0800a3d1eacb0805008001eb03deb0801808001510d1e008030,
  0x803f650006a08016a44624000c01a85c0080180000d1ab6ac803008842b100002c800627857000b4080285d0065f88366080024b4a6b2481961bb07000360801ea10686ac8026ad82c800125606bc00400801c8b00725480c208339a90006708214047838014c01b77000640800185080025103dcf900140808c5d009d40806a08009a9003b648020051b6c001c021234002408003050654cc803c080db5500077480080baa0650000048010080de4001a3f66b000ee0803dab00876c8002220cd00030023510001605eb84003608001d30213d8809214af9401b4080017f08001f300936d0014084458d0000dc81720800a6700e6a0819803aa10028a080d60f0006ec807e0800a1301fca080d208007574da4ac80a0846564001e065880001a6c1a7400660599800058080161b01e69080188f47e0007808016cf06d05080504a6dd0001e0802027000b8c802e,
  0x342f40028080004f235e6c801e89851800982a318800420eb604002a2db6f0000c0800dbd061348809c02620000540803623000628809a08845d700009c8014219874000a90e3e80048081c46f000bb8813431513001b0811af00066024d0401d4a972340004080567501062c80060a75f8007880d3d8001208058f10006b4801a080015d08001a513354100dc2f242800da082bd0f0001948376084a6630001c8801e080078d00ac8c8048ab17c400500822a1b000adc800a08003b9080045d00697900087ecba800280802da10b662880200805da3000848804e081fde300096480403908c4032a080046900937880b6025dec003c08187af0001e4801809208400660896ed70000c8801c08004ff0228c08060aff80000568c254400400d4124005084675400462c8c98001e04d8740024080004f1b19bc805a080080f0084308008,
  0x8093c7006518800c602870001e0266e4007ea247d80124080a1290044708320080139d10be90803a08001af1bfd4480508c25c4003430c30c005a023640000c08016d3208428803c0804fd9000e708002080298300157480240800ab500dffc805e045ac80146080187d00760c824608005db0038308046081207900060c80b4080166f001614802608030d7000730801608001eb08003e5022c8d00600800133a95ffc801808010bb00969c8030042dec0086249cc80004080684d0042c0803614b14c001a08046130149e0800408012c11a608880b0dbab5800460808f1d00048c805403119400020801609047500805a080042d01060480222f90e8003242def400c4033564038c0839e4003a080189d000ff0803602322c00f808005298613bc800a08007c90424e0807a1c841c00601b277c007665c880029a03c57c010a01a4c8001c08072ef00c600800e,
  0x1bd57800020800fa1002f3c801092ed64001a0279d00046450bf40044436f5400dc080051b0397a4801a081dca5001750808205a024004a080594b00095880a83ba03800a00800d0300d638831a05947c02a4d8aa0401920802ea30009188092488fbc00160804963000528808a03d944001451bee400be0802d6100f9c080de1adccc00203c8b94001c083a71d00012c800c278694001a354140002a0a2fbc0018080771b0006ec801c080061772249c803e0801517323f388036049c54001e081bc370001a08130080011b08002870d4a0105a808031ed00839080900802329001c10812a0800bfb0cd0ec80021000d8002808000c50800295046ea9006c08043af000b1080740263d8005e0a8954005a080ac9d00082880600802065002bf8800c083e45f0005a0800c0ce7a800121d138400140b23cc0004080623b0002ac804243a8500014,
  0x22f248000e08003df1162c480120801c190805488016080262700531c81220609e800582b28e8000e02d284000608020e30006e080ac15cac80014100004f1592e080702fc700001a080002b0800059b1812d013010f95c00d80a8534031a080eed50062c880c403cf00015208000f1021604801e09807d900002080660800fd9015f7c8030072364003608007451d01088064050c40003c5c9e38000c222570012622ac64000204696000b2080018503a4c48002da41e8007c50fb80009e0707d4003c1206f4000a3ac4280038046148000c080064d010090807802b840003a7341fc00980a223d100001480b45c626400b8080010705cc0481fa08004c18a6fb085a40997bf1000018800e08004e1cc9f8c800408002d701293c8014090e9c000c1c57fc001e0800b9b49bc58807c425190001e08028ed0125648066,
  0x1f09c0013e16c40c027608000d30800107030549003669188c002824f834002408017411211dc8008080352d0005ec8010080090702be84801208000e504098080600f2f4000180800fef194af080241c2dc80006089f4810000cc803208030bf003d48801c0805ae5000720805a02d3e40080080009d08000e50413fd02500d9e2400b008008050c0ca480e203976800ec6a03100012022814000a1621f8006808037a3000478801c08000650267f0803e9ac6ac004208006d34a6290800c080020b08004a3022539002808017270b362880d4080017b080026502c8010010089aed100006082de08046d3000c64801c080f2bd000bf4801e080092f16bcf0801e045aec01ee08009d9002ed8804233fe8c0028521a0c00960800f53075288803e0bc54c004602bbf000b4080015d2e10288110078c2800220807fb5000a5c8002080026920d8c0800a05b02c00320800cb91248c880280802e1f0314e88288,
  0x81764b001538804608000710cc51c800608015f70a5c00804a03538c003c083479f00013480460801a7d00d3f8809c08006f10d707080961b2d8400b00806cb3000244812008000ef080025901aaad027c080a04f004a8480540813d330000f480523a5660003e8457140276080229d0105f880160e6cdc00541d972400d2191c40000e0801c81000be4801c0803b8900164480184e22d40012033ee800385be44800061638640010037dac00de0805d5b000e4080060a2927900000c80783925bc0096094cf8023c0654a000280803b110685b0803602ff7c003c3dc83c0072080123701cc98816a09a6455000014805e08000e50ab7c8801403e39000220800407006534802008a26df000064802a26ef78000a0800241007a04812004bbf40044dacaa4014e080b70d001080802a0c6924007e08024850057308044084ff4b000038807201dbc401c2,
  0x63224800123cf68c0054dba514003001c73c005a08002230d96e880c61eb72c001e0802a250014c08052080722501dc04831ac4bf68011e0800a8b003a5c803620514000065708dc00f20801d3f00341080640804b0b01d4188060135ca8001408003b303ab20805405b208001c08000b5080026b0918c1015c080183722c878823a0800a391773b4802a080514701554080260800ed500b3d4800a08009e306aaa0800c08348d1000078800808198bf001e888070081056b000e88805c10bca0002a022bac004214bd38006c08000b50800185020dd10004080030102b24880b4024c00002008026c9100e40807608003b3006684835c2a1a3c00c6080380b07021080fc04a108021008001eb17f90880d20804e35000dac81bc77b0f40010044b740012218d78000236a09c00340b81940066044d60006008001850e5ce0801808018c1039db0801278bdfc001a,
  0xb2e36000420826a9b0002048056110f30000c405b68000a080059f002d5480080800bb7028a8c8034025614003c5ea4e4000608001d302ede8803c08026f5030e7083480803f41001bc081880802ce1046e10800c324e0800a8061468036a080028700c78c807e0801c330d73e8814a08001d304329c802a0800bcf3a545080380801edd0684a0805a02ae9c00360ac880001e0cf214001c080004908000e50808a50008080032b3e6fbc803c169d14001e0800f25022f28802a083b61b00015480161d4708005a08d1749000024800c020b2c0008081dfe1000d24802a083e39f00012880046f0930048c0800ad9010fc8800c083190300012081700800125060980801c08174bb0004388008080004f12a6a8804c0816637000ba08032089f8400d80800d79004ed48180081663f00031481ea080020b015eb880360b12dc006608000e3080013718d081003601b05400140c63541000004803a08068d1001bd88008,
  0x2dea340028081ddd3000144803e08007133631f080064764f400640800cb9301d948086080310303a0908004039d08000208105a10001548058024bf4006607d208003c0800949045c9080b6944f5400845a2bdc00be080098f1716c0828422419800ac0817ea9000d2083b0080006d178000806ccbf8d8013608006ad0f708c806c4d3b2c000c084f57300036c809208018130b1cb88042080e545002ac4801e09edea9000008801c2e0290004e0801835000bf4803e10000136eac98801e080ac6300a2748030080048b4a32c4801c08004b1080067900321d003c08001c108003ad009b35002a0800e8f15f4c8801e12bb1400aa0470180184926a6000680eefd000344daac80024080006b0d7fa0803e080080506adcc82940818b290003dc82d00d2e4400d204ddb8005808000df1e6a68808008031d50005a880542deaa0008a08005bf041974801e081254b000cd0804608035ef0015cc8012,
  0x807a150122b4803a6d15f8041608004bd1eddec806a08028db002148800203cd04001e08011a5040688803467b03000240800af112f1388014084440004608007cd004254801255bcf000661329b4007207782000ce06b6fc0166080bd9b0026588042605fc4000802494400280843f8d00006c80780949fc500000c805c0e41f4005aa441e800880c74e8002a0807381009084800c02972400120cd3c800262e73cc000c0800e7d0036bc80100806e29005994802c1933c4024ad662d8000e023ccc0570cdea94002435c79400fa080001108003d7213bd1000e01f5ac0006035d680022a57fec0096532e1800540a3cb0005c08003f50f971880761ff80c000c080021d258e4c800e031c88004c0800aab0846c0801408b7b770000288004080c18b000390801207a37c00bc08011c50020bc800c,
  0x804faf01c81480220806449014058804208022b709c69c801a083760700013080120da77c0052080076d0566b8809c080013900da7080c2081e62b0006ac80829839e80026052b1c004808070ff0002ec806a0800e2100f52880e408002ab00999081380817e000260ace34006408cf5330000248336620ca0022e0806f6500ed2480a2080045d029b80818e080049301982c80240827e9f000d6c801e08007cf2bd5a0804608000e5080011501f8cd003c0800de706f7ec8026080046313013080060800907014c14808205e0800066b3ff4c00200800a8100398c8042080033b7ee8f08004080075504efd88002080ae6100653c801e08007f754582880605baab8013608002f507533c80440800e090e927c800408000a708000ef049a950060082b9090000548074c19f64009c52376c015c3c842c00160800713011238801ebe689c001808007b508822480ae080023300c1e080740588f800ba037744010c080028d080033d00e3c50110,
  0x8042050158e880b619b644001c08247f900014480d208ae9d700003080500542f0003602b114005a5b4630025808430c30000e0837c01e138000e08007ed0043ac8022080f21b0025c880d2080015b0159fc8012080028700c6c080540800f5b009d3880920805471004b64805212d8300026d3221400040870f3d00002480326d40080042080038f0279d4812a080035f0cffc08032422914011e0813a6b00042080c6080262900183c80da080baa1001ea080ca8d164400120722b8003e0820dbb0000d4803a29fce80002080ba6500013c8006044168000c1ed75000d608001a513e4d4830607b0d8002c07a380000608003d702dd7c804c0c4c44001a92c6d8001e2046940036080155f044300804e08005030183048328080038b009ccc82ba0806ae10102e080460a344c003808001eb0745c4804e1b3d780046257c1c0024080016781b0948014,
  0x8001fd0f9f4c80840806faf0070b48082020e080078080004908004090391c9009230c8b4002208007cf002eb08020080137b3649708036086c78100004c8040246924000611ac18005a59c46c00a208075890100e0803008003d7017dc080b025b6e000d008219050000c0804e080faed004f748002025720001c08000e50250f880e0156b18067809e818003a082eaa700036c81140800511079d64801a080aabf0002088058924d38001808eb3fd000018808a69db2400020814e73001190801e08002ef05654c800616869800520c5a6c001808003a9871614807408044f9013114800a0800e2f67798880662350bc005608016c310792080280807dfb00a1108072080197902661c801a08001c9018c088088080016f0187c88012088bdff000024805008075e500040c803008001370800283071d05001c0204e4008408000e30362f48008db93bc0034084b9e3000294800e08010e709f190816208019a900a64c800a,
  0x28f52000dc0800d2d077e68801202c9ac004808009850077648008298984001e08003ad04bde8809408041f900138080841ce828000208011270069c4808a0eace0004808000a30d4a70801c2107c80036042b3400c6b527e0006e0948940484477f3c003e0814d53002e4080160800b930044c480427f3e30005c081825d0002088064080006d08001eb16797100e00c259000c60801d41011384808a2d325000540801021027a58801008003cb1c4328802a02e7dc006c0800bcb28c38c803e08039ef001b408082158fac0098740c9c0088080160912528c80bcd532bc000a08014b708cdf0802408020ed00460880246d50600032080393d02a29c80040801cc9000894800e5e06e8002409b085700001080dc08010a5001908855a06e2840006080a3e50008988076037f5c002a08053830149888002080187d21b0cc80344f280400a4843d1c0138,
  0x800e710017888344080ac37001ea082aa1cddfc0006080ab5b003e40801e37f554001421ca7c00d6080013753d7508080036fb0014a08c885500001481ba5d9f480062175994004e08064db0236d8801e08003fd0b1ac4805208004e100f078806802a0980088080025907c128801e08005db5086ec8002080678500384880c4080011b0bed40802c0804be3027f58803c0801ef7007d308058080044f032dc0823a24fd7401ec0b274c00740a5cec00460803d03011280801e01bffc001808001150206c4802a08005b367b540805a26946c004401adac009408906fb00003c800e5458c0002408011d100291880842cd0b0001c0800025064cf8822a3492a400062b482800b80806b800920802b9900058c8162315700051c01c018001c16f71000620807b2b00458c800a084ac800060800eb115cce48006337020001e08002e7080036d0066e50002,
  0x8000fb7964b8808401d4300008107de0001e0800641002c7480040800925008154807e082487b0001e081882c1e3000ca1d978400bc080015b0147ac809653ed6801c0080003b08003350a3db900200802195002c0880280800ae700e86880480801e010012a88030083143b00028880260801b4f026e6c80841a2ab4003039493c0112080448f026940804e1d4594009e533e78001c080661d004890800606b6f4000824e20c007e081c69d000a188042235fc40414080015110451c823412b1a40028039d74001e3d9998004808012b50044b8805410000493b2bc0801801ab500012080076101a2d480140804e050013c4807608e9beb000018800e02016401480800a496312e48120384a2c005c08656d70001048052045b70000201ce2c0004080c6b30020ac801a48d790001208430270002fc801c052cec00fe08051f500ed8880063bd4040022,
  0x83b0cb000378803c08031f7001b9080063d511400080355e4009c6579ac000c08018df220a748036094cb80012080006d0a7704802a08132cd003bc0805e08013f90ed92480360800191ade30880c008083650141d8808c0801505005c00804e09a589100001c802e020a4800500510f8000a3a934400b009361c002208005ad009690819a1f171c04b40493bc005a0ebda00024086148009c3055e0001a080006143437480280803a5b00cfe4803202618801260ae0bc000608003cb2940a0800c81a318007608001bb1a79e4802a0802c0f00a038806c04e1b00008081a91b001be080064029bc000608019db02f648801e080152b00134c800c5f8e640046026718002a08580c0044ceab3c00fc08028670019c4801033c0fc0078080bd0d0003fc801e08001750451c88018080a6cf005f8880da08045ef0217c480b2882c0001a4,
  0x46f000040080069d0280808258049050009208329230000dc803608005db456940806c0804d0f034568806a08003fd005cac800c6474540008037cb40040073fbc006208055c900048882ce080136700315c833e080013d022cf0804c080139f0033a880ba0b7c3c0020091e3cd00001c802ebb39c800140800ae77471c0807255525c002e085500000e02e544001e082e7710000b8802a9b938c001e7c6738003c0800ef95ac4608072080191b001cf48010432ffc00c6080008308000c503969100c802428000a00230400008c4c93000a0081e2050000f0800c08021af020808803808028df000928805e084f2403004dc9340200080085f05912c81ba9c38e8004213ee1c00020941007000010801e126aac004c08125030000e4801a080061701c5f880041b82e0001a4585ac007c07674c005008000b3050ccc8220a212e40006,
  0x53b4ac007a05035000120855cb50001cc80c00800c0b00192480240852e5300002c8018080be5b0013848058090b69100003c803007413c001a075110000a9d293c004e0800f5b02a7e0802a073a4c00424a3b9804fec7ef3c02ea5e5d18001808000c12ed7388006083815f00022c800a080134f0e2998804e57e9f400380b99e5d00000480407a99ac0062234998003602709400120805df1017b58801c317e50002612a5c400180220ac00ba097060003409e0e80066080236b00446480b44b230400420801a7b00120081d60800b6f31c2dc80242816cc00a808166db000254802e26f760004a0800e75020f8c8282080100f02bf5881c81ccd98004604725c000e08168bb00053080602e36f00058608fa00006080325900a43480140800b1505b04c801008005ad0507e4803608939c5000060808a080f2bf0016ec8026,
  0x80925700e89080ee08182e100111c807281aad000f610bf6c00020800dbd097fa0801273efc4006c0800ce3616ff4803408323ff00030c802c15c1ac002e084092700007880e4029880004a0802eeb027f34808815198c007a08000bf08000c71ffbf9002ab216ec0016969af80090080086900c438802c080013d3f5d50820e08218e700060c83d4cc66ac0034080044f04c3748078080008901a25c806e0815daf0004d882e80800eb711ab18804c08001c10361508066051f6c0032d0cba000521a7dbc006e3817a000181a43b0009a0849a17000114800841bb94008a08003fd06a04880ac0802135000f00803001e4e0011008003df02828084780800ed527e7308042182cac0008064a74002808002651f455c80182c85fc00080800a630aeb3c80340c42b4002408006475d44c4815e0806d7b000b0080704295a00192019f5c0038080018d00c3348034,
  0x80033502ce44801a07d428006a080074505d4bc80a2080035f01bcf081b608020ed024b94800e3607e800100800d55005028800ecc082c000a083415900064880266bb454002a0adbf5100000880120824235000094803c08008270460048030380e6400160827ac3000090802603b63c000402dfcc008c46096c005a0251900024080033bbed9a8805a01a4dc007802df1405c808305fb000924811a08009ad00e940802408035ef000588800e091351500002c803069d6240030093a34000aadff5800247fbe400014088180f0000688018344588002408000c50323e0801e080485900785c8028080244d02868c80860863eb300012880c408007e1020a0080780800611014850803808007c90199608028080003d08000493e69d1001e0d07dc0036082ae5d0003d8817608153fd000a0c837603987001dc0800dd301ac9880300835cef000058800a01ac1c001e080230b091518802c,
  0x8111bf0001f8800e080043f1514e480300a0a05f0000148012080e0270006088018080094d173fd88042ab4414002a080282104f3d080180804d33026600800608006a305c7ec80160800e8f0010388120080b9ad001e788078080022d664518819408021dd049c70808a0b9949d000004813c0802e2d0030cc809c1bdecc006e94dbf0001e03d1a40114080a4ef0001f481da08003cb04ccb882a608005ad00842c802e02c190001e084ea7b00006c80060814651002bc880180800bfb0c3af8802002181800a208078970003048028276bdc002008145c70001dc80964382480010252fd8004e083a46f0004a4801405efb40084080079f0037b48022203778006c01b8d0000808944000300800b8d7b8de0804c0828caf000138804e9019bc004e01aa900012080b5ed0002dc839c080050900b4e4814a1b6420000c0924de3000018805623f744001c38c7fc002a08216f50000f0826a,
  0x152dcc006237fd180016080121d00ede4808a694e7800ec087e57b000020802208018070015248072512088014c0800f6b003fe084500a4c00014a080da0900364481fe080321d0007f0803c08142430030b8800a0a113c004890c0cc002a039c00005621263c003608003290080d8801c0801e0707d190803608058d50066fc802c0800c8311ae4480280808413008d24801edbab60002c0b7d28000a033c6c004408000df6f00a480b20805d0b003168803c08343b70001b0805408032b30204d880120a73dc000e080556300519880040803bb90038a08038040d90001e6e17e4002e08027ef0a2558804808015bb001878803e0c26101000004809401dba4006008018fd00504c812e107138025c0800b1500a0b0802608110c0088080413f04977c807808000bf094d94825208058ab02172080de0b1e64027001b00c000c080753b008124804a047f780040,
  0xa226dc000e40f0400010080160700db60808401ae680008080065b3792b8803402c2200012022a4c0096080011b0fc3f080185b2420002608024670032bc801608175e50000a880609b5a280012082d7c7000264802a041af0005008096d3000910807c3fdc680062080b9a1000274810e04fd48018405f370008670ecbc013212d180003a486414001808001af08001b100ff9d01e80812bd50012ac80220e3e080006247d040050080017501246c8234055844027008060e9000ca480060804541025048800a0800a81a3182c80320817321000850807c0804fbb000d38802a65f2d4001208030a301d16080540801d1b000af8800813238802be0aca740010180aa400ba080263b00b538800601a7fc0030079ddc000c0829fa10001a4804a08006b90086008064035628000e03a6cc004214d0b8001808002c50089d88016,
  0x80e1b500503c803608003592d657880640800d79001230805a08000c197470c802c087c8f700002c809a6bfbb000ba11b59c00660801d3f11e3b0800e1dfc9c008a01fa000030080018505eba0803a29aec400e00bad6c0204095b4c01d808016c304a40c805a08024df07170080a20801337225a2c80500ddcb40070080031d01095c80fe0843add0000408028555750000c100001f0730c8802c025780003c08224a10001588046256bb40044026254005a0802203001c40809c08007eb003ce880460802eb105c5d48036080005908000b50d1c71003008028bb000a5080024b438400c4088d6d700008484528c5580013209d2e67000014803a080c88d000138800c08000c7080010f016ad1003c08007e1004128800c08003e501a700807805f2500030358590006272d8ac001e080d9570001d08016080005308000fb0bb22501ec0803e29003d748056081967b00080080060b2b8c002e286338001e,
  0x801669002bbc805a080003b08d468802a0804c4b04149c8062080564d0003d080a01586100014080006d4edaf88088080033d014d18809e07e12400460800c9d008af080ce0bcdbd900000480b80813ee5001ddc81640800fd940dfcc81a408002e700518c80cc43c5d400a81226cc0004080de3d00020480304c99a400480801a870111b4803008003c75ccba4800c0800bb94184dc8096080040f0441908012023cc400600801307004c7480b408134510000e4816408001a5038d6480100800e3b02079c8020a5fc3400a808058a900049c83340800cb5044d5480b605e3e800d202ba1400308f591c00300c7a54002a44714000520801e1708ee0c8020080032b0a44ec80100800c07015fcc802a080307d00118881100803b45001078817809c1f8001e0290f400080800e210c1a9c8004983cf400c61a59c8000c08005b3008be080082fd9100208843b40002608021490011248048,
  0x18a9c8000c0800fd9462cc0806e0802f810006d4806a79c4d000080662000048080008907387080480800665013220815015ebc003185564f0001c08128050010f88048068bc8001e082a64f0004ec80360809017006d2080240812271000438805408091c100ced080d80806b0501e00080660a9c14014008024a1001cc480120800de502b930825608023b1104d6c811a0805bb1000870802c080059504bf08804e50e034001e0800e7d0711808006080092f0579c4800a0800647003420805c080044509fe98807263ca0c0022cf2280000608018e50e56748006312978001802eb1800148dda30007227880401a82437bc034a0800233019fa880401a1888004208160f700015c808608010bb2d09c8805e08071d101a3648026080509f00a4b0801e4baec4007608001c901d898802c33e3f000780876123000040806c0808b5d00089882460c7b1c000a080061f2719988006,
  0x442c400c40800097024f6c8042080052703c4388096080096b046f1484c406037400760802b4b05a678806008014d511092880180803f790182888006080108701461c80a402752c00345cf814000208158ad002c68800c71f440009a0e42040032080561501a3f880cc082987f0005b080b2d8a98c006608029a10017a0804208016db014b44809c03cb6400864902980018640a18000c0802d07088330800a0813d8300015c808c057a9c0022100002b10b1e0801a10b6a40042080258d00ae88803a0800b2d061824800208027b9080ed0808e0a5e7e500000c82061773e801f255d11c03c6080c4730012c88112177dec00180819e0d0000fc805a0840c1f0001b0804e080373f000b7c803060ec04002a030fc0002604125400346d734c00140815cf1000974801c099549f0000248014062cd400220802753024fc0807e04f494001a0c2390001c,
  0x9608c0022080042d34f410800e2bc9ac004808062650216c4803002d2240052083a0fd0001e08036083b0b70000548042025cb000e01ceb3001c8082ebe50006e080de028934022c246eac000608000590800449097201002c3a916800220806f11005fac805a2bfd1000aa080042d00b97480160804f91009ed08186080230900126c801e080371b000888801a3ca1cc0004175efc00120905c3b00001880441955000144080483100a22880300840d630002188402081097500425c808208053ff00e61080b00802a9d006c108004080016f2097d88018020718001aa564fc005208011d11892a080840803d33008f58805c0730600022080028307a4fc80020800133198e088160080a4f30002e88134080040f3e2330804e3af3e40064080023300ae6c806e3e771000ba08300f5000614801e08005f303fc80807828a890001208003470247dc806a0877aa7000048802a0445d40008,
  0x800e2707eccc80d2d521480038081277900018880280844b0900004880120800397155f4c8116a4085801f6081cbd9000cb482600803eef00323c800c08067e500ccbc801e080103d115f18804cd45b900006666384006c03003c006004d91c00c002457c0086080036d00fce08036080032b00b62c817e239da801041b19d0002a61f6040006bd02500052b3bb5400fc0810c9f000c2480f894d14400b803ae24000e0810895004208801e0768ac000a051618008c0801d871127b0801608022ed000f3c815c0f8f94002405c5a4005a080021d4aa690806e08003e501425480060f0a280418087f699000138801a416e4c004e07cbe800580805c750009d8809e080007f080014b038fbd014a11676800ba2cb00400460800d13001728804a024dfc005208000c101db5081440805e070008b88008080240b0030c8800608001010354ec800c,
  0x43ec0000608004c77ffc748030088657b000144802a0801237001e0080a80806d3100a470809c051a98001e080bbc001e10890000c60803ca7000504803208000710c3350800a8216f400120800449673e78804413ae10001e01a614001804b5cc00580738fc018e08004a900767880043cd830001e0800b110165cc80a808016330287948008084ab4f00011c804c45e31c000608000ef014370802c05d1b80036b4b26c00b40f6674038801c35c014a0800097030600800c4acad8001a08008f500a15480361481f80172630e64016808003fb005c34801a0802a0002a256604002a04a348006008003f1005f78813008004bd008358800e02d52c00060d7cb000120803c17000694803c066b3c00060280d800067c2d64007608006fb08007db002791000625eb3400382bd494001e0809caf000478805e,
  0x85778100002c801808c8d4f00009480f069016c003a037140003c0806869018df8806c082e4fb000ab0807e08000ad0efab4801a0800a6700a64080d0cd3aa0000c0802a2f001428801808027b300abd8809208059ed000ba480280800529047ff480264defe8000a080010d00ebd4806e63366800de0800e9b0013c48208080028d12dfa4801832028c0320080703900a9e4807608018ad00138080bc08006cd09cba880a2080026b0ecffc81c81ea61c004008011c523d99c8042030990002c080020b01f4d8803408004a30091b08012080138b0063b48030080c2530022ec805a01c72800a4317d500036060494002a8301d0008e01a604003808011a10679848234494d4c024066c60400ae0800463008da0801c0874bdb00007880180ab3a8005a943fbc007807cadc0012024330002408001330800397021499006808ec9950000688064093b1000081a7ac00040,
  0x29ab24000cd7ddf400221248d800080ae4f47000008801c0473100012080e2cd006b4c800c5a43bc003c060fcc017a0e7e88003c173670000c080bf5f000438804e0800649002a84800c05303400180975f0900000c800e0841fbd0000588100080059950f9b8801e080019129373c835c080323500343c804e08006df012bf8806a5d540c009608064a3000be880360806a2b00545480f80402f402ca0810ccd0003f8803a2c8fa40014081d6ed000c34801c1d17bc00bc08005ad01f684802a0800035080006712ba89001801d6080036080016f00b2e4801012264c0054649c44005c080a153000604800408053ab030fcc808a06f0c00008090bbb7000050800408005cb047bc8801408007ed002780801808008a51aa1f08052080085d637eb4801e0803653003ed0802a0812f9700141c806008015cd000d748054080416501284c806e76a67802a6080017f0ec464827608005d51f5d60822e,
  0x180000bd366148030080010126c6f480180801fff00912c80240b64540086080116f40ee6080b80809da90031508048080089b0655e080a8081ed0005003bb1000040dbd3800422f05ec000c0b214c004a080028101b4e88060032ed800b2922eb4003e08005292505088036047164003a08029050024a8804213e4ec01ec08377b90001a48152db55e8001808776530000b880580804bcb00304880120825aa500008480a418a564038208ca4a100007880140800b29068ec080180989ebf000010804c08000a708000c75f0d4900020814e09000d04802a080013308002d7025ae1001c08011c3099d98809e25678c005a05ff7800d60300cc001810587c013a081b08b000e68802ecc9d1400920d6468007c08000430800137059bb100f208049ab010d9c82260ac080006808176a700089080a0080062f00edf080600800167501bd0809820d98001b608000df334d0c802a03d9c001e6,
  0x4dd264001e019dd0005a080188f0075848048081bdc00140809da500cb0c80281b06fc00329d0df0005e0800eed00125480900803edb001314801806da0400080233d4011808001fdc0e52c80120805f5701bd808060080399b0036c0802408006df02e158803008092f3004c3880180801a0500d3088224030f2003a247a644018002debc008a962cc8001c0f2c10000808011633cd300804c09b77800625a5df4001076917c00360ebc6800627b4c4c000a080015b012fc0801208003b900498c80480801229001e3c80780803b71002ea4800c080548f01ad3c8006d389a8003c080003507e000801408480803a208077d500316c801012d1dc00380800f5301237c80226207c00036080150b002c6480480800dbd01343480a808028bb00f7ec80ba080138711c4008242545fb4006c080017500b5f4804043587c00068559a8002a,
  0x80035b01b1c880360569f4001408000c7080037305a07d004608016330014e8803008007c3004c68804a51f23c0010080107b002454801e06a158006208009fd05501c81f602d618017006ec3804de5cd77401b8080919d0001ac806405088c00421b9810001218cf84003e08004bd007fd080280833d030001e0800e0394640046080004f0372d880920a94fc00040a098c0012080151119a3b8803e3f949c00060801b3b0308e0801241e1a4000c08f07e1000014801c0803109017574801a08000c701f958800408005990d767080420828f610000848018109284001e08008f500b280802a08001396d07f480b608061e1007c40859e36b6f40026035d2800360791b4008802e9d4000c102c3c00320802329001f40803cb958e80054a50da0009c0809d55001ce880480228c801b0060488003a08030a301db748092082d101000160800a,
  0x1bc5400240806c7d014f048006028038004202513400080809787001c9c808808010254302e480420801f7500cd50809e4220a4000608b1d970000988010a0ec1800c0083096d000198802a0802e1f000c848008246f34004e080349d00174880642f52600080096220000a080049d2164bc803e0804e0b0009b0803a15609c001a080065300330880220800ae50568bc805c09aeac00340893f8b0000fc80ec08040670015ec810e0806187000a70807c080003508000950ce599000623172c000c0412bc01b20800287030b50809c08022e50066f885b80f4af80076080bc5d0029948020089b7590000bc8004487bcc005a080032b09c6c0801a0829a71000314804618a980001e094ec2b00000c801213afa0004808000fb0fe3108044080017f013d48801c085c50001e08002a1056694803008019cf00cb4c801408034a5072d548010030774004e0801f39004c5080061f17cc001e,
  0x369ac001920733b4002e2edf40000c038ce8005a0802c8100990c802a0d75e0001a080305900073c8034080477d0032dc80120800e7520676080068058b400da0815df7000220802a03fb6c0028081d8e500108c80543b34b4000c14f334003ed88b4000162a9354003893533c0012161180007808005d500557080fc0390080064080078b0096f0813a0800347009c7483c608c481d00005080cc0800463052d688022080191b0009b48036080050b008118807e18e58c00560810fb500016080181b30d000162bc26c001e3e6e08000c0800685002730800678915c001e02c0b8005cc6827001f208013690d1ee480241caabc0046080e101003bb88026a7753c00164242000018150e7000480800a21c518408066080268107eaec8024080004742a77c805082f81c06f608000250b5d60807c815f28004e,
  0x8087c70002208060080390101f2a0803408001bb0f1608802a1101e400061292e8002a61e1bc00320800295098da0809608005fb330194808e01e2b800300331f8001e3b7fcc00869dc130007e08000d309301c80ca080060d032e208038252af00060080013d080025f02d83100640846ce50003d88038080035506cbd88154080f0f7000ff080fc06031802c655442c0082080100f008208809c08011a7086550800608010c9048a5c800608000d308001e70226c900bc08005091b37c082080800ffd0cfe10804808001f3766920800e01bd54004c046cbc00b60806dc301ed00804e0802159114f048142019fe0000c08013f3226998800808003ad0091d8801201cb740004080569b01590c801a08141c50001b8810c080015d0114c080ba08010911a040c800808052eb0014cc80784ad46c00b40640940064080130d00474c80120804297004d58806c0804739020d60803831b97000ee081a8c058a,
  0x801ad70017c48008080063d01d48c802ad1676800be13ac1c0030080082100222c802a09969bb000018801e18e934000e0839c0002e080283105de348074080001316b28c800c6441ec00300800955016e2c8084080163910c36c80be080055116e7808002082a095000074802208001990145f88020084c38003c0807f8d002a8080848eff78004e01bf1c026208000a7080083301b46901c20800c1101b15c83960800d8b090d6880a20bc19c003e0f4898008e0807d3b007cbc804a42a948000c08003d71c48a0803435b5a80002081077d000a1c80066a1eb8007c0409500074082cb330000c880361d0b0c000a05b6c800360671ac000617b9b000320433f4002e07fe900044081a8f7000ea8800c08005811a65d0809a15e61c01aa08013070029b8800e02d13c006c0554e40042207350010e08016c30167848460180000b5ac624c13a,
  0x90d8cf00004c804e668f0002c40800161376f58800c080017f092360804805b4b0001067c650009c0800251047d48808a08002b3820944806608004eb080058f0079390168bd93a8001a06edac005221e37000201657700060085c2d5000050801c0800f29012e28802c08000bf012a6081360800af3052bcc81a608c608018408014990688208060bf4ae000020e293c00a088fd4c003e0213a001661f6b0c012608f835700001880140e8fa00030080394101318080480a5c70003001cc1000a808018a70035c080ac08001671301b880081fcb3800340800053c47010805a080124716ecb4801e080671300c78080269d597c00300a117c0070ab237c001240a6100096080125f00126c800c080008bb672f48626891a40023408095090009b8806ac6275400060822d09000078802a08035a101cecc803224b140006a0276840060,
  0xfced00006080027700a89c8002019a00002208002e337302c80261db270003a0800373004fec805401e9840008057ac400460800b6521c6a880501a16b8004c495180000c33b418003e6361c400a815d18c003a02d40802e80833631000798801270e1bc001408040f900305c804e08e80d3000010800a08001a352a40c804a0935c8000601dfa40036080013705b93080660801e2f018c948108081d64d0006c480640ebbe40018080065500858c83b60c9070003a200634000e080238300ab808060081a0cf000140800c080132d012ba880160801ec5002cac809c1dab6402769ad148011c2a6a60020e0800313080040700b0f500300808f45007f8c800224446000400dc86000380800745020cb080360e089c00220800425007b0080321ad34c005e9c22e0001a084cd1b0000d4801e7885d000c0d14250002a,
  0x48674000240667a800901e704801260806c9b001c6c801e0807b2b001c30819c01d2f800320800a852f80548076d2f01800bc7025b0001208009f702195c81069632a0017604dc84028e080481d001c78811417a650008a144d04000a8f45b800060e9ed4003c4feb1c0140080157f0015c480de080c57700269880365eb5a4002e080003b0468c08030080017b01566080369c7f440006086430f000138802ab08524000e417598003a1bed3c002a080016104b1b0807208003013ce4e4803c0803f0b00041480a20800a9909add0804e0926c4300000c803202083000480800313066f8080824a8b0c018e07ece0001604bdd401ee88da2801c28dd1bc00461db4b8001ea2797400386bd15400540800f59057e7482bc080010f2c523c80620805855006938801202290c00de0b6913f0000088064,
  0x2718000080800b2900635080300802fd1001630802208010f1011fdc800e081c843001750802e0800449038904804e684438004808005d5653b0884dc0570b000c0080075500a190800a08000f17c82c48062124888002e0492fc000e080114500106080160800ed510bef480180808771000f84806208002950f7880801008039250016e080740656c800120808bf70001e481c05c808c01080801c2b119f94801408086a70091fc80b825dfac013a0802e330577b880100800709266c58801a2869f4003a08008270134d080bc0918e800fa02bdf40086043ec801aa3913cc00840804d2f0023a4801c0810a0f0035ac810808018b903b1fc809608f3f6500001880420800e9b29ca0c80140802e570015a48078081012f000104803c08483a300044c80be0a2fa80062080166d03b2ac806a0800185080023b01758100060eabdc00360800b1b004cf880540805ced002be0801e4643040018080049d070674801a,
  0x8007c90173408008b98a900090081594d0022f0801082d370007808028d50024008092765db4004c0802b6f0bb74c80ae0cf04801260800611006534804a081f463000b08814207d6ac00b40800a5700569480240800dfd017a84806846c1bc008a12f8f000120801085015eb4802808002690800469009e3500140802bf302fb8480340808e7500161480d8080090504110c802015c03400d208000ef5b0bf8853e092db4003e0800581494ea080760800101061e6c80660801eef00085880560803413002fbc800c3181cc002808043570004448056069ae800180415e800de08004ff080079d004005001c27894c0062080022dd9c600803c08027b305a2a8800a0801dd7000a14801e0821229000258807208000c708002770127a500268a4fe800c4784f80000e08414af00027481de08018e5207588833c0800053080018d065a31001403041800361227d4000c02327c002408001b10288ac8016080072702caf08048,
  0x80202903a9a881c60800f4703c24c800e08021590030d08016080402b03f5348072084d8000060779ac037a080092b4cbf80806c0b69080004138ba00060033de0005a10ba8c000e0800287082db08010616d10001e080575f0008dc800e0801529040fb880669c8e3c0094ae7d9400fc0803ad50003e480e0082830900011c802a644b280072080014b052294817a08003fb013cc080ca0801c4503819c80e408000c5b637cc805c0a9dec002208001fd00b7d8802008006df00a528810c0800ddb00b79080ce08002ef1d01ec80d0080fd9f00036c807a24e6600094080045d0c79f8806c0804c550014a080b60acfac00109a9adc0002080090505b310802a01d4040070151d3402363c3110000a4faa24000203a2380048740dc8006a0803059002274816a3d6a20019008192e50000c082ae1b92cc001608000670323e8801e225c54001e,
  0x2444b800f60801ae301a19c80180800f430021cc8044080ede50012348016273e5800780805a0100eb98808a0724d400cc081183d0000cc874a0803d85013f3880080800b9b0ec768800c08548f90000508094202338002c091b757000010801e0804d59019aec802a0800883039500801006ac20000201d03c0034080058109ab0c802c0800a39104fa4802a0801faf0178b8800c0802a2501b0b0801e0812017002294806c0800191080051700c045001c01be1c00060576d80006080e36300021c803c0800edb004344809e07b898002424e7b00004767aa8002023c0f800220a5c54006203c1000010081ca8d0002a08038046850006008004690dc550815608023630006c4800c1b3c2c0060033b6c000c08016d31bfac480640804c6700246c80120800035049ea8803208b251d000014803c0803e09002c24800c02cd2c00e40800f4d017cb4811a6eed380030080052f05151882d0,
  0x804445004ac4802621182800340800a9f07a0d08054dc24f8009c080002b2460308014080640100f6b880de3c9e140046080032b0f13808026a005dc044a08019a3000c2080220a1f4e500000c804434fa4400123a99700028122a60000e8a5774001008000a308002570f392500d20801b7f007380804217e1c40012080526d001308809c08002d700e8e080fc01f33801a43cbd60009e0435140006080ae23004738810c0800025080004778c001009e080008b49e544802808277eb000f3c8012035b50000c0804ea1018df8805408e21c900003080c2080052f02987c824a0801c55005c888026080075700281c82a693ec2000901e52c00006bcde1400700c357c00120805399000a50802c0281c801cc080044f0dfec080800800c2f00bfc08006080023b0461d480040d7c3400265028a00054193cd800060816ef50018ec8004c85d9400f834175c00be,
  0x800a2100bb44801e080004f0567c080440802d1f00078880426ba05c001201f4b000583665a0000e0800517017e7c8064107e2c012603285001b068835000200801039059530808a93790c00120867e8300006880540ff7f000880dfc2001ec080038b009678803e08018490363dc800608006b900ac4080040801ec50c0888800803f3b800120802813014b3c80220800a7f58cd40805a0812dd30000e48188080701f0008bc80d00800a3d0a36d480c82613dc0024273a64008408063ef020b34807663ad70005c080094d03d6a8801e8d3efc00ac083c4730001d48062080188f07e400828008001d369ff00803c08001b72241d88012b87a0c00205d767c005a0803a130005f08246c4bb440070080061712c2f4800e0bcb58007c61773000320800d1f28d2fc802a08cf42d00008880460c8454001e109bf0007815a080006c066d680012,
  0x80c56b00013c800a028ad0001e60a5e400500800f0b00bf84816c0890e7b00005480b40890d390000cc802a0b25c0003e080f137000274802a632ff0005a080baf1002b1c807e08003a91fbbc080b21c81a4011c08001e700f91c81600803c430014c481d00857829000134827c32f9bc00820524880012080396b01380c80440c6df40022097bc97000018801a08033a301e08c800408005a70687fc804e080102b10a70082306f652000d8058c70005e08009a90df8848020080143315e57c80060879d77000028801c04b8100006080129701ddfc8060080029304bf3c8050080f1150009748318080064d005044801c08001b115203480860852b410000708012939efc00107caae400060800aaba6a88080360800a490020c4803e0808e630002a8806408004e111481080f008005db012ed08026a7d3740220080e1bb00545480f80802afb017df481c008fd3c00aa04eda00016081088b000384803c,
  0x80635f002fe8800672804c00180839b6f00009c800c0800af30af08c80de080335f0189a88008080bcb9004498803c08000b503674080840aa12f7000008802808250db00049880120800a75005d0c801e0c5418002aa04bd400500e1b9c001205e150000c080eb3f0001d8817801a32800b608013c30038a4801c0803143029064802c6de194001e0808ddf0055d0805a060efc001e080011b023fc08042080538f002b3c823a080044500a4188162080033b8e7474806404a12400020804aef03a568809004415801ce080011bac1d0480d008649db000024833e0199a00022080321d037464800c7c056c00380803e410430e4808208000a708004bd023af1002a08c214000c023ebc004e0efb9800666d2c3c0008080303b0014d4801c08042e30007bc802a53f3a001e66892bc004a049b40004e3e2204001e080002f08000e940dc39015608019490e88bc80e803a9740014,
  0x805e8b00042480ca0800c0b03a5f080060bce2c00841ec8dc00a80800f0d25f2b480480800853001c5c80cc0b54ac00260a78e8006008003d702c1e88048081fad50000c8808a080026b00a0ac800408001910130a4802687a000012406b448006e24240400240800fd300266c8034dba5240090084b02b00009c80360800ae7030f60803c08022b70295388014084de75000200807026aa20015e06c41c022803ae14022e7531b8007264db6c016803d1ec003a08078fb00369080420a014d900000c800c122d0c007a01d800011404b428009603b554006408000d32aac448018082283b0000cc8050080fe050003dc80583cbacc002a080010708002f50268b100120800c257cecb4800c02c52c00120800dcd00e970802a62742c000c080159b00579c8038080023b008c8c8028c45edc01387aa30c0330051ec402a810a71c0046,
  0x2a6840116835dc8006620a29c004608000590e9ca0809819a81000286362a0002006182000060800db7230d34804008003a106c6cc803639ec8800060800b9b8f7eac80186d5aa4001a16f65800047c33b0014a08049550017c4801e080743f001020805a080124114eb9c805a08e60800142d94d000dc0802ccf0831d881c40833899000050816c08fcb80060080fb17001068804a0803b3900069484000800cbb043b6c8042a9aca0002ca2b7880010081e461000108806e0800047540a1c800a20a7f8008008000f108003130261c9000a0800ce30196448024d60aac006e78364000a210a464005a0821071000938800c03e870008208003c723a4bc80140880dc100004c80240807d33000224807c767a24006c0c21b400020309c80042080cb99001d2c82f4080187704d3a481f00800029087c6c815e04af60001644790c0008,
  0xbe31400420800cb308d4c880180801d210b5e48804a080203317084c801e08000c12d9938806608015430051f4801c09ba3e700000c80901bedfc0042080044305a300810a2ffd4400a0080010708001a5025fed01580f726400966c0fb002160889c2100005c82e2d808600090080e423001ac080b440ef6800040a905000360244bc00060800cc700712880060803be301c2fc8056083985100032080160800869031cec80021ccfd001500808233000230801c08005a715d008802a08004eb0032dc801e080b26d000528805408000e54789e0801805ce50007e0800a6f4ab464803208034d3021e908090054ad0024031b0b000042a18d8000c8aa890002a02a0fc001e0805b49002400808c08004435f619881f608028bb00525c8012b750b8001e08092d50006b480240802b3f00078c80060808e7900bb688044319e40016801d1100064034ed801520800fe90017d48190,
  0x19fe88007008ce4290000188020080015d01e72880420803ad500134c803c080001758a8f480045782ec003208006b9010ff0801c9fc738000623e2e4002c08031670075648006083319f0000b8806a086f7850000e48006100038f00ead8804808000fb080014b0c3469001e0802813001f7480a8080034743784480e4080021d00df448054cd8bf400b00332e401720f20b800e6278a2c003c19fb94004003b19c0074082a21d0001348042080006b47a78880e40800335013a2080340800d01002c28801e08001eb08003d1007435001e100000d1000011c2cdc100140809f7d002858807e12c60400521e25c8009c11a5400006080004996f864802c0800fb538587c80700800a973811d4806e08013ff0056e082e8080161b001490810006fdb000d20685ec00e004738c015a080548f003e5880fc082440006608049730149f4800e0801433000db8800c0e614000360a609c007e19944800d6,
  0x800709010ffc811e14554800ce082db890000c48210088fcf90000a4813808000530800125073fc50076080ea890001808008a3f7f0005203eb4400b0087bdeb000034800a055278002002ad78005ab3f4d400520800d4f003cc080062a87fc005c080543b012fac801c06735c000609394800360802afb0705cc807e085e6bb00015082de2e267c0124081a37100012c806cdabecc003e0800565c5ed38805a71645c00726d3a60007c6cb568000608250b5000354802408002830069b4802c0800c0702f4c480ae080199701136080701303800008080073700539080103f1cb0012008008cb099f30824208013f300d4bc80e4da045c0034080040f00b964805a92c778001208007ed040e54800e8294c8002a07f61c000a03e400004e03bd24003c08003d700bcdc802a0825add000228805a080463302dbc4824e080467b0126b8829808025d90022988110,
  0xec574009c17022c008c0c3f740030080052f04735480160801357140e80843805f4f003e6a8ccac00520801369000c608006032e740014080b827007bac8090080d5df0024bc808a1c1798002a552fa40078080013701f9948054080e417000994805407ef640010080018d047d6c800e0802af10049b8801c0822cd900069080840800aed024708800850b1a80058080023bb7cee8806e0801ad700987480280805aa3000594807208001a32182f8805c08035990014e085aa08188ef0007a4803008001d3063e1c8026080b8eb0006e08034080c55f0014e8801e841b0c001a0a686cd0000088042111db40046084a70700004880300805cf900d4b8805a08002d70eefec8012037c800068080871f0024d080400806df70003f0805642ccd4001c18bd6c001202569801bc08030010012908044080011908001f703620900a641fe44003e0399e0007c094e97b00001880560801d35012a348174,
  0xa2c78002408006f111c79080020803857000d3c802eaac25000847582f8000e0805f3500073c802208002c50b3a4880b408031b1000a80800e080069d0a9b04803a08002b3014af0805c080275301514880767095cc002c283594006a155d60006e08001eb7dc15c80a80800e2f21074c824608012b3258d4880400800dcd013ed88024080009d080028101b8a101e80b13b0020497e51803000800e35056cd880300802f0901a6f88012080207d00482c80160aac58000c08095bd00060080240800bcf006048802408011a10033f080b408012af12f91880120805b2b00a3ec801201eb4000a408003b91a2f88811e09c57c002c0805c09001f6480060800f07072538801c1dc3a00018083c5b700021080a2080121d0045cc80120801471146c58803035d1080018080164f001f0880600805d6d000348800e084592900028480761b5970002408003730050b88038057ad8004208012cd200abc8076080048b08007790051a90096,
  0x80274d006fe88472045b94001448d4e4000c0800eb9002ac480600803daf03f49480d20802d43034210802a08023dd0996f48006122d50000608019fd002384802e4c6e1800480804a8900037880380800a6140050880100729d80006080cb5900317480080800841041374800608039cd0005e08042080141b02dadc80044e506400380802abb0245cc8066080c4c9005828803c08f9d45000020806c05354800280800425004f388014080421f0003708016083bfd700018c80244deaac003220022800ca0cec3400ea080050b00fb7080600d8270003e27e6fc00060741c8003c3448900004241e4800f201b02c0082080007f08022080aa08032a700169c81de080111507b450801e0ec0c40032080047fd5655080c0713870003011c53000fcbd06e801cc0800d0f080a0082c005e280000608000e508001610cb0750054149d5c003408125090008ac8036,
  0x8007d3003f188204080010708001b10214e103780800277006ab08006080ecb9000804800c0800805002bd4801e08000973ced3080024ad7fc001e038a7000240802e9700681880846bad00008242bc4c000e080096b18bea0806c087dedb0000988042080100f06524c809a08003d700633080321cfa2c004e080ad5f000230807c08022e101582880a8080029308002d7009dc9000201d89c009008834950000ac80480800bcb07655c80fa0bf9a000e05ee8600256139e9c018c08020ff01295481680829ffb00039c816208036bb0021d88120080609d005a78802a4873d4003e539f980006021a0c006608003cb017060808a091eb2f0000148022083d679000648804e0801b6b1b0c8480020855a8300003880122eec34005a3c3ef000c44665a8003c08006b9641fd08002080ab11000c1c803c0809d2d00dd2c8058531384002c080062304cb8c803c577ad4002e0804b1f02ebd882b83e95c800c8,
  0x800a7f4f4c7c80b013c72c005208024d70f3c0082940800ffd0042188014064910004e080ac150034dc80dc08000ad01fb5480ec08034a500dc9c803c086c365000034801c08001d301379480aa0802573000880800a0800d2b067efc801a5cfd0800060757ac005a42e1e80006080025108d914801c080467b01251c80023da590005e2bdd840036080193100d7e880200800a13002698803009bf9dd00000880100808a41000288804a8cec1c04c608000b3ae9138804a47aa64004e8057080028291408000c1e72f00050080017500d630800408000711047d88048080042708006ad007d2900d48b1a700016754434001a0806b000486b3a40001c6d9db8021208016bd0a9eac815492511c006608032350009908002085fbf100002c805a084be050002c880280953311000018800801fe080010080009708000b504e91900d808000ef080013701c3c900080800557003c88805a0ca8ec002e,
  0x801feb0d9398816a084721500009481183ab35404be99a468005208005d5002ae4802a262020003c08007570032888026080095507abfc804008001a51a1dd480080f13cc003c1080bc00240d30fc001006951c003c0d2144004e08000a708001c10ed979003215c97c000608608b3000088800a01a46c00784eda94002c0810f510006d4802408051a30060d4805e080121d005568800606decc001e127a400066080076d002bd480503f889c005801fa3400c208023a7040d608058037d7002600801faf0083308330400a300004a8e35800060800841009144804e08053ef01bde0800c1a3d18000808026ef0074a8801008266210000a881940801af300167080120801a4d005884800a02e338003e080058190c76c802808007eb09e364800c01ec84039e0801c27026cc8802a543f7c000c482f3c007c080025187a92c80a2129f300156,
  0x82dd00012080031d0198fc80500e8ae4013001ec3c00aa1612880096296f8c005a0adf27500000880421473640028082206100012c801e080232900994880ae7696a40006080025700bf40803208040bd00619480164da510001e0802f4d04fd64801e0800827ba1998801e08081df0089ac81640281140090082fec300021480c608043eb009f3885dc08000c108001150126b100220c50ac004e0802c350542d0801e081e0cb000c3c8012cb9c10001432b2e8003a6f6cfc002a080300d04a6a08002087497500003480160800067080006b02b8f10014080086917dff880040800277a470c08056080079d2c1574807c0801ca5115a348006080dd170003908036178df400543dfb24003c222534001e08000c1087ee8809847a328001808000e508008e9010649002818838800062726f400561ab8a000120c95821000004802e27c1200030080004308000f12a9481003017f8e00084,
  0x8014d5027e0080240803001003c98800408007d30cc630800808bd2cf0000a0800427e238000e084fcf70002ec80a2080f175000208801807fad8025e06f20c0226080009d08000d3048301013e622c5c030608007370205c881980ac3c800360804c5501b174801202464800060550d400200800b5102975c8036340a000010080050b2b52a08014080010f0187b88028080089f1bb0e8802c7c199000187e7960001808006530052f0802a062bf4013208845230000c88084a0a93001cc0803a79063b58803c0827cad000060804e908cc4001408006fd00283c801808006bb012c0480ba080019101d21881560800f6b02ef64812ca1784401ecc7c9fc006419a4e400b0080b7c10010f4803a0802b13003300800c0804b59006c48801e04a844000c83814c004401a0cc005808005d110f92c8018651c54002408001bb08004eb00ac750066080429d0201488012080546101aa3c8072,
  0x4648f800fc080cd570007508048ca1400004ea8234c00260803a67000c58801e042fa400c002f2cc01fe2495600070936780018ecbd494012a080157f114270804a0800cf71bd40c8004087f5130000e480207c3fe40028037884003208130e10002808004960eb80030297b280026080856f00053c8004080010f235074804a808c3000340800107129cd8802008082150064888042189c4400400800b8900bd0c800203a580003a08016eb000a2c80481ee7e4006c2e9d1c002a039f9003023fb944016694c68003da0801145009ea481ea13a9280024080040f00bf70801a0801e8f00107c80960800167037190801e0800e1d03d5048036080026b24a4a8801808004252368b880161bef04002a2da0080006d509240084080004f0ccccc801e0840861000258805015aa6800120800c730018348040082296d0000e48032,
  0xdefa800360800e3b03f6e4802c1ee98c01320801f1b015a10801c076fc8000208059d1011824803c080c4eb00623c805aa435280022080181d091fbc816a0800fb5007a30804e080089b0f4744809c6e78a400360800af30762b0800608018e50029ec804608114dd003c488018083c30b00004880c2294e6c000a086329b000030804e533e14017c080092f0075bc8070080028107d6dc82582fc19c015e0800493005390804c024dc8006678e934006208233ab000328804208143cb0000f4804c080012501f554800e081c50031e0c85b9f000004805a1f9580019c08002a187ad8881b20801da5000d4c8004080df0100660c800c080413302af3c80320801b7f1632a0804c34933800320c97340034da757c0042097368006015cd08003202d2ec0342080d4330001f080100800c730057f0800e0800653b45f9c805e080006b039f18803c0800071080017b0fc7e100060800049080013d0380ad0066,
  0x8001a32d89e4805408012b508e2bc80762a3a98001e0807a590002f4800c080e2af00195c8006080019903c8e8802a1a82840002ada1c0001c080063d01b678801a08150b90001ac800a0800059080028303a141009c2c7f48003608000350da0f4800c08000711f9b54808408070390002c48192109a880068484fa800c008fb28b000028809403d56000240803ab70382c882360801bc50043e481b6080178d0104c08108022450002e100010d2151fc80d433b2c4002234ec78000e6952ac004c0810a7b00032480120cc21000f60801381067ca4805001a71400820801f75000a80800208046330010cc80163f1050007a0914d57000034812a0800a49180b88804278e45400f60f2da800681311280040046ff80050080040700ef48804e0801a7d007ae4805402f024004c0802bcd000dd48018084584d00006c81320800abd8682d881c2083bb4300021c820052256c01de,
  0x50b28006008005d1020fa880780801a890169b8803c072e20001c0808eab0012a880724c5d8c0044080e1ad0011e48016080594d002eb080a21ea8b4035c1f1584044808f3f4003c08002f969ab5480720806a910081788038b9f8e80030293ea8001e1750b4002801bec4001e082a0bf00093080140806d2700ce388042082d55100031c801c080a1fb0001d480260805dd7004060802808000a3080013d016171000839a700002808005fb01a79080560e5244005e0800745172bd8811c080b263003770804e6c82fc001c2d5d6c003e0801aab0305c080b20e8be4023c0fb4dc03f02c17c4002a088822b00005080902fc2f00004081605b0004f880c008000f103c3488096080049dbceecc8054080a6f700abfc8044087ff1500014c800a06ae18001a0800cb9009e2c800a0800eb902cdf0800c5023c80030057ca8000607979400e40802a6b0021cc80bc,
  0xc3f738022a0801d9f0017cc804e210db80076080f21b0053f480b6019960003a15d8fc00060e1f6001580800bfb081a908048cea220000c0802bfd004fb88070080100f0013c880f6080052f074d24811c08034c90568ac80220803afd0180c080500802a9d006da081b44791d800aa624d9c001027fccc000830aabc00a608033b9050dd8804a5a6814001e0a757800400cbda80020094df8002808042cb005418810e0800ddb2dc54c80e407d16c0006080100304708880681c11080042254944009a080004308001a35c54d1003808000490327a0801e0821f73000544809097e85400d83c1a840052020a3000d40800ae50026788060082821900006880700803ed70007f8831a56527c00be08005bf011ec8800603f35401340520dc001808049ab0044ec80105a12b4002c08064f900109c800a0800b231ced0880027c5044001e,
  0x813153000770801008006fb012450801a7e28cc0018096634000608006d901a2c0803608bfe40054130d5c00286d7b5c001a035a080076080094d0059ac8056080723b0004908006169dcc00b873c644000214b8b0003008000bf32a1f0801608000434f44e480260803d73000b48801608e094b00003c805c080060d002a74801c08087a1009e34801204e73802dc08000590b5a40803e035024003c0857d5700012481e614fd8000c4c46c98006808046430479a88010080157d04c8488060060b580014080872b0024e080964a54fc01180801d0900198c82820803b5f0006c0805009e36000129a7414003a08002cf02f9288006080158f00d4348056a4e430000c3195b8004808772800a0080007f0fbef880240800095017ca0802017fba001b006e900006408079c9005bc880566e19dc002a0800b89004af88024080378d0069708064,
  0x800c73528078806e08001c900a58c800a0a56180030080108733d1e8800e6d3c94001c03573c000c080028706942c809808003b908007b500553500f0080d9450020fc83f0080552702cabc80be080023b01e3f080320824be7000094800a0802875008bc8804225926c004a080917b009140808e0805803008f7c8012080026b0379808060984e40005407009800504cbfe8000c0801f9d0081e0808a085830700011c803c0802e25002f5c807048435c004208140570004b08012088f8c00360a9b6000060800db70077ac803808005bf00622480240c8b040016080049d8213d080380804dc900538080ac0801e49000f7880840800a613aab20801208ff21d00003c8036080059f0030308014080a0db007cb88018251b4800460805a2f0056ac807a080045502ef188048021838003a3c5a3c00960822f870004388002080038b0102ec80b22dfd2002ac0801c27006618863062e428001408001c14d26408078,
  0xdea38003c0800c95019c2080b40800e7502b008806e09655c005406df94002a2e85e000420800251080058100bbe500040800ed522d70c811c0800059049bd481184572cc05a03714e40014080875b001bd4801e08002f500adf8800408001f300a44080086fd510005a96c404001602217000980802051002320802808000e301a2b0801a08025970460b4802a083a2bb000128801255963c010c08a1597000024803e77e3900016080011b0ef73c8062080100f18a6a0800c025298000a03b2bc004e081e10700007880680806ca9001f88804c165d50012e08007cf00b09c828808007cd00760c800a0801871002a3080de0804283017a9c801e080571f005268806642c60c001203bb08003c01da3000120800257035d5480de0801025000f9080383d3940012602756c00d82999e4020e080103d086aa8807208000e90800161052aad00420801bbf0114c0800808004e1009bb0801c,
  0x8059d102e03880869a786c019c08008e100a47c85be08102290005b881bc8d96600020092ae0009608324a9000064800a4e94e0003208005ab03ca3c80120803db5005378801608041bd04ac7c800808001b7080085f00aad500061880500030031fd0003008000e310e5f0800c0800bcf0d8cb880121cceec000a0800ae70189c0802659b70c008e080050915b6e8802a0277ec001e042138004223fea400144e3274007c0801999006024817c08089d100082c802e08049970079b08356089cd630000948580080003d080083f0484a50048100001d0a6d34801a08001a3080026b036da10018080031d08003d700a3f1002a080661d00439c801808005d505e814800a0e7858002022ae48000408009c70056108038080c7390006e080820800455091b548012963df80006082536700008480560801511002080802a082846300088c801e1526f0005807044000360234fc0134080a31f004304803a01ab080030,
  0x14b530005a080300d00050480120817c63000228803c0801c8b01f5608006bbc05c003c08000ad080013d048e65005402ce7400060800eed10762880380daa58002812412800120801f6704a64c80060801eef15acc8801409564a30000108028664b00006e4d26e400ac08003fbcda0dc81ee103f30000408003b3016cf8800201a824001608008710064f8803c0804bdd01434080560199dc002a8152400022080042d02058c80da04d6a800ee09ad9404fe07a37000483fd0e001d0080091d014fc0800a025fa400381601d4002a139738001e36974c004e031970005a083861d00015480480a253c004608000d308d3c0816a0c3bf6500000480243f5b240012083c1870000808010080036d01926080500484c000060e3ef40016080af6d0076c88038080035b0f97888022746dfc00300800a21007ddc800c077bd40042,
  0x804bbb008c50800a838d1c003005a2dc002a0b9f28010208349970002ac803c8375c4002a0862b310000788012080644f00363c807409b774016c0a58c4017402da8c02580bee9c042c080213506f6cc800e0807bb300029880060a7c0c001e405e00002829e110000614577c006e574118002408029d500c580800408000610276a8806002b90800781069680090022518004a08318b5000364801e3657e800106d0d28000e0802ab900056c800a0800b655d4998802c378d10001e082aef300043c8030082e1050001f480907458040012b34c1000480813d93001e40805e080554f029d54802c08025f90006dc802408008f909b8c4802a8c8bb00072086584b0001348612bb449802ac48827000240277580040083945d0000a88044080003b856e20805a085174001c02fe14001a08616e70000408028,
  0x92c7c800664806bc004208010c127ad388046080095916e0b4801808013c300a6148030083e36b00003c800e08003fb84554080720802e6f000ca4800c01c4bc0070080092f00cd44802408002650342fc821c0820903000084807e034728054001b2e800cc2b4b500032d386ac001c0800b89139a34807a08e04000284da870001a0ac67c0078203aa40016539ee000aa6ca264008208001cd0e2d88800e0801a2307909c80186588d4001e038840000a080204703b88c802001f75c001e049cf00034088458d0001088116080427d01f00480b83365340032080e8af005fa883b408012c11b7b20845c080094d0017c8801e0f799c0016080052f518c40801e061b84000c08b0fe1000024801e069bd000380ec5c000041fd2f8005c0e258000582132d0004405c378001e55d9bc001608003c70040e08008,
  0x800fb50be70c802856b50c0020080cca300545c80d6080136d00247880488386c8001208336a90003248038146774005e03d96800ec0801a7b000d1080f001fe10041e08004ff04d154804204b9900044066f880264baec6001f2085c0ef0000c4800613f6d000520801f0111f09480180801d950fea548030080179b05f934803e0865c0001008002a100c4e08036080586f00096c8012080100f5abfd0804e280000574e974801e180b28000e080089f005a94802e3ebd4000320804ab10004c4801608a4b0002a1f44b4001e08010510c0420800808000b311ba30803c0816cc7000698803a6c6f9c00180801d890b952c80320459b00088080002908000612d1681000c0fc078021007ba9804040d03c002e672702c00c8080496d04013c801808459bf000044801c084b5e900042c800629403000200910167000050804e0819e670000d4802435a89c0042,
  0x81b4e70000ec801e0800e57053708800c043900003608883400a00810f33001d6480180802a550037bc8038080bdd10012dc8052080010138487080e40800ffb014238802a08000ad37da0c805a112ec0003008000c501a460801e08364c01320f1ec002f60813d8300047c8186083761b0000e8803a08020b9020b5c800e08c7f370000388216288484019e08047fb0033b08006080062f089eb480280862699000054803802313400124837a0000a08000473a26b48012080069d0039a88084619f2000d2063ad4002610eaf000dcd59af8001e080044342309c80080a9e64004608044bf0065a0801e6d410c005414b04400d8080063d0054b4838002296c01c85dd694007c08003cb01985480aa0cc730001c0807c190043988020080006508001b7048c5900420816705000dac8004019e54002c08156fb0003dc804c0655d40012081929b00229880a208000b3080021d0b66f50008,
  0x2e1130002408cb10d000078800854fcc8000c0aa3c000640801b6b1994e880080802fe7001ca88004080035b3595e08006abb6f400c8080222502e5ac800a710490005c0802a9700ff2880400802fa5001b188014019a90001e08effc002208007d300291081ee080685700048482c8cd391400b440f94400120874b7500004880960821dc0008080029510c0fc802202ba8800120828d170006b48062080127903d810800a22cc5c0014155234000a3fa020003c080061706c9a880840803fcd04b0608024080099b76954880840853b730000f0800808006ad022340805202e4dc0062081b227000148801608023090b7bc48084165ffc007a08148ff002ff0803601c1d40016dad978000e08c36fd000074825208009f702a92883c60800a6300a814818c07a0e4005e08423f700031880142bf1f000a60844df70001a48054080010d04203c80380804423016634800c,
  0x1ed0c80006081b6dd0009cc8024798294003008009a300359480140804adb0043cc80be0802441008d00801208101110003fc801408077ad008bc4801208088eb000b5080040803d2104e6a8808c4f61b0007623cb5c00de08005db08006fb002e99034e0fc74400780802f75001014801e080149918a50080180800af3009a50801e0ec4fc001e0814e61000108803c407b20005c63e3a8004c080f6050000f080120800af100c324803808007e15fa2ec802488511c001e99ca28000a229f5c00448bd2640138083e2eb000064813008043e103060c81085df3b40068080033d010f0c800a0800d01003fa8806e08080db0003bc80300803bc300123481ecd39a5c01c07f65840230805b7401060800655002658800802dd48009a03567c004a0800e5d07ec40801eada16400040800c5b02ddbc8012037de8006c080e5a5000300805c01eb1802160800b57007fc48136,
  0x80226306f48c800212ce680012080125f003034803c080034727ed7c800c06c2bc001e3d0fe80012080fe030008d4800408017c90023c4809c04c284001801dcac00080801d1b06e984801c0b4dd400a2080094d001ae8807e10092c0074afb9f4046e08020630007e881ba08c807500003c8012025770000276019c00300802e9301eb5c81ba08069d301e16880303a91880032081140700029c800c0801ca5000a3c800c02324c0028171c0c00aa08008c30e578080340810795001098800e324a7c002a080015b080022d022ad9004e080139d0028ac802858b3cc003c22ccbc000e0203f80016b57f7c003c02946c006862ed2405a41319040080080069d44f14c8058070fd40038080c03b000694803a09a7880014080004908000a308899100522e4f3401280801025009754818008008e110b3f4808808008f518e91c800c082d33d000324801e,
  0x803e8700062882caa9a9b4017408aba4000608015f700c670804e08bd99700004c802808078610024e480540a425c0042080a91300256880066d18ec0050035924005872aa04002608040f7000910800408005e70037688012080564b012f54801403521c008e032d60013214742c011a359e98032a080059306cb9480b60800b8d022fe8805408018df08bbe08034080dc3f0045d8803e08022910019548010085ca4003e0802c09000e6080362fb234011208000e31b8f10811a081bf790000b480f80823f59000b3c80540468f400100803ff1014ea4807e0831edf00097880080cd8c800e4080055d004d30805e5dd0bc0008030c440006028418001e080dcc7001c1c805e0b160000f20800139027c74803a01db98023c01e29004540b98f8009e7ce14c001c08030a30007a4800c08297b9000ce4801e8d75c001020bdfb401b0,
  0x800a1f1e03e4800c080010d5f8ecc807e0717f000720809e2d0067ec802608d6a7b000020800a08023c9003954802a026dd8000608005271b52ec8068080204d0220ac80062f0030004608001a500a17c8012080b4c7000de0800c0808bd500043880080802011000f6880520801c3d136e9c801475e054005820799c000c3c31ec00d2080fe57000780800c0800fa1001f38801a197c54002210ccb000060800989004914827c080023b614e74804401e304000c0801b4100254c82040809e3b000eec801c0f027c003c080440b038b2c82700806c73003144823a08006c5012e40804408000ad033dd8800a08001910e946c803c0199ec0008080085d001aec803c6f092c004608cc2800200800ad90cae68800c080d459000ac080b4148bf8006c0836499000280805408023c50020c880720807381002c14818a080213505d720804408000830300e8802805395800fe33d57c00b8096e61300000c8122,
  0xad16800360517c4001608000e906e28080324effd4004013fb840068082306500009480360801f0f0381a0801608016250173ac8014080038f080046300aa6d001e01af500040ce247000d4080826f000c088076080259d002fdc804a080013901b0b88016080164f009414806e080b5990002208024c9e668001e06fd2400220825ea7000d0880440801afb06ffb0801c087701700016882707374a8055435c9f0005403a838003a07fb0c001e2e9c08005008007db0022d880040801c090008d080500c33100012519214001c08007cd8903dc80a80801a6b00a584801402017400160801183312db08008100005356ce6080601b5a20002216b93c000e457ac00016080044330bd3c80ba04bd2000a40812d870034d8804c080006b08000fb08a0c100361115f4006e046f88009c080061700bcc081b00805cbf000b608594022858009054ced8003a,
  0x801877038aa880500861080120110d28005821d6380006080811d007f2c801e080d8fb0018c08006080031d058ee48026085e805000268807c224a300044021818003c2d7c100034080004705fb98803208065c50008b4816e339748009aadf10c04b00803f6500fc3c81f220481000140800d03001478803a080ca9f0046ec80723c8a900008458e40002a21c19c008e080009701e150800e021a24001e1fd7380096080031d02228c804607c5c0003801a8d0002208011050037bc80363dbba000140812c710004488016576414003808030d100116c8078080245f00256c80580808ec7002574809803ba4c013807f1bc0070080035b1a14d48122080035f0099588018085c4800348e4220000eb86afc002432c594006c080052f87c574802e20f02804500805d050002b882822aed24007808006650f1f2c800e,
  0x1391740004082140100009c804e0801da703fc18800608001cf080064d00894d00ce0805e27006280816808001bb0800655013db1000a9c477c06bc080092300f74c800608141550001588022058434001a08010fd0177208004854868002c080079d0b7c40802e081d52700084c8018080366d0007d4800805ac1c000a08004cf036330803e57346400100854919000054801808005cb0b585480120800125073aa08014026c7800180801dc5001b98806a080092b0800949001a7d003c2cb01400fc081290700024c80a8080002b28dafc805a105900000e358ed400820800a8100bbe08012679fec0074080991f000b74802802b6140066080109343d3e88018b8a7780008080017f026578803a0800053042dec811c435e3c010c76d544000c080b9ef0003b4843ea325a0025a08024cb00384480701eb424002408005ad08433c806eb513c8004e08008ef03b24c80841a467c001208007e11b1be08004,
  0x1770e8009a56f3f4003c0361bc005c080008920768c8094080016700a83c8266280f6001b408028db000b88815031996800aa81049c004633247800a8073728001a08043570028348006024a28005408445cd00004080400801bd10027c0801aa1f77c000a0800c83099378802c0800b6509de20801208067c10002e4807608008a5206790803c28f6380020595178017a080f1e70001fc81060800bc300ceb8802a0800bb9002124807e0706c800184289b80062080220900d82c801e95765805dc08000fb080020b02daa1003c080122b0016a880300848da90003088006080079f0fdb4480780c157c0004080041b06ef7c807e08002692057e880122306dc001e080042d0316088012080028710d40c805c0d7c3c01fe958e70003405bcc80030080042512bb98801a0540f40174036bb400a208002f908004cd0116f9001c08008e935e710800c32e4280026,
  0x800f0b003174806e08e014d0000288016030114003e84031000106fba300036080040f005c04806c08004cd04560c8006182760019a80407c008e04989000de080c42d005814815e08046d30216e88010080006b080092b024319003225c7fc007c323fc4015e0374e0009c374c48000a3272f4001a08000f10b9c60808a108f2c004802a94c001e080010149540080ee08011ef0011c4800c084dd610002f480420800265005c588020067978000624d35400c40801d9f003ef48054080b5ff0015e480181054740044558dcc00d00ac58403546caaac01c20342d8008008024a100233880220948b4100000c8012081f6000140c9d88004008007c3010ff8809e1378fc00300803f670163dc803608005d1003850806008016bd014ff08028080006b08001371788610062204b8c002a08008dd0188a88004081638b002ac080fe08006f1021d3c8006,
  0x80175d003810820c083df37000308805a04e1cc000c08019cf000bb480121df008006c040ab00142081052300024c8198080006b03d20c807a04de4801fc1c179000320ab0a4001c0a5774000208008c3201110807c0803a6d004cf8803c080d8230002a0800e089504007c0809995000cfc801e01d49000207987d000420804fa90003d484e0780b840004035334006e08001f32a7ef8801c08425990000f0803238714c001c0801c2d002c94804808019b501faf48002080048101b280803c269368002e23367c0056080266504b20080780800ef9015d30801208008e1001c04800a0823af1000af8805099b6080034080095f09381080060801efd006504801e67a4a8006621603c004e08006f700b220807a18cbcc002eaef450000608877c00120801a510b2aa0806c08000bf4a1348808c020d50008e08000e50215c480f00800ec301731c8030,
  0x5e0ec01b003581400b4080619d00519c80d808126ef0004bc82b80a90bc00140809d3d000994801208000ad017a40802a080258d01493c80060811641000820800a0fb70c002c1387dc00420800ae70016d0804801e9e0005a0800f2548a6dc80422f4c08002208009715e5b7c809e054178006408006fb42a860801e08004bd2cb9ec8012080048b007b0080140806fbb004c2880043977d00056cf3d64003c080514700b42c82700800f070b6ccc81b408e94401bc07787400f00800fb54fd004801e080be9f00a65080020802a83001984806a080017f04b348800208018e5088bd480424363d000fc09512801de0800de7013674812c08070cf0009548014b3db6c004808002ab0130248004080878f0010d48062080357b066220801e084e1690001248042272020002a080553d0010f48028080008b03c6cc801e0807115001a40803c08002930128b8814c915490000c04c44800f4,
  0x800e21002598805c0802e1900c14080640807aa5004cc8801a08003f100689c8004080988700417c80cc08003a164fb8480a401a12c00e40dd2fc002206c7b0009004c8f0002408001fd0d4958802c0801741000a9080040801bc50460f88050430168000a0a11db300000c80a80800035080048b0c1b9d024208000430800107445d0105881d1970003a080064701c11c80060800115080038f035551002c081b37f000a48804608008050036cc80bc0802f6f009b8c80700800eb10018e48006080033d01bd0880061771ec0042126498000caa1a80005a0801d890016ec80420804a6b00b868803e52fbd400300819507001a84800408002c5041ed480201fefa400300b7dad100000480640a005c00060884a970000308032081169f00032c807ed82cb000d609caec01b8120a0400224e8370001208006a3008dcc8036262b6000509eec00002e100003d811f8c8050089df7900008c8064080010705fd0c81a4,
  0xe1448000609b42c005a081d51b0001588010094d44f0000188006080195120bc8c80300817d290000e480023e3528003610dfcc00960801ac903e5f0808806f54000aa0826d2f0001048172229368004e02c2ec0014378a240034080002906bf9480120801ce1000ee881ec3bf2e000905a864000aa082a403000254802e01b5d000201eb330000a080434f0366fc80480804dfb001524806208000ef080026b04b239001e0800fd117f92c800c0804cf302b21c813008002d7006c9c80aa0497e000169c4cbc009e2b9ef80138080158f0033b882280800167431a68812c6fb96003541debf8000a0243b40014087c0bb00010c801003ac8c006c0497ac000c1d6dfc00307b2304000c05e95c0072080025fc3d4108030080007f080015d5a4c51001e0804fdb01389c8038c47be400d80804ea100a5a4805e08018a706b5688054080020b007230803c,
  0x805c89000f5882d427ba30026c0746d8005806c1380036070e24006e08233ff000100800a9821c4001202c0b8000808007450026988040034ba800307065d800a802a37800b4080003b080061f089b2101da0c8964001e2793f0001a0d8bbc00665def900048a338200078d5f5b00018569d8000420beea400400801edd001fd480aa08121430036c880a2d60de401ea2cea70032c04d7b80012080017f0d50ac801e0805bfd013ee8802a0808dc500168480460826c330009a8802408001071145108038025dc00018080136d193730803c0804c4b005b288160080c83900025880120aa61c0018080058f003edc80320e4b20004c12a758001e439d9400681fb07c00a008066b5001d94806e0807bfd0036a080820804aef0066b4802604abf0016813ccc0019c0a54c80246d545cc0062,
  0x36f52803e408039bb008040817602725c01f201fe50003408068c500196880500e0458003c595870007e0880add000034815a02ab40007ec0428400480801c8d000fcc80321e2b9000100800d4f13bbd0802008069bb003110800a0800d1f1c09bc800e08001a30254c0800408fd41b000018807a08007730692bc80a808008bd1371c480ae08008db0030f8800a1e651c000c0802fdb011b2c80542a120c0096060948004a0808e1f00047c80e405d32c01d809db9c02600806557000dfc8016080026b08002f5038ee1001e454adc002a080029517b1d080b00bb2100130033c90011408373a9000078808a08030cb00285c801a02f5600166080b9f9005ff480240801b230224f4800e35899000a648e7b4000c0808cdd0012fc8012080031d080071f0054a900020800a317b34dc805408021e501b2b4807e080008308000f124d101004e080107b002254806612cb68008a1d9e540186,
  0x80edbb002c4c801403a3f400180a7c5c003c08006bb01f12c8024b671dc00360800779001fa881c801e89800de080490d0064e48042080014b5478f8837201b3dc00dc9e8e3c012c08135370003848078a8689400180348cc0018404904000e0800d1f0039688012080202d009ca480160801021060ac8808408006cda55d0080780bc190005408105d90001f880920ca9f0f0000048060080045d1e5c448040029ab4001416a7440028082a2ad00075c806e0803941036fd0810259843c02b206780800d2080393d0057f481d408009c701facc801e08006df1efdc0801c362b980024c0dbc00008080058f02eff08156080d247000b8c80069c54c8005e9cd5b40006080ad65004a10805ad54ddc0030ba2f9400060803631000450803c0800b9b016ed8805a3841ec00060801835043f0880141f94b00018183a0001841fe7380078,
  0x1a8780006a0802f4b00510c8002080059f08008bf002969006c08002f900a1508010064d10001a0824d2b00076c8004046584001e08004b1494cb8820c08007c3a72fa080d8029e30000a06656400300803c65004be480aa080049d3dff28802808016cf0047288008080009708000dfa7ec490078269be8001608001b721f1bc804208065b900ca3880840800dd5042ae0801e09c66c001808000c7080016704368d001206d3500008521c0000840cf988000615fde40090bf4b7401480803217000dd4802008240d70000ac802e08007bbbbfc20807e03cd8c02f42b785c03cc17bdac000611a948000c08001b1016800802007f34000e4c331d8001619110c003eaf42700028081b8db000300804a9acc9c0090080018d00d09c80782a23a4000c12077c00b20e35e00008becd50014e4acc1c0104c0ffd400040808e0100af74800c,
  0x802f050247a0805214171402360ee61001205033b00112080dc51004a948024081e76d000a2c80563326a8001e0803607000644804608001bb440c1080060804121000fb480cc080da7d00087c800608000ef2ecd40811a5f80bc00200804b3100059c801c08001fd29315482cc08179ed00027480180802d8904dd04806001fa6c0048080016101b83c8072080b7a90001e8823e080191b00a0d482dc080205f0dc9748014080010103afac802223ff8800b0207178003a06d29c0018080300d01283480023b3bd000300a08b2f0000108034205938006e080625301801c80120265b800d21a71b40010036264000c823854002608055d90038808010080001fdb91208038b4ded0001e08004251cb7cc802a08248110004a0804808100b1001c30805e080006d02c5bc805408009890c53948042080b82b00346880ae0800b2d00e67c80aa0807a4b0051f880300a2b98012608001f304516c8486,
  0x49fa80010080004916474880020ad88400b2080bae3002df08036081df4d0000cc801a080bcb70001908012750934001e1060700036080015d08001eb058ff50010080663b007b6c801a080004f12daf080282b4400001a12490400a00380f40044080067f4cf8ac804c0801ae30a70f4820c07cf940232568470033c08069e3002ef880180803e29007fc880a209c4bab00000c80082e27ac007608002f5545f8880325245cc00120824727000080804008001150dcb00802a9ae234006206c878001c080103f00fa508002072d9c01242bd8a40014dbaebc002277b2180006bcebb4001a0802fdd001928801e080b52d001bbc80040519fc0054083ea8300009c81ce01e2d0005002161000e43a33a8006a08013190040a481bc0fff6c008605bd5000d00456f0004a112774002208086ef002718800202e2d4002a,
  0x85dd210000a8801e081e9170000848002081e6910007b880960b9af4002208039e500e2c880060800e35058014809e08001258bd390801c08008a50219a8803c0bbf80008408011d7011e9880020808fab0016dc803008207f500025c81540c9c3c02cc0808c5d008f3c814a080b5bb00094080180801b9d006730803a06516c008c01c5d401bc080038b036e2c8150080025f0292fc80fc4818ec0030080263500076c801618a0980050028328002e5f0634001a085909b000298803a621a5c001e0801549000f488024309b4000060800851227934807408004c100b5f48028816e4c006c08003f500aee4800c029ff4000c082c5c006c08048b9000384805c1c36cc003424a53c01440802f0900a4f483da080085f06b0c080ee0800d870028a48032080038f09be00804e027efc02f20803fe902298080ea0800c2f08adbc80d4080083f153d6c800408001df080064d01133500260382f0000c,
  0x8006170ef4fc8066044a18003208004b115f35c801208001f701d380809422510800020804289000a648012033f500172087fcdf0000248078081a7f100195c803e0daf200058080157d007230803601d85c003c080aef500066c801e0815b77000990804e08f07f700003c8066b227c80056021f74005e0801237008dc0811601ac5c001e8ca0c8022e64250c002a1039e8004808002872cd608803a59775c001e08017cb1720c8807a01afb400b408032c90014d4848008009f70180148114c2d2240040028f2c0060081534300012c8002089e105000020801652ecb4003c1438440030029b2c001208001b12621b8805a080010d08003130151bd008a080069d006c30802408059ff01a7188036203a2400180a61340008a2e5f4001c0801079004a7c8002080018d028000811a08003d10104bc802808021f1006f24808a08015f704db98823405b800006c,
  0x73f3f00036483694003a02be30002008070910018508070080954b001ad080780805135020880804a0800683009694810808038e3050a4c803a0823a31000ac8802653d74c00400809c9d0002ac8008085614d00008c803a0801d5300f648800c08001070a410080540803d03001998803c0800c2f8e2de0803201e4b400c608000c1018950803a353bbc006c08008e930c6e4800227f92000760802f0504161c803608489fd000048815c080751f0053708648080028105400080600856f7b00024080300800bb9816ba0800c08ef153000018804208002a5050064809e31bc88009008004fd0b13b88012081c73500010480a20800bcf1d8e80800631c0b4000608005e7024f58802e0801f99000a8c802a062448000808000170d59f8804808001b109eb4880160c552c002c0800c1108137c80067fb2d8006a08001c11a7b4c80e0da96ec0154db047401f40cac50f00000481c808001cd012e44804e08446410000388232,
  0x863aa5000178800c080ceb70008c0805211b3d400060262b0001a27e7ec001208a3e8002a1775bc0012ad63c000060ba15400a20804fd9034b7081ea080118d01f28482de5eb2e0002808013371d3550802c3fb338034c11dc60012201dffc006073d09c000641905000280800abd001bc08018365c7000b408001a30136f8806669c0e400200250540034080011b02553c803208de38b000010802206f0b40066080010108001150a71c100140800e2f004ee8803c08002590078a080040800985004188807408002f9075350801e081058f0049ac800c1eda8c008e080035900c9c0801a08cb83900001480640800b2d04b0b4827011a83400420800241a1c8e0805c3c0b78005a08008290b1a84802808001f3087d2c867a0905125000050800a070cec000803bd340016080389904cc20801408007090020a88018080e917001cb880600804b0b002288806c,
  0x8f84c700003480600928f400600801df501570c801208002f901b60880460d82f400740bfdf40004080013d4592f480420474d8006c35a15000f8080df4b00014080823082d400c09eb9bc0140ce565401b008367f300004480e43f34cc000c080006b08001cd04c80500420801237006248800a0800455006f5480180801807096dbc80e477abc4000c08130270030cc802c01b20c000a6175680060080dfab000888801a08013f304296480120800359022df082680805675000480815808003ad030ad080043fe8f80002165f64001c085f4cb000264801e0800161010410807e0801877003a74801808201550008dc801a0bcbf000040800329080069d0051a900080801feb0123b880640803059033f90803006d890005a0800d690b2d348054219b940192080c86b00039080f605c97c003c0803335000ce480a80801de1130d64803608b978b00003081b00806fe3010530801a0800f670b56e48012,
  0x4ce4802360442fc005e059130009208016970c556480061752a0000408001f70e7b28806e080040f006c4c801c08052c90002dc80de07bfa8002c08011e70e8cf0800406f5e800320800fbb00137c80960c08980052080561702cc64844a08002e700b3a081500806f8f000240802c05df88003007055800546421a0001e0817c63001264802e08004930800611005b6900da080a55b00378480e27b26d00090080023304923080e00800d873734f0801608005951b747c80cc08008ad8c3f4c80d4081646b001324801c0801a2f02519480480800a9300972c800e0800bf5001460805405b948001e080cee30009ac8028084d5090003e4800e080916100313080b41a5a0800b4084420700008083f408024c5019008804408005e707a4108030a282d0001808022f7006980803a0809cf10055d4800212b558011208177400ea06e970003001d79000800819ab70001108040080f7eb0017108182,
  0x800c11001f08800c0801511002fd0803e0800bb919f09c803c080031d1a00e4808e080609d014c40809e08086cf00064480420805383003a0080240883a80046098d4e1000024801208000c108003f5012d39007e041a54001e0a5ab000ba0870e2900002485ae0d3f0000220b1f9c00500ae0ac006c078e74005e0801867243ca8809c765b1000900d78b00080080a72d001c10800a2f3afc008a0800125232878804808005d50ea378801a0702bc003c2c977c0052082253b00025880f00363a8000880b508000c5a73a000b20800119080018d018f3d00420298f8000e42b9e4007e080153d04b0e0800a53e8e4001a0809589001f188040080073719f128801422ba90002e0a6374003c08009230061bc8200080d17700764c81e00d0b04016e080268f00afc0806a088a9d100009c808c3a5e84006a08000ad35ca00803c5c5a58005a03168c004e,
  0x80b8d5006b008016087177f00003c80182528ac0054bf523c000c034c74001e08037df0423d88072080060d03ff54801e01f6680044080006102500080a21b2e9400a0cdcc5c00800819bbf00011c800a211f68006606a1dc004e0801471005100803c0809557001728800203d12c008808001cf08006a30098950002080204d0e009080820832b0d00048c80080800029080018508e5bd005e063c6000320800137030de480309bd664002408040eb0070ac8028080051180fea480b408e8b95000054805402022c005a08042050010808192080a97f00597c801a0804c550005788030080944f0033f882ac18703002a008001b704cd3081c80800653009e20815c9f12e8000653a3c40024080467b030e6c806430a32c000844890400040803571011ed48030082f5630007bc80120800fbb00bd90800c48f64800c0080103f06043880600800e1d0a0cc880380800ae7004888801c0808c81000db08024,
  0x3f4bcc000204f26800b2926b740036bc7798000602eefc0032080392f0029d8801610782c05460b7480034a0434ec000c0818f2f0009048010db996c0014038cfc00d20496d800640319200012065b74002c0801a05003ea480108361cc001a0b0150003a08003970a767c80064d0370006008024430006f0802c74e5b8008202c544001e08006d300b448806e10a05c000408005f3015ad4800c08018c7262b0c80060800191109d70803298194400727bbd6800ae1b3d7c02520801a6b067678804804784805be0805bb1000c5c80226aef1800320e07c40036080b9890005f88012037474001c082ee71000a44801a080b213000f8880040800dc901daf08002106c4c00044dcd24002408004c100adac802a080109d0366a8803028edf8007208003f5b1db3c80b008000473d4b548012,
  0x30f4c016208013d900fd30804208092a10002d480647af55c0062080030500ed20805837acd000cc1e07c8039e03ae4401c00808771000ccc8164039d0c005a07d3e0003c0804031000538802ed2ee5c003e2dd490005a01c99c00a00887c4009208009e312e8d88052080006dcd5dd48018080e6290020348038694a7400121050d0000408008db0800989001b19004e029694008005c7bc00040800b235f48ac80020543a000220806539000414809001a21400c00806db70037ec8758b42ee4004e0338f0000a280000308000d37b7675004e100000d7cb0008002035d44006aa63cf8007808005a70a4a78806e02c6540130643ecc000208047350038a880100802051002b988032326cd400660800aa90020988084b638600046080006108003f10c9835001a152b60002a08017a50048dc801608d23d300006080680418d0000a,
  0x8018c1000d4c8246069e98006a081ee230000b4818894af3c01c2081d0ff000d90824c080071f2365b8801c080085f246c00800608045d90167ac8042080078b004650804e080013901a54480060802875000a08802408002dda912808030080da090037e08002047dec00642dd9440050d2bcd400c0080580f001814802846065c004e0801393001608801408050b7026a2080160800a7b00311480622ebc1000cc0808995000238806a89e7ac03a2080019900e880801424f658001e20ab84000c03e45c001e08f99800062f91a4006608006110c46d08058080284904b9c080c00b1e400054080b9dd00076881da08cf34031201e9c0002408007db068718804808001df080040900e3e900087edf88007808000c7014d98801c080006104bb7080020835cbf0001cc803c08069df0026fc8012021970008408009a98ff638808a08002e708003df01afed000a0c0660000e194ad40048,
  0x1067b8000e7aa5b4002a036f88003008007cf0139288010080327b006af8800608004c75c94b4805410de14000e60f17800c4080107b015060815008158c50003c080840800049030ac88104085a6410000d0802a082662100031c8028047c7c004208044bf000348809608002f93a3824801476451c0036813178004c082f3630000f08014080006d08005bf025f594102041e94000a08059ed00459080c008000a302463082c0347cf0002208016a9000bac80141dee640016080015106cc7880260a2844002817c5bc01c2374e3802e8080015b05d4988002180000b2f513c80060800d2d070be8812639b8fc000608003350f6e00803010a960023a08020ed00070c8004b946840012080002b4cb300802008017f5017540806008000e908001c9095801001e01ace400101bd32c00060803feb000618803c0800d1f1004a0800c0a984800a858dce800540801dc50cf9f08026,
  0x8008cb9eba90801008008dd0b6eb0803c1a2158011403d29000184dd2a0004a080baaf003194804e080032902ca108064080421f01c90880fe0806e810009bc8226080422300342082d80800251024250800608002e3010abc802e08004eb11c9b880180a1c2800020800239006d248004080147104155c803c26441400260800c4100350880280805815001ed8808c1189a000421d747c026408009711126b481201b9134008e080005309d788800208000d308000df0da7a50010058fa40020050bcc000a0804e17002d00809008000bf8984a0800e2c04640042bdebc0003c08004c705009880a0080139f004008809c080006102931080780806b5701bc60803208000a7080017b17e2c5008204a9e80048296e3800023dcef40010151b84001808002ef008ab4815e08017b905384881980800fd100ffb881d808eab8001208000f114729480480801885000bdc806c0818f3500255c806213d5580040,
  0x8001190dc450804608002770811ec800e5a0fe800340800ef90244208074081a123001f188018080013d0800223014bd900280842b750002b8810a086724f00006481d40caefc3000004805e057f0000020802f57004d2c801022428c002a025ea8003208001616d4bdc8006068a9800244bad90006a062ebc0018080058100d8848026183980003a8902ec005034cd440058080bbdb0002f4806608008f513ffb08008085a6d30001a0801008182e1000fc08482080a5850048ec805e03d800002605f2e4002208010af005c108104a0c0e8027c023a500120146030004c04c1280030303a980042080db730023ac804203e61000380802dc5000640800c142e38003014eda800581de6980072080019908003b302d5c5003e036c58002277a4bc00b00800d012ed3548202080137b386190800608001f7080022d00d35d00421c2f000036083d7e70000548062,
  0x8000c701dd6080ec080107302091880660800e9501c984809c080064700a724809a08080f5003e1081344fed1806040800a750104a0801e080298702cb1480140801ebb00637480162e90b0004231a34c001e080a4ef004ef0800e0804e19006664800c3d52b4006008000c708001f3031aed003c01de0c001608008e12e2ca88050080017b028f58803c080526d019ba08100080620901d0a08072080af4f0001bc806c0bfacc000821d92400360300580268080022d080026504bbe900e00d6af8001609fe7c016218295800aa08000f10702d480fa0712e000ea08132ad0001ec81880c0b4eb000004801e0800eb101244080d201e31c000a101c2800120800463093a2c807e0803a1f00e508802a080067f1ea3d480260804eb50014f8805408004270afae080160827d3700042c801a047540007c0801ee3006078801855e4c8000e0800e7d00589c80120883a9d000118808a0718fc00fa09053b900003085f0,
  0x8188830003d0808408004a300f48880047b5a000012081e33b00009c8006551df0001a08080a5003d4c805e0800ffd266ca0800e0806f1f0068d4808408089450002cc803c080011b08002a5014715006015fe14000a0801d350011d0804a989c6c002208179e3001c088024080124711e5f0804a080035f01fdd4800a08003cb040ae880507bbe88001e0801b3101ab4c802808043af00d1dc800603153003009056d0004408002330be9d8802a03058c001002e1f4009801c9e400d00540b40084d6e264014403a4c401e6080006508000fb151c39016814683800200801b6b0bb58880ac08001750921608068d2c1f00006425abc0024080223111b46c803a90d278005601bf0400460245700038080183500a1e0801e0803d7301b1fc807273e68000a608081a70003fc801e34bf4800140ab3b0002a080e2c9001724801208113890007a8804608004d5002f948036,
  0x357900080080d3c9000370830008009c700863082a0080015d08001cf032691012c0800b1515ed98802a16199c00601ca7ac002a0800f0d0036b080f418e47800500800a6302ce1880580800d2100262880200844569000098801e0803cf704ddc4813c0803565000e4c8012080023b075d20801e11e854002401fefc00300a674c001a55d3a8006a0932ac00360800277076848800c080002b36d53081b0080073700d1d08218b5b460013805447000fa10eec4018078c74400780b979c006208014cb0053a880100802ce90006d8816a08bce570000148018080706300abd4805e080161500e388800208003fb20092c8154080313901ea1480d201d268002c0800df30e4a008018080004f080015b066e5100060d6b74001282a7e00120081551b0006e08016053d24003c4bc8f40066080227f0fab30806e2dde7c05ce01f51800c220b63400460e30b8002c,
  0x1a092800a20800f291f44e4802a14c040005408001330c7b188144080ecb9001e308038c23f2001bc085478012c0801d5d1835b0823a0800f172999fc8012080040709dcd880e4380530005e059cac00660807a150007688018238ba80048074298007808034370007f8802c08039eb0144a0800408005d5007db880f0b17518003e442ec400cc1a3fbc018608009a32da7d8800a6a245c006c64bb4c002404b714003e0bc278001c08010a50012f08024023f58002401f86000120e0c640054081714f00141c8044080062f00f35c805e0800b23751b90802408000670c8208806e080016701250c80700800df304a1cc803c04ffa400660800dd500c9d8801208011c52b2e34803008007ed00945c8062c71a4000280b27700006080004f08001bb0e8e6d001408000e5099fc4802e0801039010c2080300f7e000086d00f3c001293b8900070,
  0x80005907bd8c80120e5d58000e0806c67010ed4800607ed60004808004e1017ad08066080ede300110c805476144400160ed99000140803bd7039b488028080103d05e218802a08000d30cf99c809884724c00a025a6f401020802b6f097350803208007570a49e4806c45228400120810049001d90809607728406e4080477d008324801002a99c00600801ca5001ddc8014080290300bad4804c73215c000c0800067080011902becd00060e7af8001a1bf644008a0beb500024080883d0036b880280916b45000048807e06fd2c00261ab310001c080021d0ed468809e190c9c011e08172b70000c0801808002e3005a30800c01ee880068041828000601f43c024c080fe27002ee4801055be040096080034703dcf8813208096650006cc80e090c82c0004082a5f900006c801a080024b009488804c1b51c00062c4bb7400280ae99c002a,
  0x804de1031bf0801220157c006e0854a730000d084a20482ac001e089cc1f000030806e0675a4000a080025900768080080556f000760807dd5000564805a080d16b0004b08020080f9a9000a70800c1632680018020f68013002ba58010e404db402187f96b400fc08001330145dc803434ad9c008a081619f000618802008001cf014948809608388070003dc801e0800647002680802a274fb40036080740010e08027370c23ec80100801b47076d4c80085cae3c0010388be400360b932800020800b1b00556c804c08007db0d4d3c80780e45ac008a081db09000768802a081f8c5000564815e0801b5508db0881ec08065570010a082c80802267001cb0801a03fb2400162b3cb000021c3814005806969c00fc080394105e20c804e637ed8006e080e3390002ec8066035a800202daf0f400ea080075101a3288006080f731003dd48018,
  0x8003f1005294801e0800c5f3829d08052082bef5000594803c037f5c0026080015b00b6a8800a0803d9d004a4c803210003e5042c70803608006530227748046080150b0099788042085a5890000b4801404ea8400be1819b0005ccc2768000a0801aad016c448038122c240016083f5cb00052880960800935b055548054080a715000204807808000b508001c103efad00721e552001c422580800460800dab02f88c80080800e59001cc4867208003c70082a88048080015d08002590c7ad9001e080e29d002d8c8012080ed6b001bb8800608015f70807048004080baa300663c804208175d5000f90802408005c9225a38801808001a5039d0880083e6258005a080016106c9748016080a4c30012788030023058007808c3880006083ceb10004d48024a020b40008086bb13000034800a08131990002a0800218a0dc000a0800ce5018c488074080975b000be0801c034938002c08eaf00034031428002c080048108007eb003af10070,
  0x802a1300855080203e33b00054080125f1be438802276d79c00126b7420002c0802e570087b8806008031ed026f48800a37053c04f408003e5013c3482d408061c7000d8c821e08013eb016628801201ca3c00a01d6c34007e021d08000210d72c000c3e22d4001e08007f71935b08060482570000a0d51a4002c073a8400100800c110125c480600a0d7c00124f1d00001a08002dd12b3ec80100814a470003e480a8082e5fb000774807e097620000229863c0090046c4c002208000471e2fe8800e08134350021bc803c08223af0000a481d21d8ec0015e7d97ec00be8c7108000e05f87c0028d422b4011a08172e500091880440800419021a60804608011150553bc819208004a30bf85081b808006f7d2b8c0800a080016721edcc80ba08004d50e1708800c04596001280225700042083534012c0800139080025900c6950024,
  0x1334d800521777ec007405bf5400be0822aed0005a084b80800e8f09f7f081a814cd6000de5421fc001e0803373024fd8802c1a50f00004185f28004e0803c8900056480140810823002594801cc303cc008608004bd080058f007cc1003408d768004408019a301dad08070080006d080013703855100089594e0003401f3c8000e080821f002324804801a66c004e09d5351000010803c4beab80072080b98d0019ac8064080157f0a953c80268611400064080f7a500016880f8029d98000c08062dd000550804e1069c4000404d004021e0edb900460080665b004c508270080363500f810802a0803e2304815c802c08010790048ec800408018a720b38c806002a84c006e041a20004e08051890021a4801c01e654004a8fd20800060801a2f00463c80820fc288002608362c002e0805c1d00108080081ef8b0006008109990037308040,
  0x800cf1008f64800608066f500d3c880060802a65004ac4803e08008c302b150802808000132505008050080019101d9e0803a01edd4002631a8a000420f9f1c00180743540088b643e4000608002ab01d79080aa080346d034c4c80c017a20c002e0801c2d0170a0800c08029110017e8808408000ef080017520958100d4056b280012080326b003e24801c536fc400180809b63004b8480120822283000ee8804e910a64001e0800409010b3080fc0849c5d00028880da8a012401f2080732b00c5c081240bbd28039239f53c0004030864006020def4006c080510701448480262a41080040020fe800260818f3b001c1c8064080012587f84c801a08000830540e0805a3ac9fc0066080098502d6e080640261d80102080290501ae5c80060b0da80038080690b001658802a080c54100061c802e0800029080018d15670900420806a3d00162c80260805bf300c088802e05d564004a,
  0x1d1db4006a0814dc7000780805a1f94c400180800151aa802c801408017d501fb04812632718800780a2a78005e0800d2d0adab4808028021c019e0803b39046f40800a08032cb05ffc4800801cb1c008e66780000083fbc50002808049e50176a0806c08005994340b883380823d7700009880542643d00016678a2c0012b5b1e00006905124006c08007f7002bbc805a1bdf0803360805cf900c09c817c0803ee700443c807865869c0042080064d002710800a52d94c0036080205114739080ea2d6ce400b029f18c002808017e1001134800e061b10000a0800a49001df4800c080c4bb00012c802008037030042d48048049f240064080015d091c8c80420800959004b788002c7394c00d053ef44000c262d04000608778c90000c0803e09ddaaf000014803c0818de7001cfc8172080040701b73881d6055e4c00f0080944b0053fc85bc,
  0x1ffc4001e08021a1002708809c042ca000280807589000f3080244fc42800480800aa9182e98803c0823b3f000600806e0de1b4001c0803577068e5c800e15b050002208005bf00375c80060800c73004c80802437e7680162081188d000d2c800e08001c1011d988162aeae1402642708ec051a024b58000c0806ebf00a380800c10921800680800b5da927d8809c08004490e3d20801808a2b0000408b458001a4388740010da9b2c0006080361100caf880124f6ee4003608008690025c88008cb7cf800220838f6f00006c8006034c3800de0dfbfc0012080201101beb8807808005290e4a98801202a3e4000203b1a0001608008e12cfae4800c08025190de474801a05d54800c02bd6c800704aae280378023598009201ed04005e081c1d100073880b6080649300548c8030429e4400062cb7200006,
  0x2d6cb400023905f800a20800f0700236c80660809dc3000778803a080247d01ec0c8032700b5000a29991b4001202a4e80030080018d02f4b88012080986f00fa9c800a89f7f0006608016db103434806c080628d011c048540080051502cd3c83f8080035b08003b3015f65001896a51c00160803be3002a00804a08006c50207d4800c10ec4400167e2c88007408002770c6bc0800a0211a400140e0144000408005a71705148044080236b065414813006e5a4003c0812e2f0001bc8008080018508002ab027e2d001008004250f89dc803c099530100000c80560807bef0002c8806a0803c65063f9c805474fafc001e080c0bb000f908044080046303fce8806608064f1002bc480220803df300b0288038400dd80088080081500b658828a080dbcb00017c82c40808d9b001fb482a4080305b00405c81769a64a80042080188f007414805808038e100066c806013782c00060809bc50001c880320804faf00308c8018,
  0x1e28200030028c800138049f5000bc6e750800f00802513001388800a09bc1c001208011c301188080720a08cc002a08175130006d880248f2500005008005b3003520802a261554001008002870fc9fc8014b01b2400061a6ba8001c9c7680006c0a00c800de0800239080028d006865001e08005ab006ff0801208010c900567c802c0801565000afc804eb3b5b80030080260b00809880406155e8001a0809c9d0083a4811883becc00180800161023e8c80b4284ba40038080035908003d701b04500301bf17c007e03c970021c081110b0029a880a008013f91102988294084a189000030807e0800049285a1480fc068e8c01aa2e7a1801ce082be6b0000b4805c058a2c008a0802531032d2080161dd57c004408007f7006c5c802a08000c70800107046689004e28a9240036080016108002ab01555100100800823005910802667a794000c01ddbc0058,
  0x80c59f003988800a06db5400560812ab7003308802201e66c0056080013303ffb8804c0812af9000870802a0803daf0049a4801e08016c317a7e080e4080008b08004c705c41900b40801999003390808a088b6790000548060061b3c001208016f900be08802a038a0c00aa220bb0006008006df01e050802818000051000013c2898101c4080087101b63880280800f3100883880380858c2b000158807e14bbc403b405aacc013208033ad0047f08034036678005a0a017c0032080082900343080fc080365300284881000815eb70008288042081328f00093c800e05b4d8002e080059320ce44807e080080502490080200269c00076023eec0008083cad9000364804c0201b4005a08014d5002688814a16c194004e01d148003003e148004408b37850000208114082a8d1000818800402d150005008001a34d3330804608003d700ba0c803853298400ae17fee805040399500028,
  0x20824800500800277006f888070080035b7db8488050080496d001dc881bc3bf2c00138083086900037082b226490400180c79c65000004801c080bcd1003a2c800c08006a306c8c4801e08027b906def0808a08000890252e48002066f98004236c2fc0004048624001844a18c000c2af33c0080080ca39001354809c080060723fb3c81020806c650004e881541ec36000320802fa50023a48028080056501298480a204552800326bd2cc000a08e7d000540f3ac8000c080abfd002850800c080089b45ef88804254f8ac005c26af5c024c0800959167cbc802e080060d1bafc8801408047ed025cc081980b1cd00420ccccd0007208051250003c4802e08b36ed00003080060994d4003c1039ec004e183450002a217a4c00063f8e50003e05191c0070064ee4003c48e7540024a77bdc00660802afb004e188038,
  0x80187100133881b00af6c800026cab4400181d514400064e0e48004009a829b000018800c08021af0a8b10807a08000fb02d70c803c0276f4006608117a90001888058034b78003e0812649003a64806419fd1c0132080150b005fa082f008013f930cec082100801115027ce08292080143b0071f480246bac3c003c0801aab01770c805408004fd00786c8050b89ce4004c08043070031bc802cd7d95c000a1c0f50008c080793900096880061235d4005a27d2c800640336f0000e080f3d1002eb4803408071fb003b4c8026080507700928080220f699c001e080788300150080120801b37039fe480304b537c00480800b6f006e64802017a824004e08575001181a6b2002001c04e000b208000e91048d480980837c0700005c801c08001af0087b480de,
]

theorem S0 : RSFrame.seg 52065276000000 52065276997624 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100514510514554544555155155550455555514515554555555155541554515555515555545545155155555554555545555554555555145515555555555555555155555555555555555555545555515555555555555555555555555555514545554555555555555555155555545555555555155555155555555555515555555555555515555555555555555555555555555555555155555555555555555555555555555555555555155555145545555555555555555555555555555555555555554555555555555555555555555115555555555555515555555555155515555545555555555555555555515555555544555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555545555555545555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065275991808 0x0 D0 7541 = true := by decide +kernel

theorem F : RSFrame.finOK 52065276000000 52065277000000 52065276997624 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100514510514554544555155155550455555514515554555555155541554515555515555545545155155555554555545555554555555145515555555555555555155555555555555555555545555515555555555555555555555555555514545554555555555555555155555545555555555155555155555555555515555555555555515555555555555555555555555555555555155555555555555555555555555555555555555155555145545555555555555555555555555555555555555554555555555555555555555555115555555555555515555555555155515555545555555555555555555515555555544555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555545555555545555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065276 * 1000000 ≤ n → n < 52065277 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065276000000 52065275991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065276 <= b) (hhi : b < 52065277) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065276 52065277 RSData.cov b hb hlo hhi
