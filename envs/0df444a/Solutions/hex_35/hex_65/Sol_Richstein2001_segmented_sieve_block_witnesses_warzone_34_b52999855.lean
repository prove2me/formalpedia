-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999855
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:08:58.898162+00:00
-- url     : https://prove2.me/submissions/17f360e8-dbb6-4b0f-8cd9-1e02aab72e8c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999855. Every even n in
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
  0x802fc3003ee8802a0805df10003fc80da0800f53001570809a35708401b002ee2400da0816ed7000c88800608021490010b480161450500066080ffd90001148026080007102da78800a37053c000e0b566a100000880d6350d24001a0800d2d00d208803608027c50006ec8004074154003008043c7032a3c8036091cf7100001880500801ef70040b88006081f2ef00015480280801b4100a794801e7a87d000680800eb101ba6080d2085b93900013c82ee05b96004720f6bf400080800de503a3f4802236c70800240800043233520801e084bac000208a74af0000e0809608b4e210000ac801e08001e70d03a8801601deec001a08000c1058598800a0800359024324805a0801a05001d10808a72dfd40002051928006c08000b304e3a08004080fe1d000408801a08000bf0156348010080052735ec2c802408000a30800199023605003c200364006e17103800960fc8b400f4080023b080042d00a68d15ce,
  0x806ca1006f64803c08003374214748016b9cf7000f8031d200010080005308002f907f5c100020805957009c04801c0813e37000774801e080e80f001db8802a082a1c900021c804e035328001a080931f01174480240804f49002d8c80e431c3dc00d803a5dc0010081c7cf00030c875608024df0042d88054ccd9b00014080c101004048801631f1f400b405cf7c003001f4f4001e0802f4100d068809808004190151d8802e080055105c97c80020801169050c78804e08002a1260714801c080011508002c500e5a5003e0802029103c18800c89dee0001008001990831008072600c3c0008a3c3ac0012317ed80028080160f03508880060800257080040900d68d000e1858100084080097100b4c8805838c5c8000c08007511bd6e080180804a1d000570800608008f5015e648170c0206c0568080022d0091d4804408018fd03faac8058c0045c0054080019911c7fc8024052e9c00360460200024,
  0x400c00048080bf71007e70800a03df1400fe088d2000480806ae7000230801c080079f002958801a0b959c009a080aac900099081100801a230fcad0809653404400de04295801000802069000af8809c033570037a74d514001e0800c61001880805eafb8ac00062c8ed8004208001af17f3f4800c08022ed11ccc480500801d950286fc8024080040f007b44806608005cf005bb8807c2ea97000c20460c4002e1cf1d000aa080075512637c800408054fd00054c800208005db00389080121992c40034b040b4006827fbd4001c080b71d0003cc82f4080077300230480860800dc7002438811849f0f801be106c840004080094f025194817a080000d19d700c014267de800222fe344006802d9ac0064080085100249c801a29f288004e4ba454000c0849dab00004c80900a4f54004c03449400ec08003f101d9848048,
  0x2261b0000a0909961000024800c08000e908001f302bc1500c6229c980032080282100065c8018037ed4006c0809f7d0094ac8058080052f01e324803c4fcb0c0038080208903a8c4807808031c3000a9c801c08019310b84dc806c08006a3199344801201e1b0000c0802e1f0028c8806208060bb0024c4802a0c7c40001e08039af001e14801208147190031a0800a3673bc0038149f6c0012072b98000a08b0bd300005480b62bb00800600b02e800360801727076fb4805808005d10086dc8030a45ca4028e33f960070e2a84240012080031d00daa080060827d8b000aa4804a31bb80000c08003ad020788801c08004ff003330803e08ed3c00122cfa50009c4c74e800240823a31000190802a08000ad04e5b4806608553a50000d080540803bad000778802408002950170008036289ab4002808183cd0000fc8048099ad400028550d0001c0802a01064c08805c,
  0x80047f130ba8805683f854007203a49800420800e7d0762748042223a30009a080009505046c80122684880020081c8bb0006f8804c06a4a0005c0353d80006081e76900007c803c081e407001994802a55d6b0002a0802543000f7c8034080ce99000204801a24f4a000960800095bf395c805203dfb0005a08005a700852c8422080357703941882e80aef08000a0803e87045a8c80a4080d5c10029ec803c0802cef022e2c8004a9779c00a23f6af800d802dd980008a337a80010039108008c057b900010080040936579080300803ee100369080020808e7f0006f4802221d008001a06499c001616d838008c08205090008b0804e08008dd0044d4801c080930100c324802a913ae80008084739f0001488066036c040028080022d265b2481103b457400d0083fa8b00003c8540084254d0000e4800804d1bc02040822ffd000394805a,
  0x46e90000c08ae611000078802a080004f660edc808a080002908004270a6ef10002091b14001608077f9000ea0807e080099b00a97481340ca31c00884bd8e400300803127004f448012080020b009fd880a208001cd06af14800608008f900709880600800d030ef92880ae080e2d90010ec806808001bb0132bc802e0865b6f0001b0806608000e357c09c8062028c00002a08004bd032adc81660b9e2001b008000bf08001a5153d8100d40816763001e68808408090e9002150806008012d1058070814408084910005f8809408037ab00a56080140811179001708805a3b663c0016080180705bed880d20fbb5c001aa5ed8000460801d5305634c803e08135e9001c58806a0806803001884818808016391d51b4804e082629f0007e8801076ae680090080125f062418802c471520005220b014001e0801fbb05f880804208016f7006fcc860c05efbc0014087ea400480800b2d79651c803008000a30e1e3c800408004bd00f324816e,
  0x8000bf0142e0807a2ad8ec00c40800a9f004e84803c07f0bc009e0800e711336f0800c0375c800720802a6b006c7480420800a7b375cd0802a081997f0000c481c208057050038c880601a6c6801b017d478007c08000c1080060701bd810018080244103c510804296009c003c081602500051c80c2080028701e650832e11c69400780805a85002a5480420826a79000c00801408000e90c1148800a026e2c000c02b05c003c08079af00396c800c08002dd0089f480f60898bb500003080200814033000cd080760800581218c64800c0bfd9c008c080045583980c803c08050a1008bc4802a08248e30000b880e80800e8f14b4b8800886d42800b404a2c0001608031c7000f84801e08002ab16423880360c522c000e0800a810729d080a89acb8001e00d0fc0021c174238009008003c70341a881da070afc007e0815ffb00035880b4080009565ff30800a097b54002408013eb00bff48012,
  0x258e4006c0823cd70000b48084a46184013e080048b00b13084fa0800665d0c19c80040a3e3c0002080046308ed5080220e4474000808004e102db74807822b9ac000c5644fc001008001c1126ccc800208004cd004db080ba1e782c00a60800581003ff0801e0515c401020353700066176f7c003c08006551368e4802664acc00010080ac5b001620801a0804db100348480949933e400920c24a0005201cd0400a40c80ce30000048114855dcc012c5be17c02700806193004dd4815408054c502d2c481982a92dc0014080021d0f9b9c8010023f9400240802b9902c7b4800691b7200032080007f08001cf041cbd00760801e2b001530806e0c6726300000480340801da5001be480b418c48c008608014711780a8800404b6f0000e0c0974000a08024cb001b60802658f2dc001e08007eb103ee88034080030501983080e4080927d0004388264,
  0x8018d70078cc802a08007553e41f88020081f4ed0005a8801203a19c0016903e88001481d8200088080094f006c90802405ef08005625d53c0030087a4c0016428f1000aa0800c95753e2480a80804ecd03dd84803608ad5c1000080801603f90c007402608400d60ba0c0009c0800fa10019c880260b97601000004804008000e308001e7021505000c083cd0900006c8056024ab800a208fa15300001c80609c701c00160808a5f001608808a08000f10849e480320800c730aa8f0878008008230577908060039050003606196c0034080020b03a7648036083cf07000390800801a14000640802d65000f188030080007f02a558802ac9ec04001414fb6c004e0802f75046a00800a08652af00012c800c06eb8c0060080c41f005c04802a080002f08001b789c4c1002a0801d3500a7f4805a081888d000108809c0800409017580801a08029bf0025c4801e48a250006a20655c0048,
  0x7579d400080801d390ccadc809a0801c2d003e888012706ee4000e0823e270000f8806a08000c73196ec8054080013d02b86c802c0801aa7001f0c80160802c090072d8802c08001fd043460801c105fd8003c0800d0f0017d080200801517126fd0801e080377f00121c80040802d49001044802a3e9bf8001203516c0024080072701fb9c808c01b6ec004c08006b9014eec80c8080045d006694805e0801271191070822e08004cd0e9c7c8168b0f3f400e40841dd700012c824e08420550000a081920ccd3c0174074584002e0811ed90009d880020800a7bb8fa54803407050c006e081e2ef000110805a08058b50005a4800a01b138002c0da3b0003c082439d000a18802a7d02e4002a97ea1000340800025080092306aae9003008fb3ad0000188042199e6c009c083f5db00006c80446a207c006a137c100324080025f074a788204080002b43cc8081a0080723b0019c080c4083b87f00043880c6,
  0x1cbf4007e080326f00ff70803a08028810325ec80da080260f088838807017ff280308081a785000548819e5703a4005208002bd00793880c8026c4800b20830a2b00018c805c1700240040080021d03ab6c807204d028000c270810002c05f338001608035e7085df480020809c970009c88048cb52e8001008003fb0059888026ba76e400540387bc004e2ab188009a080149902031c822a0bc9000136112ee401a00800841001c4c80ae5401a8015a08002dd017904813a7b6550000c17fbd8001608035d501569c803c1011e4001e0802add094518800c080b7290033c080c608024d70011dc802621522800b80805e6901441880180805a9d02fad880b008030d70009b880960801aab001364802e52eea000c81bbcf002c4080276b001ad8836002b618022e0fadd40058075f3c003608023dd02d5d08066087c42900009c8024,
  0x134804015408012733351e4800cbcfc4c02ba080a943000be08364091eed9000018800c080004f080041b02f941002a082544100024c80669531600008618a7000060840ae300013c805e08ae1930000a8803813bce8001e0ca834006001b9c4002e080013d080022d02d00100080b19b0006408004251f81f8800e0df874001c0b9e74000c094b7cb000024801e713e800098080152b04d110815408002f900b5f8824cae4f50014c0801f99000a188036054afc001e06f290005445ac48005a080198105857c810c080061f01b9cc804ea9d34000660802ce3000c6c8180081412b00071482760def78000608000591a769c8012c912180020087d5570000c8804831c02800302d809800280800f5b00e088800236460c003001ab6c00c608011fb019d78800c0e83f000126c052c00a0081e2a10009fc8006080026b0092a0808c0562a800ae,
  0x4c04c0004184e3c00986526c40004080ed6500593480240904add00003c8008080064d0e1e5c800a1ac880002c08046d3029288800abad50c009c2e835400180801de10026c4803c0861fa90000fc8042694f50001e07260c000208003e51144f08028449b20008a1b45fc009208034f102c1b880cc5e1db0006a08017bf07a7b48114085d0400bc0d1abc01d808008cb007b8480260809bcf0034a08054080025f015f0882741824f0006c585f180054020730015e08001852811a4811ec0ee3800c822c4d8001083a4980038080510b00101880b408db4130000508028080018500d200800e09abd5300001c803a080281b002310801a080094f03067c80960803541054c7080ea0808e1500c2e480280251f4006c08536110001a4800c08003b93074348062109438019c0804e190003008042080094d001b3c80aa08699310000e8800c2fbd90001e,
  0x7ec8f4009802a17c014a15bc08004e08312c50009ec80160802d61003780808a180000dbd4d7c803e08010c135459081680829c5f0007a080e8080ce210003308090035a30000e100009752c5f4801c390d8c00180853a290002ac80123355f8001208000e301e74480260801f0f002858804208138ef0034f48024080e6cb00071c823a08180670000c884324dbbac000408f8ec002408072e3004854805408162df0001d4800ccc0aec008c08235970008fc80520800757014cb881a005a5d8001e5719b400fc08020ab00116c8016080635f001878800c06cb7000080800acf0017608058249e100002080aa4d00074c805209e897500001880ce41cc24007801c28c0004080058f09620480120800035080016723da51001e0813969001e6c802a0800a8b00f0c08054080184307d928800c0800199065b80807a08151610014448034080115f0087fc80da080cb710005b08148080258d02fb2082300809b9f00028084aa,
  0x8004d500c5a480d8071854008a0800bf5038eb8836c07a2d0002808002c50544e08062081c23b0004e480f029f5c40120b01f9400283693cc001e3646b0008a09f031300000c807a080010d1ea1188004080127d00ebe08036080071300d01480de138be8004409f4d00064080022d179e08805027c5c8000a080020bc6278481222171f0002808000590710a08018080276d004c50806c044958012008008e9108d6880200863daf000028811216a5ec0104205064009a03ac98010808005032b36988008080051101ffb880b402e8b0001608079390063fc804405f08c003a080082352054880aa110fa4006008033cb04c2048040080051b8a41048146b9c5d801e60800e590282bc80040edec400600806d990004ec810808011c30392f4801406abc400b2027a98005601be0c001e1e7c300084080002f08001330587c9005a02ce340064,
  0x815db10001e481683db4ac00ac0801c2d0287dc80c69d34e800261e3f34022808003a9099cbc8106080276b0008a0803c08168dd000648802408021b3000d2080fc2b7808001a202cfc025c0809eb3000d74807e080010d01e30080aa0806df70080548018080c3e90057148064080019900969c804205331001040807dbf0004a8801e081494b0001fc80842d885400480387c40028060e4c01200800a8b00693c808408028df0383ac81b604a5b000020352fc00c6080008308001a504a24100180800cb901b610800a053934003838296c004608000f119ed80802a54ec4c033c2e368c023408178070007148152342668003c3eb4b0002a14b3840004193734000e0805381000658809c080d343001a8080d6083073d0000cc802a080215f006780803808000b30a02d0812a080232900581480cc08019cf0901d4802608070190067e8808e088062f000144804208005930867788056,
  0x80f847004de880203ca558007c1c60800074019e2800183d86b800244ec260002208053ab02121c800c76929c006c026db4019a88fc5801740596f0024c08002d796a8f882020c972c0002091fc5f0000108024080f077000ed8806408019fd0009608030080260f0d4340800c08009ef277f6880a22d66fc013488bd640112080031303d03880140805a950038b0800608017c9000b2c801c083474500006c802a0802eeb05197880120202140014db288400460807dd5004d40800c0800e8709ac68800e0dedac0072b08898008e08002090384b480e41603ec007a0817789000f5083be080042526d99c803604bb8801ce02382c00086fadcc00162955300050080017b01ae708012080030118a88c800605cd40001e08009a300ca04801e081b4f1000a88804208006f1d483cc801c0807aed0008f4803e08020290f8bd0805e08000ad080017506b9ad002c,
  0x80307d000cd0812402e57800c802c48801360a5366f00000c817a082c603000258802a084204000cca485c0012d907e800080808e79002788803608096d10001ac800408008e10036cc80b40801e6d15cf6c800e1e7ea0004e080103d003ebc804008029c30390848056bd864800160800a1f07dcc480126ca098000e080107b011d948036476980016e083022900047c82041ceddc0138081353100065c802e0c4ad0003c0801d4104d80880922114ec000a09a3e0001402ab780024080dd0f0019f0800408002b30057788042080032b254694800c0802669086ab4803e02213000be7a77d4039208009ad00881081180414c0002c0ad6980034080044304e300800808005bf2e07f0802808075d90008a0801e18255c009e0807b37001658800a080056565142c808a0806dcf006600801808003a100abf0802abf928c02360805da902ae90805208000c708005f301fd35005a,
  0x469cb0001802c64000b408001d308006df00d009007e4a655c0116080ea190003b082321a280c017c0806641008ac4806409785dd000024808a080060d563b38802609050a7000014807c093c41100000c81042da504005e0801f01001e30804a0803551040b44801008259e100008480960800335763e908002080016f0558348094224f04001a1988f00004080004f040848807458f040003008005db00cd608100080314b0007e0805a08006230028ec8020081065500017c803c0f715c0018117c8c00ba082b7b7000af08172081ccd5000a14833e04b19000160801a050042b4800c0362c4000e0972f570000108052085105f0001a4803e0fca9000461774d400260800043080005306e349001c0806fd7007020807e04ed74015e08b7f8019e0800a9f12449c802e08000891320f080b4595e78005a03486c002630aa08003408056ad001740804a9687c4009c080095975bb648042,
  0x7f95c024e08029650a07c0800a2d6abc003c08b71c001a08004e106260080100802327003ae0806c08061c701bd6880b6081f3850001b480540280ac001e0800b470020d880244afe9000306a4cb0001c440d1801087498c8002c064b7000a00811a5f0029d080b6080ecad00076c805802022c001a03ffa00094080254f0ade68800c085505d00006083206ed3a000404fce6000480805053003930807a080be25009f2c81240a881c0218080661d005c6c8030082a7ed00007c80900816ae300020c8058d3bc9c00f20a58b00016080092f00db6c80ba0809b93005730804408feae9000038802a0709f4001801ec8c003a080138b0291f0805a080048b3ac5cc806c08136db00120c80020d92200184080215b120a9880680c6428014a08001c9045d24808a08055b70003a080c602344c007008004a30041348048d6d94c000608082310006188054,
  0x80037352d9b8805608030cb000d9c8006080037100e2d08006080008b10bc4c802a06b630007e195e4400400801979002cdc802a080e7df0004e0801408023f30885388004bfcdf0004a08010a30ce5fc80a00f9a5c000208006fd0021b88024080be27007b70803c0880d71000028805acebef4001608097f7005688803e08061c9001c048042c791d8003038c96800420800ddb0ca52c80181d75ec000408039eb07215c808a080438d003c7882006fb2280006080037304447480ae139ae0004cdac778005008004cf011248800aa9137c000208002090dce1080ae520ad40004080e1c1000c24803808045af0500e4800a08023c500b8f8803203b24c0078038b4c005a04642000b208011a51a46e4809e08005f30a190081a2023cdc01ec08370c002a08044ab000450801e08001bb080033b015e0500269cd85801cc080124100555080209f8ff000301d5c9001ba,
  0x3118000120292640012091898003a0aec84001ea5da58008608001c1042a1c802a0804307004d6880a80802a1d00146880a2a0801400420315100070608df0007e0895f2100006c80741a2e8c0082072528002c08007cd0067f08022c174540260080491901de3483480802113013b148058080085d01d43c80ce080c0190010f080780800e7d11b460807c0aba0800322d84c4002e080078b012018801a53fe1c00041ad654001a0806cfd010bf8805e03066c001e083d0000e40234a800480800a2100181880da08002810432bc80100c84cc002a08009892a0a80802008005cf08007370050c10070080138100bb2081b208318c0034026dcc00120561f0002c01c8e801c00852b1d000168830014c02803120800a6f0106ec802408000a305f76c80aa040808001208004bd01e31480901261cc000a0801d89053b80803c,
  0xe7450000e0804553007b4c8012080472300a210801cba50b8004407aef0004675fda400020a1720007c08186a3000228801a68fac4001e08003fb080044f00bab9003a9fae5401d6073138015a08004cd027a1481dc080004718bc6c80dc303d740032871a9000124e3d6c000605e520002e1c1d6c0036b06f28004a169a6c00a60f0a3800f80a9a619000008803008000c703a4a8823e08a1ff300002480360800a7f9b19c080d8080247f1019708006639cb4004408002b3007f24804206cb18000a08033a10032948018080c25300221482000927df900001480700805455005b74836231205000240800d1302bcb880647d238000120802e5b00096c8014080d12f0007648016082216b00010880080802e2500542880e40808885000d7081920801e7100ad6c8070080016716d36480301f7b2c00fc27d6ec00786f26f400243cb9dc000e,
  0x809ea1002a9c805003ed3400220803d2d00bf28805a08024cd006f24801a080010d080030101001100520828d090001a480620809a0f005c18803408051f7000780807a0720d4000c08019330e14848072047350009a08000b301c8e4803208001150113d886cc08001bb039560813e0800d3f005b5480526ce4c0001e5d9f3c005a095805d000030800c08039bb006618801a080125f001d9c801608027b9014aa880480800125080030100cb890060168f78000202ad4c001022bfcc00020800e1d002da0803c5ba1f800288662f8007205b6ec00b0080028700cae480345d6564001208002ab080032901c189001808004a9006fa8805008003c703894880060415b400227343b800380ffa7800a80801877000e7881300801aad054c7880020800dbd0036348816067c180012527a3400780845fc005208323990000608006086e8a500003c807855224c00300800b9900180c802008a584000a,
  0x80158f004c1880720801ad500147480580f546c0006083c7db00064880420808a0b011f048180080150509bf0483c008002f508003fd010c45033608001fd43e1f8800e5cb58c003608010a3000e00803608000df0d877c804c1d226c0014119f840066174e68006c08001c9080025f069a71001806a300002808006bb2ede50801a0802e97002af4802a08e12dd0000288072046fc4001cda86ec001a08220270001e8801e029e54000a080729b012d38804a02866c001e085c03b00012880b208000c1089634800e080d4f9007df880100842c31000078801808592750000a8804a080092b023a0480701a80740014080008901e10480180801aff00629c806a080748d00034880500800c0b08621881fe08372d70000dc871a0800239012a2880520209f4000c081808b000234803c74a06c0006964878001808198eb001188800808050e3007fa8802a0818941000bbc804c08117670031d480023b7bf80046dd62ec0030,
  0xc7e04004819738c000c080049d2a197c809c080894500203c8040080011508002a50238ed04860800737004ce0846e081df810002048014080121d28bc04802e139d40004455b628000a0831bc100009c804a0233f0000c08064a30055a8800408004a90079b080727b855c00322714c80076080006b080094902a33d0014080136d068b64803a7e16e000025ee05c003003b1ac0018215a4c000c0239bc008826bc2c00800800907001fc4801e094fa0100003880040803cdf001e60803208031670093ac801e080012502140080480bb3d000720800e4b1c6cdc8084080130701096486f60800c9d390808800c261280001205e874003a5283480014080a53b0067c080221da6cc003c0df464003c08006a30023f4805641cc6000160382a40092080ba170004708036082f0ff0000bc801c067d04003c080008b08000ad0a7725002a1151a0004277b0d40002,
  0x800b6f1976b8801808033730054a88002298ba4004e0800107080023300ed69003c081c50b0000e08006047e1c001608013df051018806e080f0bf0006f48012081202b0000e88036080014b16d3cc802a050138000605d5fc001c0aa2ea500000c802008030790042a48022028560001e08000f1080064101088500443840ec04f80800b110f3a3c80b2174bb804200801127008508802a08001df00d2b480080801541029d2c80240800d4f2ad5ac803608012c108ecd0802e020c34001a4ac0e00034ad38c8006e392cb4003c080bcff00361c800a08084ef004230803c08000351cbe58802a14f01c00247e49ec00203eb7ec002e4634a0002c82ab58002404a0c000341b406800200801945016228805208007270050c48038044da400640449940054089095900005480441b6b84002a08981800540801279024710811203ecac0026080277f07a8a0808a,
  0x80756b004e60801a0803a1f03cc1c805249ffc80098c5748801082432c800220800823003c6c80320804b65001ee084c003eca0000208017bf0099d4801e08000d3167060803461111800060800755015f24801a1001680006080297500187480280808c17000924807208024050159488008080094f0462688012b5ecbc000a0800047410910805408005514aae8880140803d2100f1608004055248000644103c000e0d7350005e081609f00075c80243eae64000608005ab04cda080720800a1f03c504801a0801625008fa880820800d13015e4c85a6080025900fac8801208009f50fee74800214b81000701a625000061f55640002050e60004608001fd5e27d4809e080052702a908804653fe140006080041b4578008036080a295003a1482760800013080016f157ab9001e182f34001a48af1800d83d9028000cb3cf5000300814543000d70804e0800b576a637c8046,
  0x201018001ea1570400840801aff000dd4800c0812671001c2c83961bec70011a0830a9100057c80080805297000c9480120805e31029de8808802bed8002c0801655003d00800c03f3b8003408002a108003e5016c81017408002ef004ed880d20532a400ea08061c90002a08056035ecc00422fe63000700c5550001a54439c00661c9990002808012b90998408014029f6800a2311ad4007808edbff000034801c080e275000564803c18b76c00a408016d900149c807603c180002a080327b038db480806e137c0030080d603004ccc801215bba802b866b57801b60800c8302b7a48042080169f00c548806008073bd000328805e16914c00604c9f4400562341a00046080071303f0fc803e08016c3039ec8807608005c977f9348054088b153000114803008428b3000084806c552a44019408017b300117481da080071f0e0ed080340800a990c8d488054,
  0x80264b072600805418ac38019a49975c00761bbd78001a096d9400280820a110000e482ae0806011001a3880360801b2f03d3cc80049b21f4001494e25400d8080036d00764c8006080006d04af00805a0807e7100c37c8022d31dd80078083f871000138802a08009d900837c80a2329b80002402a5880066632e140044c9b1a400365111d80010353c5803c23b662c00700592ec005c0802f0b00473c807e080a40f0017c08052082ec6f00017480020801b3b00659880100807a1b00061880260261bc001022dfc400721c0788000c83cf7001520801d4100c82c801608005954f77c0802c0818c6b000a1880c40800425004920816a080062f4bc20c8102080110506fba8816c081ee17000c90803224379c000aacb55801a0069cf80016080009d0204248026080017b00a780807015bbe00002a6c13c0010080074b00468c8012,
  0x8004ebc0de24803e080022d080026b0275c100100da46000180801a3f016050806e08c9bc00a608005d5023e9880981726b803f60803103004c648064081b49d0015b4804419022c005808022250007bc8018080078b0fa77c807e0803d8500f000804e15c15c008602b118002408f5f000040800fad05faa880246531c0003c08027b3001458814008002d70c846880f60827ad50000a480127525e80046080485b03d8cc8012080002b074478805a08094e700038480a402eb04008808046810005dc80360327f00090080004904455080380fc700001c066e88003008001c1024d38803c080c7ff006450805008001df3bc950806c08113bd0009c88046051bdc002ace7048001e0802ae3000b04800c2f9c94006c080056509135c81a60b6d20003408f034900001880aa08b78fb00005c8028080288101194c804e464ec800420aefe40278080206500413c8004081b15b00027c807e,
  0x8000130dcf788070080052f544938800608006a3002964803808086b300688480280800cf7002cf481dc0801fe7004574803608015b5001118801269736c00165d58c8001e01f9d4000608001013ac320801801a01000aa0816399001d8c804e0839539000080803c08a036d00003880285c6b9800020db514003a080b8b700234080320806d990005ec802e13ba80001a04bee4005808010513b4edc80aa12c74800c00800d8101bcb8807e080082901b09480120816ecd0002c881c84e0f2800940801a5100bf1082360801f5102df7c829a0824d310001f0817a50c1dc00160805293000930800602961c001206a80000240810123002088805408080e7006c308006388854005a696ff0006c08000c5080035901daa9004408056b1000370801e9ce8fc00700a33e0100000c804803ca440014080949f001e7c80f43205740006a226e80068b3b0d800163890640078,
  0x8178d50004f8802c08001d3018a408070062fa0001208010790034a480960800c5b135a508008080010f00e600801c037db8003208f4d6900001c800a0805a670119d0800e0801d89001a8c805809638400e408001393769ec80780c6f540036046860004808002f900bfd0802404e7c800840841b0100018080d201b38402d208004cd00f1a8802e19260c006805b514000408004ff0adab48420080010113a904816253f400007a081589f0001cc80040800a7bbd837c801a1948d0001e099f0f7000014800c62755c008a84a0a8001270aadc005408003374f9364803a384d980098116d58000c08000830e4a60802e0800ec32f673c8036080a3af0076f8803c020ca0003608016d903321c800208807d900005080d00802291000f3080560dddac005a08014b1002e7080240e7d88002a0b9804004e080112701d0d8810c080315d0004e083decaf6a4030e,
  0x803d2d001a608190cf858000b60813cc90012d4800c0801f990083e4803c1152d40064032484004e08012730484e0800808001010ab9b08034080511100034881b27a9b3c004208004c10229c080580800fd111097084be0289b400160800469009438801e081619b0010ec803c0740ac0092080682d000d7080340833d4500004881100808f230005f8813c08006b902e770814a60aa7c004408021c1007c6c801031b204003c087c1450000248024080015b01296c800e6aa5a800180866ee900003880100a0ff8000e022f6c00340876c0700012c8030026b440056291ad8003009cf6270000088060080283f060d588138080434f0042b880fc06d9f00042085bb9d00004483721060a8009602f1ac00400800b6500285c805a0803341000948808c0800337024fd082340801e2f0071c8803c080013301b0b080360810cb700109c80529b30400030080a5a90008a0800c02a4980018,
  0x7eda8003c089a1510000208024379e380042083faf90002748046a326780042080821500cabc808a0c7e30002a080032912ee2c84040800665235624827a080006b031b6081e650c28c002a08000b5073c8080c05a3f000062248bb40054080f21b00545c807808000a30fef5c800647f428006601ecc40048090b0c0024080060700616c805e0808003000e58801a17c3fc000c08ca34001208c3ea7000028805e0800dbd0f21e4800608023a7000f00800e578b94008a28d2d0006a081147f00018c81aa08007eb00a338809002bf0805a00801db3044cb880020808d0100076c8046229bd80020053f18002a1ed92400c62d7d38001c081918d0001e0803c0800d870057a880023cfe840016aee988001455739000421030c4003047f224005208001750212288026080085f003b2c8004080970d000cfc80c6080844f001c988044,
  0x46b848004208001e708002090268850024080013700dc64801e08000c703e4e0802808000ef021390800c0800b65081798801e0755dc001a087a687000178802e03fc6c001e080089b001dd0800e081ed1300178c802a08016f900154080f004aba0001c4b0018000c64f0500044269158007e0801fff0019ac80241697fc001c080187d04fbe4800e08726770000b0800617dd3c00de08006d30d766880f4080aa3b00024081ee95e68401120803b0300114084708df3e0000a08017bf01059c800e508ab000820806fbb002de480200806d9300106480101f5fcc000c0840651000504802a0816bcb000120800808381d70000b080300800a6f526070804608005cb452c34802631680800a219846c0058081b89f00192c80420811baf0002a080560806817000bcc803a0803bc301188080180800907001b90806e11818c000651c658002808036d1001548803c0805e5700dda0801408024410051588090,
  0x81897d001218807208044ab0006b4821876bd34006415030c001a9d72b800340836b3900060085580800fef0cb25080180802a5f005ca080380801b4702afd0801608003a90260c4801a141cd00034080083f5f24b880140877125000140803008019150060a080ba4d9cb4001008029a10d35cc80021ed468000c0ab290001ed29cdc003c081b02500082c802e76caa000020ac7cc00280800bfb0055a4800201b458001e5aa534008808002b3bfe88481985cdad4002c080014b15518c802a0801d3f0365e0800a4b8cac0092093b4800307c33b80036080133702c0e4802e06e94000ae080392300714c80a8080aa95006d74801808000c718288c802608041cb00bac88064c0f690000208025d9051794807806259c012a877398009206f5bc01142155cc05b0080034700a08c8008022abc002408202c300018480880263f40026,
  0x80060700f04883560800fef01995481962138a000240bcf580026484a6c00060804847019cc08016665634002608016750055e8803c080399b0007108078045460005e08047a503219c803c0802353000bac806c08056150004ec801408000ef0129bc8018460c7c00360801835000cb0800613fcc4004c639ad4012e03e2900016080a31f001c8c80360800cb30035b8800e9b794c00d2370b88003a0800d0f00468c80020800f59017e4080a20b840bf00000483340800ffd001674826a031bc00030049f20004460df28014a02ba54012c08118e50023bc81721a7eb8000e08016b5126cec80a807bf5c000c0800277051dfc802e08002a508004a9005d190056ba316c00120812ec50000f880580809e95000348802a0801c19042ffc803e96f6e80078080f0d30003b880220ccd8c002a09e9d000c808017f3001040817e08009f53515f480148600a40052,
  0x8863750000b4806e080247d04b2088054082a61f0000e0810c086ba7f0001c880aa0819f9700031c80e20778b0007a021b7400820802db5017688813808003cb00460883680804e17009f08809c080a3d5001b80802808107fb0006908018087600006c08000c709b7788030080024b0111488008068b880042080e68f0007dc807c3355bc000e08016af025ae080060808ac70131cc801808000e30138a480102848ec00508d031c015625d70802c8a2b14800240521a0003ea70b0c019807528c00280808eeb001d1c811005592401900806065023ab4807a0800419045190801c08001a300d5488036080252700170480140808c5300eb24802437425400129149c8009a0800fb3002e5c8026082d7630001b8805808002e7091788803c08018d707b8d0801a08003b9008c5c802208000ad080025f0cf9d9002c08003b30b0ec08024080130d0069688046080065303458480980801e25012fd4817208000ef2cd0a88210,
  0x8002230800373016f750054049b3c01d40812b11000a1482d0080028720943c804a080586d000380802208000df4eaf2c804a0819025000908803005e3a8005e0800083425fac804e100016106885080bc080017b0800233018bc900161db074008c08001910221d480240808fc90002848060bf02cc000608627830000a08022629b7400140807f630136cc80180837d090004fc805a0317f0009c0bc3080004348f30008c6303e8003c08003ad03cd00802a080329902d26c8034080183b000b348032080028315b72080060c32b4002e080b9dd00088880c2080b6db0005d4859a08004ff11bf40800a080037700843c810a298b6801ccc8790000480800137047c7080120803623001b8480360804ee90053a0800c080028300814880300d2e28004e082dd330001a4806e08098dd000410800408bb1270000188038080075701af1880c0080006b08000e903909900120ac33c00368c3758003c2c5a9000760816a2300036c8030,
  0x8279d1000654806e0826581000488800a08017e9295be48032080006508000e31163910030369730000402c92800140858d350002e0800a12992400320de998001c08004ff51e370803e080306704b43c802408014710dc72c805208006fb0173b8801408078d3009ce0807608003551d526c812803412c00f44badc4033e0800061196a8080f4080fc410003d8804e08001d3012c3c8288024a8c00ce08002ef033b50800608109750007e4802203240000ec0e8918001608027ef02b9a4806c080059300713480200803275001b34803a7422f0004a0804091002bf480640803cdf000a5c8038d6f2f400a8160534006a0982800044080481d0090088042cea434009a080007f0207c0806005e08000540f07380170080a793000cf880d00f86e801c259a42c00180a38f1500000c802a2f24d000140805aa90058888030037b280082080122b1b7bfc805608013af00ad38800a,
  0x948c64008803b52c0018083820900006c8006080220f0c13f8803608020270061ec812047e794001408a0e190000648048032044006c060c34002a080147502b378803c08018b3001cf082c40826d050002088052080061700651c803019017c00666b0f28000c0805a5b004800805409b65800140802ec1004d50800a099458700000c800c2085b400320800059060d6080a8061cd0001601c0d400a2043c20001208004072f529c8030080003508004e10da85d002a814908003c08031c700cb7080d20b0784005a080183500a2a8806608020470039cc807a0352a8001c08085a3003240808408020a1002658803008026dd01d5c88002080438b0023bc800a0800097080033d0cce41001a41d3f400b208003b903553880a40b6a2002fa03f2cc0030100002b3b9384807e080bbcf000b50802214a80401380a449c001e080032b01b96084280dbfd000e8048a80001e,
  0x78088004c087d51b000030806045d71001ee080002f0800035ab2f9d01c20803e6502d0d083060800f4f00b12c820a171dd0001686109c001a02f2d0000c0802627011fa8802a084f04002e12dcf8000c0801105009c90800c0800d55008fb8800606f53400240803fcd0034d48116ced848001c0803d7500078080a818da1002b4b8bfc80034cbac6000bc02efb8004e09a1a40022080015d0ea5b880a808052a5029928842608a0583000024813e08001eb080021d046f510030098bb0005c7762a800180ce128006408003593690608044639de80078080092f007ee8806a01c62c00020802a1d004c9080361e8c5c003c080051106f95c8018027cd40066089b71900005080348fb2a8001e0801f85001404807a08005bf00c458803c08006170126e0804236b744001e471b20003a1b6aec000e04757000c07c31b00486,
  0x13ba08007e21f2940032080667d0154a880462f4a1401ee0801a87015cd082fe09386ad00000c80141f18cc0012c3fe9800281fc788002a2ce88400060801669005d48802a07d36400060800829029d18800cdbace0003c0808a85011d78803c08253f30000f080320b6e04002201b0d8002408011c30bf40080200830341000a40801e08019fd1a31d480e8080198100363c80bc01de7c0060075ebc000408088190080dc800834b0ac00724218800040038a00025a024d4c0594080f38f000a7c800408004092694e4802a019f68000e081ac5f000e54800c71a32c009008001df00d9dc80041d47a4002a076098000c08007f7287400801e08002931f26e4800cb3cc1c00aa080114700117880581253e800305785c8006c456e700074625ca8000408001e7023580805a08172b7002b14802c0804b590183148006,
  0x805e2b001cb08080d4ee50001208017f50177348018203dc400100800737004b5480180320ac014a08087c500eec883cc080bc830068a0820c0d8908000a0817c8f001014804a02d2e0004208024cb00de5c801808005570d24ac80060423e00040080074b04f260812c32d3d800a80801ba7004c68804a8c0d4400960803f5f000698807c080004f03a140800e685cb4001008029210005f4807e080b7ef005cb8801a0e8864000c25091c00480806929001d6c80460816a810002a080a492b9d800ac08d18002c6080030501b27480ac0800095080015b021dbd014006a3e40024080875900758c80040a18ad300000c801e4f52d0006eb83c3c00840202040036bdb440013217bd0c00ba068e48017408014cb008d80809c080279d0067d880160803f0d002e2c806c080013701268480240d0ac40006080146f248b5080480800d8d1ad4e0800608016db0262bc801e,
  0x80f8e70005dc800e083ddef0004e88022080353b0009b480380801271002114803a08006a31003e0806603549c009005450402e4080159b01649c836c0948440022080b5ed000b10800c080b71d001428802003e7b8000a03006c0024080035f04d34c802a08018b3001248801208153490014ac80061d8c68003608014bd2a72fc802a4cf8d8001e18a074003208119cb000118801202135c00640803b23014e14807ed90890005411e7280108552f48014008122ad000128803a235014006808001d30800209010ffd00120800c9106f970801e0800425016dbc80d00801237002c4c85a2100f3000ee080043f061ecc80180810e470002048026087fea1000058800aa2f47400ce08006a103b9d8800c0e6230003a082b2a9000084800281fd580022027144002408007edc1e864802a080088301d6888050067798001c080c95f00168080081e7450000c080da23007a088034,
  0x8007c912da1480100800ce500f744820015fbb4006a0800455171a20823a472f4401aa024a3801228d9ebc012a080081501e18080a208001c108002b303d495003008057e500942c800208571810001e880cc0800445005740801615a914000802f2cc001802066c002e08001f300e3b88038aa76380054080564d0010a0804261d8240010080082702d21c801401b97c00360f4828004e043834008e042ed0000e0801cf30016b480540801fe1006ae481d40800107067afc86d801f3b40006082467f000e48802a080014b08a8cc80640c24fc000c08001f349056c8012023550004e87beec001e2045280014669470001e08268870002fc805a5ec30000161980840036080006b08000e306769900068cb11c00123c42780048080035b08003a900f16900727cd3f400f00438fc0006080187f1d19d8800c0800065028a408020879c80002e,
  0x800257080062b00db3900d646704c01fa0800283259ce8828ec5d40400fa08000ef04ad48801209a0acd00002480200c765f9000004800a22f7d0003608077c5000a2c80420821fa90001208042082978300012c806c43f16400c80e2b0401625a12b000249856b8000a08076210012b480543aa94c0012080121f0043088044031a000124080001f0ac788804a054d64001e080b5fd0090e8802208156bb0007a480200946b9d00001480160805323012b2881b60800c2f005a3c80aa0802fe70005c8816c06dda000c2ade0ac006602143001ea08033a10007bc803e080058f02d400801c0804a0f0004388008080993b0024e880226c53dc0020080061f002f5c8054080091d011cb480180804fbb001a7481b408001af0b95bc80541db5fc002a080bc3b00a06880080aff2a5000008802a083426b00045480043f07a400384f738c00044b018c01442e5714002044e4bc003c,
  0x2a76bc00b0080201d00e63c800402df9c006037bcfc002008004eb0303ac8418047004002a178920001e08007e1004dac80300800b1b08eb0c805a01e6900144080032b20d768802408001fd01d880803e0806a370159ac80120c67a00126080393d03f514801202b810000cb0a698002227381c00240803e230005048006084e6070003c080480317d002a838eee0015c080130719dbd880040f9660000e06c6dc004208006b91feb80804c08005e70078788032084af590004248028080baaf000294804a0802359003560804c04df580084080064d5a33008048069bd002a619155c00984f76a4004e0836eff000628806408001b11520d080200802e5b0010708060080ac8b0007d0806cc7cf7800160800557101b5c80300362dc00060802f5100c7e0801808008cb0042f08042083b2d90001148068080072700ef5480420802a6d00af1880300800233080024b069f690120,
  0x80050b7a43d08018080c7190013a08046888e040012c657f00008080273701dc208048100090000408004c714cb38804e4ca9940012080457d00034880020806bbf0002d4803a08019ab036c9080e6065c5c0090080305b015bb481020c6a600006080204d01f3fc8006ae7688000a080013908002cf035b5d004208004e1762ff0803008036b9000c90802c082263f000128806c60eaa0000a0804e67030534803c0800029bf895c81c2082a84d0000f080c07e8a9001ce2ccea4044c0802da90005a48012086af8003a0808209000474801e08000f108003b3065839000e080753d00a88c803008048a10016b4802e0801d890041d080741613d80004923f400024080011b05146880f00810d3f003d088074a444d0000a225b64005008b72c001ed7c44000280802fab000ff0803e0800653031084802408115630028f482160566000030080136d008a20804e0bac9400fa085a5590000308042,
  0x5289c8002802cef800bc418c90001e087fbc004808134d70015448006080079d7c9fe88028080069d071c288026080486d0086cc805a4668b8000408000290800397221881000808009fd0ce1d0803c24c188000c12d12000a8024e500030080112d02591080c42dcf480144080017b0125a0805c3615c800a801d84800040802b4b051ff081340801b0500593880a25fcaec04560a79d8011492d370002a08022bd002c24806408019a300ede480d2083c5bd000690800e0800fe9002eb480285af06c004e021018000c080021d0171308030083ee87000090807a4879e40114631604007006f51c002608015bb26d56880480801b590008f880060cd0f9b00000480280ead14000c02682c0002080017f015a00801e02547400c4c99414002a080b0e9006018806608060f500363c801e0806187007f20808401a8c8024c080e1590018c085d8,
  0x3b79c01040812adb0001ac801c026784006208009f506fe0080349b02c8001e20d9cc00483a8f9c002c020524005e0a28e80042073e54001e080010f01c6c88014080050307c870802e0e79cc00747fdd340028c10ee40126080886100027080da08056b100052c802e080481d0076e0823005c98000c0052d00017e04fb24006c08071ef00099c8026080114545dbe0803609f10c0012346930006c8c2178002e0252fc00622cc6c8000a1c55dc00e408001c927dbfc803e0800053040a008058a19370000208003710443b48058b9957400260808441014b70807c0d2c7800f00e7ac8000c023ee007200808eff0008a080140874480016080064700774c801805145c000606c930009608017270054248044080006d02344480060825b290001d080d60800dd5050784803219e1400024,
  0x8005cf080062b004fb100480804f3f004e60801e080008902b7ac80443cb1bc00160806ac1009f30804810000437810208068081590000c0804dfb0322a8801c080189b07c500801e09990c06960802b9700172880622e8814003c445abc001e08211490002208076080006d080025902934d00780800161012ad4805a3853b0003208000e30bc26480dc0800815741b348018080e4190001bc800e714fb80010c3c798001abb961c000a08002b306cfc0806811a5b0007808019a312b900809008027d1000e208006a85b3c001008009ef12b04c802a737e20001a0826f810002cc804001c4f400322afda8001c080049d08004fd00ad71004428c5b80114080148d012fe08108092ff001ba08027b900558c80322e58d800a0080804101141881b826ecd801d4081c385000a608090267400002890edf0000c080076104c908804e5721cc002a08083b90002b8809e0800acf0040dc8034,
  0x8016251e3bb4801e67faa800240807967000370806c080b93b005768844808000c5142e48830608004a9011694803e4000002baa4c8c01c0800833011fb880543e96a0005c08000b5054118805e0800cc701ad0c8038080529d02c4ec80402534040038151624000a080f0e30013088044081dd590003d0801208049970006f48064081ebe90008ac800208003e50bf240801607d13c013e12010800300825c2b000078813e08066b50008048002080036d0095d8803408053ef00edf0805c084b86f00005885220612dc028e0f92a80046029814001202bbd8000c08001f30081f08012510414007a1dc2d8001008004bd0840d8805c08005e7003200803a08005d1c0279c80140f8c5c002808051cb000b4c800c84d53c0036080133700561080740801db301b96880cc9403300024080109300d8b880700800bcf02b0c88026085f11900008c807008011150011648060088a78d0000cc803c08083a700ddc4802a,
  0x49dd4002415e7c400060801f9d15158080040805e49008208803c080005308002330c240100060801d0900146480840bd714006e3e36f0001c08000e510b73880020c491cd0000048016629ad800080235e8001008007f704fde8801e050f7c00380800d6900493c800a0800949255a3880ae7861ec003e0805a3b0006e080460805219028d348066492138000809a35801ea084fd9300003c80ae080011b061b78800e08321290004fc81240249b4001e0832b7f0000788428c33ce802200800b5d01af28800678efac00365d50a00050080015bb05000801005bf20004204518c0002080f2930001888006bf3dd4001808028bd000f44806ab9143800140801583005120802e53e08c0008adedcc002a03d160000a0800283c3296480121ce498004813a7d80026126af4001e0246500012115d14009a0260280122,
  0x80024b0189108024080335f0770d881563bcb04002408713210000bc80240b04f400460802ac50049e082660b7074009c1673d4000411a1bc004267f7d00078080006d06d6e0806808065e3001d3080340800d55032f28800c080c0d3002370806008074b90047d0803262bfdc004c080ebb10043748044067384026a08003ad00656880fc873500001001bba0002a987eac00540807beb007fa480060e4d680012d41aec00180802f11018dd4800608001cf05b788800c080beb1001c2080684dc350001c49f5d8001e2a218400020814a970003088022080b8af00057c800c08301e10003fc806608015111cacd080f00800e1d16a9d0807e1ae9d400180fa644003e080026b0200788054080017508004cf010dc10034080001d080007f9d762900e00347c8022c6fc84003024b4844002a080709100d738800a08b9f45000024802408002ab831e34820c2a6ca40150,
  0x80922f000bf8801e08011a7006424805a0812f31000bd8800c28e1a0000a12357c003e2d5cb00006209474001e07b75800fc08b425f000050802a08006cd3e970480e208017270011b880140805fd5015970800a0abee9b00000c800e164060001e0815af30002d48166080cf1900043882e404f0100016c75cfc0008d9c5c40028080002508001e74d2e850030ac8144007a212410015c080184d001a988154064d10028e080f0d3001074803c084e541000054800c65cb14004a0973700010112f50003202173400640808cad00510c80380800e75035264806cb1cb9c00180a7a7c007802936c002a080033701bfc88006080008b0d1bdc801853b4bc00241d179400400805ca700134480c608001370bdb888150037d5801e00803a510060d8802a0800fa70059c4801ea11288001e08000590800359028e9d0080021f1400c00800f0b138b0c80ae,
  0x8122d1000150801e080079d004af4801a02fa20002e24e8bc008a4e3ff0003c0bcce80078030858010a0800047080028705968500e20800b7b00dd10816808038410193e08038022d30000c08006410023f88046081790f00129c805c0801eef0007dc803a294720006c08006d30036d885a0859f0800140807be90082a0805a08008c300a12c804e06cdd0002808044bf004500805c080b10700be788072a08bbc009604b478001c0800061080017519f20100206301400090080103f001c60802808020a108277080360803d1901fee480662f49a800300801bd903613880140800fa320b990808e0800b5d00689480140802875001b64801208016a9002c688010080010f082e4880200803071000fc8804e08128890028cc803622e040000c0f55180004080003d1879e0802c26dfe8006c0801ec10b38d0807008002330160b081860ac9ec01fec410b80038136d6800600211280018,
  0x1fda000500844fe7000080804208005cb00d354801c081911100081c802452934400080807577006d0c80420800115011498802a08017d50a07bc8054cb32e4004c0833dc300021c801208cbaad00009080240800445004cc88026071b1c001208005d100bf6880360b3eb4003a0800fb52b5738801a0800167080051500efcd002a081a2810005f0802a1554a40012309b48004808764e100008880a208010b1003ecc802408023510079cc80040804f2d000aec8008080161b000afc805206ce40008a01cc5c000c05e944002c02dee4005201a478006e080075500896c80dc080013708f82c801806cb3400560800fa109bac8837808025cf001ad883ac08a72000e608025430030c4804808a19ab0000648004390ce400080800f0d00172480160405c00044250f180076080033d0080ac800c0805e570064bc80024ae130000a07242c001208179950001988026231284008e,
  0x8006a109f524802801fc5c0020080470f001024802a0800f0b01ce50801ca4a5580182050ee4011808003f1022794800201b2600054080016115f7b880580933cbb0000188008088cbd900011880540800aed51cdd08072080a511002b4c800c21703c000a9f4d40000e07f5ac003a04113000fc11bba801b20808ad70112e483a208e108900001080ca0808065004434802a02932800260d375c001c08008f92b3254800c73314c003e137ad000160819517000174812608001c1027618806008001af0f367880ec080094f00230080120819f0300054480480335cc004008006cd020dfc806c16cd64002a43faa000086b10b00028080eeab000cc080440800053080015b0369e90036082f4dd0004ac806a08049e5020aa8804a08949bd00004c80420f4a600034080116f002718807808031ff003dc881207b41e8004808006df41d5b8800608009050c2124875c0803a2b0018cc802a,
  0x867d710000f0805c080042500399880340800c1101f23080120a9a0400240809ab700024c800e0801fbb003c98800c021fb000780542c0008208015111b170485d6080c509003a5080a48b7c78002404e680006a03a074001a080279500d1d8800ac00d8c002002563c001208001f3025d008058080018d047070802a08024bb096bf4804807e30c001a8e5e780034050af000b416ef1800320800ce30cd58c803a01a550011408114b90006a8818c08067ab000690806e080051b32bc8480283dd1b4000202e2e0000c081012f0049788072405d7c004025a1240014080241701c04c801e024dc00070080c4550002a080140800419092618804c0803299082e6080fc16f638001408005cb12538082c208093b50009b481220b4af7500000880420dd8ac003a475bc00042080395b02799c805408191dd0017f4813e01f8d8002a1677840008,
  0x8473230000a8808a08790d30000b48002080aa6b004d00801e08169d300046c803a0856b000023ba80c000c18c77c008810458c01ee1ea0d80144080010f17a4c082347332f8013608089c3004a94801e0801d95105990802a08003df0a79c4802608005d191c930802e0800a6f1c698c800c442794000c080293f002d0c804e22909800260800119080031d013fb5000a0805d95005aa8805a0802ddf00150c807ac78b20000c8a3638001c025e90002608004cf00d7448024bc4afc00060f0cd000340800e7d021d08800cc2fe50009e024d3c00ee77d738001e79002c04b2080878f004ac880a001b13800e40800737006f90808c3f248800b20671ac00b604c97800166febbc003e09496db00002080040800f070dc9f8805608128a100295c80d608b05430000c080e608000bf1931cc80ac080476f00b8ec804442f01c00100895ed50001148042,
  0x272a9402fe0e6b2000980444d0001c0802531027c78803201f51c001603478800f00800053c86658806e0800d2b02bafc81200800b8d003134820e08060ad00093080440278480046030eac00020804f81037468802e08002b3013a4c8188021dc40030a7858c002285f8d80012033c3c004e76306800febae07403fcd48b8c00040b6fc4000c081041b00099c800c0531e4008c0801069006ecc801c0800bcb005a3c802608017e9016460804c0a15c8004208002c504b21c800c08000c7087534800603c1200002bbacec002203d0f801340803db500e17080ee07a97c03020805e850039d0801e72040c00d05aaa7c00d460674c01180802ba900567c804adbc328008873da48002a28e444001e02d7c800200802ce101311880640e27a002849ba26800243c3ad0001c,
  0x80121f030f9480340805d0b022bcc8012080011bcdd490800608066cd000b64808c081e60d0002a4805a0a97a80016080026b08002dd019015001e08006bb78753080bc0800841179168812408011ef0011d080bc080891100071880bec747540174080034003c02afe4006e24022000ee0805a5b00078c80726de4e00020146aa000246f0dd8003c080866300a960804643227c016a14ad00012a0802b970051cc8228026a3c00320bb1a800240b5c100006025d540030046d14002a459710001218e53c001208002c52b0b388004080023901ab208168bf7e1003a2080028700a0a480320eaa1800181877a8003c0801945001a80806601c2dc002208006790054908008096c4dd000020800a08008c3001c2c803e7901b0001008001510800371026f71008a2c3ff401280800a9902ba2480100800281801aec804e0800107080012513f89100505c683000ea,
  0x8005ad1f7a6c801a73184000360389d4006a5e71000024080788500e08880da1f4aa402b8d0f15400280811fdd000e1c8096080314501324880ba1c72bc000c032904000208045f7000ce880045d5880000c0cefb800080802ed302553880180807c310015088106082187b00105c84520538b800e808002dd170388800608079af0002ac802408cf49700006c800824121c007008005c907e27c804e08002b327bbf8800607cc5c009208067e5000328806a0800859574eb4801e080010717bf3880c840ca68003008075d100095880364f3a2c0060081a3f5001b8c8064080094fad478c817c0c0885700000480600802e9303ee94825e080118100361081bc052dd800a80800f9517fcf880100eb5d80050080025731c5c880400807771000a08800c08014453964b0832008044fb0024d0807808005db22d360800a0803cdd0652bc80ae080217d0051f08036080070900318c801208119ad0009608002,
  0xba1370000401a988000608019c702f5ec802a0805d05001f6880a212212400980800af3022dcc803c08320750001948058080007108000c1026335402444b4c4001a3233f0001274ceac0016080083308e3e0803608002a5008574807e2238a800b008003710230c8804e0876b950001348036080756b01321080a87b7f000070080032b0110a082300397c000ca05121c006c0807db70008dc803c080e8a90013bc802608005cb030430801827bfe000580800f7f04773081140804e0b006cd88228080d1e3003a9881a40e23b000f2080442900296c80300800c070e0204808e080467f000bd0801208021f5031164807a080049d0196a8800608027b902615c800c04bb2c001816bf0400640800fd9001f44802608008ef09365080a80800059068240823e3ba9b400ae0803c1703a6f8805c08791000700800137030e7080600801fe7166d10805c148868005a13595c0004831aec0054,
  0x805f650025ec8026080e8e5000578803c08013452e5130805a126b3c005a080033d0854f8803c06d150007802b340005a080042700427c8028bf780400c0080d711003a148038691ef40366080055704b700817817be3000ea0805e3100081c81760547d0007008006f7551f108008080276b002e60803044b60000401c2d8000d82000005080005354f51100c81000011cfb0c080c6080026b07228c80d608433c1000048801e21feac000608001eb080026900f54100487bea300002080035f2a61e4801208081890005c880360807b1700103c80a6524310001e0800a8b308d2480260800871001e0880cc100006b7dcc90801608000ad048dd4808a0898b0100003084a608011050033ec8246830d68002879e3d80036090c0af00002480ce08080ff000440802208023ef00606c800211a788001c0802cb30033c0800608320f30000e4807e08000951018c88032169144019008005f387db9c802004cafc0042,
  0x27a368004408001850298108004080bfdd00022880365947d4006e0800b57005f2087b40805ea5000348802a0807a23001fd480d48e0bbc009a0c0408002a08043b500047480ea042a200014200e48001c08010a300318080060803a13004dac802a08007d3011b20804e0f345c002a080014b04f830805c056be8001c08005db00d5c080020805d5b00f3948006080017b11e9d08090080207702b45080100881679000030800e0801f8500316c801238a310003c080305906ede8801653bf5c006c04cd4c001e080123701dad8800c0810da50019e0807a08190850000bc812c080982900031c80ee21190802be082414b00024c81080a55f4042808a84ed00002c8016081833b000210800e0b9740900000480340800371006edc809e732b50002405e838001c11f070001ab6296c006a08017090d0d88800e15bdac0016080069d002760800c0802c810071b8801e0802a55000984803c,
  0x5fdef0007c080762d00040882d808167810001b880f40804e9100756080c80b321000b40800b2900d898836a2f016c00480940d400a401e5fc001803f544000c08021fb02815480227d9c70000e0839a2500052c802808005cb03633c801e080130d011178805c080076d3aaa70800408018eb0a4c28805008013371dbb888012c613040070080263b03f9848044c5cddc003a080006d1136b8800c08069c5003ff0802a3b20440006080038f00a050807a01d12c008acb6fd8045004f888042c253e7000e2080064d04029c802408002e70f11ac8042080055d00bd60808408088ed00f5b88008079b5800fa085bae30000b48008810fd400060800133065fc8802408043e70014f0801201b074001001d01c002c080098906b3448028a3506c00420800e7d0771c080180800337004950800208001af2b89648012064b28003c29f170002e13e90c004e,
  0x80e7dd0003548008125c3c000a080007102aa80807a080158301f33c8010080011b010b9c802ac05e68004808001e79071b8809c84c2d000360808f1501149c80aa020150006408052ff00031880060800b470018b4804a08873ad0000388010078cd8005007f778000603eb04006c09b639d00001c800c081aa5b0004dc801e080102515c1d0831e01ed9c02c80800ac124dd64809208000652c114080528bf2e400120c0eb80018815658004a0802113004d5c80064426a8009a08001fd02478c800e080018d0800233012ad9015401af7000b00e58b0004609f645d00000c802aaa9010003208000a702c1dc80c60803023026c8080160818e7d000ec4805a08001511a202080d208003b9aae614802603c290000a09432df00000c8014c9904c00480214e4007602b4280014029d500024080032b64f9a88030082887d0009c8804639fd2c004892c4b4000e,
  0x8f804001208002a5a28918801e02eeac0028080470f00078c802c0309040604080881b01010480084d0864000a109488003008012b33fa48880020800b570a855c80120805eaf001e10807c080800b0116288008074428016608007b501394480b6080025906c9d0808a0ed95c001608004b1029e508002c23554009408002dd04b12c8036081244b000378805408027550434d080de46b9b4005060c0340040107eec000803656c00060801763008fc88054d3a7d0010008ffce3000030803e0801471007b5c801206695000280828b2f000240803e0800c83001b948082156e400036080931100027c81e847f6540042604300005246e45c000208145e700125882fa377b4c012c224d5c004c0805c2f0005dc8054045834005a0800b9b18f408804e08013df3b6b5c804e08001eb021de08050055dc0010c0800bb9003ac881a6335cd4019c,
  0x7a0d940030080232f112b5c801c02c754004e0801aab033fd8802a08006bb1d4264802ac25cb000d2084a2c00140803d2100179c80c01631b40030087a9f500002c806060d414001e5752a8003c08009c71106f08054b9a1a800660800709007de4802813c05c001e2800007291bd0804a78c154002403cd04005aa6e26000e20800e7d047ff483ae0800745003cc080d20800a8b009e64824008beb3d000084805a080060d58a988813205613c001a080001d08000470dccd10046080017b0aa1cc801461e1e4004e08000ad0ab800800c08006b90100b880120827f350009a4806601a6a80054058af000060c1fac00e40c37b7f0000048052021d68000e08575270001dc80d0081515100027c800827b1f40046080075100258080442b0ac8008e5d744c000e0805f7b0004408024080010f16c4988036080092f49d32c8012080177700605880240dc220002a,
  0x80276b002088800c08010c10032a0803c080c9890016f8802cbcd1f00004086b5eb0000d8802077df080244080004308001251a040100c62b086c005469150c00140802a1d000574800a0801999032010800808047ed007a808046080c2bd0001a480c6baf858014a08000bf3a211480020803f4104d170810e143c3c028808020b100451c80c40328bc00060800419023eb0803208014bd1efeec80340744e4001e021be8007a08019db1ad38c800a233a00004a089494001e0800fa700ae708054084344100009880640c8f400030080038b59c9a0802c096da8001c6e92500002081ba15000134806c0296cc00122cf470015408004491456688098080de19000448800c0413e001ae08048cd01d604809c01e4ec032082616c02da02cad80054089d900036080033d02df548006043908002639b0e40010a5bb5c0006083e9b90000c080aa,
  0x8006790023dc80361be4a8001e08028030182ac801e2e5b4000500ee7e001545478a80210043cc80002080307900af7c800408002830092dc80320898d8000608009f5001e1c80180802c69006ac480280800f5b001a948092080b32d002248802e0800959419d6c80680e876c00f008024af00091c81028cf288003c0c68b001c004be1000ae27bb44003208039b30034f0801e184cf4003c024e5c00040fce34012208001f30800665007e510004a8b9580002344434003c080048b026b0480042e925400600801583068a3c80080672040084080316700b87c80400809589002f0482fc080214f012b3c8042080142f038c30835e01f644000e65b9a8008808005f3086628800835c9a8002e080916701164c800605e470002a08a3b4006201d5d802160802b6d0106048022085b48002a08000ef0112ec801408198670001f4803a,
  0x4d7f900032093854003c080260f0144f480b208004eb00c0908008143d40004008026ef00084080240800049597e2880260801c990017ec8042313d980022179694000692ab88005a08003f1018e4c80508bef14006a0802345002670801408260470002f88004080092300ee80801a08000bf0410b480280a896c000895c6a40028080038f00750c80c20800f170025e88442753024021813aa1c01d81fc14c00e60805387035ea8800a0803b23000924801841a1ec00560800d0f725a38800403fff0000e0803bad0569bc80420801fff0044b080280800b6501d40080441d61880034080052f03c09080240800083080015b032a79002c08036bb033410801c01fd2800440e9a70006402203800c00815f29000eb880b00800727002b5883360800a7500e27c80180800c0b10d2fc802e0803edb001ef080ea27db5400ec080277f01db64805408cfd3d0000348046080170f00e3708006,
  0x9f59d1000010824c08325df0002a88234aa6ab000b822f02000241647d80006080021d0ad5d480084b6c2c0010085f063000054800e284e00002a08003f57e0284802208005b30b8ae8803c100007166e610803c1676b80012080a2bb0001d48030033edc0018080036d3a9b24806c080035900825c802053b304001c081e2c90000e480120800ceb001590804805274000240800329237d9880140801727297770807c080019908001d300a3090074071d50000a0d3c4401b888963c001006447c00380800f951ac96c802a08011c30374188024025340000408a14cb0000188024080224b033e10803c08001070aa1788060026568005606232c00ac0a397b500000c8708085fff90000cc801e164b68003c09d230002a6bdbc40032082d3650000b88036121a2c002408024c5000ae4803078acf40006064a18003c0952fbd00002080540a29580034,
  0x8297170000e0803c087a49100005880460804253000504801440356400f61a54080010080434f015d9880b06396380036219e1400122e8578001601ad54002608000ad086680800aa09884005c283cac001e0842e57000058803a0801885149bec803e0854e45000128804e63bdec003cc208b400b20809b7700be50805401cc08000e080393d023ccc801e084c181000250801686e1c405960845f4d0000c880ac01e4e00282080155f0104348044080228500113c812a08003fd30408080120800517002f64806812118400662327c000100800ae7102a20803008134d70002408014071d08000a08164ed00179480320837c4b00016080046fa63800060807b7100072c800c080027703744c802c08022f70079dc803cd01134006002600c00547c1414004008036cd075ec4801a082d6670006888004026b800096080015d024d5c802008003fb01214c8282,
  0x8116fb0016d4811c0231d401b601ede800221de4c4001207bab0001a080c51d006a34803c02a734076c13f7dc0018134cac00480a443c00380801655001d9c801e080158f00f0a0802a080038b0cec44800c08002870800443016e65006008000a708001010a849500045f52fc001e24ef70002c22a698001601efb4008a0ed798000e0804db300164c803a082c435000618803609c39f300000c803c064f5c00260a0dd8003a65007c00300a191c01820808759000800804c082cff50000788002080179b001b5c804e080609d001fb8802808005e7027678802c1d5ee000120256dc0006080263f00167080820801ee303036c800e024f10003c305ab8001c0800061080008b6dc0e10018080001726169083c6080003d7ee94c81a40800e1700747c82ac08154ab00216c801408000e903cfd4806a0802f4502c718806e0c423400540cd217700000480065999f8000c,
  0xff3d800060800b93005484805a502218003c07a31000560990ac006408001f70bac84804a08038c5000aa8810e08003290146ec836a08000530d7148800e0800b1500184480880803dc900a67481a409984c001a08000bf03751080e2080006d051414804402f09c01c2d703800010080059922a520807e45b7e4002604c238006633bbfc00700808fe100fbc480480800577006b64804a080518f001318801601e03c001e05cee00050081ec000d2805da4001e08004b1080078d0055a100760809f05001224803208011a7262b708034080011b1f01588054080004708000c534410100e612a63400ee08027190ec5c880ba0801387300dec85d202284001180800a93002eb080020edfbc000a08012c108c7a8801e1596cc0020020efc00340802c8100e3ac801a080015100e7e08054240958006c08000f100f6208058665c10003e08012bf000ea48028046b6c0024,
  0x80072706a3e0800208013c3043bac80460802bfd000870803c08000ad051e28807206621c0212080025900be3082680800119017ac080ea08203810000cc801403dda4003a097f5000421870740050080042534849481ce08024fb08e030800408009710825488054061b60002408a051100001881aa08000430800053635e5d003c086df5700003c801401de34003608010fd046cb8804002e99800241b2a30008003b090000638738c000401c5b400380807e9d005d7c803408004d50052bc8054080109d11043c800808150fd000fa4801002f28c002c080015d00a53480a605eab800fe080d3fd001a7481ec082db5100007c815a05190002a8080017b08001cd009dd101d8080033d02be00806608079d500225c80aa08cabb3000020804e0ae6ac000a080064d4331d08062081a3f30017fc80520800095028f98802a080139f002ba4800e08004e13f83788036080223100098c802a080082700266880a04cb6180018,
  0xbce2b400a4025b2c01c008018fd01791c80800813b1d0001dc81fe08298ff00011080160803029000b7c804a31879001bc0a8ce8000408020470dfb90802a0680340036080f9e900081080660402cc003e08003ad0082b8800c08020b1004b708378031900013808000ef043b10802e088cc1100003c803c4a0a24002a08001af0312d8802021d5e80094080009702a60080a8022830001eddf3c4005a08004cf189fc080140468e800540877fe90000b0804002c730002a08015c12dac448054080801d002c7c80060714a8000c99d290006608011a516206c801a080006b08001073b6ff100221f3c44000e080d60300013080243af538001c0801349041a308048998820000e08c292900001c803610bd4800940f91500066080115f002874801e080217d005e0880660800305134d6c80600256d400540856a5f0000fc80721ef2700072080025f0131348006,
  0x80017f1281e8801c0800551282cc0800c08014a1000d08803208027d1001a14809008030ef0415c4801e052bc80004077220002661eaf4008203c87000200801c13005950804c08009850042d8800c074d6000180804c0700fb108038080002b1351008004059988005608012b301bc4c801208006530302d88024027be00042080bafd0006a48096326270005808032ed001980814c0c929802b008046c700ed788042086d0910000fc806207b7c000460801aff0171cc80143ea25c000c5f065c0036080048b0620d8809c08044450014308028080517900048080900800b1153ec208024080e1ad0011b8803008010c1006648806c0839ce50001e0806208032d10180948130081400900069c8222080474d000408809808030c7001478800a08de9a100003c8020080ff7f0001248066083d507000188801203e80c00340801003243b1c804a24dfe80010080279b086b68807e22cfa4004e0800151025290801e,
  0x8018770024b080040804a89006ac880260800d5507295c8022aab788006822e23800840826cdd000140802808000590800061d42dd100e6081b41900015480220eeaa000740971683000028826a0808cab000d2481c637d80800daaacfbc003a0b0bb0007e08015c5001dac8042080010f018510802c0401d8001801d6f8006408010fd0247e0804808003050121b0800c080021d01af5881340e1d7000900800a1fd31bd081960812fa300111c803e08003e5067888805803e328003208012df0162748030080496d00f16c806437dacc003e1cc4b00058080011b25212080180808231004b30801403b408002e549c9c00b01eb474009a0800e6b5dc6488482b7fc0400340804087003d8c801a290ba80046080016700a8fc80e0080055d01333c802202b398003608006bb00435c8026c39a100034080009708000d30659e902ea02ef84003c96fd240034080020b62bd1c800e,
  0x5a818000c0729800018463a30007e08009d903b26c801e14d338001208fc84000a0e5aa00038090a24f000010815421a7b8033e08009f5019e6480160800a7f003de080ea02d774029c080132d00136c8024cc9d84005e0801645026790805625a75c0004080008b8e4c64801403394c002a080009d08000b301a6610072d6e014005289dd98000c4503c0009e1870cc003c024a04002a052b58005a0801999038d2c8016081ff6f0002888014156b5000100d5390022a08bfad300002c81e05fee4402020800cb51ad7c8800c08050c9002b20800c090b8a7000018802ac7e6cc001a0800827661840800c188a9800820806e7b000f5480427e1920002a08000b308001330152350048080637f00207c801e082a6d70001808080080374f003e808040080008909f000804e31830c018207a56000ac055668016a1a747c0042,
  0x890ae100002880780b6c380004dc02c0000e02b024007208ea1d300004080a008084f1008d00812008010033339c082f007cbe000fc0830383000188801c08038c900501080060808225008184800c08025ab004a4c802a080004f08006070753a9022e28b50402d2080015d2a0a78800605827c0096080020b01cd00800c0808c3b00179880181939d8000608a4e40016068280002a08007551a12dc8062080062303bcd8807608000ef03b0c4808a080021d0bc65880aa08001a307e85c80fa805da0001e09b5bbd00000c8092098ec0004e0801a23005204803a0b26b003ba1ac9dc009c080244d02655c80a2080008308001df023f41014aa9646403500803d6f00652c8046080000d0800017276001401425eec8003008052db0023f880061f05ac00304968340066080004f080008b057d41003a0801cb501dd84801a08005db007e38800a08000e508002f906657d00020800b2303688080662c89ac00ac080bdd1000e348062,
  0xe20ec0216080006708000a3084f61001208473f50000b4808601fa3000300d89d0004e4e460c005e01b6d80008088ce090000e8804c023f1000020fc5e4001208012290056f8847808002e3080079d00850900140800239228010801008003d10df470803808043cf015880801808016eb0c9dd08036082ccbf00016c800608125db000e1880ac08001c108001f30700810048040f50000c08002ef0375a88050080eabb00108882ce080a27900836481a6080011508002a50a47b100040801237445218800c6cb790002c0f0cc8001e080bdeb001744804270eab80082080854b015e64801e3e58780008274898004c646530000e71e62400163b6898001809b868001e4ecda401e009e0db500000c8146080009d18bf508184080aefd000918801a0800c1100ce9c8054054b0c0046080005908006550429c1400c1597f8000e01eed40006080075511be8080c0080311902680080d008000ad2021a08014,
  0x80181d00cef480a8dcb5ac002c080d23b002c848034080664d008724801808010c90de4ec800c0800cf1436764802684d0c0000628e82c0082080251900147080120804c6700453c80021ad7d800180f2068002e0b724c002606427003f408101ff0003a880322db5c40040080183b00aeb4804808098f90051cc813471ba8403a808003df007c84804c0800509062e4480620801b9d043fc0806a05accc005608000e9029cc0807808004c7a1b210801c081e72d0001f8802a0800251086394804808022ed00591c801e028f080008080972b000898800416a5e00032080e08f0026bc80760800c910e76f08080193cf0001e37a26c00301b413c002e0800115094f08804201db14000e0f7888011894e7c8001e080060701ee7c81264f8cc0000c08021f100ebc88014068600003403a9c8000c0800709002e8080140806c5b0082d8806a081ae03000c6c833c,
  0xaa08bf000008805e0368dc003c0843e8300036c802408cf36100005480c2080094900ab9880b4a04a800082080552b007bb4803e080042d05c8008022078fe40038080159b00337c80820800fe90074b882e40800b3f8c34808130080b647000ea0801808c3925000030804a08022670ce4ec801608016f90047d08044080049d00d198800c200b9000760979ea300000c8012601f80001e1f244400620c4e80010008001c951288082300802ed3039b608060a45a600052080031d181a34805c0897440030080148d00131c80281454ac006c01b8dc00440835045000164805208316310000f0809808001850175a0804c0aace8005a080009701f8b4805a080754d010ce08078080f8810029d080200804df900fcd0803c0801f750511a880a8080cf7d002b2880780bcc48040088504800786acde8008404c440001808012c1020f1081580802ec10018e081383d3fd0006cd473b8021a,
  0x8065ff000ca880f80247180108088131f000128801c08002510f2940805a083bfb10000b4812c088ce4900003c801e0800751028758802a08020ff028ecc80980813a5700202c80b208ac381000090827805c420006c080032900bf7880249c0880004c080e83d0057d8819e0806d310074c4811048ba3400d608000433c1e60802c7857e800460d97dc00b6080bbb1006770810e54db5c01d80d14b400240a581c00024269b80094080222500c2d08018059460002424b0b8002c1ca680002408fa64b000058804c0dad6000620802eeb002d74806a092cb0f000018800c080303b09fab0801e02ff1c002018043c00be08006ad2a502880ce51adfc007e03b1e002980511500068080b5a3000260801e08001a509d2a4801005748c002c080ca0100439c8046080c895007fe080420800d01006174804a4242c8008e087260b00006c80b0081ebf500008c8252,
  0x80469d0008c8811e08332870000b480480806f9d00cf2482180836b6500079c80a208029e900552880ea08002697101f4807608180cb001c08824e082874500036482320848b8017c080402100832080dc08015f703b058809008023c501fa5880020800139035a34801202ca2000180801459078b30800a44f01c000c0709140042080002508001a325b481004a104c54016c0f0c8400840a83cc003e3e59d000e408029d5047e288028075828006c07fc20005c0af6b8001e080cce500710c80540bf8dd7000004800a080044502637080ba313b0c017a08023d500265883685ee458003c3fbec0000c5fcca80066074c8c005e1df82000020801db3002d6480840804c0f005a1c80820800df31371f08008081732d00028080ca0410c40050082e6ff0006148028080b3ed00017480140f52b40006080e29d0059188060067358001203374c002a0802c5902d8b0804c,
  0xa2fac004c081341d000114801e1958b8001a2cd094000a08006a3002fd08048080001d208bc0802609b167300001480ae08000f100fef88024080d5f50068b0816009556c9000030802a080023b2cea1c808a08025bd01f1b88008080051b04b84880760806fe30004bc8078080b827006b04809808080f50154648004049554006e08045ad016bb8806cb5fcf0000a080d9d30027fc80c61b50d000c238b474005a1a48d80220033258040a031f84004e0801f850615088004080034762a7808074054d580018172c18006a080062b011cc480622222f000be0661a4000c5d8d9c007208005f3005148809c08001190596a080300800139012540802008088ed003e80803c080277301470880520800b99052344800c0fd31400b00800509ca7bdc800a3bf26800d2062f34006c08004091b89dc801408038dd0034f480460800107110a48801804cf9800324454fc00de,
  0x80408700068c8028226c14001a40d1a0007e080065301174c80520801ec5015fc0801eda19cc00240801d350401c4801830edcc006208005931a033880224ba674000608ac5d90000788014d009300082082b8370001a4824804053402b208008536fbb888022080130d113184801832fe44001e08023450014e880d20e84dc00260806e950007a881fc080f563002dc081be081a2c10013648004699d74006808071950014d4807e277d30006609dff8f00001480400f1d1c001208e68000300800257008160803208002d701a14480301a585c00040806fa300042c801208022390006908014080947b0001b8805e08a19f300002481fa0f93f80054021f1001bc080582d003058800a3113dc0014080031d0198dc802808003a9005cdc8084084334500003c8030880aac01584f2bd403de080150b00a3288052080050900b814800e4ea82800640800779004b308032,
  0xd01c8007e49ac8c001e7804600054073928000a035184002c11e58c0034022d1c0002080635f0014208064231ac8006e08009f519249c800a080dfb5005a18800615371400200f3a84005e057ae0000808032b701f370812c39a768003a080011b08e8b4801408005cf940214802a080993100024880120800871002a1c80ae0803acd00ce388186080115906e3cc80a8080512301a25481ce779830002408935330000c880720800e1700691c80221a1ae000420e1f5400746a35ec0028c09e64029c08039a700a42c81b0af9574018a7510f8001808087a10029e880480f0bb8001e0805e750056f4801e0c7740004e080269b083f6480240815f6b0031d4803608059990008d0800e09a4a400520800133016e308014080dd570006f8805e29588400c809796b900002c81bc113bb402b008006f109a164800e01aea80072,
  0x8016930071a080ce08000b30788b480a60b7318001807c668004a0bf422f000004803608c788000c08006bb002290801ec5be2c000431b2f4000c0e3cc4001808000df01aed48012080a1b7000c0080260807901000c94803c09053d7000014804e040de0008eae944400ae413f2800e008056e700f65883222f2d94044620eeb80022080195b00365480780303fc000208001fdc71d2080485f25b0000c0803a510009688028080baaf000a988060080093544d97880540802e0103b4008008082a30006008000c71c6390802e093a05300000c801a080399103bce0803408000d308d2288062a9b79400181ff71400460800049080008303517900380800337069a78804808009893ddcc880ca7c496400ea08022a307467085f40802fd1041ec8824cca57b0000e3e5f4c0010080007f0800305025d65000e46c978005e08016d31907dc800e179c20002a080143b0132dc805a,
  0xe088c0156080621d002838807805f568002408047bf0485d0801e08030fb08325c839c16c7c404f208002dd00aa2880440800511043ff080160808f53004434805c080102b0026ec80424ed6b8000c1635500048d8ade00010080095f015b4080020800115080016f120f35000c0810dd10003c48042080030500c8608004082f0ed0003a880440800d1f03f25080e4080534100a508803c08682d50001f0802a0213a400220800ab500e418804254117c0020085b14008e6c868800060266c4001208027a7002bf880180cbec80056080425b0003dc801e08000ef08003c70409d100d208044d700c02c80ae083944b0006b0801c0800859009858805405abd0009608000b5080010d107845004aac5cd005e07ff89001fe4ac24400140802ce100c11c80660800017897a40800408053ef007218805a0800dbd1f497c800256ba80005a080d5650005b4801c0275dc002c5d2e1c000a08000c517dbe88024,
  0x6394d4007e080074500a8d8809208005d503e3d480360803c97000d58800439d8900014080d117000148803a03f804003c08003290bf52c80480808ebd000234807e0821a6700027080c29dfa5c003408002ef0132fc8012080dd89003cc0800c08005ab07a838800e95681c003408003130b79e4803008006a101473c800c08001c1080021d0291e5002c3d53ac00b8232adc002a057d50010809ac8000ba0804369003c3c8054068c4c01d608002813b18f882160808c8f0002a48054045c8c015caabcfc00f008001f3857e2483420801d230008c8801e48e1ac0006080768b000280803008bd05f0000208016098274004e196fc8001a0c0cdc0004080004934266c801a08008ef015ad880400800377083988803c1b02d0001803fe40002008022030cd88080049022f8005420f61000120596dc000209f2a800a20800751534824802808027950065c48030,
  0x1a6a0005a121be400600804dfb0078fc801a080095900ffe88064080002b080016f0a3d71001a0802bf90030d48096080013908001f7012431003a085afb5000054801808000c50164c481202bfdf4006c08003a135544c84a60800985057f38802208022b7000fe4801408065b900407c800c08006fd1adff4802e0806719000348801e080155f00594c800208586730000b88052080ec4d0037ec804e02092801025e095c00360801ad7001ae88018029f88002a080dc930057e480120800059080009503d471000c038478002001c2880096080dbcd001954806408010a5009b3480147bc4b40006080e31100013080220802225007f14804828a3c4001a091aaed00002880a80802f0500ee2880360c923c019808002ef051784819857759402d0443e0c016e4148f00022089b561000024800c082d19100099c8018080006b065544801e05c4a800780807321004818807402e9f000ea03784c000454660c0018,
  0x1c5b4c0002080024b00d360801c4fbf7800da080800f0004cc810608015c51e45d882c42f90a00150274e0000680801069001790808837cb6000bc0a7728002a1c5a6c001e08007e102e59880b20808dcb01293c806e08028df020168801008009fd076c9880360800b2d0e036480b60828687000b6080d603837c011a0d7a00006808000e9058fd0804631c35c0024080044f00864c80500804ce7000c44801ebbdc80005a08fab1f000014803c08051a7001acc807008e959f00005480c808001f70e137483a21e8ae001ce08000c14401d480040804115001fd48068080ae4f0097c4806a082405b0005e8801a0898a7300002c80040804f250027fc80021861b8007c14a12000180806cb3000630800201eba4003c216a2400360fc6f8007e082976d0000dc804048297c0096083a1d7000060803004b60000300800655c39ba0803e080193304543c800a4631d00078,
  0x3b3e1c007601e27000021dbd9c002807a9940014cbf81c024a08000c56a5540802a0200dc007a080721900b678806a064b54012208005152c7c20806c081a5c3001b38807003e5080224081f1590012e0802e4a92d40012080002b292320821021084000180820dbb00045080440800d8d005f4880240e89c000be7e6bdc002408003df0064d4806803735400540802ed300d1d48030080025f07b3f480cc049eec011e06eaf000e00c9170028650184c006e0201980022ccdf8c0026081092b000148803c080036d006b208016080c9790001ec802609499e7000038800c0809881002770802808001df35ae40803c080017f080034700d3f9002c06ef90006a0a2c3c010a080043f4f70688012cb1e1400182a917c026401e86c006c080474b0078d48142080366d000f3080180800071037860802a080220303bed480622777c80052,
  0x800c0700587c803a0800a85007f08800c06b8b0007a01c34c00180452d40016080040f2b2b40808008019cf0038c0840c64f698002c09f8e4b000010801808026ef0025a08012671dbc0040080003bbc040c8032080021d0426c88030037f1801180237780260080022303dec8806c080299b019c908006abba5c0058080ff2b001b54804208003050f2790800e08051a10005bc806a0801fa50024c0800c0804efb000528801208054e900c18c801808001d308005930089dd00080e5894005208002a501146080b6051e54002403df5400161ef6c0001201cc8c0050080214115ddbc805e080044357b7c0809e08026f50014fc8088025cd404b2080023b5d9350800a080031d00e13c80500204a4004651ced000080800b03013cc08060045f800004080467f000e28805c0b5540023859e0b0007a08005ab70be6c801208775bd0000688010ae73f8005a2568b40014,
  0x803497000820800a080070905b55480442f7b9c004808007570186648004080035f1a307c80e608038330034a080300805551004a00808e05e83c00241176b4009008005295f59bc80380bf23401e408158ad00125480e0020d2c014e080cb35000768800608002c50bab4c8066080033d06d470800c08034a5000d088026080004f10000950585ad001c0801b050179048066080160701402880f808048f7000658827a0800347073a94803e08003a1007df8804e24ac94005a729788004c080811d0004e08036bb4f34001492489c000a2775d8000c232920001208004690053648044048ae40118025404024e0800e5904ad5880b208000132fa75c820c8e5f8c00060802065031a20800c0803a13000668801e080a60300049c8040082162f000174803204c8c8003a172efc005008005e70ce90c8100034a7c016205367001b67c8e0400900800241080042d00fef5004a3c95f000ea,
  0x800c41378dd4800c080020b00786c80442f82c4004c0809f770001bc8036058dd0006208007131c2334805208005c9220a5880200800da335e478802408011e70058c0800c0c015800480809e330010488010082e6190009d882ba9c2b3c000609f8bcf00000880400800617023f5881320800b8900309c80260800a7f02c9f8801608004a30a319480540834cc3000054800e080cf0b005c18817a080025705f88482b007e5ac005c3bb21c004e080135d0dddd08010044f1000120801b9d0faddc803808009fd03ac9c80720ad8d800b4040bd0003a1f5c84008a08020c50013988024080ae2b0065a0804e0f0dbc0104084e2ed0003f4802e0800125bd0ae082780820bab000550800c0800029080006d393d29003408ecba900003080600363300032385edc0028103fec02840818d450009dc827649c1a80010080017f044ef880204bbc380082080755f000324800c080024b08004190167050006080015d08001c9014a010050,
  0x8d93e001ae08000e903be8c8008d27634003607d37800ae08107e7001b4c80103c6f84000808000fb0fc99480dcad79b4001a08472db0004d0802801f140001a0803bad03acac809a030eb8010a082e4b300092c802e08003a100c82884a40800a3d0091e0805c08caea300002880340800355056700800808111e5000190801e1aa824001e027b78005a08011a5002a948034058efc00200595f4007806bb6c000402033400a2997e6000320ca01c008208002770800599006e29001408001af50af50804827a040006031f00000360800fb50d0ae48096083b5a5000088804c0851fd900003080360800a85067d4c811a0ad67001ee02645c007e0b3b58004c0800bc301fa4080442b80f8001006b4a8034e0e9f34027e08041650012808010aac220005630e314001e082dc790000c8802a082a5e3000194800ad11cf0001e,
  0x80004f02f340802c080493d004148805808013d500b74880a8080332f000828812ed98adc01a2c9856801580815bfb0001d88024c9db10000a3a631400180e604c00060800061080009d0b4601000c080e017001d88809008002951d9418802408002d709ee80808008118ed0003808046080015b03263480480c2a24007208006d904db80818201e88400fa0800287329cb8802c080f5030009d0807808b348b000040809a655efc0032080008b04722880040832731000060806c109fc80090118f0800260800b89002744802a03dc88013008013df1418288164b7ef6000360810a8300032c8034085565b00003c801808093f70002dc810a0638f8000485d340003c04aef800300801c2b009b5880200413680054080156b00170081ae08007570a659c82b401ddbc00b844ca2400602800003080004973db4d403c0802da10008ac80d40825285000e84806c080001f0bbae48004080027708002e7036b4d0116,
  0x8077050009748004080be6f007014800e0823a0b0005c0801e080c5c007e14ace8003086313800100800581014dd8801a0f362c006a080017b04f380809809463a500001080a20da18c003a0802e19095ec8804e080008b05e344804e1127a00048080399500da7080080208400144b5dc3800a0080089f150258801a0aef44001608022b700223880780800ab5661bd8805c08003d14f4290815616a54c017a51cf500060335a5002d670e47c009008005d105c08c804c078cb400246620c400c6089900500010880180dfb18006ccb8d10003c01fba8006e08001a5021cdc80221a09e80018080098f002898811a0800d7901755c80a4080141b32392480220806f3d009828802a08039eb0044ac806c64613400b016449401f2080b17f00149880160890739000024809c0858ce70001a4806e080204d001bf8807c0859575000060824201bd7c002e,
  0x202fec0026080abaf0054c8800c08002dd009560801208001d3676d2c800a023b08003e4f7d7400360800dbd00a10080220800af300168c80660350700012080022d17cd9c80ba08008bf0057d880240501900012092184017c08077e100bf5c83ea080033d12b1a081d40982a801fe0802a4f0d376c80880802ecd00144c800e08001a302f3b080220801d63018324805a1692d8000601a7e4003e15b710002808003ad093a80800206187c001056d08400024512f80004080097701f47080380804c07001720805826faf0002a085b4e30001a4801208003e514803880060800cfb01af4c807e080022d0be05080e0025e50005855be400372080250700acec806e01e38005bc147528003e50fe8400600e5ed4003008003130079dc801808366670000ac801c080015b5c8f14800e022028000a080037100c714801a08685450000a0800a08008a5004c2c8014,
  0x814c45001fe48048038374005a0800655011350802a084694001eb0b66000340831a4b000138800608012533232148032080963d0001b880a2041b9c015008014e701595c80a0025fa400545b974c0020080004f525b74802e1ac8e0001e08cf26900003c803609a723f000018801a01e6a4003a0807ea70036f080140800511025b58800a269dcc001a0453a0008a0812d5100334480100800b9901716c807e08001cf08005fb00e611008a068064000856c1ec00be080061f051810811a082ca430001ec810a0811e3d001e88803c08012b900617080160800bb9845364800e08001eb0920f88010043008006e081aa2f0001cc81da0d7ae804fc080004704c0e08026081594d00036480ae56fe18002408023f9000cb0800a0804133015744804208003a119a508804e0800191041e44802a080c7e100088880560801391001c0c800c0930e3d00001c80880801ce107c0bc80ea0297000134166b88000a,
  0x801f4901782080320801e490132ac806408028810011ac803e1ee9c800222c958c00568e9a0800120894c9d00002c800a84561000081de34000120801c8b0054ac80704acacc00020803afd0064a8808a12cc1c0072080082900c040802e051d74028e0ea79800144017e0001808001156c1af080280805507008e20810e192d2c00d408011a72d1e14801601b4b00008060fe00102084ca210002b4800c06e8ac034808019ed0015a480a8041594000408008e101e7ec8092b93858002808003d702ee48803820dcb8005e08001c1009a8c804a66bc980030050e8800a80250880016080033700738c8048080032b1b14dc802608053ef0140508136080030502493c80300470dc002404c52400620800fb3042628803a080352d0123cc803608011ab181c988008080d9b5002c4880be080489b000e3480a802871c06ce08003470eb5808006,
  0x146ef4001686a5e800b0080033b20eec8802ab6ad6c0066075838000408000c508003470b646100420fa1c4001e080076d0fa9e0803608046d30005f4805a080122325de80800208006cd0086ec81120809af3000678804e01cc740008080298306df4c80120801c99000ae88108080652f00108882dc0eb240002208001f710521c809c084000700005480120829459000060801a082b8f100005c80960800cb30050c0802e0810f690004a480500801ec100386c83661190d80004080015b01299080060800c310013a48018080088328a16c82c60801525003b78803408000535060408014096578000a0800443047e1480140800e1d0021ac80303cec440028491c1c001e080007f070050807e0800eed05ab948134091b3e700004c801008670e1000054809808b22c00129e78180004080005908000e906633100260924dc011a126d7000fc0804a4500f32883640800047049050819208001a5027d8c800e14207000b8,
  0x81002d00552880c6d930ac01b0079dec02dc02816c00102f3cf40068084c97900031c80a20800277005b60819808029e9002750804669c96c001239b340001e080130d02d47480126ed720000c3b47c800120f27e400a401dd34000a0805047000e58808005a75800780507f8000a18dc74009e088158f000058802a526ebc00520800313080038b00ea91001e0800281017c0480061fa3b8002a8a66b4001208000e38a6390806604941c00e402d15c00060800043080004f7bddd1003c080064101fa5880180928f8000201a3ec001c085e0ed0000e48032a4822800de0a198c008208011a51b019882ba7813b4009a0ab00000a2088dee7000024813e082a1e50000c081b60801ac9002db48066031368025e08027e3062754802c080a1fb00088c800c23f89c00720828ae30001a8802401f1f0001e0801c8110ad5c8030,
  0x80e87500051c84d088015c007e043eb8032e080062b0c22bc803808cb91d000014807608016ed053a30800208099290037b4801608003d108bd4080986c74f000460ceed40018080024b0b510480541ef1ec008a08000fb23b158802c080222b0a2a4080040802359003888800e08013d90aab9c802408478f30002fc80460986c1900001880140800c11002fe080cc0800335026438800601e1ac0034080013703017480d40801e0b001ce480d2846a8802400817375000e188294080063d00e8608060a3f060000a080d9eb00024c80541a873400d808017f5151a64805061311400288e28ac010e1fd298000601eb7c003033a77c00362f9d30000c0802c9f002b3880600800409a9b168801e05e6140014d2247c000a08000b39dcec0804a9c256c005e084e6a300015080020807a7d003aac803a0810993001728801e0df9d4003c029ae4003c080003508001330482ad016a,
  0x815fd3001a5c80a60804ffd000780802a0809463006e34806608005d50509a0801a080008913c32480ea080065b0028b8807208004bd1c966c8048076174000cd6b32c00b404c19c007008020ef003b34808008300c00641364dc009e025a80016808032a7000af0809a0302c4002c01a36c015001cb6400400803e0900e25c80060800dff03712880ea03ce6400780800cfb36bb8c8146088a3803e80807087002ce880c8083fe6b000598803c02b5d000100627f0000c0533e8003c08000c7080011b0688210014080c119000308801c0803127003fc08030080cf79000120802c19dab8017e0812c2f000d2c8080316454000608013f300a600800c08007d3776668802a080120d0ccdc480340800d8b052074809e90931000be080d2470083ac804439aea4007c02168400601ee31c004a8d68e0001c080071f007e48800808009a9d9f058808408000355954508046,
  0x863504002e2e2de0001e2884bc004a062f9000940804bd902155881ec0976b000140800977003f6880d806e0c8037c080e197006b40835c17de1800244ed1c00034cc0d0800180b5ed8001a080058f043454800a433e600018828870003808061870033408028775470003608004a373455c8038080563301d8e48012080022303d490801028155000300800b1101aaf0803c081c40f00184880925dd084006a08000d303a680801208005a702ac3c800808007450039bc804e08006df00b35080180807d7500058080120bb9f400960800a9f047630808a39c9bc000a082a94d0000d882460800dcd0044ac812ca21c8c03ba05c7f000800800053882490806606d384006006e014001e071f9800a8080340f000448800a080089b007bb480ea080034708004070068d1000808a420f0000a0801808029e308db90808205ac54001a0211880036,
  0x800295005bec8344080640900232482021f771800de0800f4f00aca480e0b0240c002e77c6a0010808053f5000330811a080004710d2a4800e081dff50001c08030094ee00024583e8800180803059001e88802a08811f10000348004080042d11442c80505e372c0006080110b004a2080468782ec0012d7a570003208016bd005ca4801cbd54fc00c0080aef50048b480f880be5c04d8080238f0d7d84803c0801b7300102c806e38b7600048080037102a430801c4c2b88004406413000960808d4100214c8024080064702c4bc80a00800e5d00260481d0080044502554c80fc08049b5000dac801e08aca5700002880040800089052ec0801a08003f5035df4801c08001d300ea3c801e0330780024027210004a0284bc00160249f00012379c440024122f04001408003d702333c800407914c007e08002ef15ac08813e08028d901ac64801e0768c00002,
  0x801d531227e88016080754d002fdc8042080468100f078802672193c003408672dd0000b480a81c950c002c05fe3401720803491000a988032034154008807221c007408010a5002f248204080757700ba2c8276080085d034198801e08019790be58c805e0804fb7006b10804e08041e7001c44804e44dc480110080116f00483882640d1890004c08014b70ae948806c03f960002a08096d100021c80364346a000060801afb003714801808013c31cd6348012510300001488d69800063e212400185010c4001c268284002601e388005ed78d34006e08018fd002c80801c08018b9032b6880500806c550167d88160042c78004275c774001e080006d08008bf025db900381d7db800061eb8c4002883052c0036080068307a070806c1950d8001e0805c2f00dc2c80300815bd1001824809008095f90014c4800608007eb01e4b080200800e95003eb08046,
  0x802a250025748428080153d04b83c84380801da5025214802a58571000300801df9137650805208015f702075480184f45ec001a0805bd50007e8802413402000640800287bfcfe8800c3411000002080008908008ad01cb45008208002bd03232880603c25f800da080910300136c800408003a9659e14802608007b5003070800408019b1001848801a16321c001e0a0d980004d915b00014080366104e8f88004863e80004808004b1038c7080180800a390054c081441b44880042084903700018c80120800125029190801408012b9001d68801c4bb130001213107c0006100001d1dbe00800e7d1f34006004e89c0046081556f0025688026080009d0c9db48160072a140306087f853000180844c08084e3003c388048080a69100020880040af890001a08145ed0003d48012081eb0b0000b8805e0800e593016ec80380801393000bb480340808db5006d74801405434400160801fff0034508014,
  0x821da5000dbc80241646ac001e08003b3080044f004ff9002cba6460000a0807a9b001ca4800627abc0001e0800f530e8f1480020e9200001201fbdc0040031af4002a0286c8004208000e90e52cc8054080004363425480720cc738016225a2d4035c6855ac001008000a70173c483fc529b9c0002080017f011c6080520808a4f00036c8032080b6470009288030080dded000a78801e08009d9008a5c805e0213000038080063d018f1080641403e800486e5068000608ba1910000248020025e2c00a21cb3b8001e08f194007e08018ad267070808263a1f4000608001b7028fe0804a367ef400280801ab1001b84804208001c10577c880ec080018d25616080580816513000510809c4f5eb80024080359b003750812c08036050045d8805402dcf0001a42d4840054081859500038c80101680b4004408006410477048016246e40004e,
  0x8394e700004c80c40801f1b036594810208a38ad0000188050cf2368004c058bf000421d63dc01a0080229100079480760802263010260803808513eb0000b080b8080062f22d700818c08e8a80006080031305f1cc800208009eb010d68806008008ad03cad8811a1f9924031816ffdc011a0800265116780801005f460001e43641c005a0c8cd0005c0812cd9000da8801008008db002358800c0804fbb00bb80800c080010723fe98806010174800f2080472901d524807c0809f6d007e3c801823dfcc004a0804bbb0054b8802405674000a2082c3db00017c801e080001d08001b7098bc1008208406a300021c800e01f4e0006a01bc24000803abd4026808404d7000114833e08023330bb9f083420c3d3b90000048042081a2db000418807e0696a400180800b510047fc80280801619006954803808013eb00132480040808bd9002b44809624a3c8006835f6f800543bfd10000a,
  0x61688007208003f509acb4800601b8a80010080020baa8cf88006080094dc17ab48018a71234001e054cf00030080373f008af080a808a66000900805aef008880803834eb3000966db6a40090137cec01000800c5b0a8b4c8192080067923d12081a084c46001c6080166d2706cc82ea08009c70f5200800c0807195001a188018074b7800360772dc00402348ac001405555c00100c933c002a080080fa39350801801c800000808000ad08004e102357100340800599cd1b38801a08016f900d0fc8046081d581000168804a1d4dac0040094196700000c82b4414754027a2300880006082112b0006cc80021bc9f800600804423013778802e08013d52971a4801e0800029528f90803805ed8000180800425003950801eaa12ec00042024c400e6085463b000040801e0800a1312ccd4800a2115f000d808172990000c080420808189000dd48134,
  0x80ae2300535080160807c190071ac800e08611150000b880040801dc5029940809008002833f7da08096080217d014664807408392d100061c807c087119100015c800803d5f4004e0800a93021fb881900800455073f38802a081d3e7000b7c82ca11e9e002c608449050000ec804208000c5052030805808002bd28a8e0805a0448d4001e6d6e30003e0800acf0039bc80480703cc001208000430800049063b01003a04569c003e08006b9038270800409f828004a0d283c000a3c8220004808012df045150813e15743400c20b3bd0001c0800edb471be8800841415800101178e80044049ee0003007828000541b4a480064070890044608014a100970c80420805c29018d00804c08006170270d880500803481001e2880280800035106698803208d1729000014800c0810337003b5480660800959002b30803c080fb1b00015881000801a9300589880f20809d3d00208c8052080006d080008b0adb51002c,
  0x21368004e01bbbc0088080e97b0026f480260800e590d9ab08078ac6540001226a05c01d8080031321bbec80020fa08800462fb95c00260944d61000010803a0e76e4000ccb7b4c00120800c2f00546080cc55f2d8001208000c526274c802608037ab01628880040800e4b001110801208068110013bc802608026ad007ee0800c2516f800240e5f0000a60a94f4900000c80440801df504efa480820801085028248800836044803f48db4f000c00800e9b0156908060081320b0000f0805c081e40700068881fe646c3c0070c4734c003c84c474005608001f772bb18804e6ee1bc003c2ec57c000a10521000380833aed0003a0802e1babfc0026089fb09000058807c0e7c000042081023b00186c8066087127b0000f0800e447b44007619e0a8004e0f14dc009e08011152b6810812459c6580008021ed800b4,
  0x8003c7034f8c80305a63cc000602f6880048567a9800440829afd00010080160800dff00cc9c8014080b111001dec8046081d9ef001c20804e08006237361c4809802015c016008001c100cb04828a67af80004e082a88d00049c8066066e38001e080736100d29480160910b0002408000df880e788048123ee8002485eff0008c019f5802be41b0cc002a080244d0fa73880580807e55009498800c0801a69072ae081aa05f19c002a082a703000168809008021af004458800e08022391297fc8004080c7070006e480ba0800eb9001380800c08005bf0241f880180808ba9004488803cc530400018080491900051080aa044144002a0d06d8001e09a955b00001480182516b4006a080a7b1000258805a0f254400f29428f001921f4da4041e08003f101e7b0802008000fb068150809a0803f5903a80c801ad181980016080055d063dec808a2965080050,
  0xc345a800080e80d800460803bb900063c802a087e6c70000a88030080f35b004ae8804e05463c0020080a9850004ac8078082b03f00014c80be081eeff0006f080840353e800c23e5bdc00cc1ae84c00766b86e0001e482f4c00320808c6f000640802808010c94e66f080ae08089d100c03c8224030ed4003a4a81e802e408007f7003610801208011ef006614800a7e6e5800740800d3f292a3080460a0bf6f00000c8104080079d00bc6c81500c704c000453d06c000e0800d81415aa88046080429700078c803e08356d10003708058080253d000c6080140814ddd000bc8804602bb54001e0861300072080101f05064c80384586bc0016080443f000690803e2ff32401f63033a80248080d375000508818c080215f0009e0804208006858fd8ec803a080668b013ea880b408000c7080041b021781000208027e3000f1480400801faf002f4c8018080296900084c801a0802f41000e08800a,
  0x80107301eac8803e0806e3b00c754801c081c5400201431dc0024105cbc00e23ed8b80392080768b00043c810008013af07ccec801413808c0028020f4c00ce0803e2f059290801c081314d000d08805c0802f2700500080280815b770002d08026080034708003ad00d6550004080507101e33c80980800c410078a483e2080370300d2a8801408077d50082c08018063a700028080030100f6c080261c7bf4001608107c300028880021b92e4004e68cd0802640faca0031208000430800107775ccd004689f490003c041c58001e0802d1d02d924800c1a7e6400960897fb7000048804e9c28a4002003ec54003c080d4e3005e64804208356350003e0800a020ebc000e1e4ed0000a080531d0096e480201602dc0018080307d004594808840ed440012559c980066103adc00120800ae7006438803c5117d0003e1cbfac0022080003507ce908024,
  0x8007610097a480087f208c005a035e40000405545800b40923700002080040f00393480d608008ad31a520804808006fb00681081ca080135d0420d48220038fdc0012080541100061880186e7138003c08001b7368d90801a0800293005a8c8094036ad4002001bdb400280e89a4000829f4a4006608144910003e881260ca5f40130068ba400142f707c0078cb2964000408103ed000eac8056080017b2d5390805208000ef30dfa4813408003b30a2e248144b3b35400a00800b5105cc7c802a0800649029d188080080288103aeb8800c08687000466be6740126695ef80054046d10000c080017b13849880565e3b5c019008bc60300003c800c08001854ac1cc80bc02222c020208040f9004698804e08677b30000e480c88e5ab4001c08000470a2d148012080187d150e7080840800071071868816a15c1540048601604002e,
  0x148740002c0830d510005d880420815f7f0020d4801e0c80f800224a247c002a0811a3d0000f08078080002f223260803e0800cf11ebadc80241a5b04000a0800407104dd880ae10000133ad6c4805608002570a9fc081d8080004f4f2270807a0825361000554801e0805d47003be080120d7bf400120809cf1003d8880cc08001cd01d18081fe0806343001c7c844a086e70001e6cfbec00580867e4001808091bb00aa4c800ca0ecfc000e08000e3080017507d3610024027e38001c0801f7b005d60801208021c100daac803003f27c005601dd7000220aa1a3b00000c8078080004970e2048048d24c2c00300812b6b0001ec807e080113902121080ec052aa8026a01e95c007c024bf4003e0800a934f06108078080ae9d0005c0830c0800d3d0015f880280800af103445880060e6eec001e08014b1034530800e081848d000254802812f92400063f112800081f86b80142,
  0x82dd54001e2d7e9000785c9b800048080005342d9b0803e14225c0030d8e62400ac082d69700008482ae080247d0013608468080655f0002b08004080023b0800355006d99007408bd66100002080420800c77087434800aa58f8800080802419000db88046027d14006208017ff085d18805430cb0000180801d71074d70802a080a97f00094c804608049ab0013b0802a0803f65001ddc801e080032b6b90a080602098e000723a8ce400b4081e76300140480960800115080016f09c769000601b2dc000c0800dc7017afc80c8d398ac01ae080090781c6a8812c080003d0452408020265a80004208014b700227c840c03b25c01f2080020b0387008006036f6c0024080063d0b2c44806857f944002a08037010020a8803c081bd450014f080180801a21025ea080222329ec00e60808b91001fd0800c0800fef00be788016a2fdd40014083e45f000124801e080025908004eb009b99003008001e7111f988004,
  0x829e090000f880760800a6702556c8012081dcc50000a8803808e84c900003880760800f25002ff4808a08000ef00fac884080f7338009808079d5003b98803012f718006a0800af100222c801a1b59f0000a0adc0400180808639003cfc800e0864ce70001f08052085419f00005480ae0debd0001a7d716c0136889c5000680ee6a000040b9a48005c8e58e0002290972c002c08009a30b51a4802a9c75d000d2081794500010c801c080122b03444c8062082e285000550800c0843c87000148809c08003f10d490080de1031b4003c3159d4025608208210008a0821c080128f007b1880200800449007508801c080040f01fbf0805a080025105c61c803e0802e7f000dc080c6080302307561480e23d3c5000240fe9e80014080025905488080040801ce1003cd8801208060bb00dd648042523cb0001a080640300023c801e0803c290006a080181a9330010648b46c003c,
  0x808c3b0042488020080438d050ca880b20804627000ad4801aae79c0003c081b09d00017882ca08008c3a9f3548216080251300251883720800647460bbc8022084db81000360807a0800cb900f2e480220802141158b38807e064d34002a0809cd9000948801201f2840012204330006608003fd016ecc800208078ad0013c0806407d778001a0c43449000004802808056e700612c802c7742e4002a0801edd0cb1988006daab7400e808022bd03336c80b0080e71700704c8084080c0d7007ef4801614c9e800440876505000050805e08006d94be5448092081e20900109080be08000430800065d8b275035c083d5530005b4812c08076330094ac80760231a8001e0800b1500233480ba08007552ab7488032080380b00bf6c81da08083690013f081bc43151800a8080373f025be8802a0800a13427fc48010080046900d2fc80060800161024468806e081080500011c8010080065b53442c80c0391e84000c0809e47001a9480600800a610ab324803e,
  0x806191000a9081180800bdd0042c0846a9660d401240803085000abc80740809c3500556480be08000b5080087101c5c101220806db7004394807c695bec00a8a0827c001a0b6b00000405e278006007e16800980885b2b000028800c0b7730007608001e72909dc80080800a7b00c25c80280800dfd00513c800208001158b5e20803a0813c5d000174801808004cf054c9c80243d758c002004bdac008402c14c006008016f9001f9c800a080357d000d38801408002b30a07f0816812d1e0008e2adadc022e08001078c76a880fc08003b30e349085ee080098900503480360802fcf01a2f880320801d63000d4c804e331aa8001c0800cb300129080023df93c0012084f0d50000f8808808011690982f8804443a5f00028080002564c1a0802a08085a5000f0c80aac8f21800102bc1b80008080a31f009878802e04c4ac001e08006a3013a70805408004eb1c2768800ea87484006a,
  0x77576c000a160cc8001a081a85700008c8034095679300000c8020080082375fd5480362756c000103626a0000e0812a85000524806607be0800a208037df0079ac802e830268005408005e701e9f0800808001991a73e080400b6e20004401cda8003a080a6ff0015cc802c45260c002e130470009e0b0864002a33a9a000f008001370d64c08186080006b04b17c807c08c874003008002f909e10c801e0806a93008e2085780801aad1ad9b081c82012200018121bb000ac087108003c08011a107faa080260805135004b94800c080c311003734801c08001c133da04800cd11f9c000808001f754a3dc80420802e9d004558800408008f902b350802608012c12828b4801c08001a501b75c805a0f4f6800743ade300012080bdc001c1f30ec001e0621d8004e0813339000dbc800601fe30003204cc4c000a0800e0900fc788044,
  0x421e0006c0803a870019c8803c08001f30800281039d5100621428a40006081909f0005c0804201a98c003c14332c001c04032c000627dc800006080046302252480aa7c2220005a0802a2f0058fc80a20800a8103c3f88340081053d00010885b465c9c0000a080008b08001f30fa92d00060804c1b0088e08002083f57b00005c800a0800b933b32f8800c080463d0003f0801808010a3001140804208001f7a1ace48042b8a628008c16c6a000180805873000430802408008e99ee198804008024d90094f880542bce000054af5c18001a02b9c4005a0201500042080025f0166dc80060477200034112de8008a55968c002608224a50001488070342858003208447a7000064805a09bd20009408005cb0800727004729002a080511100191480fc01cb84029a13372805060803b1b02aa3c807e84b6b000220815fc50022d4804a0801727181d0880520b985c002c,
  0x4628540070081ad49001644805c08037070007ac8370080016700c80481500805579023c34800208000d30810888046080052f069564802026d6c400120800acf4843888040080103f0055f8803c08020b10054c0802408001a3009588803c080006513c680800c0ab918007a0800fb501060c8012082ea930005b08096030f44001c1424f400083230bc002a045128004608268c100038480261994f0003620ea3c001208006df0056e0806c08018eb0ba538801608010f10a9f7485363d60f0000408090c5001308801a080464500344c807e0800115252448805808004450076f880661b6bc4000c080162501d094802604887800b403791002f899d2c0002c0235d800248e7ce0003a1ce4440036d626c0001a08009a3111fbc80060f8380001008003734552e08008090070002208000b50b637c801a083c8b70000f880540a487730000108012080397900a6548016,
  0x8096a900213c81b8080061103da9c8004080027708006a3009e7d00f8c948ac010e590bf00054080139f0015388022082a0fb0009cc802a0ad430018008018d7001cb0808a482fdc0012135df800361c2a2c0014037754001e070018005a0808a5b0023a480460496f8006808052c30180288024080051104b290804c24cd68000e0b8e4c00a6080001f08008210a8571012e21205c0174080db910005fc808a021538026224fa8c002a080268f002100815e01dbfc006408034ff001a1c800601fd10001806bf400006044bec000c81ffb4002684cbf0001e08006650800871002a95000a0800251007f8080980802e250047f08064080c83f0001c8801a04e6bc000402210400620803109013358808208022750754a480480bbe6c012e08709801c07607b80294040b30001a2ffedc0018080c0d30083d4801208206ff0007a88012,
  0x80006d0297c080aa9f5a74006403986400501830bc0166080473900058884e80800bcb04f8e880100822f4900016880488035980032080273701939480600bbaf8b000004801e080043f08c3a8806a1d02ec00080800ae5082b94803008449bf00006480de367258003a08000b30925a4804e08a0c010000a880541662600030a74cc0001202a2dc003cc9b0c400c00739ec011c085e90d00016c816e08009a978f5f0801e08023a700957483660800b150060b8809608b8207000014805e1f79a0005404dbc8001a05ef04007608003f105a378805c0834cfd000160815408023b105fb0880068708ac00260f39a000ac0800d8b0018d8802a0800d2d04155c80148a16cc002a036608003008007090f62d880b20817cdd0025bc8030080011908006cd017e75003c083604d0005f48042087239b0001c8818208022bd0031c482506bccdc000c208e3c0086091525300001080be,
  0x800b510037f08066080007108007b502b1a50082591a8003f2025d5400660810f3300017080100800e711ddb70800208003f101f214806c1861cc004e0ae8b0b000008806a08000a70eee9c80f0093adef00000c8092080749b0082a0801e0a22ec001208008e91c01008024084161b0003f8804c08001c112c1e0804e087afbf00009c80980800d0100229c801c49356c005008006d3006b0c820a52adc8001c0bf070003c08000ad0e383880ea039234001e080505301d5c8801e034ee4006e080033b2d2f90802a3ab92c03d20839f5900074880420637dc0016080009d08000a736a3f9006c080059f019e9080f203d48c015c080de59001334801e08039e5028828805ec42fe400060800a850253b0802a08005ab0a619480720800b57010b48802408005bf0077108066045b34001e07d598003e083ed7900052c800a436308001a02086400e808943790000cc801a083d87d0003a0806a0801e17001c2c8006,
  0x80019908003130316a5001e0806745000c4880540800737015960808c087d7970000b8804e08002bd0c029c80b209a5a8003c080038b58113080c2083aec00b2031d5800fe043784012a0800617024ac88006aa7ccc0068080109301a90c802a6c1478000608008150049fc804008000b508003a904215d000808031390147a480a608007c3153cc081580803fbf0235308028080016f0153c0802608038a7030b2480d209f5b00082080cdfd008a84800c080804700063c81147741d404760254e000dc9997380030080563f02a948801807fb18001a0c03f400180809d2d001124803a17700000020814f15000e5480b2c95b08001408002c5971170806c0c1bc8009a4b09e400a84b4a4c00680800fa70032cc801006fb1c0086154558001e0327ec002e08009d901248081560824f7f00018c80b408030ef004d34801475b0e400108f2c5c005c08040430143fc810e,
  0x574c04000a01e1b000180813bc1000a20800208023c50b6b84803008003df08005a700a9f5001e08055c900094080a2080cc41000dac80460829ff5000690806215e1dc002e9bf430008a572604008008002ab4bf514803a1063380194865360011e080025f06d05c8042080009708000e3182fa1005a08085a30030b4807e08148d50000f081c402c618015a08161fb0005f481380800455005ab4808cc26654022631bd20000c08000b30521b88030080074f00e718800e0800095080035902aa85001205af580070230a480056023e9c001608002a50879f08014039028000a3bb47c0002039110003ca60e8800180805f63000968806008180ef00218880548d15a0007eb7238c0094082c07b00093c805a08028bb00382880242f514002720800cbb008a2c82e813d71c002a080206900d95880c661cce400ca080022301b28880480808e510048d88012080366d0087b48030,
  0x80f6df001350800e021fc4008e0c93d8001408006476d14b0800a08190510004ec800e08002ef198bc08042080289f049124808404571c00dc080824f000e7c82a025d18400ec101b84006610c108001e036a1c004e0833a2b00014084546b11680068080002b1fd5e880963438940012a538180064080036d0101d0803c0350e80008107ca8000c08003f103a570800408000bf080031d0642d900500800d1f0e1628801008afa11000078800e080042706508c804008004bd045da48006161760008c080cc2b000ba880b8080c437007b78808c082895d0000808016080015d1f3e0c8002081157f000110802e09b273700000c80245db4e40062038578001008021f500418880b00876e890000e880b20803a31007734809606c16801d60e4d3c06009aab9400040805f770006fc802a087090008c08007cd132308801e081b883000e44801008003fd164f04806608006235bf2f080b6,
  0x80069d14da0880300800e9503a908802647a71c0048080838f00f8d4800408026650b8c74803808200e7000c44804e0800e7d034f4880728d7ba4005a0800e87007640802a0800ae509bc9c80600806e29003cdc8054080940100043c8024080098509838c803c3a75dc00160694c80024090a72900003080380804a030003a080302d2000000a08000a708005a7033e95002a08002f9015d088104080116f08c77081e028c61000cc054e780084a0d570005e5ddd9400060800d690043f880360800977001cbc808a080c42d000d38801ec59064000c08455210001ec803878b054008e0832def00058880aa080bc4100023c85a615a16800b808008510085f8801a0b94a4000a1578f000240b35c80012080365304047c80022f2ac0000a08004b10aefb4805008003297c3fc481b4080010f09a52480720800abd00d140800e080071f003db480240809e0b001c24801c3aab5c00200803fdd0035ec800a,
  0x3dce9c00b00806703002b0c805401c3b4002e080562300034880020809743000b14803c12473c00280479f400600bb584002c485f2c003408001f702972480500c88240012080742d000658803a08006ad01c76480721253100038080066501a54080282f0850001e0805aef0012848036080a4630017288008080058f002888801c04fb0000f808089ef0042b08388080033b00a80082120800aa900677c80d20de92800160800239c4c2548062ab62f800240809d6100cb00802e0800493cc4b6c8072080371b0068408018080051b004cb0804801fb0000ae0802ce3009b0480d248fc00002a01b7ec00f2332e78000a066ccc001e08175e10000d8800205e57c004c0800295036eac800e0805419005bc0801808282d90001108040080286106ae9080201d7fb000580802d89003ae0844a0800dbd0039e482a60fd2c0009c0800a75001fc8800e020fb40022,
  0x9534b0002a0800bb910f98480b4085b7bf00016c800608005d1099368800a0800115216b6480621858f000ea0801613007da4802a080028d27ecd8802e0aaa3c002c1bf9dc00182e812400dc08010930051248002d335380094080071302ad808228af5a500216083d339000054809c08006f10043bc833c1b44040252080032b01ecf08002ceae240004081eb0f00171c8002024220003408b23390000a88056080f07900421c802805b674002c089f761000094801208029c3001cc0802808008410031b08068474c20003008018d70023c0813608040a300084c800202edf0000408036cd0011e8800e246374002e082cab9000150801a0800853006044804e0801247009e808012080bf39004d44811a080092b3c64a880be133a7c01740348fc047a080006d080049d0834f100c808017a5007940807808002ab0813d08072089d4c004e08005810489508106a16c7c001a080069d002990818a,
  0x52508004e0b765c000a0abbb8015608000f1529e3c80300a6a63700000c802c08058df01ed648034d0ca1c002c08013df00692c81a8080062f016344844c080007f08000e94990dd024401e2c4002a0495000026027a6400124eb150000a049584002c09d7e400600808dcb002774804e3e65d8002e2bfe5400240803bff00047480782d21fc0014027de400842e16bc000a0800133069ab080f60302c4000203700000360c59b400820806b570021f080186788a0001405cea80018080b0e1000298807e080088300329c802e09e490005a082ffab0005f481c808001bb08ad2c83aa800d2801ba147684003008016a90072fc80180987bcd00000c80aa02d7c000460801541001d64811a23bb0000180f9db000363c4bfc001e0800443335988802a080493700045c801a0800f4f35d0e0800c0804a0f001d08803c,
  0xb6a08001608017e90c04148030091a94900003c801408002ab00bd7480520800025080004fc8ff41409c0cdc3800660800a1f0f821482c0080044f00b74484981e503c0004180000730d2548042080028100618080620610f4000a080c103000cd880380720c8002801d838003668ce44001adc12d8002208039cd00054c805c050d5c0012d3f5e800348b2540006e87c83c01620800e9b0016a080240804eaf00048880460ebadc0032080636d0093088028080751f01c3688078033b58003c080035f232530801851840000060800fb3003f0c80c00800c3100348c80560801bbf002b888022081d3950014f482c40800305016ddc83360216f001d60809a61005114800c080771d01b524801212c4b8006a046284004258a5b000500801c810008908060039cb00048080006113046080660c700c001c0808f65001cec80260800871054d308016080197901ce548026,
  0x80653f005394804208185d10004688018081210f00262880660264e40032064258004608011050c17dc807209b3f7f000018801e0800f4d0011dc80180800097048d2c800c081b2a5000a8c80020800fb3401d408058080161b00a5f0804e0801b3b02eee4801e035478007a0800133011d648012535720001026a000001e080b31d000354801408019a300640c800a58d6b8005003db880120522958006a6d568400a203d3b001b2080bfdd0006ec80ae02df10021c73aee802d60939c4000408000d3089574804208116fb0049e080540852a6f0000d8807a072164000a8db2b000d208a04b10000b4802017d1240094cd6e3c00180800edb003204803008000fb1582bc80f20814813000970807c080008b171348801808000bf101b38800c0801517038c10800808062d50003e080120810963003d5480128cd69800227e8d3c00321486d0004602aec40026,
  0x8005bf0dd97080c80897f93000100802e0840aa7000054803c828ec400180810a4100039c80805b688c00460800d810a1c7080080800b6f001ca08010080009508000b5117841004e81a3ec01101f3a14001e08458230002d880101bd75800900973f800360800293016f1480de5f1360001808034010221d082240210b803300ceb780052418d04000e080dc0d000128804e082179f0010e480e80458f40008080a6cf003974803a0800641031038800c1a724000d808000a701eb108038cc63e0001c080319f001788803e0b36bc003c080733d003d2480467ebda800621a4a9c003a1000035172b90821208000d3058c3c808a0804253001fd880225f787c0078080062300260480025b40c0002e37e90c005a1923f0000e08000df01de5483b4460eac006040cc54001e103df00004080194900b05883026303f4003a080079f005730808a,
  0x81afcf001df880a6080644f00486c80300ace9c000e080009d0ee030810c08000d30353b88030087532f00004880601f4688000809867800280803c4f01d9588026054ca4001608000430800053575e810008080006508004eb071e3103f4040ea8005a37df6400f62765880050080030121b738801021d6c8001a080006703839c805e0800359004ae880c808005e7bb3cb880360802afb09b8b4801608008bd012cf081161ff804000a080003521f9f0802c0801e3d0059f881669a3f4400022cc4e800be080d9a90001d48122080086901392880de6167a400060800f6b006220800a0811fa50006cc800c0800da30e6484803e6926680100048be8001e08008a568379c80e008012af01026483e408593b100008c81da05830000040805ae50004f88042082ebb500009c80140802a4f005e3c808808006df253dac802608042d3003f10806608017b9000dac8028080a0b70099fc803c644844002a1296d8003c,
  0x5e674001a081e223000da080640800ddb008e98804e08021b50044dc801a0800251033f9882200643f8028806d6c8000e044eb400420a1248007c0800b93008b208014084f591000058803008005c9121118804ca28ac0002c5e7be801420811c3f0001ec8180080080508d7ec804808009efda0afc81b0080069d002c94804475281c001e23bf900040080062b00bfd0807408028ed00b1f8803008006f7006d48801e11dfbc000621062000060244b4003c0465dc019e1ec92000b2080287500183c80420800fd10082f8820c080775f0044e080a21f88fc00ae242e400052032604003e0803bff0084e0800a08002e7009294803003a854000837b2b4004c080bcff000b6483620800515058ac081f8068410003a080210d02328c80e608022e1002bf0810208000c108007c301c3f500700b444400ce0806dc10011b0802808150e9002040801e08017e101a37c8056,
  0x197ef80084080006d60eaf0802a08005ad066dec8038080051100b12c80220815749000198801a08000ef01961c8028080858700696c80982ebd3c004e0c93f801080830e83000068801603ca2c003c057f54014491094404103a0604002e081da9d000180801219392c004204ce48004a91da1c00522d85e000080800c2502e510803408004070a0368801202b974014a080c41f000150800208001b101b5b4801804492c001e080300003c080062b0be238804007d418000c08076b5001bf080900800a6f008490824e02128400340811713001464800202c9c80048488338007808046d3013ef8801808002095ecbb8800a080d3eb0001bc800c08073bd005a3c812607ed2000a8080011b0e0af0803e08008690718ac801c127d4c004e080025f534300824208004ff15b8e4827c080025f6857fc8082080078b001f80801808001611151d080140808843002318800a,
  0x3adc78004608033c104e5f48002082b1230001b880769c5ea4007808003df9810b4801a135bd802da2210f40432042e70011a0800065080075103d19501980802773000abc800e08031a9030f1080240802c5700c4a8803608004930bde4480069060d000340800c2f1f5018800c0800095069b70803c0805fbd007cc88062028f3c001e02c128006408075970159f080082ebe800036444e5c001008066b901e9e4802c6275e4004230c268003c127f600010081545d001c80805035e0a00088a135b0000e0800f0b00128c80063e02d80048037378000c080177702cf008036490d4400067ece18005402dee000961bd5ec001e2db2b8055e01bc8c049c4a6c7c0026273f58000cb43fa000344ae998000608004e105337c8008080e68f0001348034080062bae888c802a1607a000023276f40022,
  0x75b84000a080052f079ba8804e7dd21c00320807dcb00c998806ad84dc4001208004a9011d308020099870300001080460808acd0001bc8006c3a9380048585ee8003c088350004e08a8e2f00003c804e01eeb801b008000ad08001a5220219006c0800ed126ca60801e3f7c8c032c0c2074004621c3c0000292f264002810edec0026c0d820003610fa8401020a9bd0001002bef000ae08001070178bc80200567ec000a047be0001e0800377167bec80440800883001f4c801e1b56e000600810ff700026081801e44600366663fc4000c080a5cb003c5c8010080232f11880c802a080031d0ac06880060422f400b0080913d0001fc803608127070004708034130c68001208075b5001254802a080799100e790807a0804b8500c43480de08008dd0ddba0804008031c302fca080180860b8d000150804209366eb00000c8006030ea0002c,
  0x9165c007408001bb008f84805a0802e0100244080be0800a9702d924806e08012970076e8807805534800ac0800de50c642080b6269c0c0004080289f00bd84816a081544f000c58800c2aa3400048098189b00001080360808b9301051c8024115fdc00e2ab1e1800080a3e0f700000880520800139080077300c5950086080075700c808809c08008c313a740801c080067f975468804a0803f0b00357480760801a2d046cf880a208001b101f83c800c085dfe9000144805608006b90ec680818008004eb0113808456027ab40076146778006205a76c00ca753210013208001df022b54803208059570095c880c01cb71800460800679002f948012080f319003ee88002604dfc00040a13dc0014047294003a088f19b000090800c05b39800a4dddfd0006a08111e90002dc80422cf71801260800923007c4480740316640168229cb4000472b54400360800851018b408002,
  0x7fb70000c8fa4d8000c0815b0b0003808004080683b001a2880360800d850358d4839010e2c4024ec69af000ea0800a6f006674800a1ef288000c080105100267080a469d928000a0931da900000c800e279788003c7124e00004080ce9900037881520801f1b06f89c80a2080457f00b4d08094081c805000348800e78dacc00a60800c25047d60809808007453203f0801215476c0034081593b0011048006085196100022880200800dd3001978800a080008902c0c480509c68140072100000b0800061a9ebc100d00800c070061e08014080ab19000338804e17398c0082084fa0900007882640809829001470824e1767740010099a140002033b300034080e2f3000b288074087b397000100804c08000f101d8c8824e026bb4005806a2cc00120800125081df8803e0a9424000658af900024080007f0ce9a88022046b2401ec11a0e4000e080055d008a10800a,
  0x806719001d6c8042710da0003c08000c714cf3880761396d4004e0800b5162b1a08014081e4800166736ec009e08000670262f0803a08133c000601e8d000361df07c000e0b1e761000008801c037d70003c0800b9900ef88809608025bd0b36dc803c08321190001a4800c034be400e620c1d00208107dc001dc081cdc300009880040804a5d015c0080060a5498900000c802a06216000180801b310043b080c60d9a64003e590ea8005e3deda401c203415800020801b3b016d3c807602485800de0800e1d015aa480960805035004dd081e2083058f000a1c803a080002f08000470eb3990044c1867000060802a1d001ea4800660eca8002208002d700bd3c801a08000131acc00807208003ad00854c813e08a56bb00002082380803b71050eb080122a138c005c080052f0049ac803007c00c002208008ddd43790800809d760006608000f1017cbc8012,
  0x80cea50034b480069c8ea80016644c7c000208062db027d28801608016e5004dc4801208003a9451ae8800c3707a0002408101f9003d688014114b3000343053280006509e44001e03d440001a0808495000f1c804c080187100288c80680802275044cd4802801fd94003c0805f5d02af24801a1a5bf800580805d050003a88036081716d00192c80c6080008b080065302328100504de72001a4080040f0737a881540805fa1000c308170080027705129081809d04b003a0080a76b00c2108036455b740018070dac001e22a658001a02f1ec004639b4d80012080928d001ee4804204d07000f01a30d00018080029526f28080140a83f8002a08092c300034c801c0800de706200480ce080ba0d001d508036099dfc001208035dd00bae0800408092d70015788030052f38002aca6a9400b008013f3003034803403255c005c08000e3c4004c8720,
  0x87657d000024858e1743c0002c080025f00ad6880060803b7b000c348042080b633005438803a08002bd054a44800e0f64180064080c757000d808056080615500403c800401e8640026080009517ea80817a1fae54002801b834000e08183f50001a080940b614800f20807f1500023c800a08002ab27660080e60800a9715b5cc80420800655011db0804c0802195029a48803c6dd22000181906b0000e152f8c000a0435c000420804df90042e4801408443f500004482fa083ff530000a085345964580028022d880032,
]

theorem S0 : RSFrame.seg 52999855000000 52999855998322 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014410514500014514504504045555045154555555554545555505155155555155545555545155555555154555545555155555514555515545555555555545115555555155555545555555555155555514555555155545555545155555155555554155515555555555155555505555515555555555555555555555555554555555555545555555555555555555555555555555555555555555555555555555515555155555555555555555555155555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999854991808 0x0 D0 7625 = true := by decide +kernel

theorem F : RSFrame.finOK 52999855000000 52999856000000 52999855998322 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014410514500014514504504045555045154555555554545555505155155555155545555545155555555154555545555155555514555515545555555555545115555555155555545555555555155555514555555155545555545155555155555554155515555555555155555505555515555555555555555555555555554555555555545555555555555555555555555555555555555555555555555555555515555155555555555555555555155555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999855 * 1000000 ≤ n → n < 52999856 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999855000000 52999854991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999855 <= b) (hhi : b < 52999856) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999855 52999856 RSData.cov b hb hlo hhi
