-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065170
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:34:39.857874+00:00
-- url     : https://prove2.me/submissions/e52a28e9-0874-4875-a53c-ebfc66793fec

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065170. Every even n in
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
  0xa6e9740004080c2030023f4801e08000650800377050d3100b40801ab9000e58802c45a210001608018c100533480440802a73000644801608001f301c110800ece15a400300805f1100344c80a00801b6500165c801208001b100e97080121dc574007e13c8300006100005908c06480722371e0001806a1100098082946b000500801c03e478000e08039a1006b5c805208002ab0358c8806208001fd012544811408313b50000f483520b57280056081794b0004dc80be081889f0002108060060db0030208029f301668480c62e060000ac0800599017ef88044aa752000040856c0b000138800608026f50581ac800604a40000b00883600058086730001a1eb7dc0028188dfc00420800c5b00aa2880445393e000284c7670001a08a609300001c80b80837def0000e4801a085e44500003880280800b23030618801a080089b0053d480180c46dc000a080062f0b56b0963c,
  0x800161013718813608106af003da482de08017f50018a080360823b8d0010fc802e08000ad0a1118805a082b84900045c800e0801231160f18828e080038b012484827408007f70dbf24802a0392d000480800e71001aa080240800a1f7bdc98802a08006d9009b7c80b65f645800060e171c006c0800fd100e9a480042c34e40008080011515c9bc801e0800a85308860803a081177f000c24809c0c7cbc00ba08009f702cc40801218462c00c008659f900003c800c0802485032bd4802608000b30948b8800c0daf60001208064c900049c801207bec800780802ba502445880043a15e000c00460e0012c282d9801b202f0fc046001ebac0036080162500a068802a0800b151c281c806008000e91c389c802c171554001c0272c4002624c188001e080099b04315c8016080121d2d64208050089703f00008081fe0226c4004c0849759000264802c08016ed0015bc8012080931f0018b0801e,
  0x84ff3100011c80340800199d27b24801e0803f0b000768803060aea800e643eee4002e08005b3380a6081be0824f3d000e6c82fe080032b0144d88098c16168009c08006471d66c080040837fa30001c8801a0b907b1000004802a51419000700dee700050041710001608008695f1d5c8024023604000c01a094001a2c9b9000340800b990bbd288078080037700a0c880de0226d402d00802173129dec808c3e3f240034d89c24004208151ed000d9880260819f5b0000d4802408169b10000c4801e1711e800360801727009afc861c0800305080035b00caa500080800a21089f44800a180000508000615dab61004a100028705039c8024080549d00265c80221b5a000024239718000e01a9e4001006390c002c08005d5294bbc8010084abab00021c80260800e6b004868802201b4ec00123e1570003216b0d4000a0800cb30ed468803c08044650401a0800c080044f0060d88080,
  0x2b1c4007a8a5f6002ee0fb1ac002e08000ad08001eb132559005008021130046a8800c08005171231d08144074b7802d002d5d8007e08002090107fc80520515280042081782500063c8006213d680014cc8930000408000fb032808801821e86800060800745001f44808408025f70031ec80320800da3021d40809a0802ee70004d4810a0930f8005e31b264000e1b0160004c08001b70103c88006456ec40012024738003802ae78002e080545301a34c802a04906800b408f148900003080441cb35804a40805da300038081b050d8e000ae381c34001c081d5a9000324801e080c635009a50800c3cf1c8000608002e7010a0480182a9d5c00e650d29000128f4d0c0016390f60001e0832279000084800610000c7024f18803e04dc3c001601f4d000cc08006fb006258801e08000ad1a8884c03801ea540030,
  0x4e444002093febc0046082ca91000540811a0801c130017dc84b6080074f391f20804401ec88000408007611e6030806602f8a4002606e428006a080b91b001e84804808001bb080022300d50d000208084110011b08048080026500f70080244aa088007c035dc0008609fc74002a1ac2a0001201f2ec027c080e97b000cec801061847400960de82800c8080028d0cd5288076087c6510000248002080118d029f688082080ae8f00639c801e3709380026080135d0af98480660802beb014960845aade35c005608012fd3974c080c0080683b004940812c08000a725a1b880242ecfa0000a25df0400060a15800024085ecff000258800c08df735000060800c29bcf8001e08006c50800a1f0020f50038024a04000c080046905a64c8046084807f000198803208073030004cc807021930c003086549400420805123003bd0802008011450014508094673128002a,
  0x80201d0490ac808208004090ebfc880020800d2d02750c80120e4c50005e08000ad080014b09b64d000602dac80044080041b006080804640569c03600814f4d000234809202eab0016c11a858002a25a844001421096400300c12615000004810e080070900e540818681880c004e08013930012e8800a0800c111b815480120811e87000de0805c45e04800b40804eb30026c080b403f77800be08000a30800511020bd50048080125300192c801a080da0f000128802801d1a8000208003737aab5c8364055c5c005c08026b30022c480a208018df001780801608001671092fc805a127c20000608000e3080016f01dc7d007208002bd0ee770801e08036af00a3ec81580835f8f00004481b40b970c0012080079d08c928802628855c00360801e490b7280800602905400342cce7400300804f6d01b8dc805a04d6e801440800623005bb081042d6958000a080531d0002ac800e080358100c8f88016,
  0x632220004a08011c301bdac806a0804a570107e8815c08000831095c08312080019908003a9030bdd00060caad000a808016bd061a40800e04c55c00ee198048005a99870c003612c468003c080efad000210800e0536140018080ac6100112c801ca5bc3400442b2fa4011e08033ad01bca8800602fcc4007a01ee78001266d294003c2c13ac029e08023ad00663080080800ed10cb7808024a12f78001e08010b1007e3480280803c4302f8ec803c080139f00402c801e0862d2b0000d8800e358fdc005e08000d30635a08056ac14c400fc02f9a40216caf010030608003771167348042080b08700094080420802dc703c4c480040800e1d00107480182d645c0024080152915716480a84e5a6c004208006531b92b880420be38c004e082452f000108801e35d9e40188080696b00043481b408000bf33642c80540801e01002cf4801208009250019388026,
  0x801cb7009f50807e08244f10007b4802a08566000c026942000482b46b0000a1737240012080386f007cc8805610e50c00160800185013ec0801e06b5bc00260802f050005d8802e01b1740126486db000980801529005e6080a808000b3080015d2a761102e8080007f0a81c081480831cc90004b0800e080107314674c801c0821cfd00042c80a280c80801940801b730d5470802808006a38203e0803801c7300006080a0e500e72c8034410544000c081f9f700015c8032038440001808000ef0186b0803404fd5801bc857b50010a08405130003348028080051b05265c800c08046270008f48066095a7801a4080034700a920815ccda3880062022204005a04ce5001800801d8705a250807231a3ec00b4213e54003c080181d000a04802a0800139080015b02091900e80803c3505473881280ee588000c08007612b2fa0800a087453f00012c804e08005fb003b708048,
  0x2a25a0001208057770009ec80400800557088bb48092686d98002a08018430d2a0c800a08004a90403b0801a0beab770000048036048af00012080f66700445c805a0800eb9063718805204394400840802e57000bdc802408be58f00003c804e50adc80068020758008e24c954037e08084a90018c0809c08017ff001968821c06ab90001a2a1e1c00280810811000474800e080023935f15080ba11ac4c001e08028610d610080181fea90002e0292d4001e0800e710035e8802c80d8200006080210d0baf04800c0811ba900313480ba080a3e100bfd8802a0800fd900143c805a0816165000140805a9e50fc001e08002e3151030801c08004e1344598800e080b2810006ac805a0806e030049a880be0800239043e6c81a60803b2d004580816608018ad0466ec8062a776500040080107b094ef0816e849324025a080368f0488e081cca52928004230db24001a08002a1028ab08030,
  0x120af8002408009ad0038d0802c0916d73000038804c042780002408032e90641e8800602b05c0044080178d0434bc838a080041b004f308046080052f2c23a4801e0321a800a808008bd009af8801a3c22dc000a045ed000380801051000f40804c081523b000258802c08375d10006508240117bf002a66fa10c0022080113907c140802409da7730000188066080009d092a54800c1af22c00120800527c46ad0804e49a2ec0002080019106a810801c0271680048813918001208074ab01437c802a08004c1102390805a2d459c002c080040983f3448042080003b08001cd564a0100546066680006081061f00062c800c851fd4003c08058b500031480760584d0002a08197c9001dac807808181970012cc8042050ad8002a01af7c01c2024450035a2b29b4030233f808004c0800d010403e0801a0d96fc00182820340046080062b00dbf08008,
  0x463d64000eb8f7f8002e080011b2d4f8c85040f1764000e080139d059b48802408008710ae9108010080015109093080ae1d868c0032080010d01d0f080a20800ac10024a4801807463c0078080771b00ef8480184cbc14001010608c001a080014b352bb880125235ec006a112a70005a08055270003b482d608151510002d0803c08020ff02686880260816d5300124c809a7382e8002408001b1008e508006022a040018080e28700087c8002080024b00811080300802543002ab0800a202c8c00ec092d05500001c802267a1c00086ad1c7400120801b2f068150801e0710d4003c080021d0216ec805808026810309548056080220f00068082b8069910020a1d606c021c08056b100121c802e080193300a8a880ae080895700053480440a567c017453e8ac003c171dc4002a080501d00071080c402695800180438a800240800a61021570800c,
  0x180000b40c3308034080095f005b0880cc081928900015084160801511015c4480060800df300309880400974c910000188014080052f0054d080600800b990e0a108028c152a0011a080813b001c8c80266acde00016025494003e080116f0070e8804c0745e0001e080060714d00c800808002950184f480040803bc30019a4801a2fab68000c0886683000140808e08119a7001164804237602003ce080202700ab4c808a080253d024770800c6952e801ae08010a54bce94801e0408c0005a1bf9e401d6021e6001740831d810002988018080080503728880040d1dc00060080083f0234008002080e933000104803c08011f50012ac8082080002908003f1072d81000c064d88004e12078c0018031fd40012080143b1c40b880a204758c0132100006123e830821c0ad2c8000c080008b080017b2dc481001e1b55a400921048a00006080429101810c800608004b1080059f003f99006c08000f13cb990802e,
  0x8c564b000014809008018670009f480121923e8008e3db144003801e94c000402016c00060800e2703c70880aa080048b167a74803a23c22000240a2ca801dc080364f06a5e080a008000d360c660800c0952f8004e032a3c004e13e2d0005c0212780064080160725aa3080a8080df13000180810e81837c003e080227506ff68807c0800e7d36b7f08026080fd3100434c805202cd000008080467900ccd0801284bc8c00520ff7c801700357c8030008001f30136b880100801b310008588006763cd4002c04b394001e2f2b3800dc086a90008c08002d702981880ae08029110031ac82c80800083080017b1bc18d00180800977002cac800667f110000c080065300367880261cc76c00949acc440002063100002808129b50004b0802688e3a40010086d55500011480505680f4001021ad7c00545a70d40026,
  0xb87947000004802808001f703e9c4806e086c20000c0851d75000098800608018c7011224803c080092f14ec048066086bf3b00012881c8962e2801ae0805b490002f48066085200006e190924007008535c300006c802610e66800ae0800dab0034c4801009306c0090032db40026081ddeb0000b0804605859c0020081c8710007dc805e08006b90528d8803e0801069038e3c80ca080dbc70032b8818201baac015002ee440058080474b015e7c81200800335109f8c80b608005770c7688804e080821500026c811208020c300175880c812dd4802080804a7d0179b880360800b2d16fa7c80d4080080513978c800a08000530800371060631001e08004ff070cec800c898b6c00265955b00084080014b00fd58801e097bf4003408040db003774809c5cc66400fe09d16d700001082761b53d40010080015100bf04805008000b502777c80c0109b8c00fa08091670004508006102f6c005c,
  0x806917003e1c801e08c9daf000078807a305194003c0800ae512ab1c80fa0802135000a3880146c6020001c0422e800320844bcd000244808a080b993000790802e080666100089480240821f400c60801381184680807a94689400ae4daa70001c08037df00190880260b9f8c004802f9e4006406b16c01860811c3f0010c8809e0801a6b001e64803c01d3e400340802195000bdc827c085b391000174829a0813d8100030080b46b3328000803f2a8004c080023301cb30800c0263b8002c08000c789d880803608003ad04fe14804808489fb0001cc805404f724006c15820c002808092c500950480320ebc10003c08001f308002b304d5d900960802e1f06b08481f63a4ac000180b65b0008c080bef30044788060024f58001c273d80001aa887dc004208028c1000c68801c087b54500003080320800d79001c1c80606101cc0024080043f00b1ac806c,
  0x1a7d64003009ccd4001e0510e000340800e2f0048d880020815079001c9c806008000ad0686b4805208001fd0118b08032271544003c03f4ac0016080071fcd6ae8800608041650052bc8018080076d1035b480084c573c00065328b00022ba413400740e9e5400b4080228700be6c802a08002c500917880040358800152080055d005c5485d408e8cb100005481dc089e77f00008c8046d38330000e08000f125597480420805f330009b08004376b7800122047a4000208095270015a0804e080018504b5a4803a080038f2b8f9080180830a9100006080060814c5f000564800208291050002b0800a111dec006c08000b5100914812087974400a4045a1c00b2080d0850006188008048b0800043c1aa000080801bd9001db080160800acf0044648014080520900088c811409562c01cc041dcc0054080148d00255c81a6080ce7b000ab881b4035ca0001e,
  0x800a1f007834803a0808c9f00025880c6080074f083b14805608008f5062ea0802e4b8cdc001408000c104f39480340800925004cec802a05652000360801915000d4480680802d43003554801c8aec4c00cc080a97f00018c82e848513c027608002c500a0f8829a0801f5100a674819430dc640006080210d002410806c0806a2b0065a8801602688c00141e6434001c0c533400120312180014110440001c08011ab00cf78802037f6b800780808b9300d0e8800a988b54000e088f10d000088801e0802821004d24804caf46dc005c03e81c00600e64ac004c181374000e0b6248002e0800295005d54804a653be800a28e925c001e0800713002fa8803c1a4140076c080004f08000b30306d9406c08027af005bb080240451980090080276d0005e8806602ef2c00b413f3bc001e0800f0b016a58801ebafd740014080ba0700625c800c,
  0x371c400fc0b9d0c0566080044900a798800a080797300036c80028f059000220c648c001e09130530000308162073b0c000c325134001e0c1668005401c5f0002007c150001801f4e0000a082def300011480440331f40012080025f02daa080360e852c0022081dba30008d0802c3732580042901a84000441d744002a0be098001a01dac400304f852400241eadb400760530d0002603820c005a08009f70019f0807601cca4007a0800043080006d4b19f1061208000c708001e701fdcd005408f7a6300001c802808002810233f4800e0806863003c3880822cee5400c6080005908002cf0ae2b9000e04cf64000a0801b37000888801e08021590fcdbc80540806485002b2c8032068230001e0800c5b00142480040800b1511f004804808044c900ffe480180818c9b0000fc802cbbf19c006c01af54001608044a50063f08032,
  0x5c3f00002208032ad000fcc800e08003ad005120802e08055c901d82c800608001c1046668804e080095900915c801847c334000608015910499e0800c08001c901105880e60803d0d0150f4801612a590006008030910039f0802c0a79a800340800a8b001ad0803008002ef00b0108074080160f008078802205e644000802a92c005a08004e101888081a80800293282a50804e01c9d4005608001e715782880040800337007920808008010b1051d60804837ab1000dc07cf68019a08ab0b50000d48418080062384662481c20618f0000c0800a49a2436880060806f9d001a4c800e11a770001e081dcf3000a24801c0802a1300102c800808196b7000cf480420806ffd0091d88010080003b04e7c880440804d650031408054081dff5000098809c080d939000560804044fbe0000208018370056bc80ae080009708001bb066b01402408aafc9000038809a080002b0a58f4801a0800c6d536e30802208948730000e4801a0800b2319c9d882b6,
  0x9c843f000008801219cb340022080002f051f00c01aad1fc400040223a4000e0802bfd009aa8809c090ced1000010804e080c119001604806410f35c0014083a2fb000094801c39ce340026037d600090081370b0004c080781f52b0003a0aed44017a0801cf3017568801408984004326af45c00f6047c30025e0800e8701def4801c08002ab011e74801e037bc00012168dd40050080074f06becc8036806e9000040478c80018082a8db0000a8802601c7140004080247f09e4cc805a080083f96ed90802621298c001608025190e8d5880900801f490a74d8800e08004fd14d344800a080914f0010f880082ad61800480821dbb000088800c29b010006a8dd9d40048657f3c006e118e5000280ffcc0017c0800985033b4880581867f802f6080a5d3000224846e13e0b0002a08b882f0000a48060c1bb14001e,
  0x8010a3002eb880e408031db029e1080a20800043080055d0547cd00160802c7701fb6080561d8714000c0cc6140022074b9800567826d4001628d1c0000808002ab02ee50801208001e70800709008345001803568c02a608000b508002091b7c91031e0a090c041405264c0060030b54000c0a2c147000014806475ba84003c1c221c000c0804f8700bea480060c75f0003c096f6c7000018803e26e79c000a28ba6800300803ff101618880020644740004080026b01a55c803c08035510058448074185eac002208003fb005f58801429d35000cc03f20800045ea0d000660803e0502bcec80c60802089007608800608859c007204975800803447e8002a03fb5c000a0805f35000ea080740801d09002d38820208000b502bcbc84a68fcab8000c03fe900094357b880048080416b00f10880b40d93b00036081468d00126c800e,
  0x8089090009b480fc16d3ac001210000358a442880020800a1f5b83bc80cc0276ec015a08005ad00fac880260527a400ac042a2c028208019491abc808188080529702d6108042084f85b00008c800c0822ab700007c806a08005290d6e00800c019cf8001e081948f00029481040801a7b050a14804608000170bfbf88030080c1810053b8800c08005090394e0800208b0915000094803008122e70000dc805448be0400240347240030add88c00667df96000783b5e70002a0c395c002e0801529000a8080208a6c40012c080922f00039881120804b43003474813209c7200018289530064e022884001a08003718b8f20800408001af0165d8808408002bdcba1b080260800469011654802a080dbb90045b0804e080066500442480464cb798000e027c740028082c30b0000e4801a0800f4f215f388018080eb6f0014388016080480700d1048006366780000e080227500212c8006,
  0x39ff00038080184d0009a0800a080486d000b1c800e0803be3001210806a08044450088bc8014026b7c00244ebc5c00600800c730069dc805409e93c004e953f6800461357d401c2080044fbdc49883da080458f01f7cc800c027c2c000a082e35700016880320800d01052094800a080022306bd008020080014b18eb40804c0800aa90463f8800e4726ac0016080042500f0608038084e9002102e4fb001c20800bb90184cc807e080d5970003d080243d98e800700df9c8001e26bcec003029537400ae0805989000ab0801e02856c009010932c002c481414001608000e900fab0801a08001c101df74802208000470c355880a80b3fb8005008006f15282488256139b24008c080819d001e8c808486174c01b608000d308000e502657100ca0800b29001674803ca82f1c0050080a3e70037cc80640800043080036d0e2e0d002008001af080023901194500787162ac007c,
  0x8010850019a4802c08e3c6300001c803656bf18019c2dfab000ec0800577a57cd8801e09a4dcd0000148072794e5803fc080b0000d808008c30064f081e00800c91003f7080c00800337016e70800a033d1400240405fc007a0802e9d0247c08070034320002a82665c0006039a80001208003f108006ad003dbd00c00808c3b00b004802602ac50002e022dac008602bcb8002a080a0f10089e4809408004a90e2c74802a082474b000618804e0800757731094808c56f12c00224d172000024613b400a0080d95100356480ae080346d04f5c080420803901003c0c80900800b6f009dec80ec0833a73000094815a02fdf000fc046a880140080065b30fbc88078046328002a08001f70418f4804608007c3013e188018080058f52060880020a92a4001209415000e80806a8d0041a081860805411002ae480aa32d34001ea08007795065a480ea9cd06800e4,
  0x801da50097d4808c072a3c000489e04400720800647008a30801a0788bc001825334c005208007091412b88024063240003e6fe8cc001c026cdc002c08073bd0009948004085f2c002c0802501004dd4803c30fd240078080962f00087480108ae76c000e080e8510015b0802a3912c40028080018d016584805008000e301ceec8040080085900660c800c08024670939cc803c0803805021ad480a8224a6c07eebf88b000360806dcf01c4b481188b8804003008003b335037c800c080024109c51c806c0805e2b006414802c080026b01c9cc803a08012d1008748804e612dbc002a0805e8b000a08800c61bd50000808e0c7d00002080060809203009c9480060807e7d003c68800a18cf0c00060832e07000528808608038ff00dcfc802408033830243ec800a080016f3d554080322869dc006cb762fc0022080161901614080025518fc001846eeec0010,
  0x80115f12f21c803208000e5080025903cd2900040804087000ba080120806caf00db248008129854001e092c83b000010800a08001fd29b89c800601e8100036080068308008330031d5003c08000b508002cf088525003e081b0050009b080040a1f5800080801813002158806a080637700780c805a08f5b03000030802a08003fd02484c8090374e44005a080061101a98880e0080d9450005f880520800151a5263482600800a39024bfc820a0807d9f000af083fa4c78bc000e0f1d20002435e6b800180316580042aa49bc004204546000360813e910013ac80222d0c90002a0872f8f00006c80500b42ec00228038c8006678bcac00120918af9000048800c087a50009608005290236048054080250700174c806802a4c40040080015b029e5c800c034944000824f8b401ea534c9001101f367004909bb2f000f80800493053660803058ae4001420488640054,
  0x8003a9132990801a237a6400540801e2f0165c48004081c4770009cc8030080013702cb1480023d13d80030027f38003a081e4d900114c803e08ff980180085cb1f0001a8822c080001f14a960813806e250014c0b1178003c080033d009f2080100300c0004e0802ed3001c8c800c080038b4362b480aa366b1800ac0800cb50098a0818e0800d8b00292c801e01f7480072509a940006080b999000de8801c7cf620018c0fa7280042078384001403541c004e19570000040800cb3017e388050080028d006b18802808005f301ba38804e080079f13c734804471dc7c002e080001f091ba880c608014e708607c8026080769f0082f081f8025cc002ec08011a5088c688092199d14002208010bb01b4808002045f5c00100800bb976cadc815808027b30006ac80d0080122902e62c800608000530800305069301003e25fdb4005a08001fd080035b02c1510048723a40033a,
  0x801a2d00e3b0805e08006fb0036cc803c08035bf0005c481680800d1300207c80740802d07000c74800a0800fb5156cf082940c706803bc0800e350052d08148050a60003c0ff55800020805705028b7c804801e8440024099790f00001c80f01c5ea4002a086cd4b000028800a08035ef000474804e080a651000d38801a0971fc0088192abc000e080340104092880d81772a8002208010214437b48074bd18ac002808044ab002904802a081d6e7000738801e080694701425c803801ddec00287c25dc0074080016102b52c803a0808f59002bb0800c137f58001408041ab012290808208005cb00d4f4808a08001af0948d8c560207478013808019c70049e88030136148006a080058f007b3c80181bbd840018080575f0008048012080368b009ab081620803f79000954800608002ef0f9f6080cc0823329000138811408012b3007da080500800c310e7b80800c0801ebb001138804808003d100a0188004,
  0x3160c8001808020c50266e8801e0800d8502703c80120805cdd001098804ead55fc0068893d44002e0802fe7000780801e656ea40048286a1c002a08072c70002a08018080314306375080381daac0001c080f6670001c88030080095501bbe8805408001eb320b80801e100b0c009c080094900353480180800517005bbc801e02f5e000060800e870041dc801208025e1005010801a08018c103c434803c0815dff001e0480cc083cbcb0004848180147124000a0813c97000f48801e2493b400f804b44c01680204f400340dcdc400483f0654013ecdb7680020081c1b30000f8806a080297505e7f4805a08111710001e0802c01e8a800780e9b18012c42f640000a0523a4008a7220e800382740b8005e08207fd0001bc80a20df608001e0805bfd029e74800635f8e00002132b8c003a0800097080010d01c90900080806c9b008c988024,
  0x8008333f3c0c80360ddc400008af3c70000a2785d4003c023394005c775a3c003034fbc4000c0826a1900013c802802898c002c080357101da04806008df27900004480a608000e308001150ac44100c223a2fc02ec0c624c05ac06f6b4009e08dfa69000010801630387c0006082344300007880261cbf14002232d198000c0eebf000068c2cec000208008cb07b9a0803c080e1430044c880640cb7600014027c88001e080069d1111b48010021684000c07acc400bc08eb93f00004480060800043080008bb06f010024081b2570002088054080016f0138508018080227513756080100aaac00018080078b1c2db0801a083029f00019480544f8914003c0ea26c00b4048f8c0028115a04003808004bd0084c4816e17ccf80438aa2f58001808006f17fe66882c4080015d04edf0800c08002cf01eef8800a4cab8c0006,
  0x8003f10dbc3880b80801f0f0063a8800202653400d208074dd0006e08070037800029c0802c9f00110882940802fdd043b208028048b70003c08002cf2a3ca880cc04e6c00038080227300e150805808006df9bb6e080320300dc00040800a490015e480027e5d700060023b90008e0801ba7144bc480420801511034bf080140b0f82f00000880240800199a694e08006059524003401f9bc00600800d030441b4801e104a300032080109300e41c805402b85c007e66a348008866b98800b0055618005e0c19a4000e0216e000a03a04a000180808893000390804e080009702268c800c08011c500471c806c3b568c003609cd6803bc0817b9300014081e028bb8002522c264c019e080904f0001a0802e0a6f740018082fc9900042c803e080094d17f5e880820800f250477fc80021521700034080cbff0001f88018b02d580066,
  0x7e41f400aa01ca20000a08006530c8f64804e01bed0001a84df04029a01fd3800780248d800040801bc50070508054080144537a9e880c0080017b39ba4881ac069850002a08001f726a58480040dd40c001ec5ad080078081f8b90000a88006080018501d7cc803008008f901781480740254d400100800101daa00c802a616a40021c080563f0053b88048080416500b868806e4f1e94008a080156700222880a0080136d04ec48805c23ec10007e0bc674012c08016f91c2e7484f6080058f3338d08062081352f000a048016080b2690032a0800c08133390023e880560804ac300b42c8034080003b0800065689afd001802c004002c080e56d0035ec8004080bfcf00243c8098082f4a700007c803c7a3c9c005408015250b312c807808009eb00b6fc804c0800ddb04542c804e09f39000ec690c3800acb3b5000248080dde70029b08022080beb500126c8014552af40006,
  0x8001a302c8088018a7f0b800500d2cc8000a059bec0012080023b01dd00804208d6b400500808fc9002b54804809928c003c08031db002e5480282cc9640278141934000c2c66b4008235c298000e39a90c004c529adc009e0803c1f0087b881cc069930006e7562cc0286080d1bd0005e882724fbeb4001e080044f005e2880100800a930902b8806c04dc70000e080033bafab1c801c04e1ec004e0800151015600802a95b17c003208535c70000c880403e2098002408004c10b478080140802b3f072f88803c0f2da0001e1a147c00460800115080051701e16900c608008bf0cb01c82120800f53006118800c080035900b27080460800af36183fc8020080103907b68c80ac90f174002608000491a34a0807608006831856dc800c078fcc000808022850012d480b4080b659004394804e01e92801c80800d1f0042c880b4081dd590001d0802e,
  0x71fa0005608c1b37000034800404500c00323b009800040800101046e00c0c809690cf000010801c4c9398003208000ef04b5b480520617d0004e081d177000474805c0800b892ba9d4800c225dc400040805171032b74805a659aa801460800aa9c202fc806a35e878001808026c3000738807408010af07af308028151440000208001e701af8c805a01cc580034080008901c4a08030080100315c9c080840806c650022f8801e08059f300737480240805c89008ebc80840b36ac00243d32fc0248080051592090c806a08492b50001808032080a37b0003948054685414017208011d700207080260804b3b000c94801c08004c7004f1480fc080125f17279480360800a7581487881046369a0006c0ac8980024137c80016008000b5170ac081160802c3505023c809a0800295080044f00d0e101a608028490a0eac81000800c610099fc8066080024b08002e3010969006e0f1c04007608000c10ccd80803c,
  0x537c6c003e08037a304fdd880fa0804613000dec80140800623004a548012083e6a5000118804608003a900bff48012080006d074e08800208016d90ba914805a2dd840008208001a301262480020a998c100000880460819945000a5c802608002a500bc20801808e727100001081447a6a38002e08674ab00011480b01dc1bc009a2523d801f80ede88039808894890000e880600817aeb000bf880600879b410000c88028352758008404ee40007e26931c01c808020ff0371ac803808000f107bb24801e0802fa50269a88028cba7c8000e284c240018a4bb74005a0800407014fd880101563480024360c9000680802239000800804e0801da500377c80120814ad9001540801e0800eb74522ac80960a769801ea1762a4001e0815af3001428812660a4c404a008016ed00194c82b20672e8003408068630042908020164a50000c5db738003c080259700bba08040,
  0x347118012e04c25c00a008316c000812c78400060295c000640229f8000802c698001c0836e1d0000f0808c0a17980046080002f09a344810e0f69f00066080065b00e8a4832c08005770a6064840c08004a3013ca480120800239029490805608005810149a4803640e2a8005403dab0003408007bb0359b8801409dfc000280802cef001290802c4af9f8000a0529bc0054080416b00c7a4807e0801115206760802c08122d5000cb88006254494001007f4340086082ef0f000110808808000a70c4d408018192750000293fddc00f0080247d07234480169bb38000480aa850046e0800edb000edc81be080e4cd0003688004d481d002de08008e104909480120f50f000482c5ea00024482798005208cba4004802c2d40006080002508f47880204b7e68004608059b3000dd480660c6600004e,
  0x4fad000b0400510001e0801a11013aec8234080010f00e7648004021c9c003c07e7740002b0961800300b1cf8001609b9c400b60522d001660dbaec01b2270ca00040040260000e81a0b40052080de5b005220830208005cb0043dc803a08014a11e6e58801e08132650004d480600810b95004bcc802c08035bf01ea04802a08009f504a000803c0816d8d0021c880222b8c9c002a080006104a79080660277d4002408003a101905c80780801fb508289c811008011830bb59480e80800fad04497c801a080982f0007b8804008a9f0d0000188074080020b00cbe081a808098a7002190802604720c002a080023b6514d0800a08005e7010c8c81a008070ed00228480ae080e68d003ec0834e08219a10001c4811e081a1d10006d8807e080020909af74801e0805e75000e10803008381b50002108054080013d247b48800809348bb0000288012084040f00023c802a08011ef021ca0801cceffe80078,
  0x8003df03d0808068288b90000a0801c550133ec80020298e80030a32e4800ac080b4e30012608014080092500285881ae082062700051c80aa08026cb0008d8809608057e5014024801008004c10a9ca4806608069df0026d08042115c1400aa08fac802ac0800655275440810c080143301c36881e2080005308f6b4806a080094300327080180ecbe000560818f610010e4800c1c0ad4008461cbac00340971d7f00000c8018085ef7f00006c8002080003b72d28880d0168d68000c080030503c3c0806202516c016c26ab9400e4037794011c03ea2c000a100002b356af08060080004f05d750800e080820900f91480460800b2d2654888014657f8000180800bf5153410808e04068c012207b6b001a22fde64006608002cf09cae081920214ec00320800c25098398807804ebf8000c0650b00018034a20000c080668b0003e8804e32393c002e,
  0x985b80082084ccb500015c84ec05b74c0300080091d010194800e043e50004608195830000fc80120801bbf0d16408002080032b09b684802e080004f03dfe080020b60d40052080729b0002b880f6044c640008a2eaec006608050b7000d7080340b49480048080753b007038801a4ffe34005a01adb00046086f7c100003c80500800e4b2ad21c802208001d30ce0a0800809f710003c3c9bf800241195f0000c023ca80012090d42b00001c81000800727004df480a8424b6c0048080166f00cec4809e0800df3127c1885ee0804369000adc81b01533f40006100990003408000df08007cd0136c9000c0625b0001208820c00480267fc015e0821c0006638a0ec005a080092f768c40800a080688701268480060800a757cede0804e081008d000dec80360805b250175c8806c080009da4ed40806c02f178000c1800005d9fb90809004b5100018,
  0x800e9b06764c800a1e519000ae081fdd1000204802607b358009c08d72510000708046026154009608014b1002b688024080195b0024f080300811fd1001290804208707e3000084804a0856e801200803419074978801c0a16a000aa9c616c009a0391f8000c080002b08000e318c001002408020270142088078b48fe8011c046db003b208026d50369fc8050051cac00b20800257080035502cdd9000208002e303afac807c5aad04003808006850037dc80be0800043041640800c0802fcf08aee88056d35a0c028e0800427cc8fe0800a05ccf400143654bc0012080170f0c760080d0080139f001320801a271aec00100c0bac001802e494001accb3480022080008b08005d5032cf50096080263f0b887880066661ec000e3336d0000a3b53a4003216eda800040801ab9024ab0801e01fe84002a0ab900002c33ff8800e2741594003e,
  0x8015251843dc800a212ad8004205fc7c00540c37ec006e08001991189308010493050007208010c10081b4802408cf9d900008483d85546c40032082234f0000b083cc0808d010107d88036128d6400340800047a8080480322b048000b2080011b08003b9023365001e08728b1000120800e081a7fd000c14804e08444d70000c8804e32301400240800eb91f6f4c806a080032b44b6508102022284000208006d30cbea8802208009f5af3e848030027da4001e08003e562f7d8815c053f700086028a0c00040a45d4003c08001e70adb8c801e050a180024028a40004a02c4a4004608128a50007e080740ee02800c493a8f0006c08003d7005358800c08000a7031ec080200800137026300801e080078d156eec807822c53400be08142610001c8813408f800500005082dc086c8ff00005880fc08019a916cdc081c8080055d0c6890804e0b9344002203aad00026,
  0x279c18001808693d70000d88132080061f210564800e0800ed1288a58803c08006bb005b008072ae0274000a2ab748001e0800509416e74805028c52c001c5076fc0018080085100857480080801bd10128bc80ee027948001e08002e345ccfc802c0ccc740072087157b00002081b008b600007808674c500019080360918e610000348030103f3c00c40811b13000204800e0800e3b0161e088fa085d2c002a046fa800340800d5500f030801a049174001c03978c0002221c80004608030230136148026080036d13e84880184c5148003c0800265021e00800a080b62900054c800808004cd6d33b48036027af0001e2ca8a4001c0808af100246c801e03dec0004e087a20f0000b48014080fc65005b7c80820802221000ac88032058f84009a09ea6000260800a1f2ccdf48088080239500b9ac8086050918001c08010390b2d408026295cf40054,
  0x8002953053f880c608001cf007bd48130080008b04359c80aa5415e800cc0803865008c90825e0800515011924818601c2680010080011908003c70160f9003610000e307d91c8038080161b00132480340801b9d00411c80383342ac004c6b80ec00120804643006d088024023850002a080100f0c73bc808a093768300001880060805f35000c9c80560a9970008a05ecdc00e808029d70009248062080102504203880be2ef7dc007804874400d808000ef1bbbd480620ff8c801920800095080013d01c38503a6080122b041d1880ccc721e00026080739300e95c8012194bd0003608012b917caf4801c0258b4005c4ca92c008202db700098098320002e0800827066c24802a02583000920803bff00d63c80060801159003bc0800a08004c70038648024080289f0577ec8032080085308c00081620cd004013e080b6830001c0857404d98800420800d791dd6cc80180829ef10001bc807e,
  0x80005308001bb0ad545001a080bed9008060804c05134800c20809deb00755c800a0801993003c30803e7ea0f40048081b983000b9c803a08001857e243082760800ed500c06c80202724ac00dc09baf2700000c81d62be22000fa0316d4039e08044d7003bf080462eccd400140803d7901af248042089cf8004608002090e4c6c805608010f3022100802872bcd0000e9a4d74000a0800359006780801a08005cf0eb334803c5895440004080049d01b38480380800223015ff4813011331c01e0b0916c006c08021d703a6d480305a2bd40012262c20021e08eba39000064801205f48000d6080595d028bfc80440818d090001f4813627f06001b208010bb0fdf9c80ae5e3160001606d68c00182533bc007408009490020448058080017b03b28c808c08467b10002a4800c17a944000a0832e55000168802a06c24c00486f1a340018081782100228c8086,
  0x80052f0752ec802a0800acf0099f8801e02ed8c000633edd000245499c8001c03639000020b89a3b00000480b40825fcf0007c4800608a6d0900002880de08efdc0076080008903f75081880856a350001608322080023b21bf3481da19e7f8019a080b443009dfc807808015d7009f348006baf208002808016db02e398804409ac6b1000020801008126ef0039c0801e019c2c006615e4d8006c080335f007e6081741ee178000eba358c00120802da1006b68802a0a7a34001808012470014ec8022080059510a910803206dba4001273f9d8001208092d70043dc805208ade0011c116f68000a08001af009a1480b40800043080004f15cfb5011608099af0005c0829e08081b3000b1c82e20800a7ba1d9c0800e080552b000ae4800a087c0ff000030802c0800b150032088006082c83d00091c800608000f10e61e0801e080015b0dbc7c803408006d3027edc8044145fdc003a08000c1111a808036,
  0x80026b158c1080feba7bac003609f1a9d00000881a208052db0024cc82a808024bb005014809a0801b6b015f00801808008c3004590803e115c9c000a08031b10639c081386e55300006041fac00020800025080002b84db4100120b9b34002453277400041224e4001e063cf000240802113004608801a028a8c0130081ec3b0016d480d8080a6bb0006cc8008080235306eb848060080416b02a494800608026c3000a288012080008b08004a30415f5000a01b09000380800805011b00802408003f100417880ee01bd2c0222080c037004bd88258080036d09ae18800e080229100b56c802808022bd01e15c806e118c60000c0c668800c60800a6162048c80360a8b30003008000a7042ef0803a6498fc003e535340023808007f7123a5080fc080015d0800359014989014a0a887c0008080036d90be3480043b63dc000608026b30019e08048080046309a830800808012310015808022080a3a50001748008,
  0x8005c90177bc8018080bf330023fc800c0800cf112b3ec8028075714004e0807e610004f880081b0e68004808001d3033488803c0800fef008aa080420800a6f152f248070080157d2a752480120809a570044888042080008b033bdc803c080f2bd0007d480261041100100c3f030002c08016690148b880b20800a9700cc9c80fe0815ad5000238809c0800167080016f042d6105589aaa50004824d6a000521545cc007a01a038004606be740054080047f00ba3c80240800481004104800e02813000220554dc009c080150504b9cc800c0800b03011634808016911400d21fee08000408003f50039908032138844000680d980001008018eb03ca2080069b5974002a1000d1f00b7008074080394d0123088010032e98001e080037700e25c8006080d9eb0075308072080663100303c806004acf40030d503fc00ae102ab000141be28802925e2dec00ea,
  0x7850a4004c0af20c003826a2140064033b940026080dfb5000e0080186604d00016080008903e93480140800283685034802418b53c0040a5d6a400c80e89fc019e1a6438013601a904000e0802683003be0809408a427b000078803e086980f000044801001a064000e09958000a8111d900096054844006c0800b99045a6480ca3f919800020804b310024dc8232080187100759082660845b390001dc803c02b4840010082dc0100027c80421c2708001e0402cc00cc08001c1009c3c80140804601000ea480100801d390ba32480200453ac00344ca94c004a02a970008467bcb8002a080a45900370c804e15c3b8009a09fce4017a080193100f3f0865a08018b304bad480487776e40026464bc0006a08001cd0c0324801a080205100c2d8801274cdd40018085f9cb000044801e08029c3005458807e,
  0x49578001e0628bc0006080006d85908080320330a40016d8f7b000420cdd7c004a080025709e01880101ed488014a08039af0023ac800e3c27080024080056500304080340815d570003488048087ae87000138809c08001af1240b0811a08137fb000c6c81e808015c50026a483c608008c301b10080400800eb911a180800e28a93c002a08002cf0099d0801208031c701b884808a0802359128e288036069614002e080268f0011d08048080044303468080800802cb3005c80802208018a7001b8480aa087bb3b000038800608006d3008d2c80be057c60000203ab5c01ce08001390306408028080003b08001514b2d31000e8d3764000a30f6c0001e07e7140054080163d004134803008000c7080017f03d4dd011a0282d80012080de83004e8480180c282c010868148c019e08001f30082f8815c26ba10012c6f1e18024cd7958000025c54a4002a07ab880006,
  0xbf36cc00180800a971037fc80300809151002404801608002a106b2c880620809d2d002d64800a6f4aa004c8599eb00470472250000a080151f06af2c800e08010a500364080300800833a4ab20800608006bb004c6c800c080127d00170c8058080013d05439c80060806b95004e00801808155b1000b1080320605240004080d811000444800c09d3b4900000c802c0aaf24007c828b94002408000b3215cf480320879b59000070805408006cd08006f7002109002a097413700001c80223d1370004a080788b00a8f4800a085a0d90000488020080033d07dfd8809c284510001c080721700055881b208042850076c4838408035d500082c84e00800d4f29d48480303c63f40006120a6000a6080433700083480360c23e80086371d2c0004cd122c004e0813447001428801e05df84001808009ad17cb44804e21fe700038080051b76684080dc080050b004368801a0803e0903d804802208001371fda308024,
  0x1f572000200800b9b01192080168167d4001e080871700d068804e0800e5d7512e4810407ce8c00a034233c064a16c6c0000a50349c002446ed74004808000fb01235481ee7f4a080040080035b0800593004789003808cd6d3000038805e02ab940066065b80000c79a238001208001eb010af480260806d25005ff8802a23b9b4003aad3c100048080040f0d6ce080f2080177b009f64801c0379740026080c77500060880369679c4000a08032290033a8803e18b044006a73219800aa0800d130202c482ca36ec800474080928700072881c8080500300921880940800b8d0019e0800cbea5c80008080259f00c758803c08015bb02b3c08018080035f00b71080282d6e40002a078774003208006531b23d8806a08003d70076d4802a0800c0b002160801206ffcc00126643f800060806d7f000cb480861809800040031e000146,
  0x80a9d9000a50801830f24000ce02c68c02f80addcc016a071060000a08161a500024c807a08909af00006880101ca868012c08133330001e0805c08f108017a0800035062b24812c0817deb00049c8036080efc30015d080e49824c800a03812b80002ac8584000a08001f7080033b00a8910078075060002609d329900001c800a130080000251894400040802ec30083dc8038082ef5b0000a4800a08054e9000ab08062ab97cc001e0804c9902d170801045e5b000180cf06000800802ba3090a608766095efad00000c80180cbb440042215ee0001e0801fb500176480442375fc001c0800985965514802c04ac0c0010080004308002330484a5007a0800607588508810224f70c00340800751020d84800c03f50400b0359b84001608008bd01eb2880080800097080017f0ff20900360800c41502e5c8072244a4800220800d4f17e85480062499a8000c,
  0x80cf070005a081260800e710076a4801e080156b031f98807832abe8008608055e7006d7c80ba08063c1000638817208000890345fc80180800287049374800c08009894a4c3c80c208025cd002a9880640827e510005d080420802fa50004ec81100801979002614800a23bae8003c097740005a0800d3d0be34481a424b12400020835abf0001c0804203c3d4000403411c00900800ef920634c80380cab44002214562000020415dc002a0800b290b6e88800661da5c01149962d400c40801b7f00083481d0053d14007298a1d8035808314bf00004880140800b0305c2308030080048100437080881f3680002c08297a10009c8807e135bd400240833cc70007248004834f6c0068650e54001608000e906ace0803619067400ba08007b50e9d00801a02383400580807b5f00051c80060cc4b0001e0808f2300513c801e0800c254ddee880e61a9464002e,
  0x545f0049208003df2b9d74824c080a03f002f6c806c6571f40004080015b3e463c802404c0d40024080551b0062948060167ed4001e60556800da0807fed0096448054398c8401d416e9dc006408000a30aa514801e1000065127aa08026624304001608000f1080011b069169000c0800335017cd08008080001f1d8a8080700800eb70adfa08006285204007e0806f4d016b18800602dc6c0002080059f0036b88028080021d08bcf88084111c30002c1bf458000c0800f530b19408028080092539db9080c8080010d0b3ba080ca4a3d840296080062300436082f4080186700d778800a080247900d674807208005930816c0805a2c3a8400680217f4013008069a30077ac805008096cb001b8c80601772d40018033314001005037c003c080061f08b8cc802425644c009608008a50048c08030080017b01f3e080b002a40000664d4f0401b610bd180034,
  0x80944b000d948036023420000c08000fb080098500e499002a08005c90f2494802e080035504e918808408005950d6a10805c0800bb706a5f880dc08008e90031e080260800b0300193c801e08082cf000cf8834c0801763002ac083a8080021d23c2b0800c0665e8008408016f92c71b080ea534c8400500800c5f0022348070080060700d32c80320800f4d012778804808cb5800240802a13020ec0800c1d6fc80066081dfc30007b480a6023310004a562634002a140df80010080016f047dd88018080f7e7000138804a10e8a4004c0fdd1c0044080010108001af01e695006a0800a1f0062d08048080013902364080140809ab7001658802ac105740030021a0c00a8089eac009a0824c2b0000608278024170003c45045800224d2a04003c113ff4004a08181010000f8803401aac0000e080769f00668c800606fef800402de928005c1063a0003c0232a8000c,
  0x36730001049ee1000140802f57015308808a0801169119f0c80be080206305c088802608000c1028fb4804608030d1040ce0803c0800e2f406b1880260bd9f40054022564003432757c001e080015d014df080860da2540420080797300799c842a0804109002df0803008017b30135308036290f34000ca2648c00120818a430016c880ba0398c4004808053fb021d2c800c24744c00140232dc002e01a5c8010a0864a21000034807e0802fdb0005c8803612349c003008055390051ac8006d657600018529cf000280800097285660802626b5c40040081d51b000f6c80600817b39001a04804e08058bd0008588038080026b13d0c88058c5f9e8049e080072701a7b481320800a395666e8826608ac0c900005c80720b339800dca42cb0002a0cafbc000e3a6660002e080122b4387448098080032b0c15ec807041bac40008070244000c,
  0x8003470161d4808a0213f8000c2bab10002a080a6cd0016c48064029a24054206b29000f00813d8d0001d0820a080013301f93c8054080cd9f00383c800a0b064000502963e000d603f294000c08006d907c2cc803c0712140098aba3dc0010080197900e994801e0dad78003e08058c10059748046393a5000629eb354002a0800125080016f019119003c0802bbd015a4081602c4d80002607ca74009008002ab01cae4800a080046918c600805a081801100015c803cbe560c003203fdf000b808059b1000300800601fb3c003802c3bc00220800b510018c08008031630004e095ca4000a0808837000780882a0808c7b0054ec80a0080083f0283d4803e0804549013af0804e05891c00160757f800080842dff00011880220ab476100000c8026080026900f5f8802410924000460811ff9003b0480064839a8001e080296f059ab4800e,
  0x8005fbad850080b008b361700002081440d8db8000c0802e25013f00802e17a78c002c1a34dc002806a164007202b1280018040ab80006238ac4002a0801ae30bcfe880540878a0000608006df0241bc80d20800061026070805a03d28400800800a4901f3ac802208cdb23000018806608039b302f30480187f77240042080017f896dd880060800af335523c80120801f7b005718800c052710000e07aee400883c003c003008019b10030cc807208001197c4400802a0803b5900b21481440801e4d149ae480ec63640c011408176cb0003d48046698d1800d40260500160080cbd700027082ca8c5b3c0086233dd00012080446f000ab4803c08002d71362bc8096d8f518001612fdec003833814c002e4e6d5000440ad3b2100000880240800071615e00805e080db7300234c800c0c32c400061ac8e0002a8d46740008,
  0x80110b006f008048080006d063150800e0897c8100003480402a0ad4004a081ef8b0004c0800c08007370079e8806a08430e5000294800834f264001008024670596ac80863c275801f0080085f03934881be1d6e24001e072880009ac7d5ec00320800e71001bc880105656f8001e473754008636d480001e08021130e1e84801c895a34009856e51c002e357780008a080483103f39c8192080034740ea98823008009e302cdf88072150d34010c080098f10ccbc800c08089b9013fbc801219e69000800800f59002cb0801c0802c870174d88018080544100088880140808d790024a0802401f0580088080006d21c0a8800e2c4d3c004c08001b7027954800e080161b004318817408f07ab00005082c408123800460acfa4001e084488d0000c0806807e1100030131ff000a208b38270000bc81860932a690000408058387930001e08007cf003da4802a,
  0x1621e400c60825dbd0007a880041615b0001e363f0c00d803168c00fc0800de500252c80448196ec001202d8e0000c08007e109a9e880f008000291a61e8805808003b31327f8802c0a65a000240813649000658805208016cf06b4cc80360837ddd0001c880260815d7300089c801208092b9003d1880a05b006800da08015f70021f4829aa80350013608006cd00417c8012086bbe700006080560802e6f06983c80d236401000f02fa6d0020808009ef98baa080b4ace228003c0802c81001140806e414b6c0004087426700006c803260a628007008008bd2c0b08801e0800e2f01f41c80420810327000258800e080135d025e14801e080047f88c600800408032c90121f8801409a42630000108040080127307a010804408005db002968805e380304003c08d421b000024815e08019990d97f8806408012371c4b50827e080248500acac80ac12729c0284570994018a01c8600150,
  0x8062dd00029480729b39b8003603a7c400064119c0004a0801475047d5c80400800ec3006bf48056807e8000160800e4b03492c800804990400460809ea1003a388036083484001e0e6d30015ebd2ce400b223ea1001101c8dd000fc053dc8040214a10400d2034670003a08000710b301c80840255e4000e02aa180022080077300cc54805c08051f502fa94806408004ff41df84801847907c001e081f90d0002b8803608085e1000bc4801a60bc080010080ac63000168801e321edc006e11fb700004080826f0003a8804a080047f1354c480162849e8005c0813aad001cf0806a06f3cc003c08002b301ac04801e08001e701882880061c8c3c0030080946300071480a208009ad044b98802c01ac8001ea080078d0067148014872b94006a084877300009081ac083350b0005088226394bcc00c60800dab36a380803e,
  0x64a04001a7d6d58016008000a308000c7160e1900c20821adb0004848004080052701bbf482900abba4003a08043cf0059e8803c150600002408042b50012d880c828a5e8025e08074890009048060083879500024480760801021001bc0802a0800293080052901296d0014080177b000b2c8046080007f0c84d8803c321540005411836800060800139010464807208cce800380746a8000c0802ea300182080c408073570025c880f608001850b8cec806801ae2400900804465002324804e08000a30365608520080152903906080140a9c78019818d828001e0800eb900265c803608002390c32e0801c490d2800060805a0d012dbc803c08d30c001e034d580038080080f06983880720812f1700354480a0080ce51004cbc80840815c310000b4804e25821000660800ceb0146f480620800de53122e0804202fbe400180802e03000b3c8052287d78006c080184d00855080182771400012,
  0x8025b1093590801e08005d10eb54c8018b66d1c004208000c708000df01f7e100be08000fb08a81c8024080078b008cc4805a280518002408003351a4d208018080085d011d9080061fa5a4004a080112d020a50804c080045d009ee8802a0a1bd4011a080723b0003f08062080038f0175f4800601ade00006080ece7000b5c809c080ace70002bc81380807c81004bf4838e08042610189908042c8226c003e0803121016f30802a0273dc0024a4f0fc0088082227300035480245e527c004e08002c50141c0813a08002f90b39cc80420806d3f01113880600800dc900366880041ffc80000c755e680026be83d400960816a770001d082fe353e4400240800551030f0c803e15e330002808002332c53e08042080058100edb4801829060400b008249f1000b0c800403c05400441000013080006da8f3f500580802807002004803e080348b002d50800408ed88006e0806085001a5c8022081a57f00058880ae,
  0x2d84c00ea0800097080033b026eb101b8358ee0004e08020fb0007e4802206a4400050080ec4d000b60808a03c874005808003a103260480260800f310c8e90802808000bf014f40800208007b506ea14852208003b90d72d8801208013270b00bc802e721608000208010f30631dc800c0807b770003948028080c911000e9480660801f490861c0808a070d7c00020ab1c0b000008800480b6e0014a080010d045a8c801808107e70043ec8006080065501e09080920811cff003e14801005b91400622a8a080204d030c000820802d07003024803c1eab8400300800ffb24542480082800005a98a1c80160832abf0000a8801e08000f102b95c80446f65e4002808005a707da3c802ab7384000441077c8001608005ad002d8480a20800e590060a8801e082b2f70002f4808a08000e503aab8800608149b700239480480807d77001fa480e00804c3301aa5c83b214575800f80842787000088818a05304c0092,
  0x91966f00001080100800b57018ab0802a0805d4f0004d480240800aed03b33480783ff60c001a0824f850001d08060080013d00bd1081620802225003e5c80040332dc005a08001010550b080b01d2fd0040208010f1001e14830017765c002ebf35500044087b2890000388052037e6c004e1e4cf8005a084998700042c802a08001cf03d3e08036080083306b0ac801808081050007ec803c08013c314285480620803457002b48805408046f9006620804c0552a800962e0c5c000c119c9400480825ca300018c80720808a85003db08002152c8c002828c40400e009b7a0300001c8090507acc0034080005308000a303dd4d01ca0800edb2631a08088c02bb0009608172390006b48128297f34017236d170000e022e7c004c55bb1c00c64f39500038088a71b000080801c0bebd800d2080555b003294800608007f78d80b8800e0805c6f002f8c8010080bc7700642c803c,
  0x2d6780020080251902942880dc11616000a808003c701bf90804804ce0000f01c4ee0006222ee3c000c08242e700017c801208012970458608018080d5df00779080a20800ae71db7a480ee35de10043808022f7006de08228797af0001a080160f01115c801e08005a70bca20801e0c0d64002a0800e59005ad0800a080ac4f006aec8066084c40b000030811408002e3016ff88008082cbcf000248802208009070107f480320801c99000bf0804808c9ceb000040801c0806c9100547880c8080022d080030504a159002408000c50129508064079698003e09e873b000014800a105798001408010a502cbf0802a08003371f078c8012080d495003bd8804e0566cc000c080002f88dd44809002383c018425b06c01d6080267b02359080ca08018d71c9944835001ac14000a08030cb0042a8801208136fd00119480087b81340024086853f00018480301ebd7c00880804855001d348002080835d0145288054,
  0x80003b080004906f5d10018022c2000204c7ea0008207ec2400060801ead0008708012080282100462c80240802ba5002154803008067bd001c2c802408041cb0073a482c6080031d0a05108018080269f0212808024084c9800be08056ad00060c808c01c04c00520800f5b004b00836e0b8e52f0000048024080020b0359d481fc08006d90e91b4801a0806f17000c70800408002ab019d288138088325d000138801208128e1000a2c800c0805639001104805a28a9e800080804f2502f3d8801205a2bc000c080553d0044cc80d01bd44c0054081a8a500027c80721e633000d4169838001e080189b00175c807808001f301d68c8040083a661000114814041e03c0466080006b080008b09a65100500267500058081088b000c60802c0805a11002f1880a89db868006408008831ff770803601e06c00127a87a000080e4250000a478efc00c808e97c006455d3f400c208073810012e08004,
  0x8098150088148008080375d000adc80ac080586f03036c8006a87bf0001a080077904ce7c801c0804c73030f24800c0fba9c001a08021f1014078801e64a974001c080047f00a05c807e08045130418f8801a2be38c001254f5500016083f4930000b4805a0800bb9022fb0821208054eb0012d482820800c77007a4880102e91e8004808004cf0460c8808c08002f9011a8080164516d4001208000c503a89080e4080b33f0005b880420a9233f00000c807e08012b92d6e28803c8d7c50008c08005bf01781880040ba7b0024e08029ab001e4480400258e4008c0802bbd00aafc800608006df039b50801c0804d9b00040880120893ce300003c80180805a01000da4803008000710d2f9c801e02ffb8000c03b850000e2f66b4000ac59fa0002a080a5110001a4809e127df0001e0804cf1006fec8016080080503adb8800c088b24700009080020801bbf00437c8022080015d0113588032080079d288ea4800a,
  0x8003375dfac8800608005ad0031ec800808204a7000134800608051d3001ee0804608008ef0877a4803608101ed001db881c243afdc005001da3400d6080acf7003d988084080023baa5ef081e80800419006bc0803008115d90024e0801e080900d007724808e080011b022b18809e642f4400a0080d5c1004a4c82a006c7d40002080c8db000aa8803a4ae19400440800679025c9c804608000fb08001bb022ec1002a08008ad05226c801a998f98006a080446f04faf4803801dccc00840e105c008e051c300008080247f0405408070511020002c11bfa8008288c46400ec80855c00c608002e713a0e081725eacac01dc049724005a0802485066550800c0800c8302c5d88018080d829000518800606dccc005e080032961c4408068080748d001930802a2edf2400760803d7900579082848344b80084080055100a42080402d5220009264c6040010080e4d3000384800c,
  0x8000b501d01080200839c9d0000d080460800e8702b98c808a08000670e3c10801405fde8000a08000bf592dc4820c080310305ead4816c3b9f7c003ea37ca8005e0811c230000fc82d00800ce3002a0c807e477cf0002001ac9000a008016eb0054308012080163d10ef3c80686b7e7400a8080102505b8d480de653210001c080668b009ac88006080006b0de99c804201dce80008082a80b000178807608eff1100003c800c08082f1003a4480500800d03036cd4808a0844abf0000a08030075e0000165576ac0008080281f00106c801e0802f7d00081880600415b80136582abc02de081e71b000b2080fc0800347027a8882281287b8003008006cd00a5c880160818eab00071480200800871012274800a2c950800540330f000140800257094178804c649170003c0802f510011b88036081a47900057c80a217059800540800bdd0066c080920809a1b00c9a4815c04d494002e,
  0x16971800340203a0020c08172bb001fe88004081a66b000840801a0800de700e26c8006269a8000160460d40038080283f00115c80ae1bddf8009608179b900010c83520801af3035e9880126d716c00120800ef900f150801408003d701a9a88004080007f080009d0216c1003c0808fd50003d8808408002abda4b408018c0e3d0017c08008f911cf68809a080051100bdfc8044059b3c005a08033cb06fb08803a094fbc03362a2268004818bcb8001e0808ebd0005ac801a0ac8d8300000880240e1e0000220805f9500b24480ce02a9a0001e08c50c008833e244012e294cb8005208071690089dc8006080872f000f7880260803e5700ab94803609aad99000010804208000c503982c8390a840e4006604ebe0005a1f9f54002e0b98b0000cb88eb8001808037a3003738801e097a1eb00000c80fe2d6fd000a01b0b10003e1756240082,
  0x36ccc03f67af1a805100d8018000822b30800049fc51000241368d800020800d795e75f480040821d5b000114801208006490200888074019990001808070f90077008084083b2800363cd89400063dbe80000608002c500c29c808a080246b01006080a6afcc14009ea4a008001c08010f102efe0800e01f91c00120800df30a3d20817808a824d000090810a02d32c002832e4c4007e08098fb00735080440afa4800ba1e6ed402f43f675401ce10000e5038bf08010043a700014080332f091fa8804808001d3037078803a01c6a4003c0891f2b00008480060333c0006008001b7170700802c080cd810007b8819e7c8ac4001608b740002a0882cc70000fc800c080699700c3fc80309ef934000608000e5122bc8804a083a2650000c48052081ba010010b080121b7d7c011608000b5080013d02aee1013001c080011c,
  0x800e950017d0800208017f3010b34801e08a6ab10000d08078080026502f420809c08034130005c882ca08003f100d0f48064080cae5006d44802c043b8c004246507000120835a3b00025c801cb4e3940026080908b0009e8800c4f1f5000184c9f400022080916100dd64805608001b1045190802808006fb007c8080d802c5b0002a0801acf199b84806208000b5447f2880280851cf1000078800c0c27f000d40800a130c69b880d008002d700a4b8807e635c94020a080bd4f0007f88668082ac80040245508002c027fd0002e0800bf5002fc480080800dab06e48c8030b29fe40052666ea00006080c18d000d8c802414efbc0008084c507000094804e0802f810a41a0805801cdd0002c08001251deca8800603cbfc007e083040f0005908030430f90002408480430000b880360fa2d4001c0805e73006a2c800c080048117283c801a0e934800460802a9d00311480fc,
  0xcb512b0000048036080124100ea288004080283f0be0e080600c0660000608066470008c480060a660800120801a690090fc803cc80d5400060801d210016e081e808000a728c2d080a608037d5001bfc803218e8600060080082701046080600800fb306c3e08054632618005e08006530bb26c821826a8ec011805865c00240801d5300326480bc0307c4008e08004690e31c0806284f53c005467f1a4009404a5ec000c0800fad0153548026080ac9d00af288070080156b000d68803208080bd00200c81aa3c2fb000a00800d4f0036f0802a318fe40140022844004008006f76e00f4819e02f820029a0807385005d6c804a08012c10013b88042080137b00770c8094082ace500005481a65e492000101e4380012608907c004204be10002003c770000a08000bf203814802020caf400b4970e94000a263e20009e080338308a074800a,
  0x80431f000d7c81a208017c90013c880120802e2d06c1ec80140800a130e07a4800421102c001217e0e0008a0641f40018080138104368c80120801085088398801a08025190020a4807c08040a300285c818c080443b04acdc826439015c00480801b4101ed74802003ff440004080060700354c8020080122900166c80300800e5700180480165725380026080074f91bd6c805402329c005ace02a0001032508006620bba3c002e0800d87004620802c08311b3000058800a1ae164001e4db1e80062d1f72c000ad6c4a000f80800a990070108136b21544003808047dd00e62c80360d4ba8000408007550b5f2080d40800607cf116880c4417030000c0809f370001f880500875935000058800a080f0710003cc8030c06444000208035c30851c0803008245e100082080a03c636001a4084dfc900007880800805c33023ea88114286b700150a3bb50019e,
  0x800af348c6d880360a43dc00cc0f3054004208001f7af9e60803e0896840040080624b01d78480d25fc040009c105c4800201e15380006080010f03086c805a0804ed700ce3880280faa88002c0d37e000700801d3500858081521ec60400240800e590bd32c8006080089b00977880760803e6503b94c828a08009d9002e488060080006d08000c14a8f49048403ef40009062e0e0000e03124c002e496188005408000c501728080b4080436900385880386ef728002a0807bc700152c802811ecd4000c0816ebf000144800892881c000a080092505c5f880b6082cedf000bbc80de080008b0a376080308caa40006009b080004029f10000067e39e4000601e97800620713ec01920800ef9001d00808ad09424001c0a0e9c001408c837d000014803a08001fd86188880fe0800dd300158c80a808026830a021c817a0815a51002c68825e,
  0x8b87f40042032d70001c9228d8002a107fac00c0080831b0007ec819aacc9d0003c089d1a5000058804808051c1000a58803a44b7c4002a0800241015fc0811415b50801a4084b1790002d081b6080326b00270c803c080928300081c800608001f36cdb6080322882540006080034700aeb080780800049398500801e080050303e56c80ae0598e800d6080013300d86c82cc78acc400284d0964001a0800d690015e080b80365d0009056f370004201c704001e080102b08b770801808008691f0f20806608054c501cc8c80320df250004e1cb7fc00a608016c30238088044084a90f000080807889eb100006a6b58c004608005d54c0878802c0800b1100d720808845f7b002ea1936b403fc35d8fc0072c5a6e0006a6115740006052800000808018df069dd08016155b4400440faebc000c0800061080044f07b0d5005e,
  0x4f7a44002e080028105944880480e2ed800145be650004e08012410018748292471ed00104093367900003880ea08c93c010c080001308000a31ef4ed001e070620000e03083c003c1102cc00963f9920003a08001a500b28c8066080d823000120827e09ccbc007009b0f40012080031d00daa0801e38e3bc002408000b30ad064801e0803659015de080384ff5d0002e080250701be04804a080013303c380810e08000c502f2cc803004dbcc004208000e3039280804008015bb05b500805a0800b0305a7d480de0f16b0004a065fb400404c493400380ccd8c700000480601f2754033c080038b02041c812008014332ad03c81b05f9e5400a8093ad7d000014806c080014b011f8c8010096688900000c80860be760000495fc880026081a7ad0009ec801c061df400482c5074002a0801069060030815c08001370208c8818e087eeb70000348024,
  0x1c6ec003608008efad629880144db8b000e201fbe4045ec25c100258519100000c0801af300e2188216080051501a9cc804c037a64000c080cff10006fc804408021fb0056cc8012080c307004ee0802852a5b0000227dd8c0034091d94001a5eedd0009a083264d000054803e08001d3080020b0947c1006a0801b8300d05c8090104b4400260821745000380803acc27fc00662b2840002a2a7d7c001806dee4001e0801655051480805408dd4bb000018805a080b4b50002dc80b608042050009f887540800397004bf08012078a5c000608000d30b39a08008080c3130027d080102ce290002c01af480010080064d003be880981980e800220d287c009e080396b00551880600f3fc8019c08001d3014cd0800c080004f08002932a72a9006e08002ab01b28c800c0a985c002e06be68001201f0bc001a08011811467d080640803f7d00b1188032,
  0x5405c0016085b1c90001e0800c080024105cf28805c080064796553080580800a630184e0807408163150028a8814e0800eed0177fc802a570798002601d5fc000a0737e8006208127b70027c4805a08381000780800119014000807008037f700af20803cc2aaf8004808006a39fac088032846d34001c080162500627c80060b1090003c080009708001df20a4390024080539f000bd080500d6c7006de080aec500284c828c08001d3078b94802c08000832924ec800a0807ca30144f0803e0fe024000408010250055ec8008357a24003408003cbc356dc803203c0d000180803be302b6c0805e0802fdd05e05c80ba0803469041b50802cadfb28000c2e6d200010080036d08004c7007081001e08000a308005cb0189fd00180800c5b001e84801a080017b01f5e0801e0bd40c0052080016702f1008008080028308004fd00a73100580720c0003c0b2758001808000a70484988092081fe5900012480a6080247900e6588132,
  0xc290800060801ad51d617c80e4080064164f894800a080022318183080361b525c008a080006708001b13ab15100de6590f4002608016e5221ac8801e080e6ad0003348030081dec10016548022080038f3675488002036fd4000603653800fc7e66a0001e05d4ac00060826b37000db8804001b678000c080013d216c00838a306e3400480805d130003cc82240800e6b1a2a0c824c96631c00160801a03000ff080620829873000094801015786c001408a43400460816c7b00019880140919a49000010803008001e7080028d0086f1000a0806511001e8480620381f8001c080002bd0a820800e0802921003004806008024bb000f9480460801297000ee8805417dab000121800005d50ce480020800bb900a5f88034028080005008008a51807a080e40800761004e8880840804e8b01d4d08370080fa430039f08026080031304cc9c825006d5cc006c9f321c009cbdfedc01a04091540054,
  0x99708001208000b546a0dc804e2a80e8003c118e3001d687a50402b2080004f030580831208019c70869cc801208017b3000e7880825dd5fc004274d210002408002e3011c28803608004ff002c6480249b89ec00140801efd0038bc807c34a5740024084af570002c48060114a2c003c8af87c000c0800925098e748024080035f098ebc810403fca400b4080027712928c802a0801d69044570800a13941c003c9c05f4000e08001250234f8815c23d0100192080510d00146c810c08001ebce7fe4804803351c00080802773003e0c800a0a50600006341b2c003c758b8c003603027000480801edd005520809e0645ac00120800059067840829208c823100002483f804b04400360bd1400042109d6c00064402f0000a0666fc006c23513400e6422a38000408064030006308012304134004a,
  0x8051a7000d74801a095a98009a0801ddb0045fc800c0833c400300801b3103dd04811c135b5401fc083a00d0000b481a604d2d0002a01b064009402b4dc0008080078d029644800c08005db6c81048028051f6c00f6037ef0000201a66c001675e3a0007a0805f9900c11c801008003c702522480780734c4009627de9001ce192924005c080b4f7000584812a07eb28003007ed3800140246800030080fa13001de0804603281400381d8a2c0024081f6cd0014b483820800a99617f2881b008001d300bce88008100a080004869ee0008c0e71e800100493f800aa18000170d1a34801e04e9c800ba27925400fa226fb0005051781000c6027f64004e08001c1080032900b7e900343153000062156a1c0120080ca9d006094804c0800db70018b4800ec2973800280800cc70035888018,
  0x813c0100264c80b60801c2b124990826a021fdc01800800a6300e41c800c06baec00c607df18001c080003d0d3680808408005950c8a48800613eb34001e08d55e7000030803c13ea38002008006a300aa78803608064c100362c803a03160800260801a7b003674800409a50c0012116e20007808006470049b082ba0d83ec02460800a93004bd08058080000d0800043c1cc810036d776e4001e7896a8007212b5d40024080b0fb0001d4807e100002509e610803e0973dc006a8d07e0002408003d708006b9005e0901d40ca47000780800199029e80804408006a1061fa8803c0812ce5000280802a0805aa301760c8006023660014208003290e6c9480440808d4100077c81000951cc002c01972c00880af46404c408218400180662cc004c08080e10078cc80500b88931000004802e080101f001c208032081fe1300076c80183d8094000a4fe9780036,
  0x80878f0009e4806051eab4006e101f30005e2d162c006e022e68005e08001910447248032080335f01a3c880a608503ef000084803008001af00ab3c804409617e9000014800a080041b143bb080140800fbb0084f88034d08de000800e0ce001d853d3f0005c0800e8f0815188006025684002a080de0b0001d8801008605350000a880842e653000500803001002cb0809408f8e75000018802c0b1c7000e4227f1801e008010f100237881a408007d303700082bc080075508fef8801808025f709eb6880440cfd70000a080153702567480200803b0300119c809a08008e9014e088006080089f06b84480182dfe34003c0870a510000848024088d5c3000054801e080c7bd00927080440547a8000c08001cf3328f080a80801e8f019ca0819ca41a0800180255d8001e081c11d001dac80380436dc00240800da3164c84801e08015cd0133a880040800035170b8080320800a130024c48040,
  0x791d8004202abec00a8088904d00001c803a0b25c000183432f000127dd8dc00981d2c040042216f38001c080c93d0010808006080091d00204c801a0800bb90071c08030821a20005a08000ef08d1ac807ea86e5000b8080006d0d59c083607fdd00002a6de0e404e608001cd0088208014826f7800cc0804e85000ca08006216bbc00101892f4000608003350800427005b69003208002090ba34c80660802a4f010148800c1804a000120905755000034800c08010731f7a4480820819787000120800602d12c0036081a5c30007c8802608206350001b4800c081d8430005d4803a0833b2300039080080b9f000030030aa0002a0800e17057fbc80944fd0ac0036080138b0ca8d8801408006d9520c70801e1ee5cc00820f32d000920800af3079954819e059ff00106080013d045f6c8014046f0c01c282706802a4080009717c7308072,
  0x2214000840800c0700142880aa04d594004666b4a80066a669d40042a2c1f801940800869025d20801e08000df4107a4800a08001af021c90806c08137e7000708804e0803f79000a2c810e0868edf000180849808001a504b030803041ec50000230e444007203023800040f6600003808011ef005830801e08004d50ac93c80046b4eac005009727401740a239400880545c4026040ec340082bc8c500042588834008a08007bb006468801408004250111d0800a0800779431b5c8012059538003206a32400180ec9d4000606fc9800040800827a8795080121097f400560800b23002180801e080049d04d86c809a065f70002608004c10e43a480ca0800095083910803808009ad0310c084fc0824bc90004688014342ca000065fede40034020004002a080058f0dd05880060801c8d003f84805a0b0b080008,
  0x8bc77900005c80160804393003d388032081e4130011d48010084f0d90000b480620800dc70052a08010080c757000180800801fab00030019cd003460805dd300069c800e0f3788000c08008ad22ed3080a8080036d068900800c080a9430013a8843e1035ec0040cfdbb40096080047f06a1408062080dc3900285480160805cf900027080a80800b9b006480801e0e3064000c0801115004d7c80aa080a1c300c6f8806a080023302018480f00267b4004e0803b7101eb588032080aa6b000a248006197ac800300812079001b88806a06864c00b0124984005a05e6d000580803437056760806e0c6dac003c59021c01600801c8100156c801e080279500603081da074904003e0800d7922286083c00801acf003160807208845a7000124803008004a3003de480600608d40010085f52100015c801a080a04f000de88034084545d000060806608374e30007a480563ef828006610dbc4002e,
  0x8010bb0aaf40807e08008c301953c806c0808cab001314800e080391d022870807008000350ea270806207b154016e080017b08004eb00f851025208005510991848046080003d0800097088e6100b4081a43d001c688138098500500001881dc081ec31000370808408034190005d880460eb8e4001206b508006e1000013080004343ef2d0076080003b08003b91bad71003e7f628c0072080a80b000310801008048470393f0805008098bf0016d08058080058f00d44080780800c5f1bc81080e604a11c00281a333400140806faf003eec800a02bf68000ec6fab4004666cd5001a60806b750017cc821a0802e0d0015f080c808012730b7a408058c9fbd0019808073bd0049e0801a1d7344001e16915000a07bd9b0017a1c0224017c08033410032a4806412f5c400440800d3d1a543c803a080001f33a800806e02af340048083355700053c800aad958000141e7fa80028328098000c080065b117cf0806e,
  0x80050b03a0e8802808012af033018803202c2f40048080015b00c6dc80460800209008aa880ec08002a1568dc08160133800028abce15c0012082e5fd0000688034c4ffe000842130d8000808c668005808851450001088020212078003c0805701000be080040800b2d01dfb8800e080019104567c81420800337291468817a083b71100059480f20802add009ce0801e66e75c001c081523b00045c800ec9ab10000c53cc3800461d7ef4001837d0dc00360803d2102151081d608006cd0266a4800608003df8d40188046080e75300072c80b090d2dc004c08018df015504808a16c44000fe076a44003a080003508000c705c4910030080015d12b0d0803808000e908002a501240102ee08015cd01e7b4811e09733800e4080083f58f5608056736894002e1e886800e0a844f80054145df0000a080071305c1e480920801d8900374880a008003f500c0188026083587300025c8016,
  0x8001cd465b0085e8080009d08001390338b100185365000004084fee90000a8800e0756bc000a1ad618003010a1a8000c080017f08001fd00ed91000c050a180030069948004e08003971437b480d40a0c9c006c08006bb022fc480227999f800360cd584003801c39c002e0803df3003fc0805c70c0280142094a2b100000c80e461b1bc000210e2180054080033d3e10d0800a08257b100078c800602a0f0007e089e8cf00003c802a080051b0314a0807a080035f02db74801002169c001e0800c413f9b708012080012508009fd00c21d0264080006d38796c80c0080059500c504804e338178016208001e704f2e480061c95a8002608010bb23d1b4802408003a900c2b4808808000df088b6c80b60845ed500024880a80800ce5604988803ccb8720003c48a0a800360dc17401902f87c4004a08018b906a3a8827a08008696e7eac807e3c3018005a025c5c003e,
  0x800be9002b50805a080035508003770069e5001a08573e3000298801808011f522bdb8800c080a8a90015a08028080048b004110801853ee60004a08010fd090bd48078081dae3000b9c80fa0878a6f000108805c3732b00006089ef4005208002590e4b4080264f103c00340833637000114801aad4568001e08030cb000b748024aca504000408002c502eadc8584123f0401a8080014b080031d037fed0014060b0c001c058f74000804e8cc0012021460004c080095901129880181a65c8003e0801aad1618048016080609d003990800208004a3506684807e01aef0001c08000430a1508800c1e01e0004a41a274001240eab80034021000005008003a10a89e08022080019912d9d480de08067bd009ba0802a095895300000c80261834400058212c7001680a59c000f208026c305cc9c80acb633640038080045d1cf81c800447838c004808017e1052fa480fe,
  0x800bdd0075f8800c08000c7080015d011bf10028adda200048046a1000060815d13000dd48044080a6510046ac801e01a84000040804bdd041ef8803e080189d107e4c80580bd1bc01040750d400600827a55000b84803c33b73400160800c77001860801802aff000080348e00006be1c9c00a0080289701677c803606d578009c0814fad001a10813202d51c0032067d98014808000650664c8802a0546cc0276080029551f70881760814435000eb4800a0cdb7802760cf2f400a20801a691338788032157fac00360bc6f800600674a8003608036bb066f5c805a06c008001c08003d108006410051c1001a080047f00569c802a0800137080015d013ad9000a0362f4002c031c24001c6968ac00443d0a2c0046868080000e029c14058608004690be908800c0800cb9005640800808054fd01d750807e08032cb0005e4802201b6300090,
  0x2f35e40022080467f02602880123f4d640078080044508007b5005d8500361369f8000873c678003c02eab0004e6684c4005a3d4320007808012fd0068b080543f14380024523000002a080eaf5000acc805208000df012078803c44aa5000c23c7444007e02e0700012080089b0041d48012c844e80082021804001473ec0401ae08003730873c085fa5c8dac000e03c89000420a6d24001207e7580066099ef8f00001480dec7180000101db1a000420854d0900009c80ea1f7b98003e0800a1f11ea2c801c080189b0072cc80060802be700e2f8809ea948e4000c0838d4900011c80400801e8912fb04802a626e200026080d5b90001848028080008b080012509edfd01680809e8f0052a4804808002cf113fdc8002080433900c160801e080f18d00010c80460857b800083a50e8023a080127d2d01cc85f2b755500134,
  0x80089f58c2bc807c08088eb00321c806208011c30061c080e408001eb0463488084080b7ef000490823a0805e570296cc8010080113942359480063e6490004a86d2440034080715d000b0480840800d0f00450c807408002590fe494800c0d977400520801079009348800c443430010808000ad080031304d10100200853d0b0001408514d6ada8006825cca800220813ab70006b48006080076d0167b8803008124450028f880204178d800221aa8340186583c08000208023030009ec8018843224002e902b080020daf738008402383000420804e1900d08480820804783000438800e080279d000bbc8046080089f002e808044085460700003881ae0f5094031407a77401f6080016108029880120800fe9005eec804a08006415c23f0808a080e915001ffc802808021b500498c809cc1e65401b00dbb640044080006b9b48748100078eac00080f709c002e441d200032,
  0x5dec4001a019b40002a08014b708ecf4811e01a0d000f21f499c004e3973f00040067b90009e42962c014208000e95993708038ad938003a81a5ab0002e080028d007314804e080033b640278802a01c3a4004a080021d03bb3080400525f0003c80a888006008102f500037880082b9fe800305cb4a8012c2a20b001ec08075d90027e8804208f606700004c806a03966000780293d0006c0800359013908806e7766bc0016030b7000aec3de8401b807af84000a03bcd00002081c4dd0018c4800a0801307002c88805c0802c590058a081480b1b70017c08003130dfe088058a0da18004208009fd96219c80563e4fb800040800b650642f0803c08002e326a618801408044f9001af080281f0740007e080a5cb0001a481d00806e9f001304804608000e5cd3668809e2c756c001c080103f00a44c8014,
  0x1dbe4800567e359c023e08002f9080061100588100f608009770066e4801408006f700625c800414b59c000e66d1c800180846259000248802e08011c53291e482180c8cc19000004803c28d8dc018c695c6c02ce036660001e0800acf12b61c800ca367f40026081f6ab0001c080040802ddf055ba8806e0a77640034080110500a02c800e0341080028084f89100004880740808b0d00682080b208003d10ea51c812e098e0ff00002081da080531d0302e48004080069d0210cc801a129d700010ae9c3000240800043080006b0d1cb9001208001f7abb46c80360810f790000d8806c02922001887f04b0030a149a240014080166d1c639480640802b3d00083482160408600044cf936800280803ca70356e8800206aa2400100800d8d008304800c0801e8f083b8c80142e57dc008808001bb0abc9c8048131c9400140800f29054fec808e7f86c000444a3ff80022,
  0x800047033420803e0bc45890000048004082dcf500063c804a0a1358d00000880840e4380011e08008690758dc85e40800b5702762c8070080026b0f08348044ab61540004080107b0010bc80060800191068d008020080334702a44080120e8b74002e2949c000080899a850000d0805a0800335006674800a0801f51000c78805a0805f9901ae44806608005775183b880260800dc7003b8c802451019c000a081790500024080680800529039f7080c40bea88011a2cf0c40008080068504d16480480800841002b34808ace6500007cc3e3e80014019760000c305a6800300800dff00bed8807617f214014459925c00300800f0b008e74845e080a7ab0020a88084080006b832a30c016080f6dd0013148036088ae80096028cec00560809145000b60807e08000651b8f3c800a0800bf50031b0800205dc040012b2eaa8000c3aaf50001207312c000c080080f0024ec8016,
  0x276180036080325900048c805c01aa2c001604d1d8000c0808d0b005430805a0810d21001a64809e029ba000660495040042049250001c0b6e38000208162df002abc80b8609c0c00a8981474000808353dd00058c807c080179b027b1c80ae0aca70009004e150001a1ba21c0040080006d080015d081d750002080263505a00880220804aef001df4812e0807b1d004fd88082b6f274000808055d90019c4808e080568f00868880fe08004cf08005d5003165013c08208c02240c8534016c55d9c40030080002f080013707f045003e0bb4c800e401bc100084450fe800060282d400280808f2d00426c80a4073f84006a024030014c05877800ee0a5624000e08003a15633c0804e054a2400520803eef00d680801208077f3002364801208209c3000228803c25b6c0000e055a5c000a08008cbcf2e50805603c2a40022,
  0x8023d5002310801e06c8dc000202983000240e0498004808010c9009e08806002a5780006c1360400180564bc000c08092830047a480640800a7500198c805008028670280b480729290a80006576ee4000a0cd398005c03ba20000a0800e2f003a8c804408016e10242d4806c02a214000c08059210055b4803c08ceb81000064800a08ea58008c1800011453530804e080427d000a2483d801cb64002e084319b0000a882ae08012bf07e40c80060802b3102c560800414c2c8005603c44c003a080204d0015a880560804dc900059c804203cfc8001e1118a400580803dcf004044802402de3400120800dbd00f9308044605b580058080015d039d38805a08018eb00176480185fca9c001260ff900012080a03300b22c805416d97c00060232c800840800fa114037080300e067000362593bc000810142c005e,
  0x80c8ef00312080140805c87000308800602664400900813a0300178c801208027d1000a78809008085a3001688800611119c01ba080de830001f8808c0819f5b0011f08010058bf0000e030fc4002a047b6000420830b1700076c8372080b69f0086a883944144b00086029ee400100800b7b02ad748018080629f000dec802a129060004a0bff24001095814c00420813bc1000f7880780291a800540269700090081609f00081080501beb10002a15d40c00120800551009ed8802e082f29d00078c80b404d6640074080d23b000b5480340800b9301956c8056080092b09ef68801008019b10021d8802c02786000180800a7b003bf080060c2d2e9000004806a080042d00777080804957d001a208001f30a3f5c82100828a470000e484140807f5b00027c804208000e37192808050080e2870020e080064fd45c00465870b8007e080074f064b5481ca085e6310001488004,
  0x889b9f00012c800e082050f000778804e084a8550001dc8010085b840138b3a27c00bc080403f01e8e48142050eb001ce0800b9b173b2c800c0802a5f01a1248014057f34003c4fe44c000408013d5368d24807a01e0a0001808052730017f0804208018b30009c4806608015d72d6b60800c0485d80022898644003808002bd0050fc80a63e44c8000e08006ad08bea480068d0860005408004810b9fd8801e0808e2500c28c80247a3c6c00a0080017f321c848342891ab000b0080035f33e05080223b631c0036080001714ec2080026ee31c00184e2c24001032f9c4034876686c00080808095000cd48024080262906092c803c0460cc000a0801ce1007758803808006cd1e2dc88040055c38001a08003a9003f34802806ae3c003208005db044840802a0353d400060edfe000160471e400180803af300a7ac800e1421f80004,
  0x8526db000030803e1d0d4c008a3d88c0001203e2c40076dbfbd0003814aec003b408001cd03abc882ee08272b9000904802a6be918000a08178cd000174800e0a650800040802665002f70803208208c7000074800c081150700236c805e0800a75003378800c08005f3003a2080262fedd40016080016108002a1084469005002b13800dc0804ed10237308054080478702ad98808c08000bf02731081f80809635000260802208093b500057c800c0828ac5000b3480240800f7f144dbc800808036370014d480220806f65000678802412a5600084080b249001ba880502000005b8e088807008005298573b880300cc498001208007c302b8b4805008060ad01b614807c074de4007a080968f000188805469e0e0000408011d10019688030080150b005c58801208ee6370000548014848fd4002e0800a6f0d89908120a35d500312ce3c94007e0861ac3000270802604781c0012188bc00046,
  0x8003b303d7408054d3030800c00803b810017b882d6080782b00ea9c824e084f13b000050808ec07d04005a197e8000a81cf6b0003c658d58002c080202d00bda080360803cc700052480360a97a800300801c450069c8814a0571ac0216080184d0514e880461800007ca8b1c802c02cd8c0004304fec003c1dc2ec004e081ceb90016088078029658003201a2ac0082082e19f0002d08002082557300066480060f2f000088080006703a53080e0064b50012602507c029e7dddf8003c0ed630001208ff34900003c80b40800ddb4e933c8072080016112dbc0806201d7dc000c26326c00880800049aa8764809e0801a7b004b38822c0aa4c001500800d3f04f920801e0821035000fb4800c0834e9b0006e4800cc6eed4001a13f10000480807a9b003830803cd2ca880052127fd400680800b470027bc802e07fd58006c,
  0x80544900249080a4081c74500074881d40807663006160836c158e180186075d9c000a0800bfb9af84880360805815000804803208003df100258800a0573e4001e0801ad51090f88042c9fce400060282180006080555b003b4c800e544730005a0800281018a048030176b54005a04cb88002408137f50001008180080006508000bf1e5c01003a08001a3080029500c51d0014083a9ab00006480480805ba3006ab48006026618009a080b5ed0020f4826408001af08c8a4807208085b700817880960802e0100dd34801a6e6e880040081507f001878802c02353000b2080025701a78480960df02000027bca6c034608021c1006090815c0800fa3070fc8800611a27c00080806a3700100c8030025ef4003a080670301dc58805018f578003ccf637001080992c0001c0800cfb027858802c0802dc701157080060316dc0034082afd7000144803803d55c000a0800aed234dc8803c,
  0x3a1f8009408000e911418080081cc0100006be6d5c0076080316d037998803004c5180078278d7800c81c02c800640808b1300087080c2023fcc001c8123340020082889b00005c804208006f708007eb002b71000a07856400621d14e8004610b0fc0162a1e0f800260800f0d4fa02484f00803be1000d4480509575140040989124002a087f7ff000168804e1b3f9c003e1e703000220e5464003009aaac026054084400480814ced00376c801e083ccf70001c0801242b3b4000c17f45c0052061f20002602896c00105ea8a4021c291384011c238f4c002a082702f0008f0801005811000980659e0000a08004cf01052480b00856e401b007db7c0118080065b00279c80e4cd34dc002ccbef0c00420801df502be688004083b2c3000210802a08003550066548006,
  0x195158005a08012530045d480460a4a18000c08005174a247080300800ac101dc10803e847ab4004204c4f000c6080431f00ddec808e0b89980048083fe810001988006b605a400200853c1500008c8064080a28900030c804414c1c4012410f824012601c0c800540801fe7059580800c0800599843438809e570254000a264408000e086a9c100002c804c080c6a1000c0c801a080048b009370800a3141e400540953aa30000248348086dfc00aa080044301e670800605834c0046080207707ed08801e0800097090a8c8042080042d7f285880025c2cdc00c005822c01800836f5f000044802e08000e9084b5880746cc910003008026b30024b0819624d4c40008080dda10008a4802a080035533c680804c0800e350ce74881949b314002020800fb50400bc80360a06b0026c59a5c8002a0225bc005408012b500ae2c807c08059db000594806e,
  0x8165b5000a8c800e07ecb800820b766c0006142698003c080006b05f640812c08000fb0c9d38811608070790012ec82f8081ee4d0005c4802408823010000248488044aa400e20800083080008b053d9100140800175020968c018084005d000038803a8fa99c00020800ad9002c20802280fba4000e08000610a9a00804c0e97a80002080c3650009c4801808002f500ef6c809a08008ad073800800e08006f710649c80420487a000181a0990003c08039eb00bff8800609786400044290fc00124f4e80001e080147115bd3c803e0803e0f00c4d88076080016100aadc80200801d23011c44803a54f9480066080364d010ca4809e5cb16000940805c8001a20576c006a080004705cfd08008ab4ea0001609197a900003c802001febc001e080021d08003a10159b9004e1b9bbc06c00801ddb0b995c800601dcb0004608018a7075174802442b184000c02c3dc006e,
  0x800223340900802a7b3d5400304d719400760800185009420808408e03ab000048801e08006d30da5bc801a04ac9800160800dab002bd480c8080444b003b24803c080c7670001f4805e08030c700ac6880320305ec0012080067f01c15080a808000e9059f60818a0822e3700006c837ad44c5800ea8d83cc00060344a800900811ca5002ae8806408054d101ef308018084a7530002a0813e0806e89000474803c49dc340014080015b08001610934cd006c373b8c00280cee74002c085686100005c8208080159b21234c803208010793c157080106ff51000020804c0f00f1048058080118300548480200464740004080024b017cf48012080e80f003c3080300800151049e308014080019902f738814204f80c01c24e81c004d608021f100ddcc8022053790001a0843b5300008c800c1a22ec003a08058550020d0803e24f6dc0024083eb6900028480060800329a6c4c0801c0805a5b000d388012,
  0x801583000a8c8020130afc006ac4be5800380832bb7000538803a080425305361c806c080794b00b4b480cc08117710049ec803266173000360803cbf0004cc807c0800a75036f0c80424c4748002408102df0004e080804997200292025f440158080076d00a2a4801208138c7000598800c594b90001c08011a53c1ea880f01ced98047008009ad037738800a080035908006470098f5003608021e900202880120d0a3400440adb94000c081f7330003d4807c0800ac101c53c801a2c7bf8001c114ed000480718e0003201c17400340801307001254808c0ccc5ef000004801c0800d3d5aaadc808601aa2800b208048a100437480f608011050029588162080da090001bc8132082e0000c208002e309f0d480120800a490439188120020ed8026208067cd000f8481400806c970002d48022717c90001208005e701b60c80201e2084001c10020c003e08008dd008d98803c,
  0x8980ac003c080127d03c724804602fbc8002402a63000fe08003d121301c801608004c100bb0880260805e27000df482943be69400720802d3b078490803c903c9801180816ab100028881500a57380308081209b000338808208000970ffffc801204aa3000240800bc30c77e880020823737000c94801e080440900093880a8909358007208027d10049cc804c084be4d00009c801e0280e000788d5910008408009a300e718803c080094da30a70811a02e6d4006e0978e0007e04021c0028080179b0a1c94802a08002ef104dc0803e0e0ee4003c0800823005dc48042081aef3001a988016080042711a7ec800e0800737003b8080280800b5121ced0802c10d918003c0810ae9000fe080182b1b100028084ed6700012080b0080492b0030808138080199718d3f0833612cf34024c08011631dcb9480400a473c008c080283d0039dc80281a68d40006080264b000ac8801e,
  0x812973000570812216c004028e0800c2501d590800a13ba74001e17c760001817961000200801a51001f10802e080009502529c801e08001c90e3c8880187f1c8800ec0800aa9743c90800a0804577015cfc804a01ce3800a608018e511268c8030ad9de40068858754053a0802f0b001388800a040e84005a0800bcf017bb080620800dbd038b3c80240802c0f000e8c800a0812d61001710806c080047f00e388803c0800b11103d4080120c2844000c08006cd0036b4801e0807159001ed8805a080163900375c80a20801d1b004050801e08008bd0cf81c801208000b508001391a62510030080028d015450806608003f1177bc4829c03ab4c0078d8917c002a0805723002d3880060801aff0560bc8022080089b9b12b880480800a8100d7b88012cbc7cc00500800a6f013244805808002f500558c801e05fe38005a0562d401080800e8700233480ea08000e9080043f023d6100201bd1e0000408017bf004908800e,
  0x8008bf061f9880aa083884500009481504180cc00528e63e0017008004cd07fdc0816c0855f510001f8803c080326b0154b080aa086806900007480ca0800223020ad881ac08039fb002e3080240805d6d00bcc8801e0800233a2ef8480100c855c00423fcac8002c080107b0107b08004080011b01b7f880240800dbd001ce08014086b18004208001a5280fdc8082080004708003970ef7910018061e00004a0800d0305a1c4825e08008270079f082a6169804001c08b56930000b48026080079dcabee0802808003f1003990803c08102ad001458800c2c6a0000ae08002d700cce48032038740002e0807655009d44809e01d428006632c83c039008044f900164c8010080071f293634801e0800d810262e0802008a3abf0000a080340800355004db8800c886320001e080025701542c80180801bd104f1f4800202b5700028080036d08009c7004561002a08008e1001d64801208083b9003c788054080011910ecc080627beb540016,
  0x81c4bf000344801e080061f01a5c0800a5ce6ec0096080028d0e9580805c08000d302a96880580c7cc80048080c7750043f880269e6144000c080069d6a33e4800c6bebac008401ef7400360801c130083f8801808001a51d91588046c48bf400020800c5b02747880303b51a8001c0800481016bc0814cb074b80024081da1900056080ca080049d0b50a48098044a74000608085e10003d0802836cfc0002a080044f868404802a080175d02e0088198080275f004c68801408025810364c0803608108d9000dcc805808018df18411c80b608c55a9000038823e0c26f401e20800e594c4ed880ca080002b08001252aa62d00ec043aa40066080007f08001672f8b4100d0080298301a820812e63851c002a08077f9000710801c08004cf133c38803608020e30c4944806008006a301fdc48072080038b879f18800e0804e350004ac823e9cf3f00062084416b000064805e0425d00038080004322c720802a08006fb0a610c800a,
  0x8087c50007c0804c080094d00bd18800eb23c3c000a08006c5010f0880262f9914001e080085921bc9080780a2580001c0ec418006081c588000e08b5dbd00004c805472893c001c10638c003208089b30142588004045d2001500800277106080810e025c74012e11738806ca4cde5c002007802c007005748c00503ac6dc005e18a60800140bacb0000c080050b2762a88036717ac40042b4ff2800400800fad2379a8803208024df017d14802208001c900a920808c080019163e9188022080017f7c5c848078442d94005628bfe8005208016c32d3a5c8018080510b001404804a0801d230a09c08006080a9df0001c480220f4ad00020080031d00dd908004085a0310001c8801e08004cf03b30480383481540078060acc0084080cd3d005c74810caa6d240408042d8c042c584454003008001372433fc8014,
  0x8013671eeda880300800287029358800608133e700125480140805597002adc80f066f82c018008000ad014bb48016080a2bb0018d880180800481037638801208000a708004bd0205ed002a08004cd0266a0800608020ab00245480ae0800f4704e3a880240814b870015908036085ed7d0000cc800e3f55d80018080cea70007e88142056db4000e0801b7f0c3ff8801608535fd0001a4806807254401a8080f0bb0007ec82fc86f5cc00160819ce5000108802c08001cf0957d080700800239432330808c08000bf08001fd031f89000c080236301c300803a0804751020814802c16dc3c009c080008b08000ef0447dd00484a97d4000ab8e648000c0771c0002c0b40f800102c06b80030080102100f8588056073c3c004c6a40ac01200800f4300203482120202c0014804ecf000fe438874047e0804f8101f66880425f139c002643296800046eeda00002080952d00019c802408b9855000064802a,
  0x50ac04003c0804be900038c800608002230259408174cbca9800582cf9e8008a08009075af4d4809c987abc00380803d9700d17480de03fa3000760806c7301db8c81ce0816a890001388014212380008808001250606f080540801e3d0792788098085d4750001588114082f7310002308102040bd402fa041848002208006c502610c80061caa48002a08042190039b4801e0803871038538800608016d304bdec80aa2d35a8002e0d371c0012504918003804ee6800040b2bc0014a05d06c000809608f100001480540b9504001208001fd02f870c03a080283d075594809ecabce001ba264fe400c8083aafb0003d480224a9898000808011e70158f880700398b802420373c4024c08776c00b2254d180036080d531000204809c081f2af0008dc802c0b3ffc0064080035501dae4812208223a50000e0800608006f1009fd48016,
  0x80166f011f40809e08001a37ba3948274a51cd4027e01cfa000d607424400240c639c0056080006b080013903eb01006a08185890017ac802094765c03044c9d640038702a24001603d6380012080085308091c800808003050060c4804208261df0004d08046129cb400141461d400402e0fd4005a08014750709f88050d7b0280042346a2c00a80ffc8c00762dceb80002081208b00375481e60829477000a18805e0806ebd005de480b03b623c01500803e1100b62482ce0801565007020802a0801145048ccc802408005db07ad3c80680c190c000a0661e0003608008cb0050ac8176080035517174880c00802b6f0536c88010080b21f0035e8801436e980003a08005ab050724803c080075102748c805a01ab20002c98751800280803833001e18808026a27803100801ab1201ac8803808069e5000de8803408004d5033840801e08087bb007f148020,
  0x9ce1402da0800d69169a40804e02c0f4005a08006fb6c8d30802a0d0944000e36328000120848d400122200d8004690261c00de080032906bc708042080083f0776ac803e9003d0002a0802a65002464802e08008a5001ec08020080b4dd002300800c0800d1f00a0b8804808054e9000d588046051f84006e1e8c30001208000e50800101024add00a60800071097980803c080184d014088805a0800fd900348c804207e99000ce081c46f000334843208003c70042b082400800305024c70827a3fbbec000e0e9240005a080018504db0480060800043080004727f0810010501ea0000c0802755000d38800808089390041c880a20805c4d001f1c80be081627d000288801a080bf870004648004080063d053b14801408689b9000074801c03e814004e0803e4100a2c080420ca77c003c080004317615480360800115080038f01fcf900060808bbb00045c80240b502c006608631430001c8809808083e7005f988064,
  0x8029e301c5cc80600812dd30000e481820800db7037688814a088a51d0001348258083823d00014c80be08008dd005ec88090454d8800fe080e03500065c80940337d400a203885000ce080028108003b3018bcd003416a1fc002029b534003410c2cc004a080607300cd90806a0805d6d01116c800e0800a2101ed00805e0800a5700174c8062080032900e380803c080f48003039e61800220815871000234809608014210a0b7880660a6801b00000c80ce12d810020a0802033000b9c81cc09e57401ca080138101e9b0804e200a2c0010099e040014090c55f000044812a0803b11000ee8801e0801073054b9480a2081e7b50001c880f01433e800180277c800140805c0f01d36080720892b3d00003480b4024614000a0800bcb194ac0801408002e3095cf880160800065048edc80320800a9f0f92388078024a78007e0801a170993a48058081190b000b1c800c0802ea50030fc8066c11238058a,
  0xbcb18003c087b4e5000160800408010c9006738808408065c50031b080e04c7dd000647b0378001a0802e33068984803a08152630007e080600815b410008a08068080067f080085d0033710108080025704ac0081663c96b40176a522780030080317f000c98805212d6a4005a080210d0343b0802c0801835000bd8803408000530e3a30807a5fa20c002a064a08005e0803c4303318c80920197c804c8c3389800400f127800600805b670053b880240800ec3002430801809d560000c0800277028ed8800208267250001dc801c0800e9b033fcc800c081bf2f001b9c808a08008c360a0e0800e1f08140046080026b0078a8806c08003a9052e6080b40804771009ca8808a08004b1399e64804408023e30253c480040800107018edc800810000970240a480520804505000660808c02337800665d8f44000608013bb145eb080160800151235fec808c01e31c002a08000df0800133018b4900ba0224d40034,
  0x3d9af000c009bb3050000108010302850002a066a4401ec445e2400aa08218170001d080940689e80086d98b44008204bbe800ae0800e4b1b08ac848008036d1024234802a01f84801aa080187f005544807408f9b4001e08011d1000fd08006049fac001804e53c001214c510003008021c7021f70800a1681a4003208069b50212c8803001b9280066081e5b7000dfc800a42a428005408007370029108072080a5fb00024c80427f7ec80042081ef13001824801208000b3015120808646f42c0034080016706cb6482360940c00076080005308c70c800c08d49d700003c801408002770b9794846208018d9166790821427a9c80038080c7d500110880160861e85000024801e0806785014970805a0c603c00740816705000ddc80ca080044300c12080080690b0002e080ae4d0019ec801ed8fdf8004208001cd2587448008a7de140006,
  0x80acf70002a881ba08011d109fb9483bc08abdd500001c80a61e64b00024030a9800620894e7900005c805e081c41d0003a8804e080070960eab480506ff824009a08009f500e8c880140775f000361513f4002208006835fcdc08020080015d050c0080220800a490028a4806e0bc7e0001608005e7343dac80a408a80c01f013b384005a0801253002b9880080b0b4800460800ddb0020dc803e26e9400046080019901638c828408002ef009e2c8112089a48000679adb400240800d2d0260348026131f080048080d5770009388292080741b0046a4818008d3b400080800c5b00bc5c801e0ee13800365d44ec0006189430003c166228001e080047f02312c80180804e0b0092d4801208003594a393880520800dc900453c8006c98ad8000c0800cfb0813608008081304b00091080e829e2c0004e08001c90e8404800208004458ddde0809c09bd9a9000008800c,
  0x8004c701cb688028081edfd0010c8809208070a5000cd4803403b57400a20801ebb010fc880260800be106e5648016057570005608075d90036ac8052080106903f4808012037cd4004203fe8800240801139045e70800c08005ad2a9ac88020046a3800d29985b40042080aea700163081da03bee4015c0801af301172c8348baa5c400840958540010080568300038480842f537400922f6440000c1f3b2800040800b6f02c520800601a70c002a080153d00144080242d2c28007808013eb06fee880180800f17312eb880120cd2e4006c0c5a3c002a08483e500007880320803b590049fc804052d094004e1928580042080637f00642c80320293200066080007108000b313892d017e08c5723000018801abd1d8c003c080051702026c800a08017a5006048800c08001cdc8c58080b45105b8000c080001f08000bf0f5d01006608031090029ac8026073e680030,
  0x7f651c002a080001d07a800803c755008001605c2d4001e08004eb0177608062080585b0002bc80460800dab56e05083ec0800905001f7880ee0a3324300000c80c0080b0cf002e14800e082588500008080960bc3f5f00000481da0f6260007001e840001a08141b9001504800408008830eefec803829863c000a1af400000c4cb76800243d87200006062ea40038180b8c00b208053830032408060080138700330080aa0810bb30012dc80c404d1fc00620800a9900b7e0802a0803d75009ed4801c08004199d458c80060802b97006d08806008003590fd638804e1d49cc001810000476f423c801a0800dff005798816e080364d060764805a0806c2b0119a882ca2cc4bc053e082b4e7000078801e685d1c00861a6060001c0804273000b28801408182390007c0807008006795381a08014080b82b0028d8803a080029301206c802a180000764ba50800608015bb013f74800e08005f30211a88030,
  0x80057703904c80ea09f818d0000108162100b5c02800cae84013e080015d080016f029c7100f2091cd55000034805a085a97d000058803a5ca3b4000c080340f00c00c804204e43800aa080195b0074ec8082080028d13a31080fe08037750005e48120081156f0003d4803c081e7790002448016080009d08007eb017af10024d1a1680036080cb9f0001ec805608003c7003b50800408004450abd9880200801da7018988800a0e07b40102315cf000e4080978700b83880cc9d5750006803cb200246080007f024f2c838e14a6180020082cfd10006f8800a08018ad0dd22c800208902ed000020804008fa6000900800ce50303c0800208001cf010ae480881a10e400ae080017f00d71080f80810cd3001b20801e06e17400d2080018501a200801604afdc00140801279016dbc801c08000ad48cf3c806207a99000161401fc014c08002cf34acd4804e0835e75000070803a5ec11c001208fce80032,
  0x81b30d000748816601c1c4009008000a7033a5c80e008127070000d4802e080179b0901e081bc080e8750024a882d239d7e4001635b5a800081e863800126fb1ec002e08000290885d8801a08029e301ae3c804e080a1a50007e8800408d06a3000030807408017f50026a8812408063ef002580814a080429100279c8036082c18900018080aa0801e130317b48072080002507137881300809d9f0006d881ac0804283002d508036080121f077c84804e080854b006d78802e08000df08001af02264500f02d2c7c01080602940210079914003c01ea8c004402113c00cc08313c3000964804207910000100807bd3000ae0817c0a85bf5000008800408298490000608096080d9510078cc80e608131a10017f880480869809000118801208046b100863c80160cfdc8003c081e0490000f08008080a6df0021808070080017b08005030140a100c6080c07d0002648014a4d5b4004808071c900053c80360806e45000ef0805a080f01d0002fc803c,
  0x81ae31000d0c8022080587b02f988802c081154f0014208042080058f00734c802e31bb40006e080667300f3d4802a038f30000608001af00c14c800c08066c500baf4803608000832a4d00803a0802e5b020484806c8fae940020080259d0362d4809c085ba5f00005c80641758fc00e60a90e61000008810007c78801dcb830300174163fa8003c1c3b10001c01baf80044024e90013605e50c000e025e98015608044bf01121c8046080013906615080a40805e0700be488048220268017a0fe9b4005e080035f00ab488030080409105c508800c08016f7000b10800625a874004808001df0078b4801424a6940030080128f013bbc804008cb8c005a9a94280066080006108000bf029fad008a0800071087b58805a0810dd10005ac801e080033d028e78800c087cf990000308018080005308000671b68a1000208067df003b74807008012cd00ba3c80242433cc0014d2a93c0072,
  0x8010e7148940807e080edf5000104813808016f9007534801c08016eb0019148014080004908c03c801608026810065e88008080003b0ff0c8807007b01800568505ec000a0800371015678801a0ec594003a08019a9016a108032019d2c00c407aab4019e08005fb063ca881b00831553000048808c080013302eaf083a203c364004c08007bb018e34802c0800191080032b036b4500a036fb4c006204c2b8000a081e1f30006e48038101144010e7b3aa800220817eb50024b481021cabb0002c08884a10000f88024080017b06fc70804e3f787c0006080babf0045e8807e08060d9007904803002f63c000a31a988003c0800a8b4cc38080ae082978300011480d8c2c55c0020081aba9000104809a2d240000181aac90043a571084008a0800f170030f880520834c1b00012c837e08004bd0069a8810e08002690cec64802408000890a52948030087df1500002480aa0801cc9004a30802a,
  0x8001c122a1dc800a206d1800aa1aaacc001e080037100ec68812a08007f752b6fc802c18740c004e080ada5001ae0800a0800bfb0b9c1c802c4e5cfc0022080c3a7002d308042080175d1b00248012080135738d4c8803c080ed65001110800209a70c05c806cf6c0024080017f02475c803eb52718001008005656f4db88302199f1c00ba53222000060199c4000a132900001291164c004208831f700013880080806b11009aa8800a066d44006c1a421c003214b568001c080055d014ac0800208073ab006914804001c79400180e655c000c08004810329c48032318df0003c0f6ab8002a025bbc0274080089b09045c82060813d830014908048081cc79000140802808000131afe508020080072705575081c808011390041e081ea20c49c00060807e6b001740800608002ab00972c80500821b1700116c801c0802069002034809608000712a2bb08038,
  0x801f99009344802a080010f362de0803a08082f1000384805c0806d7b002c84805a0803f91008ec0800608146a50029d480780804bf700271480360c92c8003a083fa6900030c803050286c006e082600f00009881bc40cf10010208001f32ff9548418b3a29400c87e0bb400220ab64800260b0fa4007c08000ad09bcc4801a43733000228a1d4c024e08008bf096bb0801209eac4000a0800223009318802a052d340024044cdc000e08009f5042e2080580f4a70002408011810045788038080594b002a888004082e5cd00021080f608002f5026d6c8086350d280064080008313c290803808005653c52c0802e0840e130003fc808c04abb4004606edc0016202ef1401b2027c580234384cb00114080298f0010d88126080012508001af0a2be501aa0ba48800460abafd500000c80180801813001a4c803cd933a4000608002a5855fa8801a080013700b63c8114,
  0x8004930199c880cc083c4d9000180830eaab41400360802d3b000568803a294624001a08002f9004a50808209c9b2300000c80ae080363703b8b0806604f44c000ec5aea8000c08000610e58d080820d64ac00720800a7500220881b6089c1c900009c808008058ff01e014803a080118d007188802a07c95c0020080c575000d9c80c006e6bc001008000df16b87c809e02723800ae0800a7f048de480d05f34e4000e0808a790027a0802e7e93fc000e0802c5700a598802214817c006e0ceff8008e379074064e6943b00012060a74009808008e10019048094316284008408006bb01140c81980804799002d9c803e42f1a0002408002a104f3a8801e1abe2c007c080011901b8ac80360fc6d8000e01a1d40016080109d007dd0801a1dafc40028357c6c0008c665a400840eabb4001e02b6d8006c080c1090001c08066,
  0x80ec69005954804e0c3790056a080094d00e03c800608214910006508004080030502c598805408012b3001380800c080045d009d6880065005140048086d61f00015c80380461bc02940f8074003c2bb9ec001083dc3c00ba0e9868005002d2080028330a6800140802eeb004f10801e08000c1087c448058118cec0036080008908008c301eb890006023664000c080364d052c7480a266f4b00006a509fc001e0801aa7021768801802d8880050080085d016388809408013eb03b010819a080038bba4dfc81f20809a9d003fc8805208038e3033edc803cc053dc005a080020b3672488030080311902e84881a008086e900026880061ea9c40070080023304821c804e080006706f90080140807e6700075881b608b996300005c80fc373cdc017a080934300a18080420bc9a400280d589400060808da70005a0804e080199706d9a4801a1258d0002e21078c00ae,
  0x7f97340080080036d36f91c802e072720004e3a1d84001e0808065001cc8803c080e611000f90800c401e6800368c8a4c003608008ef64b420802a0800af10319bc80e008c63c03d810002d70303ec80763b6eb000728a0ec4003026447400aa081351d0000f8802a080340f000ca48088080149f225aec81088015340012d51140005608018c1000b8480160810963002418804a080017500cc2c8018080436902fdf480a6043188001202786401162b6df80160b03838005c0801597000ad0822605892c01b87c736c02c2080087199363080020800827a5d4ec80480800fbb03c2cc808a15d318001e57616c001c0a0a640008081ecaf0000f4807e0778e800760800f0b00252c801e03a380001e08045e30063e4803e080017b08002d701e249002e0800c8902c22c8012192fd800320805579005bc4803c02cbe4005e08001010166508002,
  0x8001cf026f988040020928001e080051501d244800e20543000600c24b0005a08103ed00028c80180800e7d3fda6c800c08003d709b294800c08006550dd62c804c79ab8c00204e139403d88e44f4021006f974002811c3c4006c64d0ac000e799270000a03248400d208002a1006828815202defc02283a354400420807f330004608058086478900003080364a0424008a0806cf50006908020108f50001c028c08001e0800281080051700b7fd000c01acc4000608b2d8004a08817b100001c805802612400300653dc003e0801607000fc8800a080a907009e34801e0854a0f000348801810bbb8000602d834004e2e8cf00048022ec0001e0800c41005064800208000ad08000b30c8481007e0d31fc00285f1744004a080110b005de0801c60ef2800187b82c8003808000298e1d6880344d80e00012,
  0x801505000d5c80bc095aa401c608e9f800260813cb5000c9480703b366400260800259006a9080480802c87016660800c02bee80030084d7d7000058803a04a13c0036212778001a02006c00b2156090001e09543fd00000c80020bccf0000c0805f7b0002788012085e901000064800c04f4a4001e08203330007608024080f409002f4881802e4068001c0800c95176a608078079ef0001806a380006008031ff015cc0802a080170f00302480020c3d7800120800ad9031ebc802410b4fc00062991b000c408002f50057a8805ad2bc3408040807de90107c480fc0599dc00080804b13003044800a08001cd0800233018b110012080007f03573c801401ad74001209f860000a08000d308003a90142d5007a04d288003c04e16000180800083067af0808a0800a81007744802404b58400841baabc003408050830017f4806003897c003e,
  0x804ce7001d3c802a433f18001c1344c0000c356a78001e080002f3876b4800e019c700040085f21f000030802008000c51ebfb080120bf54c00120804be301aa68801e5ec16c003408072770086f4804e0822e8300016880682cd9e800540489b000484000002b7e800c054080046901a918804208002dd03aafc801e08037a9002a58804e1f87dc00a218bf7800640823f5d0000f0833223b8dc0384397d3c00b4082f10d0000c4809008045af003b4480480801af3000c048078080179b006a34809c87fdac00460863adb000168800e0805539007a1480100828d1d00012c803e080013908001df07b8010010084f0fd0001208056099724002809b10c00a808001a5da2b6c800c080958100053480120368280002137f5c001c081be2d00081c80ba7f35a800426971c400360800d1301087880d20804c1b005ed4801408092750114c4811e08000e301bb1082ac0800bcb2825e88336,
  0xe21c4003e0802cff01f6d0801c0800dfd06d45880980221c8003a93a20c009c080176324ed3c8036080a3e1001dd0845208003e510458484ce03973000040886d4700004880241cb120008008001d308c620801c080011b0ae8588030080060d03da28807a080011500feec8012080015b00fbf0800c0851f250001b880485b0f580042026ac400042b671c0026080013925df50800a0801849000e4c80a2080015102218880060803f0b0010ec80025a5de8002208000e901065c80300800aed003cfc80300800a4907641c803e0f276800344adde000060800cb90047f48030080844100dc74806808039a10277e480ac080110500414c8054033e7c003606d84800080807faf011a08803c08008cb00bef0801c1176480438099338700001882d0080d8d7000198828eb74a340020080038f00a1b4808a08001a5064fa8800c0f7ae000125290e40006083ebd50000b080100202500062,
  0x8016690708d8804a1313ec00480879a510000dc8028080010d015a2c80720800c2f03f8d080320e74cc00d203344800221c4bbc009c08005ad081bf4801a0458f8000a24ac5c00860391a800220802eb10075fc802a0808fd5006cc0803e08001df0306bc8030080629500058c803410941c0032086ce87000038802808009f70d8be882dc02b35000562c491c0016213948054608c036d000024800608cca000540b1078007e0c3c2400966eb6500018080010108001150350a100080802cdb00c490801c080015d0800373011779000641190c000e5c7eb0000a080011901b66c802c14a63400100bcb2c005606d348000a08007570c0624807408602cb0001f480723fde8800040800e59014250800208194bd00049c801208003a108005bf00522900280800d03042288800e08131ed000bec801008008cb004944800e0847c0000c0925bcd000038805a23c69c0004,
  0x8004d5394230807ed15c8c01f808957fd00006c817a08004a33734d080502118d000362bea64003c341fa400044561ec002a080089b001d1080aa08001cd469d6c800c0800f2500ee64807e0806bff00294881420805197000a14816a081774f001930815408020470020b8801a2618740052087abaf0000f0800e080b735000a4c8036080142f047ae88004085260027608002abb0bc14805c0800a8b15beb480244e756400180b029400540800757093f14802e08004bd0a2fc08062a144b4002e3416a0002099caa0001c08008e1a45cc8801411ca80003c08002f91fca6880402f8ae8004204595400060800eb9020ce88054082a9eb00009080b00800e570011f0805e096e1c027008012af000fcc861a0649a000040800047113fb8800eda4df4002408006835ffa34805a080024b080025f02890100700800f070100e0805c3cf1d8003c0843d830004d0802808136fd000de0800c,
  0x8002bd008124804a0af017d000008800a186bac00ba084a5690000f080721d2d0400f0085ecd9000054853c19e1cc00e2183210003008000c108dc908014080a993003b7880842dbc2000360801faf01118c801c221c6400062d7ef0003601e45c00061df47800860ff01c001c08002810ca7c4805c08002a503f17c805a05b708016e08003b9b9068481803560cc00ba18e1e80046836c94000e3f3d70001c080013d2d7ff880cc0800425129c008024080358107aaa8806e374254000458aed4007408b081300001480700800685003dd4800808c041b0000148028080008b04f524807a6a0138003a080043f025d64803e24de0800a677934c01b203d8c802bc08031b1001920806c080337f019a288026082dc190001ac804831eebc0004087b6a900002480a408001af03debc80280440c4005619d7200010080059f31d5808048,
  0x802fc300097c801642ca980002081790f000374801e035d98004e181c1c003605eaf0007e080332500b824804e0305c800460274ec00842828dc002a08007bb8aee50800808005d1058ac0804e1250ec00540807ebb0062ec80d06f02340104080002b0604b4801e0800335126da8801208000ef1fae2480100b0d3c001467501c004008172450001bc806e02575001e02d0dd005ca0a8ebc0054099f140006087c11b000028802808259d900016880722b7f0400060815091001e7880320876afb000064801608005e72ef368803e080ff8b0002b480760800ab501cfb080020832c630000bc801c084090f00020480984729c40018080048148dcf480a60801505006528804e0800de7065a6c8024a9b624003c080316d00060c80320aefefd000008800619c04c00220802291021fa8800c020d00002a0802b1300d59c80020a6e58002432c9e0000a,
  0xd6b4e0002a37ddfc0080080008b08002090648ed00241d5a1400180938ec0006080549d000ec880f00802033000ff880fc0e7310001c022698004a081074700070c807830d994027c0802c57004c1c805208034e10034f8805c081a5690009e0803a03ab24001e0220b0006e03bf74000c56594c002e25d3a0007a08004550082dc80460800377020760826ccc9ef801a2080115903fdec802402a5f40078080018d02e1f4816213489800e63b836c005e0809f0500114080420430d4001a08006f74fee18800609e9d450000148022068868000e02d23c002408008c307aaa4802e08159130004388054cc4f5000321d749c004e08001070800269061db1005208435650001ec821002586c01100db8ec001c080427d031a0482be08010a54a6a48802608000ad05f0748024080661d00025c806406bd0c003e0803071000aa0803c0801cc9007fa88012,
  0x8008e91bd398800c080002908002ef1b7e01004e084311700003c80a2545be00092058754006a080008908000c50be06900120a8e3400060d87680032af47ac00060806ae7000788805a03c40c013e3834c804540800337d741508018080020b01a8808012080006b027d8c809c0800c310040d480ce080b3ed000b08802802f8080018080184900b4d8800605e2fc002c1a042c00660b8df801b03afa180114023cf000f608048f700d8948028062cac0006657f48002c0800f000102ee2d0000e306dc40004100004720c9dc80500805e3100052480fa0800a67142128817c08004a9049c608046210b64001401ebb4002406c34c01ea0800bf50ac05080ba085e9df00012c800e062d800274670e18004ed1d95400a20386b801fe1bf66c005050681c007008006fdc700d480140800745002df48024080138100b20c8016,
  0x100009d101a6c8020082d0010001fc80e208852c100006080d40581d8002808003050c0198816209c4bc0036581fe800560b87b27000004800a0800655003948802c8388a00072087911b00007c8010080015b080019109e755001a080813b0045b8803c47da3000bab0c1c401186b5e54035a02f0b8014408011d100b9d0801a06932c004c08013ff001344808c0826b6d0002b480420800e9500a3e8807229f7bc00240790cc0084080118300ebc480160800f0b01318880120803a6d003fe4808c8572fc00d20c4d08001204bc44005201bd20002608024fb0090ec80dc080012503762c81ec0803d0d0067a4800208006d93139c08090080023b0a83a08016040434001e0802fd10144d880200801f9700230880a28c4d8400720800dd31ff070808e1b9b1c00c29ee2d000600800043061f3080d66f819c00f806d1cc005a49f420013220bd3c0052,
  0x2a55bc0152080004708001a305e401005204653c002a080034701d8388008080189d028bb880160816f1f00054c80247fe09c0066080045d4596d8804a04862c004208006558cd02081a8083797b00015080722321f4001a8390480012089c69b000034806008012732b982c8036082225f0009688028048c18001e080e44900024c80600801dd7018e64813808010930086c4819a080e68d00354882560836f850000cc823408024a106afec801a298990008808405e30002a0800e0accac004802aa1c002a086fc6500016080160801c8b03e2a480120806fbf01bcf0800208006650211fc8012080230b0009c8801c080115f20d4b080201747700058080001d096f0080260804b770008e4802a85a7a000580802e3700093080c808293c50002e080720ef914007808006a10025f4824406f03c01be080cee7001dc8804c267b10006208018ad0744a4801c07ec84005a080071302d0008048175f5000c6,
  0xb336400140800527151dcc802808043a500051c845c080059f00a9ec80660815a4b000858803008001750104288012020994005c082529b00008c801201ae88000c0803d85004880802808008bd0089d0802642e7140154081036d0000fc816a0b0428003a118524002c080396b003acc803a08000650c1188802c0a4cbb9000010811417ac28001c330ab00036080136d164d0c801e528108006077e578000e080075709c2e4803a08016150091c880aa164cfc001e2346c800fc136c9000de03bef400f604a768007c09b2b0001e0802221010efc803c123ad400a414b0e400360cd858017a08001fd01a39c806c02a89c005208005fb135d0881ac05a3a002fa0802197010b4480b80838fcb00050480cc0800b2d0269dc801e0805945027e58801e080071f204a14801e03c570002008173170001908012085ec4000a0800a131d63b8802a,
  0x803761000cfc80fe0809e81002a10803005d4d0002208050e30134648072081d393000fd8801e08041bf00f90c804211a3d8001404ad20004001afa00056081cd8300193483421c361000de6d58bc0022106f5000180800a93009fc080240801aff017028803c0800a39036c00800808008bf00f35080600801709077db0800a049f74005c080b22d0002bc80460623b8003c08001990497a08072080011b080016f023035006c0613d4006c045c5400da08006d9020678804611d59400540810c5b00033c80780852d6b000054822e14a43800c80836a8021c0800d87001a9081f20800d210053b48216080083f002fc0805227948c000e080ed1f000800804608844c004808003b3563b8c802a08003d1929b50802404cbd800020804c2d0058ac805e09325800320247cc00460805d65015048803008039ef0010388012082c6b7000a148062906fb000289acb000006,
  0x4d37bc001604d178003e03dafc022e03961000be0800097024b7c803012609c00780ebb540014a6255c016c08391130001d480da08008ef0495b080060973ff500002c802a05ad700046071fac0012080137b00714081880b5130005204328401020800ffd05e03880785fb248022e01a01c00500829b4001ec438e0007084af80000e0800e2701793c802e0a615800d40801f9d018f20802413d3a8001e03a9f4000c267794001c088dc97000054800206c098000a080afd50042cc800801c2c402580813aed002e9c82aa0800047080004908aa2100140800b290120988040081a1230000a8806808025930175a8801608000c10a38cc8014080156700637480d0080098912ba0c803e080094f040498806408036af013290804e0d452c008c23149400040800e2100312c80c8080049d00e78c8028307e54018e0801ef7051fb88076,
  0x80e675000504803830262c00460800a49327c60800c28f24800c6080042716ef5480d208002f5044d1880322347f401e0080ed4100422c80960857780294080d55f0056e0812008167410009e08004080254b005a18803809a0b800d20830aeb0000f48004080094307c41c80069fe370006604248c00184af034002415c87c0012080501d000828805a33905400320269b000de5d6c2c00a867f18c008e080044f0124f8811a4e42b4014a2bd34000120801ff30aaf64801e06f720000e08086a70001e4803608136db000cc88078084151f0003f88040022db8007a08008f96f0cc4800a086490f000060804e080050900ca2c80440800bfb02da3c818408016970474e483b00802cdb03980c81c808006f100dd448006080067f8f9c68800608085d5000ab4803a0804bf1008148801808003cb005388802619b61c005208041f3002d18804802a8b800080800f9512e8488012,
  0xb6368c00c408114df00047480020208e8003c0aa5400016080092f28514480147c637c001c041a9c001216d7300054080483d005b38803008011ab006a3880240800199323940800c083576b00016880620d9cfc000c080285b019c6c808e08005955ce5f080060801e9504f7c4801408e900b00004c801e0801ecb004e408004d5a998002a2d0204001a0394900054094ce1500003880580800e2f008178802608071db001e14801e3522d0001608458570001bc81200806ee3005424800808012b5278cb4811e4118e805d8080560f000de8805408007c921c4c08042086ff67000154806608020fb0df0f0800a033f0c00980273040072080098f07aea880540800ce30af0608046313794000208002571a6a7080220800313080052900840d000c08139190002948036057ee800c208031d500277c81562b8ba8000c01c10000281079700012080a5530002948012080013700da588006,
  0x114124001e0e1958002208011810109d4803808002e301879c8018082ceeb00049480885a6fb4000808b430500002c8010087252f000024800c035b74001e0800dd50015908030080026bd7f0d0801a08001f3072b74802e0ead8000121ab23c00566016900078045140006a025a1c002a188118001a0388040022080035f0b6be0803209752d900002c81b0080891100050c80e2019de802240a3df004da080059f04072c80ae0209c000587b6db0001a87efd400343d3f74003608000e308001190dec7900301d9fb8001e2f0874003208019511657a880300801acf0665a88004080136d0148e08024080920300052880182a8148001808001df160a888014207a9000280811695001500804211c8d40056080250700c8f080ee0803e1d005d9c805c226bf400de019d80017413c26806d009ed780014080015b05d5f0c006,
  0x801c3303e978806408ce89f000030801e0862ec001208014bd1874108032082afb3000434807008972670000248060090cae100003c8002d404f8001eab4234003c29977c001008000a367128c8066082e9c1000438800e0800557020bb4800a422178006e301b94006a04d5f8017001bf38009c0801f7b000710801e0808f1500037c80460831d8d00079882ba080204702612c8346080061116069880ea08003d70059f480c214873000060867a2d0001ac803a080048112e6d08078033600001e08002ab0092ac80120f2ee000540396a800bc0e4880002e080692902037c8002146fe00012082351b00013c80be32298000b60841ddf0002bc803a0800a21082560808605992c00462e2ca8000608147d10000cc807a0805d67000cf8801e035f84001e0809815000190805801a2e00266086936d000044845c92c3bc0046080011502163080182f93a0003e,
  0x2c2a400840801607095d5481ec083da2900005481bc08000f108001b70248350092084cd630000b8809c09880001980a54f00034703398003601fc4400ec0800af1053f8480e408001cd2d0fd4820408084e300021480b46e4bfc00044394c40072248a000030080be8b00852080680aee5000247a79e800300a587800340802735005dc080140800a6f009cb88064209a90002008012b90e8cf08012598184005e080079d002550801422d4f800463275340012024bb8008a344acc001e083d71d00007880180801ebb009438807e76140c0018080ad5d000a74806805a1b4008e1af040001808000830ea390801e4a4894004408204cb0000ec81240a9014054213da80022601e12c00dace9f8000288c8ad0005a0c864c00063eddb000080e3420002a0800971001844803a0427f80020,
  0x801fff073438801c0800abd183480801a08083dd008d148006080d62d000140801804667000240805b2b0095388036080051b4334b480060802479046550802a080006d030be48010093264700000c802c0803fcd000e54800608011d701ee18800c044660003a08006f105ba34800c08004630082148002335110000c038f0800401b8b9800021440ec009008055c900070c806063318400b2195e70002a0897b8b0000b4806201c5b8000608017950029b4801e08008290029b08028bd0cc0000808001bb01ea9080060801c8b00aebc8052482880002008c3e890000408066081101d0000f481a80815b23000ad484fa080017b0619708028217920002a08078ad000abc803208011390d749880dc4cf41000080438e0001008009ef01f740808c024b38000c082e32d000050804606831c001408000d30b33bc805408030bf0055248042080e653001e5080780801bd10049c080342625480012,
  0xacd77803fc09b490003c04be580062080120d0be94c801e080289f00b1f880181ed65800a823fee80016bb57d40014611f8c0028086c82100005480360801c3d1633088032080060d01d044802236d560001a0cdaef5000004800a080159b006ca8803824ae0800120800cf71ae264805a080040701e590806c,
]

theorem S0 : RSFrame.seg 52065170000000 52065170997352 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400510400114510504514400114110500514414114514104514554154555105155545105555505155154155555505545545155555515545515555555555145555555555555555555555555555555554555555555555555555555545555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065169991808 0x0 D0 7614 = true := by decide +kernel

theorem F : RSFrame.finOK 52065170000000 52065171000000 52065170997352 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400510400114510504514400114110500514414114514104514554154555105155545105555505155154155555505545545155555515545515555555555145555555555555555555555555555555554555555555555555555555545555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065170 * 1000000 ≤ n → n < 52065171 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065170000000 52065169991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065170 <= b) (hhi : b < 52065171) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065170 52065171 RSData.cov b hb hlo hhi
