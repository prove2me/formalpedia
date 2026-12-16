-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065140
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:31:57.501575+00:00
-- url     : https://prove2.me/submissions/a911ce16-6a26-4f3c-beaa-a5a2541fdefc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065140. Every even n in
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
  0x8000e908002ef02a06d007a08027950376008078026050008808020b9040800811c08473cf0000b880240802d43044a8080be089094700006c800c08001a300acbc80088c6614000622be5000460206940032150920001c080219707eac880482e8378004a08001f72f581c80108ddeb40072080149900dc80807a02f92c001c0dc254002c04c6cc06de3785c000e8080413b014970802a080254f002cf4805a0b14c80012080514700152480920801d890045e080181390d000160800fa300171c800608000673070c8802c50b8e00096049e7c0022106a100060250830004a243b6c001e57bae0000408064430014e8802008028ed00096880729c7acc004602a0180056208b4400280809cd90044648018036a8c000c6a791c00200800133015b0c8046080618b000b28802042591800100801b730025f8803c04a4c01564,
  0x282b58008c13cc400082080132d02136c801e101280008008000497cc18080ae08038dd059aa4804002b0140060025164015863d4fc002e0800b47011fb8802629b4fc0034b778e400a808011474be67c80b0082b20100007c853203207000e6071074002808000c129a3cc800c08005ab004fec80c227539800061b7664001608015c50a7460801eb6a89400147b59ec000a5aa30800480a8ca80044118bd000062b4e9c000408240f700027c801e082f94b000840801e0801591006d44811a0510f000180422a0001408038e1019a4880367e82dc004808000b51c5cf480060803d6f0075d0803c0800e2f076e0880522d88140128080ab070002148090080085300d61c810c54261c0248774bfc0010080161325326c80d4081f7db000fc4801c08002590239c48026b00b70005ec6eebc00141e2c14010c,
  0x8066d100034880d20800133129e0480c62cf028019412f140010c0d216800260803b9f0238b4804808001c900e98480762b0ce0008c04a09802f40826ab90004a0807804ccf00030080050913db10801c08084af000438802a08000a3080018d25f34500660809e170005588042080374504248c80180802ba30407c480563aef58001c08000ad677d6080422d6c6c000e1df800000408001f71352e8803210599400240fe92c011802e71c0024d0941c00a80800cb5195c9c815c0814021000654812c02c0c400329929b000120c5f3c003408075a100ec7c800e203198000406daa000a4080285d00275880ca08016970d3c4480c2080024115bf0083e2082c3090000cc801a024bc8000a080413f005f94802a081e45d0005a0802c7a4a78003608191ad0008ec802402d7540150049714003a20bc80000c87d188000e6fdfb4003a,
  0x80486b00bd6480ca0f19c8008a0498fc000cc91134000208003fd080063d0067790012080004f08000b5050add001c115524002c0802fcf01105480060800a57005ea88060080f66100012880880eedb800bc121ea0006008007571142e0802e08028c1023604802c03613400121460a80006085939b00002c8298692e8c011608026830227e0804e2710fc00e80804c1b000a1480a2955170001a074e540016080023901059080a42525480006080abf500051480401dc9f40006194f10000e1e3ecc00120982d6700001083340804859003e88800c080177b0251d0801a3b72fc000a0802b270368588018080ca5500019880380843abf0000c8803c17e99000460802bcd01296c808008016d31c4234806608d7ac500002880782d219800160ef61c0002900ec80078080062f041c688130303258003e0efa74001808007510021dc804c2693dc0096,
  0x4784c001e0805035000ed88046080011b010be48020080a0b5000784805808000a301caac8026080023b28dcb080dc021618001e08005cb04d604802a291af80048080340f0013f88020aeb12800d008013af02770884b6215904002a081f229000078822808a9e49000018802a0cf9e4001208092030006f0800807ec20006608bd0e900001c803a01bc60007a08019a90009ac80245ba5c4008808026350084b4801a080536300bc20802a5a156400061f76c0005408325630002c880060801d9f00266c80240801583001124808a1bcaf00030155db0028005c670006c4a8ed8000204964c002808000350dfdf4802c0c4c6c001e08008690f4910802808041ef0057c0801808011c33794d0814c0a1608025019de38012c01ad0001aa0800287447a2c80a2080609d000ca88062081645d000ddc800655d158001e081d4010007c480060804b650203f08012,
  0x5da33001b608003df080043f012bed001608920f5000108834417bb7003421a1e6c00580800e6b01bd8c80025f9f78012008042970005788022080549d0087cc807e02b9f8004e0837ba100005480207e5be40016041e50003808005171551408006c118f4001c0800af300d0148030080020908002a1068ed50012033a38003808000e9a976488018083a48900008880400800869036138801e080011964a694818809a3cc010e055c9000d8080543b0125c081361957bc002c080097704459480be08007b512f30080180801f010e0190815e5ee604043c0801af3000bac803c08d1ec0026080038b09b078801821cec80004080049d32e6e0803c04150800189e96580012029a54006e08034bb000de880463512f4004e9d581000fe0800e7d126364805a08020ff00722080700333c0001808005774a6e50807e0216fc00620801fa5005270804226cca4000c,
  0x8004190ca88881740800755007810825808008cbb055808118bef1d0001a0b8cf4000c03c6140024080728f0004cc80be138b4000200800d0f012700808a080415900038c808e08000b308000e5211a110002080582b005914801c08001af2db2d480261ad298003602d5440034080a291007c44800854b3bc000a08007ed021e108042080013d14bc44801418000292a256c805ebc6ec800fc67ad30010208000971592c48132517ff805b80801a3f002658800209c1c4001e08001cd033728801e0c118c000408001df04953c808c0800f59002a748018080217d083e54810c080100306c3cc801411aea40018608a6400120ac74e5000008801c4288800026080166d03d9f48016a3cb18005008009c7003458807808003b9162178804008004490088f8800808b3480012022754001802863c004c08001b1080047f00f6cd002c081bc7100040c80220e4d20002a080055d004d94803e,
  0x204fbc0022257058003e08008a5003f94804660e7f00042524b44002608028df001c60802208362110007ec8048080ad81000e94805408000c501967480329742c0009c0432b80004080006708000c7d7ee01001808001a333ebb080060861fc004215a8c00044035f68003a398d8400cc60d35c005414c82c0014080195b005554801015a6d4001a0804273000398809008001b100875880540fae40002e0622a400c630cdf8068608018df07cc3c80460820e79000cc0806c08005db005a78801405a8c0000a0800d3f014d0c803ea44230000c03a5b8006c080022d02e0c0800a02d2ac00240802fa5003dbc800ea36aa8006c4968d0001237acec00460817d19000840801a080045d0754648018120454002e080034700750080500811c5d0001608054100010f0cbbe880ac04e2a000666b5aac013277d330020c,
  0x80185500e02080a001dfa0002008105e3000260846e0801e130ef9bc80181ad284021008006411176dc80ae08018b90037d880b26d9464002611d4d800341518c0006608070c3002a9c807e246cd8000207811c009c08001150907348046080008905f130801808029ed09708080126ed69c002c2b452400fa14d210000608005b313653c805c080335b012fbc8012122708001c0800b991621b080b409fc29d000018803608007458054dc823c080c1bd005d9483ba0800067080016116ea71020a083482f00035c8034082548d0006e4801a54a78000100800af3013da08044361ec8002801ad48008c08003470f2f50801008001750122d080f040b27000066cc414001808016ed02496c802a08005cf051ae08032436034000a0824727000258803204cbbc005e7a00b8000e24c704007008052b100047482760b2b6000e00802b3f0011e08150080f7b100050082e2,
  0x16219000ae08fa7402ca08003970063e0858e61d7c4000408000d3080014b05004d001e08032f3017d00807a0804e1d004f4c80520800481004098802401f9e000180800eb7028e30801e5004e4001a08baac3000080805204608c0002682c28008e08008bf25d994806202984800603546f800240816e2b0000d0800408003731d4468800608001b702418c80124dcef800e41c467000e625077402b6080014b0348a882cc69fe60001c0801b7f009fa8802a245d9c000e0801ead001898801c08c7c000420800d6920b9a4800c0800617004bb4803e08048ef0006988010953ec8000209c25c00460800199024f18805a6fe94c00a8080076d02c604801a09a64000be08001750642b480420a8fc000a442d7f80058069c780044082b4470006408048080438d000d90803008064c100b27080180879e0006a0800277237b3480860839e0b0004408030,
  0x1889a0006008000fb080073700f8a1006606fcfc000c396b040074709e3400420a123000d80801aad008660817e95c2a400320801b4f00dc408030080399500e1a080663ff9ec003003d75c005208000290acb90807a26acf400ba08016af037c58802208019b100f48c8006026a4800482648e8003840a4f800160802cef0925a4803608001e73e61c080ae08037f103bd5484be068018004c08006d30106b0802c06d198001c0800f1700a8c08018026a900116099a6c000a03a470018c0800463026988803808eceb500003880300814077000158808a034904000c073cac000a1ad6a8000883786800a2047ef4002e08008dd0042a8805c023140000c080092b00ca1880064d8c24002e7da0c0001808023bf000750802a1000059170f34801e0800a8505a0008086066b3c0076074e0800080804dd70008988054,
  0xfcb1c01020806b590079508074080bf7b006b78806619ebb4001e58000028b034ec00c19a9a80030080c691000fc8801e29147c00be08000a308000df4bc2110020088fd000b2080013303f00c8008074cbc0022080612d023ec8803e57629c009a080040760d8d8806008001a52543b8801a080a229006f048028091199700003c8002080009d08008dd01a4e1000608069890004348006085a5a10002188030080093501bc98809c02389000600a88b0005e06c03c002c5d9214001c0803c110016bc80c00888625000024815608062830026888260080074f749a98806403e5b000b0107a10005a019b44002268dc7800d40431f0025ec68c840174084764b0000d48030080006d08000c1069e750076041b80000c08000616a51f8800e0802f4100277c801e0802135005bd0802e080008901ee4c800c0442bc00482394540024020184003c0800b510546b4807a08001c105db1882bc,
  0x804e5f00f77480a40809d400282482ec004e0800e2f17ba1080121cfe3c004a275048005208000e3033b4c8042060630014c7ca8b800061237cc002a0800df3039d28800a081f03d0014dc800c081d521000e3480020842e3b0000688024080042502f300807008013430502e080f20821a6700023c8100080006706d34480aa0805aa900804880581486c80098080d8a1001888804e08006470031f4818c042754026a0854bfb000080807801b9b00052080032900f2f480569e9bc0003a088bc670000548060080cd5b00018c80c6080006b080008962ce81001e086f76f0000cc80020950c0003a07b51c0008163064001c0800d017fdb748002080127d01bf80808e01df1c0030086421d00003c802a6be6b00008080284901b7608064ad04a800622bbba402020fea3002ae080398b00bbb4801e0802a83013b88800ac25ddc0090080279b0cf1a4804e7339f801da,
  0x3ae7800060801645001ca480325f018800063eed74001c0802065038db480020802ab905b4f080480801b7f0247a080106aa340001e0800eef02f5ec80060800043080005303a6090038181f28005a080eed5002e0480de09e39800d007393804f8081a663001b18800208036d1002c4480048b79ac000240ee080018618a18001c04e030008c7365f800ca7ef3b401ac0805aef01b64480a00807c730002dc80603987cc0042080087102e788801a080b8f7003d54802208116a5001170800e02e4ec001601b5580062081aef10014bc80cc17bcac008430ec84002e3956e80054a4f3a00032080655f00043480180802975001b4c802e080b9630001b0804ea06d0400f608002ef01e01883b604af3c001e080007f08000890329c10048080059305bbd080580820cd7001080801a08006fd8b5c8c801208021fb036ce8803c75bdd0006c045998012a,
  0xcc2a0005c08026d500d4688046080004f06e1b4800608003d100681080669f79ec008008010693bc2848226080269b000ac8804e02814c000225bfe800301cfd38003408038cf0006908054082b5d70005e8800e08fed8900001c818c44c58400dc080127306db248036236670001a225acc000408004190e41bc8050080031d009b9c80be0c7c3800360800f4f0013bc812e1301b00064299868015208003978ebc1c806c0801f1b022aec800427a5e4001808001c150ce74807a293740004e0802b550495448028080e0710026dc80744f2124000a0804f1900178880060811dad001a04808c080006d0c6a8480c6330c38005210000354a022c80aa0805b3d00145083844970c800220801faf03bd9c8018098f4c000608052ff0064988060084d9e100007880260815d57003274804c086394700006c814a0ea0f0026a407e44007a2ac9c8001e08304af0001fc8022,
  0x80072760f298812c2b73c000f001c160001c08003df06d908802a10442400b40800ad91308e4801e2d78f0000c0804561005f8880020801a4d00191c80584aa78c001408c144d0000748016042c3000241fb3780018080035905d79880120d3e24004e0d2e88000c0803be3005f4080121a9a3c00120988291000018802a08c6f4000214f7a0010e080d0850001b481de08096a1001ba880300b5a28000208045ad0042a4802208004253460e0801208006d3032afc80ec15132400dc084bc4007a1b45b801ae037c44017a080642b002298803824c3380028080015b071a78800e044b54003c08017f5001eac803408065110015548018082d00d0001ec812c34409400187fd004002a08006850049208062080150b00db1c80840805245023384822e0809d5500051881686fe4080084792ca0006c0800137102388808808019fd04a028806c,
  0xcb66b8009e0271240006080026b36838080a28186fc008208000611a0dd88084080067f0bd810802608010af00c0948016031638000cc566a0001a0e93cc00340d1a8400780810b9b00015c801a080a4c50002e082f231560c005c0826f810000ac83165cc5680158080d483000568801008058a9000468803c4cd730001a383b64003008f41b700004c802210b348003c080033501b18080500804945006aa08094080260f0c1188801202e6a4003e0878c5500002880c0035c9800120802e0101061c805e0885d800a808006b9042048800c673830004e08007510025a4801401d4bc000a08007e10103f8809808060f5002f3880880802a6d0151f881e20c4cdc01ae0800b231c9428805608f3e0f00004c800c08000c75c90cc805208040db001b90807e0d0fec0006085b56500013880305dddb80014a6936000480af63002704cdf30000c,
  0x41cbc008a0818d730015588010080248508f05880600800047505668800c5af6c000e40800dc90016f8800c080092b07cf20803e02242400362d8c38007e08030c703242c82b684f9f0000e088a5c300002c811e080084142b478802a080010703c294806e082e62d000118800aa0f1f4005a2439c0002c026498004604ac4c00180801169004c74802020a4f40016080095f8232c0804408000ef02bb38819c080a2a900630080ec44124800420800295008b5480825bc320005a206a6c000804e16400640217a4006208000e3080033d03a751003408aed6f00001880bc0800035c83890813e03eadc02f2c1b8100014b4c86800340800043080011905dd810054080181d002d48800202ce84000a0d2b400084080357b0385f8804e16667402fc0812d0d0005fc807c03e70c0002157a98001624089400aa8eb8c800582e30380018,
  0x2a37c004c080c595002b5c803008005cb96d6d480060800e2111af18800608037d5049f5c809603af2000200ab2e00046080015b5f36f481380844ec70001748204080021d08002e30080ad01e208a9f1300005883f40801993074670806e6cd51c00062d3188000a08011c50b7a5c802a084a3e30002a080061f54ec0032081fa6b00007080360eee640024084e9dd00011c80ac1437b4006808131dd00020c80045e386c00180a3fbc00320807af5000328800a08065a1003d14801a0348d000180a5d00003c03c778015cb4721002020800acf001e6c8060871b6c006608008cb1f5b408066080292101a814817c07e73c0018080033506a564807006a91400da04eff8000608006bb0021f480280a6fec00a808000592f9d8480b40803059025d1c80087487cc002a0800757003ec080a608000df05b6ec803608017e100634880d2b30e2c023c0817cdb000bec8150,
  0x800e3b003c04801c082ad490008f480020800cc73f570880402727780036080006b0314c4820a2d59b8001408016d3000fd0820e080164f005064852a080068300790080841b4b68001008000a3051d38801e333bdc00121bf8b8004a083a85300014c800a08001753eae10801a1158ec000c01ddbc008a080011904e650800c08000a706cbd8801e0b72b4002247d7080018608a78005608003cb00c01480460ba0f0000e0801d5d0284b480a215bcb0001c08023ad0006488126027594002006aeec00d6080027700af2081b8125fb0000c029f68033c080def10031a082a0080148d0065e080fc048a48001008011a1002958802c08006fb070250801c9622380048266c28000c058bf00024080024b0205f8802a080fd670002ac8024078ffc003e08535d5000050802a03797c001208007db80739880181881c8006a4b2ea4002c,
  0x8018350c33fc825208000b32f0d6081c855eab0008c083befd0000c8800c080042509c260802e0804c0100078c80020801ff305bb80807008098cf00066081c408010af22731881f00883f8f000078800c02e32000aa08446210001fc801e0803fcd0004d0805a08017d50027f4804e1d90c0001808123d9000ef0804601d604001483333c00241a3fec00a029f9640066091d2800127b636c006816874c00280800445006c9c807465dc0401240800fd30c030c804e0800301061c3880a2a7e83c001a08003cb118880806a0ac11c0062080011b020d88805808075fb0009d88030098424700001884c8020d4801f251741c000843b79c00480803c850011e4800a08000c1080033b01f5910002080058f00499c803a08000fb10c9f8800845f84800180348b80006082b60d000094808463e3a400300804cf300c82480040805c6f006174801405f434007803b03c0048,
  0x8007ed61adf080b6080dd570002cc801201e820001e0801d890017d480cc02e17400360801279022de0801008002e70057c080860802069001d6c807e0800e8f017a3882d60364ac02a65156c0002414d4480012082d1ff000164802e073d28007e08000e5080015d034c2d004e0800151080023300ba61006e878554010c08005d51c1d6c802c37b37c006a080005308002d70a17c1018808f7f9100001080a003fb700042a76f7c00020800481047d88801c08003fb00ce10802c4ada78003a0801eef0db72c800e979fe8000a080455500804c807208009fd1a2bf0804808008f503d2c080c2081f1d7000eb480d255d1e800e409868dd00001082e20333ec01540800595006a2c808404db74000c0802e9704c0d48024080025f04a394804408000c1153f94801652da7800aa6f6a1c00040800cb50050ac804a0801a050036b8804608019a900f4bc800e080704f0088d08006042b5c003c07bacc0034,
  0x476b3401a408008230034e481ec08070510007fc801e0916519000040800a07b41400201d1524003a323658003e397cc4002e08002572945a0803c08001a3080069d0125e9001e19baa4000c21bf7c000c080710500069c801208015490376c880120800b9300f99c8014080445300f334805809b5d400cc01d82c001e08001e71517b881d608c42bf00002c824c42502c000408020290010bc800608005f30031b0803e0800ae50d28ec804c08022090aeffc80420bdc7800127675d4001e078a9800f20ca244002208103490008d0800208145d9000424803008006ad01e704804246b8c800dc08095090115b0801e08003fb064b248050032a94022e0a180fb000008816008529eb0001f8816208049450018b480b0071fb4005808006d900939c80748b39fc0004118a0400fc03540c00d80802f510138e480020801051000dd880a008121750003188006022b6c0066,
  0xae371c00a208001a5009c688144080353b0006508186080416b0072bc802808013ed03360c80360933a5900001880020d3b940076087a6d7000048800c5ace4000d235bd9400c60806b7500e49080b0bf9c9001c8080569b00d52081d8070ef0001a0387c40018089b3bd00004c80484afffc0012080089f001d08801e080836f00a69c801ca72434000c01ef8400124e5e080030080f88002c080020901427080ac08bc0bf000048827e080d03d0022b4804614a63000de01a8bc006808010c9000d9c805e76e0d800120808209006d7480de080074f0040f8801a0319dc00108b8d4400140800c1100179c804008732770000fc80060847b2d000420807408011f5021ae8801808000e908001850366e9000a080011500f624800808563950002a48082b01720000298fe64001006057c0068062884004e1525f000d8135760030c0cf7780156,
  0x801b2f0064d480567fd8a80034332bb0000c08049df002bf8807408072e3001c90802a05bcfc05021297f80074080022303cd9080342ff7d80068080b65f000e08801c0801cf3001e608008080138b03449080663d4174010c080002908001b76d1e7500e0080089b008e0480ea415178000a9cc90c007e080078d1d56388054080026b0089a0800208008a58eff1c802203082800060813c25000924803e2c5f30009408009070034f88018080b839006a0880ae0800713032e448002080c1970007a880340e68b0004e0802c350c4a7c80440800115080014b0215cd00a60805dc7007e008150080552b000d20810808014bd00657080387482e00004080496d00046881400800fd12e58c880060801c8d0a0eec81f21d14b800f40b5f80022e056e1400080807267000ed480a001d5a4003610a358004808007b5054798801a08000590604b4800a0800251043170800208004cf1d57fc8012086511d00002880c6,
  0x59589401a4080546b0009c48190080009d08000bf02dec500020803b1b024a8880280ef958005a080625301886480120800e21003cf0803e0804eb501f6c4801208029ab0012708016080047f0ef2d4801208000ef08008e1013b0100a40800d2b090568801c080051b09378080120800469061b8480120808c99004428808c080013301096080ea08032b30018d4806008077ef00cafc80161b4fe0002a0810159002ab4802608000fb145dc0801c080008901e918807a14290400160800a85308448821802cbe8010607e75c00d2080010d0433c882c4080006d088800808412dc980036d7388c000612048000140247e8003a09db9a500000c801808014b101debc8012177870002c03993800060800fb50021d480122d8b58007e080e761000164819031e54c0086080146b0090a0803602d9ac00160dc0380038020d28004e3b5fe400a2081012f0002f8801c0806647001140800208001751c50d480ac,
  0x8137f5002184822e849498004a080bb9d0066d480465c8db8001a060d3c001808019490ef2c4802e080c3b50024d880420803145000f84802c08002a5030ecc804211dbc8001e080146f000e3c802e0767a0003c392cb8005001e5c80016b7420c00da0801e4900f5c882b009a8a5d00001883a8082d2800720800407587bec805008002570178dc803c0801cf9045c8c80061f80d0007808001df780d00809405a468005a08028bd0044048014080119b006f1c80120804efb002fa8802808266570009d8800c08007eb00a2f0808a08046430033cc8020080064900edac8046080025f152df080140388e8000608055c9003ecc80480801b37010a54809a18ecb80062081ff2b0000c4804601a9e800621328ec00843b5a3c00664bf47000a08c16f0010808004c7010920802c0a6f03b000008804e08005ad0033a4805e122e50017004d0f0026a0845db10000dc803c,
  0x80044902acb480bc0e0d4400cc07c05400401000025080002909fe05402408032b707a73c801e08005111ce8408080093103f00004080de20abb4000408002bd8a786c802a08006f137a6b880621031fc00a27428e003e80a5c30011008005b3003710806008047bf01ea30800a08000b30a75ec8036080042517e410800806f0e0002202652c0006470e500048080010f08001cd028f81009c6c62e8002c0801a3f00397080280801ab10017a0805a0800f4700563480600b5ac402a21ad4d800340800c9d114d80801a081047b000a6480ae02fd7000a00d2b70002413b078004e080010f080017f0bee85000cafca940020033134002a0365e002b008016390114c0811608b39ab00001480900706dc00060315380036080125f36652c802208006d34cd29880780803b9f019bd880a4080359b021b808070080c0ef0092a0818e19d014002402b5440016061350001e,
  0x4857000440bef7800a008ba62500007880c208001df00adcc800a06a710002c080ac5b001a98805a08077d5000bbc80840800761a2ca248016080038b022f508078028200000808016ed009830806c0800c890030f8809a0225540686080033700a648802a0804e37005aec808808007eb003a5c8036080011b071928803c0803bb90007b080626f1994000608048a1000ac0800408004fd756a388012081c7b10016bc800e02b8e80006080f047006b6c808208001c9008d1880540800d853f59408014168cb800062056ac001e0eed9000460d69d400a40505c4001208189bf0002d8801008106d9005298805607520c001c083578b00009c80485818a40018080003d08000ad104bed00187f7f64007ea52d4800fc080064d81c450806e27ce140030237d1c005e8db7a8000c0800409024c608012080219500d98c803c08003351e85748002081e36d000a4080060977d40070,
  0x179264004c08001bb504504801e08001b1080021d015eb900301700b800120801f4901e0b4805a08001f3041af080781000011714e4080181c58100012080179505fff4808c080d12d00016c80121599b0003a0816f13000954800608001df52e8d0800e0a133c008215411000360804a8f0016a481ca08000b308002930176b101f80800355030c20803c0881b99000038802813f698015201ee44003a12f0c0002a04dc0400088bee6c001e08008830073a08064080023300f618800e080048107c454801e0800ed118ac0080041b3fa800ae0800b6500144c801499c41c0010080894d0002c4801808034c90004bc801e08f7e470000188060080955d004ed881760266d4010c5bad2400fe0635c802d4125280000c04b8e800200802e25000ab880342016c00074080aec50039f8807208054fd000b6c800403066c00060801cf902ffa08012081ff190002c480740b9af270000048022,
  0x86055300009c83de0460680002911d4c00be897a3800140801d750019f0800c08010210ac2e8802a080f4630013e4803c0801597271b8c813c29b38c002a0800035063c0081340865a8f00011880120802141006ab4800c08e2025000014800a028938004e0900fc00600635ac000617d360017051830000b44186180016023f64001401f75c003c054844016032fa0c007a8c199804020818f250000dc80a20804e3d00c6d080e208003b30099e4804a08374930003c88016080109302472c805a180108002c03964000180806065004cf080122ba14c000a085fba3000258801e0851bc30000b4800c0803eef001d04809c081d1770009e4805c0423ec002808019cf001374803008086d700129c800c0d706400e635930000ca02175c01d60800b8d0649c08052059ff4000805da4c001e08072fd002a70800c082204f000338837e,
  0x80058100f19c800a0801087001bf080120802a5f01467c80660280e0002a0dece4002404d274002a925dd00024081972f0000d880320801697021a3c813808917a5000064800a04d1c0014c01ae88003a05b0a4037408001cf429f2c80e28e58280138d2ae180008080098f008458801208029e3002c8c802808fafb1000024801e080095513699880540801f39028cb080329d82d401000fa3ec008c0800cb906ae94803c0800ed5087ca480160800943105450805408000e34ccf3880304a8608009e08006bb041b048202080c881001d58808c566e70010208024d90008b4813c026c0400746b251c0024082ad21000064803a0808b57000db081a03d3e500088081a1770003c08080107440002e080032b02b7ac805a0865eb10000908042080eaeb003ad480da71d7d8000aa435d4001e0f23e800681faf38001606ac2c003c28434c0090,
  0x80011901782c803208003f100514080be12deb4005a0835acb0000f080e60485440040080120d04361480b40800bb939a1948360080239500513c8228080022d00828c800e08004a97a167080063001c40064080900d00021c801406d0c4003026d5b4009c08e74df00002c8058080032b092ba480c60800f310c7ce0803e08001df3b0dd4804e081237f0022d880706703c800300800bfb00151880207e2108003005dc28002a487c4c000a57a2000050101fe0005a0cbd34b000004800a080002f080003d1b38b900440800f67370af08036031624009a080a3f1000b10802a0805c770015cc80080b7d8400a20800305851a3881262e603c007c083aed3000084801808000c7080019110c645002608001070800223015c9906d81a1a880006084726d0000bc801808002f50b7f7c802a0802c0900a1d8800408793c30000c0803c549e28003c1e4ef00050080146f029cf0802e0804513002c64805a0bb7a0009e,
  0x81f57900014c801626b1e8003c02bad00014021538001008006d3003048806c9853b0001a0804bcb017614801008001fd5a5e74802a080015b00d2a88146080098f4d6bac80a22cd418004003ab48042c01cc20001e63c53400020801145001420800607a29c002808016eb028c448084306d2c009c0808963007e0c82220f7b000044030bf8001e08392630005e48024080980900643480060816f2d0001d880780802e07003178802408002f9080035f00b9f101f6204f6c00da0304d0008a08011ab0035e48010d1dbc40012048ac8000214ad3c00b4c2f8dc007e0abc7000720796fc006408151b5001ddc8170095ecc001009c4bc002a032eb0002a14f454003207cc8800d808a4b8007e08d9efb00005c812009b8ce100001c804608000590a09e0c0200814a2900112080100801ab9000b40801208016d925817480fc,
  0x8005fb181b5482067b449800480800fd3001dd8801608021f10b847c805c01b344000a0802ea300432080120800d130b1dec802a080125f008ce8804a199d8c0088080047f003b1c80b001c444005408003d715334c811808011c30d128c801e0d0770014008006f71898f080600804c1b000370816602a414003c0800af102a504807224c5b800b4a91580001408007db001e08801248c8bc000c17060c0052080033b0a090880360824940096080064d24e5208420080022d080026b0172e100440902c1100003880420800cfb08f37480be080aee300274880140405500004091a580014080005904f6c08006080977f00b944805a08022db105500801019b8a0003c08283d50002b8800ec427e4016808017ff018ebc81080807be9002bf480c6118820002a0800e21026d7480ca08182e10004f88012907bcc000c7cd7b4001208009590020e880080808785004498800c080177b0e7190801e,
  0x80074f00e40c809808007f7301f7c803c08500950000bc813c023874005a158a0001a0083e7e900004080f401b528000c057e4000021bbc74003a17b7b8002a08007ed53d594809808002cf1394b480be08031b100064882c00801ba7000ba8825808081430003b880640802c3501fdd08002a461a4000a04792800020802afb007c7c80823c4ad000b4080076100ab7880f8080079f0021e8800c080161300f2c0803a03465c0002080083300e8b880420800d3f22e9ac80480801e9504004c813802f74400dc08000b308003130a51bd002a08000bf046818800e0800c115c4c2c805204e13800ae08003f1110304821208010250040b880580814c11000468822e0521ac00180845857000054809e0800a31274f00805208052eb00033c80560800043080011512769100780800f5300104080120841a610001ac800a08001077b5298800255a17c011a0800065093d3080120317cc000c080064d0c5dc4804c08057d30227c48084,
  0x9ddcc002e72ace0043205bd040036091afaf000030801e02bb3c0006089dc7f000018801a07420c005a0254e00094080202705590880420807bef005f7c800e0800ed113a548801847058800a808003fb05ecb88072b315e4006a0801a7d0569a080b40810229001f6880020801b470248b480061c5418004804355800841a5e10004e080040f01421c81c608001f30368b8807408000e902b0c080180800511062f308004066ac8000e044014003018a1b400040cc69c00140804fff026c2c800608141d30001908030080046900781080480537a000222c916c00421bedd8005a080f76900056480205c42ec0024080061f0248448024317d1401440d702c033a08004ff02de58801a080007f2a673c8016cfddb8005c0801f99010a0080300800ae50022a080a008587630000608038062ab000100de8d0004ac6cfc40034,
  0xe1ba000aa1ca48c00480a8284002e08012b50587a08032080018d194b648016028dd0006c080065316ff0880c603531c028a08005270479a8802403a5b001b4080039703df68819e0800151052614816e0873a8d0000f0802004f850004e0a6144008e080064d22363880440806dc10153108028080754d003fc0801402352800340800407009ed0805a0b86a4000c086780d000024805008322e100032c800a03ef7000321410d400720799b801f8080009d38418881b014ef1802e2080353b01e12480520756f001344ca4e800d82808b800249e28500040242df000064202dc00300801567003d8c80060823123000c488066059ed4000e080069d002290805808005d102d240803808159c10001108048029a400012052d54000a038d7800241cefc0012608055790002f4802ac36360011a080006d023c7c8098,
  0x81846700010c800a081bee7000cf0807887d2c00036053fdc000c4a15c40026080291101b8b08024141548000c0805d47002f30804e09b02400ca0800265438d208072065154019a2cb88800dc35d15000aa0336dc00100b958c023c4367e4029e510a08006e14381c00480801e0b001e4c803611b3d00040080d8bf003d50800c0f5238002c01c0a0006601da4c002208003353322b08012080143300746480240d26e4003e08096650004d881c00809e870003a8803c085814d000030802a08065fb01980c804a02388800600ed4b80058080a93700d578806e3c185c00f4090bc40044080a74d009ca483dc0a1afc0038080015b00b614809a080993d0001b080023c9d94009a1e6528000620b854001839d3a40012080121d02ae288012a1d8940002080368b001d308012080ae490003348016,
  0xb94eb50000048186080065300eea8805408000e918f700823a7871ec006a0808a230002b8805c037f0000041919e80008080e4170000f880120800b033073ac80644dbd04000861e484001616f440002a3d9b0c0006080041902022080184af5500098711a00006a1e00b4005a0800449009498800c427260006c08001613ad478801e69b964008c4aeda400220800f4303015082fc0800b650f6538833003249800a80710f800280284580026080134900a424805802220c000e4c066000580800167060f9080320844e750002bc80c6d80dc000de080058f059dbc802808001df08006170095c5001408030d102df14800c0538940012083fc83000050800408000c51ef558802408001f3201480808a2d2a3c000c08020c300fe4c802a0802c0f00a800854e29327c00348b4f7c004217afa8001808008e101f4588012021cb40170,
  0x81c4890000f0800c080a987001818800248dc340024d472cc00cc0801cf900349c800a080253d0a7dc080243e2b78001808006d9002fe8801405036000060807dad00790480042261c4005412ae3c0024540c0c0026051070001201f0cc005a0801ce101cd68804e081c05100009487da080263f00b9688028081f6f9000d0880180341b800020800c0b00a8c4801208000a3080026511ed81001681b31c00240802f0b00af14800e081fcd30006d0800a0801e950011c4803205f18800b803a3f80006b06214001a0800dc9004b28800408003550800359017041004239d44c0018080118300132c802c0a9714007c0564e4006004df7c003e080026908002d702af81003c080048b1cfa488046084119100003c801207c188001410b6b0000a08011050011ac800c08213af0000b4809618e2c800b4578eb000f8080067f0042808048081300f0014f0807803340002a6,
  0x80031d0c5490805a45de540018080015d015e4c80182a126c003e08007f70033e0805e02d57c0050080313900853c805402f78c007e35dca002800800e7d3b1060819e04aea4003c03015c00140d7e340070081397b00056480c80804f07000a64830401ab7400020808be10003688022080c757000624803c0809e1700270c8038080b7f5004264800a08007cfba0438806808000c73a9178801867e2c800060ac16c0064080033700cfcc801a071240009a152604000c05ba0400080811081002cd4805a2624500018080132700b48080160800bfb00699c800868538401567519e8012093a3d80286783f24003208003df06a9e8801e02896c00400802755018e7c80440975c8d00001480227cb42000ea1b102c000c08300a30002948048080025f0165b480da2a5b70023204fa34000c0806d3f000a2c812c0814e1300204c8006,
  0x1185b00006080411504819c80220800119036300801e52ad0c0072025aa0007a077f54006a082b7f9000168829c029a200390ae68c00016502ca4001a6eace0002e08000a32e0ddc804211e680004818d410003056a9f000a8080003b08001af06bc41002c0384f80088080026b08004a90158e9001a0813b1d00016c80b80828a8d00042c80b41902b40038550f24004c0425f4003086eca4001a683830003008068e1001cd080101d4b7000147f2e7800540807e41000760802a08d9859000034802e08008710375f08054055d88009c08000c1432c90804a08002d70929a4808810000951ae0148200080411100073c821a08017d5006e2880b61b9ddc01601249d401340800cc703058c802a0e7e3000600802bfd006950828e021794001208030710590508016c09bf400180800257007d1c803c0800aa938d7748020a2ff1c0046,
  0x81417d00243c8002b15b70009a4c3f140024085f3e100003c801408007c9003afc80460815f5300294080124ead3400320818ceb000388803c0800907005cc0806408061790008b882d6d01a0c04c408d344001c08074a70119c4801e0db3900008849040001c08010510052c8800c03ae30000808062e902402080400800047d1e560801a080033d014cfc805e0923d00006c4a82c000696f0d8001a083054001209ef80006a08002098fe6ec801a08020fb0006b8809045bf180040066f1800c80af508003c08036af03d610800c021e0800480800bb900e28882ec08001cf017d9084380ac2600066080082701a37c80561db2680084082feb70000a08022088e31b0000248038080096b0028dc800c994cf4006c080082304d68480489485e4000608d1a0005a1b992c004c6e9424002608029ed0432e880609cba68003c,
  0x8007bb00990081a0080008308000e5171941013208010a50019fc8046080022d23ed7080300800115013230800c1dfa480044064990002e08046d3000504800608196370003a88006080002508004e1079a05009e1f4860002a08007ed022dbc805412d574001c0847f5f0003e48044080303702e4b482326d4a0001680803229000ed080de0801f4b0332048006434fb8002a082b9ab0000cc800807f86401420805e49011b8080ce08107690005d480a0080217d00417c82dc293a9c000c080269f00090c8032080382100bd50802a8a91cc0012080588d002168801c9ab3c0004a041614004e08002bd00c550801008924e9000030803808001f300dd00803c0800623011cf8804c0906f00032234ac4001801b1dc03c00806839001214808264ace800380812b9900011881980b576cd00000880be2888c400506c0fc4006606d790003413531800140805fa10052c080a001db800006,
  0x800ffd0098ac8008080025100f44c800a0800b570d4238801252992c002408044d70037ec8024080144d003534800e080193300aa38803ab0e6d40014023f0c006a0808d5f001308802a09b58c000e08019b5000ce8802e0defe403c202580802680800e7528c458802a08000e90591b480d4080e5450024d4810c0803fd3020a6c801808008db001d348018080615b00ba2480240803335001a34801855a30400020807fed000208802adc034c0010b7486c003e16fdc8000a080002f1744a480a80baffc00de0800043260fe8805079e398005416006000040800dd36e3b08801408015bb000bb0801008175a3000d5081582b74a0002e080349d01176c80260805b97001ad8801208001df0696f48072080096b5823d0802402ffa801fe080d78300490c811a08fa775000038826e08081af00a73480182608ec0036062c4001460800c9d2f74c48042082dd3f00031080300807d7700f1708028,
  0x458940020ca1f140024021ed40010389cac003c037404001408e2fff000044801c0904ec003e0c69700088080006b080007f0b61c1003008008bd02cd608006081d60b00045c800e080024b08002ef0387b9002a85393c003608177d3000098801c08039010009c0803e0800851a0768c82680e2af4006e3e7e48000a0c09cc006c2b41cc005a8e1418007208005fba9380c82f008007e100473c800a08000530ed5a0c0b40c2b0800142ce8b0000408171850015a8803e06566c0034080bb3d00117c8042080ce51000a20801a08012cd0073f480762fb08000600621c0001426ceb800ac08020290021c0805c1982380088080127300a9f88090080224b009c4880ce0572a4000c0804ac500aab4803c0807207004b8c801201fa4801ae8261c400b608000d315004081f8b446d00210957fd00030703af000180802f6f008ce0803a,
  0x564b4000c0800443003f6c800829f2ac004802bcfc00a00981de900000c80260b8010002808009f501be4080e00804087001880804c0800f25048198804e08012d1054ad48020a282e4001c0808c7b002a0c80d2878b5000060dc7dc006801b86c000a08219bb0000c080748642480042082353d0005b480d003216c03da08002c529a98082d408005db03a4e8800c43ddc000180800f3110c350802408158c300313880180529f800300f0a08002408022e5076b90800e08554d500028c8012083801700023080481a44a0000c08021950551488042081f7e9000154803c6ecbac001c0803e63003a14801a045c20006408051b90040f880c208011fb1de2448036084c1110000988082b3a504001a0315d0008447eac8006408013492db22082e20d9b54002c0802ff50011cc835208002090afb6081e80804ce700ac3080526e23ec002608630d70000a0800a,
  0x80d50b0002fc816c65567401a40800dab6e082c802a080d0130002e8800608043e100b0f480540208a400180802e570008c480509e036c0048080c4f100085c8072034e7000d8083cebd0000a0803c0e2ce80018188588009a089acc022808088f300030c823a0800047093a808018b4ae30004208001918129dc804a08000973336b8804208030790052e4800c01a27c004e080dfa30005008004680fb80008380e48000a0800ed5003e4c801239ff30002c080e8ed0004a8807e080d29d001504801660c9f0007ab2d65400be0807cdb00dec0820c08034af002398800c0806c05000af0805a081947d000154802a35811800060c1997d000004803c06c9ac001858a03c001208004eb0665308058527a00004a0861c4006a459a08000e0905df900004c80308ac974006c080067f003b5c82220800fa704db0081680801e4f000e9080280800067b118608006,
  0x802e3f0005a0806808008cb022c3080042cca48003608000971142dc8020080e0b90002d48040082fe2b000084825a761b28022073e0480122a1850400961453880004590df00018080a9a3001200808a080001f0a599c808c0800a1306825480ac05cdfc0084572db40008520a8c001658c1e80086212b8400c41eb64c0092080058100ed8080a218393400460ae8100012081c49300012c80680800b9993b684804e0967a4f00002080d81b901001081fa06000ee0803277006aa4801808073850002048080080112707d9bc801608018b9017c88803c08003a1005a308024082fba900007880a81b80580054084d63f00039081a4064ba8003e154dbc008808dd12300003c80d28e7bc801ac0801d231311a080060cb589100000480307fe39401420ee9b000720800d5500a314800e0d08d000300800a61019ff0801c239fb8006e,
  0x80ba79007c7c8022ce32f800421434b40018165324000803023c007608009a93fcf4880a201d9340030080823f011e14807a04f7900004023538004a0c6ab4000a07b06000200854cdf0000a080c00800175345ca0806a5775b4004808005b30d5e9480680320e4004e0915b0003a0666fc00662457f0003008009f700d6b08054080016101ae08803c08016eb0018f0804a04c20405380806b7500e0f4827254896800122f48e40016080128f014898802a11c55c003e09fd39300000880a80800a210017a880060b6494000a08061570009a88056410b24007608000e304b180802a08005990263c480380800151080061100c1ad0012080101f444028800a0f8484006803e5f40010067f44001e02b60800024974c400280800443011364800c441b9400261a22a0023a08001cd03979c804030e1b40006,
  0x80005308001332c9275006608778000ae092de9500000c80aa3708d000544a4cf800044c49a000420800fa104b144800208011fb0a3598800c2e2b8000960847b87000184804e08004450034a880522fb704001e0249d800084728b80012080ca3900271c842a063390000608002770095c4808c024a04003409fec4015c01fc5c01a60925d0b000040802e1d97e4002c0834e4d000394801008086cf00135c80180851d67000084800803b2040022081727f0000d88054080017f01b9c080aa080006703722c8084a30dcc001c0810dcb0005c4801a080d069002ac8802e268554002608005650191f080ea5215dc00700835ebb00068480aa046b9802a603f79c00ee083b7170001e080080ec390000a06bf64001857870c00600513fc0164b18c3c02e8081ff0d000304809c161074002865c1e4005608135cd0008c08012,
  0x80013302e6908012080d951000754800c083cc4d00004c802808039bf0702fc801e08025930009a880060800481683f94802a08004fd0062288006181bfc000607ad30004a04906c00220428b801a60802bfd01c60480d008024cb00924c80c6080217d065b80802c06d70800100804bb301420880306c8538001408000c508000fb161d81005208002e700a5b4830c053d5401b813414c023a08008f9163fa0801c0d4748000e38f024005a0816d530001588028022878000808001a308001b10da9a90094044f10000e0801d5309512c81725d519000200801ff3007690803c0801c19001bb880b80856e5d000138801a0ea034001e0808281000928802e065874001808007cd00348c80320800dfd18498880b8084950b0002e8800c2d03c0002c15e9180018080115f0058a880360801237451a5c800a08016970317588060081c5d100031880920809f8900290c80ea080a7bf000f808688080008308004190a6d110012,
  0x45ab8000636e1ec001804c46c006a881058006c0800241011fa083ce0802a4f0922dc80ca08c31c30000308026bd5d2c00243149fc00660800061697b70802208034d305e2e4809e0808e1f001d908078080035b1af8a0802a08009f52c7d54803c080165500616480ea027440003c08000b50b67f8800c0806b9f0025d0800a08006f100f99c802a08003291039f880121a502c00120801867001080805c080081500a2f880d60816d3300186c806c022ecc001a080030106ab108048028780009a0801357001014809c08000bfd17edc800c08009fd01c28480060802d3b009bd0802a712cbc004a0811e6f000128800a080044901824c80380800b2300206c80be2ec54800c831e59800dc080050302c4c080625716ac011e08024f500174080080802ec103409080a00800443010890810408004a300dc4881ce0808df7007ad4803ca5f91c02ac080771d0105ec805408065ad00635c808a1870400018,
  0x800a7b01491082780800b2901ae4080be080274d013ee480f6080036d393eb880180800283364e4880508097b800940802867000d20800e0805cf900388c8004479f340014ac05140004081023b000a2c803c46df4c001a08023f90080e0808e174e7c003203d9a00004216d68004a08a7c1b000094802a08007090023f080221a592c008c0811539000724803a035fa0003e080238300718c807808003a9011234802e080009502d25880840805789002a9080c808006cd00214080dc730c38018201a3cc014e3d7298007e08089b9008ba4836003c4d4002a080118d32536880240808699004fb08044080049d40ef588024096340004cd2f078001416cd80006c08024bb000d88802408010a30077e0803c08d078f0000588040080336b025068802c08008e9262ab081248eeca8008023d238001c080010d1446f0801e0802fa5000c6c800837572400540370f4002a,
  0x800d0300aabc802835186400b00806f3d0035cc806008000530800059080d05000ac2f088001e0426e4000c080010d01e15c8044092790f0000148016083941f00012080300db2400002080115902d65c80640801fff000a5c8048029cdc0072080b5df001c80818802d7d0010e77ab8c0064080001f19bfcc82166b0a60001a08001c10e987c803a1c1928008c08000c102672083100803379000a808084cf835800500284780082081423d000cfc8012a5ba3000027106e4001e6bbd5000b20650dc00aa0fbc7800600804a6b0215a8801e10b95c0046184d700006080694900107480b40800277035c7c80560e2130000c080075100fad8804e080b2c300088480460800a6724c75080c815fa40016208020270038ec807c0a103402300800d013ee03c806a0807091003c90804a052ed40084080032b1261648034117e4c001e080f5290007b08030,
  0x80e1fd000dc8801e08026c900dcbc802a0800067755b68803cca97d000e00815fcb002f9080187354000010707160000c08011a7004998802c1b5690001e08b7d40028a6431c0032081d8eb00158080a82b6b700618028d00020e0801b6b0059dc8006043038005008f7b59000038801c405000006608000a7155604800e082c8c3000088801e080014b0ea46c8004080755f006d2c803808118e500389c80061e8b48005e19041c0068080074f0053b480b20807bb300ceb880126056f40002080009d01fcc0802808080bd01743080860803ec9042d3480220804223014ca0801e080078d002964801acdb890001c08001df08002ab007cf9001e080aa5d0099b480920ae1eb5000008809ca21720004c068538008a078b9402ae080014b030538801e1cba54010e08115f900010081904e7f20021205fb84006c0806b5900973c80120801c270968c080340812a850011288056,
  0x8005d102c830802808006fb077a6080480691b0002a08001f3008d0c805a0800409060078803802f96800520800eef136df4801a08003594f3c40802e0801b3b0047ac8032b1f50000d001bea000509f8140025008376001ca0801393199e6480de080044f0d175081c808aac000580820659000390806e349394007008000ad143b748020089dfcd0000d4803a081ad0500096080840803cb5001a28802408000470362d080140802a650c6dd8810ebb6fc4002a03ea580016046a04000608004430ea000804810000111a17b0802a08000c101a55c80845e7eec00aa08007c95c0740807c08129d9002688808408019790012c0805c08034370105588184080088343530083140804043010c1882be0809e0b00026c80280800b7b7c1514808608071950182008030025d20001208018eb0c899c800407a85c006808005cb17f9d4800a213c30006009c8d0002c080015154c088801606b904002a,
  0x4f8cf8005804b10800140802b13000980805a0820c710005fc8064086cb7b0000e4806212afc000481ab1b0002a0b9714004202da7800b20c855c001a083ffe900044080180802c410023908016080005306e3ac801206f240005c0af208017e0809557003fb480200859e3d000184802208010930019388074038ce0007e080151f003d54802a08019b500409080fa080181d03a6d480fc0e985c01be08008e90032788306080289f0b99cc81da1f4fa800340803f59008ac080180803167028cb08060080145901a8b0801e042c8400120808891005310800614dbf4007e08033350066a880480811ccb001008805c023ae0002e0da55c000266aac00024023e1800100800acf0ea138801a0800c8302132c801c031b24002008fbc4012097c1fc025e08037610004d0802805dd20000608009070f4ca4802608006a1018c98800a080293f002b148002,
  0x82e06f000228811a201f24016808749710000cc8026930e98003c09c1d5f000010846208022db006b2480060319c0005208054b3000c3c81a03725fc00700806737007b84800e1d5ae000a00800257014e20808a038b8c001a7b650800540802485001d50804c08045a301f2a8806e068d14001e0346000028080644900075081742da57800900800859017a188120b09ec800240de5a0001401bb1802f4ac6e1000c60804b65007e6480100830e95000054802c0800905081f14806c087e89b0000dc800408026290038dc80c608001cf03c06080560d015401fe0f1a38003608a5fd3000034800a080116f2ad638800602b284000c080003d298ac48032024d1000400852375000030807208008e91f7a6c800e4683b00058080010d03b4c0807808001a3033db081a672c9ac01ae08018eb0199f8827617ac0c003002727c007208017f30165488050,
  0x8000e508001cd0ebdc50006080ed2f004b18806602e82400262db0300024027b08002801c878005a322bb40032080037747bf6080220801faf001e0c8002082cd9d000758801208133bd000584808808000e3080020b0142d5003808013d900a60480223b07f00032548d74002208006d31409b8800c0891d170000f0801e03528c004e080e7530001988024733d10003c2e0668001a08034690056a4804e080102b00189880b808005f366e598817a061c74016a08053f3007cd081ba09a0c6900000c80424ea908000c0abb4001020800a5709da94808a080218505f538818c04cf5001c81b7b00001408004eb0096c8804e01a4c4005a0b0f2a70000088024080e1ad0001c0800a1ba59c000608007bb006ea0804808005513c20108014a54a1800580800095272838804a0801b910036f4800a080028108002ab00b3d10026c2c7ec003c790aec0012080016f0320c88096048f940052,
  0x3d700005a0813feb0001c4804208015c500a41882a0080041b061378804808000a701f7c8804c0805a1f00f8a0802408000e3080015b00fdf900060801f75017bec800e08130cf0006108042094dcc00400806ddb0008f4803c08012cd00b37c807208024cb006390802a08000c10a5294800e08009a9966ee0801e05752c001c07f37400b4083fe0900015c812208000e3089c0080660513a402fe73edf800aa0800eb700bb94807c080c9410017c483621c9fa8002a0b72665000004802e0800115080023b02bed9007212ffe4001e0a57680006092d93300000c800e21f350002e080481d00b184800e0f3c88001c080016f080032b009d81003c76e558001e080008b08002e3033a2d00680800f531b57a4807c082f9d500042c80c812c52c007208008f9132110801c028fc80026056c3c0052080006d049458802c12563001480d2180018e0800af3027ed483be08ed559000018819408002391cde40803a080015b080040900ecf5000c,
  0x80074f1748a0803622f98c00540800013257ab4809c0803a1f00093c801808052e50030cc80206d6a14001608021d702e1b880060800b65006fb48032080614b00056880100802ab9019d2880060803b7b0067d48050080015d08001610b8bdd002251d6380012082c23f000954804e023c58001808698150000a880540800815003720814c08756eb0001b880121ca074009a08023dd05acf080960803dbb0004d48122a98500004e1763bc00de0803cdf0012588016080155f00444c80b4a85cf4004291bbd0004a6ed18401f808004e10044bc821401b0e40018cee83c00060800bb700ebc8800ca999b000b0080aabf004db080b40800503cc200880420801e01015cdc800401bb7c001e08000ad08000f10450010048937a10002008000e90127708042081f7bf00016c802a03149800d0081e637000eb88342080079d00278480080800f4d093134800cd0630c00122c346800ee279cfc0086,
  0x1c8a0001e57419c003608008270444e88016080033b38025c8018b867ac001e0beb60007808823000500867d0035a080037300972483185b55140022080de4100121880500839c61000158804204dc3c001803df3400100800517007dac803808045530003d48076183a9800549ee1d00008083860001c080f42b002d48803c080bd71000f90802a0e26bc001408003e5129bfc80a8d6645c003408000b559efd4801208058730004c88066ac76dc005402b35c001203af80001e26ce2c006c03d644002a0faf08004e0e5a4c00620800419006b188090080010f080013d0224d9016804b268001c08015651e375080120b5b84005a1d8a28000628ef84005a08086d70094c880420802987000b7c81c405848c0132080007f05f36881260801273001034804209f2ee100000880040805cc300c450809c08066290119e8800c,
  0x800d4f0959ac801e4c9cf80048a237680002177efc00120810c19000830804808030670123208028931710000e1affec0004085462b00005480120affc80008080111501479880280801b3b050ce880d8080064700b0e8801ea4544c007818b79c00a80801ecb00195c80020815ddb001bc8801c48f24000145308d8000a080723b0017c4800c08007c30038c480aa080006b080006d034bc9009a08021c70099cc818203dd20003c0800ce500c89880220410f4001808b92c00ba08025ab093180807a0b0fa4008206bd7800440800035053300801e08145030035a4820208009255d03c083e4080020900e3e880360a055eb00000c806008000c703d4c480720810ccd00031880026fde14002808085d3002574801a080026909c220800c082a0890002488012080017f014c6c8028080214905af3c803c08116290026ac808c5b5c5c00522c7060019a080008b022324805808014e3002f1c800e,
  0xa9c274001e080134500563082c8080035f0115e080240c4f68001401d830003c1abfa80016080f8b700027c803e037310001008002ab155e50809603af5c002001d44c00640800ce50b61248012082939f000258800e08095350004dc8022080f6df001f0880542ca7b0002408040eb003018801e0808639011cf4815e0801c33000d10811a08002dd3a267c813e080058f0e5d608046297bac003208042d3008510804808023e3004ba0802a11a3440046080069d077b8080d208000ad029b8c807e0c2460000609265f900000c809c02987400360801c2700fb7080140800593a54658804e08008cb09e8c480701156140036ad3fa00032ac693c0054080115f03f424806c0800c5f010c84820a080223100216880f00804a810079888028080443b01fd2880241498b0001e08026ad03ee5c80060c3888013e8010cc003204b808040243a45c002808009230219fc8048,
  0x800d01001590802a029ea400560801471001ff0805e0801dd700c114808c02aac402563291f000360a704c0026191a38000608016c304f384800a1b9318001e08000ad080016102049d002405ea7c0008ae48ac002e080c181005c28808608013ed001484816e080214f003b20837e081f1270000948192b1f400005408b4aab000038803c088060005e230754000210876000180801c1900b6b080900806157000e308010080033d2b2db0801808047cb01458080decbc3f4001e2857680006080025700f4ec8020082e1db00013c8012194588006408008210a2990801801c92000320804c7f003f04801c867864002408022bd01fd94816e07f320001865fdf0009c0538c8007408003fb514af080dc08011810203288278080994900402880fa080043fc3f804818e081a4590000c8803607d86400220800fa3004158801408009a31b8f80800a080574d000d4480e0,
  0xa5dd5800380801bd700d708802808010fd34d1a88102379fbc003e08007c33145d880121f7954010612ad2800264bac240088080efb30003cc81b0080217301188c8440daae3c005ac74798002a08143c30006a480040b3e2c008a08eb3630000188084080004703c270804a02cd2c0084082fbb700035c80220800053084b108078b24dc0003072db60003c0800b89011bc8804402f4e00022024e04000e157d80000655894c0054020bb40036af9120009408022870ebb18808608017b9005be481de080015100bbb080140800c0b3afcd880700801ab1022ff8801808201bf000138806e02681c007c2329140002080042d00c6a0804c083271f0006188030054c48001a088bf6900007480303178fc00d05fb02c024e0825f93000ed880b4085667d00023080840800313161738804226110c01ce08c7b5b00002880ac0806109011e508030,
  0x60e54000608005810c34588030449948000c0801d63101e70800a1902cc00c2020768004608002bd034c8c8014081d9b70015748066082c4190003e880300399c80004080042d45d65080022f4f9400060877c4d0000a0809608009f5002ef48034080098f5854ec80324d2928004c08006bb00fc90801e08b32c00020cb1b000780800c9178abe080ae08330e300012480ae0814e1300171880700fcaf8001203923400420803bc3000420801a08005091c09e48018086f9bf00007c801208095b1000248801e0c7f3cb000004803c035ec400d2080052f03ab4080480339b004382b23400058966e7000080801b7f00a280801608088fd0019d480246af944006608005113d4640805c557cf8004c0401d0002a080044f057ef48014173c84005208001d301497080060379bc000e09b961f000008806632cc2c00ea4f22c800a00800509014a4880f0,
  0x8011c308a06c8072092727d00001880960800209008fdc804208008ef00ae48802ad9b3cc004408006cd021344807808004070193cc8042085dd9700003880c408002efb52fc0802c047dc80024080230900596080ac08002ab03da5880560804d6b00a13c8036080017b03fa10804c2c554800ba125a9c009240e700005208027730010bc80f208025e10d3118854c080022372826080ea0800301009fd48060080094fb3c504806608001bb094880801e60d48c001e12dad800340f2a600018080056501bc30802029d830001c27d188000c0800fe9046320803c094db8004a02584c004e0801855064aa8801e2824e4000a0801231017478803c17d1b0003c2ad99800a801a928008a22cc7401500806f4d0161dc816807f164010eb477b803f009a60801920805ad3000ad4800e071768001e0235fc000a23c80800202809d80012,
  0x80011508003350853d502d60807f4b000e4081ac444718000608049d3003434808e08001eb9d9a408044962f68002408002a512d750800608004fd00fcbc805406edc4001c047a3c003e0830bc5000128803a0805da300f53480620800713007990807641e23c00560801b41173b28803a40131c01460800dbd04a2a880ac4754a0002c075c5800c402148000de71c10c02e220df0001bc198e88001a43207400283d3e84003e08010af3799a8801c080008b06ecd080080fb9c000f608176cb0000bc80240804d2700071c80660802da901ea40804e0a0bcd900001480300c96189000004802a078050003408088510120188026308cfc000a0b9028006208ac1270000348066080009d08001cd23949900b89a19b8004e08007db62d9848020038d7c003a77f2f8012808003f13b0548807208018710306a484d808060650008f48002088bf3f0000d0801008013430206708012,
  0xaac00001008000d308000f1050a6100900a344000142742b800520800f67028764804208009497d93d080200801e4905f750802e080883700159c803201afb00004080033500f648806202b804007208006790037c08096080b14100036480040805c75001f14800c0800ddb024e64800e06e2b8000a08007cd0c8bbc80b0034a6c008a0806ccb000350813c0803541012798818208e5c91000014829e01ee88000204cad4002408005cb009f94801e0800115013850800411db880006d99fd400601fb17400b008255f10001f480dc094c8c021e02b168008462a1a0003a07b63c00260c49a0000a08002c54e70148008055b34001e0803373005fc080820386f40006080004903a230808c1e8788009c08004e12d622081440d64d8004c081d5a9000b40800c08030cb0004f880d208032350012cc807e087737500013880480803701022998804e1348d40078,
  0x80009799ba60801e0835ae90001a4809008003ad4a05bc8080081d10700025c817e6f8fb800aa01ddd4005a08001cd149d40800a120324001a08000ef01574880ac080058f287be0802408034550014b8801e081889f000204802a0859617000078808c2404f001740cfde802381fd9e8002a02b9ec00260801a0519e71880640887be70000f0804a08003c712bc8482405ac97c003a0800185018cd8808c08026d5010f708028080365906300080b40800dc71eae78800e035c5c0070083c9eb00033c819802f964006c08000c708ea1c800c60e43c0006083bb8b000330800e6ceb0400b20800083026f70804408068170111f8802a081f5d300062c80cc062f140004080c1bd00a02c81fa0a0d8002161a54e4000c08017a5004024800413c62c00120804f9101659080500801bef0062b0801209ce767000014802208004814f46b8808610717c00780809b6f00052481b039f2740156,
  0x8006790da6d0805cb6b4080058115938000208af081000064800a080006b08000a712d3b1009608008710273e480081f8104015023cd04003005c0d400a83dd524000408066b50002348012055ab800381a6d9801d80b6d78006204dc5400de08081df00615880585eb0d8000c038130002008030fd073c708028065760001408010fd14e34880820807a0f003384802a0800359013da0808a0803085000cb4815c0805b4b000474804a08016cf00e540840008002c51445408050080074b7a7860800c0886d01000028802a08095bd000a1c80ac082d6b500059480180806a67003c54803202ca0800c0080003b080009d21824900340842637000060801e080685d0085bc800808044c9001bbc800c71764c002806e37c0008075c4c001602d990008c109fd8001609ff3c001a021c2800160800fe90c872480c643b0c0007a1b853402140800089080010f6bccad0042,
  0x8bd4a40136283e30002a5f16cc003823a2ec000a05a1f80074073c1000400803be30003f0803c08000c7080042d066c1900840801b4701e2d080620c5015d0000048018080bb0900149c80fc0807133002074802499d5040004bf86ec00a8095228d000024802a081254b00141080aa1a2fc4000a0800841021be88140cd66e8039c080c6cb000d9081aaa5140c0046080003b0860d0802408000ef080011b0209b9405ac3bacc00120801df508ded0802a080085d49c35c80120a6668002c0800a8119ac008010080e6210011a0802a0800061080015d24138d003608bb6000c2080008b0da12c806410314c00f2180d30000a080085900e93480320517e800780800665069898802825f96800480801c2b0a4b088014085216f00008080dc08050450028f8800608037d50067748048080015109c5f4808c08004cf039a9480de080642100a1f882e608002f505b14c81046fdc9400600855afb000104803a,
  0x8006f1002ad880d808012cd10a838800208a348300001c80280800907003504802a08004c10509a0801a08731030000dc807608001af00a38080180826b2b0008108146184d9c00a60801e3d06b2c880a40349d0003432dc78019a0800373030ebc804e05a33802d67c1e3c015c082fc090000c480642ee954002002d27400060800b8d006b80809408022ed0aef1880241152f0001e503454003c2fe8cc0054080026b019cec800609d6f80014258f80001e1f5f6400880801b25020094803c20916c004408006f1017294814445aab4023877a81c002c08019150048a4813c081ffc300012c8048a1ea04001e030120000207e26c00361e80f000040253080006080477d018e1c802406132c00ce08001bb4dcc1880dc05d48000d40806c650052b8801c0802ba5026520818e028cc4015a0802ed300bbb0808c033c68025e,
  0x80f769002a64803a08fef8000c08001d30350a0803207ba6c000a080332f009408803c0800b03925cb0804806a620004418b048015604b034001c0432540026080045500921880e403626004f619d61c003e0801aad0348c88070082ff7d000108803e037c3c001e0df4e00028080409102439080ea23c52c006608000ef24ced080ae0800a63004f2c80120809f7d00063080141f22f80030024f68001c080181d008eb080500306d00004032fe80084080063d007a40807e0a4574001449988c008ed0218000443ce128001e5fd05c02aa080ffc7002fe8823c2d79d0014a7e482c01ae01a10000540802441024468801e08003f519f3448006084b4df000030800808008cb8f26008076061fbc00620230b00022080a3970007ec8020080b20100019c804e080025903c2f080a027ff9000ce087c0210000bc802e,
  0x8002c503c5dc806c0931c3300000c806e501890002e08004b15a6f84808a020ac00038065d5000640800e3501e4f8800c0a9470006e08609110001cc80d60883680080080055d03a47883a80c94a800642a735000aa08062db0004cc801023e4dc000e7f4b40002a0800a5726122c80340801127006e1c804208003050b1f00800c2d0258002a08001f708003010189b5002052d204010201ba100028080074f02ac0080320813faf000434802a0fe18800280800e7d066048800608085b7003264808c02669c002808001d300954c801205cca000b408079b100ce58800c0801633000d20813a0801115000fd481d40801b41011a7c83be0808e1f00124880c60801003078c9c800c08003a102e284800e3da728006c01ac500030224750000c0848d150000988006082b1990002ec802a08008530ad9f88034d975500084080307d001c088030080014b08001990ee9c9001e085f55b0001d48050,
  0x800dd512c7bc802c0cf6c400040454ec0006080033d8635b0807810e180004e08002ef1dbb3c80060800cf10059b880aa431734000408011810d78bc809e0800b65182a40805a3cdfac009a864f18018e13b7ac015408001cd44f1fc836218e7b00084080134f015ba88004587c4000aa08046cf00178c804c0610bc0062502b1000461c9f1400140808ff900034480167ba110000e20e484006a0576c0006808010510014b080100a3c50014a851d6c002008033fd0020fc80a00b2d1c00b63ad03000580800427011e2080bc03fae801060825f3d00048c8170080c9e3000a3c8046080858700e1f082ba049cf400eac98e88000a32b80c002a0800115942d80802c08006b9206708800668e054004003ed84002ab5c6380032080fdf300260c801808020ff00074c8024080cc5900017c820a08052090018b8803a,
  0x31578006834e5f8002a080015d038aa480301c99c4000608004c1188138801068a678005c0800935004130801c09db48000c08000e50d13a0803c3f6ca800da07addc000a08016c3238020801211936400323078f800060806f8f0017b480900805aa9001f9c803608012bf0131c0801e27575c000608001b703a748800ad824fc003215ad8000408a8100008c0800137080018d010379006c57d0f000583eef20003e08005d10cf45480840800053504fdc8024080081502f52484c820564c0154080082900213c80b6080028d0832f080280800773009ea08008084ccff0003d080ba735764006acd8ee800240800053080006d078001001408003370122788046742f5c00480fbab4006e571ea001920800853001e5c804e0242600028216cf0000625bd5c000c080008319ab2c8008673eec004cbd2754006e061e0800a6,
  0x854c4100003c8020bdc6ec004c42f00c0002ae7978004808011e7006028801c08004252ef86080f808005ad0056b080be632d0c00e0089414004e084d87500011880b2027f540056047de8003c0828219000610800a08038e1007254804e0800241080071f0076e1002001b32000420e38dc000a01a38800500802c41060658805a06c8cc0034190404021208004070069b8849802ea08004613f37400a23bd558005408041930006c080120800dff000fe4803c081f5400140816d17000f7c80660ebb10004c0800061080006d565159000c0807d4d003f0080800bfe00002a0b7f0cf000004801208006550157e88090b7ea9800cc08006fd24e350801002db70000602808c0036048ca8006208008a50065fc80943e92d4004e0dc770000c08024cb005118804a080014b00d2c4803a0800281008790858e1c8abc0072b714d0009c,
  0x1f3080038080026908004cd006839004e0802cdb003e2480e24659a8003008fbf8015c0804adb002850831a03d4ec00c62ec6d000460c47c4007e0801f01000c78801a085310d00007480300800241006ca4801e0816057003088800c08008dd002aa0807c080005908000954a01d900aa0801d751931cc801085aba4002608303bf000718802e080d9eb0026f480ae08034f100d230806ed4ce9401b4081ac5f00072c80200802dc7014fb4807c0808acd008c1c8014080013d0b1fec80760843aab00042080560800ce326c68c804c0829a4008608004490800871004bb1001e081b5e10002a48024080e1ef0001c480e208015f7009ee8801e080018d01b9548098080680300ae1c80700a6d66500000c804e510ba0001208286f10005dc800808020330197d480469583e000060829b6900051c800e08048ef007a78803405541000f2081353100014c804e3dbad0005e08008f500323482482b8614032203138000020f1c04001c,
  0x84e0bf000078800c080bb690054f0806008003350a26f080f04eee5000022d0974005208040df03e268801a1208bc006608000bf1d2f188052080271905e08c80440800481b8ccfc82027a97780012097ea4500000c800209843910000108006082cda10000dc80580701dc002c0803cb502cdec802a081059d0008a88018060ea800062a0cf400ea4df22800540802395005710809c0807bd30001e881f808427ab00029883220802c810269c480b48cb6ec0006019f5000483b7240003c08bcddf000018806608017f50015b48008091d12500001c8006117fe000180856c870000b0800a0802f83000804801e083008f0002a080140800281030658801c0800955005280808c2e83f8006c1a6390009a16ea5c00a2757cf80026b463a40006080006502b54080460805afd00273c80660713b800320800517007bd4808208003a96969008036026b5c0032080024b13807080dc,
  0x80f35f00183880284a611800fe042d6c002e08049690030c08032080f5830024a48054080d565003d94803011998403161410a80032072e74005a044b30002a0c1bd4006408011830043ec803034389c014608020c500c83880248fccc0000a080c3c700174c8072019998000e226094002e04f6b0001808052e50004e0802634c4fc000403918c001e083f7b10004508036144594002408117402ae048800020a080094d01536480700800b3f042eac804a0806403014138802408099ad000890819e0803dbb005ccc80281b66cc00b45675f400c8545834003c03efec0004080121f010f5c805008034e10056ec8024080249b000b5c804c0813eef0001bc8030021ef40026080619300050080460805189000a8c80e4080f8cb0001ec802032a1040016080001f0d1040818622e4d4027c9e32a400862f51300094,
  0x952e6d00000c800c073b84001e080766901a9d0800e08ab85d00004480820801e07000ab0804201ab2c008608142db0000e08010080026901a7008090080321700e220802408001a500af38800e080312d00e47c806008232a50003c480b408001b10800419008955011e62ea5800b408b0b000669564540362080067905f2a0801008001cf017400803629b68c000e08001330513b8807e73e2e40046080026b0984f0819e080574700b82c809c08011a11dbd048002435698001c08000bf08000c7023c410038272b10007ec01f34003a0801c4f09762081502b614000083256100042080017500f32c8036213dc0000608004a3006bd4815608000df06f658802a0801d4b000d24815a080545501da00807212b6f4009208004930968188024080038f0065f0801c080410b002e9880120802309004e84802c080193100e44c80220813735000b8880140800bb92cdd9080780801ff30120a0807e1f256c007208001b700fa4081ec,
  0x7830800186468c80034088429b0000f084280800119022ca0819e0800283307ae4808e08021a101beb8801808035e7000c48800608003ad45c84c805a080023901c6388068a42f28022e080008ba9922c800a0800d79008b6880080803761007cd8800c028610001c08008270336a8806c080e917000360805c08051d3002af8804008025f9001848802c5316b0001043e3900044181d780064080052f0344a0804e4dff1c004e08000ef080015d292489000c2eb7b0007208148f3000e7c803c14726400242ecaac005c08001d3080028101ddf5018c0802e3905290c84300977ac003c080100304e3cc804408be78300009480163c22b0007818000051000013707ee100b40800ac104747880020801c090735ec802a02d3a00046080108703caec80300434c4012221857000780fe480004c094608002402046000301bffc0000c1ebe68000e08003d1b76944802233103800d2,
  0x803b810006d480d6080095500790883203c9fe8019608027af01a67c805c080026b077a74801808059170005548060080815300bedc800c080595d003ca480a613020000382193d0000661682c0028080005919aab4802a08000951021208026053c14003a0828b17000060802a034404006808004a318bbb4806a0b182800121cd8d40020080275500db748052080d5fb001320801a28f48c013601a58000ae080024b00c99c844a081763b0022b080de0800025102bf481ce081921100073880680800c83004e58802a0462940034933264005c080214900e0bc8012080118d039730801215692c0018080917b0037e4800608940cd000050809a080cdf100345c803608000530bbdd080680821ed70002008024da4dd8005408049df008450800a0800d03004f148044080a931002314803a0800059080048b039c0100020613b4014a0803ff10006b8803a06dcec002002074c000a08014e70c9ae0802c,
  0x8054c50004748458080051100690480be01efc0001a080169705dfdc804048bd3c009208029ab000d88803c080033d00f650813608002f900d7f48128083b46d0003dc805e1fd4a8002c0b0b60001606a4f4004a080d0bd000b60802a0800f6b005924802a0800b5d8bcd08813808060bf00378880400800185029088801a21658c000a08001bb012a808006080044900f5dc800ec12bf800720a4d5c00280800595008b5c800c0a3fd40050a63a7404061a32e000b40800c77001ba880320800d0f035174800435e8fc00680300440064bdfb1c00060527e8003c0800b2d02c610801a127f3c005808009590c5874800e0a9cf0008208014990072cc835a076ae800200802309001768802e29e5cc00380c1c7c0030080b1f1002f1480304674a4001280f698001608016e102a8dc802004eb8c002417954c00645d921c0014,
  0x8008a5002d64800c08a95fd00002c81b62bd4a00048080489b015010801008006110154b0801a08074ab0003bc803a080224f02cf58802a08ebcc004237a910002c08315910001e880d0030828015c0809c3500d200808a08002330295748054081aac500018c803e0802f2900053880720222bc003c2302dc002404cf1c0096669b4800dc0800a993c2c4081bc12e95800380de3b801e608001f362258c8082080069d05737880842f9580002a080f4af001e0c80320abe60d0000088022080193100114c8086080028d131d5880e430c7d0001e066e5400480977a4003a08033730791d0802a081aa670000e4813208028130c41888188080153d0054388028080158f018c1880141740d000300800b29014e90801008000a7080040902fb51000607ec0c0014081823900067c8066080201b000850803c92bb2800460819e4000c0351cc004a052900001609a52400b4,
  0x819583000190800c080698901d018807853ec48001e03c2d4000a022278003c083bf090002a080380800b3f9586308022037af4007a08900250000f8801209c4cc02387ec87c00feaedfb801da080007f080026511bb6502dc0800049080028710adc50040083bf1d0000e4805a0802fa500f948809c08000b34ca130803208155890002bc80302760ac00460804ab1016b00802a132fcc000c0856ad30000cc8032081cc970001d0800c08000b5a5b0d8800408002093018908042080048b003ec4802c159e54004602107800c801dd28002acef84c010e15c1d801b602e7ec000a0811f89003f18802a080016105aa14802008006f100205c801608006fb006048803008144350011e881045abc0000a00802e390009c080620812b5700042482b00a520401ee1952c000480801a6907423080642635c80006081d4a300012c80020804dcf0168b8803a0839bdb00021c804e02329800f2,
  0x800fbb3c3ab4802e08001a307ff3885f0544838000430b1600012081990d00012c800e08005fb0039a0804009c0600018080c6eb001f50802688f00400120563800022295b54006e080075700b6e080e20313ec002a08001b70800287008959000c153db0003008009e305e830804e30e64c00360800115867ee8801a058a6c006a93eac000060802f4d00dfd4803008009ad695904803208018a7003370800a193a1c00600800329062574801e7de02000ae0a52dc00381473ec004e0800c9501fa78800608001e7021de48006091a88900002080240800061080008304a039009a0800aab0023948032084b715000080810008003df506b8081e001f2c0033c080c7390025c88234028fe000d80818f5500075080060805a130009e480ec0800e2100da84801ea50cd00030357670002a08046d50025e4800a519618000c08969cd0000308038cde04000246f97280024,
  0x4121ac003e081007300139080060800029080017b06a3ad0048080285d0808cc802a096100044a082a1c900006480ac08018d90c1a4c8008c0c394007c0806c970011c480620801c2d000f98807e0802dc50380bc8162066b68015008058a300266880402375e80020117d48000a08027ef0169ec8054081234000608003370211208006439644001e0800013364818803608107510004bc803808005db40c75c80ca080134f08c2c8810408001f7010960801007c080006e01a5ac051a3e9df0004a08002bd02691480280801f4b003ce4800e08bdf0001c08003a90053e8800c3af620001e10d5d4009c17fc0400200a16adb000014801c5328240006040ea800260f6adc0006d63630002208005fbcc039c810a0442d8015408005db00f030c07e9efeec004408002dd00743c81b62fb8e000180e3a70000608015110015f4801c0f0ccc00a4,
  0x341130000ea0a3e4002e1f459800140800443019c108042051fc400a608000670320a08012708d8c000e08000832b966080a0b4bca00062b3c57c001208044bd000a488004080433300291080061bbfdc0054081260500069c800608001bb08003050164d10002082f6400760800065080010d0b304100061d307c038c0801253007bec8006081b1cd0003b080040800805003d3880aa144b54003a08004c700ec40800e44287c002208008e90de7e0806e09451401364f9de801c804a868001a07ffe400280801acf025bfc80140de3dc00d2080103d0147f880dc074b80012c019b180014413c000004080bef90015a8801a9ff84400700dd49c0020320e6400a60801279002aa880120a1d840054080227f0023ac805c0829ce10000bc80b443bd9c005803191400020802875000e78802e209d9c0050047e3c0028,
  0x803661000814801608007d34d4360802c44f2880028058398004a0808f2d004d74804201cd20009001fd8000360801c4b001024802a080142f01a9c08024080081501047880460554c4008408073030001ec80265e4cc80064080214100b13080140dd3d800540c140000ee4586c405520800a852b5780808c16236800100800a9f008c28801e080314b01ac34802c080075109d7fc805e08029030007c880140e01d00018083ffa10000e080960807cd5008d8c801c08001c1080043f029b450014085e74b000064805468a0ac001884eb0400be08019b1001ec0801a06d7bc00644b4d7c0086080020b264988803408010fd0e4b1080c60806cf500366c805608095e90067788006080553d0178f48018031b4c00240803fe9033f048034080220f00ca8c800808009a9c5257480d00800acf13de74806605ca30011608024f506f05c839a0800dab55a190828a18f7f4003608015b50177108040,
  0x81bc13001e00803c08001150aeb28806c079350006e080065338a8fc84b0080521900ae2c8018048334002e08002650b6388801e08005990a2d5c80483c639c00303b343c00de080230300870080020c88b400780821c2b000bec8034150264003806d5c400040433ec0012029028005a0561fc004208001fd031a7080ba080123700f7a4805a08189f5000d38800e082946b000194803402d5dc000c1ec0fc00060811c77000300802438962800900876480020080a09900101880b4194ab000ac0800a3904f4b880ba0801e4d00c9e480501a38b4001806353c00c608000e50a73c8800a39c98400aa13d9e000be6788c4006626f8f80330080682d00493882f4cf62100008467840001e080015108001f70f2495001c080125f33228c8062b19a8800280801d75000d38802063d8c8005e08845e70000248140961eec0018,
  0xa4fba4006e0800bb9003740801808440d70002b08040080062f03a7d0808a02001c002a2a0f48005654be34000c0742ac021c15d1140210080a3d50064348144090a6c002a08003e5003a9080ea05980c02e82e442c000c0800edb00502c809608118db001648806408016d906408080303f6c6000245ce548007804c848000c064f50000c080410903d4e8801e080429d001584800c08001f7016a4c80240802c57000b04805a100001f3faae8808a0800cf10038c4802a10d10000120d31dc000e08683f90000408010080c4a500162080200800a811f86a0805e4eca7401a40801b83011eec806c01c56c0152081f0bb0000a0805208006f10494ac80c603f1b00002080062b00f61c800c088a2db0000f480221b8850002c08001c908004a9013959003c0886dd300008080240234f8001e705c8c00840800acf01c30480b21056f0001409c340b0000088034,
  0x229c8003e298b4400540805f9500df7c80d60858d71000048801208012730488dc85a005b73400080808fb7005cfc801e08142810018b8802e081429f0005f480141e12dc009a0800c0712fa808002132f040030084147d00014c8042c4b71800460501fc00445cbc4c004e0800a63af1518802808010e7034788801e080417b01773c802008003a9050e1c80942f0b5c008a080001374dde0804a2bf4cc0024080c9eb00055c804822522c0064080079d02a7ec803e3832d0000a022404001a1431c800cc081a7050002f080480f16400010080be150001e08078110df0012e08034bb00289c81f0061f1401dc0821b4b0001e4803a0803ab700076880085b8e9800dc080139f02e68082f6080383500a93c800c0814db500286480461b1110001208005a72eed8c8006080002f2e7c4080140801949004d78801008001a3408a0880360800595009da48054d576d40024,
  0xc8cdc000208019b1204b08808408173710010c08048080269b00629080c40800137038ec8804a28b4240012021950005210000670a2dec803208007550091a880100804c1b002aa8806c080224b04f2f080020a1083300001480282826fc0012080011b0178088006070494002408003fb025044800e432de800122deb24004c0800cbb00132c809220063800041bc8a0003c080052703d54880020800581050e9c80be17e2d8003c08006cd02b6b080660800397005ae4801409f00400883d3b240066789ba0012e081eb3900032c8276081f41500042881e6080075111148480d6080019908002dd03942100060800cc722371c800612e0e80038035d68005a094ae89000014823a08016191e64f080040803feb00ca98801e08007bb005cac801408021af00352480040822d0f00042c8096080013d03d2f0800e7143ac00060801369003d488042d529b4001c0df2540044080040f00e8e48016,
  0x8d7ca500006c808c490454002a080040707c870802273f2b4001a080229113c04880c4099b10004a08c174d00001c8028083b311000084811c023bfc027a080125f0b3640804e08019fd127014802608002c5086f188010080033b12cc788006c71c1c000827a6ac0006080226308bed08028080beb50009c080501686a0008a0804f630014fc808e047910001e0800a6f0026648056080085900ac588070080052f0fa4b8855228b00c00600801d41167de480080806917004f6c80600803a510017ec80120804c550004d0804805734000600800dd300f500803008040f9004960800a22bc5400660800047080013d1d22c100c8080b6090003708012094387b00001c80b422fb3400161ab008000e08016eb0154fc802ec0e40000ea08011fb00903c800e080327500a9d0802e019914002636f1b800a0083db3b0000d8804e025cec000c329fdc005008a42bb00001c801c080003b063f9c8828,
  0x3abef4003808009fd839144804607731000de0c158400a23ca77001ca46c6ac0082080149f02947881380802069000b5880140800c61007820806a08228c7000e64806615bd0000020803509000d6c800ccace74006c03c7cc00940804a2300855c805008004450b0f2c80f4235314027e080903b000ee080061917f400185ba014008a1d6b9000180331600006082355b0002e4801e2a5dc80034080013d01afd081100a5d1b90000108028080025f0800455018cc1002c829e380024080052f05b7e0800a08082fd00123c804211c62801740800167034aa083d20800fb35f1aa48014081dd3700017c8018080006d08002932062f5001006d0ec00080815ea700138480340800137401d0c805c08003b91503d4801008008710024b4802a08020630014a0806c54031800140c5ae001c27d361401f80802287021be4806a080017b08002f9023a49002a6064a40080148c7c0004,
  0x546e100012adb914001a080039701a21880240e6ff000360808ecf0006d48006080ab71000208805e089d7ad0000248008057c440030080a3ff000244827a06f9d80272127dfc004608041e7008e08801408010f1005e608072032e840042d15bc8000474463000183cf240001e080c9bf0002dc800c08002cf00ecf4803081462c0042080493d02719880080cc6b80006080008308001a5101f3d00049ace54009e08e288037808871800464bfe1c001e08100a50052b0800c08a318000c024e40001202745c002a080207d03b598806e0800d2154d3fc801c07b354000203b6b0001208002ef06430c80dc080006d080056502ccf500c20805e57001af081c84dabc000300802d9d001760802e08919c70000248090083021100006c803c081da7d0007a48024bdc7bc001e08005db00f1988006080008908000bf024fcd00202afdc4001008006c50663548018,
  0x80d0850057188042071814016808018df00fb1c8002080096b0315b0807c0938e800da02d4ac007601c0980002080729500047c801208026dd00a0f08054184618003a01a91c00323d4bd0000c03db68007c08018fd0942c0802a080beb70014dc80aa080229f004628801611dd2c061e18f03001921737fc00140801835092374801297624000100804ccd0004e080120801ef70add0c804408079af00cbfc8012080167500215080dc15b088000608027b9003fb480380804c0700049c8022027918001e2193e4000e08012fd053c8080280e4db0008c080071f2133b880045dd53000021c250c007208a538002a020d14001808002f5133b44803c0aafa4003018ec84012c0800b7b0071748064160fec01c40d0c940148080221b06eacc80482ac8f4005a08009fd017130807808023c5002e2080c208008f5002d048016,
  0x80484700da3c803a3e5b600044153da80168080cbe900011880221ea83c00540808fef007494808c4f33ac00060806745000bc880640a743000ea0808ebd0005f4803e13d260011808000290dc23080fc081565b0002b8800c019c200092080118136f75480a8080206902c4f481ba0801a7d0fe8088224025a90000a0801d2100186c800c08064f1017f348008080257301a2e48072080091d003ef0803c080141b0017088016080119b084ce480da2d92780028d3aa4800080802681000988807c0805e75000ea0802606cb1400a69d3ab8006608004cf7842548054080010703fb7c802c08001f30451cc80540846cdb0002fc800c0cb5940036202310007227d1a400a60801b470d63e0800240ec14016819b61c0066080012512b780801c05b428001808008270052c8804e080d70900018c8062080026b05084882ca0924c99000044815a0807e9d002df0806e0803611010edc8016,
  0x8007d3041b2c800208004c70186b0801c05c7d80050046208004688eb7c02c008007571afce4803008002770104bc80580761c4001e080018508001b7010fe10048086fcd700015080120802db5008e44800c08000fb05ed7c802a057180004a0813b8f0001ac800a08012b9000ee8809802b8b8003408001612cd3c0805a069f2400ce2c9fb0003c08000a374db688004cfbdf0004202a6cc02545390240234021ae40048080061f003034800a08000b5028de880080cd858004608004e111bd64800645e1f0005a080561500144c801a21e3c8009a080b0fb00027c80f00260c400c6080076d005148804e08001fd00d05c80de32d51000060800ce3023b5c801a0380f000400989d000f60801b3700c36c8092080040900e920831e080122300805480ba1ed4f0001c08007bb05f9b8800c0800f0d14ef208068053f50001e090359500005c802e080cf790058688032,
  0xcabe2800140800025cadbc0803008005c90195a08016531a2c0024080026901302c803c08000591ae92c800e08006fd0064b88118081aa4d0017888044ad9620014e6729cc00f8080006107dc748088080120d0642cc800c0800097779c6480681d230400060801a7b216bf0803434c428001e040d340060090384024e08b262d00007083580802f51001020811601f3f4000a080d369001aa0805c087f58008808000f108001eb04f5d9000c0801df5012cc0801a08e859100002c802a080004908001515ff7f9016c0800a8b005ca080120841f8100005480260808ce900037080ca06a2e40048080169306ebbc8014a43bb400960b1f9ab000008807808008a50ebfd8802208046450050048020ae4bec0034db206400300803577021e9480660800a850022508134080124113c3d8815c080130d3cee308072b1dbdc042a086e36f000048800e0751dc000c08541a300007c80240803a870014b480343215ac0030,
  0x533d7400940ab311100000c80320803ab700ca00807e0801645000c2c800a080172302091080603bbb90010408000f18480c881080800e7105bef8808a080368b00066480a26e7a4000781e6830004208031b101f8c48142081da67000dc883f214d38c000c08000a3080047f02665d0028b740ec00c60801d69004ad08006081a23100081c80780d41240018080048b00392480020800db7003440802e04cf2c00c608001d303c7c880026eeb8c000405919c0026080064d011c808028aa69700002029534007c0800337014de480480892da300003c812008051c1002eec801a0dec7001f0080135d0566d0808c0c0c38000c0801387172f60800ad8ba84002408029ab02f004801406c79400486f451400fc1531c400840573ac001209dfb8053a080298f000974801c0d3bcc000e09faa0001c0805f95000258801811173800500800335080036d0080a90058,
  0x80281f00dd34818c01ddfc006e02ab080028cae3780018080002905fb98801415b69000183820600006406f84002a08003a908006bb004241001803cf7000180e0a2000460274440024081956b0001ec802608002e7005ec08058b8b4b00098a558a0003a080d535000a8c80780800287009f2480b6a6f750001e0f7cb4003c0265940012a5e128005476a210002e08011e7168d5c803cdb809400d201aa18003208024d700eb3c80780801df900e68c802203a080006008001cf0279c0805401c3c8001802a3180162742e8400380800503003cd480544d2f1c04cc02969400129fba90001e57b25c00380805beb00196c8022a3f6e0000ed9f9fc00460800fd901c6f880480805cc9027a6880089fa388002e1651440042122ec8001e08014452da41c802c703d6c000c,
  0x808e510007d481ce089b1470000d8837a35a7fc007208006a175f770803c0801741017ff880180b3bb8003408000250800047166321001a081cd2d00008c80347577c401d608036610011d880280800f5b0056e88012080009509d1ac80080a7f74000a080014b01b48080149d035800420802e01000e6c80600800337238624804e080139d12a1088118b37af8000c3a2ff0000208001cd1d7df480b2080007f0802c8803c35679000f80edf2002be080035918c70c8138021244002408839a700001c804609d020002a98bd04002a08004a3035da880140803c29002410809408006fd1c2f78803e28a72c007612804000a204992c0008080040f06ec6c802815372c005c08093c700100c806a17f550001425cf48003c080121d0e7250806a080085300699c80060867abf0000f0803206967c00f0080332f064f3c8070c2d6e4009e0af73000340acd58052e,
  0x80a75700c0788024080037118852080320e4424001208173b1001348800c07ec80000a09e76b700000c803834709c000c080c8290053b4801e080103d002068800608289cd0006948022936b58003e01b35c00244876b40046058098003e0809bb10049f4804ea01bd00046317ff4019a08031ff00181080660808ac0096080135d0396f880ee745cd400ae08000590cf00084be08000b3052f04805e031d8800020c89d4001e05d0380004080102109ac8080600800b5700e7c0805a08014cb072c6c80320801b590094d8805408002d7056b00802208013c3000e6480062b779000507f0070003c080037100a29880ac5508c00174080038b007d58801e02006400082334940058b656bc00140212e40024080078b0f25ac803c06829400060804c57003f98803c080e449001c70800408015430823c88018c9d09800e0aa67c8000a,
  0x26c3400621c89f800940801f990089d080141aaba80016364524001423758c000a031260000c0803a0300e3b8805008066c500842880881326a800cc08002f9023700802c803ac80048333b78005e083078500005481ca0808015002cc880160ab900700000c80560800cbb008b1080300da0900028101c4000182f5410003c0831fbd0006a880380801cb701e508800608a0dc001e08002ab154120800a080a6f7001fd4801aabcf98001202067400540848ce500041c806c02038c00640800b93093594810e93567004da08002cf92ce74827c0800e5753b3d4800ea11f380024081295b000700801030c6600032080bff3003164803c08056d502344480060313580012316d6c00100800ae701695c804a081177f0003a0801008007ed115b00801a0324c4003c14a71c002239c2700038080023b054e20801207e50c000a,
  0x3cb3dc00c60800727056dd880c00834955000828802608008e10092a482d008023350592f48064080035f01eb04800e081068b00446880580848451000108803c0bd2a0007e0894d4d000054803c168da4003e080009508001af0365b10004080033501756880a43564a000480810769002d50817408003d7016c78801c0802b2700465080120ace3c008c08013872a098c8022080082900c6f0802402e3c8002402ade0007e08009770052bc80300801091121af48006054e58001208031c30123e4808410320c0012ad57580008c94e880054019b5000ae460f5400109602ac004e100005935bc38801407b97000b2080aceb0053ac806c057a7400840803bd10040ec800e0803b450478d08058080008b08000bf19e5a1013808013ff004c5080e008468d30000d0800608002dd01c814803a98bdd000140801723003d8880fc0800c890c5e70806c080020b02a5188228535808016608019ab00242482a0,
  0x7894400d80801b23006cf482b21d7d3000ba08037d50717148022080019102e0c8804e08001cf080032b013df5003e08257530004008024080076100a98880661cf4b40034080217d0531e480a81acacc00420879fa5000090802013baf0005e0801aa7030dbc8030081624f00206480620800f5302daf0804e08007bb076ce4802e0801d4b156318801a06d754001609bef530000188134080109300a55081cc08014451e1c98801e080004f0b39ac806608456d1000210801403a05800880804c5500ce88807e02046c0180052a7c02640800df302c664806e0800a210017988048080b27b000188800605d484000c0801f67008df4800c10e47c0016075ae0003808027d104f97080820804307025d64802004249403de08001d308ec30808a080432700175c800c01a1c4003c1d8a14002a0809b5900176880100800d870d9788800c08002230135c0801e1c944c004201f20000a201e384000c,
  0xbf2a4002408002e70093248012080010708002a504c7a100440805419014938800a08005930608c480206d4b54001c082ee2b0001a4806208003a90489c8801e0bc297d000004800a2b7688003801acc80040080509f0136f8800c08000b508004b102a7b1006801c120005e08008a5b24afc806072f96c0014080116312cf1c80820802acd00607880b4080102b0b181080360800a85009ad4804a08010af02bab08058080003d104820801e08002e306147c803c080051706f50480303a17b4001e74c0d00006087d7400080805c510061b4803009d1eb700001480220801c8d01857080ba080006d05060481020800c89337428800e08060bf0006d4804c08003975c99c4802aceef5000a403015800280b8c3800903be218006008028510c7c988114a6dd300014198e0800043a21800030080750700a920806601c5e4013e08005c9003018816e0304140038080d56700104c803c0805ea5004d848018,
  0x804b13009ca8807405bc10002e0810bf5002d6c8008080d82500625480d8080481300a45c80060ada70f00000880100841ab3000348801e1435d4001808001d333e9dc8080019c04000608029690e1070804602d804003c5230d4001e08006f73b031080140332f80042045d7c00720831e00082081816d001a348672081689d0000d880a2080009d04da6c80080800455080051700766d0040492da4003c08003df057b1c8030081c79f0000b480300801537063ce4801a5ef5080072082d8530003ec801e08009c7028a68802a080103d00413c8054aca1dc002408031a900c6ac8052058ef000080800da30357a08054c4f7a8008808000fb011058806202670400040b26d4000208292010009b8800608034f10055b4807c08007f700753c81141883dc0066070aa002f6080a759003a34849e0807e7100cbf8804208055ed0011d480701ec7ec003c0802bbd02f364805a01f158004e,
  0x1ad5400300890a8500009c803c08021590a8a74804e0831b9500007880120f1cec0048063d44002a0800827b3847080420e1114000601b780001e0829e15000084800eb4ce08000a08011c32fe35c806e066088000c08001bb17dc20803a024474004254469800a80c094800127b76a4034853c154028e080e8a900064880a40800647073340804008011450194408042453144005c08004e108938c8016080f0e9000138803208001992247ac801c080177b00279c80087783cc00ac08003010a41b4802c01ad04004e06ff20006079642000a60814b87000144804e080188f01a2f8805c081bfa100008080400801843018c00805a203a9c005608001617fdea0803c0b3e28001e03fa240178080307d00c4a4805cbf7d9c0300d038c402f8b9d87c000e0231f80042086bb1500017c804008005cf0035c4802c32f33c0022,
  0x8042f1022ca4803608004cf0737e880240800d3d3f3630803008040df00051080501d9b900082080075503398480180800a3101abec807a035b28013c0800f5b1bc150837408d23290000688046080e8eb006ad480320800d2d044be8803604bb8400b40813c910001ac800a0800043080033517d0310066080769f002ea483428e53c0006cbf53c80042270144006e08023ef000d58804c080007108000c70311110032080181d003e7480300a21e4002e101910000e23255c00a20802da100059080a8c1a960004665e3ec003203be3000460d434c001a0817d0d002510803c081e30d0006c8801008481730000d8808608a4ae9000034802402d13c01e6080037700a2f880300807dcb002618823408382490001d0831204146400900800af1277a6c80281de4dc00301d847c0050080074503fd7c80de08055d9001b20801c0802ce3038658800e01cb44000403aa4c008603c1580016,
  0x800e7d0107a88010085614d0002288014080018d046670801008000470800119864cf10068080040f06f1c082d6080183b0010cc814203ebb000080e6000001202ab7400181cc66400d006453c004a08071870003b88018080205104f318807008000c7080028707e01900840829dcd000c6081e808005650059b082ac0803fcd0166d8801008010bb006c48801ec628d4001218322800324d7e8c0004080142f017454803e081205f0010f0806408847450001088102080026900e79c801a08007eb0d10908126191c24002e1f57680024080092f01eae080720800aed003b1c80fe08003550838008120080b65f00014080820800035080007f097375003c0802a8b01c8cc802a309cf0002402d9180054828300001a080037700653c801608013190686a080120802d4d01dff48066932b5000146e057800340800cb30fb46080380802777010550809a0802795013494803c459234001a080023b0777d0800639e7f40010,
  0x8013eb22d01c800c2814e4003c08012b5017514800c9ab0cc005a08022e50006f0806008001bb080035900e3d10036080b3270090b48062080061f00fb20816839a4f0001c080004705f2f8801e0ca29c0002502bc8003a0800dcd59400c809008ad6e3000024807e080002b2fa198800c0214500030081f8c70000f0801408000c10c3118800aae270c000c066b6400420805d17000be88032081716d000134809a0800a6f1af520829608c354010ca13ff403140807a9b00067c8016082655b0003788024029dc000060801e950008c4801a623180000c080b4e5000188801c031a1000022295040028080015b092e5c802ac07fc8001e08148af0001bc800e17e8b00048095420002291a46c0350080310905d52c804c044c7c008c875c3c002e99a3b00092080c9790018c4801c081ba0f00008480180804e950005c4801208000c55d2a0080080807183014cf0803c,
  0x45f93c001a1fadb800f008031b1082a088012080035f0a5fac80d0081969700056480da08000671dde60806614305c026a080030517248082d00252e00156080052901e064807c0f1ee4009208018550278088096441b8c003402bbcc000c080030504c58480121565b8000c082874b000090801e02a39c000608004eb7ef3d880441082600034080010f06169880260a7dd4002e14ba700014146f38001c3d2a5000066a9f5c000e0b9e18005808013f303a458803c08003477a3460802a0800185623c94810e08003df080040f00417102b40fc628005808005b3004f98818e0800641038e3c842c08ae7c300004480244aee74003008002096a6bdc801c080170920010c804e0800e21043de88014080305b009e008010044b2000a45281d8002a0800277483604800a080222b00ef10804801b36000326c994c0078080065393de94803a08019a30acff88096,
  0x8071f501136880280fdc08002c08003293c5cf080960f61dc04920800047080040903d46103e40b85e800040363f00020139a90009008002cf006730800a08007c30d557c80481903d4000c101994001a0800191080020b0a4081006a249bdc0018be7a8400360392d000800481700046080d1e3008c64800cb95b24001a4311f8004c080006508000bf03852100080800e87002b10804c08096e50002b8800c08003a9009f60800e080086900b7ec80a60800d550f5e3880e008d8b2f00003881442a4b1000100801655002e5082ac0807663001e48844c0817e5b0002e0800a0b8adc0006080206507b00080a80800097093f908012029e14003c0802f45019d34803e3c5f0800101405f800140809f430001d0807015ced0000e08000972f1bd480244a85bc000a3e09b8003008000a3068d18807a08010f30d396480640c114c003e028a600076080033706903c80e4,
  0x80ff070005c8818a4df75400420800de5019c80802a11892c009607d40000aa0800eef00289480120803d43062bd881da03838400120831f13000250804c01aa7800320355cc005e6b323800f844bfd8002a07246400700805551010794800608002839708d880b6b4e84c000a08796ab0000a8800c08040f90036f0801a080df5500035c8034080b5af00183c80420800aab00273080665f2ecc01ac7a1b44014e08515f300003081880801525123c40800402623802a8aab7f8000a08006a326d78c80b049c3b4001007731c005408005d1002a0c803608001992b4040802c05f548006a17ba7c0006080be790004f8800808046b1001828803a03e54400200802bbd005c14801608031f7067b78801431b1100096021b5c0064080961f0099e4803608008f50eb47080481800005080000730000140480852441000030801e08059b3001d1c802a063ae000a4,
  0x7311000900801c130e0430802a080038f0cbdfc80380ae40c00643bf31c01403aa3a40192035da00010080094f1a9400801a0817f090000bc803a080100f00d0088020281b48003008001f3021758800a080efc300356481a008145e70026ec80900af09c00340814c9b0000cc8024082a76d00030c800802893c00283c60e40036080015d01cff880a808005d1a3a3b88356043e3400e437a6fc004c0800397005004807a7fd07800040803e23004f508006080012522a574803c1b03b400b40801d5301827c80fe03b708015008f494900002880fc080463d0004f080f60800fd90351bc8018080009d080066501ea25004e05ccd8005209a42f900000c801217b0b00044070588006408005db236520802a380f7c001208001252e0d28804806df38000c213f0000c6081825d0006cc802a084a497000120810a080052907db0c802a0800f0d008318827a0a94640056,
  0x84487b0000e880be08008dd0656ac809e0ab65000300800f95005ff080160800ed5306d74802a08001f7ba927080780276c00060169680000e01de7c00b2084f201000300800635688c003208006a3002d70810017c250013e05aaec002a03e4c0002c1dee9800ac033810006c08051e300685882fa0804cf3004bb484ce08033cb02e068803e0d7704002a06165800420802c93006ff4802a080004908000d30ebc01000c0801bd9043c18804e080b21f00109c804c080b44300015c8042080014b00eaf0801a080043f0f59ec80a201d6d8002acd09e400221821600036080ae670055ec8008066ecc003408002690d205480ce080203301bce080100800397601c80804e0802bc0042080371b0013e0804abe89f400300800f5b0760ac8094080e0b70001748168081841500036c846a0802831013b20804808000df027830802a080374500ea64809c0879f730000ac80042937e40006,
  0x926dc7000020800c4f2db800240800679011e4080a20801aad06bc5480be43038002b408038570045988286080c9110003fc819e08004ff0bc970801a05ce04004e08313c9000100802e1dc9ac002c0805e4500068c80067ca5c0001c080c0ef0001c880800802113002a088012020e1c000608003a9003f88801008007db259ab8805408c876d000030804202d384000c08011f52b280480082720cc006c0a984c001623406000a208011a523871c80a808001fd15b10c8008022cb4002e019b60001a0801021027344805a080219703e0a880700800a7b00e8c880e60800da309b59481b6080028d00e1a080580806e95006b10800e080321d00b25484c20e4890005a4d2a2400524642f8003e08008ef66466480044ae80c000626f38800720865b51000054801408006c500b974802408161f9000364802e0840a5900007880680801a23005098807e080059f3da5cc803a04aa480038,
  0x800c6100230080d208003474a28c480720801c7300a8b8801e08018fd000dc480c6081690f000dd085105736100186083a6610004548036080a8fd0001e8800a0d0e84005ab4d650005c04b3f8000a086471d0001bc801e0800b6f026bf8800608088a5000474802030c46400103374f400020c21c8000a082085d0004ec805404b534001208026cb00c2b8804e02295c009e01f660005e08028070017c480606989ac000e6259b8002e08001cf25f95c800c4b362400680bb574004e08002f5105ea8812c080042501f21082800800aed06a65081ce080033d0add848044080013d051bec8070497f9401080800de5003b7c81b2098d58001e4bde6400840f593c00180801a2f00889c8064080486b001344800c3c846c000c05d57c002009431c0004080103d001c14807e0801d750039788012080f7510023f480080a0bf99000014800c080296900061c801e,
  0x6ff58c000a080022d039900800c0801fa50c1cc8801e08000a708002e703d825000c2320ec001e08072fd001fc8801a08003b99efbdc80480800edb00710c806408003d708003e500567d000c08040910004d48080080048b224f0c809608031430932d8800a0804be3000dd4801e08004490ba79880d40815d2b00077080e40caa0800400569e8000e080094f0067dc802e081f6ab00045080362f520c00060800f95005d188026079d0c002e08042e3006e10800626d89400540825efb0009cc802008031270007e481d82ddcd4041c06320c0168080f8cb0033ec8046080098900c1c880180800ae500a698805a08019fd0018b48006082f011000378800e01c07c001608006fd0030c080120a39eff00000c800e08023c5047f00803417122800540258300024024438001a08008830060f4808a221560002e2ebce400060800097140b68803c08016f71d808080180801c4b0017d08068098480008e0980940032,
  0x2f1548007009d29f90000188008373c7800160274bc00140904dad00002c8010cfb61c007e083848b000048807808021730c0e5880a40516100010aae9b0001a085431900024480a227e6c8001c08004cd2dcc60815c08007c93277c88176080510b000e3c802a080083f02ce78801205defc001e080601101bd58806c0800071080012505159100d6085a6f50001748434082b849000104805408077b300c89c803a112e00006e3ce15c000a08003fd01dd90803c08009c706b0e880080800d4f0086d880a8080035b00b9f8801e08001330b9c248064080222b001d34800608005fb4a8cf880260806f6100a63c804801f02400223f691800860802b33000b148006020890003c0e22c8002a0802be701fc0c80640267b4001e0800ce30d872080480831b2b00027080a20802b6d0816cc801408001a3b062e480b20807a15002040809e02eaa4001208be70900002080ac08001df71ba88850c54ccb0016e,
  0x23c9fc001e0800611004d6080246157b80022081bcad0007ec80022c8430004c08008db029838804e0814cdd0001d4802a080044fb9cd78805c0800f0b0010308006080006d02e87c8060080c09b00014c8028080076d0f569480540800f29000f0c816e022410033c09a3c8005c08444370001c08042d6c66c007201b0b8001c01ba20009e0801549053aac807240000027e2b5ac150080041904556080ea0800c9d1ea0548004080244304080c80a20a53c000801ed6400004080cd9f000408800c0823147000c608024080163900a48880720801145008c0480620802069086db0802e28a2d40038080229d00448c810808029e9057d24807275ab10007e0801a7d1924dc837e0807f33000d5880dc080191b0042c08024080dfab0009a88072080f6eb0049a4803c04d0dc000608174a9000b10800208007510717648076080a141000a2080d21ccc2c0144100001f078e1c8092081f111000130804c080042722e1688038,
  0x814ed500012080620803d73020f3c8066080462500c1108004080150b002538802c080018500919080ac0718c8010a080611b00044c84541ae6bc036226330800042ba4f0004a1b0e3c009408000bf61083c8068080100309137c80040801afb02057480020801b370012e8801c02c940000c5c9b08000e4aa3ec001008021b301cfd480540800b8903a4c480621a5280000c1af78800180800b6f03866880040800065163470803c1541e8001e17f4b4003c090de13000024803215cfa00010080025f1ba3808132080a8970046a48006022a100002d7aaf4007e08010c9008170801608053150006cc805c080058100bd1c80b208029230958f88078080a5c1005e3882d8080077906c65882202e5f780042080163300123c801e0800175009798800e0805fbd005aac806408057ef0140f48042100000d0800067a8b94101b806f5b0015a080cb9f000c24801409117ed000034805a04bec00012,
  0x1e85800ec080401b00212085b80807ded002690800a080163d00291c80da08002c503c9b8813608003e500a434800c0696e40006085a72d00007880124222bc002a08006bb00d020802c5dbea80004080179f03a2c080021d28ec000c4e76e40046020d4800262f768c008e84843000020801d2306f9ac80123cfe4800460e98ec000808002950af4ec80ae0ca610000a08488c900033c804e0801fe101e7e0803008108cd001680808a2f202c00ec0806a070010dc81780869df300003c808033bf14038e06e2c8007408045d90150a0801008000df01c98081100800469050860804c06ac08001a0826029000214800408a779500009c802a15c4f8000e7307fc0018084f4090000c48090081556b00034480fa08005a709c768800254a36400100800985003e94803c080180700272480120804a7d000498803808000b508000f10393e9000421fd20002c40bcc80034,
  0x801069019848803e08037c903e2f4800c144cbc0082080b6ed0020a0808a08074b90001ec82f4080127d04bfcc80ea1d15100014080118d13f708807808018ad0071a8801c0800ae500bf4080142d00c800f40800bf500d710800808004a901c06083fa0802f830945fc8072bef188001a0800089080009507001d00464946e8002608000df07821480100802ce104b444801e022f20002c4416b8000c0806e29000f5080180850f03000040806c93a0b80070203aa8011c0812e0b000e508096d6096c001603bad8008c082a72b000460800a0802ba5000a14803e0963459000010801c797c280096040d940048c7f32c007a080029505bac88004080028d0061208002329f7400540815c3100013c80121f8df0002a0800e0906ea4c8046045bd0001a54a22c0130284f34000e217b8000100800f67002460806c08304390002e8800808029ab0015b880540800dab0471b081cc,
  0x11220c003c172c8c00240e71bc0098080015b00d8bc80ee173a1800300811ef3000d6880a409e8f00058080336b00bb80809001b96000300800161080023300ab01002a096ff6300000c802c0269a4001814dcbc00700a96d7f00000c803801f964000a0800137080038b0102c100140801d3f00138880460fddf403200803463041974804820dbbc005251ed1801147bd5900296080e339000754802e0800751a95be8801a080035900477480900ac3c4000c080a397000424800c082e807000164808e080844f005628801808000f1080022d015dc9000269e02400520802b1300309080aa080078b0078c4802808117df0000fc80120800db70d5a98806803ca8802b685fc2c002a16f2d8003203e7c4008e08040eb00cc188044506b30001e1764d40028080654d002db48102080743f0019808002080144d000b2c8046207510002011bff000120877c7b00008c800a,
  0x8002dd06e3ac80680800c6d0021bc807610848001aa08002c50b73b480c008204a70004ec800e08000ef08000fb02ced100a80800167c6d640805a084e96100005c80ee08000a3512bb0805402c11800b008010030ab838800c0811677000130803c6f5ee800160805f2701184480500587d400900805615001454804c2c68ec00361783c8009231394c012ca7ff240030080ad050004848016080357d001da0804408007d30020d8802e01f074000608009ad444330800e081b63500073480040800b1b3fa1dc80305a765c002c08009230c4e0480969b9cc801f8100001f08000491bed6902ac0800eb7006b2082c40de50800220800d1f1373dc801208002e316545080120801d2106381c800808012bf066bcc80040800a7f03240c800c08001d301c77c8042025ff800780d9c38008408d5a0016408002590096e8801e01ddec0018080796700029c80100ca734003608003731875608026080365902056c80b8,
  0x800851006438804e080082102402480020859d80028080443b000be8809008004c747a7c8800c0726f0004821c2400038046f30000a57cabc001a081d4530000b88130080121f001b4880920806ebf00220c84380298040046080e0f30015a8803c35c490007209d947900000c80060804847003960805a0800a5720d234820408016af002634802608006fd043588811208000831662548026056d88004e357f7c00540810d3f0003f48012080002b09cf40801e0f56540028080139302bfd480440565e40010c073a4000608000adb7408080186a84b00072080356f04908c810a01ceb802f20b184c001e483fd8000e08020a100860c801c04194c0032c0c880001e2a6c640052129ae0000c01e018005a08067e5002cdc8104072d7c01200800af30236ec829e08005ab131850802a080509f00e43c8026080035532c270802808f2eaf0000608012,
  0xa75ad8004cb5a0400018080116900d47082240843013000148801e01ae7c00340800d8700471c804a02e1b0004008001f703d470806e01fcdc0046d8b0e800742974c0001008014cb00192080720a6e28f00000c80540cdf2c0050080022d01422482dc08218b10001e481a424c11c02340800aed001754802e5df8d0001808003d735a180803861c0f000040800acf1d9088803c080157d00db9080780801cb50034208092572aac00420646b800340ad37000122e95b40026156520001808477e9000110806c081746b00048880183dc0580022080026503e9dc804808188270003fc800c29e2b4001e08000b30165c0803046c9e0001208008a503402c80f208018d7003728809403981000e00801ac904f45082d0080da8d00013081920801591001ea4819e084dbc70003d08090511ed000120802d8900080c80220751680024080101f3d69e08054,
  0x811ae5000978803e08000e340de7c805e0800089a5f990800608004430129e4800e44501800220801bd7006c6c806e0a559e300000880660800a937b8b6c805e0800be193a3808024080094f210d688008080044900e6d88010081c1ef0000a880c2aac81c001e12b97800280814137001e188032d87f9c002a3a37c000be08002590511bc816807bd2c06f20800cbb41bbb080880801147180c0080440803833024328803a0800737022524805c08197bf0005cc804608025cf000fc080426d2f3c002408026150abdd4802cb0ef6c0006080026b08003e501c0110028061ec000320230e4005a05dc58000a15e4e4000808059ff0059cc802808012bf05ab94800c080154300a5fc809208002ab00d2c8802a0800685052a2480e80802cdb003564801e02a318002419ee70002a15774c0060080093590f0e4800e089fae5000020800a080013976e48c810209382801160800d3f00137c8036a10290000c,
  0x32580c00320800a2103fd9080c60800bcb08bb74800c081190b0033f480461cc320002a081643f001ddc800608001bb1c3bc08006086875300002480065af25800da0800581004bd480d20802f57000fb0800c06f838000a08b3440066028f08010a8e81fc03400845b5d00021c80360800407029b6880120804a6b0011048008beb784004eabcba80040080141b02b068801e03c00c000c02490c00180866a09000024804a139d30003a080005308001b70d616500cc0944dab00000c801421cafc00e40a789c008a0801b2f008a20805a08f354000408774b30000548068087df810000ac801613021800fc084cf0003c0801c8101057880b00f93b80064a46fd003ec0540680190033fa800d40a318f9000010802829f4600006a91d0c001808000c70800239163d050018080025708267480246af6a4005a08001bb00a5a8800808001b102e2f88010,
  0x8000470333fc8014080045d0073fc802408000c55321a4800a08003a9012390801e084828f00003c80900801cf90378cc809606ba78002c080092f00e3f0800c080095f00651880360f352c00ba080044500359881ea080ba53000b7c81b208023f302434081ae08004c7013f8c80e4080065b027edc806c0859a7f0000b4800818580c000a08000ad08000bf7237e100740800251080032900ab890108080071f01fd18800a080ed950020f4802c0801381092b848010080357b046d94802abb7358000215f8cc004603cdc8005002b298013e08008f502033c801602ef5000aa1940e40024089afeb00001c80ca0801efd002940816a200df40150b76fa40018080035501d9ec800a08001e701abc880140306e0006c540a88003032d00800840800d0f0297208022081d1310011dc801e080077969c420804208024f500bcac80540800133080013d023de5001a08000e30b89c081900f36600110441a000048081f9b50004d0811e,
  0x80005918800081b00800f9501cfa080226c3d4400021743c8005409a25950000108028080009536bca080442f5448002e08000c7260e1480fc081436300021c80087e87bc004609e718002a08001fd010824800c080215b005a0c80020801cb706abc880b80828dd50003d88048080a7b9000d9880ae0f752400080800551011734801c033aa4002a08000430800407054781000c080013301e2b8803c080098f003ab0805008246790007f083a07201b0000c03d368000608009f70059c480a201dec80014080d2fd00058080240800503407a58805208053f300099c8018080848b0005f48062244c60008a08003970387ac807028632c04ee0800d79041dd0807e0293740022672b10000601ad24000e4c9d18003a0316a4000608044ad0007c8807acf8a8c00d2080199300b590801e080fa970006a48082080016708002e303cff1006c08000b514bff8802c0800ac100a66080ca080144d18a35c803c,
  0x55d1000180772800030e08051df00ec3c801e080564d0139b88010082afd100052880fc0959691000030801a0bd3a400246318bc0040080080f4c81a4812c08014b10146ac810a032a8800300824c1700099880300807fcd0002f88054358fc00018a6579000160800dd300f7bc80448033540022b8924800380816903000358801601b42c0012332f88002a080017b24faa48008080574d003f448040652614008a08098bf0001e080080800b8963c550803c229b98000a08004a307f2cc803c078a5c001415b05c00dc086154001e0800f310f927080544df9e8009208027c500072482f426eccc02880826261000214800a1a1318006211a9f4000a0800599477c008078080001d21ea3080502320300004080194901c42880060800095084684800c08044ab001674801e27e2f8003c4ba4d0006c03ff4800184c06c80044,
  0x800bcf00d7e8803608065fb004e3c80e427a1640018080022d1fd694801464d0a40022d260a8000647fab4004e0801ef71100a0801e08090af00c57c808408003dfb021dc833821602c00046aa28c001a55ae30008e0800509030da48078080018505984481b80800a6123e6b4801691ebb8002a5f84dc0044080040f080052f00700d002e0a2f90005003e390000608040db006494817a5f3990007608006a3002a6c803008026c3012f3c801a2263d0001e0802c1700325c8096080c51d0007d8807c08166bd00027080500805fa1024f5086880286e0000e0804c0700488c80400804c79017acc80362e3c38002606f52c001e04ca90004605292c003208012fd001220808452c348001608001df013d34801e080f5990012908078080033b064e00802602454400100806e2900108c801e1db2180024067710001a0818d1f00010480c6080279d01b9708028,
  0x800755004bb4802aa5c7e0005a08018771aff64803c0a253400600803f0b034944813a4a7d0001d8080013300dd10800608020b100ad34806ea88428002208001f3016c2c809c08003a1362bbc8096080033d01be40826001c900020a080107906eadc801201aeb80070065ec8008ac82e24001e2c2548000254fb8c000a0801391002580801433bcd8001611d1140006a9ec600036080bf0b000144800208006ad0218f0800a24dddc0036052d10005408000ad08001df0400f9005a0949d7300000c803008000d370e75c8014224c8c002a0c891804b610fd0c000a080a8e50005e8804a19a7c400be080051b00e238805c099484f00001081001b9090000808011690016a0802802ea100086113bac004c01a3f400ba0401e800b01a6cd800f0c90f68001e0800c6100431c80480800107080061f016f0d0034080138b009a2c8036,
  0x8002b30867808070166b600008084f1e300035084b602a08c0234086a6b500019c8060080022d283934801c0800815c45bac806206c200009427ac08003c32b9e00002080bfad00251c802a026c08001208000ef32a71c80040813d93000234802408cb2c00ea080da7d000540807e036a74005a080018505cdf0800808000e9080021d065801002208006070046bc804408005952d6f04809608004270b34e88064ba93c00078081159d0000f0804e0ec0dc003e0647a8004840164800060aecec00163536d0001410f1a80094aadd20000c080071f0268688012080c68500039c8110d5f64c005e080069d37c99880f851bdb802a00845a0700036882940800f4306a030801e081c2e50000ec80dc0807087000954806208037610007b8804e08000978441e48030b558a4001608072b3000a5080142e100800ac080142f0106b0801e08013df0ab90c801a3f53600016,
  0x80035559ab9c8066080015d01a9f084fe01b59c004801d86c01260806e9f0005488010065658004e08069e50156b48048080007110179c803e08603730001f080a0255930000c08013c32c6e0880420797ac001808017e104edd4809c0803be10078b480260233800022080106907fcbc80b0100004716df2c8090414824008e08b09ef00006080241f5d38001e1d9f34000c08003b90130d48020a1b4b400060800071023fc8809a080008904dc3480c801ef94006008fdf401180a96140012c1a2200074c4f4d802220805c3300e95c823808002dd080047f0069fd010809150c00380813fbd003b548016c644b8004a080059f03241c8018080052f00500c802e64933800065ba96400200812175000eb48060163c7c004619f0e0001e0a82c1700000c80240800d550661bc8102080317f03c858801408082090130d0802a0c6f0bd000004805a0a4abcd0000088054,
  0x8000b5034a34804e086cc85000180801406c4e8022601d8a400420800fb5001818800208035a100f8d4805a08007cf005a50819046857000b410000176808f88374072e6000d002ebc00006080063d004af4809c0800bc391a70c805a0803ee7006f78800696e0c4003e08071cb0002c08006080199300aafc806008000479ea22c801208001851cc6d0800c145148001c08015b5025500801a08191dd0004b4800c1ef604003a021cc000060802b4b0019bc806c82122c00440801c190cbd04800c0818d9d00027481f008016391e854480fc29f16c0158080017f014b64835a0a5f8000101180200006a7badc0026170768001c6b7e7000180800b2d009a208026081b66d0007dc802a345e00005a08003771bc6f4807e080357105fe1080c00806781002fb0800a08069c5006e0480481fe06c002403fcb4006208022b701bfa080400800f7f003c60800c0800859022b188086,
  0x8ca0c004e081053d0005a0805008003b900fdc0800a02efa4003e080007f044e9080160800d03003c6c804a08d2595000070800408a7a010000488084080018d0800295061c210038030610000404a9b80006080033b97ea8c80c808001c908005930087dd0018085bcff00007c80460806ef90060f0801a1271cc001884a43c001248687800060ea32c002a08001190594e881b60803209023e1c8046081f85f000bd0806e08f6a99000034802ac6f70000fc0810e8f002a88805802221800480811557002c5880300808065013f3880900800053080014b0ebe190090023fb800aa080078d8e237c819e08004fd018988833c18d3a0001e08002dd007bd4804e0d00280010110e0800260576740016b78f1000720801d9513260c8006521f40003c32c2c8001202115c00060804be30016c8800c080017b03ed0080120844365000054800c080014b03ad04800e0b93380022081cde9000e7c8024,
  0x2422e4002e08019450015608026080238f00808c8058080265900378c802c28070c003092599c0028083a8400020663e8003a080908500048c80e4b3d06c00320800dcd00138880be08010930e72ac8084a8257400de1f26a8003c132f0005ba76181c0054274744001206c1c0002e24c1d400c00801a350023dc803e0443080066081a75b000a1c80120327c8002a09b5240004515064003839e08c003c02fbc4004c1d748c00440854cc000a080038b009300806008018df075b408038080179b02aa308048999c4001240800d816e8308801e467c94001e077b80002402b18800180804409002448802403624000020809ebd00041c80286d2cb4061e5a75f0000608070cf00777c80960800f0b092cb880b40803229000cf0801e080d957001ddc801e3f4c980032057f2c001c,
  0xf580800f6ad00f4002411246400860800c0700e318806408219730001508048100002b08000ef0857a1000e041bc40166080e567001c6880020800107018634800628d048001cc47130000c5e9818000809c3c7b000008802476df00004c554088005c0800db7124310811a0800859001e94804e08003018e132080a01054e001a008010bb0174a0809a0f168c006c080030505f67c802c3c218c03120801b55001ce88096084e77500006480041000043088fd48026080ee49001858801c0816d710001e080cc12ded8004e237ec4001a080044300d808801e0800c3106355480700c80dc00260d997000220803ec50004bc808a0802875001d88805478b43000060800989008bec805a0805b1900843081400800ad909a1f082a632f74c00160808ac10032288032a79cd4001ca0dd0c0024652d4c00380841a89000064821408045f7001cec803e0381a00072,
  0x80476f001ac4829004be6c01e68dd8080016080dc2700018c80120800083080016701dcb9009e04b454001804950400060803fcd0009d080280856db30002a08038080115f0fafd0801802848000160803d7500a4c480621fcfd0003417da68001801efd80072080357100336c803c8638d400380801b310034fc80c4085227300003c8032087d31d000140803c08008e900264880220976c8700000c803202efa0038ad7b07c02ce0847b8700015081400c593000284a136000249807480078060ee800300800cb3895368801402e760004207b064002a083de430003e8801819e098003a0800137345b048042114c60001809d230005c68a1a800100816711000618803e17ae14003c080023911ecdc806a0800683214d70803e0805567024914807c0884121000054853008028db00064c801c080384b01e1a48002080004f04b400803404d3880030,
  0x8024af0018ec80ac01d8740096ca3638001e08000c508002770b5255006e312ac000760818929001464800c0e6d9c0078bad04400960800a673206a08012561864001e0639c00044a92f38000a021f6c001a0824827000170803a02304c0066065eb0003265bb1c06460800f950d3a40803605e8b40030058bfc001a08000df0154c08016080077304e0fc80121b3810001aa3fc84004608072cb017c708068089f4a3000020800c0b22c800367c80dc0036082e3990001f08024080025108005ab00d05900060820a550008fc800401a1540036080006108000890d4959000ea3e494007608fca0003c1133e8001403a70000fc2873f800880801607002c28802402eb90000806406000c008005cb0030a0802209464950000248078080061f0091748020080004905de44810e0800071b31550807cd5f97803b408083e70001b08006,
  0x213e80006c0800d550091e8801c1a6df0007a0800a3906a1ec8012080391d02dde8801e0800a49004b64801e08005d50b13a080520d59cc000c0804f8500f90c802c04f33c002a0803533001888803601f5ec009a0852d800026949ac0036033aa8028876fd0800be080024b0b6d248150080c90500150c8146080051b01cdb0826831cfe0015e0802a9d03a994802808004ff0d24ec800e06c9880046058fbc001a08002230800329031e9900280cd0c8006608081df0023c48056109ed0005e0800d691337dc803804a00c000608000c103cce8802478c67000400806d0f0004508038080008908a3408166080d4f900804c826c0801877001a84812c0805aef000b24800a08023e300a35080b40801567007ba8803830a3d8001c088b0a3000120800203718c0096080029508003d1019d91026a1500d4001023a45c000608002cf00d9b0804e08029bf00e52c809e46a1b8001e,
  0x353cc001801ba24006053cf8c00280802b550021848008364dd4007808a20d300001c800a0800f7f32d918803e49f3cc0018080151700569c808285a808003808de07d000028848a22bbc4002a32070000080801b7f00b93080480817c030001608108387ad000d85292a000240d8f68008e08050d5000da4800608010250010b0800e080470500d34c800a0d5f00005a0a827c000808059b1000dac800c088393b0000a480240bf299f0000048054084be8f000194804e0800043038f1880040d5a50004e324684003e01e7e800220fe2ec007819c2cc0038d75f34001e08008690a583880a008001eb080035b02428900d81e8ef801c2b5c6ec037e0800e7d45829880a46b2820000a07b774017c080226700c1cc80520804eb5000e10802a070fec000602541000a41a20180012080df4002a08054f70103908048,
  0x804c0700039c805a080021d0090188042818a3c004a080416500049080120805a290012d480b808043f1002c6480380af76c00820803f370171d8800c0802f51019830803c2800003d1ee18802a029d540018080022316707c800cd977cc0014080065511056c80760800281007db8800e080074b01661c80c6080059302bfc080460801f0100db2481163b1c6801e608001fd44fd948040056f94000e0800313008ce0802e080011b010c74801e080b08700019880061108a400062da9b0000208003a9ce049480be19e2d000060824a5100027c81400b206c009c0800529004474819608000e90800641023a01023c0c2e58003a081c41d000294802603aec800b803bb08001403e590003a0c7e84000c3e430c000208ee8fd000020803a08005fb00791480140800551064cdc807608005a7066fa882fa1db20c009208089db00020080e808000c562bbf0801808015c100a800802608004d5007964806c,
  0x8015c5003e1080241549f8006019930800120e9a6c003c080b04100543c803c4cf104033008009c716dff483d204afd0007408013450045f8802a05aa640058282f84000e0800a49a1ea38802a0a0c040024080e8a5004eac801e31d17000360e873c006014666c002845e304000c0801b6b11a80480200d471c003a0801f85005ef8800808003d7009268801e084ecc00662a205000060801c8d0051ac80180819c550005fc8006099f68002a2fd76c008a7df36000460b41bc00560818ead0006f8802e0800985012e1c808a04c938003e4920dc005e0800fa703aa408026080908b006fd481320b0d70005408011ab024fc881aa080049d0d176480482dd174003a02df900054080034701225880241d0ca0006608290ad0007bc80020805c39005a7082b802a020024621a78c000a1449c000a2,
  0x86c60d0000a8800229773c00285009c4006c3b72dc000e0801d7100133080c6081c3df000794810208050fb025640803408001e701f6088014593030000c0807efb010408802a08023f900a11480300800517073414803c0808609000364808808045c704917c800e569540005808030a3086f10800c080249b04816880b60801633000cf4807e08207df0009b0800c0858745000058802a083978500020c80e40800f53004d8c804208101270059c8803c08009e3319760807e3cc28c00a8077dac00640bf6dc00744bc5b4005412d1d405100717bc00360800283019f10800603922c002808022bd07fa34811a08006d303cd20804e7060740014083bee100004c80f4146c9400320831819000650803a0facbc001402128c004e0800d3d0014a8802208005772a483c806e080036d01e128800a080035b080037300563500120800089080021d01ef010066131ea4000c08024050095948032048de80004,
  0x809b170001f880d808007b5663618803e08c824008e0800c2f023070847406d81801c8045858000e0805cd7007d74804208023350033b880340804577000450803205a28c00101c2b64000c083e3bf0001a480447fa894000601eb8000ea145bd4000c0802eeb012dcc802a08000c5080035b016c410010080351d0229e0803e081f96300024480280807a05013254803e080276d000bf8804c08009d900f9c080aa080222b014c24803401a8ec007a080025702423080243d7248009c080146f005950809a081dea50011f4805c5b4654006c06a13c0016081068b0001e0800208086b700fa7c808a032168003608053b9026ac4801c08d1740026088696500002880900e24d8006a08003d70ae81c8020090dc4021a0806caf005910849e080cf19001704801a08028210022c08004080020903a338803c08018c70050408060080131919d40080181dba100014261458003a0823bcf000a14804e,
  0x7decd4005615ddd8001c194df0001e081f3c004e1cedc800180809bbd0086b880800b0735b000008801c31b2d0002c0805297002f788028214f98006203ff9400100802221004f148060080082300690c802c08036ad04c21c804c08005a702d98480440f473c004e1f63f0004e241f7c004608044ab00874880a40802c930043008064993af800ce08009430602cc8060080009508000970a8dfd00a069f4a40108420fb401ec162024035405cde4000805a3d40012183338003604ca2400529a0b18017008010bb0171088006086dc1500007c80060853837000130803604d59c0112080325d009b40803808281870003d0807c2124780038096f8800160bf43c00020818f35001e88801ca56900000e40f4bc001e0424b800540802fab000e0080360ee7bc0030d14a3400360801b6b18de288028,
  0x802cff003d84801c05add4003e0805347000448804808002f502525880c607679c003a0838a47000168803608004815f4b7c80240801e4f1064f4806808147b300029c8046080024143720880503f7418004e02d23c00302575c400280855a1500003c801e0822483000b40802a0800239011cdc80240800c3109c9548050138efc00a208004c71156c08048614a10002a395504003c0228c4002e08000b5036ee8807808000671029a883c201f654019c0866f5f000024807205455800ce08001f703736c805a05d4b8002408013270038e080466cd02c0014198e6c006c080a89700362c8010bc913c00320811fff003b90804608020e704c344808a729db0006c0800dd3007d2880180800da300c1f880120504cc0032522be000340800a3905b63880380b21d8005480e820009c1b3488004639fd8c002c0802b13000de4830c0227fc043c,
  0x8013c313218c800203f22000462ea91c0024080003d0800047429e4d0012080224f00aab8805607cb0400300808cad00551c8016080016f084bd0810ad096fc00ee08002e3006000801402b168002a0817c590005b4801e08003a100cc88801e254374003608000956f20e08004092e3800180801a2301ab3881346bbc00010e40bbcc00228fb4a00006080124104aa24806e08522d100011882ce0b4abc001419f1840192080042502e310808a246484002808003f10058a480660868a070001e0805c0817063000428803402b68000ba0800bf52b4db4802608020a1004dc0801601d0c4002c177dcc001c0801b250031a4803c807414001208007bb02dbb880260800c25605f74803408000b308000d3454e6d00620801a11000a708112051a44014c08057ef0002a48154081937b00024c800e47a9b0053803f60000240800043177168800e08035710004b4801cb556cc0014,
  0x807e47003f2c80069de81800040800503004ad080020b912c006c09c0dc00160878cd30000788062123c7c004c080131905ea1c801a06c1d800400291d80024080308508b650801408014cb01b508805a080e2cd00026c80660519b800820a662c00480800dcd09d98c800809d3c0f00001c80ba0800fd1008210805a0801e0b00172c80ea080139f01afc88016d2a704005a3547c801ac0800e3b00a250801c08056890037c8809608005ad0f01a480a80801ac90a782c81b20803aeb0038f880a2c867a4024c1f835c000a0d1388001e080b33f0001d4802007dbc400180803d75001e04801608227a7000c30803e3aadd400428373d0002208003130346bc80028d3b6800402e84f80218045968000a08024410017f480564b4df8002a0833c590001fc808863b6ac00fc119bbc034208013f30066488044158090001004ec900036,
  0x80ca09001fd8801c080eac5000210809c9ef898000601d06400da080080f00da6880c401f230005001b6d000720802a4f0714c482082b88ac003e086139300004080060803e2f00305c800c048664004c3fe7cc003808abfbf000034813c1ec4a400663900f0006c0de19800aa0800557002fe4805e08004c1003828809e060b2c03fa40fd58003015edd800381f4638001e08070790042ec8036088679b0000408016100194003e086a0d5000058806a0351cc00140823e67000094800c096f6400ac0f74ac00060800095080009d45f361003e0800d0101b2ec824c080328d00898c801e0800f29002b9080160800301006dec800c08168fd0000cc80a20800d55008028803008005cb00cc7881ec0803533031cb0809008b6183000030802c057388003c0800c2f747e60804c0800551007368806e3f835c0028081432300332483481a7a74000608007b5002c40800e,
  0x85d40003e053f540028080094f2b095c80420800025253290802a0800923002364804e60558003563836fc00fa0824b9b00012080800800269080074f0092e1000a08023a700111c80620800dd30416d880365cff8c0048081d7a10006ec804008069e300561c802477045400feb6e62800ca0802e9702b7648048080569b0002f48080060dc400120800db712140080189343f00118606ba001fa02387c001e0f1f30000a290afc005c94262c00a085eef403de0800751008a48814408167630002a0800e08a30a900001c80526608a00020024be000e808027170023d0816814e9800008127c7000068068ac002a6f6e90007008006d3006c30801408010f10564b8811a0800ffb0b2544801008005cf012cb4805c5fb97c001e080049300bfc0800c0803e1d002f18804202a97c002a080496301b01080820814d0b0026f481280801a4d0058c480ba,
  0x3b40e4001408016451173648040328cec00920803865000bc880244bd61000820801279233ebc80360814c5f000600802c081d203000598802a08fb4c0018080050908006cd005aad00043f9f0c002a0801d8006e0800a630017d4800a01c638003208016db113adc8016062118012c25a97000d208025310869048014080035500ac3c80240810747000b5c8052080006d03eaa8802c0f39e000300805f47000b808060024c4002aa080040f02ce5c8110080064101bf6482a607d00000faaf4cf4005c080238300130c801cb703cc001e0800e9510842080120807db7006d2c8032080d991007e98801003a8d80090082ffe300028880cc06eb80000808002b301c250801831ad4000540800647006548804847ccc8003a080014b24e79c802aadd540004e085620300015c806e085ea1d0000b8820e244824001808010a300a7ac800e080015d080074b00f7a1000a080916100086480c6,
  0x239c0c00402a3bac000609853800060807d3b000744803608003b92b0e60808a8684c4003e0a038090000108024080c317001108805426d5200040081bb2d000120807808001bb086c70800e0d025c004208001c10245b080103b59b0000605931c0050080f21b000c948022426180005a1ee94c0036080040700b3a080748b0f28004631977c001a65eca800228e42bc00b4080a7d7000bc4801e219c90005a81e5bc001208000671bd8d8806c080014b022ce082280cff9000b4080205f0098e88372,
]

theorem S0 : RSFrame.seg 52065140000000 52065140998550 0x410400000110500155041154111451455451415451555545451441551455411455545051555415451415510451454454455555455555551455555551515515515551555554555551555555551455555551555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555515555455555555555555555515555555555555455555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555551555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555551555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065139991808 0x0 D0 8018 = true := by decide +kernel

theorem F : RSFrame.finOK 52065140000000 52065141000000 52065140998550 0x410400000110500155041154111451455451415451555545451441551455411455545051555415451415510451454454455555455555551455555551515515515551555554555551555555551455555551555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555515555455555555555555555515555555555555455555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555551555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555551555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065140 * 1000000 ≤ n → n < 52065141 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065140000000 52065139991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065140 <= b) (hhi : b < 52065141) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065140 52065141 RSData.cov b hb hlo hhi
