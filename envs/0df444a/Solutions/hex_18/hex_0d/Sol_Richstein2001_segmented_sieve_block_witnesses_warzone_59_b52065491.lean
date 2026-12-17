-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065491
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:14:55.025074+00:00
-- url     : https://prove2.me/submissions/1fcc8be1-f920-45c4-9adf-5a4fe926a707

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065491. Every even n in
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
  0x37a04c0012080201b006690805008006554d8ab080e4036f8800a00800251080063d009df90090080263f002fe8810e0872671000174807e65cd9000a40747f8001c0385b00002056c6c0042c531b80016050214000808079690033f4801c019c740020080008308001fd04612d000a080040f057c60800e22626400ba09b4b0028040d4900336080fa9900011480622a5620000a080025f0218f480262933c000240803701004288801808005db02ab68802a080433901115c801202e99000b808079b70052e0820613766c00409d737c004e08006c502cbf880141b5050001608009ef992de48054080174115fb048014080d483000bfc80540808b21012ca4800a042858002008015b5000fe880181fcaa800180800515007fb88006080922f003c4c8018081148900021480100801613000dbc805608b0d0003a0801a7b013eb480120fa75800a40812aff000f7095ec,
  0x80403f03d5d882d201aa94010c0800161080058100e0dd0530019dd40016080004f08002e303888100321683dc003015bb0c000441ee54005402c8740002085774b0001b88018357e68002802bc080012b1c26400240800f430c186c803250099800100c72780014800ab000f605b34c000a1db23000021b0af4016e080664700521080ac08001fd0a3bd880f0080079d751db880c212d204002e08000e308002dd05728900367601dc001a39c0880070080041b00a1e882d2080e61500059c830a08035a10015c0809c0800cb502e4e8802008006fb00804880480ddf480046080511701125c803c0802e3f001c2c800808071db00710c8040080202d00a0ec801408118b5001934802449154c001e23fca8005e3cc714000e0da8a0003c08018df082018828008534d3000048805c0816f2d00037080160815f9b0008c480320800d210672e0800a03c984000c,
  0x99e5240058080510700060c80c6081156300016880c61a150401460355100036080134f0266d480182bb5bc002408006fb002734801608000c50268e080142eb0580036544a5400460816ebf001ec0806e080081506dc24801c081e71f000234800c08065710002f4801e099018009e02563c00340805b8700075c802c02d8cc005e080006705a120806206de34062e0801f97028b00802648405400cc020f74003a0e1288005c1e449000dc2b885800901c3218001a121c0c005808072ef003a8c802a0b0fa00008aeadf0005a080603700b2cc801c0911040036080b23f0001f8801a083064d000064807c0b1aec003803a37c001e01b760008a0f719c00060833dbb000080802408dde39000028801206c544001008004691beeec8060ccc39c008a0800065076560801e0b0ebc00c208047350036e081cc,
  0x8003f102a60c80180b6e8c00060849715000078804a0b50b400e2092f40003202b96c00460800c5f092e508012038e7400183e3094003c05c6c40080072a9c00520801d7b05fb20804e0800737002724812c08002e3049c8c813a1ce2c801a208b7b81000054803c992d6c00d4021e74001247a9d000100801ecb0105f08024031d88001a15764c004808259c9000094802a09643000406d10d0004890a560005c0815f910001a8819802cb7800400b5968018e04d73400d208015d700e7e8802808055d9000be8803808338d1000548800408009f5014c108002080e5a5002174801e08004d5086f30802208009550153cc801e3f9090003c09aba8300001880660810d9b00021c8078082249b0001a4804803c774053a08013d9090678803008002514d43a88032052e74005e0801ea1008f588014080011b74501080de08043690005548168,
  0x5bd38003675244c00722d6ed8000c08000830d1920807608382c900006c80180805dd70278c4803008002650ded8c80020800d4f01bf208006437c9c001808014b700a71480640800a8500162c804408010513e73bc805e043278008a08004a34df99480380801e3d124e3483b208042cb00057085102f44500012080167500108c803608001676c9c00803e26b39c0022595bc0000205ae240012733918000c7d8700003c08019b1009cb88004083535100018080680805bf10143908078bcd5c000180802947000bf080660800dcd045154803a1403d00006080c22f000174803608008832c3a78804e0844f7d00003c802a2170f800960804d8300402c80b602eb700036082e5d900005c814a09aa66d00001082bc338fb800920800e3500aedc813eb7da7801b00800301033fc8827c08008238339208016080fbe300203480080800089080011502272d000408012bf000bc48018080017530fb1c800c,
  0x8005110681b080420295cc00482ca07c0016960c90001a0864e1700010480a00809cc1000fb480120802573001b18802ad8c87c0032080149f0015e0804649e954008c64427c0018080e6c500011c802208043070003d881580800ad96c825880460801a6b00306c8014215fbc0078036adc08640809bc003a081df4d0010388002324e0c00280546b4003008014e700375c802a080005302bc508026080185500285480367aa4480016087d4230000cc801e080565d011f7080f0080be7f0005d080180823f3f0000c0803e08006f703bdbc803008fcd4000a1f197000660821dbb0000b4801e2c8c380084080161305dcc080240805a770004c8803e0bf6e4000c080586d0004e480600800935005b1c800c0800251083b94801608083e900066083500807973003d40816c11b8a800b4080010d55200082b2115cbc022208015650018d880a80846969000228801a415c840006,
  0x80118300c208807c0806e45006150805460562800a8094f98000202fe9c004608001fd0238f880b4035ee0054c7fc6f800840801591332e80802008001390df640802e080119b03ba6c801440b164003c08011fb0229cc8022080007f042c008074058eb802dc080280300da20803408003cb09f4c8803204ad34004c083359300036c802008024cd002b0c800c47f254001603184800562d7724001c28df9400200542cc000a08000e501f2c0804a43b9c40112080025f009d38802a08001c1080076100fb7d003c0802bfd003f84802c1f44a40054080166d03b9748018088cb4000a08002a500cca8802a08005d1005c64802c02249c005a0800b11012e9880242396b0029e09fce4067a080661d01346080240801b47000ad880040801acf09a4d0808a0805a85001914800e135ca00004080684b01747880322964ec001602f508002608010c900277c8006,
  0x4cbe401b20800257036fa0820e173ff400320803ba7008660800408b9f800780807277005fb8806c0816ecd000c90801a6f69c40010045324000e24b960007c080038f085e188026600e3c006608018a70cbef0801c08000671195688002086e353000074802466e90c005e03225000060243b4002c137dac006044c4d40064080096b9b5224800e2c6a98000c04df90003a05dbf402d80800cb300330480cc0800b7b001e5c82ce130cc800020803acd0022cc80420806917021c508054082afb3000658800a05985c0024080875b00218480786cc5dc0020b6228c00160801091283410809c382cc80008082d5f90000688066080003d51110c8054080089f052a0c8006080169f005488802a082303500023c80dc24c5c4000809cce8b00001481fc08032750075b4801e08b5dbd000018802a081aa2f0000b48078091179d00003c806e08004190039088018,
  0x8019ab0067988008083ec7500038880de03fdf4003608008db0a82c080585162d0004e045024006208035d5000a1080ea080059f3c7e34803a446bc8002a08033a3000b34801e08112cf004a28809608015433173dc801408007b500598c80160801a170100c880560f0f8c05e8083663500019c804c0802203026dfc80720462600012083d90d00012c8048cc393c00061c4ca0000c86332800120384cc0036080a6cd0006488042080086931f9ec803c02202c001a0baa58001c031ef0003836a8a0003602221c0076ad3ce8006208fb42500004c81000821df300090c80180802f81003864802a1b0a800030619da000142201d8002216ac04000608016cf286458802c0800af30ae7f0805a01da6400100800d3f1c38cc80860801d1b0017f0804c05a918000c11f94000142f244800183838b8004e0804109002b948544,
  0x12e800028805f45000400811ae500243081d60804625001de4808408148d500120480420800dfd003368802a05b2bc00480809c49001c948004d932cc000c0800e57009e348078080045d0cc9fc80020800c070016c0800c2089b8002e080008b08007cd0201fd005c5af88c000a080326f06c600806608117a90000cc80140800283005aec80880882fc005408011d7001b548012081683d000270801a08001a300ac0c83164b20700150080023909663081f21e42b4001408001d3080035902381d007608000bf0800191034ff9003ca6b6c001261a22e401f808008330c1c44801e08006f70085c880141eb5a000ba080102b002d2c805a08c34f700008880600806e2900020880305ac4e8002a080b91d00277480120800059131de0805e080060d0c5514807a080019100a5b080a00804e79001a70835002af7000240800fef1fd278801e0815295000c4c801ea843100070080021d00753080b408009c700214880a8080103904345880c0,
  0x80178d004b5c81ea0850a950001f8805a087a1c7000024809603772800d4080040f018b2080ea0288ec016e08007db5a7eb08162080035b04691c8034a9c644004a452a70001c0803b2101612880423f91bc000c080480100fb048036081193f0001b08090bdab90000e08011450016f4802a3ebf6003a808000491228708022083e15b000264806008ffac0054052584002608011050184b88012080017b015a54808e0803e6505e0f8802428b69000740ac7a69000008804c045ab00072a295c40104080151111cc84802805484c003008019b5003b1c8032100af0000608013eb307c24802e0802c4100d2a880bc082cfb10000b080a03410d000666971f4001208c7c0010a1da52c001608000711ffe008036080035b00651c8012080804100105080380ddf0001d82da9b00044080031d0158788072081b3fb00028c810208003b9bf3920801c0c268800d4,
  0x138de0002c08029f300072880180800e594b59f8801c0807bfd0001e080322ae5f4002a0a4596500000880120800dd3045754805e384dc800080800c410053c8802a0800fd900104c801e939268001803993800409b5f98018e08011e70cba5c80f0080370303fbec801e63cb8000acd73ad80032088a8ab00001c838408157870014cc812004405c002203136800300801d35000e28812208005fb0082cc8060080dc490002cc808e10df8800661a009400e40806367002c4c801e6fd21800540818de700084080243c9fd800180804b0d000c4880060281f4000203ee78001008008e9178ed8801a0376b4005e01d988002a11853c017008037610384ec805a0801a2309be4080243bf188002e0793ec001e08091c90001e0803e833c8401ba280000b2022f080060807303002544802a0800649004350803c065778001a03e6b40054,
  0x800a21002fb08082080055708808c801407c93c001e066998000608377930001cc801e08005bf19456080340807eeb000f48801e080440902199c800608005ad315cf080240330d8001e13515c001404d21c003c05b934007e0801faf00875080480801c99008b008136080089f3916a482b4419bc40204132fa40306080312d01e958805402d4f00088863460009008001e7079140801e34f644007e0bdeb8007e047004002a0385f80002bbcc34000608002a505a848800a08009430187a480b406578400260801d41009e60800a080307900fffc803c08000ef23d36c80143e8594000a08003b305b8a8802c0803f7d030ec0805a360cbc00300cb2b402380802e8500bc7c8138080336b04fe0c800c0801b830046d4800c04130400060800f29003390806e08014e70736cc85f80800b3f00402c80a2080003b08000e34d7d81002a080103f004be48024080244d000aec8042,
  0x8001f303b634c042100668003658551c0032084e9070001588024080024b0060808046080036d01734c800608000e301f9c88014080602f00064080183fe1500006100000bd61a148070080032b0221f4800c304b3c001e080092b2831d0802606e0cc005808076c3011f94808a08007ed006b4080f0080025709b52084500824a870000c0841a080592102a54c80480800191aad06c800e40c4200034a75788001808003a908007eb006499001205004c001a0807b3b0005b08018088e037000040803c08003b30317a8805aa19c0c0024080ee7300021480900800b47004b4c804e08001b779ef5080160800277056d54801208032b3058d40803208016ed00bcfc805e08005d12323e0800e06041c00ae6379e80100046158003c0800a392a1b90803e6150bc001208016750df310801608005f300524484442659a404d608001370bdbf0800408140fb001ae88006080061f01ad9c802608009070062f0802e14a5940032,
  0x3371c004380806d0d0006508010082097b0004b080501a9870004e818ac4004207b470000a080024b0b8d048012233238006019a838001e085d64d0000848006080018d00a8f08014492248000a0800653002ba48036080855d001f08800c0803af300c21080081d0aa000280800e2f0192908020080120d035c5080a83bf78000ac0800d2b647aa8802601fccc05e208007371a4038801c080008b02f160800608011e70069e4800661c008000808007db0029f880286daf28004e08008cb04e69c80120800f59004488802a0800599070ecc8018080021d07cbe48008080c24b0002248034080094f33432c800e03d850000c10047800d619467c005a13e55800aa082b1cf000a1c81801d94ec01ba20f2b000140801b3715dc188016095324d00000c80320549f8003c080247f004d60819808002590091f0837e688a2c0162084b697000070800408351eb0001988006,
  0x3cb2c017a080a5290005e080d607d43c00300804c7f004e0c80d4080013300df3c802a0803afd0039888036080b9ef0083fc802801e534016e0b364000b00801e2b01fd60800a11ed4c0026080153d06058080289bee90002c080020900707880281565e8002027ca88003c9411b001026458140172080009d0881b8830008007c900ade880500801549002288800a08009a9005c94818e779218004008e2b2300001880260802fdd064064805809db6c034454c434001213e550002a08001d3190774800608064f9000cd0801e08002a5010d9c8004080079f0366cc804e4322d0001e15d98c0056af58d8007030f4f800022d527c01060d870800ba0802d71024b948014080009508000c703ed15001c9ed084005010054c01240806305001644826408081c700024c81a090eb84000a080e375000300801a083f48b00050c809c0816fd9001d2480ea,
  0x671adc000c3f448c00100800b3f0114548098080019952e434807608001f702ab708002316e040078a5808c0046040d1000242a9f78006e08cfd4004c080dac9003114813408030fb0004ac80a60800cbb0025e0803c0c5208003213f03400220801cb505e68080200c9dc0005e30d65c01e2080b01b0076c0831608038050012fc81ec02c19c00300804b6500281480780330cc004408bfebd000044804008b0c8f000024801a0804c61012dd0807e0804a1d002734801008bd1c00200800eb9022cfc80dc08000892d2b14804404badc00120800db700475080040354d8000608bd0400e608008710071308048080006d0abe0080c0080003b0800125085a81003a0800959001d4c8018080151f0602c480080801655041324802a03564800580544680030084780300016880260800c5f0192c48004070eb40066028c3805101c4328006e0800a13002314803c,
  0x36887c006408027a70ec1cc80ae08039e5003a50802408001af280db8807e41cea4000c0387cc004208018e500219080c8088120025e0a252c00280803b0300b82c85640855fd900017480082e1074001c5fc9f4001402c34400660800565152e70804822ae40000605797c00d6080055d2bcea88072080a469008d24800c0800b110b9e748012080074fa36878802c0e1d90002a080016713754c80be0800035115ec080061c27bc00080cb28400180caa74000a0801ab109c660807e0643740156495e58009808000610d84a880820814d530000fc806002498400020800a6791c6c0801c0450780108a7593803f808222550000688276080075500f69481cc2c48940006080061f03f3a88006080208900fd5c8012217788001808006bb00da288038100007104b59880600d58a8007c66e790001a08001330800463014e850040050cc4002c,
  0x3954801c6080ac610009548264080004917bb3c800c08006d915672c8002082d593000818801c0801a21002ca0803c080050b01b798816808005e705e9f883300800a3d00c4c8801a080429102a19480105254a4000e080049d009ed88040084fb950000d8802c050db0001ea21684001605ddf8005008058d3016b8880180804eaf000ad880180800d03002168800608002950139c480b823cdcc004225aef80038996a48003a080018d009bac801a0819cdb00043080fa0804a23000f6c8020080142f37990c823e0dda000014895958013c08012c1002ee080080d7d500028080006d53f100804a0803d1900055c825601a7c0021ea498b40066081073f003cf880460803bad0013a480120801b6b16f608802603460c00d6082533900015080a8080003d08000970c1441001a0e14cc0022080335f0004c88026080011b1161ec800c0807b9b007b64806604c988003cb432200042080fda9005a148054,
  0x8005d100309c865a080025f010c98802626cef400480800ed5001a5480460800b8902a300801e60732c005a6e1f900008080050b00d0008018147dd0000c08001c101c50880960eb69c001208ff3800280800925107e9880060800683620d24801418fd4c00061df278000a08004b1b388e4807e10000115728f8800c080285d057f9080c073095003b6640dbc004c552bac002006493c006028bb8400280e3e1400ae9b8f800032082e8b900014c807e0814aa90005e081fe19ae0c00c008011f500116c8094083c6a700048c802a08024a1004c6880180801bd100a5a880320840e67000494801008072670075e4805c0803db501fa8c8094080016102b5fc802a1d4e40001208f264b00003c801408009051c906c80480801bf700128c80a60af788002c08005f307fc40800c0801f9900125880100803dc9003a98801e080057756205c801208000e908002570f67c9006808df40b0000588048,
  0x569b8001a08f65a5000034802e024dc8008a0801d8700143480321daa70002a24bc5c001c2a53c400241696d4002408089570005948018037d9400180a8c6c003008001511f296c80200cd394000a08001c9009a20801a080358d009fbc80d6044400004408081bb000a78803a08007d3137c7c833608020ab0017e8854e080149f10a1c480180c15ec003c080531500a9048006077a58005e18582c0024285aec0074063964006c0800e21004dd4806608010030013a88010107e0800360803d43009d8c8012080035b12688880bc0f7f30006c0800581078638800a32c3f40002080148d04bbe08018518d70001e080048137541c800409bae4001e080078d0036f080720472a400087e9ba4014e01d76000065613b4002a6eca0001560985d400800837ec0010088f44300005480a4080030100bb6480e8,
  0x475f80002c01b338000608013bb007cf4800403bf1c00067ad6a80090087e2b9000108828408010a30017e082321b7d7c0152c94dc800c4080205f0018f0805a080012508004cd02d75d00320800655326768804c9673e000360719ac0038080058100434c80100800b2902bb248026080036d25d2488024080327b05da108046cf618c00bc136dcc002a170a38004e0878d3700005c810004ad54000e08003055e090080820b0334005a0801871000eb88006083a2400020800d871e76e881720800233128784803c08000ef063f9c801808002ef31292480329328b800360801c09000cd48258ad5a24008807db5c00f8080524500096480a20a40c8036608193fd0000ec80a6080051b002df0800208069f70006c4800cd01b94002e4c060800500525f8005205fb14007e080612d001d2880320866cd700013c8118080485b001bfc80240800493004dc48012,
  0x80016705772080e02a15e00006a68cec000a0804417002b80812e6b860400e80805a3b00b5ec80080800d3f00ec54807008000fb08002bd0baead000c2d630c0086080058f004ac0804836e1100036080b0bf000b6c800a08008db0018f08026270cac00dc162d2c004e08002a508205080840809829002ec88006080046300c27c800616563000ce159514003a08011ab016fe0803c0661f80074080337f003a008078081df000f60807b010104b4846e0a83faf000008801c092f3d30000308006335814006e08002ab629ab8803c026e70005208002836a476c8008080951700037c801608000c708003d70771f10068080c301000b0080106a6260008c67a318003a0801ec104260c8060080041900897c8006063c18002a0802e2500b1fc80626f9b9000160800b470102e480300ae20400180800fa3053d24801e08001e7007758806c40d5e0026c0803e0901c29880dc033c300048,
  0x824a730001d48270041d9c001a0801a89012c3880840800f4d046a5080280800115286a40800e08439030003148042b618e00108177a90001c080ecf300373880560804603008b6c8016080020b738c00803c0800655011b98802c2d1670001c0805afb0170888002080246b0081d4808204d610002608001671873dc805808033fd00459c84441a24ac00b60851c8b000100807208003130a564c8004080619d00b8d48020080cd49004dfc80223031500020241f3000a208078bf0020cc801c0618b400847c968c00265a758000a20808ecf0022ac80420825121000068802a08c6d0100006480b2120f00000c081b9a7000528805408000250800779076441009c080103f1e8598804a39eb840018d117ac0034080115919f26c801e080026902fee080300807771013bc0803c080183b010b18808c019bb001002b1430034e05580c0278093944004626a708008c083f7b70000808010,
  0x8156d7000da88078081d6f90001a8800c08009ad00fc1080a008b2849000030807e0bea64000839aaec0010080835100162c801a080023974027080a808042230004408006080045d0467cc80461f3008002408000c108001010e3b2100c608006fd01251c80980824ab500049c800a1446f0002a08000f105ecec800224de88003c080146b16bdc0801c3b26c8006c09a830005c10000474879d880e408005cf0c017083a608039910012cc80620800a930039a0804e0d63e4033c1270c400040803e1d016a7c805608000a708000c50afbe9004c08068ed001140804208000bf0d45bc801e01c20000266664c4005208092b9009e708012081b91100039c803c08002410434c4810a0824019000260806a08013ff06543c802c03cb24001c0805d79001404800244bb880028080010f08008290140e9002c038e30019008003a10d3cb08018b40900033204228400040800821004c8c801208000e9295a10801a11cf8c0208,
  0x80006d0800223075e2900d40800065080016703265102d076db90006030593000220eeb54007208005f30033788074080103f00290080b4252d2800a054793800304342f8001408016e505ecf080dc05f08800120801cf90234248008081ce05000db4805208001330209408090084f8770002a0803002a0c000120902f4005c06afc40474060074009c44c0cc002e915cd800260ccd12b000004801c080028708004c10148d5002a67b2d000300395d000780801efd003840804808092ad0003f080ec19ffa800102d2a7800386f60f8000a084072f00003c80120805399000e7080020a7c74004e0801f010083308064080150b0019f8800605e98c013a080543b001c28811208040a30003b480066d47a800f01db218004a48ebf4002e81b268007a080e65300242c8052125c1004940aec9800e2080440b001194801205da8000a4,
  0x8368150003108072080137b001a8c80361acce000b40271480084d8a3f0003004a410001c08000976dd5f8805402af900236080094301ba94820208001c101d58080120765b400960863100014054e0800a008009f5042648809208001c908003b9014265001e0801d6918b6f8802298427c00080849f5d000154801807ba7c0022089cc41000060808608000c7015674801c05ccc4002a080083319117882940f31e00174080004f08001cd2d1e1900381d0a880004067080000e0805efd001ebc8018cfc43c00ac744a740222270df8004402eab0003c6df6e800dc08005990107a0808409bd4800a4c290f00036080582d0152e480065967e8001e08032c900604c804e085158d0001c0804671c36400ec08003c707477482ca080201b162c28803c08022bd003910806a0805fbd005cc4801e08012b3314c4080140838249000178801601de5c002a,
  0x248ea800c417616000f068064003d80223b0003e11d284002408000c537fb7c802208016d900427880086ec2e8003a08726d300003c80080276f400880db06c00502525a4002408008e100896c800c1a194c00240800b9b0bf9d4800c08107e70003ac80040800b3f0030e4806209a0a801d4080178d07247080160665040030080013909621c80364029a800320e791c0364082f5eb0001ec808a08015b53211088018be15f8002401cb60000e08002839b58a4803c837844005a32d988003c08012d1003fe08042080b10500035c80a008002cf0314ac810847b64400c237aa38004808000b308001cf213a1900720809ef90020cc83e20826f03000450808c14b1980048152ea80016080363500a05c80206eaefc00047fa424000663a248005608001af68009c80a008005b30073148050500474002a7b6cf8000c,
  0x80062b0dde50800c0800053080052907813900480800371089ef88026080527300dacc8096080bb4b000c10800697829c0004d1730c0044080327701aa04803c0bdfec0034031e5400120743100036105ec40042060360002a37d34c0060080232f13470c8024080220f000a7480060cc6780014080051754ad3080281800005603900801e08c0640026080223904eec880c40808cdd004710801e08009ad002eec80181228bc016e0810b61000af882ba08128a50000f480ac028df401940800337015b8c80701a780401c208000c1019d7080c608004bd0ec0c48048080005908000b5a27efd004e0805aa9000d68801a080f5630002a4800608004d5003458800a0802417002724809e08027c5013348803408003c70d7fa0806808071590110b0804e13957c009c2e9e04002a0e34b8003c09443000480545e000780800773c47690802a08003fd21566c80820ccc48007e0800edb2cba64825a,
  0x8035d50691bc80320802a4f003a308010080380503975080c8168ec0017808112b1004a10817608084f70007fc82163d16d800be08029e90075548006080606501c3b0801a08001253533ec81240800a85065244804e456d98005033d588007c5319000030080003d07bf60801a0801df900118c8208cb9f34002008002dd007ef4808e08001a50fed008038080f6530004f08022614de40026080001d0800053392601003c0800301346e08800a080e58b0004ec804404a4a40052080024b06aab8803c080132d0020d0800c08002392ff988801203a6ec004e08016e509be08802c080017f8c4d60801e13a64400061bf038001611ecd40050024464001e84283000826ca674002a080276b01eb58804e086422500003c803c08051f7001be4802c4001d405fa8dd8c8007602f7fc0206076de0015c0800955003478806a0c372c002680fba800100ee4b8000c,
  0x803929009b0480240fbe8c000e08002f5d6606080462ae9040038080475d000d3480660801e71004fb88034080051bd70d9082060391f4045408001393c981c8054367b9c000602299800a41df1400012572c14000a1ffed800480801cb5005da88230059ea8000a04fb6c00a4080a29500d45c80400800f43627e9480840800a93003204800642c7c8000808023c9103168805a08044bf007b7480042a08f4000615c150000e0800167048af48012080119b032c308090c095b0002e080018520ac248008af645c01da080067f0595f0833a996f3c00185aa32c005a0804fff00c228801e0c81e400120260e80012080ba4100732c802a08021af0041a0802a08359dd00024c801401ceec0006083721d000518807e0809f2300e404809a081e26f001728802c0800b5d004130800a01cf44005608018b3000fd0800601ea94003a0805e310238b0807e,
  0x9ea1000880800e710293a0800808091610060b0801e08019a9070fc4806a0803bd7000cc0802c287c7800120995fc00040802c9f014cf480680818f550009d4808408014450017d4801808003d10091cc808a08a50dd00002080060800a61001f1c80600b707400580b847c00a83422f402580818af9000fb4803078e82c0020080003b0800107619d75001c080002b08850c80029b0d98001808000b508001a50176c9002408295c1000370803c0801c8d019708803a04116c0014c2560400de080024bc35000801cc5b42805dc0255f00018a67e20002a0803275004f1480380800be102ae54802208b444f000018804408000b303c070805a0801aab0da5e4803a6f691800480824e6500073880560891040016158c4000024d2b7c00240802cdb0052c4800c080d1410020e48072208f48001202b024002a248e00006aca6a340036080037302bbc080086015700016,
  0x38fc400420d2258003e5fb264002a1f0d68014808005950078a88224080098983509080ac4efbe800480838a07000318801408013573a10c080181738d00016d587fc00360803217021678800e0802da1000dc48064080021d05afe48006080010d0800445013ed9001a0800125041654801e0802605101918802a01f5ac000c0801e17017d14821c0801b59026d3483c408004e10a322481d635fb4000360800b9900cf3480123a4e90002808001bb00ee2080080803c89001430800c08005933067b88004080e1970001508012080636d0020ac804e1a6670007845d800013e019a4c0162602040001a0f09f4001e08017b9001750800c080e755002a58805a081b0d70008d480660802b8d01a0488028080014b86e008801247106c0072080095f00cba0812008358d9000360815601ccd402220837e050000f0801e0800f250d203c8104080028d07b37c805e0369f0001803450000c8,
  0xa76b80024080005908000fb08aa21008465b158002004bbc8003001fee8003a2739cc0018080035968787c801ecf1e4800ba09d74c0020062c54008208004ff06fba0800c0f7278005a08313c003809ff62d000014808406b29401ea09dc7e90000188002132ee4002e080015d5882e880b48a1ec000fe2fd34401bc2a89a400fa080d5c10006a882a209522df00003480a20800fb526e1b080286c2700004208014bd0766ec808408000a30800125153b35006e080d2650043b8800608072cd004b3480220490f8004208006850029dc80901938fc010e0802a6d0504a88038080008921f29880461a489400064f9f8000a808001eb939210804441de08000a6fc1ec0032056450000408121b700046880140917000252260d9400c40804a410339248446081cf910000f88040187ea800481fc788000604f95c0018,
  0x17bc240010065f04003c08008ad0042cc8036032b2000362eb9b400cc07b0cc0006d373d0005a0804e170003b48048080352d048c9c801432477c006408006ad00290480120cc408000e08031390204ac80421000011db1198800a4063440084080c9df000dd4803225fa0800e4625e1000100802ea3001dd0802c1314c80010a778b800b408007130d7df082041aca48002008001150431a880467336140060080018d02f0c4801a080179b032e588058086038b000108805c080020900c860808a08002c50055cc80ba0800277080029500b139042408004bd00e49080540803f79022668802a0800a811a724c801e08000e901b708800e0803c5b03418c800c08013ed0c8a14801e080015146e038803488f800016806c2d000080800083080009501b9e102760b67c400a8080064d00aa84802208002771eb820807e08002c5036cfc8006084a1070003a8801e080357d00dc2c8018927e4c0042,
  0xa28ce0000601ce4c00b8080bb4300338480900d25ac0168080540d00039c80060800a61011208800e08012fd2dfacc80060810cd3002900801608080a5000924803008005570a962c80a20388b000b44701a80048090ebdd000018804e41e344005a082484b0004388044019ba0006408010fd00cbb8802008428b30002a880180841af100005880f669ba7c008e0800329833520807a081934500221c831e081f9bd0010d0801008007bb1080f080e008043ed04c5108288080031d005f008028086ecd70000f08048080109305166080020fe83c0028c34f14001e023df00006c27e64004eba1cc800fc080374f001b3081261467240038080a60d000adc8028080017f2fcde480780800a990014dc800264aa100006080395b009c9480060800aa9022e5880307591180016080064700939c806071693400f2026d0801d29701f401be100009d14201883d216237c00c0,
  0x8a1f8000320803d2d00193480ba08150b900014880040800c83189420801e08031f7006654806e816358001008000c7080026b1392d9001808199bb0008288012080008b02a51c808a080050330120080980800095018d3081b006f9b0003c4d87d800d0080e97b003c7880cc871740011c5d1e88002e21c864001808008ef004d7c802411046c003608000df00fd68818608ea023000054814608005db171110803608012bf038024803c023824014208065c50090d8810e0936fc0020173bb40058c20ed4002a080022301714880ce0f00ec004808004690149248130080f0c500042c814002656400c608003e5872f508052021aec0012084106f0000a8800c080467b045d50801a08010b1002134801c0b379c001401d7d400826fa90800860dfd44035a1fa428028008001dfb87b0880120800779046164803608002e30114a8801a8b18040036080586f015f388024,
  0x80008b0305b880aa0800c410cf484800a08000a3080030504a6d1003c08002b300d5a880080802e85004258806a0801763241a648018103b0c0056080300d0012b880660803a8701ddbc805e4a8d70001a086db8300008c802a080010d013eb8840c0804bb3040b90805437f7e800ba08a2023000024801a08027d102eba0800a08205b50001d48038080d1b10020bc81a80803cb5027f54800ea6003000ea080103f011a8c804e080098f029a4081ea08cd84015608023bf001d408024090a7290000488020099368003408000bf02e230800c080e5a3000198800e0804513000bbc800c080045d008854805201db20010a080f02f0001dc825002ba34006e02a17002f20801d890014ac8026362aa0002e0806221005454802c083112f0003948088b625cc003c24636c000e01f238000c0803ec5001ff0804c080263f04684880500354f8000c08008272783e0800608806c004020efd4021e02d0b8010c,
  0x802e93004a4c8014080999500b89c8048080044315b7f4805830c8ac0078322e54003e0801d4b001700801208000c508001b1151865000c080038b0cfbe48016a389a8006c0819c870000c0815c080028d00a758819802329802e80564a800f00206b800260805c39001504803a239e38021c21315000740330c8002408000353ef800802a0815cad002cb48046091ce0003c0801499001ae88002438c5c010e08334c1000058803622ec7c000603dc10002e082df0b0001a48080080332b001e7c807e0800c31003268800a0a8b02b00000c801a0800d8b09475080300852d000280f1d4000aa0418e4002a08027af0015b880480800c07005ab88048087fcf7000098812019fe98003a0801b8303d98c817408003f5096dbc80b6082c20d0000d083a00252900020080748d00071080362f8b7400100800acf04c52480560802a97017278800a080050306aeb48026080035f1445988010,
  0xe10bc001836bf5c006a7e8640003e0801f1b001dec801cd822d400ae1616d0004408001e7007738803408002c5078fc0815e080260b0010ac80062b3a9800040483900060083670300009080020803ee700274c802a22ec080028080006b04b558809c08008db0046b0807408023b10009f8804c08006bb0ae33080200800dd500c8908174098e4800ba08001df44438c825208001b7114430801e2327cc025c08003f17fb9fc816401dcbc000a080269b0036c080080809d150047b08082080062b004bcc801208019db009c188002080ae230029d4803c0dbf14001208000fb08004ff01d3090046053c64004408133c300011c8052080025100f0f08008080bbb1000d60801608008231a598c80cc08012cd0018b4803c080599900bae480e40800313021dbc807e05a660003808000e90249d082ca528ff4000608002d700cd1080360835261000184800a0cd290004a0809f37002adc808e09df200006,
  0x24c48005a1e5d84002a217ad000080801d69107fc080a0080055d004b00800267441400060804a6b000a3080065d84940006044ea8004e0808e0100068c80780845d0100029c809013ba1c00a60817d1900126081b008038c90007808368226fd0002e09a1a1b00000c805c082b30700008c80ca99d2180062080195b0008d4808a08000b3080022d181c1100420839fc500016c80060803b5300faa0804e0800259021c34807c07c0bc005a2538d8004866b7d800140811f330001a0801c0800bdd171ca88014051340002a08211a900091c801e3b0770001c08034e1002b38804408027a70016d080a0080771b000a50802c1775a801000800fbb015b58803695cc4c001206aff800562e3ef4001608028d900b13082dc0d3a28043e0812eb10020c480900800aed02dbac803c222b64001a7204f000281da8a0001a081b4b70006748018046d2c003c,
  0x25a52800700800515004818808c02b64001661b8214003002fd3c009608000b3080014b0417a9003e08006b900686c80525290c8007e0800407006a2c81d4025bb4007e7bb86802ac080001308007c90c98d1002c08003d11799d880a816a69800520802d4d00473480a808005f3181dac808a08003a100432080b008872ab00004080240805f57005668802a0800fd32953848082020ca00080089120006606d4bc00f60806db10050a88114083aed10001c0802802f9d000c8080259f0a02a08064080fc43000768803257979c000456d0b4000c019884006e0b91b8002208002ab347424803608035c300715882960e778402140800257012c2480960803373040f08802a032b4400600800191686424805447046c009e093f70000a0fd20c00443ddccc0072080524b000850800a01aebc002404617c01260800f4d6555d8805a0800a3d04f5cc816e,
  0x801ca50093fc803601b8d0005cd5005800280800bc300562880b001c8b80078079a180106c43f1400b608002950e7a60802e02cb8c0018084256b00009c809c08001f71b446481d40800025080050317ecd5001e23bc380014080262700d4f0807e08005cf06e62480b208002e30b16f080b6082033b000d3c80e4082ed030004dc812cb0065c01003878dc000c179c4c003e08004fd003d30803408014b713ff68813a16de0c00f6080076d1e1358802204209c000e15fa28001c08007cf00e970800831f0a0000c080099b00291881e00800a670b64b88288084516f000098800a0800e17055764802a080118103bb5080120800259015bdc803e086f439000190804008001f305b2f081200800e7537fb30803061c290012608017ff283eb480140801af300376c8222080de3d001798805a083464005a0800359010310804601bd14005c080444b044a8c800a08299cf0000a8803c1364a00014,
  0x800107051888800ecc49b4002801afc4003208089c3002608800608008830032b4813e0834f090000e0805e0a85c40038080ec21000224803408012d100f744814a05ce68011608034d3003acc809a75cbe80164173dd00064c1cc680066955ca4000e084e2d5000220802426df680096080092f4f1c6c81c01375ec012662fb2000e6112d54002e080413b019968801408002a1012a908054080138704262880164a1edc00060804025005cd0803c238f98005c0800565002d808006253694000608184fd0001a880c40802a4f08dae080369b71ec02100800853050bbc8050081016b00192480520b9a3000aa080fcc500073c80960803aa9003b30831e087065500002c811a29bae001143f716800ac080008308001af3404a10020172c60001c08007c3014088800c080073700b490805697fb1c00400808f2d000dbc809e27b0d8008adc067c001c,
  0x24d2c013408028810063ec804e036c10020a61dadc007808323400e8146844024e08000e30800377071da1000a0862fa500002480020807f61009a5880dc072990003001e570003815dc0000040811d53000378802a22dd24000608005814ef6d8800808018350027e880a254815c006433561c019a08005dbd0c7f88018080341b024898804604ae8c00420800527130998801ed0500c0032080280d009358816205cac4015408000ef01745480b40800b1b0192248158080178d20e5dc805404d0cc0118080075100531c81e0080a12900384c8012190a2800c2082e12f00019480a811ac0400060801ae32017d8802e08071fb00473480ba080173300d9f8802ab9b32c01020802e97010fe080c87456d00030228130002808047dd01d8e0801a08000a3027b2c804e080048b003670806a0894fdf00008481880800a2100b374801c019a940294082132b0000cc802a,
  0x801723016d90803c080266f0064888058132828001e07effc001e03df50002a35d4bc0018a86e94003808098bf0048f481022402d8016608009fd02c31c80aa080006d06e938c03403d170000c7db6380024080009d11cb5080e00c5bd000060f184c00342617140020080285106bc8c805408026ad00276480041adb3400302bdf7c004e080d523000150800608002653b169c801453570c002208aa3ad000048804818409800a284afd400d8122814013a0630e000d80800a850030b0804208002930b720c8018a0042c034c03ee5c0012084ddc70003c08036aa667c0018080026b01f884803808034130145fc802208c80bd000030804211852400420881b27000168804a406ebc00040806e3b0074ac803204f5c8009a08001e705b35c804e0d2d98020c080017b053e00801e080103f02faac80420669400016,
  0x1fcd400840801e2b00de5480ba0800f1703421884aa03e2bc0132080619d017490802408d948003c0802353000bd08060081b82f0000f08014d60c18001eceec1c000cb7e764000c1f6e1400180800503046e14802a0800335080042d004e99000c080385f01174080c408e9980050080164529c43880402e4c88005a08138eb00015c805027dd44002a08006b90024b080d008004c7007a10800260c5a4000a71e7e800620807b35008434801e023738000608084910003dc801808009f52e2d6480de08002ab007fc08108080e9d70001d082ac68e6a804b00802359003d28805854454800680802f270091a88010086cc8f00007880320820eb500010480168bb5580084080051100e7c0807408267c7000f28801608001b70121a4803008f1b6500003c80800299a4006496c4ec002a08001cf1eab90800c0843e230002888002080532300c46c8004083814700008480960286200038,
  0x1c40400020802e250017c080283dfb300048080a33100042080740807669000b4880220685a4006e130598004c08cf40007e85ddfc0018080a1e300054c80242429dc002608028bd02bd0080a008307810000c0802008002410bd080800a0800059ce5efc80120800565011bc881a00808ed3000e68837608002ab01796480320814f150000b880041073d002e810782000087a39b0000a08032ed05c904802a9aed98002408064f90191a080ea1dc06400207306b400061892000036a2a57400101db5b4007a080254f02768080641ff84800260665e40096080582d000640804618e21400cc08153e30003cc806e08004fd045d4080587d18d000da080151733b1d4800a08000895c3d48802608008591db444814e08006851805a0816eb828dc009808044f9020bac801e0800ad91095c8800c080043f02438080a2153df4000645ddf00046,
  0x82acc700059c81f00805a85010b0c82762e9db80038a4a99800220c702c0032056bf000240806f610015688030032eb801a4171340010802b5500094080040f9c9348801208001750637148002080842500fe60806669f10c005808fcf9700003c804a0806ff1009530800409ea780078080bce10025c8801a080060701c45c801c138414003808062ff001aec80060801183145e508018080363b00c8c080be6fa134009608010f30231a88194081284d0005b0817802da80024688548c000e01a308005408008c30037d0804205204c001c3ecc34029007e3d4000a08009f703bac080500800683145ca08018173c900028080132700d9e0800c08e549f000048800603dcd40008c5488c004808003d702ecac803a08009fd0878b880200805449002be882440800f4d006ae081d008007db54508081080802149002c90822808005a7009e20801e3974fc00d0,
  0xae60c02a2026b28001c0708f0002c296e780010080184d002058804a0809fa30004fc801c08005f3019a1c80300b5554000e0815e350003b080180b1be0003608017cb004e148136810348005c316e5000a0022e30019a0801ead01574c8082080017550df78827e0802e7900197c802a0803b1b000508807c0854071000030803e05945c004e0800283250a68804c1336e0001808000610392d0801a036c5c002e17ade0002008068090005e08012080510b0053d4803a01aad802ee080368f026064818608003d10298e0800680e434000e082beef0000e8803c089b4000420800d3d00241480720801f9903c178808e080067f0043448030bfd14402580801df500995480140809c9700de1480420825def0000808006080e42300053c80760801b47037638807a1cbd1c001e080003b05c0a8804e08000c1019fcc8010d5eeec00f6080078d01c11080b40de0a800da,
  0x2edb70019c080006d0d73e884ee42b554004c01a28c003e687478001e0800c5b00ac1c80760800059080010d06e9a1001808001852a5550803808001371898808054cea6b802a0080488001c83ffa0005008001b7080028301a3c1002e080003b0800277127be5001e08018c1011688802a08003c701296c8002080064907c2d080241a20580004080f2ff001c80802608039ef00076c809a08000b3058e008074080035f065f68800c026f0000580803a1f00ab9081160808ad1000ae4802872618c0098019dd401f20475c002a4082654f0001c8804a01e23c009c0bad48f00000480460800be9159720803c2a9ee800140ef480001c0e26c800300800f5300ccd88210080062310675881f80807663008bc8801a2073ac001e0808c5d00dcb8800605e9e400300c35bdb000004808a0b2a98003a08012972867f4805a073bc000680805ca7002950806a8e185c000e0800d2b0bfb00815a,
  0x7fdd000aa2959e400f0a4b0ac0358080429d0282fc801808003b96181d48012019b180048d9d1480062578794001608516b3000198800808005990998188190080011b0b1cd8801808aeaeb000018803808002511705e8807008006070840d881380800c5b91a6288068080d289006ed881f60767dc003eb0a1c0004c08020ab00c1f880200825c6d000208805a082e45300026c80720204b0005e0801e9500beec801e029328003805483801980800b2d0022588288026ae8001c080b813007890800c080f1ed001f68802c087c6db0000808022080229103828c805408018b308afe4822408021b5011b0c809401dc940086080136909197880343122d0000802dda0003a8e614c00c002202c02760422400026080cf610002e480221cb0300006080004308003f508f91d00141a0b9400120f7b5800060800e8f063764807e08045490007d0800c0cbb780024,
  0x1cecf0000c083f82900004880386cfc280040080082100edd880261b8b840028c046d40044082271700067c807208b2a770000408300ca3e400318080138700d310801808eca000040800b510c17588030080040900c648806608576a3000054801a0608c8003c0800dd50d2080802a034f94021c6345ac023a1830800012084cc370002a4800408020ed00174c801208012cd368a30802a0800595003984803e38ef6000100825e010003c080128d9f6c002a080f0cb0008e880180800a6f2a2b3880240e01f00032033194001c080135d001164807e0807019000b28801e0a65e400240807cd500021c803c08002a1560cac805a0800e8f04297880180ab0a8001e0805e3101740c80423f54a8003c08000fb0800139061da100440b44b80016172b5400840a9ef0700000c8020084e4010002d4801808001a350090c802e08001c9020358807e0802a1d00b7fc80180b8c8c004e,
  0x80031d04862480240307bc000c336954002c0866df100002c80cc02db74000461aa54001248d75800620800edb05597c825208000c196f200854666dcdc01fe082e8c1000068801608067bd0005f48024080ada5000564804a0800b112c1df0802e08000d30b7084801e97b378003c50e1a000360802d6101ee048036080060d00cb58801e0801511026eec80020883fcb0000288018019d18001e034574000a080059f94fde8807e08011a11a6904801e13b870000c0808ba3003678805a03a4ac001208006170efe20805cd0bfc800a80821233000938800c081ecf70000808100080042507e480853c080e42b0037b8802e0807a9300a8e480ae0800b99005d90803c02026802ccb62b4000241cfa98002289253c001a080045501f180802808044ab006f90804a08000e901fb34803033cca4000a090ee9500001880ec28ef5000100a46700014605398001c,
  0x8001a5028d4c808a08095bd000ca8800ed2be1c005806de9c0012b979180050085e5800404d12b80054080244d001350802ac56afc00021abca8011808047230009188084c5a1e0017c3c37e800182d82580018157c8800be0800a85001854802009cb74003cc29fec00300eb1ec077e080067902cda8804a08bc24f00004c80880800097a1007c80620800bcf001c9080280801e8f00a5c0803602289c003c080388f010a348024080013700c3e48002080075100a5508004a777f8002408000df0120c080440800cc7390f88803c0801ca5004340802e7d6454004e089c5800060bfa3c002a08001b101aa1880300813480020a3f3b8006610ed9400060f51b00022080074f2fd8c4800658a3a0005608000ef12eb1c8054083182f0001b4802a02e8880052080038f00a2b4801e47d16800440800a6f4452508016,
  0x29ba8017208001910800355013e0d004a602cc0001e1225fc0028080994100044480f00809bcb00e2d4822204425000800802a1d085c70808426978800d201f32400820a33e0001208012790bc1b4806e6427a00042094654900002c8024093c093000014801608005bf009108803864a818009008036e3004a188034117f90001208098810026948114a54f440092020380005a02dcdc002208079c90004c881640917f9b000040817a080a1a500e87c801e08015110e9f50801208002930266ec800a08001390800779010f6900301527d800060808329000894805405e53c00960604f800207316f800180800cbb00b138800a03213c001805accc002a080005902e770808a081120d000f0c80500429d4046e08015d700f08081ce48142c00183ef1ec0010080009d065cf48024086ba9700003c800c0804177002934801e080062f003ca8800c08001670e94608012,
  0x8001e7059c7cc01e080067f012c008032080003d0585ac801c08865c00600802e79002b44809e121408001e02479c0096080007f7d20008672082b0db000c3480760809743000c30800c08060f500460880980853149000188809007bd58005a6df12c00220800eed06df50802a1407cc003202b828001c84e0a0007a0808a49007a8c801c0808e7300b01c8024c2cc1c004208004e100fd6880260800c25005eac802e038dc0001e022cec00f20807303002c6080340800265017358802a114c6c008c2521fc00be08161a5000c90811608051110019f48460aeecc4019802a9cc000e07c92800cc0206000028082987f000090806808062dd000da0801608003d701c104801ea2d30800380812180030080154900191880420803b2d0058dc802e080035f00d098804a08076030008e48058080115f25da848026080118102fb48802ab144cc00ee08007cdc21bb882a8,
  0x3879800521698e400aa0832db5000400809404e8b8006811cde800d008002410a1aa8800202a34400301ae414000c0808e69004a8480e2080356500c378832c0f5bf003ca678bf4010a08003b90077f880100804bdf004548800608001751d7504802c08011690291148036a3c2e8000408235bd000150803008001910f663080200805b79004030802e080689f00024c8002063a100048038320008e094030f00000c8062083cd130005c0803c0800acf001a3880c60446ec0040207b94006e08000c70a04e08046099e340056080036d21518883ca08010c100a2e4802a080d04f00024084380829a01000090804e0800d1302ab34804a4c87a000940800e59054198801a07450c000c08004690adf0c80120801163275f08800c08023f3094390803c08003550150b880b2067ddc004a08027af05338080420bf44c00be08000c705388080560728140046080277703b2988006,
  0x1f827401a208017ff0f7620802a90f054001e02787000a802fd0000080d00f0004608029ab012d8c809208119890023c080180645b0000408006a1013638807a08453d7000044809c09245a100001480540800f5b024c7484c2042dd000100801ec10039908086081fc63000c5c801e6823a80010080031302f80880060801da7005a24800e0805437001d0080e20804e370009e48054080386f010254811a05e56000302c5800005c08012b30653d8800c119390008e08050a10002f4801803f99c00ae08c4ed100004880ec36d8b0003608000e3868dbc8010226d1c007e1082e80030080263500f67880780d95780222080005308001cf038de50014081b4af000124848a082ec85000528803008005b3053f8880388842e800246843400058080032b004f508020216290003a08004814b94bc805c081991900035c800408fc649000054800e0804c1b003100807e6763fc0006,
  0xab24a8005a083ed11000564803208208210014f0801c08002d715985880b608003a90d3a2c814e076a100054080024b0769988014030b00007808057a9029230804c080039700c49880360801c73003e048162067d28004e0276b4011630068000480893f590000508004029a780062034b1c00941c850400f030b13c00020800bf503a17882a60801b6b0fbc0c80cc23c41c003608000f105f3688054080076100476080d00806c8f020580803008b02ff000060804240212c0024082298b000a1480200802429000d7c801208000bf03da90c05a0829cab000ba480d204f8580156081070b0002a480e8a7d9b400da402718001c08016a900e5b08002080316108213c80160811a950021008024074928000e0201dc0042188968002208018550018e4801821738c000c0807b4f0004ec804a08010f306d0b88036080a2310004cc80420800f070029f880760800e7500312c817c,
  0x802fdd01762c801e276880001e080cfef00014c8006080014b1fd548804020dc4802de0b880eb000004833008012370577ac805a0800b3f00b488800a08040870041ac807a0801a230353e0804e08014a100296c801808872d100005c801c8ac834001e08002336e83e08014027e9800946c3d50000c086bc63000078809609c66c005c3fdf2400580800fef0f1eb4801e0ad2c8003008170e10003d8804878e5380098082d47b000098813c0a5630000208024af010c848034422934001208009d915a2c08012080a00d0004bc80b408001bb018504808c0eb15c0108080218500efa48264c1777c00220807c67001080803c6f8b08000608bc44001e2244c000120804ce7014394801408007cd0065fc8102c8f0f00264185708000c080028d022070802e77f04c0066051738004e08077e10003fc803c08083cb00021c802a080004f3300008008175cf00064,
  0x800185556f9c80962a5fe000900b88400010080052701656080080801169008e70806a05997c03a4082df8f000244803664d9d80006082a3c000c399b5c001e0828ced000068803429eec001400257c000d80800af10025d0803a081d801000534800c25e5f4000c0800b5d001fd4804408e7d09000014804804f3fc0070080008908000e5049ced0072080184d01b0f0800c0800b290172c883c260bc8400164a04a8008a5fb50c000808000e908000fb038d4d003a080e917000270807e0810fa30000e4801e080001d080004738161900186fdc3800320309f40052046140004e0243840032080075103acc080160231cc006e0800d2d0e7b08804809ca87b00000880784c08f80024db3d900028079da0005c082234f00075880ee0802ec305928c8174080048b10b51c801208000a741d00080020801ca5005a14804e68bca0007c08013f3001548801408002cf0a9fc08042,
  0x89664300003c801e5455b001d60802b3102425c83c408313d300033c80081fef7c006a0803347001188802c022e400010080121d003ae0808c05bd9800461f3df4000e083b665000560800c60a8580012081bcad00011c83ac074e2c001208000d308001cd010c99007808d5b800620800b1500188c8034023604002a08009f707ec78805a033e3400140800833002444807608003cb00573080aa835a54005208765f50000d8800c0e7ba001321327d4002604ab90015a06a8cc00ce087820005e49aab400060854e5300016880a8121ba800840803b7100fb40800e34c39c0006080018d042298801210487c004208007cf32d19080940808c3900a72880388aa6e800161f4244004e15765000d408008150ef998801c08069e5015150800c019de80014080150b001f908036083038300007c80a60803a6d003e58835408002f9011af08002,
  0x809c3500034c80880803e8700873c8048084002b000504803003294c01225626d8079815cd58000642fd4c00400800097171384800608006b9058e308002080c547002014801034b18c007e099a50005608005ad0044d4800a64b270003e0808209000554800636da4800043769800014c843980028020bf8004e40ef84003002d69c0036080036d01f920800c0800b5132821880369a4acc006e080033d009dc083c6080028301134480c60808333001fe881362a8cc40002646bc800100b5068004e082e6e50002648060080011908003290137ad000608003e503ac5080c00f6c90001a080185500110c801006231c00140800fb30018a480ee064008003818162800163841a4007208001a308005a700a4b9009e0806d3f0019e4821411030400b001fedc003a08023d50379e08060b597a000240820b3d000078803226aafc0064,
  0x9d3f003a008000ad462db0801a08038e300353c804c0800d3f00c77480020819a0010c11ee78005a03d46400080824e7b00028480de0800b7b001b088016082d3650002c48026075350001e082715b00044c807808019490029a480300808ba300118480220801dc5001ec0802608094e70001cc800a08000711fe5a080540809287009a68801a0ec144001802471c00ba08021c7018560801c066a98001a080044500cd24801c080041b007434807e61af4000661f3fec005c080c03700046c8226228f900138081136b0018008602081a02f000cd4803a08002cf03856880142c52e000120801feb0011d480060800133044810800408e7b800141bcd0000360803b2301a924800c110a0400541a5d8c00220800f250015f0812008018b9097b3080362735640056080035b083ab880160802239031b8480d84f850400200800a1300547480280800dbd0ec8ec803608001072ee2a08032,
  0x2e1b40022193860001208137510022748030080756b0103d4805008039230004fc80880672e4005a2e9ba800184a4c1800668461740014080033b7aae2c80720800dd53eadd08010080001f08001eb0eff11000c69db1800fc0aa7c002f603ee94002a080094d00cb008292080017f08001c100a7ad4092081188d000248802a07aef4000c080023900b4ac808a0806c31010fb8803403f45000243525d800243041400018080008b1b4a1080fc079c98026a0d721400480800a1f0549848036481b48008c09df093000010801e0801093008554804206de700058bcb140003804e49000309dccf0002e08007370178ec8138024324002c03bfd40090089c29f0000ec81a4118f1c00040e6d6c00020b529bd0000088046a68834007e0800029080004f4ec0f100c6080555101ee7c81d001ce34002e28c2a8012e080009d09833c801e,
  0x183a3c01740cb89c012cbf5f6401440800647036f8c80183e451400520fa3f8005408033410005d0807e4fd1b40036c82cc8002a0890c6b00003c803c0807a05000ec4800c0806c91003654806205d340003a08061e1000594803c47d38400722db7f0013e0806bdb00dc8c805008028bb04e304801c08001af00d80c800603d2300062080220f000a84809c2b87940214282c24003008108f500264c8140080026b04403c80e20800b650036a8800808008530038f8802808008c3002bc8803086c38800087f61f8000a0800bf50055a4807a026cf000160803cb500bcdc8014028e1c000a0800f0d02bab8805c05699000588ddb6000801c4c60002a132c9401f208006bbac776883cc0dbb90000a080644f001fbc802008044230078ac8046080038b00aa708006bc514c003e052fe8017208021b3023ea48084080502902019c802c,
  0x3abdc804200807ed300163882d6093bf0700000c8044080052900533c80062bd258003601c0dc004e083c3cb000140800c097d6800645b76a00006080a22900cec48042080028118def080060800329005e7480502bae1c003c20e4b4000c3e751400060b4fd830000088006063544002e0c1020005405bd28011451fdb000c240700c002808035ef00122480140b79a9b000004805a0468a00012112e14003a080008308003010226c901409aad0801da08436490001fc81860802d07006058803a0803afd008154804408018ad000a3c808e0800cb53a67d082540800f290238a881266d2c0400d2080c6f100021880240801e4d0097d080540c0ec8002eb1c2dc00061d01c000060801f01004164804e04d0e8005c01d1a0006408002830bf29880780801d99046578803c1dfb50002a080024b2807dc8060086c5bd0001bc81a603403000de,
  0x801fff000b1c82ae1c52980058693dc8017408007c334d220803808004c100d070805e080042d1401b48026513cf800420550e400180a40a4000c96c964007c0804e9b0008c480ae08010790100f880780800851570df8800c0801ec7001980802c08014b7000e988036080307d00181c808402f36c0018091e5c0084081c6bb000104808a08112b7001f7880b8429408011408001a30cdd10810a081918900032c85620800b1b0050888044046c30000a6a082400441433e4002a23f78000220803f5f000b6480c608000fb0549f0801a1bc5540024080e639001274806475aadc003608000b504c80080ba08020ed016194803608121250002a080060802573002b8c800e1aaf9800520800c9d401064800808012b9001ffc8006080109d007ec880420bf4dc007201c09000240e7f680054080010105ca20801810a390003c025bb800160e8e5400a2,
  0x80174101b29c8012085469d00031080a00815aab0002708096080029500d2e4805646ce9801c89d8488002201dd54002c080362300646c807e0802735028f90805a080134302a5b48036af6d50006a080092500cb7c80442aff14002e080b45b001578802a089699100003c8044023404002208030e5000d68801208001fd011bd480180815bdb0013bc80900800313c72084803831b7dc059e0804307012b2880020803ee700093480460801c551d1eb8806e080768b000434803a081a9a1000d38801a0800e5d0057a4827a080934300873081340e5c18002a081489f000de48012030c50008a08b70850000a480240c77fc002e080161905c7d8803c544d4000180d1eb0001a3ce95c00160800089085ad080a2080045500c09c804208002dd368e68801e080121f1081148044027f1c004613ab98005002417800600807c310009f8811807b3d802240800209007040801c08008db468138817a,
  0x80fa510004c480580801ad701fa4c8036080034747a6c0806ea492ac0046080f503001788801408016e100a210808a6189c400120520d800280800e275b9d88801e41f19c002a0803457013a88803004306800020800c770036ec800408058ff0009e4801e08199450000908054062328008c0808cb10030d081b0107890001e08002e701408c802a0876a3500004080520441fc00a80e8b6c001e0804b65001830801e029fdc002008030bf07d87c800a38ac00004e0800685013764806c08000ef01386c800806448c005e36d1400006512514002a080cf5f0001e080543c8058017008035dd075d48802424be30002a086b66f00006481a4c227fc00160dfc38002402a480006e0806d2b001cb48016080002b080027706b509003c080028129b800801808000fb32919080ae822444000c568ac4002a080280d010a2880b49346e0001e1839b40008,
  0x8000957d52a4800c0801cf900fba48016080c97d006948800c01c680006c082af010001f8805608025cf02974480d60d5510001408001cd080024b00ef7900124b60f4000a08008590091508030080010130aad0801453465800668d56e401721a1cd800680800c5b0044a881780803b9f000ca8800e09cb2c0088080244100c24c804e2aa950024e08746b100012483340827f35000b1c8072049e480002088b38d00013480040807af5009a5c8068080727700473c8076080002508003d10cbe8100aa08009f71c8b44804808030d100255480163c3210001808064c100144080188291100078842ee0000214430401200803fbf00441481fc08024430ed9548062080006b117d608088080006708e0b0801417e298003a08000d3027cfc80425c47b000060801565184b84803c08001010160d481580805ed90085e480cc0be395f000004840e080469d000e38801c0800529858ab0803805cce0000a01b7a40038,
  0x80149f001d7c809c07b93c005a08004e1074eb080200800dc776a57080360801a51001214801e069ff80042081fbfb0008fc803a17b350001462684800b8190f08027208021c700172c82020afb3000d8080ad4500018081e20c8384004616c0b0003008000591708508050080629b00d550806608002c508b54c809608000650f5d9880f408005e702e8f0804408313c30000f8801e0477dc01360806227000f6080240c33180038adb5e80006091a140004663e1c0038080013d05cc24805a08000df1920d0803a44ea3400020800c5f6f5158802208004251fcddc80240804f63026d54800e281e3000a605ffdc0062052000006a0802813043c2c8080424b64042a080078b6fefb8843a024cd4001206b9c0003408003770d5d68808a0e0e440014a2776c00420a1a9800fa01eeac002408005cb00b3c4801e06ebe00062,
  0x80013904a748800e02f26c003a08000c5017e08800809c60310000088004080691700c4b080fc08006171e9dc8805a093418b00000c801891374c003e080036d079658810607794c01b008238a90003e48500021cd4011e7bcc30006218ad8400644113cc00e033d36400120fe9c00048b0447000340807bb3002568807408019b50fd2a0800a08116950004ec802008002d7006f4c8024082223d00014c800c0805491000ba4801608031b1041e8080082b5a70000401c4b8004206410400542966f400060802c41002fd08002083991100005c804c02db9401b062118c000e870fb80030020728009603829402f807bb340026080018503e710805208028bb0258e480140894021000034810608418e70001c880bc0802e57002e0080b208016db03c99c82c0aeff2c002415a2ac00120801d3f0049308016085088b00003c80480800293015804803c,
  0x8012bf003bc481b8187b440016c438c0000818fdd0002808000bf025da0802a648f540006080023907c980800e0809247000494806c1b3b540072080002b07f928803608575bf000094808e0800a750113a086a80853bcd000030804a08003590a0c648018051fdc00a00be2fc000c080177b172a34801208b8ed100003081c20822a750005f48060119db4002c0808e7900020c80787cbf3400127512a0001804de700036128fe400062061b80022027fcc000203caf000580801f990027c080560268ac00220808f5300a350805445a668004808003fb05710883780cef880476064cdc002401ccb4004608010af2b1f888008080745d002488801e082589d000c148036846050002a0a7b4c006008008e9001f7c803c08019c704c0f48004020eec004208003f101f9c8804e0800a390043a4804a08000974c7ac8803428000037ae8008054,
  0x80198100e580802ab5953c00200c463c004c022824000c3e664c003216eec800405ccb08002608279ad000074800c080064d004cac805e080757700616880320ed58c025c3b591400d208168130025c88012339ce4005a080014b01c3e0800e4e763c001c0803b11002acc802608000b3080020b02ad0100f40801327000df880420802303115c74803004afdc003208002930058d08042d1fc8c004208418ab0002088016081b49d0000fc8020080551b0002b48118080052f01c56c8132306768010408015110916408334605ec8000c0bb2c000120805135001cd480320802ce9085c788054bb9e10001e080007102851c8042705ad000e8080474b009a8080080685100018080025104c840801208001f702abec803063705400840801b2304571c80ee0806ceb01e618804a02e5d4008801b51c005a08000c157af80800e03e89400b21332000012,
  0x1c968004a16e7f400ae080038b01e608801e08008bd001ec4803008058a90058ac803a08004b10042a880600803b7b0111d8803266dbbc05dc0d6ce40018153aac0010080057760143480060801163167790800c0800bc300b7d8806608010210051e480300800355005634802a080015b1a69e880b008015290fc8c88040348f18002c02f060001008159e300024080a4080161502e5c880ca0803edb0380f4802608028bb03c6f88088202098000e55b68c00160802ddf07f440808a64f524008c0802ce10314a4804608020510591d8801ea65e1c0042080023b1421288008098de80034185fd0000e0cac731000004800a080134917d12080a2080658d00a44c80a402755c0076081516300031880140800071033880807e0814bd300169c802408005151d283480540f6c4400e2508a1005780a90a00018a5eb700064055f08001e444834006e08015d70abeb08028,
  0x8915c0028083db290001a48026046f58002e0800ae700c3e48030ab519c015608d7e000240695280014bdd3f0003a08209a50008dc801a08065110114588030080004f46c138801c080393d06dbf0802c080052f8373088130710988038a025be4002c08008510063a4801008002ef1123748056080075700eec0801e30497c0028023f640002096b905000010809605ec1c010c080037100eb1481740815601000234824c080009516f40480140818fb90008fc801e096e38004e0807d1b0001dc801e0a11700024080164f002f38805e08002b30075b4801409247c001e12ce08001008008277d7d0880440800713031ee0801208000e508009a3010965005a019ca8000a080079f00210c802a080097703882080200871edb0001a0800608001d3080035502cd9500120801d9f010ab08018080594d00d640805201e20400fe0800a6700166081600800347051ea0811a08001190800133081325006c08010f30023648036,
  0x8001f714baa08014167ac800764d4a74006e0e1650005a081f0d500037c80240804021002e0c801808020770021c4800a0807baf000390801255170c00782e9794003e08000e31fa4208066080019903cb5c80a60802597037ed8808606c16c004c255d1400900801367027da48056162268000c031180006c1022c80070331ed8008c59c0b0009408070ff0028c88174080006b0577208156080ef6300221484501b888c002c080428301c9cc804c080055103fcfc805c13566400120813195000308800a17afb4000625f818009201c5d400220810f37004e00800625fcec00545bfd04015209b94800240c98e0001e0a756400460d0cf8002c47f440002a0806f9d000ed4812670e820001e080210d00155c80f408247310000cc82a8020284004e0800955039a3081560800223007f0c82da080016702caf08026,
  0x800c730174f0809e080227f00d334802e0800419c50bc88036092751f00000c8032064508001c90a6500014080020902e0b880a80805d170004e8803c0804a57039ec0801608006d3afe2f480120800ad905c790802402f778004e080028303702c8026080079d02fe40801c0800617a012c8805408002f508005d10062a1002008021490018a0803065b4c000640801afb06cbb8803eb0927c0172080510d035b6883da0962433000014827037851400ccb25094005a0800f470014088028284fb8003cc31890000e0b5954001c01dd6c000e341a80004c0800d1f140b68800c08002c51c2db0815e08033790006ec80c6080187d0048f880280800185013038803006be08005a027ffc007e08018770059b88008082d5950001a8804c08005db029280801a080060d1a793480f4080059f07df7c8032080037302a700865a12c1c4002808001e7017eec80261705d0009604f71400340f1164001e,
  0xbe6c300018080dc6f0008e0802e0800d7900408c8068080e1fd000a948024026e0c016851d50400160575d00066858804007812da94006e080619301322881981fe898003c1db2d0050a0802519002c74801623d09000600a1df0001e1d763c0048080223900083480020800b477ddb208016080924100a82480141aaddc009a10ae08009c14ca60000608fb7400720800283018d50800608008690599ac80620392e0000a650e5c000c19fa64000c080629b00942c80140800469016dfc80580f3e1c002a112c50001a0803215010334821608013df0385d0807e41159c01d8080092f8d01bc80620801b910327e080640808ce30023b8801e13f5b40006083295d000630800e280e14009a047c400092a9f3b403ea0800e1d14ad4880120800af146253c803403b754000e34fa60001005f2800018,
  0x9d5e4009e08006df0022d0803404d3280036080b915003dec801e152e200090080151f0087c0800c080005308000b3176ad9000e8b474400181e51440006080609d0002b0804e0800199848a2c80161139280038297fe803f618d85c021c01c69401080cbcf5f0000048010080075700888c808008051f700c0ac8016083178300073880060808189000c6c80a40836f0d00029c81d20802077001fe080320801c4f01a374803a08001c90336d8801e082f74300015c80c0580944001273f008000608002a505f5bc8008080099b0069d48006990ec0002ebbabbc00060800edb3860588012080075500f48c811a0800b8d70e900819e08038c900179484aa0da1300050080a553005b308036080db3b003fbc800a42dc50001406b278002e11102400380910940018083b609000044802a485a58001c08023a7008a60802458b198005a08001330170dc80440806e75002b548006,
  0x801b41076084801c6480cc00600802923002034816e0801a89000d98800c08004d5080078b003691005c2846080060162a8800480d9e88006003d3480096a7f68c01c808592330000448402090bc801fc08064150074d0800c7da348001e08000e3080056501bfe50036080110b12b130802c08002570130b8801e38d13400728ec8c800100801a2d008f58805a4a1c0c000698344800260814bff00055c80820800a6f1dd678801a21edbc0064089bbc000c20e7ac007801f0a400d2043da00018bcbe900036a86ef4002c031eec004c080336700192c80021400f0005a2b6b14074211a67801da0800c6d2dd02c8038080046303f16c801e080475d01e688800a0807de900a0bc802008049b500049c800a19c710000e01ccac0012063ef000485c6300000a021d14001a093f1b1000028800c737960003a,
  0x8123d300035080520807525019eb4802608080cb0001c0805a023f9c002a081f5010004b8805808b098003c08013f9001110800608010a5002fac805a0800ffd01c3b08054d28028001208000f103a32c8090080010f366edc80121c74c00006125d84000e080e6ef000518806c0804a23002440800403bbf8000e0bdea430000048004080373f00435c802a8a5c4000ce0827ee9000bcc802a076e50002a379d2c00b40800841019504801035ab4c000c080bbcf0051b480660805d0b01b33080b458981800182b6e18003802c8b80012081194003401ce840006022bf0000c080b989005808800c080044506bf4080e608336bb000784809601b488050422e140013c02e938006059e818002c0800b23204b9080060801e25001054801608005bf00f46880420970bc006618ce280032080316109a984805e702e58001855cf68003e,
  0x800059049268801c0800511c9b9408014071138000cbdd1000012082fe5100071c802a1b4aa800c498a900002c0c360800280812d9d0001f8800c0801b73051e4080080805777000fd0803c413258002e080024b84fe94800c371ff4006883419400420801e07000af0804808011d70fcfe080663636bc001805869400160800f4d035688809008153b9002bf8802c102dc0016007f80001020806e150007a482d20802e5b02fd2882b00800af1023598813808b093b00007880e4080018d00ad40803c08046c902cb08801a0802e57002a5c80360802a13013978803c13e650001e08016330792148016202f38001208004c700a6ec800c080c4eb001644803208000ad3934888040080006d028698807e019f8c0014089fe400480800ed101786480820804c0f02ec508020154250005a83e30400360803835003850805a3629d4020402b244025e088302d0000c88534,
  0x8001a502304081c401ecf8016c12d32000240800c7312e7d880024cb5d40042080529d033050807c0800fad0e5f088006082a3400180800c950023348120080122b00693c804408269390000748018d9a23400ac08002ab0a25dc80240800067080050307ac4d00fe080b11100416880ee08b8391000054809201fe3802aa06336c006208fc90000c0800c77513088800408035770049b08006080170f2abb74807a0aec7000d8080157f003be0810e049dfc020a08001af0241d08106084077500032480420862495000060806e080229f01b0348064080352d00069c800e5553a000762d75e40032045a1000d2028a8c00400837d1d00068480421b0af8001e08015f707a10c80308cacfc002a0789d80020063458000c08018ad00bba0807c091368025a23549c056208000b30264908036080083f01e15c80069334c8007e06617400420dac280020,
  0x807e9100c7d8804e8b62dc005208022bd01fe78803c08003739b37f080a820a600000e0804b0b000d3c8006460aa800f601d51c00b4083345b00007480061db4380040080195b00d0c88044080021d0aa770804e52d474003a080323505f3a0803e0d9f1c000c204404010e0801ddb0c7b1080b20da6c4002a359d48005a0814ad9000414809e0808641000898809a080007103345c8062091a4c900001080a808091c1001cc0806c03d988002e6ded5c000e0803f590105d0802406bc68009a08098b90008dc801402cc74007e0801993002470841808419f50004e0801e085326f00018c802a08003f5045210801808043bd023520802c0800377004048800a0c2cdc0006ae0018003c08013ff00153080560cbd1170000048316389268004438fb10011a0852d8300022c80547c744c001e080032b05bbe88016470a54008a22c9680020083108001c,
  0x80282104f1f4805c08124130004c4800c0ccbbc000608002652fe4a8800a05f43c006e082f5eb00006880240970d61000010804208002870c8ce48066064100001e0279f400125268e000580800eb71a21d0807e0806d930006e4801a08061ff000dc080a203d19c000c0801727007aa48006080a3f1000b1880a008002ab704838809e085f57f00004480240959e400ae081eabb0000f8823e080300d00e27482d288c168006008000b3020198805803799800428bbf54004a08374f900013080480801a1709ec00800c0809b930005a8801e08000c19a3cac800a08025b10cec2880260303f4004605c94000aa02d06400481c4ce400520800e9b280a888014082619d0000b0803a6c7c7400b608f87c700001080a60800a7f045114803008054e900a38c800616eca8004e4382dc053c2e5e8400b20800003a8c00081080801949095370803008718df000030802008094010001d08024,
  0x948540012080215f00f6d8802c113cb0006a600d1400200800f594566f4809a080106907102880180802047050dd8805c080031302c920807cc9ae18001a08017e1002f6c80660803c1f031888804608006550195e4809c0801f670012248036080098900ab4880d2088ee43000054828208d48bd00003080320800c7705d71c800a08004270052c8809008004ff0157c8809201be0c01361b9dc8000e1a00e400280812521000c3c802c080008b080011b0fe23d001e08046790010588066081674100112480180805f3b000a04806008cefc900001c801e0811100046080321500192c811408e4b6b00003c804808019ab00510c816e0964c8f0000308054080015b08003290617b900d20998940008080004f4bf514801e168fc8000c0800191080024b051e2100840803cdf000ef8833402d270009cb2bc18035408096fb002f708002082400100007c80100801d350c2ed480200827d3700019480108cf1e4000e080135700c73080a2266df40004,
  0x701f0000c8260e8000a08029e900066c804e1e33d8005c0800a7b040490804209f12c700001480120809d31002a388036051a9c0048038e1c009a0800b1b005358802c085e8250000408064080010d6147a8801a283b5c05100802d430016248234080017500c0d480180c4f9590000048088a6266c003c02eb0c00ae080378d01bb888024080035b369c60800e080a86d006b8c80880893d2500009c8032084ab33000070808e146a54004e0804a39037ff88074080081502989080300800427011890800a080103f01071c806c08001f32359ec801408029d501994c80461bb7f0000208001a301388c803403039c0078086232f00015c805a0806629001da080240a34580012c216fc00ae14a9180120080011b01e8e8815208057d100bb04803c08609b5000034800a080020900c9a8809c16d0d0008a0801b59004b54808c080092501dc44806c661cb401560808a4f0063808034080078d02ea288006,
  0x49c6c001c66e9dc002a08006a10efc28806c08265cd0001e08032080085d006874832e080e77f0025e0826a2be38400bc0ce20c026e0800241a49bf88060426978000e080077301111c801c080dd150001a4800c081b2d5000f24804865e6440050288cd4001808010730301dc800a083ffbf000138807a0807dad00035c804e09dc1800be080144d002eec801808006f1041f048002081467b002018804e04241c0060080e0d50001c4806a323b68001e081b5510012b4802608009077646e0802408063d9000c3880d80802f05007b5880420495ac0112046e0003e4086be33000078826a08028bd023fc4802cacb7840046a51c8000929541840052aed5a800020801d6900469c80488974e40004080478703b55c80a406320c00420de13000426870ec001c35ab7c00980804d0f03f0bc8096bdf7d80022080bdef006b6480ba08003290175808008,
  0x8001a52ac790805808013c3002e80800208055d90060a480220543d8006c0803e2303cea0808c07652800120498a40022039d2000801fd4a0001608000f1048e4c80a80800a5702d41480480800c3100791480420438f0005023f230015c08235f30004e8820e06cfcc007e082b3730001e0800c5d4ab80048548478001e08022a302e3448026019f100034080027700aea8804243128c01684959e400c203cbf001300bdb100252048b4c00320198080058080009d08001e71a67d90062083a35100041c80660802f27000e3880042e86c0001406d74800421186f4001814a19404b404c584000e080051b00a060800c0801fe70017d880d80b15a80034ad349000321efd64001c01e474001206c870002c086a68001c08004ff83b9e0801204980c001410ecc400a008056170086948068,
  0x8027b9004bb0802a0801b7f006f04804608000bf01df108002080187700287c80120548080082080045d01809c80a403115c0046080c8030087908006b4db9c001e01e25800120800cbb0a8bdc8042080089f0b76c08108080085f0a12b080140803ca705694881ba1430ac01340816e5b002a4c80ac08030d700191481bc6beb8401400803b230008cc81ea584688007408008bf0da7a080221be66400260818377000970801e08040b10025fc805a051ce00024afcb080022080293f0676d4809e0d766800ae16c61c000a080025f00eb0880120803d7302757c805a493650005aa517c4004808212ab000624804e080093533af5083b42f6e08003c398cd0004808000ef3cad408020080008908990080183237b000242aafd8008823962800ae23ca24019a09dd1803fc08001af08001f3011bf100120ec0bc000a080037783bea8801e26382c0026,
  0xc7bc9400ac0802a6b01425c80d80d317c000c30ab9c0012073608000e0801d3f01fe74803053440400700c1f740066398e80006c6c08e8004e080033580e92c825a0e10680136083d4bf0003b4804235425800140811b0d000a40807232a19c0096080017f04201080be08011f500480c81d40803f0b000744820a2067d800780800e2106f318800204e73400240801a89035e1c8012080267b00512880ba0809517000584815a080ed6b006270803e0802e85008edc800c0805a4d00b764804008007510bbf7480020801ac9000c08801e08006df146a048016084eb9b000030802a080092f00192c805608001b100a4b080a0080013972abf08026081235b00052482b8080b755001d5c806c10a8e40166080001308000973e51710030024f3000180828bb90000c0802a019a9400ec08001dfdb93a481260670b802200802fcf00307880f00800095031818800208003c7015a54800a08005a70066308080,
  0x8075a10003cc80480208bc0092080075700381880dc0e3df001040800e1700156881560800cbb002bf480640801b4700243c8002281ed0000a090ad4100002480e40a3ff2700000c8042083d7b9000570801a89cb840096080199907a63082c40260d802b80a0c48000601eea400401b4c140054080072701e00c80420800139088620801408003b30250d880460800bb9003bdc802a080017b014f28802002e23800160909a5d0000548036080c07d00018080740805ca70007d8801c0800ab501bae080260806b9f004484803a08002332d20a08018080a373000390802a86945400060800959044bb0802a02ef44006006b124000c08016e10066e4811a3a6e90005008010730526f08238080520002613efc40004c35b14001408010a507c414805803e09400c808138950022c4833cb13074006003c82400184fbe84000a0800bfb49df588024080135700dc20801a,
  0x1f37000be08000c70783cc81520801d4101595080c00807bf100a63080be0837dfb00015c812e08a87b7000038840e0424ac0096055df000160c25d400b00801105002b348004a331c4000608261a7000c30801808015371290008074037118001208002ab0947bc81002717ac0018082258b0012b480660805e4900f7f8803008047c302e278801e082daf30004a4805a0800265029898801408052ab004780802e080448f00116480060800029080004f4d56990062080078d00a46c80040804255007b3c800608005292f8a4080600801c45000a80804208004cf06a644807208000c7015e5880060801d71000f3c80f0080125f119d24801821d74c000e087e20000c0800e3503a2c880547d0a20015008016ed156580801c080040f01e798801805cef8006608083410069fc815e243550031c08516b90000788036080e36300755480260804c7f001de0802e08006ad584d54807816ea1400140d016c00ae08002b309a210800a,
  0xf9ba000b60cee9405b6052de800e00f0608002408001cd1a948080b808006652a21308002080005918f75480360801edd0b71a080060207c400a806a95400160800161080029505c4190036080783d0001ec80b00835b490001548022080033b308a7880540f2d600018081c217000090803e084c3400584ed50c001210000ad0dfb608050080235111b340800a0802a8b031ac480300800329136b3c806808038ff0175dc801e080ec0003a08137d500290481a6080022d514c00808e37f11c02660fc3580028080686b011c2880380800167021e48803c08063f5006b2080880804067019050807a0a56d4002419073c02ac01dcbc0226026730003008000d3bb6e30805a0418d4000c28d00400200800dff4caee4800408019b508f1cc8042080051700a068800608024c502970c80321282e8001c11b230000e18b4a4006008024f702392c8010093f15100000c8062,
  0x6d1fc002a01f868000a3fbab4000e0b084800340b5a40002a17c9f40008024a54002a080102b0022b880700e51b80006080b9ad0095c4807808005032a8e74802a0801979206388802408026f50080d080068b982400260282e8005a3d9c4c00240839d0d00016c815a0812b810033a881760c8b759000004800c08115550002e4805e0800a310388f88044ada94001b0064a6000d60805e31016f2c809002fe8c02782359340028081353100399c803008a206d000024801208000072255108144bc8638007e08077c5000a8c80b4080477d0004ec802c0800b6f00d9dc8018036c140016080040f010590803208024df079fcc800a0f1e7800bc0c23c00018250150002e3444cc00203e1aac000c3343c40034106e3c008a08001c108001eb06fa2100b607d194018092b9840070080021d00e6dc804808000a308001330df8250012,
  0x8dc8bf00001c813812e29c00700803d0d0268ec80781b80c40104080a6b500d5c480e40800d13005dd48252080015d273eb080f608bd005000014800a01a8b0002a45bd2400088b469c0046d5e5800018093c30003c080002f08004a9086e69006208004090118c4802808016d900c54c804408ee4ff000064802208001cf00c9488036080008b08008f501992d00600800089165bdc80c8080f74f00082c80280801ead001b3c82403d6b0c00e03ccee4003c0d0654012c0bcbcc01f2080af9f00047880840800de50042b080460807385002c1c800e0801a93005408801607cd1c00360802dc5032010802c7eb6c8000406a890009e080b4dd000a64801c0e1c5400141664cc00040800eb700c474807408000bf04384c8052058f2000de08009f7111fcc809208000890289c080420b06fc02680800ae5003ad4801e080006b79473081224701bc017e019ad00426080078d018dec80bc,
  0x81c5d100016880c00a84980012027204007234c350000e10946c00220801e2501bb108038073f4000100800d810080a080068ed1cc00500801139002fe4802a080188f000d60803c0801a172305588148084be8003e08146cf000fbc8076c474300144359868047403b040010803c630000c0f1c9800140801c8d00c17080de0802897000a6c8042019750000c04382800cc08000a702d0808024037b680034080082313bf30800205b49c003c0801bf700920c801c08016f7134ae4801e35c160001a2c3a74004808002f501606c801802404c007e080051504cf90801c08010510015a88054080062f0f77d0801a0801a4d003f148078080083f0041fc8022080004f080056503b7d9003c1fbe70009808002a5b47f00801201bcf400240802615002b4c80660800f5351f06880b20868ce30001d4804a080433702f5f081fc080025f0b8f38800822a45800d2,
  0x7cd550001e080110507a85c80060807d3f000438803e34c10c004e0801813073370805a080014b03cd0c803a080022d08c77880780e146800140808803001330804008005cb1c5bd08048080006b08e92080600814f150001e0800e08000df04003480b80870259000054802c733acc00ee08007570c22e084fe4e1bfc019e08000b30a8dc8811408000a302e5c08072080c5fb00354c8008080017f129a1c804608001c1017ac08008080028708003fb008031007e05c7bc0030049eec003008024410baf04804608002ab372af8803602ac6c00380800da302743480720804253057868809a081958300084c80065db838000e0801459015b248006024740001271fcec008a0804b0700101880ee0800049080031d0a01dd0056080aea700968080ea081dfc300084484124f3a5801160652dc006608390d7000050802a08020a10024c4806a1bd3f800ba2ea304003201a03000180801af3003b20809a080049d4d01e4808a,
  0x8001bb01555081980802141007300802208009770148a4800e0804fa50052a08004084e7570001f8806c1d7cc0000e0893f7f0000448076d6a838002a08012b30a4ea480120aefc00030330ea0003c058458008608028d90007f485ec0800859046dac8018107de4005a082793d0000608096080082100b3dc80062f569800140805a130058c0801e4d2c7c003008020470d34bc80340801c2d0fc594824205c93800160a7bd400081b2714001608042dd002df0800e08000e516cec4801017343c004808715ff000084802a0ce3d000800490d0000a70305c00441eaec400340803b1b0035dc803c08006ad78f2dc80140800119080037304a31500287dbddc003208006470cb8d88064678f300074080007102538881ce08000c50168dc815cb3597c03360800683019118826a08001b1031e8c802208007c900c81080661feb9400300808cab0131f4801a08001674955908010,
  0x8017230903b48002080050905eba080180801c730408b0809a095bd9500000c802008096fd00026c801c02c34c002c1e8744000c080033d02acdc805e0f3d38009224a75400100805c0b00038480cc08057d1010a1c858a081209b0008c881608acd38001208051790004d48006080127d07c93880020800b6f0089e48036852f38006c0a6cf0008a2de34400f02646ac001c0802ae306495c809c0804d9503fb7c806211ab18000a32f5bc004208aaa7f00009080380801b4100fe0080240836833000118800a08005c900300c80020496a000d00800a85003c00802602bc0c00ac08002f900918c80127525f80020025918007c099300001a494774039c01cb4401140800d87685984802208095ad000b5880240212a00012933f54003c08001fd00a73480aa7903f000d20800a2100b4448022080141b00727880449c7e800072080775d00048481b6,
  0x39300c00380262040004082b9c3000234805008027d1002a7480660801445001bf880ee027da403a408010f3003a8483000824c2b000254800c1bee3c003cb23c84005e080a7b10006a8806c08004c11d5860802679ed0c002a1800013d20580808a04039400300809faf00046c802a080065b08f6d8800a08006833668348036080026b00f228801e0800e4b0ac254806e0801ab9073c60803ad2ee74006e0b18b0001008008590123f0800206c46c001c08203d10000e480c008011151bb1248080081602500155c800a0803d9d0029a080240801549006a0880121076ac004204665000c206fdcc0028019fec000c29a51c0846116aa801ec05df6000060800281025b0c8068080202d018ae48030d360ac001608001d313eee880547fe0f0000c080006b3c48a880088cfc780018080c91f000f6880160986f4000e080070902dbf0803c084c97f000238800a,
  0x80003b73bdb080e03f58d00418080055107212080140805e31001238807e6e1ebc004619275000a4081bd3f000ce880120802d4903578c801c1f85f400240805a29002004802c04ef6400840a02d570000148082080001d2c64608102080ef9f002c6480200801fff0853f4804e080085d004b40804c01b8b800b43317400008080823100e210802a08866dd0000ec803a49d5f800e6080620901645c81060876b3b000030801e02a3fc0026084bd8016001c3c8052e07dd8400300800a3d01704c801403b32c0006081af5300024880280804cf3001848807208dadeb00002480a2080009502bf208014082483b0005c8800c0ce1e0008808286570006f0801e0801ce10529bc80200800b93ae2a04803a081bfd900156080a40cd648000a0d2b6400262a5008006c01b22000520800bcf07e054806e065c200030173ec000240800ae54a9428802e35f82c00a8,
  0x8f2d9400020801fb50034a08006025184005814fa54000c0801cb5001be4801806936c001e08091f90004e08054089262700010880720896ce300005480024996f000883924c000120ba1ec00720800a390025c8800c080326f005ee0801e08f13750000248024080084116632c80360802a83002d90805405a19800240812a5b0000c08036528da4000c08349610001a4801e159f0000c6424a7c00720802c59005790816423d83800d25b59ac02ee053d0800520804fa901a96480261b70b80064080e7910021f080960802159000c3c80d4080021d01eeec805e08000e505070080c871beb0008811b3e000a20801f0d015774817a087c9210000788014080657d002800802aa5122c0010be5edc002c080085101d7bc8048080c9d9002ccc8042080010f8b9a208054440998003c080116f00110080402be1800018080016108001b10820b1007808375310002a080a8,
  0x812eb3003a6c8016168bb8009608026f50afc44802045d504004c0814629003954813a08f4d0f000040800608005ab002e9c801e0242a8006a0805455022e2480381f9244005801c6a40092080033d09d460811468675802ac0804c33005ae084360804c1502ee9c805a080008308000e90249c10050080492b000760804e089a96300008c80040802fb3000bc480140800a6f131774800a080080f0ba9c0807808013370057f080062e7dcc004e05713800360bd2c400080c2204000c4bdd3c000a08001fd1a550080800815fa3001400807028362000240563580032080040904318c80960803c0d00122880a00800ae704d568800e080013708008ad00c12500a2c3c8a800b8092f763000018819aa35364061e0805d79000868809c936c5000040800f2903bd188038080033703c20880760803e090231b48056080018d00aa80800608009c75273e4803c2a09f400340800b990025d480120801517003b108066,
  0x800517039ea480305252d40016087260d0001688018042fa8003808000df6c3bf880040a56f000249707e8000c080d559007bf0804e0800b570029f4801406d9ac00ee080af8b00b49080060aacd0900000c803608002410276a880060801a4d00093c803211ba6800040801223000cc0800e080b2bd0014848006158f9800180801d2100d918801c080049d0800955003931006e08069c501e44c8052080664d000450812011ab70000e3032cc009a1ccce00084030c78076e08277c1000594803029502c002030c5cc000abed23800bc089cd39000050802a0803b810013fc800c1f98140090080830b0001dc80045468c4001ac6cb380064096600001e7700dc001408324a900004c801e2c7fa0001e36098c000c08003fb08005c900b505000c04ec2c0016080f599000a6880380265e8000c19e6400034085f3bd0000a880c80ae7580072,
  0x9bbd8001e080310900f20c805a0a67f85000008801c08000e5189fc0812c080101f008c288084080009509e9a080063a0104004208002b3080085f006c310030080b64700a8f080480801ca3004c2080180805ed900135080cc2154480014085d5170000d08066080156b0ac6c480580801f8500606c8002080cdf7001bb0808a02266c00de11cf20070c08233b30001f8805012e938002e080079d0bd0fc8014d35b8c00281bf084001a082a3850003208016080008b08004190345fd004808030290019bc804a02b670001804436000280806e9f00123080840a0278004a08000ad0390d48082328710003e22b9c4005e080074b004728804a13844c00161090c800120803457007bb4800c0800161080022308db950044522cec002a0801615000be0800a34443c002001a1dc00240809985009794800a0808621011f70800e0800a5721bd74808a0800a7f01ce8084a804401003b6080276b000c348030,
  0x800595aa82f0800803cca0003c0a85d800160801525002e2c803e083429b00010080e29ef184002008000f1080033700f7e500461392f000800c33b0004c080159b00103880080800301080065b006e19009606668c01ec080037100b014819672d78800360884a43000054808008007f7032bfc801090633c003e082e3df000050808e080c2a700090c805a080219501884081e201ddec00720805ebb000328804c0800f310c408082c6081a005000efc801801df3c0022080028702388080260bfaf400ac08004c707b66c80121ca688001808011a51727288024080c81d0003c0808c0800259008c7882c4080164f051f2081261701ac005201f290004e0801f1b0067a480740802bcd08ac34800c7c011400400800065080018d064a7d006037d5d401ca03b2c000ba648284001c08016f9002f4c800c08a5347000024801815567c004a0800e3500335880b4063c7000a8080001733f400800c,
  0x8046a9003080802493e2e8000a080493d00030c8152080187105c380805e080049d0269dc81a4025b6c003c0d69bc0002080279b00f200804008006cd005e80803805009000060800d8d79345c800a0806187003570802c0802b5500092880c408012af0501908002085728700014c804e08003cb02021080d060db3001c4040178023208024dd02d93c8104d325ec01c8080059f00db048018081ebc9000824801c2d468c004e0800293050b08805a080cd25000114805008082f10008b480be66f49801400854f61000128807e043d9c000a08005d10cddb8800658dcac00860800bb9006c10800608107db000424800a7cf65000020220ac00700801a03034ac480320800a930245d8803a1e287400960979680168080047f028ae8832a02559c00d81a021402f008000b302191c801608003b908006a3005dd9001415f440005a05b72c001c0802f270554c480c8080046900481c800a,
  0x8007e100f0cc803e083af9900029080a00d84b0006e08023a7003c44807e0821f530001188162157cac043c3e7a5c00660800185080044501df11003e0803f8b00079c8006080ee4f0012f8804622209c001a08001c116fef880c645c67c003a0806193000348802a0800097049a4c801a01e98000ae08053990002d4805208036110022808012086e7b300009c81ca0800a8b0033b8806c029f30002401ad0800060801efd00b05480ac082494d00057c857608008db155dd8802c08001e702900080280813bc1001110801408001eb008f08807804bdd80018d65098002a0290a4003c13c66c0028083ef4d0005dc800c4dbdac005c0800dc90ad824805a052e8800580274080060084207f00046880020800955014bf4814e08cf7af000048805408e1be1000030825a08011630111d4803a1dbe78006e08744530001b48124155e8c00f808043c7014f54804248b4b0006a296d3c00fe,
  0x9f871c006a048cd800e6053df401020810c67000148804608011810021b4820c080063d005eac83160805f5d014d18803c08006c5031620801e057da400420835ed900012080980e46100018080cf07001700801c0801bc5038598808408af4e10000c08060505500001808006110029708006086a07900003c806808003972d0d4c8018096c7c004208039950007c0804c0800d55001f6880de08007552f3b1480aa08002e708004eb00e8e900520800e2f2b1bd48030188a54009e0802c59036da880220800dd300186c8054080ff8b000c3c8038329e7c06cc0b9708500000480180aa524003410b24c0008050c8c00a208012bf051b08800c080031d0967a0801608000c10551c4809608033d3043c0880905e6f08002008001e7151af88022080011500e5bc80243529ec001202ac78000608009a9005544807e0800d3f00807080660a8b3400320800823c142c08148191e500048556020005a,
  0x800eb1004f38804e02d96c001e085f323000030801820a48000448e8c58000408004a300b910801ada6aec00480978f40058080821f00030c80020800bc304b5d880a017b93800b0080006b080021d02cc39009608013190067dc800a0801f0f001878800c0800047270d80805a08003c700549c80fe08009d909f1108022081c7c900036c805c080026b009ed480480802f81060904803c08000e535cb6c8012100002f7181a8802808001910b4e8880c6059cdc003cbb22340024080184d006f24801a08f747d0000288084080015108002a106163105260634d401560a96980066039cfc009609fea0003018018000420969435000024803e0815af1000280801e08018df0da584801c0801ecb000eac803e0823f1b0005f080660800239020f0c80d20801c4500f920801e024b8400760800c890142f880020800ce30053cc808a0855c1b0000a080300af580000a0df97400144c1c4400180899c0700001c8084,
  0x80003d293fdc80066c83d000140801381000f08806a05e9ec001a0801c4f1cafc080e40801693088288801e02bf6c003408019c719017c80364a24580024080006108001075e39e1000e08002bd00592c80600804d590230b48058080b32d000354825e08139190005588168080025f65fc28818c08009f73453f082b408006530420f8801221208c0012144940000662c4dc004077ad1400f608000fb08004fd02026900300800617383fe8801e035664005608006df14120080d20c55fc0066cec57000840802eb109a9a880124f784c001c255dd4006e0804c57001790804012b37000740800ae50056a8818c0822d8d000070802808000710844808014a32a5800463b208c002c41c14c002865b8e400c208007cf033be080100800577016380807e08003df01c89c808a080035906957080087909a000300a3f000010080b1190008a080e6080079d0610dc843e080025fc6dd388208,
  0x809da90063e080b4080c6a1001288803a2df5dc008408010690149ac804e30d860001808001d33777f080508a76f000540fd348002a08083410005b4804008004c7126a5c801a0811651000fa0801608000c527c68480780225540030085080100003c80905d084c009c08004e1006b94812e558290042c0800985002cd88030079198003408015370011d0806c080169701783880720800883003c0c806cd8219c003e080184d000a40801c6638e8004a0800679003194803608080f5007138811204766400d4104c8c000a083d99f000408805608003295d140c8064353cac00802d925c02080801e130013d480b40802afb03e1cc8002084c111000398801c080009d08000c111fa0100240800fa324c19882f40814c2d0000f081c40270b800e403188000900824e750011608006081f7b700035c801601a9880006067d94000e08009590403008034080aa590003a8802c080b9dd0001c08022,
  0x1e1374002ab2a8b000260802a9d003afc803c0806a4b00e63c8012080bb4f0007e88048080103d0042688022059cc4009e08005930184188016376a640006080062b73cf808090083c62f00006080b408005a70961c883c6130efc00720293b8003808007b500a16880ca3d56cc001e0c7c9804a40800edb5c9400804e0808bd900027c8050086c74000c08036b903b3bc8012b309c800ae090554000608001d3009b20800c080db8f000118801e0800b570018c4801c7a58cc001e12e35800420802bf300c3e4801a6d20e00016080124700108c805c08007d307d6448018086439700004c807295ab4800282ec9c800c608014a1037bcc807208030e50011b880140804109002ec0800608003fb01b184802a0499600030080009708001fd055a01027408043eb00a7b884e80800125041fa880040801edd010ec0800201da4c006410fb6c01220803215002cb0802a01fbdc001e,
  0xc5def4009201f7f80732080064d0327bc8048081b5f9000934805899b40c002a3b7c30003e972724003a059e8000060750540032082845900007080c408002f538ed58801e13c1dc00080805d6500367c802e0802fb3013320800c0800463015108800e08109030030f480300800ec34a74fc801c081ed0f00012c8008084deeb0002b48004085e0c004e080051700726080a8304110000e0805d3d00eef48088166e5400200444bc00040800f43033744800604da30007808000bf017ca082e86b619000123b4d44048e01add0002442477800100809b1d001e7880860655b4004c1b08dc003eb9d338005a08007db0022dc806409086c10000248032083814700018880340816f2d0000c080c808c65b300007080100379b0002a080023b025cd48008392ca40016046680000c4da5880086092ea6d00002c80960575900016,
  0x80057701156c803a0bc580003e0811ce900017c8016080024b05ede880060414e400d231561800d80674e8006e080166900a1e480240800d8b008a34807827a93400eebeec7802286d4a480008076ce800540831a39000080808a033964005a0808119000398801e08053b9000e24800a058cc8001408000431174c080180801f0f00be108018080103f04aaa0804c080052f07858880363ce79c0042080358d051b2882f408000c708004a903c0f100e60e2ff400ae087e3b30000688012080022300caac803a933a50000e08000a3057e0c80640800281197e74802c080276d07995483520808261002eb080240800d0f0024d880f805d4e8003c0804f750034a080bac5353400041d41bc000602ecf800380b294bf0000088012080009703274c80100802485070e9c80560800655002e5880600800c830669688004028a7000d81f1940000203f524005808004cf00803480c0,
  0x93ae8b000020801c0807ebb007e78804e0413ac003678fae0013e0803d1b002f0482362eaea8016e52318c01fe33bde000280802b7b0122708024086c605000078802a02b68c0026080b21f0012988048080049d0056f880660809c2300041c8046085b64f0000c0804208007b500846c8008081d5db000cac801602fd000030080160710e660814c1726b80190144a38011608035810021f480ac8833bc00480801b9d07da0c801e0803325000af8801401ad7000120806db1001edc807c026f1c00ea0815d1300048081c461ac38007c080033b2dab00826c0800acfaada58804e21a144000602a28000100800233080040701596100420491c400aa06dc1800b2080089f0a84d481645e7c44005437fcfc001e0f2308007c0800265046080804e312cfc000e080017b04a2d880240803119069c80816c0899869000018800e04d23403b85f2d640014,
  0xd74f14000a080013733b5e080300802239003fc0800c08033f10004688024080038f09e3a0800e13411c00109ea45c001808039cd02cdfc804e311e38000e080094d001a0c804e0805cbd00d6a08016080eea300069c80260801a110083c8801e4e2f0c014808007cd00567c80a8c7904400684f8b3c001e029b000024083ed79000058803c189ec009004cbac001e0080d8000102c43600020053a2000540828b7d0001588040080021d3f853880140526100016080017f193e6c800c0670a4001a08001511c2ff880160802e2d007224800c080067f08652c800c0199d4003029f8a4002a0800fb526f748802408000f1080033502df01000e080051102b27c80768192e8002611402c001e081df1b000d70800a08002dd7f4f04803c08001150348b4805a0800167080016f192d51002c080074500a8c880061651ac001809cf83d00001c816e080006503ebc0c22091e4800050,
  0xac46d700000c800c1374840054101b2c0078019b6c0014082ec0300007480180805eb7001a748030af607c00406b3cac005a0800577122298800808005e7011068839a08439a500027c83a24e90f000740800151194c1880180197c8003c0804c930009a0805408064800340800115089fd0802a02d324001408013670337cc809408018fd02f2ec80148c97f400b4692a1c001205c1c800240800949003470804c08007730460c880ea08008710041f480140809a7500187c806a08022310e6b68800c08030910008d0800813af600016080009d07c4c4803e08003f10830c88042031f4c00643d368c002608012fd0010a0805e254094031408009ef04c41483a090770400540811507004c8c806e0800f5b002ca880640c5d300084080f5b10037088042080091d001e3c80080801855027d54800c2f2a24000c2017e4000a080043f0dbe108008080006b0302008066,
  0x8002690542288012081ef1f0001a480300ab714003c14f0ac00a208027e30129a880860801ecb000be4840008020c30aaf948018022cec003e08031c302ad3080460817f09000114804205eb00001e08000950184d480440800107080023b00edf500480802011001324800c225f440010356b44000616eaf80030ce8de80002080020b01111c80460800935003678802c0d98e00070081c92d000b40803c3168480032080029339ae2c807c08024b5000d14801e1c0cb0009e085d2030000348024082a96b00073481da019b9801140800445007a508024547118005e0800095889cd48042080618b001128845e097354015a080004f06b958806608001a501523480360802f750022e08032317aac005ad4c75800960805e9f0034ac8028080275f0099548038771b2c003a08044590120a8801408000250a1800809c0800ac1030fb8800419464000500800233b2a7e0819c0b1198002a,
  0xd9b9a80078064cf80054080003b08003f50480f10096080050304629c802403ac14013e080035900be8080186fe1f000260804603019a1480ea0aa0b0003a08000a7139ca4808c2abedc011e08003c70f3ca880060800ad93d479c800e0f0c4000100800dff09d02080180803d030034b08054097ff800382a8ea8000a0803afd0019d48032ccbf200048080332b06af90801602868c00840807a0f004aac824e09730002ac08024df07cc48802a080206901610c80520802911047490803008000b3575850803c0800557141d38806c17790000600e2d40003208007eb9003dc803a0802b3f04e61880666e7dec00060818d0001e08001c10152ac8140081b34700024480e4080062f2609fc800c080245f00d264801c080028d08002bd016b25002c0a886c002e08a68c7000018802a261f240054080a72300294c804e4d8cb0004e0800755052a948026080019115b158802a0801c2b19cae48016,
  0x862fef0000b4801408015670035d48054338dec001c41d054001a026f000060081fd7700034080240874fd70000c8823a436ebc01600800f0b0402e4804e0839b5d000258802a08015910455f4801a19b260002a0814f810015a4804608001071ec6c08008312cb0001808000291e09808064080011b015768821808077350049d880a02c6e68008c080092f046f10835e48ce34005cc696ec000a0802c81000c18802a080ecad00035480241c26cc0014080972b001cac8004072e7c00800803983000fc4804e08021130049c080e4588b1801c20800d690090d4800a0800269006060800615bbbc00061e9a3800205d2468001e5b91bc002808069c5000a2c801e1131c0001e2946b4004408003d1316b2c80ee0814e9d000120810808002e705ee908044080089f02f968837e08035d50084a4825c080741b007e9c800e01c898000608002c537582c8006025ea0004c,
  0x85bf6f000038803608248cf000c6480700824b81000564801e0db6f000d40c27c8001c08000430766b0802a08080f500aecc8060022ecc0020038be4001cd14eac002a080011908002410a07d10008080274d00074080100802851027360803008000290800329062dc1001a1fe5e400061bcc80002e080ac93000b7c802008d31f500007480e80800257080044900e87501a4480d2c028436055400040210b4008a10001c9015888801801b108001803637800b60815a1f000e248018d6085c00d6080006b08006a1028801015637a604000c0804fff0005ac80507bbe7c0060080005908822c8388030e7c00800804d1b005b5480dc29e62c001e0852ca3000078804a080065302e51480121136600016080006b080006d1828d500740825829000d8480220800b990021a8814a080a9a300195c80bc6d6234001c1fb51c00e4080042701f854804aa271a8004e57a79c001e02dcd0000a,
  0xaf81c004e0c55400046218a24001e039d3800080802af10cfc3880300805d190132c880ae4535cc004c0806f65017fdc8074080119b02b8d4801e53acb00036029174001e080015108001b700a7d90028414378000608001c9bb8aa4800604ea200036057c3c003008087bb001074800208058150159b0801c268e18005a0d8114007a0802681005530845c0403a8035aad101c000c0802eb7000884800a7237380066291534002a081cc5b000be880062ecee4003045885c000233a29800520800c310087fc807e13b318001a08005d100572c80280ce36400680beb25b00000480d20d4db001363a38840014104a2c002808005031970dc807e0804043002f108026a3dce400c47467cc020c032af4025001c83c001a1065d000460c669c005008045a3000ab4812c206c1401da,
  0x8001337e41888050bef7380006023bcc00186504bc000a4da258000808014b7005b28800c08000e508006cd024801002808005cf0d0710807e0800d3f00189c800e08003fd02dad881e601ebcc009608066e300032083100801069315180806c0278b800745d53c000340d46e8004e08034d300320480660800599219b70807a6977a4006a080020913360882a251d1ec010e08090fd0001a88064080028d0bca0080d8080006b080013314ee31001408006fd1148f8804005e158005a25c17c003201c4900006080352d0005d48042080f605000200800a02382c0036080016101ed80801894b9f00020107f30003a029a240020080e74900022c80580d4c7c005006574c003c02567c000608362150000f880fa0da2ec025ec204d8024e080a75900061480300844cb700007483ca0800a2101c6f8801208005110202748044194dac00540898d170000ac800c,
  0x6e3e800cc05466000a40800b93002588800c1bf800000a080000774cc64808442e9040074080abd7000c2c8072080dfc7000a1880460804b130004a4803ebf98d0006008070f90005f0808a39c47c0042926ba8046e1c0bbc017ecc9de0008c0a9df80030879b38004c0810e7100105080064e528c000c08058270059dc802a0804e8b00c8e88044080128f00f65080069ba8cc0022288a800006029b74002408220c00c80813f2700034480c414c36400b649bc08003a0805c4b001e3c805a14d48000080800407003730805409e8e800e20817edb001a64800608005950027a880ba0800c9d07eb948054080016f04fddc801e083a765000060805a08106d9000714801209820801649c340000f4084575d0000488110080296500d3d882100849fab000038808209847ed00000c8048080036d0745ec803c0800b9300f63c801801ba5c0042,
  0x6c71ec00280814f2100027c80983b8ccc001e288b68001c080247f01008081ac0203c8010cc73bf0037a28322c0186025c700036080074f0031f48060084c1c300040c801803bf0c000a0805b19000a20803e0805f1100160c80240803d91001a2c804e080031300a9c0800401e5b8006008057a9014bf880d2080130d0024b480780800a6f16440c807e0802a5f02eae880265ac31c00060810d81001ed08040081476500021080062ba0040020a538cc005208002ab00a020802008f0e0009c0e8918000a0801c3d004614800c0800b7b13d6648030080782b0003fc8044080107301739c804c177a5c00a40458fc0324080052904d5b484c60805a4d000f6080420801c27003d2c806208000c108001371dd819000c01a18000220800fa700138c80080830f8f00007c806c082341d00049c80220806b2d0015308032153404000608e1200082021c3c0012082147f0006d880c0,
  0x3a7c0004c0801f85048eb8803e0803aa500048480dc0800607012d8c806c08000bf023dfc83ec290cbc02d0acd0bc00b41ac65c002408127390000dc8018273574005407b3440054080646701276c802a028a20003a2d305400de5e8150003c18838800bc080122302ff00801c1d24280002080f043004334806a080138105b170804201c8b40008387b6c00100824f2b00006c80480b492400123da538001a080386f002be48012d6eeb0000a0881dc002408003f5004794800e1a43f800349b0130013491b23800ee0800e210015cc82d001bd14014408001250239f4829c1ae82c001008002a103f06c801e080095f008f10802c0504e8006619757c0040080684b0019ec800e087a7000100800eef12063080020922b99000014801e0800b57074bd0800a01c50c00480849a0b0001bc80782dd3140014,
  0x6ca60800440393a0003408359e30001c880780800427450198801a0801af300566c824a081e77f00024080f851ba1001200801163000f50800c0fecf8006003a5280040080179b14b2d8802401a070005c09e9f800ac08bda0002008022db00ae208118080004f3e0d308068020320005241e434000c05d48c0074083034d0000d48016021390002c818858003c083256100040080a6040fec002a08105250049e082a80801843009c7083701eff3000d208001eb19176c80241e158400cc1a40e400143a78e40024174064006403687c002a0fd7a00002080467b00130c812a0800241086f88804408020690037408036479c840052080003d0d55d080360800445134934801e0841fcf0000a88074031be0001e0cd9e310000048006095a88002808003b90092b8805c569cb0002a08010af01cbac800a083a71b0000a88014,
  0x8016db001f088056059e0c005208009a93d4448803008655b1000078811608006d30080148048080064d728e54804e71948000460479f400200800b9b00c56c801e685ee800ac12c720001206912c002001ed64009c083abcb0002a480e80808acd000dd4819a080008b79108082fa60a46c0024080011b07843c802e0801145002b088014080084124d940803a0801fa5008a6c807e021ab0001a08039a103061c800405a024001e0804fbb000c488024080689f0016b080120804bf1009d2c80200805dc700886c80360804a8900e3c0806008005ab0085008438080bc1d0016f0810049665000e608a26b3000064800408047a5000c8480121477f8003802bc580004cb0b20001e06ad94001e0406f8001e080065301151480502b831c00e208007576b6838803c080041b448290803808115eb0009e0804c7a050800c60800cfb074a8481a6080068500ee70811a7a5354000a,
  0x806da5006344806c0ce7340040080029559b0d481ee1c047800420800101017bcc812a0809a75003c908008109fa0003461e82800023e3abc00280800119036bc4809c06372c02784dc2dc013608009f7002f1080301a289000d40800e1d0010d880d08ad7e800ae0801cb701176c80c606df80007a08177df0000ac80a60802803004ec0800e081b8cb001c54801c0804445050dcc80020805deb0050d8800a04038c002c2264cc01088acdb4002e01fd7000200de5300058082957b00066080b62a513401260800a2100c958856e0337ec0036080013300cde0801425232800420802c410459c4800490258c004808000e304bce48044080055d00fa54805a0803f7d001ca0803c0806521004a9880d8080d3b10015c880cc0800d130068208066080440b02a404803a0800599990060806604aed4001e175bd80048772c6800a80209b80018,
  0x96e91f00000c802c01f1d4002a0d5190035217c5bc00301fb9e400060802d3b001800801a0803d19002854805e902af000247decf800360800d69458154800e0221c0001c0816f1b0007f8803c0800c7721a6b083600fff900254080009708001850ec609005e080b04700183c801a08019b517c8e880dea7c914000c08006b90b2cf480546df1440004080023333960c808c08029690a087480067b7c90000a0daa3c0086080123712feb0800608473f900043c80600800a97031054805876d82c00080808c810032b480705a38ac002408023c5026274804a08071830018e8806a02b2540156080067f0d7c5881e00800c5b0165a8823c080036d009130830008006df01063080640828ccd00007880d20878ac0054080773500c39c8012088834f0000d8800c08077f90031e08050cfba80000472dc98006e0803605000574800c028744004e08001bb00e6d8801e04285c0018,
  0x24c85400340640ec007a462bd8009a085843300009c802010deac003ac34e9000240d36c80008dbde98004608035bd03f384804ec971100008656ce0001608000253d3c2c802c042b3c01620800be1002f48802e0801a870013148008173174001008039eb014e8c803c082d1f700051c802a62340000020804b590003dc80a6033ff000180e9580003c04e5b80056080008b44c11c807c239874019a654bf0007608050a10039e480a40800239030a0480360b6f50048a0c114c006814fda4000a0801ecb06f8e88044baf530006cb7a318001c0822e5b0009008002085c0890000dc801c080072701c704800e080063d01e23881ec0864391000070806008e582900005080280800cfb023640802a0bed7c00060814e7b002be08018080154300fbd0800608001df00b3f4800202bde00094082e0670001f8800208012fd0916cc801c,
  0x81244f000b04804e0801b73000c6080f61c3a64007e1e601800aa08378fd0002bc801c0801aad00897c80480800655a0ed448036080016f017370801208006f70035f4801401ef74002e08003fd08007510057490020027e9800700efb38006021bc28003206e63c0042051380005808000e90606f080080801945000dc08028a54650003608000fb08001b70283750290181d5c01c0841014037e5ad308000208001eb10414c8004bc5c7400860820bc700049080100f4e300006033264002c082a0bf000704803408003df003d2c809e0803af304d5288036cf86ec00300802f8101c00c801808056e7001e7c8006080015d00c76080160800469024b4c80260808003003638800c080022300a79080280800f251aa0c080300800595004920803e09ca9400f650d53801b4086990500003080080824f55000e00801eb713b400280800cf7007a64821e06da0802fe056c3402e4,
  0x470868002408035510058b0808408000c1019758803680013c004e08001750166e080021074a4001e0805b1f005da080040800943a77e888024080003d1b7350805403aa58001e09f1ec0050543f7c002a081038002a0800955001a7480120807e2b004600803c080010f011a08803408004bd003c60806cca618800a20808fab00186c878817a32c016c04965c002c4726ac00244fd5dc002e080009537d520800e0b6ec400120802063003a6080280800d3f557550800c080045da07f2880600800257031218801255e1bc009c08040bd00036c80442f22c400120403d0001c28bac8001808012af006048807408043b5006ee08162080cd9f000164803a0988c800a824a75800e03d48d8016e080eaeb000e5483e41a786c004611608800260804ce1000a7c801e0800f7f01d960803a064104001292fa7800200802d1f000c588046,
  0x80033b01bc1081a84d124001f20836b0b0005ac806e891d00001e081a0a700088c802ed93008002096557800700800713008508802010000bf0eee68801c0ff6300002987124001c080115f0054cc8182080032b08279081180800481007f20821208002f500c5548060090784010ccba54c00aa081e75100017080422ea164001008013ff0025ec8056d40bc0000a08011a51c8b9480a20803761002ef8802408002390204608098a3ac50001e08024d900ce548018084648f00032c800448defc004208001af00f37880060810a7b000744801208017f3014fb8807498446000060be67c003008002bd0b15548040703134010408008f500baec8264028f1c06b407a56c002a0826fe90000e8800a01d82c001a081f49f0007608010080035f2c3700801e0500c4003c080083304f1f480087d6f14000a080041b067158801228b6e4005002f0bc0016,
  0x80aefd0005e880140800b8d025000806a1ac82c000e080020b009df08010bb5210000c2ac6d800c80852f25000098801c0808911002fd0800808000c51c630080220522e4000c0dc0440008080085f052444803c0800071080037702482d001c0801e0b0e1e4c80140802fed00292c809002c8340366c630b0011813c920011c083bff300030881380801bbf005b1880287d7cd8007208001cfc7a64c80360806253006a98800c08112cf002940802a22c8cc0012080503f00d9f8805a0801ec1009f9c80e60c8f78002a6789f4003a080077301428080c20bf654007e08011fb1fa900808408003b933177880340800dbd005c7080900801169043a70804209340c3000024803c08067e500162c805403336c00143a40fc000a3265b0002c0800883283a1880820294e4003801d044009c02d86c034c08002576706a4801ed17678000c15ac200096080015d092f7c8032,
  0x5361000025124f400c6080002508000350f1b81018401b43801b80e9578005e0d66a402f62ac6a0015625f664000a080acf7004f20806c2c18e80002079e7c02be23ddd8001cab1a700020080a0b70044f0800a2a921c0042080bb1f000438800e0800e710327dc802208004552a82c880060b094c000e0ee67000162c7b1c002c04af3c01aa080074b0476a88144029350003008008412ac6d0800ab04da4001e08000bfc22e60802a04614c0036080123700102080420800709030dbc801401ceec001e08185f50002c8800408007db00d65080ce0a975c00360801807069dd880340800049416b8080300815dfd00012080b4279eb801940263f000520800191080025f01d58d0006241620000c089f539000048800c080652f000b7080e408055b7014d7880ba0801933009cb480780a95cc038608000a702f5588136709af40072,
  0x8000a722715c836008011ab001a248022080b9ad0001c8802408001df07c9b08284292f180030080963b000f28800a08003fb048e04800827ae040046080eb3900565880320801159090e44807c01d994000c080020918bf1c802601f6b8003425d2b0003c5f7c7800060800f5300567c8026080684d00182080540801e9500e078806a08000890800107201e4d000c08000bf0140dc80ae08006fb00d530815208059f500a9e48178026ea400200801b3107fef48066371210002a080986f001fb485c4080045d0070e4816808019ab01606c8004080009d48b76c80060801d4b02c1f0800c0800161369588800629d42c0036080001d0990008038ba0070000a08000a7080023908031d002a161c28007a04dfcc001008005ad4f863c8072080023bc28d70800c12d998002c082149f0001c08028080033b088890807804ba8000900304e0003e0800bdd00ba34801c0800959189054801e62e29000140840e85000058801c,
  0x3567c00600803eff000ffc803608026d5006af8800caf2cf000d808029ed0785a080780800c890040b0803e08009c7002d4c80300800c2f002c9c813601f7e8041408007c3001ec0813edb4884007e180978001a47857c011408024cb0072ec80300800b93006ea480720809cc10002988064080121f0028e0805c08714a10000388006344b1c002808028f7001b6c80025d188800ca081234700075c800e085ffe700015880640800e8f3dcb9080d402d39800ac0800283199f50842e1500d4007802664401722d43e0009e0c2e34011ad08c50000608211df00070c802e08000a7483c78802685795c00161121700006091386d00003c80080802813089c5480241e38fc00040801d7500cccc81820808e010008e0807802a050000a08024af0680948006cf2d30000863f640000a1bfd2c0084055adc000c08003d74d31fc8278084d6e70000a480f0,
  0x80683900024c86780802ab900288c800202ff20004c08000e302a6a8801e080068300429c80061407c0000ea0699400460801c09114ee880500816e41000418801608007d348ff6c802c0800b3f3d50ac801e08018ad038968806c08e7bb3000020801608002cf0186e4804e08ef6800e612439c006408003df07a1e4802008043f103ca84805a106eb0004e8f77fc004208031090025708006db620c00120895c0006677bf5400c40800095239a9c803608005994d6a008086088cee100003480cc01b6a4001690693000120800053080024b044bd500c608000130c918080320800bcb02c20480ea08116ad0005188120080015d7daa88806c0802441009fb0801c21bb98017c080013d9fd9008334080222109808880687235c800e20a1cb6900000c803204f520003608007510030ec801c0d44540032080340100eb788072616de4009008084250036a4802408000ad080010f05c6cd00060858400016,
  0x80c1030003c8818a0805789001a64823c08538af0002d480d201d528000408000670ccae08096b4627c005c038554004e08100ab005020801608001b100a6a4801408018490e926480640cba8400080e7d3c002a081007300046080ac08002a513753880480800b23024288810201da840056080139d00210880540a472000885a05d0006608001f3018eac8030080135d01f6d4801408010a30a38d480d80807be900cbcc80f60803857048b208244080806500025881340802ec1005450805e08000e309c54c80060800f67002898800e0736dc008a98e01801429d095c001408b8aef00005c80881582d40194b55224019810c55c004603d8d800260cc40e9000004805e0b4db000080800b65006680805808026530025b0802008003d705a19080720800c07003f1480b80325d4004208066e3007428800e080006b1774cc80360804de1009710804608000250682bc8012080033b226c808036,
  0x49c9ec000e08003d70839d8808a02eabc0034080006b080011b09378d0018080059f02cf1c8038080fb7d00064c802e1000007080004f3c6cc1000225eb0c00880b1e340024080040900d4648026080189b00636880c007fb680024080033503ccd080040801537001db8801402a0a0002e080049d12a8cc810eb5f2480054d77d8003120800b47317f7c83b6448f9000180772c0002208039af0206948014089adc001e08006a31ee4f881ce08002e327ca048034061cbc012819ae540018d8f3dc00340bd3fc0014080052f0054348010080b2a9000294801808274270008dc800e06f698007e092a3400040602dc00382f522c000a0843a1d000150801207239c006c5f15f401624fe0f000a408000c51ec338800c062e30002204b504000608005510100e0804e47c69400060805dfd0023b8805629db8c00760801ca51574a082e4,
  0x8001b70a8af0801808002e701250080347f41780062041d7c010e17acf800e2080064910c404803208000a708000f10b3e91009a08978d700008480120be0c800180803f8b0248e88014062ce0006a01a61c000c1202c4000608001fd0264788024080195b01bae08050050800000a03956401fa20d9380102028d8c044e080006b0778f881a604753c001c080056500909c805c08004250f7324802e080026514bbc080183848d0002a212c6400140aff84007e080023938394880a8084fd6300005880482fb3180084081ee570005308010080127d00d05080023757e4001c5afd4400c005c72400c8064dd4000a021b1002d80811ef3000100815403ac68001abbe8bc0076080012520cbf880560800269b1139482fa042dd8015c045fa00022080077903f5c4805c080314b001cf4800a08b08d9000030805405ab58002a,
  0xd5a8c00de08000c70add90800208017f5004ba4801c08029f3002e2c801808001a508005ab00b035001402c324003c215954002e6a2a98001208017cb0043148032226300001e80d5ec00060821521000178805e080049d0048b480ce3907a000c467621800c80800a13005488811a081718b00079c822217fab0053e19689c006c08009f50592ec801a0800a61001c5880182932a8000c080685900050080180806e3301eb508076081c3cf000dbc80120792c00048090318300003080200813a6b000130800a08002a100f45c8036080035f34b9f0804a0d29f400520817077000cd8806008dbe2900007880321000061323e94801c0802acd00d434800c0801fa509a9d480183a509c008008016a908a25c801c30717c00180364a400e60802b99002c2080289fb31000140bbfd8004c0802665004a10837403a258004c08080db001590805c0b6b28008a08001370800293082295026a,
  0x8021f100dad08042c22914002008008830ef24c803a0812fe9003048805c4a02c0003402f80800360839d0700024c836608010914f5360809c02ad3801680c2dd8020c080021d01120080660805d190077ec8018080033b03868480ba08025930031108016080906d01143c801e66dc9800bc08002e3080065b00659100ae1044bc000a08000c76fd44080420803833001d4c80080605b40018095a1c003a179148006e080062b0989cc802a1bf7e802580800089089b188094080010f00f0008014155338000404adf0001e0a653c001a08012410425e0800a02718c00d208058df01c368801e08000dfd3c32c80a4070d8400400802627002c64805a18f750002408013191c2408805057284803280800683003c48825408017c919bcb0820e09c3e401c801c23c003e9c1b68001e09cf5c0046238260004408037f704a3f8803a1a6124003c,
  0x804483046458805a09a1a1900000c801a08004e1679630800c08036f701b05880723fcf440096081cfdf000098804204cd9c007c05370c01d40cbd240224080008b08000df6eb695001208685c10000688034080064701db50806e080031d02b3f4803a041040000e719c0c002e02b2d800c20229c4004c9606e4001a1307980022089581500006c803208028c10026b0805ac3e71c00662c71300304081318014a080061f098b4480060ae2e800020a1ac3f000014802a14b7f000100800e2f0017d08018080001f08000c147070100ba0800071080020b02325d003c2788bc007a0533e003a0b977e00020067a20003a0f3aa401761b6740001c036ee8000208002b300576480420800ae700bc80800680a964005e0801ca3000e28800c080003d080004322dee1001208003a1205794806008015bb008ff480380801367009fc4800c08116f500052c80a0021bdc00a2,
  0x26c70001a080141b0821bc800c080a4ed000ab480540bdff79000004801c08012b931a25c8048530e2c00300800fa7004e9c80d2080094d020f708200143b9001a205f6ac025a0812ca30029d88294080021d00df9080420801ea117c80c800408000e5080022d052aad009e08019b113df4880b4d059400010174de0000c080002b08001910ba2e9001808019b50151388024080a3d500a05080200aca50017a0cc9ac000a0800b5d012d68800c0800cf12506b080c019ffb0001a4444040048080026904c3dc80128a5ea8000c5812f00034748c980032080add1001f8480d0363aec01020804dd7010a4080a20789fc017c02d70c002ed1239802be0238d402e80800e353a068c80d808021af0b98d4805a080001f0a9d58802c08061550009a08018113c9000060800295080051b00c695003c2cc56c00060800e6b1bc920801e0804e0500094c800ca6b73c002e080006d048ab080cc,
  0x897a2900007c801e0804be9002a70801e0a0d54008a081dd3d000c40806c0803b7b024bf8801e086d1c027a081c4a700031880964a98d4009e0681d0001c09e688004a08002650322cc80e408011d10d1554801002cab40024068d9c001819faac00241293fc001453318c001e0accd8f0000088060082b6e50000c8808e08107db001b0c807e08013bb0049e080de0807e4100efc4800839742c00100a0443d00000c805608000130f46288004080521300f60080440a46023000008800c080363b000620801c5444e8009e08001eb08001f7070fe505f83f17c4004a182fa80024494b60004c0805e390078d8818e080147116210c802408217450002a4802a08001671d7ef0808e01dea4005c134f2c0028080a2f7005094804408000e901580c801608046c9002ef88006a440840054082997100096c80380805c09007094800a08006c5043bc080087533d000ca080006108163c8066,
  0x4d0548007e29a98c002a080afa30004a880fa0802653077b44847408001f705cb2c8006080b3a50062408032080394d001d0c80181dd3d4006a080025f5053f8801e08063670002ac8068080371b0525c480b40861a5100014c83d6c73ba800140801f51006cb080100800ae7008070800e15797c00100804a6b000ec4809e0470c8000608060bf00049480125a6788002a080118300ac0c800405874c000eb1af9000840820af50000e880a00804601005e98801a080029509626c802808065f3005dfc802c01e434001c0805a5b003abc800234e290001e153b540370080704f01cbfc8132080011512b010802a08010b10073d4806e08000e90b51c080524e8c1c00081b29ec002a099218004c08023270a212080264fdd740028080e1fd002604841a0804f6d000b70802c08062fb0259a880160800eb104c1048014080024100675480420348a00078067610001e0cf7240054,
  0x25841000340f4548002a080774b003384803c080a5cb0020c4800808003d70079ac82ec47499c013a055520008808005fb20e770809e080050302505480642dd92c00361c0fe0003803829000460838c770000e48072080033d07bcc080080805c29001270810e080008b829d6c80040c4bb400186d328400fc080641500137481380ff42c00060ce80800a41983a0001e1b0e0c006c080037301fd2480340803ebd0391148008031204001e08000a3096b68802a080dbcd0066a48076080007f2b82e88414080410b013950825808010f3008c408018080043f033c30800e01c6e4000c085bcbd0000ac80543932b4004608008ef0130688090062148001e08305ef00009c8026080020b03368080040718f800141386d00024030f98000c0481d00010ba93f0000608002332dcad4802c591fd4007e080188500187080360800e750a045c8006,
  0x165a74014c08064930014b4805a668d9800e8080017b0249188008080129705f3988022082c06b00011480140bbe7400580800eef00176480443d4a64006c0804ed100a9f48064029eec001e08002ef02c568809c0821a0f0000c0806e1e44740036598388002a097edad00001480304ca1ac007208002f50431e08154c3dd280012383fc4001808001a33e34cc80965099880068080a829000b0881a809486d9000018815c080015b26e9e08080080ca75000920800cd653f8002a046444018c1eb1ec008e08020ed0021c0811008001330800281032861002808071db001d70801e3c6084002a080086906ce40800e98ae7401f817fddc00060808dcb0005d8802a0801795004f9c80460800329367248800c06e9700078362ac00008,
]

theorem S0 : RSFrame.seg 52065491000000 52065491998486 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004514000401505011150005145100014554540145501055140100115114155514045541415144544111555105045554545545114545555515555505555554555555511154545155555515555554555555555555555551555515555555545555555555554545555555555545555555555555555555555555155554555514515155555515555555555555555555515555555555555555155555555555555555155555555555555555555555555555555555555555155555545555555555555555555555555555545555555155555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555155555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065490991808 0x0 D0 7588 = true := by decide +kernel

theorem F : RSFrame.finOK 52065491000000 52065492000000 52065491998486 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004514000401505011150005145100014554540145501055140100115114155514045541415144544111555105045554545545114545555515555505555554555555511154545155555515555554555555555555555551555515555555545555555555554545555555555545555555555555555555555555155554555514515155555515555555555555555555515555555555555555155555555555555555155555555555555555555555555555555555555555155555545555555555555555555555555555545555555155555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555155555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065491 * 1000000 ≤ n → n < 52065492 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065491000000 52065490991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065491 <= b) (hhi : b < 52065492) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065491 52065492 RSData.cov b hb hlo hhi
