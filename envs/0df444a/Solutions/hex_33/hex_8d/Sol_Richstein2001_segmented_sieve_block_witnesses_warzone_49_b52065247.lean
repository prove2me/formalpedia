-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065247
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:43:36.933792+00:00
-- url     : https://prove2.me/submissions/34c8d475-cf09-4ac0-a151-6fc0eb9d819b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065247. Every even n in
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
  0xa53268001803b7e8002a08006c5007b4c80b803576c00f2080c3670006e0807808001fd5c2f1080640802ddf00241881e8080ffd9000ae880ca08005d503bb8c805a080016f08002d7013291003008000e5013d1080960802f4b02a4d4800608003d1026928802408156f50000f0800e07aec40094080793f001d9480f208098cf00053883840800335236e4080300800fad0018a080420b806c0036080014b025450802a01f2dc00420411b800dc08021950cb160801408000df0800259026cc9003008003130459288118080078b0099a8803e08008230099348022182598003c0a2f9000240800fd30eeea8806c13ad90003813ea6000300844e7f000100801c1f3b78008a0800dc70d5c0c801a08010f1004a80801008001cf0306608036226aac0008881cd4000a08004270294908066036d74000608000531bb1d880020802335060aac801c046dac006808075f500034c80120818b65002768811e080031d1a1624948a,
  0x5db0c000c08017b3001004801e080080500ac30805a080748900058c80460831e2b0002d080080802b3302ee208028080276d001c50800611ce140054021fe40054100003d0fcc0c805a0805179000300800815e87000580801d7100a2c081bcade4e8003008114eb003c7880449c16a0000c7914b8003c0c0fd001de11909401aa084fa0500024082c40800bfb12ab1880061d95bc0002080006b080020b05f7590030200cf8000608006bb2640dc803011e8f4001e4cb2e000a60534cc000e1bff8800160805f1102073c802cc84af400487d26ac006c077644003c52199c000a34dac000500802ed3000f20803c08359ff000368801608000f108003c702e7ad001e080033b2cb8c08018080d8cd001bf080b056ce300046044d54006202e4e0005a080d42f000904830608004cd00862080be03315c00202a130c00225b39e00014,
  0x8006231ea7a8809a7733f40170087a7e3000194800a08016f7003870808409e9efb000018806c021450006001a550005a067a64003c15c9840050ae03f40054080d3a50054dc804c15fb7c001a2e141000120801df5024d3480060800eef023cc0802408cb5ff000038807608012371354bc809e08039af0005f0802a080dded000124812a08017ff0016f8836e08004ff0080ec800608078fb0002c080420802c7705fc44801e524e00005a0801ac900229c803408021e90027cc800c08045a303450c803c08078dd000da480180805ae500510c809c0800c77581d3c807e0800c894ace508152ca9e7400cc42f484002455052c000a33a458001e080a1c300735c800c18944400020800c9d001d008042080052f1426e480601ba8a4004608019c705abd0804e08005c90180fc810a086db290000808258086e5c900013082e0026df000320df8440012032368002e0cde0c0014,
  0x8000d3032244802c01f3e40012bb3c60003c080909d0006e8801602e07400360801d9f001dd080900480900122c56fec0016080051537ac4080080824269000bf0800616173400040295d40038639c7400a6024f6000440950a8013c080227f0013208014718ee8000608140db00028c802e0800095024bd080660a7d6c00060800259006d68809c0804b1300084080500824073000620817a030f74033a0806a8700c6d8803e0801c8b1b803c810807799c01c2100019104a42880421753f400460801acf000bb88008934e0800108a58f8003008038470007c8803008000ad01d628805c90a2700006999afc008e0800fad4bbfb8802c0803095002450801c0db108001e080187f0096cc801e0234c00006080010116659c808408005170aa154802001be140012080e257000208805808003050fd6f880f28b0984029e0800e80140,
  0x46ffe000d408040450003e880820805b4b000474800e0800b2d0f5cc88012d1a28c00426397700064080081503c768813208a39c30000cc80f0080704f00df448018080a28b0016a4817c0816d350007ac8114081cb490016f4810208005bf0052708198080008904af60807c2c185800240800427003a20804e080116f0de234802a0807685004650803e08001fd028fcc80700acac4000601bdc8004e060804003c0802b550015b4812e0801b47000a7880160804b2500ef6480aa03e1280028080243d004db880486786480030080032913810880561b3e8400064d12e0003c13d1680100641dd8000c080009708000ad01845100480800095080029505e2c1007222eb0400a408009230fcd4c808408000b3024134801007c7f40018020b74003809815c00481b3df4004e044de000040804807000678810804474800060800a7b0027cc804e249de0001a0804fd900a18484a8,
  0x85077700002c8024160c5400581179e400aa2b3ee800100801e490060788096080828100168c80cc080017b049d3482600800d0300139c83603bb02400040310a4000e0ca010002a083cbcf0001648006080147505eb50803408008c30045788048080c9410001f8801e080085d33888c800808e7f1900005c80160800a8102b6e0808a08016190011dc801a0572180060080074f039b3880040800ae50058508090134fd0003e4f3cf400ccca675c0088080f17500243c8054029ea4000c1d310c012c0397ec0158099f04001e423158003a094e34b00000c800608cd95d00001880500e970802580800d0f012e98822c080f1b7004c2080060801ff300128480c80802653001cac8082080035b044e80801e080746b0069b48050080021d0cbd2c801601f5d8000852028800d608028f7004224803208032090033e88004080008b01ec9080320819a270000ac802a080e135000208801c,
  0x63d2c0132080166900160881626169d400c20332500036a8a484001201a860000c24cbf80010646368000208042e303aad4800c0800517327434802e0803a31013a7080560803f590085b4800a08002d700fbd08038080049d35e300806c08006ad1e41f8802e048924002cc4afe4000a0801ea10142e080140804505004918802402059000a89990e00034089fb5100001881340803cf70008b080769b30ac00960227b802ca02f58c02184109740072085356d0000b08042069a64004640650000ea0804025012d74801e0900300012085d64005608ff6000420800b9b15aabc80880851d3900003c800e08008ef0029b0803c080201d008848800612df04001c0801ec506738c801455572400607167c40018080037300a2d48016207ab0008a081e535000804801a0807e2f004028800408006a11e5760801a22bc640054,
  0x1dd844003c0801723002bdc803c08dbf950000348016061c380194044420033a023dfc00e0d63e5c0042027cb8001608001e7241a4c803c08019b505b74c8024042f3c004aca5ce8007008006473b3ce8801e020d24004408093b5003b3c803c08af4c001208003770e6578803a080253d00c4d4801a0839095000680800403a878000e088d9ef00001c80e408036cd001e8c814a0389000028080155f02643080900801de104fd10802615603400121656200022080160f006a8c805a08025bd0e28488012c186fc004208176f3000480807e126b4c0006080041b12a72880180802875030c48800e1c70fc002e08c2791000090802608056170006ac80524461600044080224b0014488042080e02700034480c4080037711f96480e00b542403160800d031b70e0802408c46390000188054080f02b002010802a17873400180807115001cbc8054618f9c0114,
  0x80031301f1c480a8080030500dc2c800202bc180028080028d048b888012082bc090001d4803008000f10ccaec804e770928002402a780001e08019ab0134c480260839e5f000178802a08000ad067bf48010080854b0003848020080118111af2c803c0800c11004f94802e0800fd30012f08018080021d3af2c0805c084667f000038803c090cd0005e075bc400fc059ed4003e08078610014e0801c0800e2f008ef88090080092b617388824e09adb40132158858013e30f1fc0046294a80025a021124000a08000e308001330e46d900501774880004075ed0006208015290037f4804e0801bd1001db0803409d90800320801f7b00bd8c808a0800d8d0133308040080e5a5000390803c080065b015b88803c080033b0046e080180801f9709d7d0801e080014b2e4ff480ec3700e40058080e6810014ac8020080cea500074c80c40801a170c26dc802c8df7f401900801867001164806c080229d000e648038,
  0x8007c350e104801a080121f00434080360808d71013054801e27ad68009408001d305163080084801a0000a021054002a080021d00d81880c0080095f07ab68844a77ec8c02880952893000024809c081f74100048c8026183b5000060800e3b0019e480227b42000002080a5dd00dfe4809006eb94002408038a70005fc8054083b43b00068c805a080115f0368c8801608006c508da2c8008a18e7c002a203348003408001854fc5c0808c01f8f8001c502ad0000e4e9cbc004007e4740032089c11b0000d0801808450910001c0800c0e1e18003008065210007d8802a386834001c051dbc0026080141b003250800c5f7898004e08042dd000b5480de4800002744ff8c04c08007cf08a28880b6081b8c01b608004ff0031708048033e0002100802ddf0a7860831207c3ac003a080018d09e0b8801e023fc40006405f00001e06ef34009c,
  0xa99ac009608002090f3b38803c17cb900052038394009670f0200150080c71b00750082d0069f6001106a8ec0001e0800925007e2c8064080092f13734c8002080061f06d568800c08008ad66cd60804c080003b08002a1226849005007fb98000a08006f11614e4800e68e02800300803d9d00e108808ebf7b04006e080922100e120801021da40000c08001bb08005cf0142c900440802fa500442080281846b000e6177c94019e08006fb010e9880eeab7cd400d80800199080078b008c4d006e3daaa0000a05145c00202f2f9c0144081181f00010c821a26bcb0008c082f76d000068800c08e0ca7000020800a0845b5d00027c801808003fd03488480240847fed0004a4804a1a7b8002f20808d410001d4806208028310c659880461e4614008001ad140018d210e40030a0fd5c001e08013f9023c80802208d2ddf000024803008057d30098c4808a08012310216d8802a,
  0x81fdb3000604800a0800191021de0808408077ef0017588012080179f00a104803e0d0f1800d8030668000a080570100732c800c0803d97007a1c8012080048125b0a881624eb0dc00784f5c84001a07a750007808000e914d3a0807004ac40017626d1fc015408007610213b480c2080099b006028805208000831bed2480020802d89038f00803454ac98003c0801ec1006a20802c08007e10080a8802205b0bc00444621fc0016080de77001a7080a20808663000da48078b176a401500805cdd00030c81b20816d770010e8805e09032400028535b800160240fc00440801b7f00283c801e01c0e8004813e6e800dcda41e001140803cc7039c788146085b5a10000bc80a8080013906f1fc80341d772c00f808cedd900007c802a080028d01bfb0809c0800347014b18802208000c1be0c2c801e08028df000cd88038080229d005578801e0800ab5030c64800a108fd80032,
  0xa3f8a900000c8006080044902c88080661dca9c0044080033d0419ec80300218fc0028084521b00033c805c080082703f73c80ac95802c0014080b82d0001e4807608005db002f588054080900d001a70808a081a7e500042c80140dd09c000c0800e2141c584800a6ae5e8001e2bdcf4000641be00001e0800f43007ecc80260800a310744f880b81fb25800aa08d484005808226f10003fc82520801dd71987e084aa25584c002a039918003e24490400061162900010080cee30005d080144a2768005408003d125c6c0802a41e40c009057c764007c0348fc000605d4980024080006b07ff8080680801a6b011ed0806a08005cf28eb64801208004450fdff8805a080e1e500081c803e1536c800360800455a3af6c80120800e5d002068801cae09c0003202be1c00d605cbb00074080009739a3788120226ef8000c0853a19000190801e,
  0x8000df221c948044251504000a0872b77000060802a74e88400d2080016108002ab0431e9408a104fac00020864ce5000190807c22b5e801be01c8f4006608008dd01b4d080240b50e800ba08ff4400ea0800419009a0082c210d1e4005408000950a04dc8006080654b00e238802c080c34f00173080187db9c0002e5d3f6c00560e6f98006a080004f0800089389dfd00c609999f300001880241f9a10001a0801e71100004800c08414890000bc802a08014cb00caf0801c090278500001880260818ee900079480280801df500477c802c0802b330027bc807e0800a3db1ef1880fa3e6ebc004e48af6800ce08039e50006748136080008b766f5081e8041060030008608bd0000a0801e0800dc900445c8004d3d49c0060083e56100038480f208008e150a2d880241fa1b0007e08009053f52cc80060800259026db880160800c8301b41480140807277007a7480280ebfd400aa09e4500052,
  0x27ff58008411d7d000c0051a700060bbae1000480829fa10001408028ab49b0002a4023540014717b8c00bec564780024ae5310001eb939ac007203f990003203ff94003a080142f135d0880ae1e6d44006208008050026188550080f0470001088020080721900029880c6043f5400a808001c10177dc8040080050902559c801835e58400321f72580064080102b0f3d8080749f7688001801d398003c0800a9740d390801e0e4ecc00240804bdd01639c803c2de0540004060bac009608003b9006fc08036754d04002a08004c122f200800e08026590011d480220800359012420800c08003371064e8801a8b9e44007c11067c00440801d7d006cc4807008124910000e482f60801a050018b880dc0800af3b4b370807e08004bd029ab48066080029508003010065b900680801db3006ff8808a080585b0009d4800695f698008e,
  0x8000490612ac802208004e1005058808c1a3d200040268e60007a22369c006008060bf0126c4801c1719cc001a08a7c00010035520004403f3e8002a0800829003d7c804006069c00500803029006b2c800a080bdbb000f908062080013709e984805a1914080094317e50031e080480100081c83180811c0f000c6c800c042f2400bc21eb840004080044563d5fc805608005110427c080360833ff500021480a80800883119014803c19151c001608004930fc1e08006080568f000294802a1488000014080274d0061788048080d9800240800dbd028f008090080017f029b60800a09823d100000c8006080000d12da4080540945081000018800e08005e7366454811a08069e300057880ded027c4002e4c42b002c61341ac0430080010107209c803208000b508000c103aca10018046df000041855c8000e4ef9a4008812630c0018080080f002d6c801a,
  0x26858003408009fd3c64e0804e08781150000e4801e08000b5038e688060080c5a7000408800632d384004a85e4a8002208026ad000c9c8012080109d048e4080ccbf26f8005479638006ec0377a800302e4c7800d80812667000ad880122031d4001c7303d4004e0800617105060801807089000081b4ea000ea104b3c0030c683a4001c08a3ba300003c800e697bb800820800b9b4e5634805608efc75000028801c0800757008af08006ce8b9c003008023450988d48002023180001c08010fd027e58802420b800003e05cfe40078095db7700001481120800ae717b3b0804205105401c4073f5405260801c8b0233e8800c080b49d002a008044087a4f1000028803c6e5f00000480c6280014082e5b50009708022080fe9b000144801aab6c28005e0800b1100168c8014d9d134002808006f7002cdc807201e2400002,
  0x5931b000647ce438006e08007e12ec544801e0805381001fd08084082c771000088801e0801e8f0040e4806408016d9000d74801a023a50001c586068003eb18ec40034080c91f00024c801e24a788001a136bdc0054035fbc003a18e1d8000c0800d3d00309083301331d0000c01cae800aa08125650008fc80340803c65001b3c801e1f2e40008001f540000c03345800a20800bb90140548018080357d009494800c06ad2400b40483dc00181472b40006081a9450005c8827003e678004e08092e70074d4802a09c3f80006843eec0084080bc03002a1480280ab3cc003c0801b59016d9480920820dc500008880040800e8702a5a0801a08003fd05700480040856b0f0000cc80140811bc900011c801c0276b400320804d6b006220812008011c50bd9e0804608004a90e69f4806002c18400080800a974a67ec800c24ab340012,
  0x801391000e4c8084080735700084c803037d21400840801319029a2480660387d8001a080045500a3ac8030a7e714008816b3240068080b50d000764808e0800dff0d306880a40800665d3246080181932d00018729500002a0800347006a64801209da8650000088034080025f17136080b008008a501504081440801867002278811808b9689000018800826ceb8003c08000f1040b8080a8083eef7000050805801ae80002c07119802e2080010108002cf0242d5026e08252a70002b880064f62cc001e080552701a340801a080006b0bb8c4803c39857c0004b34dec00a2080027747a3d880864eb26c006c048604001008009f7004ddc808caa801c002a0287080034080065b03591080a8080041b4ae7a0801208689330000248024080a5f700db3c809c30d734023c262bd40060043a14008891230c01ca0801de10008608118080015d986730822e07bc3c0002,
  0x80094d034320805005b940021c137eb80052656a840054080018d00a5cc8042659fb800261e9c74000a04a5980008aafcf800345149e000ba07572c0042087468000e031a6c000608013370022c08042019e4c00460801a2f04371080080802d9d0697a08034080650b0007f8806c080359900042080360800ffd0166ec803e0fc0e80024049bb000586ace00035409fee8001e1048d4000e6c170000a615f57c02be08000710800095064c69010a0801529001b7480640800761448ecc800226f408001e3a672c000ca1ebac002a0804e9b00071080060b4b2c00040800517035cac80122318e800600800107041448801e08047a502dbc48038080582d0047bc80780c1e64003608054350007f080100887eb7000030800e154c8400840805beb022fc480640ab9b4013e062388029008022bd001378824a,
  0x42443c003c019edc001c080078d019f14808a08010f1001c0881100751e8005208003b90082a4824c080049d08091c8242080b54b000fe880180e0ed8001038000035a37b88014081b18d0016a080100800829013440804e083e3b3000204800c0806449015ffc804e08045a3000390801e0801a2d012654801a4000002c2ab80c0604a03c0001204981c000c080062302464c813c01d22c004408006a1008bfc8024080260b0005e4802e080060d04d76081ca08071ef000494831208001e701a4388054347900001818e630001c0463980090d096680074084c4950000508142026d840006080d933000c0080740809cbb0001888006091a595000014803c08005570247ac800401e354003622b420002c1c8d1800120800ceb008f5c803401d82c00120370c8001e080c181000384804a08018a7000ec88058080187103214880440812bd1002350803a08048ef02d96c826608001c90228b082f8,
  0x1b9b10001208572f30001a480e6140d20009024dfc0000608d182500001480041ca25c0036080094f4080c0801e083aa0300015c800e234068007067f7e8000608004eb012f0c8054080013d0362c4801e080069d00fb58800e04158400340b90dc001e08000df0a1dd8800c235d4001dc29ad780156055c94001c05c2140002b96ae0005e0e5f440042080059932ece0805c0800773195958800a0802fb3015f6c801e0ad3e800505158a8000604f9c400340804f19006dec80c08296ec009e2d57f800461076c400302d3a44001a080051719c768824a71898c007a08006fb3aa5a0816e080010f04fa548028b5362c0048081fc870001a48036027198027c080001f0b7840800e08016b528dd14801e0808ef7000458800408007ed00f12080d20801b25000e64805608009230b84908024080033b007648800a24ccb4005c,
  0x801b650bd630802a0800de500495c8014080356f00051480b8080107b0b90c48080080a1530005e480a665e87801ce0800eb90022ec8008448ad4007c0c1e9c003208009f5001b50801e4d6e5400160800ddb1d59688014080939500b420801c47d5b800203cbaf800ba0817bcf00143c802a4256e000640800853005cb8802608024670f84bc803c080008b3bff74814e08954830000a8809272ec8c02387203b401ee080160900342880060800d0f14938c8088826584003208427cd00003880180800335008be880060805fd50082f48064080116900b75480300800acf0911dc807425f25c00900878791000044813230bb5800ea08217030008ec804c102114000608000df08002e70c0841007208040a3000cb4803c5e67dc001e083a5cd00040880065e6464004e066f00000c0800a638db3b88072467d6c024e08012b3035b4882ac08000c1080010d02c3b1002426a248002208000e3035244805a,
  0xa2fd800018c9de90000202383400fa08004079087d880200800dd5004c78802a0237ac0040080075500f624802a080007f08000b31ab531003c736ba8000e080063d00923c8010439a0400c20806ebf001e6881eac9ad7c025e0e93b803361be3040006080035f08008e10048f10038080427d0005c0802e080005308001672f7bdd000e09108800180b757800700ca4b80084066c30000208165f700032c801241df6800c0080a6d5001688800a080156710b6b4803808013d500448480120800f6b002060803c086c977000058802a0800d8b0141f4801644f20800020801105302134807608035ef004f08810a0c38d01000004812c080138104db0482dc0802e250021ac805429aadc00240625340016080143b325e7880060a383c003c07aa84000608036590008b880060800c9d733674806869c424006a080116345bc588194082db350001f081f201cbd400b20800061080958806c,
  0x800409247c74801401cce4002a0800fad062a6884a2080007108001f308639501100801f9900ff4481ba08003010d55d0800608003b914c97c8066bdf8e80008070eb80076080028100ddc4803e026f20001234778c00062bf450001e078c8c00c4a3fdf4001e08001eb324e70803c8102b800501f39e8005e08006df0e41a4803008002dd03072c80420e79d8001412473000240806ef900026880460252e40080080a8e500023c81eca5a624013008038d7007dac806e08034f1000bd8801008000df01d3e88030181b48002a08030950091ec809e080033b030038806a0800d850323dc8002039d000040097980009e08006413bf4a4824c094f84023e0857b03000210802cb35d18000401dd9000120549840080390e8c0004080289f0d8984806609a008001881f138009824dd08000a080d4630001a48014080018d4decac805e,
  0x8005174686008014087ef800060800409025f6c800a0800ad9002b98802a08016a90068948050022b7c000a021bd0001e3c6b7c000c0a0fe1b00000c800e080015d1166c0800c52c9e8002a04d9b4007e08007d3046b38804c0874ccb0000c080080800fef0092f080c00a2190000402b788002a0cfc9c001e0800f59023f2880540325b000060ef75400300871140086c9c2d8016e1ac1ac004c080dab300066c81c808024290fce7c830608023dd00472881d00446080048164158001c0800e1d00b28080020814515000424801c33ec4c00360805713000dc8806e4bf41c001e048140002e08029ed0d4394801a13c250005e0801ae3000b1c802a08001fd017160805a0800dd5002724804e080069d15183080486255c0000e0802e03006b848012544900001e04c21400244073fc00060826ddf0001d080040b32980072,
  0x8008a500e43c80240800a6701d4fc80023a2a700120cae130003608002e30088b4806a08000672bef30804e35c6dc00060ff6a8001a74c674000a08004691f3ce080080ca430000c0801c27002dc8802201b81c00060801da500124880800803df3000a188004080ae8b003ea08290082bba30001c080280dd07001261142f403fe080089b0c16e8802241b1c4001a09a8405000010800a2732dc00300806bff019194806c9dedec00263ea368002e080005908005db065bd5000603e490001401d498002808064c901a1a8802601ff0c002a08001e700cd28800a0800a7f01728c800c05f57400800927d4003c0800b2911bc64800a1d24a0002c0809fc10018588030080074503fa788006080f6530001fc8124080668b003cb486bc080082306fd1c809c080189b000c1c80460e09e8006c080b40d000540800608016451422e480261aaed8001c081c900018,
  0x80475d012648800808056b10058e8809a080d0ff002c1c804e5e3f380014125690018408021b3002aa8801e08001fd3c693c80807aea5c00160db2400014080015b050938801e0ac4a4002a04ed48010204c964009a0801e070010b081b808004c7080050b009f2103ac4bf0d8003008010390197e88002096c7c0004184a04005401cc2c00080806785002fbc80d20800649053d40804e08001b70219648016080028d08003a90110590048080129700259880b0030508009008004ff02a7a8803a08064a3001824800c0808759012a44803c02f91c00140801d4b019ebc800a3257b8001438a0800006035d14001e56b02800be0c02dc00360800fd1029670802416c4b80066127bcc004e080079fc61aa080840c3348009e080ba7d0037e4807e07f42005440801223004ea8806e0802c2f0b5114802a54e43800100de468001e759c0c0018,
  0x292fe0010e0800259006e4c8024080011908001b706a9d504b20999f80072080176300100c804605242800380802635000758805a0829ec7000154800a282d50000e0800fd1005674800461c17c002c0806037000a4c8078080fdc9005d44801c04fa4c0044080031340a974802a07b250005208006795cccdc807e02a33000cc08089b3000a988008080170902bef8801e0824139000064809449083c0014d8427c006a0800277154f6880ba080064d0ca0bc80140522ec00d60800bb7883bc0806801e1d00024080433300ef188022aa5e6c007808006a305a4bc8018080e879002304801e089bbd50000188008080597500f7a8803c080102100410080720800b5100b294801c124bb4010407f5d403b26453a801b828fe080054033b20003c080094d003998800a080021d05d9b4800608000ef0263e8800208001c101070c801e1ae898002a226e04001c08001750321cc80a2,
  0x268540048d73a14001608d82f9000030801e0d2d8c0006497988002608087170009bc801e030c40002a149dbc001cb2740c002a08004d50063608044080a24700272880480482d80016099d8c001e1682a000d808022b7031b30801e08000b50fdecc8006080021d0157c880360800c25003c24801e0802c7700c3c08174d84a280644886a900018080008977e5e0802e09681c009e08003770d09b88034073020006c14e8d8003c1a3430000c0800233329568800601d9ac0008135064003c339b6c003c176c84000471e08c00500800a9f351c34800a246a5000023c7f4c002208029bf018f18803e495d04001606f780004808104b300417080304baef000982ce220000a1c383c00ba08004ff00ecb880c203c73400e2281c700090b50d700044080551b0096588064,
  0x901a0001c080038b02f7488002027b8c00b40f5b7c001c14a27c00180800617021c8480020801391058870803a07a7e4001e080021d00af20806219067c00fc08134d70007dc8024706654001008002f908003df0077ad000e080259f001d20800408002bd01f968804e0a7184003c080c17b004d1c80f203c260011e080474b04721484560801d870612a8800608068e10018e4801a4155c80052d735140042080083308b230800c080081529812880082dc4280040080166923290880b40800061052e00803c049c98005608017f5010e0480040800e6b007ca4802008002d72ed9ec802e08006790209b8804417ae9000060240ec0072080028101a9c0802e08108b30027cc800802dc64000a05b8c0006c08006bb2cbde8807a03d2140046088b481000138814cb01f50011402d2a8000c027250057008f00c1000010801801c400002408025b105f27880f6,
  0x8182b10018d0801203839c000c981c3400280800481010b9c8032081dae30018e080100802881000840800e080158f003094800c61c9040006082780009008027530aca608006080b5e70001f4800c28762c008e19de2000120822cfd00009c801e08004ff01584080980883cd70000d081360800a7b005db4845e1fb268009c08009ef009cb0804c0b2128001ecbe05c001a0b4a78002208049730003b4805a2bbd50008c20d6e8005e2525f4002c0801615009c148030027b3c00040804e3d03c9e48006b1a530005482fff80024080083f01de20804e08002d70db48c800c0801855104e74800e01e4d0001c08398e70003d8800c08007c928f980804a19231c00420817deb000188801008000c10f5f288066080052f85802480f80800a31003afc8012038a58014e4958dc017a0800a3d442b188458085839d00005880940800905001e00800e0800aab0044bc8042,
  0x2e7e8c003e08006472034108052050cdc000808025f700fb2c803a08008ef00952880601fd298012204b41c00360804dd7001898824608001cd0165bc807002300400983ae35c00246c2a140004d4775c00121d3088007808004070fd068806008001c1080035f036169003208028bb0055c480b40bcad990000048028080138b075da48020080110500ca1c803455bbdc00a28d0b1000420c8514003e08009e34414d08006024c94001008003a10310448018280b3c0096037ba8007208005030278f4810208040910030c080200800b5dab6280803401f7280036575934001871961c002a0807c6700130881e008005cb61dad881bc0800167032f10822803dfe00026081396900029c802a305c00005457a208003608001b72173f4812608003cb005f60800c08005d5004eb880ae080c77300011c804c0ac20c000808002b30a59ac804c4a1624000e,
  0x5bf9800030080080fae222080540800cf100b26880080800d2b2f9b188024026120002a0800c5f002fbc801601d460006208021e500193c802a1da148001608002f509cf848008116fec0048080f86f00019480100803cdf001fa4807209ce11500001880a85a172801740822e79000a80808c080089f014d2883be08d4ec016808007d300635480020bfa280042080007f03df7c800a4b0780001208078830027b480200803aa5006194807208008ad002d68801c080035b004500800808000e5063f10803c04cce800480805a9d01dd2880b41d0f80010c08006650036d88026080421f00211480160804fdb001d10801e903e040072080149903c9f0801a1778fc0090553964021c08009230deebc8172023d6000c80805cd70002b082521edd0c001608030bf003c0080660800e5700f0248042080026bb22b70800c080016708001b10307c9000c09a080004408009a3011918805e080806500129c8018,
  0x6e0880012081c001001554803c085079b00003c80725f40a8005a08038530009fc803008005e701f1dc800c080029500b88c810e055170006e0805cbd001ad4804e4640a80102080d92500010480dc0800ce5024cfc8090cbdcb4001a08001a501b4b8800c080012500ff10802a08000c5068e948244048c3c01b603bef800fc16ee70001e0b2f440014080068500264480060588e0004e080881f000304801e0a9cc4700000880400801cc90a1118803e94bcdc004e1ef7f001a40800b890171e8808801d598003e080078d006acc803a080153d115cf8804224945c0006087618002a39f1140008c1d5cc0090027c9400365914a800d608001fd04b66c80260801ab901987080120807f5b0001fc80840801eef011864801602ec08009608008ad0107648074023d8c03a202f84001080800ffb0041b080580cb700005a08026c30045248066,
  0x800ce3009474806e080152900a14880100800c6d15fbe880060b33c4005ab87508007e034f44040401acec00420802a89011d80800a0807685004f8c8012080746b0002e8808c0800fe927919080460438fc003e081aee700062880120808447009ae480820807a9f0042008078081e15d001650801e07116c007a0805fa1000a6081cc080028d634788818e950f8c00480b7cbcb0000048006080047f01f8b0801608002ab3cefac800c089d9750000cc8036080146b385da0800c080214f0869e8809e080548f001544800408006a301ee3480081c02140046080006502d52881b01363680092080077300a3e48046b51c2804b04ea128000208145bd000f648016080051b02518880142cf660005208018b9015c2480140800443005e048024797e6c003071d97400165ad980002a080062b5e5edc801a080ca4b0060c880d62d4044000293d958001e0800871cfa49c810e041cb0001c,
  0x369000116d6bcdc00100272ac000cd9f74c009625e810001208018df03e484801e18e0100024080026b0b01d880860f947c00a00885aef0000cc806606897000660f09b400d2081ed19000840802a4324a4001808002cf228e948006090044d00003080780800595014ac08050080aa8d0003e080cc0a4b9a500000884d808003fd00a1e88024d670d00024080de8300106880020818e87000ca480160800f0d0184f8804e080013307347c801e080760f00b640802008064a3000400800606c8cc00040991c6300000c800608025010175208030080003d0d39808050080017b0800355025ae1001008014710816c0806208033790004948066b26a300042080276b01151c801c084da230003cc803c08061b501923c80f608004c7005a9080920800a6700cecc80f41b9474001e0800be10198d8801e08000c7b57a2480320804165009d1880122a2c140012034120000c78c3e8002808008db004f68805a,
  0x8002e7a1a704806012aba40012021ec80028085a51b0000a88074d865f000060800c2f005d2c806497401c003c5bbdbc001824eb14000608000c108002f5013ea90026093cbf700001c8082080032902a5288060059658001e33194403f6ae8d30003008000c51842f0803c044c28006c0a002000eabcbfd400e4081f72d00030c80721a8fe000560dd6e4002a1cde600030026c0000480801ecb016c70805235f84400320801feb00242880044243e0000228a99c001208006f7756ce880de04766c005803ac74006e1dfad00016080cb29000c6c805a0806037000a5080360800ae507ca0480aa0800ce30a09f080240800463138d28802a08004bd0beabc81cea0e2f802e20c02e7b000004813e080091d0059d8804808065930003c880942371200002bb11bc001208002cf174c88801e0800239012a34801808003a908006bb008f3d0046,
  0x800a67009340806a0ffa2c009022c854001a0807507018dd881740803af300163080340813aed000648801a094b2cb00001c80fa080a10500462080740665380046261d8c008c7a981c001c0800a9f002f34807e02cb20000c0d6b7800260e4a24012608001b100e11080240800a750ae1e880100800125081b888008080034717dde8801c08003e55d1b008030068b20000c075fa80072080074574d87c850408064ab017814804a05eaa8004608014e70c183c80120816f7f000bb8801e08015c114bd4c8014080033d19f424801e0800b1100a11880360803bcb05cd4c807e080089f06a9f080400359700074148c78001e0801223005744804e08001610462b080360800b29003f04801608025d90ae13880245900100044044018011408002dd056980800a1d7f9c0096080002b23acc081280803aeb0115d080ca45e40c00bc08000d301895c82462701e800ba6ae9a4003c,
  0x8124450010d8803408000673a8bd0801803f180000805d7d0003a517d04005c080020b04c3f480e823eeb400386181cc01080800c61072dac80a80801b230021c4802808001fd01043480ba0800509152e20800e6330ec0010082505500008480660801c4f00610880e00800da30028888498080079d004d0880164a9cf400260802329001810802808005d5007da0804e821ab400b6038c48000a081663f00012c802a0800f2900e9108020113470001c088098001a0830b210000a480160800083066fa8801e1bd53c004a08402dd0000b880880801c55001d8880500800449174f58807808018130157488046082a88d00021c801805bb0c00540800a1f006174804a0800577003b908076080c3850020948018080028d00ca1480300801d53119f34801e08006170ba408803c080072701ac40802608108cd00094c803a080161b112c80801e0e6de4007808097150011348002080010f0338b08034080660101a6e88014,
  0x8319c700057080445b8a880016cbdd5c00240e5dac00903eea4c0044020a4400e43702c4040c1d73cc0248080f79d00277c802a080024b0b27c8800a0800ad937b2348012025fb00038080109d003800800aa9e6fc00060cbca0003c08008710174a8802a0807c1b00087c801408055fd00136480480801b2500086c800a3eb96800300a4118001e02becc001a080075500393880420801b7f001a0c801c156654000c019e0c00140805f77001b34806a08560ff000078801e080040902f7248066080e90300012080a81862d0002c08023ad0462c8804c080001308004bd18b8210126080bae300956480503a142c01780838f050005dc800804d8e400b401a99c0390080a59700051480ae4920700046064e6c003221f2e0001008000f1144d808012080cbe90031148006080ab01007890803008011ab0173d080380800f67068780806a40b2f4004a,
  0x80332b037884806c3de0e4001e03a8d8002001a108002808004eb0082c8808608023dd032a44803a0856dc10000a8850c080048107d4e0804003eca0004808005f32aae90801e0805dd3006d74800c08087b300063c80c664b270002608000a301b934800608099bf00d678800a17340c0030080011506357c80622603e0000a080044f0f10a4802a076b18000208c0a4001c099ecf700002480240969e40036080098fb5d568803250a304003a056a90005c0a17380010100002908000650b2789001e09391a700000c80ae08099c700648080300800f530010e0802a08141b90004d4802602a080004602996400aa100000d080001120e5e100580800293019650802a4dcd6c009608006a3813990802027b530000603bcbc000408029f301e9e4803c08020a107e1d4802608040bd00192880340867763000090804208003b3018e4c8006080076113f260800e08b156b00005c80527ff9e00048,
  0x80f1d5000a0c8006080023901ea588024080800f012e808070023ca000328433f4007608020e7001b30800e08003011878648028080aaab0002c48044080b963001244802a080878f00042880040802ce907560080c2209a74001208006c50238e88094077850001410bbf800180801115011248801c08011c50376e0804a0815b8900043c804e089258500007080060811e6f0013fc802e080543b00268880780848cbb0001c8800e082b357000acc801811ddf40148081881b00038480323487a800ea3d870c004c0837d2700021c81ee4a9d70031e0800829018e24825808022090073f4805a09a14b1000010804e08007b50059ec8036080a5e90079a8801808000c52a96288004bbfb90001e2d024c00380801bef0f07c4800a2c847000060801ee3000edc803c080add100060c805006e3a4008208114b9000108800808004fd008ee88016083a78100023480606c591c000e02e390002408208510008988046,
  0x802f2901adec802201af10005408000bf08001670220c9018258f7fc00ba083f535000410821c0800065051c9880160800959008b5c80060c9120001e047a3c00920813553002780801eb100f400361e5fd800340ccab00030083e767000210801408004eb5651188006080718300666480280852fc300018c80ba415de8000c080078d29c400802408008bf010788810e181494008c08024bb03e99c815a56bef001e8080128f10a20083220836b21000054801208058d5000a98802608000f108001d3049cb500040b630400060b533800660800c25001c8c805a079188004e1e23dc002008004cf080050900425d0024080028d0e8dbc8024083451900004c80767a48a0001405c608004e092e597000014800c2d52c4002e08670190000a8800e0573f4000c080e6e30016c4803a080009d0d6980800207afcc003a080059f024d98805c62a010026856dd80011a080344502aec483bc,
  0x81ef8b00007c80700800b03087b0480140d5e6c001602aba000240800529054cd8801a70567c01204cd9cc000608006b9071b78809a0800955073eb480142d5fa4000a08002f9089268802008047fb003a78800a08008270357fc8162036d50005008016e501049080f6080df5b00151c81ae081d773000c4883d408000e501abc08040084eeb30000c0801408056150031b8801e08123c000c081581d0000dc801208018eb000b60800419c4e80056025c1c0028080139f0012e4802a080511700601880080852e7f000058801e08004e118602c80100801da70e987480380fdbec00640819eb300047480a406abac005850340c00240966a0b00000c81822568a000040800313035f28805003f9c800a0080132d398fe880600a3c08005a05d21c004a44af50001855214000a80802795002350808e08196ed0001ec82720803db50012d080a6080245f001e548014083e3ef0004348024,
  0x800eb1001334802a5a916001301332c0002a0804d8100038480b608001c1080025702188100a286079404cc080017b080035900c9e500240803f8b01914c803808020e7011384801008046a9013524800c08110bd0002f480605573f40084091005100003c80080802db50098748024517f240004081125d00143480144c40cc000c1d5ccc003028cc7c00be43941000380800eb9062e00805e1dc79c001e080170901e948800e0800a85003acc804608010bb17526080080807d1b00c17080ae0861bc10000ac8010080019903f0fc8012080115903e8b080d834d7000164080022300b33885021ef6e4007a03ca40004604c8cc00321e1e10001c0fa2780012080031d00486c802a08023dd000ba0806e36472c0024080568d00fde4804216ffb800184f3438000a080a9310074dc805a082548d00090080380800b15002470803a157ac400c02609dc006e06adc00036,
  0xd0c74c004232b620004e344c94002a1aca9000060ab5f4003003027c0060023b44007230ae600036023e8c000c4439f400120cdbd8002a080024b338ebc8044101374008208076f10120a8801e093cb3b00000c810e080067f0480c0807e425544005428872c001e08001cf051f608060100010f0387608056080016f06d72480d00803b5306162c82100802fdd01494c81d601e4880046030174001e08013810b25c08078081014b0002d080202678900028080008bd4cac080740242a8002e4b33b4004288c18800540800a39242af08012080050300d2e4808c0805855006b5480ac8da6a4017c08092bf000c7480060812deb0015688034080ce150042f0805a080a7c9001b24801a0800329120f5880c0080006b0a46788052081649b0008f4818e0800f955e74c8803408001af017f408066090564002c080dcb7001364802208001d3026bf88032,
  0x30798002a080112d0014dc800e0800ddb008c98802e08000e5023fdc80720802f81023298804e01c2e402f0044d3401e4083a55b00039c802c022054003a3071b800bc01e6700042080170918a1a4803608048a100254080100834fe1000120804e080b25b0079bc800ca5e91c0006080008b62bce0803008000e9027a8080180833aa3000210801a3d5b9c0036080035504caf0800a0800bf50055bc802a080066507bd08806e0800ae525c94c809c08db2410000148016080aa3b0010f880b0061858001808003c702fa28802e9d5aec01100801d1b032ce4866c0801b2f00088c804e083cf79000128801c08058d30004b080300800cc7796890802c01cb28003c080031d21c02080a003342000420802af1009b7c800c0818a43000b0480320809a5700136080120814e4300070c805e081689700060080200805a3b00824080600803e1d002300801208e1c2f000034804623cb50002c08eb58002e0803ec90045cc803c,
  0x6a67c03060804819000728811408009770021d080100529b00006080cd5100012c80260800d2124df78805208014cb025a1c803008021c70e2df48086080413f000ab8804c0802a1d006e10802a084ecf700021c80300800eb107068c803c08001a505fa24802408002d705856c802cb31f7c0136259fc801a40800a75002370801e095334001829ce8c000602c3b8000c081a9810005a0804e104874002008006df62794c80300aed3c00360802921083378804808069290146c8801808018df2693a880100d909800e062325800160489cc001e080005908000fb03aa71002061dd5002d6080033b008e3481b40800cb30020dc801a0801b7f006068802819da48004408015d700e5308084080069d78fd4880de080234504156c800c08000891928548046080020b01072880064d11ec00ea08510b5000228809e0803eb9002c54813208000df121dc8804c058650000619602c002a0928c210000308024,
  0x1f9f40060080059313999c801e0800161080042700e8790028469f980042b218d4004e7595e8025801ab98001a080a8d70067e4802e0223c8003208001bb689ec4801212104000300c0ee0007201ca54002203037800c0080aa17000348808c0800067080011503b561001c080d5ef0001f880680b28c8006614a6740012080166f00d078835408000bf080015b01448100781eafd0004e08008dd00254c801c084b4670001a4801209b08800060801d4103489c8080080269b00415c806a0801af30df968801808075b50008b8802a037d9401e002d414000808006d9004264802a94f79000421d51b4001608019a30086a080980801cf910caf0832a58d3d400060800d4f009dd0802248a35c001208002e70eeb7880121670c400a20a2c0000260a2276f0000148070080010703141c806c0995ac002a0235980014080673702398080303f3860004e,
  0x3fb9cc00120cede80012080076d01d0ec8018b369bc00280800e2f05e044808c08000ad198db48030520aec000a9f2f28008001a24800040800a6304f1d0807e080149927045c8036095b7d9000018802c08038d704f2708060080bf390007f080c6080096b0017a480160800d3f019638804a080337f00154480aead01b8000a0800427005b14801a0800c774defa0801e8005dc007008004a3006cfc804408016bd001c248010051abc0050195cac003c4299d4002e01a478000203080c001210dd80001201ae7c002a2b6ad800300aef945000008800c106df00034117fa80014026e00014808127d3002fd0817c01f38800220800b152542bc806208320390006b0802a0809f9500aedc80120800641002848801c080aac50003c0803c0804f67019b1880088731180028080c70d00013880560800b2d00c6bc809c159d0c001e080010d08002bd06db29002a,
  0x35cc0001e0224ec0022080028701854080080800e3b2462b0804608005bf006d74800c08001c1023acc804477f16400221fe840004e01ae2c00500800e7d002af480300f2ef400280802f4b02259c801e080041b043c38800e04ee74001208001190800199098de9007808017230023a8801e0801eef05f0e4804e080108712c91083dc080122b017bc88156202b3c00ae04ea5002720803bb901264c800408028bd00dd3480544c887c00020801337016918800c0800a310f08e0801e1e6e54001c2d9eac001804926c001408355df0000ac802201be10001a230eac002e080001758980080de13af34001208080cb013ce0800201cc04009c6a4abc002a085fc9b000050800c522578012408004cd040e908486022fbc0102080009709d260800808060e900cf70801e080138b1ea0fc800c08030d701429480ae080371b0621e0804203a35400120b442df0000088006,
  0x823e08001ecdace4003a0800107080018503bbf90018bda27801040808ff9001ba08190080065b021e4080f608034570046ec801a0802773000920805404fd6800f45747d00008098300001c080016105ce08803e0801a7d00a924803608027b90054e0803c088bb13000058800a0805a11001ddc809201eaf0012005e4f0016e309c1c018a08004c7061e00805a1c7e14005c2173ac002803f8f4000e080179f04d438801c0985b000440e972800227cc80c00060803d790007f88044086cdf70001108048080abdd006e00803a080127d16f11c805a0800d0f6059888032080018d00bce4801808527c0094099264008a08001d301d898811c08092870030d0802e08005a784cb1c801e080262703d9f88060737958005a0800bc30024b4801a080fa07000230803404543805a8041e88016008003a9b91a98805ca0e8e0001c0802975000af8804e0800407008f348026,
  0x80113903fba0801208024850125ac800e04ac20000601e24400303eff54008e08066610037c8800c080585b0006c0806e0800a670592348016080007f035b68801875d8780048080079d0238988050032708005a080020b09bf14803a076770003604bb4c00241a18c4001e0801e9500ccc0808c01a278004615636c045c025704005a08003ad0154b081140800f2521bbc88224030740005208005cb0092f4800210b298001c145aa0000e0804a5d000fa4803a0800713056010800c08000a308001b702dfa9001a08004eb005834801208011d11b6fe0800c08001a57d4e9880a009b028001817a6a8007e0801b73054a74807a0fcb18001208ba240012080020b00bc608004290d48003c08002f900e460807a08012290050a481180829b550002dc82240801c8101551480d20800059028e50801606cb940006080061700eda8801408001eb0246d0801c0800ac1008cb88098,
  0xca3e0c00421d61a8009c1ef9f0001e090e2ef000024806c08026f506276c800208000df08001f311598900782a6c0800760804be30007a4869c081d23f001314801a08059e30043d08004330348000607b534000e02d5e0001208002b332230c803c33eee4006011320c002814aef400e60806ddb013d18800a094d17300000c804202601000140399f800180802fcf030a88800aa4f85c0032627980001808018ad005630801e71a4ac002a080037108008db005541001e026404005a3f14f0001008172b70004b08072080727f0002f4800608000651629c080262d2ac400be0cad58005a0807fcf00230481582631ac06fc42df9c0004099f6c001847f604004a05fa700016092d84002c25708c001608006d95bd2e080120800493065a0c803e05258000460800b8d00279c80144989dc000c080019930a43c800a,
  0x802d07007c74829c0248d400ae0c58e8006637ce4c000a2284080038030188006c01cfa0000c03eaf80022067d1c001208000a70319e080261c2d34001637fe78000208821ab00002c80460395b80062082499700011c803a080098500186080141779380012081d801000134800a080013308002930b13c10090bae5e000061a8c14003612d0c80026080157d000dac80fc080c181000e8c802a085959100007081d4080025102e2c8804217bdb404bc0800e1d00dc3c80460801e4912372080a4b53528002e01a2d40002080016fc4c418802e0801a3f002214801ed6b8a00032b14b5c00b80802b4f001e84803c03c69c0084080395b0560ac801208004c717bed88060080a99300094880140886b5d000040804811a71000040595c8003808090c1000208800a9efc64004a0875b000582035200026080008308000a307ac750034,
  0x800089068e3880080800329390788801c08012af3ba6c08018c29eb000080800013278300800408026dd0224b8802408000e9042f90803012801000068bcc14005a832cb00042260d540012080ce470009788050334178007e08f6b5700002c80f008007c9005b1c84980806c5f0003d4807608002f9201f9080061219ec007e1852680084d3434000241383d80014040910002201a574004e08127150000f080a813cda000540800301022ea8802a0804253001ee4802c080210d001dcc80220801391057d6880023fb29c001008007b5051f5480180cef3400ae08000c508000e5075b89007208068390214ec803c0802e0d0032048026aab310005a08a56a30000648054080add500019c80760801f1b06cdc88032080755f003dfc802408387f10004cc800a02f77800480826b75000078800808010c1228c5880480804807004718801e02e7fc00ac080860900273c826c08004eb04a23c8238,
  0x38b384001e0805d5b002ed08018034cc0003c088bb8000c0800ed10032f0808e08006d300246c801a381d6000221a0cf4000c040d6400240800c91013d1c8066080004f08000ef074911003ec0d5ec00060804bf1000a288048081887500026880120803f8b00062c801e08eac4d00002880820801a6b0094d4803e080364f0697288046022e9c001e04e45000320821c31000094802a0800dfd2d0148802e08000d303564c800e027800003c034bc800400800b93007ab880ce0804df90002d4802205ac1802ea080de830022cc835a05e520022808031db0016108036039be4002a05b3100052085efb10000848024080070900711c80680808a4100460c801c08036cd006e64803c0804a0f031fec804e0805bb1000df8801811e5d8005c443f200006036e0c003c03fe4400040801d7d0082ec805a7f21200036d490640002080236b00df708016082234f00039c801e,
  0x80028701fff880060c912c002408393290001ec80380714440016102a08009608022b700fc3c802608008cb004e20801208019b5003f7c80240812fc003a0808e690009c08020080360700148080120801de1003a54808a9ba9380018080024baa6138805a0801db70019ac81965f14c8021208003fd00e164836a0a224000300800aa913566080123a875c000e08101110002e0803c34dea8000663b26c002a1e52e8003a0804cf10008ac804464cc0c000a08bc20d000048802a03ef1c004e116658001808010f1001f38807a865c84007e0484b8001e0801807029cd4803601ee00001c08037df003b58801a277024002e08002230f6f4880500802aeb000aa880460837b8900015c80060800b89003c0084e002a9c000f00805df1005760823a080af9f003c54805608002ef08aec0801e089e9270000ac80b43d9664004e080017f01d9008028c178b00002,
  0x9616b000120808d5f001464808c080c61300148c8016161208003206e6fc0118080713300132c815208000894ccb1082340c39c800060217dc01120637080018080042500eb98803c09c2d00006083fa2b00006c805003c664008808071db0052448036080009510dd78807e08002dd005d848036040e60008a081aa410005f48048081ba0700081c804a14031801680803a310063688054080025f08002950256d100120808209009c2c800c08044a1008e4c808e080007f08a1c8805406867000020801ea100ca9480702305d4001a080049d11e2688004032430005a080023303c864811a080d2a7000f18801a0800577c91f948004080dbcd0005c4801a67752800340800107013350803c08279f1000498802a0ff42c005408003cb0dae1482905633cc018a080013301741882840800bcb03862080d0080015101fe00801e08010a5002274800c24d9a4000c0212f40074080b6e300094c8052,
  0x9269c002401d11c00cc08002f50059848066080263b03dfd882344037f002a008002cf3700f082581c98a0004008003f50071a0804201b9cc002c05e3ac001003b31c0012081012f001d40803c44cbc8004a080c8b7000274804608060d900c94880021bbf6c000a02adb0001e1e32ac00242ee6cc003c081b13300210c800208013df0da9b080100800c5f0037b0803c0511c8002a080006b074e1480123f6900008c1451a800040800b1b09d86080481f7910001a08001f70970cc80523a4178000c096720016408000f10594e88270024a78030628ff9c0006a6cba000220806443002034800c080014b3225e4809808028d9000b1480462eb678005a0800e7501dae4802a14598000080cb3b0006a087debb0000cc805411b9ec00300d0f5c003c08018d71388dc80360ad5500018960d800018,
  0xcf63c006e0801297001df881d204f98c0014080080f00577c8096356ae0001605a8ac01b0080065b1690148006b7fa08005c1e497001907930b003e6028c04000a080914f00075080060828219000504800e080007f080014b51fda9002a0e9f0c003a080067f002ca08020022f60000c0806a4b000ae880665026f40012080c1090001e8800a080083f05dccc80084ee15c0030019b8c0156080147500156881f203b284002a135bf0000a0320dc000cbc2134000c08020270019a4801a225268001c276300001e08004ff3a8a8c802c0800e271cbbcc8028da8c74004405b61c005814415c002a082f597000690806c080591b002a488024417870001808009434cf740807240d844002a0800bb70b20088060080007f04ce788030058998000613ee4c002c0801ead18ed44801008003a900e304806010000134566548020,
  0x8079cd003934804208097b700de2080403955e0005c0802e970832d8802e09d40400960808cad001c20800c723bb800920802e9308840c8052043440007a08013eb05c69c805808001f3038e8c80122a8da8004207b84c0054080648d0126fc8036080026b00b46080200fcce000540800e210102288424730fb000660800bcf1516d4800e0801ec70c4228801c08f06ad0000308026830194002a086b743000170804c080b443002bc8800c0816207000b4080867e1b8c00900809a7f00d02480ba0a0760018a0abeb1700000c8084080295d00119480de4bac9800260824daf0002e4800aabb5f8001e0818d73000ce480685b10cc00300805341001b8c801c0a0f14001208260d500042080063b82540056080004917b76882140804c7300984080c859fef0014a081426300010c80845eefec000ab4f6000018080003b08001c907b5d100500805029000710803408001eb0afa28802a,
  0x8ea1c00140801acf02ddfc8022080349d0048f0804a9b4244003c0803d0300102480165359f8006208001cd00890c807c0939b400e630deb000de022714002408006850e03e4805e080042d2129d08086080121d490bbc807e08074a701748880060a9984030a0800c89773988817c4c92b0001616d49c00da08004ff393f1080360800ab5001aec802a01bbf0002808000b308001d309efa1005a0199a40044c4f3fc001004352400140812077002be480040800c11945cfc801e2f20680006098770500002480140800fa7004cfc801e05e6180084080002919cee080460800e710b39ac8248950bf4000a0800427a053f0802c242918000a08033070110ac803808000e50800833013a3d001c080267b03d4c480604ee30400d85feee400080235fc01385ee754004e0808dd90001d082a006c65000880800a938ec740809008008a5082b60807408113cf004088802a,
  0x8004092ea270805a1f1c9c00e81280340050305ca400300804643000c4480a20334a8002e01d184004a0800a9301526884c2080283100178480280800fd300f30c802a55f830000c03ca3800060808dad003da4805408029f308418c801806cc6c000e081c50d0000f880100800907bb30088050080cef5003698801e2147e40036080065b24869080960299cc000a04185000f6086812f00006c80d4022dbc001c07e7ec0056099cb8000a080b91b0004d480a8080035908004b100435d003808427fd0001248022080c88d004020808c081fa5f001198813608806ef0000248006035a90002c02990800a0083b9d10006a8800c08086ef000ae08008680ad0007e7fa03c00dc080b63900582c82ee080011901ed8080c8080a0bd0073308006679424004606f378009cc39ba000320cbf0c001c0805d31002b2c801802732401161097080046,
  0x80115f002e2880e219f01402a807e4dc004008001d301c1ac80300827c490008648078027354006c080083f00bff480e0081e08900013481480847d23000324810e08003ad02088080142884b800102dd9c80014d2391000340a75f8005a080260f00369c805c0806f65002d7c80280f51e400444901240096080332b078de880040800829002a908038080d48100104080120800593211f34802e0807edf00264080080810f330001f0800c17de980136080ef6b0004d480265a8ba000481ed4b004f0081c1cf00027081e023aed0002a0801db3013254801e0805563006ea08036b9424c00261c4438004e0800e6b4992ec80460bcac0000c28dc58003801e128003c08082810002c0802a0813ed300010480340f048c003053988c017402bbfc003821cf94006001d8ac001e8609300028080c0bb000300802cb6c9d8000c,
  0x1b678c0050084ab0d000154802283490000a80800acf30297080d4db2fc8016e08005819888ac829e080031d06f270807a1470740024080ef2700031c80840800d85002a94800a31f038002a0b36ac000608689b70001088048080043f8c1b5880140c0f8000302819e000280860c230000308018080024b6908a08044079ce8004808007cd010e68800a04641c003c0780fc003e0804133002380803a0800cb903fb7c80021331d8002808019a90014588026080d0ff0057dc811e08d02b500003082c622604c00360805803000d7883300847389000038803408028610816f08014080024b0098f8803a080152b002e14800c0800335080048b007b8500188bbb4c005a32b5780026080010128295c801eda3cb0001e080767300e8ac80a008000c79a0f4480240808c39001f14800c08002d7080062b004e85000c4dc99400b40800209a62b94809802956c0078080008908002bd02b8bd00600800419012fac8036,
  0x8011d101093c806609c68804fc4abf8000389a3f1000286bf7c0001e08004eb50fcf48008081c83d000b4480064211c800280800dfd0d8fd880380800e35047be881b4100003bc795c0c10e34ed740002080f74f0001608006080c23f0022dc8064080031d231d8c8018444dbc001208298c30004388084080141b02f3d08024b4a0f8002008074dd01a8d8801209a4ec00100810b7d000f5480181789bc000c02cf4c00141422ec001ca28c6400e00800eb7003a24802408006490b75bc84b62fa518008a0802b55000ff4800608a9d330000b8800a08061c900081c80860250e800520801c3d00d3bc80d2080b8f700018080381dd530010805e400003608000e3080079d01118d000a1d478000069545dc004208001eb16ac108048080013900eee080300802b4f02b2008044080204d121af88046ac581c000608003050082e0807208000df08001b7029e450006080017f36d0b08006,
  0x819f6d0000e480120802519001ed88044080f8cb004ba08076044b2c004808034130006cc800e05082800760956d45000024803806e8f4011e16e5d0001814a180000cc5a0a8005a08003a10a28dc800208035dd00323080241e0248000a19f40400d417410c001c081618300018c802c080031d03b7ac801e08106750045a080a60803c7100a31480b673df98003008015c514c768804c0801b4700a77080f008343bd0001508014080055701e54883a00801bbf0132a8801e342dd400140e3c5c003a080013d05bb3080686c9c40003c10392800400800c9d3ae8e880421ed6a40314080222b03daec80fc08059890004dc802e080004708003fb07096900200800a8b0053388046096830b00000c800808febfd000014801c0800c73024684800c0800223008034801208001eb008a78803e08001bb01a98c8012082f357000218802208a8f6700009c8026080002922689880ee08ba49f00002480380801241011f24809c,
  0x80008b0800101054d51002402dee8001e9947f4017052ec9400e2080076111ca78807e08011270064ec803201caf800046434a0000202f4a4001203d768006a8003340012080013d08001a3022c810012084342100003c804e764ac001ec0451c8010e0800bfb00bf0480fe0800ffb00b650805e02e0ec00421b0e700014125558005e0800b1b04931481a6080035f03f7a080400801a03032ca080680b87f0001e0805a0d0006348006476c4800ee08099910023f4802008009f50177ec8054088725900001c80041bd224000c99b1e4004e01d6b8005c0816f390002f0806c08008ef44d958802a080082905c9b480360800295012bc8804608006fd981b64800608df60001803e190001801f200001208250b50001a4804a02fd8802b008334df000828801a08af04031c0866235000204804a77c788002405f36000040802e0d0011288006,
  0x2fec10012408045e300e7a880366b30f400067cfd100008080137b033380804c02a7f80096080004312fa8c801403e6a40100111dbc04e8110e04000c08015410023e4800608035a1015260808e080098f4277dc80787df6f4000e14e388001208047bf001bf4804204243000280800b29003a80803604512c00660800aed0d7568809e08006f7061a74802e0800fa7035e50803e09b30c0012086841f000170800a0da10c001408023e3000c74801602d61800f23486ec003a08001af03a89080440800f2901f16880340800c89003a2080085bdcf0005e080017b00f804800606d72800fc080049328acd08008036b80002e19b5dc001841bd940024b71f2c0164080f781000104826a0824a2d00097080169dec8400c00800fd9001074801208001250800137068c4100b408002d70752888008026af8003c0827b590000b081440800b573d56e8804c,
  0x8008e92357e880980c9c580022084bed500006c802c0802ff902147c80840807a59003e148090051d1c0028b25d5c009805376400400b6a0c001e02722801ca088b8bf0000ac812a0800577c8c4908090154170016e080a0c900102c804e261a68000c080015b7f224080081984f0002a08058ff0007e4809001d39c001e0816105000d00813e0800c890113bc800a0803199012db0801e2d69fc0008053ee400960802c5703b1c88052080011516361482180803c5b00b77c8342080891100416080120800a1f0d57dc809408009f50173ac8002080cb53000cd0809a0800337154e0c8054080a6cd00066c802c084254006408068110073ec800208003a104373080068e9964004608017090084a880540b2cb0003c102ee8001a09e7b13000014808e0800fd100256880060800dd5001b8480420d6668001e082be070000848030080592100507c80240412a40038080fc59004294808a,
  0x45ea28015a0800727007c74805c0e65240016085c50f00003081aa16b35400a40801bef0ab634805e0d2c4802d21d545c000a080026900d020803208a81fd00008c8004b3cdcc00540934d9d00000c800ed0a690004c0803a51061068805a088c4cb0001148002029ae0005e080007103f4ec8038080012525538c807208003a9005e308012023f540046080029315282081e00801c4500c960805608002570064fc8060080224b00074c80060802359000988800c08009350098b0802a57beac01f801f4d400ba669808006a03c1a4004808863b90000548030300000540babcc33e15353800900802b33025798800447aa50000201f50400189f25b4001008109c9004e0c803e0c8ce0006a06d914002a080756b0007f8802a0819c1300045c800208005651941e0807c729a0800c0080e0b700034880e60ec93c001c08eb117000024801a1844900094,
  0x2e71180008023d9800120963a6300002c80240805fe700058481720850629000228801e080033b044e1480540802fb302984480e6080b609000b4882ac08008bd0f4a00800a080064d00315c801a5ac0380006080038b01eb74800409ba9c021e085dd57000028801687e4e40062035bd8001e14530c000c2b07e40016037ba800180812289000498803e08002c5008df48022080044f0035b881440800257025680802c07b5680046080e22b003654806601c05002c0080146b21e470814201e5dc00a4a0819400120cb56000163afcec0050080dcf90001dc803a01e720000808004456b1250807608001cf055aac8050410be4007c082bfc0012080dcc70016f8806c13b4500048601800005c086c82f000098802808ee321000018804e04239c00c89381a400164f0e6000240800233020f88800206d18c0058080cc59001e0c80ce,
  0x8009ad083110811e08004c1c74bec823a08002a103804081ec113e98008c053510004219cd54005408e1be3000034806608001250a94c8800660e17c00040821d3300033c803c0802051000c24809008394ed000234803608d24000600800089080017b09ed0100200800059080014b0b98c100a8083dd3b0004f0802246f6440002080906d000c9881f20800a85005c748006061df80016160ecc002608002f54c62408024086162700005880180801a89001cd880661b60ac0144710c4400e40800f0b0055cc81f21b5698000a08080ab0033548012361a7000060bbfa40026080006b0392f880520847bab00006c800608005b36b63b88018099d43100001880c601e2040066080944b00fa8080f812401000a00802f81004410820408001f700cbb8801e080319f00048c804a0cad38002e0800e2f12605480140807eb90062ec8016084ca7b00034880aa08165c70009c480cc2e565c000608001eb0f23f08034,
  0xa057c8006805b4380096080050308005ad003e5d001008342350005ac80260587c00064080011b08001b701d65900020b2754005e0800905002fe8807e080138b022794801e20b50000366b427c002008293210001cc800a080001d080006b0da34100481ba7d0006e06041c008408063170005d48022080fe9f000828802c0800265031310808e07e5dc007e08000e30235c8802a08025cd017d0c832a0800515005d308062080334700143c80e40800eb7006f1c801608008db003c7881d4019a1000a42cebe8001e08004070109c4801e02a410008a3e051c003a081202b000d6880180d91880006089abbf000024802003b8e4005a080493701d2b8808a037a6c004889d1f4001c7c7db4000c08083a700468c8044dbd0840052080135d0025f88086082ada3000b3c80300803dab02828c807608006075366a08008084f193000250801e44e144001008045f500098480f8080b893000b14802a,
  0x80030508005cf00d59100240277c8003c2bc29000260800d870026bc800c080570b0009a48010080127301a7848020a65f140010ac9ddc0032741ed800168f30040096532050004e01bbdc002a08008e9016da08014124cd8005808024cd05bf388182081634300016c81500800d3d2083fc80220802e070019e0815c9f42a8004e08009f50017ac808c555514034001c11c002433f2f4004a0800f5b276c288016080003b1f860c800ea8d39000340823b25000528805c080024108004cf00bd71000c042ef80072100001193b3ec8022080023b023a9080420972b4003cbbf4c400140827bb300019c80d8076abc01bc080cd9f0006ac819c0816123000744800c38d57c009604e378001208056e700029480020801387099dc08034080050900e2c880268bf51c00240638b4000c0c317c01020adfd8002e0801c191ea674809c08004a30067d48036,
  0x8006d300b5e08050767b4000e4262318007c08000bf18f000834a0276f40012082f96500036880a00803ec5002718800608008db00f6b48006186930001eaf728c0030080130d1809e480bc0800335091ec48120844f840096080050b35be108192317b6c001e08004fd04ec5080405955f000b008011f50d2af080288e3320003c08174c50008e880782867e800900847c71000498801808eea8000e431c440010944d6c002405492401161c6508015c10000470e4d4081a25c0a5400200807e4300067c800a08017950323e8800e01a95c007202f338001061bc18003606b874003c2a1c74003608008e1001fc880420800d4f040f2c803605b2a8019808000c10edaf881ca0801ab104796c80180803fcd00df6c804e1466a8008405f510035a08005d1870eec803008093a700065c8072073088005a03d6cc006a,
  0x8000e95edf58819e4269b4007e080093502eef083b0080048b1687f0801e3552d4003a08106bd0002a0802603dcac005a12836000040800fa7007218804e0800101080065b01c3d5003c176db4008a080149909e070802a9459fc00500860e89000274803a077f88006808761a7000068805407fbd00078394ba0002a08007c30134fc80222bfb18006e080f2bf0046e481360800acf001c8081820802af1002b34800c2bcf04001e080007f0360b8801005cda801380bbc38035408000d3016d108002080067f255214804ea16510001c0801a110e440880188fdd08003c3b9f10000e080020b013924809a0802669012360803e4b2bdc00ee080c59f002a4881b80800ffb241e88801209684d500001480400819ee5000114800e0807c6700fba8801e45b6e400ba13d31800040800329064f20802a080349d00102c802609cec0001601d2a4004a080006d096b808010,
  0x66c88005a091458900001480340c11040008081563d0033f4801288c4680072d1c65400462f3aa800500800445004e588190080a3db000c48801214bb6c00c8080007f08002092816e5007007680c0080c2a7f4000a0803ad5052e908036080078b4cd61c809608005cf1a6e08803c0253e0003c04e288003808013bb03dfb88016080064944ed34806008016ed015024803207d8280018080b7a9006bd88076037c4400840db2dc00f0080908500039c85d0020e2c00620803d430004008070080050b945660804e0800a2100d17c804a04a9b0006a01cd94007408000c515b5048010d7d4bc002665a508000c080087103ff7080721358fc002408000df015374c012080512501f4608022bfed94000c535f8c0122080015b04e640818c0800a7f8a108880de08023530025b4809c086404000408023a7069894804e080002908000c1242251005a269364005a,
  0x1beff40008086ba9b0001e4802e080868700111080720b6ab400020804e3700ec6880283c3318008a080040f58dd3c801a0800337006b50800408001a3025ae880a2db02f400d2080007f08000e505eec103ecaedb68004c080026b08002cf00a051000c99fc18003204e184005a0800dd30705e0821a08845b300003c815e08001070b6ad0800c034ad8000c08009a33e4e80801c0801867003d3880240fbd00001a0aa4d400540815db70009ac801e0b7418004c08053ab001fb080123c02c4004204f9080014b0be80004603ef7c003e07a788003432a6f0001a480fac00c408005e700965481e63c6888003c1f86f0002c08009591e6028800a08016250020ac8032cd2ec00054025d98048c0c8a80001c080006d028578801e03bc7c003c0800025100004309caa5000283cb30006a0fea540048081da8f00021c80867515a00024,
  0x80045d006510802c5b8bd8001003a15800620217c4002a081f34b000080807e084f49b0002e4801c080013d19452c802a03c4380030080042500cb5880741270300004019d5800b40eae4002ae0d900c002804c3a400180a3e9c005c0800a9f216fc4801e0497f000120800869036b44800a3919c8000c08005fb0800709003661008c0801ae30076e8800a080a153003cb4803e0800ed102462880060803161008a7c802a366898000c052600001e080715d00136c803c866534002a080010f01b8a880dc0933c0013a0bc2d0b0000048106080003d03ffc08054080009508006a10262f9006808033cb0011688066056f54003408003fd20b4f480b60ad5adf0000088388080083f001ed88050054fb80066080010102fbfc80120802da9009bd8802a52383400181870940076080052f178d5880120312540020364a9c00600842ceb000124806008004450057f4804c,
  0x5a3b4c00025ec7300046083a5e9000114800608007d3029898800e02a194001e0479c0000ad581fc004e080013319dbb0802a0fdac4000205247801260804ec102336c80600c013c0010080637700ffb4801e0926d0003630e40c000880ef64001c0c0b340026081ada30000b0802e081d8e700036c80ae01c2a8001e0800c110261548006080963b00813080bc08126530000f88214080034708004810084f100fe02ce7c03700601a4002a080003b08000950564010002082079500016c804c07a16c003c0800823026e148066542220006c0800463017b68808c089f9350000b0802429d77800540800b5d00a840803408000ef491f88806270636c00100425ac00080800aa90fe534800a080067f44d750801408011d1037fd88082086e8cd000024802013361c0096037d180078034b28006c4bb8f001a2021b4c027650fdc00018,
  0x8000490800355080d51003a54cedc00ae081c0030000c08102081a17d0001ec8008408904000408003df23a714806c080078b0042b480200d66f40060080799300094c804811bcc4001008006bb288054801a0820d2b0008c8801c195e70002606449c00166efd7800ce5b562c001e1bf460023e0800f67001e0c83440808003000bec8114c66ff400101eddf4001208457000420df71c001208043cf01591880a817b7b8006e0827b830003d4800c0804577000db4804e080042521806880183082b8001c0804735041b80809e08003e5152bc48082080280d0099c080200800c3101d500801207d88400160801d35001e90802a02262c00ba08003a1aa6748804e0c87b4000e083530003a080013d445f5c80f2080147509192881981ad21803a26835e4007208004c1080050b00718100289b40f0004ea9a0dc000201e4300024080215900a2f8800a,
  0x155fe0008e9494dc001208014d51341608030423480000c3006d800180800e9b0039488014080448f0006d080040803925004878805c2de510001e08001b104bd348052080455302a93080a808027ef000d20800c2b2d680074302360003608002dd04f15c84b00b52f4020a08003590365c0812c06af88000a08006170201cc80961750080030080017500eb388008080069d002d288046080001d080011b20565d0012080010f0281e880182eebe800060a6740900000c80180812dc000208001b7966cc8801c0800dab001920801260c8f400143e2eac0016287538004208021fb002f34800e0800577003d888010333d38007208003d10052148030080063d33faa48014080016103064c80540c6076500000480280800293a33b24803c4b06e4005a02e54800080805e45008468806c08047fb004e70812a08012b904dd5481640816fc70000ac804c0803127045e34807808309790000b4803e,
  0x497cc00160804ea1002e68807833b058005403f720000808e0a9b00001080128c2e2c000c30b8cc015a080357700a860803808087470003d08018080266500574080282a01b0000c08000c776b0d880180803f0b037e48804e0800cc7002a3c800808020630286f480460801a7b0013b0801e092493f00003c802a63e46000200800a3d181120801c080038f1f2708805a0217bc001e1d3748015e08ed2c010201d8a8008208000711110848018080a72d00669c8062080aee30004408042bb2fd4006ac0d728001808001cf15fd68c04a0800241010474803428ccbc0030080fd1900108c800208000e908001c1213bd900760802c9f04c674804208001f300f3a8811c08000f1080045d00f891017a081e2bd00062c8264038a14002e08003df00e9b8800608000b32548bc8024081272500111c803608001b101efa8800e17b6c4001801ca2c00c409f1ec006608002bd080037300df9900180802fc3001c388074,
  0x13b774003206a55800280800a67043f9880420624cc002a0ae06000260804d3300145c815a0800c77009660804a085934002a0803c850034588004080493d00a830806c0c2fe8002a545c64001a08003a10066d0801e0898b40052084a50009c0804a8f025c0880020804d050224d4807802a314001e2d5a2800960800f6743d9ec823a0809f530009388342a1ca04018c082c6710000648030d2d754005a081181f0000f8801013228800620800871001a748076081ce97000168804e142af4001e9614700060080cf3b000270801803ae60003e503c8c003c08002592e6abc80220800c11081318801e08001bb08001c109d98d001e8747d000240800617cf31688062455ffc002e080b3030085c88018080bf4d002568804205d33c000608016d90063d88054bc27a000180803d75000750802a084b4c700029480cc083e5070001bc819a080266f005dd083f6,
  0x92b9ad00001c80600eb4ec00542252b4000404a694002008002dd08cadc8016080065500280880b674de5400d60800d0f0e59e080d208053fb02cc3480de6b9b80010e1e6fcc000808001a504f5bc801808051df0003ec800a551d30006208005f300b20c8066080f5db00068082ee080060703661c81503aafb4002a0aefb0001625ffa4002412ae9c0086080055d005710808e0808f83002784801208000970fc1b0807404f5c800840801a870541008058023490020c205ca8003a080188f216f248014080dd5300010480ca02ab58000c080276d00129080300800c5f07437080020a6e4c00360804787000560808808ead3700003080ba080047f2afabc81da08169490001f882480802e3302ef78806627559c0082073b1800680850e4500014880180801421006d78805a4ae75c00220801871121890804203f6e40020080014b10cdcc80360894211000020803a,
  0xa4fe14002a08001f7080028701300900443589700046080011506a434801a61d830000c15c4580076071c7c001a0321080058667728001208084130008ac80325989400078080fdeb0009b0805209b7a7d00000c81022dd188016892d3a801748c6790016a1caa1c0024dc12ac004008003fb0070d4803208000fb080010d3d7171004688920c003080b2fc01f20800071080013d049021002008bbe000480fd9f000ea0800a3d00c69480360199f0001ec3ecec005808003a10062ac8026033c38001e398084007e048520001c2df228000808008bf424118801208008dd002e8480040801583020acc8066080095500f7e080d2d43cdc025e0802ccb0a0c8080c60415a4007a036100001e08c147d00008c800c07be74002a0823641000068809a08574c008601dbd8002a084d3290000a480580801931001bcc8020,
  0x8b260802b608048f7001e6c80240ea27c00904bd16400423194d001860812f01001644802c1f6d5400041df6340002129440006608034bb032e54802406256400c00853ef900017c801c7d5ca4000e08082cf000518802a0801e950095b4803625715801740800abd0212f084180800b15a4190080069c68f400120bdff000121340ac00080876ec00ca71f688003208039ef0004c4802a56a7d00042080029350f0548006080172306314080040800c5b005568801e080003508f16c801e08000c701c8c080d42908d8000408002770090908026080015100ac54803c080122b001a84806c0ed904000a080003d08000973002a101940800ad90024e881900809ca3000b5884a60807ba100713c803a100d5800320817d7300013480340800af17ac1fc802c07b2fc002a12b5600064221b6800120632ac001a058cc000240801727004c188016,
  0x5c42c001202c2580010080f2930005b8803c331d4000120b3f1c006c35e044000e08005d1631238807608013c300e0dc801e13278000c8080227f0813708048090a51900002082a451fd3800ae3e3b8c000e0801d75001d20804008003f10238e080380804c9903fb3080220803e2f026454811623b7c0000a0801b4702c22c803219d728001c0499b000781019a00032080107320abe4804c08001df080021d014bed000e032588000c08140db0018b0820808119a70014a0825a080020b00fca481c80800e170077a4803408001c900b3c480320221f00016492954001a022b1000280800fb32150a0803c080189d03f1088038080015b4e5608801c6f7f800026080001f4050c4800a04bd20003e598a8c001054ffe400a208006b90065408230080b1f5003f20800407c758001a01c8a40028082fa5b0007bc804401df44009a0801a210010f88008,
  0x80011b00fd588004085a1af000060804208174ef0001748054920a6c000608f98e300001880600800469005448802c9bc0b000d80806ffd004ae0801e0800745007d848022080015b076ce08084098508001401fc7000d27683c400f0080082100ddcc846808012fd02c65c81b0a3ed640004106854004a080abf50066e08150080020913c4808040080017501470080060800b2903126c80420801cf902be30800e0800e9b006a6c800460860400062fe14000240808bd9000258800c0fe3a000120802c2f00c95480200a50c4001c34013400d40801ab100090484b60801b83000850807008007c919a910805408001af00925880420805fe70068c4802a0f0b100078082421d000ea0802408006ad003d988002080076da37884802a08001510dd44080701cd820009e04d27c002803cd2c003c080262908517c807a08006f700e7f880360806295002434808446535c0028580b240014,
  0x805aa300e710802a168e24005a080591b00b15880540801655033c4087ae08096a7004c2c802a0814495000390803005d930001808000c708006d301b1810006083874001e08087dd0072d88026080467f04c924800a02ed58005a6fc9fc0038080f94f0027ac804e080259f000da8801c080290505bfe080260844707000044800c0806871009664805a34c858001868bb28000a36fe64004a081853b000fd080100800bb700ebb080380800841038c20803608141d90000ec80d6080b33f00a5188024080028124ab00808c263488001c08002a5015930806c080004f16e5b8807a080013d00d48c8006019e0803b808003590054d8826602bf4c0010080c93d000fb480f00800727267bf4806684eaf00008080d939000140800cc68a2800240800095128aa0800a0808ecf00246c800210fe2800c00801459014b88807e9359740006080091d00ecc0801c2a7878003e08003fb04166c801c2eb30c0056,
  0x800a7b0028d0823a08000e908001a512c4f5009a021eb80002031894001c4321bc0054081890d0001448008035174001e027cb8001608859db0000e4800c44001c006c080015d08f49c80300800a39003f848032080187f024fb8808a5c55f4000c01ac5c001c080421f00104480061378f8004e0801bd9070d34805a08018c10206588042215874006e0800239011c08800622c76c0096080f65300110080823ad2ec0074088d9c005208121e1002af0802a891f3c00240896d910000b4803004b3cc002aaaa96001020803cc700225c822a08004a901f55880dc08000fb080012501029101985bffe001e0cce16001166d04cc001e2fb5c8000a0803b4500051c8042080040f4901a0803808030a302f7b08004080070901ad48801808002c500e598801e0800d3d0095f48074b3cb640036079f280016082c3dd0000b48012260f58000ea0e17c0006,
  0x8055a90104a080da080160f0285348006080125f0011e080060800cbb0027c4801209697c3000010803c0d2148000a080aa4d003b94801a080127305b3f080040802875027378800e63ac9400a80809e5300017c80309cc5ec002e0800dbd078c0080ae081627d000894805c08016c3078d34800a2d70f800303c2a78001e081150700057c8114046674001408009e33bb6e48030051e0c0078539bcc0024466f3c00421000017292270802408127a90023c8801808951650000388010080f865000e88828e0801aa700509483c6080007f3f1470802c080486d006f58805e0a53ff700000c804a080095f046498800c0ee190003c761be80024772810005808001a3018c608018081b90d00057080e407375800020859ca50000ec80123bac40006c082688009a02a2040032546d9000d808032f300bf2081d20b4eac00b008002813b764480640800b1120abac80980803d9d04a734820a,
  0x5c9f4046a0800257012b38800408039cd01b6f0804e6dddcc0044080010f01c3f4801809fc5c002e4b492000440801a930017d8802a10f25c0004080247905bca48006420450002a08046d3007adc805c0b66bc00281e296400180803dcf005874800c0802543011364808408006b902d14480260805f11024a1880160a830c000807d44c001c0881133000054800c0800fd9095754808408008330033b4800c11c5140026080de3d00010080a0080062f002ac08026080063d0e2a54806c37cbbc00106c4f2c005a0873943000048801a9fd2ec000c08000ad039c1c801c0803d91006aa4808a0801d53006e70800c2794080026162d3c001806f9ec07ba080079d016d288044034f60003604247c000a0800ed1021720800c039e88004a4c5f8c001089ccac00380801d63002d1480160805db90115c8802002bdf8002e08000c70d6efc801e,
  0x800e0905e818801808225eb000558803608008db001fec8042080021d00e8c8801a080085f01a23c805a09d99f9000010800481f34800020801cb500b41480580b856c00600802db3015f8481081824fc00480800cb300aa6480c0080015b1f4004800227eb30003c08003ad01efb880423bd29c00044797b40044849a94007e0806f9d000ae88028038e0800985241f800340800397038fa0809c0800a39015678801a270b2c014a030fa0030a89b4ac03b60b84e0002e0834f4f00005480020800445b372c080040800d8b0051d88006080015109ecdc803c031d940018d6050c005a08005d10150f0802408000670fc55880200415b8004210a744000c0800191056be4801828b904004272e7c8002808002a1014b68800206a6c400100c6aec005c07ae5400d008011fb004a648002b4de580094080204d01d58080c808087a90069b08142,
  0x80004908000610b877100200800eed0027b0802208004c1563d84827e080016f44cd1080fc0838d3100054881c61ca3dc000608039fb001c8080440800455053f38804608053ef000a5c8008080017f27856c803c08128dd00094c803c4e8cd4001c40434c00560800f31012388804c0801723003570801e080298700083480300804e9b00305480785950140056084c3130003c8814465deb00204082094700119881ae044f9400080347fc00464e8af00066a25fac004208098090010e0815e0806b0f0085ac81260800fd3006f988042080179f001504803a08000e9034b6080063fefc400180a7313100000c80366afcc800309130980018080bfad0025c880181d6b38004808024170132188044082373d00026080180804ad5029c50805802f580007a0cf4ac03c01b3a3400e4355f34003423478c0120080222500747c8050080a4930001f4800408024f700285c8012080ca55000750800c,
  0x39eb8005408009352e1190801a67654c002a08000ef080017b015b99000ad6adcc00380c325090000048114080008b03dc6480360800b8d0572908018163e8000fa080ca25004e24800203578800540801dd7044f6080600806ee300176080241453e800160800dff347fac803c5b45bc0006080e58b0014e8800608002f504ea2c8012d21cc800a80801e0b0127c880660800dbd07b75c80060801cb7017eb0803c0833a3300010880ce04930c0178162aec03320815f7f001dc880340339000066080013906c45c8012080004f25cdd0805c08032c9006e3880c0108208000a080130d06ff0c80060801bbf05d5e88012ac158c000c08024410b2584807a08006a17c101880424555040046020cb800b0b12bb8003a0b1d7400d288bc0000201a4d4000720800e0904b97c81a80800257077cdc800801b6d40012080753b00081880425a0544000408001a5034af4801e,
  0x80130d2f78a8803a080018d080028101adcd00a207bfc0003c080025792281880120801d210d0bb480021767e00040080b1b9001ce0801e07467c003216ac80000a01a274004e08001851ff230803e6af15c00d60801a17101b0880180801a7b0052c8803c080a729006300808448961805e208188950000b4807a268dc0005805d750003208148a30001f4800c0800dd3002ca4802e1852c800b0258ba800100470b8005c0a74800012080815f001784802217c2380006071034003e080294700dc3081143290f8001e08003a1033fd480040475ec000808003b908acdc803a080314b08b6e080486efeb0005c080240b0008c8808e026d24005a025908006e0800107015514801e03cc10004c0806949005b68806802b98805100800049064898819e073c3c00043895ec00ea0431d00012080580d00f3fc803c05256c001e,
  0x4b65f000480832c83000280802208001b105edf4800608004192908b080260800e57000f74803c080235903242c80780ba649b000004808408008a5001c84801c3fd62c017cdbbc8403c40808cad0004bc80060807033003450800208273e300024480ae7cc210004203bdbc007808005d5006cd4803c27b6cc0040041ff40072080006539c000800203983c001e02bac0000a08004a903e3dc80ae0dd7f00012173904002608004816e186080180afd50003a08002e7319d1c8026080006d0c7330806c08c47dd000068805e080a59700249c80080800a630079f48018080062b6f4d148030080142f0c41fc801e08000f127778086ea96e6a4001c450aec003c0800dc90032dc802a02de580014080224b05638080603b974000845d41980012abc18400ac06930c002a1a35680024080006b0d1fa0800208008bf2f7a4c803609d4b93000010809a0312e40002,
  0x80083f002b88801004c818010a080051122d974850a0808eff00fb608240080dc51001720804e3eefb4000c7757a4002a0800e1700221880161114140062a629b8005a07834c00300cb764003a080003d080e20801808007cd001f50800c08003350140e880300491580012080edd7002094801e08058970032288014080064700505080a008006dfc90bd08020080034710be3080282caa2000080838aeb00005080280804fa9025f80801e0c590400200802d610088b4803408013ed003d8c801208012530088988084080b6ed0070b0807204737c0096080465d034fe081ec020e68020a080122300183c80b40e54f402b80b3034000608e07df000030804e082bec50000fc802608005bf02cdf8804008ce16b000018800e08017f300121c800c1d522c003c08003377be8b48012080210d0555b8804009e148000254e6cc0078081e42500040c80820326a0006208083b10003048006,
  0x803833009de080de220b84023a082802b0005d08162081a26f00042c805c080370700628480120f47b0000a0804735036a448032c76a98001e0841dd300005c800c04fe5c00700c0564000808023f3000ba480122c1dd000280800049080023343b4e1000c081b0050005288008545ff8001805a26800d256204c001e08016f900d738802408020330132a080060919827000034805402ddb4010608000611ba26083ec1054a80006080021d08002cf0091b5001e0800f7f07418080be49bc5400fe08003050293188058080672700bb68802408016f70010b0800208020c500808480de0802519002db080100eb8300006082d4c7000684804a0c7670000a032cac003208016a900c74880a0055c6800840800425014910802c08000df08003a901c50900060803fe90012ac80120801d7d0dc1f8800a080043f0c6d8c802008011c3001a548016080229100c8e88006092514001497c15c0004a317b40032,
  0x8d8b3c000c0b7b44013c080316d002ab4801a080010103c2b0800a0804b43000714801a080f93b001f18801c0804dd7006c3080200819dab000230802a08001e700923c801c0591b40018080072703ad1c800e0805f57004618800a16d1fc0042032760003c800148030c075f9002e40b66c801aa57bfd40058020cf4001806ebd400788df81c001a3cc7300072080102100dc9c80524070e800088544c8001c081f3250001e0803003a8000086146d2c000c08d4821000074801c01fc8c0038082b8dd0005ec80ea08003d1003aa080640800f310089e8809e0805f3b00aa3c803404a8a4002008001750a1b34806c17803400780800a210a48dc8012d43348003cd7d890000ad6af4c004403871400100812faf0008dc8044080061700c05c81ba0809fc700b8088114097d10002003a810000a080160f02b17c801e,
  0x800bcf003c1480820808a49007bc0806c0800d130016388020080b501002288803c0802443000910800c118628002889038800740807a59008aa080dc01ce48003610a8a403800800b7b002584802a0467a8003a14201400b03388dc0076706068005c080047f007010801008000bf2d4a108014c1e968000a075d140002080164f00e9f0806408007c32bb918806c0447f0006202979400900800599004f34804e54ec50004808040f9003560806608008f900df9481cc080acf90071f480a4041f44002203ae900008080006b0800071034b21001c1d0b98010e080146f027ad4806008015050247bc80ae08000b5031170836802a9e0002a038e840016603d20001a080089b00e1148016080181d00c9c0801e0802813000fe48030080003b0ead44800805d154009008a21a50000bc801e07da08002a8e4104000a1757d000262171e40198,
  0x270398004c0800101333ea080360801ebb0eef748054c37fa4002a01bd38003c08008bf036780804408041b703de6880060800fa7002ca4801608002230b5a40803c08000890628688036037cd4001e08324370004208044935e480010d899180042080094f070d7c80360bf4d80002183ea4001608196370002e880fc0800419015f6081200807a23002220810a10768c001069ff24001e01e510001e08a954003c26a42c007e01f680002601ef740066082e6e50002f8811801df88039c08024fb035a00801e02715c0056032ed8003c0800283080078b0074e1001c0800fad003828801a0dd834000a088b60001e08700c004a2d9e50000c08008dd015928800c06eda0004808006fb06e8f0802411145800120267ac00540811b21002f24801e081bf79000ac0802408001bb080044900b13900462f5d1c00b00802e3900c2b48024,
  0x80087100284080063957bc00a638a10800620805e310164bc804208005d1036320801208009f70aff848034080013305f2d4803c08005110047ac803608028d502db70807a0802ce105db9c808a081ea97000088801817f67800940654f0027612591c037e1b5028001208000b5015e4c8032080b27b002fe0804c14e008002007ae18002a1e24ec00780a7adc00300eb58c005401c13c0006080dcb700037080040800097142a2880fe08006ad0d296480100ff684003808008c3005884800408c8e1300006c8038080005308002951b178d00040f2c040018036e1c00200888c7300008c803608112b10018408010080033b27a1a0802c08082f9004f5880d290db8c006a027510006c0805a950003d8801a080738100c484804e046288004e080431f0047cc80ea080fc73002cc8826a0f2a6401aa028810024461d928004a0ece04004608930cd0000188038,
  0x4e00b4003e0802659052df080ac01c39800129e819400d40841240064080b91500015c805608015d700810881300801025354c78821208006230846448294080075766bc2c8028080babf00338480260c9770000a08abcdf00003c800c081267f003ce4803065d27c002016a614002a07093000582468400026082683300008c80123f69d000160822bf70000b480d20800e9501c98080de7e81cc0002088eb1900004080360f97fc0006438d280028080a913007ab880060800fd33b41ec80a408005ab006fd481860805d79020398802852b168001208a7bd500006c807e0800c0b0012d8801e08002ab0187bc81561b0e4003a4094f28006c08085a500f0a0803007eec0000415b118000810c7c80048080017b04176881f6124eb400180800a210276fc808c03d87c000c5f0834000c0d62dc000a0881cd3000060804e080043f08004fd008ebd0062,
  0x8000c51a19f4801629787000122c6b2c00489b3bbc00500801a8701a854804601a910002a08045ad0025d48078a2075c0006080028103192080fe08013df0f50fc80f072d45c055008016f70093cc80c6436e480044080aaef009f10800a080120d3de03c802a08ac8650000a8802001d7880018a58a38005a0bd552d00000480400802f0900f3cc802045880c00306eb72c00100803079000b34803c080253d0013d4802c083032f000124800a0485a0002a080587b0015fc80564fd12000e808000590868b081280fc04001f604bec401ca3fbe400180030ec0003a1c938c002a4b3ee8002008035e700603880640801e2b08b7708062bb891400a6080005932e7a080ce032f2c004208071e10035c080400806e89000840802408016af00f708802c0b46a00004380028002a08091d90051cc801408de8c003c08001a3014564801c,
  0x804d410108748036044d8800e41c5ef001ccb11a2801c4c15df0009608090c50010ac80cc0800b5725a2ac800403c594000608069c50009a88050101c0800280818101001668803c080c95f00111080840800175080063d018589005c031d90002808007bb03dec08008083b5370000508018576e00004208023ef0030d48112080896300028880f8076658006408008cb0b6fa080381ba5b0000a251e2c00180821c47000504807e08042e3002190816e0808a5b000354801a0800ac106c3e0802a08029ab00268c806c080033d019f64c034080023b00a8cc804e080016f1360508008080035b2ae660800c080015b062278800c01c69000cadac70c042208129c7001618817a0812d91001784800c080087106badc8046261c00001228d994000e08a82ad000040802e080bef3000dd4803e0801645005228800608009ad89eb64806a080298700079880080800c83004c288060170ba80022099e82900000c80bc,
  0x8002b3a295908064080071f0c95b8809e07e4ac00fc0b944c010608063d9023448810e0800b933e28cc803e0a3b2df000010801024f090001808002f5022aa0801802fe50000c0802d9d02f058802c0802ff90390408036081846700164c811408006bb1fe874800408967a90000248002080092319456080122078140024080a3b70011fc8042080004f861cd0800c08023b1010858808ab18cbc027a080067f008c7083e4087a527000078807808000432cdeb8801408504bb00005080a208000ef01d9148030081afbf0003ac800c0800a670041bc800c2bae24002208009a3012588803603c66c0020061aec004e082f5a5000070800a0803c1f001bfc801e08000bf5d58808006081267100014480b64d807800ca266964004e041b68003e208844001e0352600012080238f004f24806c08001fd011d1c80100843903000054800e10000b3057c28809a080069d060294810e080075500538880aa0bd48db0000048030,
  0x13dbd4004e080065500a2c080960819e31001a4c814a0800cf1002100805c898168002a080050927592c802e036e28002c080123123ca40803008112f90019a0801285e7fc002a080156502d758801e1837c40036080037308004630112c1003c053a58005aa99c24007660856800429e219400f20804d8301d74084600801127038b80802a08039cd000e34800c4c30bc0068080020b007c648022080abb9000300805a080653900081c801a0702b800041b27f0001a0803df3000dc48036105dd000a8073820003c122488000a05f58c003c050fdc003e02c960002aae877c0334024f3c00440801f99126be480160b9310002408003fb080046900679900a20800eb900dcd48030be260c00080820cd1000134802e0802ed3018198802c08009fd1c3a808088080015b26a810825e019c44000808116b90011d480060802c9300a85880048f72100020,
  0x8074b100602480d20800371006a5080901000869002910812c08023ef002928801e466e9c000c08000bf37a214801e1247e800d21559c4013408075d10002a4813801b0dc0144cc8aa4000647dc2800a80803d430020d881000bc3880036080127d1257fc80022456c8001c4c4ca000b608007dba38ca48150080e01d000a64816808035dd000d348034044ab40032080050302bbc880b202385c001e08010514125a8804e080b1bf006c3c800608183d900129080320805189001834800a231e8800180649680002020a44000421156c000608030df01b030801e080001d0df5fcc1da0800d2d054300836c0860499000168801824f678001417149000220800dc702bfa4802014efc40016080012500e52080b60806c3100ffbc801208008e94c78d0808408022b7000e6880b40802e3303a7e0805a060fc4001e8aa4f000220802f1109a1c4800208011ef0024688046,
  0x80001d08000bf2e24110042a58fb400d608001a5304680801a0c98bf900000480240861caf00017c800a080266f0a2210801e0800b236918248002948cb000b408005bf18a198801e07f52c002499e41c00362685980006080c92f0001b4800608024f704384080120800be9002744806007f21c002a080a7d70012e8807201a33c00061372e8001c0804133021ba0806808037490010d08064080028719f878809c095b1cd00003080fe11a00402b806ee6400f00800977002d4c8138084a297000104803685dc38002243d1fc009008000a706fc9c80020800fa31c35808046080039700e7e480260d0e68002a08221b10000bc80c408014d5003444800ca5e334003c080be270027b480142d16cc0082c149d00008080259f001900802a6b1d6c001608019ab023880808601d0fc0042025ff0003c026a88001c082c35f0000c08020080612d00ac008046b7120c0090,
  0xaf9b9c003c08000353c870c801208013eb0017e8800c25bc300062094e48d000014800406d37400540bcde4003608009fd01a790803e0801ab9007acc80820800095080068301bf91010e08003cb0107c48026080007108006d90260c9001c080076d00a41080f00809bbd000ff08044080a58500899882d008001370274b8830c08025d901d7b0800a080899b00132c802c081353700349c80524f7100001a0805a95006a7c8022091cdf7000018803234bb8c0010081127f00030c8014080f4df00049c803603bb30000a08001eb0800241049fa50038080fadf003a0c802208003f1004c388024080035b035ca0801e08695270001a4800e16ba88000490a80000502947600022086cfc1000144802a1a908800060805a17000e4c80480a5c3c00740800d3f5aee3c8144080028d22a42c80be162b4000d8080075504d430810808012fd03828082fa4bc6b40150b1aa94002a08001bb080022d0148f9001208002dd00c33c80543f063c000e,
  0x41231800540800115080022d0a1621005a0801993000f74800c0800b6500c23c805a7beb60000a7b4cd40054088dc1f00009c80ce8509b8009a081f5230000848032044270006606fcd4007208014b1021380833408003a900aab8803807f41800820800167144204804408007130043ac802e460740001208064f9000714800c342b7c000e0a11c8011a0802cad0096dc805a08001c900b68080280c83700084d2d518001a034eac00060829b31000068803c0800481033d7080ba081bbf900008c80280800c73005244802a034d5800560800eb700147480fc1ef06403ba0241c00090080078d0057e0804008006bb0658e0802ab54a54001202be48007e021abc00180665ac007a516628001c0d06500026080169f1f3d44806c0800a97397ff4810021b88c0008081d2030004b4805208000a708000df127a59007208000b503f1a4800e01ebf8000a,
  0x2d5e8008c03e15000480802c230319a0801802293000d80801549001100808a09f41c00580806e7500111c80e608009d91447908342663df4013c4ca3c40080080026508003c700bf85000a08180ef00012080323ce75c018608003d7068ad080ac0801aa705f028805013c748001c031a400020019780001287c4b4000a049c3800202d8bd8000408000b30651008018b0eb300006049cd400240974dc00a41da6ac00120772100016082c8c008c0800df3002eac805e053190001808007f7097560886408000671235b88036080001f080033d09b395401a021db8001e08007c92728c4801c5baf1c00020cad00001c34fa88001e08008f900744c800e0743900016080fa0d0001d480120806f650029a0800c082bde7000498800e080107b0031fc803c0a45dc000608002510800565007df9004608025b1012924801e129d20002c,
  0x814e9d00042c80840800eb700146480a28815e0003e080015b45d74480101991dc00020800f5b00ce8080666abe74001c871674006e03ed200066a300e400281742ac008a08013c331dc7080480832dbf00042081a0082f17300046080040803383054d3881040267700274080060704bc78816e0a5317100000c805ca3712c005a0473600076080025f24f36c8032115f70004010cad0004eb893a400b408003f5a10e14800e49105000240804bcb00d3b88012087aa1d0000748048055744001603d6c8001a08013bb061084801886834c00300286cc005e080326f0012788210a49448025865be4800240800281011550805c0802773008b88801227cfdc00480852739000064804e6f89680022080009701d6c48014080094d1321648078398d0400160f2be000f008021a100984080720fb6dc0050082c7a1000c2c809a,
  0x5b8cc00b63deda80088080011b08003c700dbd902dc08043bd000d8080445f2418013027016800e403df500002091da400a6ccd080003c080041b155478800e07e41c001c1da93c00121b3e1000bc2c9a28006608001cf019fb4805e08004070059d080740ca73800228bf32c001208001bb080033d01dac1007a08011c5002564806408006df0405fc80620812b3f0040c0800c03845800360800409072794806608014710229708036722c44001208fce0003c45f248008404c3a001081c8a100034080125f05a6188098081f9010000f88060191498003405703000300905c5b00003082b40baec8019c0cc5d0007a64843c00065e3f30008e0801021316134802629f01800363561a4001c0804297000c24803005247c000e0801af3002a68800a0a139400aa0800db70166608088238e300012,
  0x80047f005688803e0819e1d000e74808e0825499000fc082d8081357f002530813823aca000640215b80014080238f010c1080be0fcb64002003d274001e035b1800be080b8af005afc803c094698300000c80920335e0005808001cf009930802467147800360802d6502cc6481ec0263f4001805cff4001e0618d800140805437008c90805a5fa6bc00401e6474002401b44400ae080016f0db9a8807a08052c9002b34805a0800fd1034b70807c0800095017f2880a4080b11d00085080340805d1700f528807a08003130766e482500801d870119c480e00803f0d00106480340800e576e1b1c805c080396b004ea480100805551003e34831a5f79a0001612cb34000e080655f0040e88054aa0890011408012790308a88004080004708004fd07eb410008080045508008590043d1000c063598001205a9ec002808006d90050648036080b22d0002e88012080016101cb3c804e262de800a2,
  0x81698d000d188004080012508002dd07f6b1001e08085f9007824803c0a55f4300000c807407dfec00040800f53012e04806608000130fb0408054080025904a1d8801808005db1039c8803c081234d000930800c956e38008c0814a47000140803a08000a708001cd0533dd0050081c7cf000a1c8034080002b42f0cc8036c5d288000eab4454001e08151c3000980807e02eef4005a1e623001180805cf90004208240044160001408003e5023078800ca706e000b208000c7080013313e6250068146a74000427ba24002008023b102141c800cc59d5c00c60806695002bc080120ca65400280568d4003c0db5dc000e0801aab0015888012080064d00319c8058094e84000e0800a63007c7880523255e401940804cf300094480ac08000b508001cf07d33500d408070f900ecd4806008007eb644714800a03eda8002c2ef9300010080083314499080969195e400065adfc8001a0c272c0076,
  0x5ecb480038080c8950004d880e808024c503394881342f8640000c0820ad30008088042088ca8300009480460802345044988804a080326f02375c801c08e7c0d00003c803e092b19d000010801008007db1a2dd08050080049d080091d0037910034080006d33baa8809604070400323d43480232080013d026ab4818605fda8006c080017502e3b080084f0cc0004c0800067032ce880140801ce100e30083522a1a7c007e540060002c080007105855880061accb400826376f80018080813b0049c880265cd07c00120800f170012e8809a08064390004a48032080f5170001c080040e4eb8002c0802b3d002f208024401f380022019d7c001a0800cf7004ea08088080001d0a8bd0c026080149f0022b4819008002950d42a483da05da300048080008346c3a0805a788f8400ca085c380056080113900c67480701e989401d002574400180f6b9c00040800ae500ef34803e,
  0x8001bb21c770802e403c7400860a6588002208131530001ec80183aba14004808002f559a23480260800095520c2880dc0800b23002d6080062840340020080050994a3a4804008000e90d7844804a0836b210002c08190050220000240054c00042e0ca4001a02936000042b46580006203064002a035f2800740800233009b9080542072d8003c0800b9b00175080fc0874a970000e8859201fd4c0008021d1c00a0087145b000144802a1f8c90004805af6000081400f0000a08001c1080020903a05d002606839000cc080003b08000d3269849001008004939202c8800c08005950090608002080e29d00050c806a092d363000018801802a1680006080026b0fa9148020080017f009fec8082717e88001808004a901333880262269840052080015b080021d011a19000e083489700004c801818814c013e08002f902d46081921634d4004603f6300084,
  0x800599003fcc80240595ec00123cfcd800902b39f8008008022390030988084080411100d910802e08000a308000ef067915001a069c40001803dcf00016456c6c005408126190009e48060090bdc00540c7d7c000808000c108004b1016d8500122f26a0006408037490173b8802c0803ca7001700804c080017b0117d8801208004d501284c800c08289d5000294805408006830bf13c8032ac56e000880df4d000de09d11c00c608069f70017e8815e7b9094006667ec40009408044ab00ef8880020bf12c00420a975000040800dc73b1cd88096105c9c0002080792b0002d8809659753c05a68321600034080079f002f2880140263b0006a146f34001408000955b474c8010c0879c000e993d48008e0801ec50100a48030082d2e1000114803c0807a0f007f8c80540800a6f00537c8008058804008e08049970355508008080156b0076c08018,
  0x80136701574c806c0800115080035b053aad00400328740050082e37b00013c800421840c000608003f500b5b0808c09ed28003a080082701b21c8038be937c020403b2e4002e08004ff01ee1080481a2e00000ca1e5d8006008002411036c88072900d8c0054080e0f900228c846408143fb003a7c803008004cf01d36c80785fdc64000a080c5a70004b0800e0801931000db4800408000b5080020b1c4e1500240801b0500270c800622ada8005cca5d40007eb459b4002a0832471000230804601cd040002080279d042f208088080cce5002eb0810a1e065c00b426ad6c000a3347400038871db00022c70a9400d8080041b003804801e080aea70010e0803001c140000c08001eb00976880542f9a000056080139d043a6c803602c348002e0800c5f0f594c802a0801d1b0028088030228738011602432c00060800883010a60836c07041802f2,
  0xb376ec00a6a2fb70009003891000080802b55003fe0801208016e5000cbc80160804f63003630803808004cd002fe0808e0817cb30001a480fe080014b0121a884181923d8003c08009250775e0800846e0b000402352f0003c08000e308001850b1d39000601c14c0018b865cc003808a91c001e080220905f0508012156e7400103307ec001a25302800520801a21057564810a080004317234080a6082caad0006e48038449684000a01ce30003c08001b15bb5588018028998009c0802c0f0024908020080095500385080422c4f4c007e0805a29012770807c080d7450003788006080673f0071948096080041b0160208080081ace10009a0802e68e44c00ea2fc7300048080007f064ce081be4482d400ca0808eaf0019b0814a0866f410000fc81a0081331f00050c807e08005810265008030080356f00b920803a08000a714cb5c806e02e630000c08003730e2b88801e,
  0x14c15c05f8080223900432c80903cbafc00964d97f000201a111000360581bc000606dd18000408008ad002d90806608000ef01c32c802c020584000a08063710057188030080013d022ab880c6071bec00505f1fa4002a08001b1111e48801c0800a7f3a7be0802c03d3e8004c081ac0b0000f0803e5d491c001c0800059080014b080bed0008082fc7d00022480340803cc7000dd48008080028d020e348042a55e90001808257d500010080e802b11000e620b0fc01064621f80152082204b000334818634bae8000a0803f3b0010a4827e8756a8006006f448009a0e043c0006a4af18006c680dc0004e0800edb1f23cc800c37f944002408017ff053154801408149270000d4802a979d98004808005cf01aeb8805a0810e71004cb48016080020b0800371007d59000608021a1001a04808607fdc0006c09fc3802080802735002a48803e,
  0x1dfc84003a06618000de3b742c00081acb1c00240824be7000694802202e93800b60823b250002b4804c0801c090031ec80180800e2f0265ec80266f33380012080b04b008a5c805454b68c0198060de400580806ae1016b0c8020ab30d400880801d7b0788f4801408001c1013354802e03ad88001a0823a470003d4803c4f935400b4cebb3400400801f91025fec808c46630c0562080236b001de8801a09ea7c004c087c5af00006c8024080021d0aa1cc80120800ed100288080180800c77001650807408000ad037b388034080001d106800804a0800a6701cab4800a1a9c88003008075890016c8806c712e60000e0800a3d003844801008018d70083f480689b696c001e0807a0500198880120819169000d9480660aa73af00000880940800b99014ac080560352c400ea0af040005808218b10000f0800c0800623a53be8800c0804a8f014e20801208ee01f0000248008,
  0x13c298001c085dac10002a0801a0f5b9401a4080060d0289b481c007e5640002c2d2200036081e9770012c4807213d450000a12693c004e080b791001fe0802c0811f890014688108080146b06aa98808e585714014008232630008fc8096080002f1a1ad0804808030fb01082080600808d29000ee0801001d640009c08002f560d8a88030517cf80018080036d01426880320931f9f00001c80060806a2b0010a880220808dc500672c80120802ba50018608026046b1c0052080091d99fb10806808070c3009aa0807e0800f670016e48028080001dba09b480142b537c0034192654000c08097390041f4837808018eb001efc834e0800f31001620800616b5f4001a7aeea000161d22240066a0a148001e42c1a4000e01f8d0004608000c12a5e748002b5cfc0004001fec0003c09bea49000018803207a8f400060805e85019528806c0800943001d008006,
  0x808f3f0086f88048059e880004028c200006131b14002428080c0078020184002c0801ca50010948010080017b0dec2480140803aa904f90c80300420d400d2081a65f002218807c08011c30135c08014081bae500008880c4080c8270029d080240800eef1069f8804208001cd0146f48018080157d09ca748018080016100bbec801a080139d141dd080d03c50d000060800223914db48048080159100b4b4803608008bf0539e880180800679021c1880fc08000a702b7a0811abc24340240044244001408006d3019bc48114080c019007a7480040800d3d003cfc80140f772c0024032b0c000a08487ed00027082580802a13001620802c0805db9002398807e080026900e0e4803c08006bb036ff4802e080008b7ac718801e0808c1d0127148008080230300d3e4800608de9eb00002080460802c87002964806c08161470010ec8002428ff800600800ce31792d8800c0802a89007ae080121a4fdc00900db3f40042,
  0xb43d7c000a08013d90250088018080121d00139880360804e3701521c800608131570000c0804e252d5c001e08010f300b9888006509154000c080016705b6bc801208002815c2c208060080042700d92080082229b0000a62b28400261e37f000580801ac900a440804804d2b0023c06d07800460a915a100000c80260285a0001e0ec14400d00f2e7400240483cc0018081d13d00093c811c1f27c4003008007612602b480a870261c003c08001cf02587482b61aebc000f8080136704f790800a52a634003c080abdd00099c800e1656f800cc08019510019d080ac0800f0b1c8e2880180805f11000b288042494ea4003208c32000640d6f380068244a68003c45c3d001860800469034c7c815408031670007d4801a066a58005808007c301efa8800601f5e4000e081546f0026b08048080003d102ac0810e21a87c0336,
  0x8000fb0aac7083600801ad504323081700801f4900c85080400800455040f508006090536700003c804e0807fb5008358801a08002516dc12480100802a25059cf4805a08000710ecb80809e1661d4010608005ab037c088014c1435000160809f2f0009fc8056d361d8004c08002330164a0801a080024b00ffdc800408231a30000e4800e01bcc8007008003f10800685008779008608037a900040c80d008076c300087c80123c7008002a080413300609c800808008f500bfa480ae3202b8015a0800de7003f84819a541190020a0a28a4007809b649700001c807608006ad04dd00803608012370392ac80540800295063384802c024e6c00120415f0005e14fc7c007408f995f00001481801f3e9400460801aa70618c080860807603006164802e7a75b80036080614b000f8480600821f190000e480300212f4001a090883300003880a6080021d019d04800608053870003c0800c0800cbb002718806e08004c700f04c80a8,
  0x802f6f001e0481d40817fa50007ac801c080042d0f65f4800e080079f012dc0800a01a57400604ecfb4004e080060d0f86708006080073709d35c802608002591778688028051d08001e08018ad17b6a480d40a70fc0028080044902928c80920809215000190803c08004b1050ac8805aa76c8c00340c4f5c00e40214440008302c140054024db4006a0800ad901c7588078058d88002008005bf005168807c238a40003619c854004808003a919800c829605d748028231c7b4010e08016e500348881a4032830005ec6b604004808005cb007314806808150f10004fc80460800b03014178805602bd2c0040080ded1000bdc8012080236313177880300ab1f8002a01af1c001a28bd9000480f71c00064666d68000c157560000808424d5000050800a0800ae735451c803c0f189c001408039dd011a44805250e9380114,
  0x31a300006da8f940054080543500145480520807d3b005f28803c080002508001fd1ae50100fc08013670a7fe882780831e9b0000888096080224f0024bc80360800013080075115268100540800d1f01661880120878c5f00015481da080006d0800089ba580100b4169c5800420800abd3b0eac806c08017230a270c805e3e4480000c11f11800140800445143140806a0a044c00aa0c1d680028080051504c158802c9cfa10005e08108d9001674802441f1fc0006080b947003a2080120801cb50048cc803608003c702f550800c0800f53006f7880ec080013d012ca082e80b37b000a82e90c000101055a0000e63976c001c55e8940026081de67001600801074cee000369e3c7c00180800cb5053fc4803c0801ead0023948042051258000625763400600804801012444805c0800e3b02aa3c812c0803217007024808808016bd002ab48024082aa9100005480500800d810034cc80f4370fa40128,
  0x80025f00b37080122aa01400382cb624007801ccac01bc0800be102512481ea2d0ba0015e47fee400a063b784004e08005933e75888018a631b8000608001670800251009f9d002a080baa10005b880020800fa303d184801813c1d40006b011580076083c49300068480988b519c001e08d34d5000020801e084b1d500016c801860080c00061b4208005e08043c701a4cc802c186994006618c26800d808019990011a88046519fb4002603cf40009a25709400a214b1e8062c0477b00004080075506c9d8802c29d8b000700811327000ed080300800ceb17f790807423b7f800289edd98001a380cb40006080148d015f6880e84c81380024080025100c540802a080015d04806c80360800f9512f78080380800e950011308004080018507399880260803dc1001534801e0800611003280807608010b100272480260803b9b049768803c,
  0x47c7c00420814ed50008a0800c1d95980020080032909efd880280379f80044080062b37f690801e08002ab030c8c83ea0800f4d0053e0802e0800c7300462c804a2c1470000a0800e2f0364bc8008176f7400ea0800493230ff8800a0802fa500c41480540800b51003b94801408476dd0004548064151dc400060803d0300abc0803008086b300a9e0802a10595401048b9e2c01d20801df514dde0806e03cf64001c08010f326ae4c80240582fc00080812779002434807e08024c506c21880040800709075bd080302607f0019a7da58c0118080008308005a7053fad003c0f12fc015210e1d0002e080015b08005cf00af7500e00587ec002e080055d066948801208035510005ac80080801a21006004801e08022e10697a88058c6a93800020dab9c000a08004430088e0801e07e14400685b63ac0006bbff58005460be6000040800265b39d4882e4673cd00010,
  0x55d1300014041d88001002b458000c080788b0021908044080061f12630880a8080065b004ce880b89bd07800320e50340066021c3800100809f7d00016880bc02f6600072339be4002409db2c00fc08002b3168b2c80ca08005cf00a12880120800b9900297c801208023090056a08036068244000808025f7016594817e02908801200c208802f00b99180034080048b018360801803747000840801a35000ca880082805680034080018559aab0808c5a9718002a0cb90c002e0807b8b00031880140800959005a8080480800061216fb0802a08006173eb51480a64558500188080012508e1c080640800649643ea880e4763a1000b05b10b000786180e0007c08005090149e8806e08052e5000c04801e080074b003350802a080040900814c80a20800b0301c168801c08003550800377014281001e092f04008407e624002408182e1000d7482e8,
  0x8f75a100003880602028c80010082a4d90009d8804424eb70000408007f70afba88026080686b01511c800c0800685421b74808208005ad008dc0802608010850f024480300804bdd000c748028080009d1c365c8036120c1800660817a3700156c801a08000490753c880220805f35000bac807815024c018e390908004c0800823006150802c0800061027f68858c0f5b8000445e5c680030d2c5d80066189fd40004051084003208011d713e820803a08074a7004e6c800608008717396e0800c0805c8702d25880140801ddb004060808416ae78001219efec003c0800b3f00427c80542478d40042098350000425093800240806521001680808001eb800004080f02b00022880bc08001331f9000803608a6e470000c48064080042d00b01c80a40506ec0064086da950000fc801e04758000b41b5988000e0800dd3005ca480520806f9d000288847a19c47c00ea,
  0x808d23006708800e0800a7f005684807008000f104950c802a546318000c0232e0008a12ec3400da080585d002c388054080013704537083a2081b1330003bc80c40800fd9007b84801808002dd009bac8026082ed050000f88024080926b0031a080040812271000b2880440805107000550803a080013304d60480566d57d00306080497300136480460802fb306ee68800e080392f002aec802e023520001e928a1c0014267d04001805c27c00b23ff6d8005c31def0001c080010f017778800c08082000380800047080007104c031000a75a2cc001a0848ee300017880105d78480186092c09500003c819e080c09b001380808a0c98f4001a080af7f000188806007aa98003c084a0c3000200805820a1b0006c08006651073b880a20802bbd011fdc803c0850b7300005481ca2e790800f4089611f0000c080a40af32370000088060a6fca80018081b5c5000418800c0800209080063d007a31006c,
  0x800859028da0808c080ac4f000268805e1c34f4004e080a39f001770834a08dfeeb00004c847a025358000a0e223c001a080ad5f009020803a0801ab10d725c80202562ec008857518400265f44f00064b17f980002080258d005b54800408021fb0c441c80440b8f287000004800c2aa73c00109809f4001e080042702d780800c4ea158006008005512cf4a8803c08003470378f08072096bdc003c0809f610012e4800208869c30000b0809c08004bd01f3d8801c0801d2100516080423bb254000e0801345001e4080b816641000240800fd11435c8805408013ed0946e08030080004308000472bd401007208048130006e480ae08001250aa1c0813a1435e404fc0801bd900599480680d83d400822fc28000b008279cb000160801608002b300551481040829203000064801c08c0f830000248050be07cc0010080059306f72c801a07e2c0000c50c8d8000a150e940066,
  0x1d092c000605fca8000a0801105435ef4805403dee4006c02c364008a01be40006808016eb008a508096080038b00f3ec809a08043e1001cb0808c080513500312880480800e8709f03880be080fd0f0004748002080016f08001f700d629002a2cae8c0042b5a1d0001c0809de700028880565c5f54002808012793315fc805a080266903a968801e08bcbc00440930040012080057700c1c08022080276d0088ec809208033a1000a78805e083cc9b0000548018080195b001dac80920b39c6d000008824085761802bc0802903000870803e0e4cf401c20801ac900193080240b3de8f000008800c5f50f0004009e550007202d57c000e953f500030080095f1b0df0802a13f5d4000a080043f02f1188062147ecc003608002f508006df00600900640800151080028d04b751001204ef54000603b280001e08008f907ec24801a0358700040080582b005b50805a0d332c001e,
  0x5b01980054032080000c048d78004608000a383d63c806805d8d4000a2f6ec800b008000f1080019906ab590004080243d000810803208079d50002fc8004094008300000c8020080e417003fd48004413f1c00380832def0000dc800a080075507e2e88084081b7ed000450806021a23000fc08014b70047b8800e03e4c4002208014b1000f488126080031d57b844826a2a43380080081d72b000088805e080cc9b0090e4806c394fa40048080102b003abc81f413ed9c00b20a9d580036183a2c00560230f0000c05ac68003017540800582392c8004202589c000e8b12d8003c089d700054c9c53800d83e79280060026708009408006b9363750800c08000e92fe128800810000970fab98801c080003bd15dd0800802d9e0005a081dc6b000d6c80a60cfba0002c6dec580180300fb80064080024b00b8808386,
  0x80a4d5001fe0800e21aa1400421adc40002a551f6c004e2adeb000040800025080006d09caf900180800137080035f017419007404f43001f80839ca900004084a80de210000e02212c0028080127d047fac801a0817c8f00019080dc04f6c8000c080092f06b70080269c6d3c00d20802e390005f0803408007e10024a880260803d1b02289480040800b6f0d65b48018080a21300036c806e24f8f800221d810400601a6e44002006e6a4004e01a998004844e91800462e6b0c001e060090002c08000ef080028d010bc9001e080029306077c800a0803ffd0003a88018c940f80006067b6c002607516000a0ba546000b427c288005a080044f0bf04c8030080980b000f3c80786a8984050c080284900124480a60832f770000908048204cc0004807fdd000620800b7b06fa7c80400801307225e7c80b00240040036080010fb11060c03c,
  0x26b18000a080ab730006e4805408020b900ebec80602a69cc00aa08003971abc788198249338032808005810c2ad880320800e1707b2b480160800053100008304ea0900380800f4d02f438807e02864c000408098c9000324800c37a76c001208002d731fd2880420800fd10edad48018081b15b000f0c8002081374b000460801208028bb0014ec80a608021490756908042084e9250000b4806608006230efbe0804874c0d00068adc380003412e8c800da080015107a8c48082085c20001a05650c002e08442070000f0808a08b764001e091680002008001df0db740801208006830aad64816c0800d3d12d08c82240829afd00015482b0274a4c0060080055701fe54807e0801a4d01e960800e080dabd000304801c08005c904b0e48020076e6400460620400050080173304c8a0806a35d66c001e0b37900020081ce010001708042067114006a4c62a8013204c0a4005a,
  0x8009e300a92c805c08046e500269c800408006fd0fbb8c800e020a1000240a0498000c08033470129d080480800c95079940801e069b44004608184eb0000a88012080028308002dd01c5fd007a03a5a000060801fe10675bc800c16bfd4003a09d4329000018804a252b74005808001e700d6ec83e650bb6800247c8c50002e075d8c002a0802c59018fc0801e0802a6d0088bc8056b721e8002e08d6fc0086080da7d003df080540800161011e7882080522a8005a080a0b500147c800208080cb00038080646f6f48008008425030000b880600802ae30093e8805e0800737002b748020d9cdb4001e0849df30000408006080089f003ebc801c0942ba900000c8056080458f0074f08010099cf00036081276d000fe4802c2be0ec00066208a0003c086bb130000b8801e2a4484000408003ad08005a70078cd001808006a30135e48006b6dcd8009882f528000c08140990000e082dc,
  0x8003fd004750807608210df0002ac804420e1bc0180425e0c009002fdbc00060800bdd00623080040811269002ce880020229ac00041b7eb4007e0d2f00009e04e62c01aaa79dd0003a0800e3b3066fc803008020b100cef48030215c9400cc0803e77001ee480500558dc023208017ff0058e0815e080114700127480220805f7b0011a0802a08000c1080010f328c15004e0807507000750802a0800509005fdc800e0803aa50352c0810208129070003f48058056d9c0066080024137d1c0803e1178140022080283d0084008002a36f24003416b75c003808007c90046fc8052080038f474780806e0296bc005808015c104ecfc801e2a6438002c08026cb0580a0800c34787800280800b9300d69883e4028b90042608032f303d22480142bb03400843035e40012b95b70000a3606fc001a17e34800100800347d4f47880140aea00003a,
  0x305e8003c080010f0575d0800e0eefdc003ccb4614001e08000bf05c00080d2080e93b00043484360570f00020080020907c570802201de8c000c08045ad00083480d2080b6d700483080120809053002a3c800c1df664001e0cb95800501aae7800228fa9cc001208001bb17b710801e080247d00f7d480380801da701e314800c080027706aaa4808408132af000224809cada3c4006403c71400060821f470002e8801e082dc4003608003cb08fc1080600a1970001208007270021cc80e40800449004b3c808c080cb17000d3480300897f1f00002c805a0803d030059f88028345e88002a0800e09002c4c802a08104ad0002a0802a08002dd00ca74803c0a6794040a07870001080828a0900031080600801e2f000bf0802e49a13c001a1a2160000a08000a70905c4802a08db88002abefbfc00300801c8d017e7480a808017a500dfd480901250f40032,
  0x84ef730002c48008080d39300014c806a03dd4002a27609ac01b052922c0018080095f3dac9c809a148e7800f22b27f40126cac3e8002203fb3400e6080023308003a100f95900c05db93800460802e0107ca7c804a08114710004488016080006b080014b07aae5003c031524001e080158f004998800e2676dc001ca7e9a4001208059db012c00800801ea700070ce97300044311468002808022e1001968801e09f2dc001a08000ef00f7888136080269b00afbc806856b09c046608011a10423c0813a09442c003c0800d85019e2c800a0e454000202bc780000401a7a80030080188f004188801e0801a510008c4801e096060003208025bd0120dc8196080c65900015080140804d590021588028081d1070008b8802c080007f0202c0802e0d83cc004a05263000280abc0000446d8ff8005e1f2bf40092080085d3413688028,
  0x274b1000d00802f0b001e308056081819700020c808208063eb0106e08008027ad0000608d4fc300005c803404e8f400a49d5de40004080184300b3ac806008011830151a48006080003d605b8080680514d00010080003b2174108090080430f000630800808020b1000860804801b890000408001f31b937880140738a0000418f888005a08006d90042848012241440002c0398d8002208008230efd24801e0800eb101d8c8807a08016071f4fb48028081bfa90004ec801808000c7026d9c801208013190608d080740803a03013318824608005270805348634061734001a5659c000240806fe30004d8802a036f04005801d39400540803c0d011dcc8012096b5510000188002297a6c000601d128008e080013902fcdc8014080011b1a6bcc801c3801e4003011e77c002a0801f85069708806e8515240012080143b093c08804c0eceb000860310fc0010,
  0x802cb30097b0800808001850f35c0802a03e794005208004490049f880b4369ea000964fff2c00620ddcb0000c0809c11002d38801008006410d9698805029de48004002d8580006089fccd00003c800e455b9000100f0e10004408077810005188064080f7ff003300802c080100300e668801208015f701bd3c8046043c38017a080ded70015848374021c0400e808837b9000024813a819b7800a20774ac00280d46ac007a080035b006350802a858b3c000a0800d69002658802ca9cd3000220ea504001408004eb03bbfc806c2719c4001c030f54009008023f9003d14805a08001330971408060157380001e0800d4f3b06ac80500854d9300004c802208009f559166080b67e5d2c003a0800067535f80800826aa700012080286700b7bc80a00802c35087984803808002ef08004fd00649500220c8ec8008c0800be90019408246d8ccdc03a2,
  0x38c900022080007f08000e9b742e50042257478003808006a3006778800a0801b5900a4dc8062080064921532080580bb7100062049154024a08006c526dc78800608002d7006b94803e0803cdd00a9308048080015d039b00801008023ad000d20800c81bc88002408000d31bb880809252e754007e0804f2d0003208046080ced7002814800e080392900c2c8805406cc7000100800013080009d23ecb1001802f4c0001808003f51c8c9080960800c95022314805002719c001e08196ab001a78810610000352a67d4802608016c3008170805a44f8240024089644009001fdfc001e67e0e8003c0801993030e608046105e34003808003fb03287c8010029124001e274008008c0806ee9007ff0804e08027b3000b0c8034072f6c00300800ae59b30c4803c08002690468b4823090817c029e08012290457388150081bef3001a888050388a08003425f530002c0b24bdd0000088094,
  0x34b6c00a2080010d69db60811c08001c1080020b00899900e408078350009e0803008061b50017c0827008017d5016e2080881800005a96650801e03e63400360212e800380800c95005668802208007611bbd3c801a0801727010cc0809a08003f5332d3c801a083c1eb0002f8803402fbb00012080142f0061448026080042734610082c20800955223efc801808096cb004e6c800c3fe79c0032080045d91fff0808a65b1ec0060120274015a0800ed100124880080840680022080392305031c8002a2ad3000ae343bbc00220fa110000635a21c007a08113b7000230800a1ea5b4002a8ad818002408000830bd360806e06130c00460801ee300db1880420801003004be480b008016d30ee28c800408016eb0802a48012080083302a88880b4080008908000df1203c10056391e04005a08028130d98208060080402501eb60849008002cf02fb808014080092f001dc8805208052e50017f48026557bb8009c,
  0x8001af33a3f080a808005a701b580801e08008590043e4802a080037300bd508016030ce4007e36b4d800685dd62800ba08001cf0366dc83421fcd000022c4ba14007e0249c0021805681001560800061080025f02dfa5001c04c20c007a0806b89018658805204dab4001208008057fdc70804407bae800a20d6954001c080890b0002948030129c8400540805eb70050f480302f0e2c002c0800be90063bc808208000e50a70b8802620aefc00120801ead095f38801608047510012e4804408110b100017c8070080bf5f000204805c0cb46401ea080051b0858d8801e187a4c00060812d9d003ed08008080006106b0c0802208002b300d4c481e60c327000c0081cd290000f08068aea820003c080135d0135c8801c0801af3007050806611436c00621bda20000a046404002a080096b032b388008080013906e12880060801c2b00d9f4803c2915a400a0,
  0x177f74024ca4a49c001c082514b0007bc80cc080c3470023f480260800d3f00c8c080100256e0002a0800aa900353480320800c6d011ff8803c0803275001090801e035df4008a080340f03e320800c18f2680064080747b0003c080200800b15007a008016080179b004b24804a14ddc00022080010f2d2eec803806981400040815c0d00135c80060805dd70035b8805c08001911070c080821dd684007a036cf8047206e67c032a0800175101670801204263c000e09f558d000010802a22e97400180e456c000c77ead4000408225c50007ec802c080e705000b74802e0325080026080063d002dac801c0800371018f24804406afdc00721e0ec8002a0801073001e0480580e8aac000604a29800200c1958005a0804f25004b64802208014b7015b4080383ebbb000182457e00012080d5b5004dcc800608011fb192770805e063b340032,
  0x10000e31dad80800808000c1d0be90800a08061e1004bfc80f6081178b0036908018d5e7c0007e01b084006296128000fc19a04800180e93c8002a038dc4007008a72d500009c809613312800060800119085a4c808408001af44ef44802a5593b00002946504007208006b9007888805230a3a403a40b74cc00dc1ba2fc0008b70d54008e080618b00ad58800608127fd001e24800e8bd1500076081e31d0000b48054092d92b00000c8072081d2850004c880860804be500109480464edda000d808002ab024a50800c080009d08002a504693900145cf7100058080010d019e0080680803fe9001750804601f6d4005c0801a1700443c804008005e700a7ac8038080bb910003648046080042d024570801a0816d290001f4808408109d500353c80068d5c68005408018e5000980801208019db001acc800a080050304fd58802003317801420801aff06756c833c0a9d7c014c,
  0x7f8910005802cf400018330ab0003e082a2a5000a84800a080003512d080800608004b100c15c8102347f7000b09b28d000300800161122f308034027bb8003609cc3c000c03438c00660800dff00c0188038160a98006a139d4c000e08001f70085a8809a62349c000c07959c00120833a670000d8801e02226c004208001e7034218801e080064dbdd62c8356374a8000fa2d036c003068dc9c007803609c0062035a2800040801843035970806e41a3ec0024080187100bc6c807e7cf0700018914a2000462c4c9c006e37e4280016080042d0038f48090562614001208001d329299880328dc36400600ba2fe5000004802ab693b0002854858000140800af10beb6880de0826c4030c080894d000a4c82f415af9400420803bd7012878800a0800cbb05f5d480247f4964001e,
  0x80681701cbe88064080817f0002a080180200700018080092398c1c0804e6581dc003e6a0048001c08000d3059970804a03f66400760ae99001229adb1c015c080098f63932c805801f26c009001a27400564bddf8010608012bf1f721482061159a001e608012af00259c804c0214440014a163b4001c098a59500000c80021833c8008a08095ad004004802e383d78008a0425c40044248e84007267bb38002e1c97c4006208014a1016f188240080032b5b784880060800581454c3c8022080139300c528801208020fb05de4c8030080033d317d24803608127b70001388006a2768c001e0801091213180800e081a1a9000574804e0fdd08004c080089b0025b0801a8086c4007c082bc0300005480060d1fe800420c15fc00cc10920c00b0019d5c024c298cb40276080b3e1005ab8804208837c10000c48042,
  0x8004ff01b0988052071cdc006208006fb043c00800c0802cb303d748806c08003d70355d08064080144d00ad28809c080422f0003f0809e05270c007601d8080026080430703804480420bfdf8004e12daec002a0827e090000b8806a01ebf4000808000fb08001510243dd007c080033b374b2c809e08003370059b081ce04063400d27a61d003540858fe10000e880460a27ec100000c804e40350000a2080107b03e7cc809c091a64008c080aa57004a24803a0808fad0083288032a4ba44002806896400021956400022133284001e1ce3c0000e0c3d54001608001a50109c8801404f1f000340b0e38003c08042610010b0804e7259ac00120809b5100033080180801693001f8081100802e5b000760812608009eb3ceabc843e0800b29001618808a026864001e080022d0317a8801c08006a10096f0803624a944004e080795d0014888024080002b080005941e44100ec,
  0xa2e2400420819237000fd0807208d871500001c80040809f23001074801408013690053bc804c080758900be7480020804e79003b60801e44b27c002244c760001aa7473400540e52dc000a080b4f7001c50804408001850dcf48802a08025cf0cefec80a608002ef0800469009ee9000e0800ac1004f6c80a6080132d00276080908ac9c00054080253d00b23880024a2cfc005e08004d50070c8809608017a5001d04825e4e309000c2080002914179482220862663000118818445126000d2082139d0000cc80320802bf300105880ae08018b3015ecc800a0915219000018803c0801625029010800208023330133b4802408026650303f48070a298dc00300800a570eb79480120e3e8000200a85c0003008010690036a0803605c83400c40800ceb008fdc8072080dd6f0004688246038c1c038a0800209019ed880120800d1322af34802408008bd01cdac8012080094902c2388002360a040018045bec001e,
  0x8005f3a65d608018080094f036ef0807680213400304bd7dc004408c7463000044804608ae1bb00003080900264f00014c815f8005208d68400500936f9d00001c8010098db400667df47800f21759b400ea080023900662080a620802c001e080b5730017b88044066b90001033591001aa030eac034e06180000bc3eedc800480803cd102f5a8803c080a421000c808028080016101f950805a569514004402ad9400180800935176e3c800aa3e5100032080f3fb001c048052081f381000408808a03caec002a080f85900054080385e8cb00034095b501000018809e08005ab00664480460800115023460800e02642c003a03cd500062080327b0281cc8090080128f08b9b480a6ac54e001f808000fb5210d084e00800ce30326d0803c72a3c800380aef6c3000008800a0a3fecf00000c803203743000180803d1b002f608006,
  0x86859f000024802c08001011051248064080226700114c80440800c6107be6c8070080919d000ad4803e711458000a2dc0cc00600b322c007a081e859000080814808008dd07f350829603658c007049ef840230740174004c06066c008008002dd0bb4fc8010080045502eac4801a9a5358000a08000e3080020901e295003c0803229005d84803c0399540032107570002a0854c05000344801c01f98c00a88302bc001408cd2c00340e112c003c080d70b0003fc8008080a82900020c801001bbf400140bb84c00400807b77000c24800e05cdf800460801b6b004c748038081267f0020ec805208000ad05e4e8802c0801ef71858a0811e9d94dc03385ae5cc007808045ef005894800608026ad00c6e880221780ec003c0805da900f9b48092081e7310001b880342427900044332318029e0800d692abb748098080239500500c80420815841000788800c,
  0x4e4e0000c08002c504936880145e952000840a7498006408003010146d0801e3407ac0012080013d11f2b0802a08006a3002ed4802a08034e100370880440801a4d015080807608002870093e480180701f4009208009352770408274081fcc1000948801418e090002e080e7fb00383480687dadf400cc0802cef00714480301dcdec007c094f64100000c842e08003553bbd3880120806f110010e4805a04d02000100800eb7304140812608052150012b4801222b4b0005008002bd08004a3005e11000a0807901000384802008009a300851c80280802db5004aac808c26e1cc003a11d780000e14d3440028080177700435c80120807f5b00ea908044080076d0054388096098c9c003a0536e8002c0800a1f0a2f1081320800af30026b482768708e0002e11de04002c02eb1400541d25d4001e8b7d28009408004cf02d1e0801e031164004808014bd01b0fc8024,
  0x715b400060801a03086fc0804e08021e50276f4800608032630008a880246fea10002208468a100015c80380801c0918850c80180938c4100001c80340d230c002008001c9008554815cce37a403d60804a8900cf60814608004a3080066500707d0010081b7c10001ec80180803a790051fc8002080006d02e40080463baf9c000868f3b40028d4382c00480803085003714801e080006b08000c1158bc9000e05d3c4003c41c11c004208000e301cd90803cd1b7a800220273fc01f4140a1c00600d8be4000c28c6c4002e0800859104808800e02a14c00581bcbdc0002080085f004798804c2c7570006015ae3001dc0d89c803d8080132d036b1880a008006bb01cd88802c08050fb0193d080047e7f3800300800e2f004308802c08160b1000d10801cd399f800924af654001003c0fc002608b8b7f000098805208003f11f3824803808006c500373c803a,
  0x8001e708008cb009175006e54de200006b87af4005e0800ae70802f8800808006850045b8805808092990006188008080036db694b88024080024b057ec0806060000029d3dfcc03c08003d7012638802a01e3c4017e0800065024078805aabaa640012080e4010002a08084067d880018d73ec800482045b80002081c369000374806c1b8a1400461909b001ec04e25803fe1ac59c004c08004a90ab93c802c0800167150e74800402f2bc00200811c5d0008fc80360801a51000e98803a080135700fd4480084315840004019bfc00440802cad0134ec80240f5144001e0804f0702ed2082320800761001f2c80c0080146b002a0c8020c07954005e080e755000240801e0802029001a3480d201b960007808030a302dbd0824857b9e0011821c99000d2061c440020080232f0032cc81000a9bb4004a0800dd37036e880040809b2700bb50801808000952eec00801a,
  0x20865c011408027d103e0f4803879697c002801f4640002080009703f920802a46871c002448fecc00161115b800020bcb7c00120800313007630803043c330001ec80b54007c21c0cc005608031db000730807c761b38006c30fea00032363fdc002a0801ba7008fa8804e0559b40060b6959400600810f1b0002a4804c4089cc00960809073000d98851801cdc8000a6d8aec001208001cf00a020808008016ed0a4920803c08088f3003458802a08013d900226c806a0800053035d0080380800b3f0b7c70803a3756e4001a2b9b08008408000a3092720800c6a59e80024080191b026d80803608aefc700004c80344270bc00600801e13045aec80a4080ceb700028480040800b1514f7b480ae08005f300684080780800b9b001710830208003fd0067c4803005f62c004004f7640026080ea4d0009a0801ecb51fc0034,
  0x60654003216b668004c01c6b000320804553007724800c2c1734008204e51000440800d0102b138805e08007bb1b0fb480560800c9d0035c0808a080142f00326c80ca080010d931cc880320803c35057314801c01d43c001808277930001bc804e0823d3d0002d0803608103f900026480b00801f0f0bb90484cc08007570e322c8024080075121d584802c4b72bc007e036430008a0813d330004b480060801c8b066a70800a8f757c001e0801741006fc0800e04e72400d2080e2430016008052355464007e08004810104a0804a08012470ac1ec802e0807e2f000ff0802004bef0001e081ac4700016480603029bc000c212564001c084d8b100023480540801b590126e48002081fe3d0002d8801c0806ef9001500804808019ed03b7f08042024edc0032051ab8004e0801345213e5c8022080011b0b53088008080120d0a3fe880a0233e08019e08023b101d0f4844a0800a6f0840d8807e,
  0x4e46c400f608004cd0864208126080024b0ed25480900800a7f2346a4801617d5b8005c025550000a0800469012dbc8012184278004e89f46c002c09bd1400520809ce9001f808038080109d00a8708034080b8f70030a880b608001fd00bd6484d208a009d000018803c39eee000b638cf84001e0801afb016328806cd2356000040890e5d0000488038d1dde80016080052f01d5ec815208009ef005ba88046080a87d00579c801e080067f0024f08024080044f089808805a106764002cc67c5401440800bf53f770c80240805723000b0c800c0812dcf000244802a049d00001c3888a8002a080ec0b000264800808023ad00959c801c2d7b5401dc0800e09017e34854a0805b87027660809c5274780030080254300433880261957e4002a0801949036ff88024082becd0000e0802e052cd4002443416c00200b9224006a01a0e80032080033500b9cc804c,
  0x215a7800147d3c300018084325f0003a0805e0801271009abc8002183920010c6a62a80026080356f001d9c803a045078007e081d3e70000fc80300801b05003ec4800608005db58c860801441eb38005e080494500098480020afd49f0000088276a38ee400b8043d4c005008002d70166dc803c080060da2cb24804013bc3c00da0800d0f0023f080340d9248006c08029a10645f0821608003df06e64c8038557b34003c0802da900053c80220800161047598806208093d70014bc800a30a92000440800de50035488046080263b00099c800c13caac029a08019fd00420080020800a392c5c0480040805b3d018c3c801214e89000500801a11000a7081d864818001045786a800540800de7002e30800608008e9004ef48006ca7b280064080e8930017708014080345500b1f8802a080e159000704801008246230000fc8050080017b7ca2ac80be08cd7b300004880360800b2d99b6ac8020,
  0x8000c5080026908f5ad00940214d4008c0800905001a4482dc0600a4003c081258d003b9c802a080266f0051d080761bcccc0008080285b002f5c80ae0e19c800a808006b904cb58817408000d308001370d39610010025e00001e6724d400182d8b440026080264b0c6868802a0801ef700189480780811fab0006d4806c061954005208035650021d8800c08006c5005bb0801208003c700df748066100002f8a6780801e08001370ce3dc801ab45c30002808010251836c0808a0800527b22c54802a2442a8005a080871f0079a48018079fd40032026990002e2857bc003c141a2c000261a7e80052bcc6ac002c0b096c00a20801669002648848a2b2504001a9298d000520f821400022808f8001c08006171063508030027c3000500802531009530802e52ec9c004208000350847b0822e0a55e2900000c80b6080a91300a7088004021d2000b4,
  0x26417c003c02e28c00460800e5d002dc0805a08017f300093c817a09f8e8d00001881c80801591003f18801808035bd019ff8800c02ba40003604bbdc001ea1d31800c80808c890044a88010dc07b8002608003f500e5dc804810f5c4001ea205500060a6b17000c60b1ee40042847b80002408008f9004a388012080d12f002b6c801e04c4a8003c06ede00034098d7800981db628004214dfc4013c080a03f002bec80080800115080025700d365007608254150000f086d808007550058e08030033cc00002458f7400460820fef00093080060800035066084801a08002ab01cff0805a074084002208942c100001880500816f6f000368801608005cfcea39c802008011c300113c8042551a380040021198003082462800200280a80114080b1b30021e0800c21a13800d008061b5002298805006ab880028080b5bb001cc88002,
  0x1dbf3000302995d0002a0800b2d0845ec8060080155f007e04805808000e500fb64827c4f7304000e0ce40800065445ec008a177e68000c0312a000c408008db0c3d98803c0800a9708796081040802f6f00534880520ff02400560808c170001a8803c0819cb10001f080be0800db756e0ec804a08000295bee00801c080004f08005cb067f9900c610f65c02ae2b5fa0009608031b1001ae4801c080222500b934800c08216b300036c80f6066a08001e08005fb2d5d848140080810500404c8156a5f650010245fa4c0082062ef80014a19aa0002810001a307c83080500836dbb0005f0800c0805ca7001e38808e08004431da084807eb8bb40000c5745780006211aac001e080b345000660808608001675aec9c8016455c28000e1d524c002ec7737000440c3b0800d01a77c801c4080008908003d701ac01003a0fcfe40078047784002c,
  0x47e64040e25411000c0080025f0decb0806608061090118c4800a1d487000384866e000063a7e6400cc0f5aac0306415ed0000a1d7ad4006c080a8d70005dc802a0627300006118854002a0805197000ff0803208026810d5a0c8022080061f3392b88060090b2800124565ac004203ce40001209141c0030d864a4002a080120d034818804e0801741001f2c802a33e868002a080e7670006e480680803feb0004dc800404da2400480f615c001e08000ad059e8080c603423c00b6080368b005c3881180916c6f00001880c6019cec003e0807b77000490801e09007e100005c800415d8fc00c8080042d0130fc802a0a0618003c0801583006c708004081707b000498803003283800080800043089be8805808069df0089e8812e08003c7d3d344807c0810e8f000e648198034c2c01ce03d728004e425334003e,
  0x8ca55500007c803608430b10001a88010082b7dd0004688036a0965c00020802c390016588016194064005a159018003c0806bff000600804e08076030174e4803e1271d8007e0bc6cc00c0080260500625c800a080042700688880449c7e500036080067f062f44802401cc8400d61226d0005602709400b401d14c00ac15f66c00120804c21003360802a01d13c01d0152a44004e050330012c0800c9d8e5758835e080007f02c904800e08000532046a08064080755f0039488054080025928911080120812491003534816805e7f4002a0800119011d4880260810b8b000334800c0851e170002d4800a08000ad080018d08925100260806377000c44801e080141b04de1880d008293410004f8804a081da23001aec801203c410001c0803f590243a8805c0800b1b2ad4608028080276d000c308018d56360002c080edc50002688054082e1090000e0803408004a9021d38804e080150500138c8008,
  0xcd620004a08006b96b3dec807e080bd5f000e9080b8080a1fb006a20800c080b4650031c8802408000837dfdc081a60806553006d9481560800257013e688010035ef8000208004b101757c80581192d4005407dd54009e6d4f50001c0801edd05cc88803c080064d009060805406a458001221e64c01160ff4d802a002d148001c3b49300012080055d003054800c0844bbb00003c802c08008330052b4804e080bc1d0086c0801008030790125a0806e0829677000284818a08008ef5032b0807e08008590274748108080151f005454802a4d59b0002608017f5004c24801608012470234188044083ed1100053080f608af4b70000ac8088080036d00794480bc84157c002e58f800000c04e2280044080aac50018a0807008598000027b78640030080d55f00646480400800b8919fc1481f407147c03dc0800b9332025c80a86394bc001e08168dd002a30800808104890009a08006,
  0x294d540018083b3150005ec802808016af0108cc804a0814add00016082685b73700006092e9a100000c80ae244ae800b437e78001ce02ac24004808d53f700006c80020803c0d000b5080ae086f28d00003480720820f6b000ad08028a854c000800808ebd007940802a081681d0000bc8006cfe4e000069fddec0012080187103be90801e083308f00028c801608090c5001a58805408001f700b0a0801e0419f4009205b0c000224a9ae4003208ca08100009880c0025cd803b81b00480044082f3710000a0801e01b3dc00a8854f84003408079c90023648072085e42d00004880080800713292a688016ad8b2400f0039dbc000e3a909000280802ddf012b40801e08002835a2994800e080357b008c08800c08003f11d0ed080300a2370005a080398301ee54803006052c00de1198a000a8080018508001d308e5d1000c080244d005a588010080159b000cd8803c,
  0x9494a000ec08005f300390882ac080313901c150826a090c94002a134588003a08015910e9a24800626e03800140826db90002608016080015b0511448012080008908001a50f363100500806251005d108040080047f01f530800808009fd7cf42080ac01a3e801c40614c0011e020904003c7df244001208002ab017b0880140800283050fc080040897591000018803c0800bdd03edc0800c0816547000378804e09061a500002480da37aac80130b1e4d800ce08014c00220802e570014b8815802cbb8003608013930b9fe480580837c450001a480120802a6b011e38803608003e53f16bc809c080042d30b7e48018080819b00101480f80857a4300015480040796d40014,
]

theorem S0 : RSFrame.seg 52065247000000 52065247997140 0x410400000110500114000114100000414410014410104104000000110004114004105105505144001145510004544504154111045140000011510540104441050105140054014155510004504450105500141410004104105401044010105401504550141114100045414101145101104110454155004401115511144015545500004155510144155041145111441114145144145044115545054114045100405144540545154055055104504145441055400145505050150541104104455005115545155144145055041155055554515145515555555555555115555555515555555555555551555515555555545555155555155555555554555554555555555555555545555555555155555554555555555555555555554555555555515155555555145555555515555555555555555155555555555555555555555555555555555155555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065246991808 0x0 D0 8612 = true := by decide +kernel

theorem F : RSFrame.finOK 52065247000000 52065248000000 52065247997140 0x410400000110500114000114100000414410014410104104000000110004114004105105505144001145510004544504154111045140000011510540104441050105140054014155510004504450105500141410004104105401044010105401504550141114100045414101145101104110454155004401115511144015545500004155510144155041145111441114145144145044115545054114045100405144540545154055055104504145441055400145505050150541104104455005115545155144145055041155055554515145515555555555555115555555515555555555555551555515555555545555155555155555555554555554555555555555555545555555555155555554555555555555555555554555555555515155555555145555555515555555555555555155555555555555555555555555555555555155555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065247 * 1000000 ≤ n → n < 52065248 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065247000000 52065246991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065247 <= b) (hhi : b < 52065248) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065247 52065248 RSData.cov b hb hlo hhi
