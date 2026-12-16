-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999641
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:31:50.558487+00:00
-- url     : https://prove2.me/submissions/51cd304f-bb7c-440a-8466-453a8a77f8e8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999641. Every even n in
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
  0x80001f21e0d0800e08ed740018080010d0d92a480183a5a9c001208451d5000050801802d0e0001008000e30675c0804a19d6a40030080061101f97c802e080c911000150805008009c70026508064091960f000018800e080b9510045d48030d8f70c006408008efd63ecc8096028398002646b88c00ae080092f002c9080e8080025916f6e086200802d1d0063e0810c08007e1023e38800e8fd64c0036080227f0019c0804608008e1001c44801e20b7b8000e0801349081ee4802e2dcf000036086dc550000248044080052703a46c8028080334100210c800e08098e300152080060918d0300001480340804c0f0043ec801e08e0d11000030802a08001e700e82c80560b2930001e0800dfd0c029c80a826cca4001828333c0010080305502d33c801a531b20000408003473687a8800ec6a4fc002808003cb005b1480620e468800280b731800440bb0f000960801d350eff8c9516,
  0x2adb0c0038031cf402b60802b55012c3080780e7660009c02a0a8006855032800fa0801e4f0d071c800807cbf4003015688c005e0e398800680202a80016064cbc00300ac01400380803bb9000464803c20a694006a080023b9f7c2080a40800fb5000ff8800a080010d0131f4802c0800061028814801663ee800014080b53f0016588048080427d004ef8800a08010fd002f7c80747180ac005a1f6ad8044ece30c4002a09a3815000018803c3800003b1e8508008080026b010ae080120424fc00100540e400240816781002f948018c8c424009624ed18002408004ff0f2670801492bdc800660c0495100000480480c6bcc001e39ad3000460801079004c74807e080003b080014b733099020a080069d036234808a08008c319230080e008068030113c083fa59688c0006080028d0363c08006082cf17000bdc800e0f87380034,
  0x5f6bc009c080191b003dcc802204ddc00032083f9c500021480880801ff301118480a4080092302e87c800685a40800be0802db30a7364813e08001af6c150081fa083a43900005c830a0800083080011908e399006224c034005208003d7019470807a08045d9002a7c8082080026900a12880260c9ebc00060af340003608003fd00bcec801c08007130fec048002074278006a080007f080030101fa1d003208008bf002ae08130080003b054900803e09008c00826af980000608007eb4b0ec480124f0b900054be465800420804bd9022cbc80b6a76048030408013ed002b5082361143ac00405aae84004208f7c000200805b6700f5008082149844001808003fb2b52f48012080005973b738801e582edc007e080008916a190800e08000a7028894806612de88004e080683f00025c823808474fd00021c800e0800f9523f7e08028043650000e37a86c002404951400a0,
  0xc5bfb0000608008a5251b14803eabbeb80064439c20002a08151550001bc802a2be408001e0800107050394801208004ff0122e880420883bb5000024807a3c7120005e08029ab01140c80062d6e2800320b147c006408186b3001554800c08021590fd7ac800c080801d002934801802142c0024cb35ec007411d9c40022260b0801340823e99000430805a08000e310cdbc800a094c17d000018802a0800293005ff48012081970f000270803c0800e4b026b988012080025f01091480480800d873c360c82580ea78c0074096781f00001c83762070c0018ec4cc040042080022d04f960800c0803bb7005bb8800a0800f25012264800208178510001308046106f5c002406f354007eb0f6a00050ba038000305fcae00058080055100f4b0809808035770040c0802811f970005c040318002e0486fc001e080fa430005a0805c0801fe70579088156,
  0x7114000660801edd00475480180592ac003a08017ff015e70805645173c00360801c73001538801016ad18000e09d30400f0082ab3500005c811808005cf04263c82240800161023d34817410880c009608024fb04e0d081a447a3f8017408050fb002360804608001cd013674806c08004fd00e4b4803e3233000028bea3d000060930a3500003c807802abac006e0803b7b0341488028080020b1e98588018080b015001638802413be100014af3b38000a080eadf000e4c803208011631bf35080180803dab0004c080103f246000a8273ed0019a08048f701a71c81bc2e5b8c003a080031305ded0801208289670007ec802a08010c908c2f8802c062920001c080b629002ef88024034aa0007e080f791003c0c8036b1733800061d86a4000601f0e00050080529d00eec081a4402838005a0802ba90009ec800c05e9b400a008002a53016bc801e,
  0x800b23922d94805c0804045016a6c812c0806a4b000974806c88198c0006081ce7f0003f880c652be8400700804c67001b0c80300803d0d01a2ec804837056c000643d640004408695030000f8802811a6a80018080025701bc788084080036d0eabd0801e0805a2f00027c802408000b3081b6480f2028328000a0810d6300044480120800a2171e350800208156a7000acc80340801297009aa480562ea108010c0ef160046e0802737014fc4815c0800f5b16542c807a08001670667188060691be8001e071e4c00062cb5d0000608169570010548084080605300304c8024205cf400543ee4ec000604d0c000de08000bf04c70c803ad745d0003e20b2dc0004080c2b3000a2c8006051900001808079670137d080500805093027190801e081cbf700016c800a080f8c90019e0801459e6a800be0c07bc00900903b4000c08067370038048008232f34005a,
  0x80773500031c801e08005ad006868801008001b7080025f036589004809eace5000018806e59209c002865451c00121ca77800185fef98010208004a30033fc800808000f102501c80580812605001524802c080ad530001e4803a087de25000078814c0f4fa00058080021d031dd0810e08001c108001cf0df7dd06847d36f4002002cdbc000c1801e400280ab4ec003e1ad9b800464ec81c003208131ed0009b880040dc35000020891991000064805208005db01e6d8802601ca84001e080001308000430d28c10048030170002a156a64001c081073f001c74801208013ff1948808020080098901f94080761e3f84003221dbd00022019fa400080ec01400421d9ba8004202c0d4003a4733a0001e0800c07007af48008558a84003c0800f95059434808408006adde1c5481180800da31a6a84805a0800d2d344670805032039004bc1ab568005e,
  0x8543c006408000618c0de4800e0801619010f78808208002b302931c802601fec8001802e0a800cc0cef3000180800ed52d9a40819c08028ed0088f8828408012d123720080a20803ab7052d1481b608251d100013080840800a6305813880d222d4a400160800b510174788006797e14002a0802f0b00d188800208030bf01bf7c8030cf745c00c0279c7c0010080af7500051c800c080017b067aac8084080096b0099cc803e2215580006080143300e0748030a3d7bc003427798c005c08005fb00970c802808008bd0eb194801e2f916000120bb0bc000c0ce4840060080120d000f6c821208093f70004408126023204012c3508fc00ca08000a3080029301e5e9022a0801c330c18dc825808030d700a16c80240d9cfc0040169c8c009c045c8400060800133042b58802a080130d003294801e0800b1101606880141a0840001608002ef02a0fc801241d4b0003e,
  0x804d0503bd08800a08000c708001670ad91d001e08004bd08dd3880200800841007448801c08001cd080050900c99100e430c018007e1b738c002408291d9000b7c800208046df001240808a08015250024a480c00310e400640f876c00660800047040488800e033614006074ce2400221ff668003608036230129b48098080071f04523c813009f1bbd00000c801408001250119b480340800883312fcc805408001c100ae3c802608035dd00897880700836d750001088018b40d68008408017e102e0e080480804255000bd0813e08091330016bc8158042adc02a6043bf80010080089f68d4388020080016702091880ee080b8f7000aa480540830cc100033c802a080741b00042080420281f4002a19b3a80062033f2c001e08028c100ca58801c07467000ceb2036400be0768780008080080501352880060381ec00364fad10002a080116915f47c80040a3257f00000c80060cdd88000e,
  0x22a05c002e08009551465e081160805261007ccc80220f32100030080017b0960f080120800101015b4c802408024d900f33c80145d5edc00042559b4002042dfc4003a0800a97012a80800c08086990057a8801805302800f608002b308005cb009f25000208001bb0b83e8802e083d9df000144807e08003fd00a830802408011d70058988066080003d08002f904d49d0024080a247009f8480480829e6d0001a480200800083057e0c8046080280d003cd8801a13bf7c00161addf800fc1b07e00006080122b33f954804819404c003622e1c800360be20c00900f285c00020805c4d006218800408036bb000cc080a2ae07a4004421559c047a0805209039880803a0804717004134806e655670002804caa00012080cb8700111c8018050d9c00360800347005d608090080004308000d3066601006045bac00006dc9644005043528c0022080004f080013364e451005a08025bd0075b48002,
  0x6e44000060800cbb64867c80160802c81003318801e0f97a4003608003b9004b608008289db0005808000650866a080024a42d402260ac950004208005d5002fdc804808000d308008dd0132cd0036081257d0005d0800632e2cc000e0832855000958800a080185500aaf4801408002f904170480783a7b24007e0b0180042c99cce800244d2460008a1bdd3c002408f884300002c80186f596c005208002b303c5d0801e082425d0004448006489798001208083e900060c8038080aec006408002c5c1ac3480060804be300b40080181fadf000301632f000060800e9b1c53b4805408023f9015f24800601edb000560801f8500220c81a405827c00d208791650000b8807808003773eec888010b99ad8003c080006708002410df6b1003208002f50d5ee480040800a930b32ec804e0800f2903a788804e0803b2d06c35481b80373840348080d34b000514818008834c100005c8078,
  0x245880020080c767008288800a248eec001e087e74f000138801e0977640030080007146b924802406819c0036080035f007de8801e44148c01aa7420f801101795580028081df8003201b92c0004082bdc900024c806e080013d010d30821c080023324143883a0080295d006348802a0800265169314800607708800080805e31000358804c0815cf100207080a408002ab00627880100800065024a08808c15ee70001e0804d2f000ff4806c08012b90148cc8016080015d04c2f08024080f2b90009d88050080069d064c588046102ffc001e0802bf3002d0080080803c29037990801608000a30411cc808a1dcb50008c08223c30013a8809c0800dc9004de0804c0877ca700016880960804bbb00099c803c01c23c00980806e950005ec803402cf94001a34cf8800220365f404ce08000c70166c88134473ff00088080001771f400808c08060e9000b4880482265c8000c,
  0x80135d00954080088be7d000846d113800460813523002dfc80240800e2f0368948068035e4c0042080001f080002b8c9d810036085df9700005c801e0801ee300fe68800402439001280801bd7029380800a021ccc004a080052900c2c8802207a37c00066aca280038144a18001c082e3cf0000608344418eb800060801675036bcc837e026ef000340423d800020803a03023aa48066080ce2f00012880461690d4005a081a459001d5880240636f0002a080041b018534800c8578bc001e0a3d880012080051b003114804e0250f80044081d1770004a0804208106eb000224809a0dca58006e02d28400e808009c701f374803e07c34000c40222d8019a080559700388c805408287570002148240086064300023c828c0800b1b0a9ca4803008000c5080023b01e3e5000208060d9000820805289d1bc0026182f90001e08032f90027ec803608001df636d788058,
  0x8003c70053408060d31580000e080a4cb002bf480a8080440902a12480582ed8bc0018080006d08001394606d5002c17530c00540800a5703e41c808a0e236000e492caf800f608004270143a4804c1c410c00500803cdd0004c481660801471001d28800e08001fd08003cb01d775002e086c371000150823407e8b8004e080435700300c80440ca66400e829f43c001e080201b11b54881e208dc6ab0000448094033234000c01b63c008c081b7c1000614804208029bf01cce8802a080149f1e1b1c808e0800059049998802608068c500319c80f4080063d02262c803608001b10093d8804a0811ed90005bc8060084d4730000f48046080007103fc188006080108700150c800e0802fb3000ce0809a17efa40050080057701622c80120800a393bd008814244e7dc0056054dd8032e080024b036b1c815e25132000463290dc00500800fa100212c80ca09b2e0006c16882800448645c00040,
  0x4b918001e08001fd37d2d48050086d4bd00004c826e0806d7b000ff080500800359005c30803a080747b0044948036080063d0b1e10803c3b3118006c080076da3f7a0812c10a56800d208a6a170000b48014088b4db00010480480824f5300031c80d0c8ed9400080801855000aac80241e551c00cc0fbe1c0004080cc0d00770482000800c0b04111c80a008a50400e408034d300135c806c103a4c00aa11882000de0e2a0c00d869264400480863ff500024480220808c8f0112e08072bec68c00e0080268f0023ec808a080003b0a15b88004080058f08008530037210030080014b0c4d408026081fd4b00017c80480a6c2400160800eb90b3238807e0801e890aa49c8032080030504b0c880960802ce102d94c801e080026b2e4410801608056f300072c804408002b3032e2482160803661018b9080d008004d500fb7080800801381001f9080e8080018502142080127a09f400720801de10efd488006025f440126,
  0x12f4cc004006923400a20801639001ae880380800dd30b6dc8800c0802a65061a60808e0801d63026e74800e089896f000038800a08097f700e1cc80721000059183e1080aa184f54001e0239e000c4080004308000a312994900480856c81000168804e080855d0001bc805c080269b038fcc800a9ff060003c08003c702b36880985b79c8029402f6b0024c0eae98001c3e51400006af889400cc27c27c000c3f9fe4000e0875973000098800a26a894003865aeb4000a08000a70aa550809e08005d5006a6c81f8080283d04846c8154080dd0f0007d4803008002e300fa14803e080037704a660806a0ade74001e0800d3d00a2f0800211aa1c00520808c6f0008288032069a340156027878019e218d44007e04622000040f8f58003c08010910325e0809008004a90045008050080019101e920807008028d9001f80807e0800e4b04a22c80aa080038b0072108184,
  0x8003cbb919f080ae32efbc001a080013702d820801c0800aed039888804abb414c002a080481900278080e427db880066080008317a71c8076080871d00210080920801733000b7480065f8310004008e0143000030801a08010691f6bec805e0802983007aa0800c080035b0d9698805c08001b1008770824c33e4880502020e740006c96438006e0e5bec003408007bb01020c80180802e9700062480560ba1a8001c07c530004808027a70ac800803e744c0400461d1d680014852070008a08021c7020e048016080049343be708024a78278003e080006b06cfd4804608014e300294080b6347e6c01bac2c520004201b2c4000c14d48c000607fdb80032024a3400cc08153a7000ca4800c5faee40076542f58000683e38c0002d61938001c03b61003de080187f0394748092024ad002040800337006298804e,
  0x765e0008811d8100278bfbb20006c08008c379bec8801608001610b20d4805a07da780008393458000a0804451000a2c802c20125c000c0800329794ef480280811cb90000cc8024bdfdbc003058ca1c0032080069d025a7880a0be06f8001a7385bc00460800989005bc8801e3c6bc4009c0821da500155480bc080064d17f5b481960c2ee000900b160001a0b3924002bc080060d00e6b8801475dc60006a080b477000e4c80140801cc90007e4801208011c3041c00806408001fd0c2e68800c0800e95018420800208003e500592c80ee0558c0004808006cd00741080140a86f8001c6bf670003e0805c1d00083c808808024290010bc803e0800a7b003728800c2651f00034415878000e0801f49024ebc801808015c50d203480a808001c180bb14808408015670039ac8058080184d00576c81ac02879c018609d1900052183954001e,
  0x8024bb001f4481f40805047000c8c8004c92ff4005079040c0066080254f01fa188040334818000601e6cc001e080000b14a00080800df300002216d7cc00380b0674002205aa08005008004a900b55880120c89ec00b8516a740122080042705f8108108178e80009658cad40016070008000c08001a308001f70427b1009808051a1002920805e080499700183c81ee6bd59802bc27a2f000bc0805921001a68802207f71c004e08025bd0101b880120800c83028f14808405694c009e08004eb0cd730808a080e68d001ed480421a72f800d60920c400029c81c800582c06880006080011b347c34806e0d445000a80351a0005808000ef080010d02e771005438d64800140803b9b03e420801c0800bb90098b88008032348002808057130027d88032080035b09130c809a0801ca500099081ac0477f80280080fdb7001308817c,
  0x80b2c700395480600800aa905ca9c8002859d780072575aac00060b6d28003ab0b8e4002008395ff00062c801608002230395b8802ad293cc00900800da300b55c8194023c24003c0804f19001214822e08000ad02a0f8800c08857650000e0800a0635040078080167500219c801e0801297002d60810408014e3007348802e42909c001e080009d03024081e00800c312fd900809c04e828002408008711d628080320802ee700143c80b4044d2c002a08002570c97a0801c180a38006e107d04003c080305b0490ac81da080bcf300076081c219e0f40010080059f05157c802a88dfb80048080022d01d778804208001eb01bfe4808a08031b10018008014031168008816f36800a408001f7015f80804244d5fc002205fc88003e0808225001694801e080002b29a40080780800259008110801e080006504e05c81840800f433a11e481380803f5f017fac827e080a0610018a0811e,
  0xf1464020608071d1000d58802208e39cf000024800608011fb07b9d8801e1da87c002a080112d0016f88084080156b2e54b08014076bc8004e080094f01bb5c815408002770805d4806c5919cc005cad3dec0058840714001808001c13c9ffc817025de4c004e0ab238007e6acdd40078330a9c0006a85f20010c081ec7f0005e880180800fa7000f4880200800151038ea8809a0800313013aac8002272ea0026a080266f00070480cad3f8d800540801105003d5080060801e490bc304801208371b900066080380580d000a808000e9029d20803408017e1000a9880a8080a6f10014888042080341b0099cc8020bc302c001e0807bb3009358800c093698b00001080589a27200086080cd5b00938c836008153fd000254815a425be0003808030e5084ad0802808003593fcd2083021e422c000c7f9634003409aadc001208005fb1d5638800208a73ef00002c801c,
  0x803bb90008c480d808071ef0004bc838a08030df0545e880621e1cdc00600810a7b0001248006080010708001fd043ce9006c080b91d009530806c16e1a8003402bdd0002a08024dd0058748014a6094c001c571314009c080356f000594803e369c2800aedbaf04003a08145bd001c38823a14d63c00200800d2b0091cc8010080116f22ab8c804a035b9000180800859012e00803608020ab001cc4803a1000013080005923fbe100200802ae3000560804208064430003c4802a08009250089a8802808d4c8001808001f78e2618801808000e908002330c199900e00448e80052080b11900042c802c02c4f40138135d9400e42594bc003c0800aed03ea8c801802dcec00581a195400080800083080040f0654bd008e082b50d000d20811cdc4a0801cc0803ec902aff081701ab9f000060818e450003a480220275a0000262f4f4005808005b3005034800608000a703ada0807408032ad000518806a,
  0x80428901bf98802e080406d02ff9480c0dbe1cc00267916c0008a080411100057480ea0800a39008ba8846008af71d00004881a0082c75b0009088264080002f101530803a2411c4000208864df000028800a048a44004a0801633003230800408000a708002930174d9003608000c508006fb015cb50084ae0a2c00300869bdd0001bc801a080017500a3a0802e037c5c001a08042cb002e90800c047768001e0b24fc0088083c7bb000234802a08001bb02f0588008244bc800160459fc003e080015101f52080be188604045e0802f4d0016a882140800bcf9ac500805c0803ca700c338802e081533b00021c801e270510001e48696c017a080007fc17880800e0800df30fd1d4802e0ff2b800600802a6d0016c880320237ec0054080312d0018ac80240803805045f64804608001990189a8802608003a903d6f4800a02cb380008080119b004e9880300feff800480555c80084082d6830001008262,
  0xf92b800540800239093fc0804208001ebde1c8c81b808000b507a684801808057c5000ecc80ae0ab5c000420808e510109e480960262d0000a0ad70c00420821d4b00043880020800329036a6480060848eb700006880840e9de0009a08002e700e6f48038080df330002e48184587db4005c0509ec0030189a6c058e08000c504f600801608001a529d6fc800c02280c00060b53b000fe6e7304002e08018d10081d8804a09b3cc0010080eed50004748002057ca0000a080302900492c8006080078d016980802a08099d7000924800c8ac0fc00485d81fc0044080026557af64801e08001e7016f40820408000e32c0f4880c401a190002c0809167006ff88004080dc51000b70802a11a834008c8d3104005802a4ec007e1bcbb8000c0800ae707ab20802c0801a6b005e48805eb6eb9c002a080009701e5288002840c14002e08021850230e88038,
  0x204d7402700804c3300fc84806c08005270a0f7480600803023002d2480201ca9e400b2199fc8001e04aea4001424139c00180803067001454801208001fd02a710805a02d76c003008212f90007b4804035a1a40014126f14000a1dacc0004408006d900c058803008003b9009e78801e2aebc400700381e400780809d9f0025bc801408913d300006480de0ab18800481530e800361d5d0c00487433bc003c15e21c004e08057ef000b4880780351c8000605b45c02d401a454004a08024f70f33d0802a093fc4001e080c9cb001000804e07621c002e91f7b80060100004909c3188038039418003a080146b000f248018080008903a04480566ab0b8011803409801ec0822bef00078081200807d390108c08036890d9c00b0249af4001e0256d80042080121f04b38c807e0801025012f988028,
  0x800a67004650805002297000842237c80024272aa00004632b98008c96194000ca0984e40024080006d04cdc480da1358b000220219540080026e94000a0804609004038809830ee480012080055d0044d480a0c4c05c018e08019c71a153880780339e800dc0806f65000d8083da08001b1080032900891500540214b4000408450e3000114802a0803a4b037e1880ea080063d95c10c801ac42dc00012043ff4001016b99c00600807b170038c4803c08005cf75327c800604d23800660631d4002a177be80056d447fc0036080415900a10080a8de1c9000c408005030059e880ba5d8bd40018080963d0106d4800c0802d3b0289748014679a440030080f08f000374802408027ef04e5248030081688900022c807e08048e5000ac0802a0ae95c001c0891189000024804290cf30004408017ff07a1c8805208091c900d8b48510,
  0x3900c004a08009e330eb908030439bd00070270db0000802a08000820800e2702e5cc800208059ed01fac8801e07fe1400120803f79031c1880340457b0003c18f378001e11d27c013806870c001e08038cf01f2908012036594000c0800f432c9874803008000c708000ef0e4865002405478c0002c7a498009408027170483c0807e08005d1102654800e460fd8006a07677c01200800161080020905a9b5017008018551d905c807c0802add000a2c809e08002cf084700855c7c3cf8004208002cf1e8304800e0800a310cce68801e01db1c002408001bb0083a4804e08035e704e2388042b18f440072080025903ee60800c08009a9024fb880181b4d18004c1728c000a4060db8002e5d906c004e0800527015600805a082207b00033c803c6dd3ac000ca4301c00d238704800140800043061f30804e0266a40018080024b39d27c812a,
  0xd340e800440cbcc000de080047f6a8fd480be094d563000018802c080b875000b30805a060ecc001e080004f28b8c080b8083f7f100045080120800a9f03e36480e0081f22900018483dc02d18c0170080181300c97c81cc13ba8c00f208070ab0007e8805802ccb8000e0354dc0018181264005e08023e30ae8a0802a08056d500057c800801f5ac0024037d2c00460810b130021a880182dcd3800020258ac002811e254003804838c009a71d6c0005a0804205011a9c800808001190ada74808208009a3001ff880240850c6500003080380802c3907a3c080280800139032670804a0756bc001e0cf56006ae0bcfa400340800d69009bdc80620846efd000038800a02a57c0042080aca9004c8080185d7e3000185e5a2000a2dc245c004e08081b3002f40801208006830112ec80c6125f1000600801085190c5080080800e95016b40802e,
  0x825e53000508803c1d5c30001e108c1400c008001cd02a9dc801010163400480800f2900921c806608ba4c1000018802630f4640024080c17b001cc480280800a810c84b4801a0827cf50003408088085c4d70002d080200a1e10012c08bd380064080064700615080c608327310000b4803c02e91400020818ba10019b8802a08020e300f964803a0800347ab8700803831a4100022c6b544005a080009db9eba8804408041e702daf080120826b67000bec80360801369005480811a080074b035504801812154400c006ac34005e2168a001260272c4034a08006a300730080fa0a9e0c002a9b09b800440800ad9017a70809a08001af0086348150270c5400de0804273000720801e08000830e46fc806e19a1f8002a0216dc0010037e2400124bfdb000147a2ef8006a01a54400080812e8700031c806034c48c00060800e270012388028,
  0x421740024081212100120c80180803f8b003d44801e10ee40009008006fd004e60802a08035b701f91480021141880028a28478000222fd5c006008006070484f481742dae14004c080023300ac74801e0858523000318807e080011537b8dc80060802fa5003390801208003556bed1c80d42211f4003a67281002fa08006f102e824826021780400100459b40056084831700037080180520000010080aee3002ee080083ae230006608081bb0003ac805e0800397080045d00889900080800871734ea880dc080076d026580803c08f13a30000188098080055100f59880400b257802fad2576c000c080105138c09480420800b113ae04880021afdc40046a58fe8000e1bbd64003c83d25c00284eede40008080059900e2b480480802cff001ce4801e08000ef03b9f88060080040907b36880c60800c7327b53482020403c8035a01d6dc005a0800017080016f1ca341005c,
  0xe013c0020082701300019480348b4c7c000e082feb5000068804802a5f800520803b9f000804800c2c109c010a881968002215033c00085a58c4021a1ee01000500807ed3000410817402511800d2100002949f664800a0c24f000082a7c4000580806857010e30802a0398dc003008008db003bf480d40cbbc4004e080a76b00293880360e3d4400162da0800024ca30c8008c67cd20001c01e5b800421d51f4002c03db14002a08072fd006068810c08040df0404a0803e08002a5415d0c865e1fa478006c024d50001e08327d300072c802407194c000608001a30f3c008032080153700277480540873ebb00004c80960801e2b006c3880180804bdf0009c88018627da8006404afa000d40802fc3000e98800a080673f002ab48008080043f08d1cc800a080acd9000cc0802a0801511018dd480123221b8002a,
  0x94edab000010800c01c1d800280800025080006d23abb940300800b29002658800608001eb00f1ec801e02124000ce08002ab41c2c4805e08000fb6282d8808a03867c003808027370042bc8016699df800a8054a68001a416a940010089006100003c80320812f91000410801c08003a909b718803c08010a30e1a808066083c1c10004ec805a080045d02a30081100803d370044e0802e876f9c0018094ccb100002480b008001f702a7cc800a0800e570055208056089142d00004c8018080040f473df481543a305c000c08013ff00cb3482a8080103f08d5cc80040833ac001e1e1e900060080005304ffb080363d54a4005608000c1080019102c5d9001c080082724cd20800e34a8cc007e03aaa8009a082d05900005483d408001c102f7648006165820006008009a9093aa0801c08003f108005d1004879005a21c6fc0050084a10b0002a4803008019970de6ac80280801f8500d494822a080ca09000790802808008150072008222,
  0x8055790248b8803c0f9c30002408003770c7c08802c080009d0f9e50800c01bd7800de08057af00189482501ec93c01a4080003b08000b376d035005404cc2c010808008e901f104800805137400120892edf00005880160800c4152eedc802a2d2028002614891c001e3d0ae0002a080a7590002a4803408adde900009c8008571ea4006a02d9c00042299d2401d60806a4b0031908346080862f00134480f80800b7b00823c804608008f90034f8801e080092308460c809e080495500c050803608bede700005c81c00d63bc004e059328003e080015b046384801836a43c0010028e9c003e08001a309694080240664e80010080326b00c228801a54cf7c002a0808bfd003bf080641ce3a8004408006b943be808030080094d00646080600806c350002608022104c04009014d3b40164080762d000d4c810801f60400940630240044080424300052c8492,
  0x80e9b90001a480200801279024d1c800a08006170976e0807a080017b375274804e206e100006488d0400220d4e8000380331f00054043708005251182400a4080035f03173c80242cc954000608eaf6d0000288066081a10100186480b258ba38008607cfe4003606848000180800815003970801008054b3000bd080060802d6500ef948032080283f0032c08100071ac0025a032eb401ec03ed0401783e6ebc006e0800b03008818807c01ad300116076e2c009408660cd00003c803208000c5080018d0a48a901380a1273d000008801003e17800200803af30023788022687ffc00320853cdd000040800608001d30189d4801c0800137085c2c802002830c001c085ba0f000114803c0803f650008f48032051fc8000a08001c90a78748018081b6eb000d44807a08002831660f0800608f78c00589a4e74012808238670002a48024608a4c003a,
  0x800bdd00232c8058050604000208022030a9760801c08007c3038a188014080064d006e00803408026b3001848800c08003b300d0808080080065b01a080802a07d1ac022e0800da30117d081ce0c9fc40150b5519400a2052e5001200800151011170803a0bb3a4000c08012d130159c805a0667b00030080010f080013d047b510090042ed0000c0741d8007e0806f7d00ea9c801e097e0000a204a1e400240805d41004cec80507b0164002e2bbbb80044561b30001c080011505a2588072738b94001a080017f250ee080e448bc480028080015102abb8836c092affd000030808a052fd4000808015bb02885c802a082159b0000e8803408000c508b89080381014e000300800e5d0bba0080a001c2c003544c0ab8002a02c58c00f205fc20003a3943bc007407f00400040800cbb0029948014034ec4006a081e7430001808066,
  0x800427003804806e0800b1516b430803c03c0c8001808329e300065880120ba1240010125a540086080d7cb001ca8802a0800a7f09ece4808a6ca130003008025e1047bd0801e2622bc00120800ac100791080642c60b800a205733c000e08004eb3eff1881140800c9555ad2080360893d1f00001c801c0801f5100078c80124323a800020943ecd00002c802e087ec6500004880020803eef00503c802208000b30470d0809210511c007008006d305345480b04b2f8402be065d1003240801df5017308801c08002770509708066080b215005634802499d284001e08ac00008a4fea140068cbfc0c00160804091017d30800e4cc4a400880349bc00900b56d4006803671c0012381a30004008004bd77fc70801a02a4f400229d9e48004265cd54000202d59000d0025530001e05517c00020807a110003b0801e,
  0x80855100027880420801f0101f18c8046100011b235e4880600812cdf001728801a0725240096080321701ff1880a2081cbfd00016c801c033c84004402521c0010080650b000c2480ae080266f00715880600808587000228802408003b92d393083e036af7000e20960645000024803e0e1cd000fc35637800a0031a580084080da15004b3081a40801993002718806e0f21f4001c094ddc006625aef8000e02c91400dc081a25d000e1c80142d2e34002a0802329005f788016080025f1b2c948030082afaf0006cc801401fdec001e35b358001c0802947000bd080020806d73001054801e08003d11fdab0800a08123d9000b7c803e08016d9015e80800c0800a6f8f98d880880209b800aa08003c716529c803a04479002b808013bb2eeea0813205f49c040e080040700f42080060811a7900129c805a0ddee0002c1878c80036d0e1dc00245035040034,
  0x240fa0000c08009590034a88004237000008a435bc40014522b9c00060a83080082080108700e2bc800c08006231fc674802c532d3c0004658734003206d73800040800b47102090808cb74958008a080031d004e3480a862293c0226cdd35800de0801c2d00182480b60801cb7073ee0829ec6b634025e08004bd003ee8803291912c001008000ad080044501d19d001a081dc6b0005f08016080ffa7003fe48042886680002a0800eef04ef0c80020f69b8007808001d37e5c68803a7aecd40050085d19f00006481020806b230009e08024080058f009898803c4222600042080082301500480ca08000ad0860e8810e30adac05f608051c10077c0800a081000100014480b00801a11003104803c0801297254f9c800a080602f027e408006080006b0a82dc8036080144d005c8880180800a39002b3880960a6bd1100000c800e05a250007808001393e2ee0803a080378d000f3c8002,
  0x3f760000a08064f900096c8038086147b0001cc80160800a930115b0803808012cd08c480802a080018572e674807608002e313f2c081080336f00002cc1814006a0800de7072df880020801ba7006434805808311a10007bc801e081b28019419d74000cc080160905550880c4023220022a080028d006bd482a00805bc9006a048022088db800740800a39022ba0802a08064090011d4805808003fb16092c800e08005f36d0040801e04edfc00f4081cb0d00014480ae5aaec00006080075700b6f4800e08073ab002c9880588cbf68005408048550063c080260801f39046e5c810008125b90009848036080dc490007c8803038fbf800486512580074448e7000f408003c70800419003dc90020a6c0b8002881b74801b20800cb3937fcc800608296a100005880a001e31800380800761da7b68809a08005ab00a134845e0237380028094839300001880060802f7d032b4481746d19c40062,
  0x9eae50005808028db0014a0803e0819afb0005d48024080036d010fdc807e8e6a60004206b7ec003a0802047008088801a03aba4000608139310006b88022029c7c002428044c003013a8a400020802335003368801e0801a23006f7c804e0601a000720802c770b2d448174080011502851c82d608000e5080044302307900b28e8d14003808004690c81bc8018024f4c0016081bc7700142880500cf328000c02a980002e01c02c003c07014c00900800455009a2c8024a1a4a4005a08012fd0095d0800e079f34003c0800a570072f480100767ac000c0249b4005a033810000c01fc68000603209400fe082166b00013080a801dba003ac0809b590072d8803c080003b08006ad050af1005c104f98005208002dd12d2248080c1378c003a0800251013b00802a0c5c1c00aa0f9ff8001e01f114019008064c1004c8c812e,
  0x8005ab0161f4806c9282cc00360800ad900ab48801402e48000280680d000a401ae48004c080010f013ad080e6296c1401ea1db95000bc032ea804de093cf2d00000c802a08032a7001158806822137800121eed8c001c080010d0e97b480120d78f8003208001d3029e9c8016080059f00e5388050080004f080027702d119000a06f504000e3041c80022afcdac001415076c001808004cf01121c80160fbeb0000e08101ed000134802a080031309e0c0800a08215c90000b4801e0832e070000f0804e033444002028c0e4002a1a62c0004e0813f0300076c802201a2e00006d1fc7c00c22cca7000dc205b7802c40803ae100f150817402d768001a08002233e9414804e0276f8009c073d60007608001a502550c81202baa8401b20800137080083300ee3100901a90300006052744006408333950001748026,
  0x2d7c8c00da080abbb005668808408004b1042eb080ee08002c508002f500693d00b60c52b8002e08003e500fc248032044ca8029805fbc803840c8e5000480a4b20001e262464003208000e308002b303c04100220800257069714800208023b1002b48800c0288a00084240448002408037070291d080a808080230004c080244ac0d8004caaf46000140809d2d007f5880160813e650017c480620817e330006b8800a1d8cec00300c9f840084084a23f0000b480c8085620300026c801c931c74007e0945d800080800c0b004d9880a80800d01008db883780a23980126516014008e080a9bb0001b080322c79340024080026b00e3bc81fe3195e800660800d5500124c8178034c44000cb0d204002c0805b0f006fac803a080028d0124c8801a080097713313c8042081c1ef00125080400a6230001808003f10932a0802008027b30007a0801c0800cc7001398801e,
  0x800b5d02af00803e29ecf4001c067a4c009c5d5d9c005004462c002e08001af032148801a0800c41029edc806608002a508002bd005c39013c0805bb1000de080480b397000083562000124037848012c0801393296b2082880ba4b0005408000bf0817c880260805d6d0107fc801e080888500032080122cb4bc00600595dc00307e43e40030080289f09223480a80f3484005a01e788001808df9ed000038804c080020b080052900e191004229c3c4001208006ad109038819a7649d4020e096f19f000018802a2c5524001804ad5400e60e8798010008001250407b8818e0603bc00fa04a1d801563fc654000e0801cb504c030802e0801a3f1a0cac8012080046913f5908020080093547fbd08054083c1e1000568802408001330800209017de1001c080017f08003ad01c3c9001a087eeed000184804e08004a90196e8802a02581c00361357e8008e3a17540048,
  0x232654004643b76800720800d137c83fc800604c1b80042411d740014151904004e34e980003c5c15a8003c0bf1b0000a080440b0281648018080025708004c700fe7d00500844fc0012dd29a800de08001195fbad48136080018d023520806002646001f408001fd8dcd5880881f7aa8002c08020fb0063d0813cb9f14801b80800db700335882520803dcf02cd8c805a098c41300001080180800edb002860800a08011f5001cbc80420527e80002085ebe300008c801e0800fd3001b08800a151bfc003017ad14000c22c824003c080a5f7003bc480b4041f64005a080018508002930785290012541164000c300f8400309e12dc00065151c000320802d4d006f8c815008cd1e3000014838238b428018c08001cd00e8e08008030770001e1d2c6c0076080081500ee988086b3548c005436db8c005e31d5c8003c,
  0x80050b0d500c80120800167009f308090258c9000120801543328b9c8012080026b102738805408376ed0000c081640805f5700029880f6146774001009f63c004e69e850001432f1f8000a1e471c00660801fb5001158801416a6200022652dac0008085ea6300012480ac0803551020bbc80900800fd30187bc80144cfec4007e08000b30ab830803a182ebc01a0978d3401ba51a158023c0805c51000e50800c08003a10471b8800438a7b0001e2c826c0020720ac4010c086fac000c0800a130ea20480180baffc00306c6b34007806171c0014040724001608066b5003b70808649df0c0066080065b563df8801e080011b080045d00cb0d0030208e1c0036056890001608b411b0000248086080b15b002b5881aa3020ec00ea953690002208012fd005b44806cc17fdc03f051b394002408009850525848014,
  0x8e489c003a0803a03003eb8800ca18ce0003e0800d3f00a84480760800edb001e788032080023300aab4800c03424400b21000061051d38808008000bf101248802a0856bf90000dc80f008006553eb3f480b20805179019440800e17e1bc00701816740608053eb400ae5cdf88002a0912dc000a080080f02edd080247664e8000208094450001848012080070900a000800a257b14002a080c0d7001638803c080a939003ae0805a044274001e01e450008c0279b8000a080074f072bf4801408022e5009874801c08000d30813e480960c4518001270a214001e094608007a0f085c0034282d5c007403989c0064098034024e04c070006012c8b0004208079cd000514801c080092514d5c481320803103001050803c27f64800380800757009e9880340800ae71014c0806c08001392a0eb880321ff05401fe37a528000a,
  0x198f58000a5058b4006c07de14001a025748006a47b6a4009c01a16c002a038c580008047d88006451f63000021d344c002439527c00463588a8003c08000e508000e9135841000205871400221aea58002c08017b90201e080160806ae7004a4c80320820c21000230805e0800d4f0178ec80322d6910001008083ff000a50804a0803a1f00059c80ae09a960053208119a500084c82160f92d0003008018d70b5590803c0801b23035ef880840801ecb000f3080082919e0001202bf3c00705277cc003608002bd005e508024082a91f00007880800ae1a6b000008802a02ec84005808007090029c480022c74a0004808179050024d08006080bc9900398c804c080f2f9002f0480080be37c0084b28ed4001008004270453e480320800a938fdef0801e10defc000a080061705eb0080361160dc004a080022346a800802a,
  0x56f740042380638000a41c37c00b40b83a400420806571000258800c08001b1124e0080600870c0006e1aaa6c002a0800d4f4f5fb080c00807ca30180508012061a6c00180c96dc00d8080252702fa94801c08008a50b490c8002087eb0006c076f58001011c238005090e33800b808004c7036eb884088c3868024e080207d000b54808408015c103071c800608002d700c308801802c138000a0ed5040026b4ad480082089a6c00120800071024b108038180001169e3e08024080020912fdb880280800a8100a398807208004e101206c80120807d5900f0c080020806d5d005abc80362606300018256c60000c0a32a09000008810c08011c538c550801e10056c0096080107913da7880d404bda0017a08516e300028480820ac48804047e7ca00022080010d013194801e9ecee000e00800a8b5837e08046085c32100018c8056,
  0x6c9a8000e05730400040252cc000601afe800420800407080064900666d00300464040068080114506436c803008002930475f48012118f900018080010153440080f0c32320009c0a3215d00000880880fb1780132081771100083480140800a615799dc81900804a8701d6dc8156062580005c080038b09a738830650e46c00ea36d6b8000608039a701a7ec800651643000540268880028a82778002c080a9310005808046088e7450000e48020080e447002384800a040e60003008022e1008f4080501f4560000c080134f0011c8804c08004b10040b0800c050328006e01cb4401d24424b800685d9fe8006408001f79d62c08434080033d024878804c0828a47000240801e080ceed001134801808000d31009d48038037174002e08cf82f00007880180800fad131868801e89ad5c0054081b121000eac80960802287031548819a0bbf64003c,
  0xf1608002a081736b0000fc807a56d9e004680800713814e10801c0f6888000208104f9002af48030080099b564eec8082080e17f002490802607b8ec003c136f5401b00801ab10657ac80c608005d1004ac0810026a240007e08056750044ac804e2aa0c8003604b42c006608013450992108036081244b001014807a0800061030250801608002230094bc80563be7a800540801807007c70801c184cc80036b8c1dc001a047ba8004608002f5006054806c0800de7001d648024080089b0059dc801a081b677001bf88028027ee8000c0801b4f0018f0806208000a76a47948034591abc0200058c94001808009e301c75480a6288738000601fdc4000c2e524c005cdd398c000a0800313006ac880920a7a1c00d008365d700006c81c408035dd060a0482ec08018b9022d64813ad580c0001608063eb0102cc80501162c4001c081c08b0007148012,
  0x2576400360808ac7007ec080c803b170000608008c30024ec802e0800abd225c78801408000c1029e60801e080163300efbc804608017950b23f8804e077e7400020887c7f0000388010809058004a87cc1c006a08000bf0ae510801401d218001c311f70000c8cce680014080023b336670804608016190026ac801e0e17f80002080a4ff007d74812a0ec8b0015c080e3fb001668847a08004cd024e4c807e03c7f8000e0800f67005fec80b401a254001e309e38005a80f39c000a080246b02dcc08044095b8800280593b8000c0800115082d10804a04ab9400544e715c001e08041650499b8801e081245b000a4c80480815eb70003f4802402b82c001201b520002a44e4a4000a08000a3047fb8805a7699a4005a08d270011c08061790042f8802808019ed000dc8802609b6bc0058078474002c09584c00a6,
  0x1facb800182898d8000602d24c00486a1b5c000e0806ccb0009708018080068500a840809adb9ec400d2035e98001a6fa58c00880801609014d6c8012080009d8b2a808074080023b00b45880340800347013470837808005cb01b9c0859c08623cb00018880060801021193084800403b514002c25dedc00160800a490400b0802a18f66c0020095d340004083f03b0002f480560803eef000ba8801260451c005208024190034208080080240b0d0fa0800603607c002e080bd7100118880420802875001734808a08005b30ac860800e83072c001208026ef007ee08052080136d015ffc806008033670153fc80020801237006bf8801c024480002008000b307e2c080360a7d7c00ae08011fb062608802e080428900450c80123fd698002601d3e401020a67cb500000883ea0805f650007e482e60298f800300800a575d1a88802c0b1a900024087fb1700002880ee,
  0x875ff5000150800c080028333268880e604b2e4001804616c004608000f102fd308068080036d08003b9018981008413332800b4080138b075cb080a003dd1001220800d3f6f357483b808001f3279a2c8024231dd40024081006100078c80360481e0000e0803c170546c480820800d8d0081008032b5925c003c21888400060974a8001808000c701b128803a781a04008c081d479000c1c80465c9a90005c0800151013888813c08045af000420801a1c83a4000a1c80d80060080033d25672880843b07f0003e080061f076904800a1bd200004e0800a9323d60c80060819fb10000d8805c047ea00058080226300369083c27886240528080006b08001374729e50036116290000acea36c001a080092f39474880220499d4003c034b540044083201500011c801c0800277073e9c8002082c8c7000a588034837a800024080108500e448802a0803c5b01128c8006,
  0x8137f5000804803808004ff00512c808e0801ad701a3a081e00804e0b0026a0803c2aee6800380667e80060080230b0d2b3880300289480084d0829000c40c217801e8198e98013808038d7000d48802208000e501412481a0080010750d55c80940800e21006b4c801801ef0c003e08008db002b1080a68e2d44003e044e1800340800871c4cec08008081758d00017080120e82ec003c081769300076c800a080cea500348080127ff7f400500806b0502045c804208013f907fee8813009de5c100001880680801993013f48804c08017ff0085b081ec080015b013c6882a00800e570156188138176dd800e4081e2050002a0806e098e84001e0bb048001c08005fb247a70800c080281b0014e88038080009d148bb8805436b420006609d5ac004e3e1e3800fc0800065080019904f1c1001caa8de800261d1eec00d202f288006c0800dc7001840801e3c628c000a,
  0x805077000614802a0801421000e30800a0803ae10009e48036d037d0005c08023f30186c88054081fac9000ef0805a08001c9036b8481ae08007f70dadc0806e080298300711482200870429000084814c080b0530002448040163bfc001a0808837001838803c08580670000a0800c0800ed1053708800a08041930044dc803c08001390694448222b0e1e8002c1d9620001208003a12487f4802808004e100fc6c804402647c00420800641007de0807c08122e700076880cec413fc00240800409463dcc80280800b5707e41481b201ee90001e080011908001a5013c35009c080038f080039701129d007c0262a4006208003a903aae080100803b2d0009c0803c08091610004c8811005b79802f21319ac01d0080260500c8bc8022080038f00af208096abe28c00260897e2b00002880ee843f6c0050027724006a27d6c8000e080243d0020b480520802c0900c64880080f75b8000a08001eb120ec4801a0800139045200800a,
  0x8000fb08002dd025ae10154080490302146883e4085a895000030845c08002bd006e28800e01c2ac002408c898f000064800a14fa00000c0800a7f013398803e2f044c00240522ec002a170db00034080004f080006d0ad209002c03fe90003c8c817800400f21d80002082347f0004ac8078abdd9c001e080031d02ae98806a08016550227048090080080faef6cc804a01a320019208011fb003c64801e0800013370000c01e080025f1c8554807cc02c4c010a080c49d00020881cc5af5a000660856e8100024c80205237b40064087e1c003ca4703c00ba08002396bec2080bc0806d0f0013288250080010f08002e70507a900266cdebc000a1b9df8002a080bfad0008ac80500800ae7024cac8048229ec40070080060d0130d4800e080963b002db88034100002bd67400806802a5f0001c2d910800440800161508930812a0a4c64001e2bd2e0018c0940f8d0000188062,
  0x800133080017b17ae710072080fe410005c48012080003d08000656c9dc9003c0800047080047f0e8ad1002c080019904b2188010081033900034880140800683b5ef5080166b0a0c003808076db00951480280856ab5000084803e9bbec8009608b6aa700008c80360467900040080269f00dcb08006080af2b0013d4801a083950002a782c8c01b608013f300253080d2089e9ed00008c8030080640100199c850e0804f67022e30818208020510295ac801608000590475e0808c080358d015428806c080130d005f30802e0350dc000683fce8002a090ad400140805189003d34807007473c001a080db85001bf8810608009439ab8c4803008002ab00bd248044a3f16c00040400bc002a0805aa302b1b8801e080de1900060c8008081ab79000f04801c0800b23043a1c80180b3c94000888dc6c006417637c003c02cae4001408003e500c3c4801608004cd004410804470f89800a20800d69003a24804008064db0053dc8032,
  0x80de6d00102c819e06039000680802be7002360805e08000b5080035f04b115029a2e2bd0045202749c001006174c001e3ed4b00002532954004e05cad000540804453000c28801008033f1006978805408009f700f4e0803003dc80001a08013df0968cc800c080026904a9d48048a4e03c003c7db8ac00160800119ac050080603cbf40003c193368000c080792b00093080028627ec006c0800e8710937c80e408000ef23bacc805e01b0f0004408471b900047880120d19fc00ae0802345001ef882881f25c800dc0800241007980835c8dcf6800107546c800540800035063c00804808006a3008970803c080e89300595880b408014b7002f70800e6899fc00422b4a5000106b913000482a09c00006118434001822686c001a431ad0002803ee80016a83e1540064080d50d0074048044080cbff004d548046,
  0x245040012080503f0011a08090080594500444080060800ed504eedc80600cd5fc00141d2a24000a080103d002898801824b838002c52847000840828967000308802208092210034ec8036080006d080013d0ce449007402eb5000b80b39a0006008067310026a080fe0818a750000d480c40aa544002428287c003808016af03721c803a0801a2d0075908354080002908003130d027900fc080f931000150816443bb680016160a1c008a020928008c06d1900060100010000a0800551060624801808088eb0037d4800c0bb22400140800bb9001cac8018081f9010000ac8036080022d077f50805a08000e50800161078375000602a9100030056150001e735f7c002e08026cb03271880020801433003d0480be08000ad015e2880681e3ba800244368400082080032b0e10b4809e01e680000421c94800300ac968001e06471c005a0826825000078801e,
  0xe5a3001681d81e000047371a80078082e9a90009a880320802d61042b0c8006082a76d00023880401480f8000c08010c1190320801e14724c002602b8f8011a0e313400342d7e24001a035a88001008006f7048a38803c0800241006c30807e080028dc5b9bc8080097894009a7ad480009207ef9400fa6a1ce80066080001d08000e54abb55006c0800cb3075654802042101c00c0088e53b00002c803a080006b332d908032080207704c57c804038036400e00939bc001009f4ec01eeba9ef003180800035080004910d9c100fc03b608003408058a3000420802c28ed28002808388db000138802a0814e0900288c8050080009708002a11531650018080871f0025cc8028173bec005648ea68008e1107fc004e8de460003e08004fd004804808a08005270e37b08094080721900cf488042355a64006c6caf7400601336ec0084,
  0x320be000360800373169fd4807428a6a4000414a174001e0824a73000fa880c60800097038214802605d890000aab7c140014cd6b1c003a080014b0f6c00802c01e83800580800f250025f8820c08010a50030e084b608040f7024784810e05322800c00801e2b18ce188046020d54000608005810f1bc0802062cf00005e0808f2d000264806c1570bc000206fb18003a0508bc00060d765800060899811000024804e3b76c0002a081626b0001bc80301dd0cc0006080e6e900018080680855b670000b08070059df0005008000df0114d0800408020a10110b8803808060d90094b880040800233034650803608038d500075c8030087b7c00ae08ffb80024080007f04f740801208503210000fc8006c6e7f0006208013870ca31c82d601d1e000dcb810b8001e032c6400ba08000f108001af037f9900cc0d9b600056b6f9d401c2,
  0xc73d4000e0a699a1000010801e0800ffb004c84801608231670000a88090080bfb90007c880b608008293dbcec8018084605d000134805407eb0c000a02faf0004a0801d23000a9c8034081714300152481f21d9f1002d0a8861000203de6b0009c0801807003a48806476f2f003c00893f6b0000f0808408bb5bf00001880560800fa7006a0c8004ad1624001208000a30b8fb08002578e3c0048147a2400060800097db94d080461164e400022391e00010080001f080002b576cc1004a080087107e1fc80060805323001c608064025ab8002c130480002a08005a707b2d4802205c2f800b0090b6eb00003880ae38bec40318264f1c020a08009ad041e78804e6bfb0c001c02904c0014471cf400786653cc002e083c1eb0000608062080055d01e28c80c0080f7bd00077c8040080d71100041480180800517284a548038060814002e08007cd0025208060,
  0x49c088004208004630815a48006539408001809de29d00000880a0a99ba8002c08049370139a0805a08005d1023b9480c60801c4b0015e0858c0804717000528801808043f90341b88050080344500e09880582ad098005064425800280295f80006035ba4007428568c0036cdac1800068100040010135eac00c60cf0c0002008002a1080042501978100282000005d51dd0800c08008bd297ac8801e10f4ac00620735c8001c08146a5000120803c8c84e8004a0685dc00c40800c83001254802a081ceb500052881109b1a580012082f8bd000a3c80dc080737f0050dc80660b265000ce275084007c537dbc0408ba44dc00a45c852c00840800185014d5c8022054c480030080008b02770880080ea6c800300b3ebf70000088006080047f08005bf0092b5001e080321700346080187ef73000280803d3300d260800608003d73644f48054,
  0x8003b913277480fc081685b000924800c31128c00aa0e7488001c08001a50476d080500800757002e90802808000e30b05e0813a080a7b90005ec800a0800eef4e28c8804aa3467400789a98940106139638000e0390d40058080076102706c801e4ba80000120ee7dc000e082d977000340804608004559297b4805002de0c00100800cc7016e5486560808a850014d8800c06feb000280684600056982a7400220804ea10034b0808c53328800180a30e1b00000880ac08017630784b0803605124c00320823b8d00010080464125fc006ec78f680040083052d000108801a0801ab1001b2c8018082451b00072480160803cf101a568813e01fd0400200804327007b3480280806df701424480480209c4002408002330171cc80140800a99002284800c080bdb3006ff4800a08002dd08003a9026f71003ea74f4c00601be27c004608009590358c8823a080017f0b082c800e,
  0x246b8001201a0bc00106653940014bc6d14000a0ee4e800200800eed006ce8803c030ac0002808003df00f0f080da080019908001c1022cdd02f88a9cfc0096125220002accc7d40026087365d00008080e85e5e7000aa363f44004808011a5013d14801c02c664003e080694700078880820a944c005c245dd4003a0815a57000108802017ff180004080036d00a020809208219a70000ec81147176f40138a8d7a40028216cfc004208002412abe50801473f6e800240801613048220801008008531d4480803c4201f8018e080017f4581c485dc419414002203fa50001202d8340020080049d080059500541d001c08060cd00189c801408004450642948066080095f233920802e08054130005948018081a2eb0003b4801e28b438004408996fd000050800a088f08100012c8032080004f0800061064d49001c08006b900b5208038080003d0d93108022,
  0x81186100056c816e0b2ef8001c080018507638080323b203c0048081d55d00094c80480800af30022dc80280800047071d6c806c0801933000a14801808096a7004fa480303de66c000c083da2100018c80180349d4007e0809887001800801208130190004d48002080f21b0001a8807e044354001c0801367147354805602c648002832f418003808009ef00e128801c01a10001080d97d0005089581001663efa6c003e08029830309e883b40801db3000aa081e08baf6000cc0e3218000408004190153c0800e31e6f400060f0ad8000410449000120840ceb00012c800c0850daf00033c806008000bf0150fc80961140d8005a0808d0b00ad4c802a08053ab003de080501d9fc0009a83bdf40006080128f00ff00802c26133800229a773c00ae05740800801c5ea800ea0d7234001c0802fb3002304833c6d3ecc0086,
  0x800139010b30800e02553400280802c23003aec80420800cfb0a0c80800c080430f003d38800c080010d080013312a29100b0080f96100037080340ca3f800200817497000878802408000e308001f701e50100280808065000ff080080661600006800dd4001002e4dc00fe29aa78000a3d5894008c18fcac001026d324001425149400520800823008d608056080080f010dcc801688105802b20802069000a1482fc13771c001c080007fac2a5c80840885369000024807220725802d299cf1400220873c33000060805608000b3041d348004a37544002c9227e40052651210002036b770000c9705e80028083c6fb0000d880420b9a3c00080da51c006686738800540801ca505c14080188c81f0000c080009d040e98802208005d500356480180802a1d01ff8c802a080006104b0f0800c08010fd1935788074080017fb61d1081c20890d4054c,
  0x8004810bd5c480020800d1f0020c08028086ceef000030801e1aa54c0002c14ab001900257d000fe0802ecd002fd480820c96f0020c0800713072f5880062045b4005208059bd000bb8804a08009a900336483ee080157f11f148805a08296bd000dd4803002b26c0002080016f00f140802803147000440800955001a78800a0801dd702e41c8054080fd85000a748020023b0c00306155a400120800a311769988022725304000e08057e500107880040800a3d114c008084080b08d0001988162080156702433c80c2080010f080062b0142710448d1b9e0000209a90c005a3fb1c800720801a7d00d4148082b2488000080692f0003a08000a3035d548054080018d04e7bc8026080d7db0046d8803a0632f400b42aa83c0012259d28003624b664011611dcd000481237a0005a0804d1b01277c80880800ef900381c801a7dffa800f058c238004c,
  0x41b1a001a407867800080801fa5002ac8801c0800a630507308014080080f0022d880040809ff5007c208014080030504b8388078211778003c0452f000220800233019b6c801a9a6388003603646400280c183c00200881c1900008c808208017e10453a8801e029cac004408003290930648024082d63d00022480c61a9240001208001df0b9bf48262080047f2eb0a8802a04b54c00e60780f8048a080316100159c801805d2040054080008b01f5b4805a080042700cf1880500a9d68007e2ebb2c001602a5d0003e0a2e9c000ad43ac000144dc63800d004fa8800900e8638004a0801b830ac66c8004080050b009a8c8026093e9000300825b31000250802a08000530db844805208001d310af888056068df400040801079001efc807ac5bd3000240801ec7061dc8808e1cc3bc008053f4bc003409bef5300000c8030,
  0x80069d09e1f08014947a9800240821f730013608016d43274000808175490003d4803a08029d70223b08036194d8400260800ed10044488022080128f04c56c80aa596ce00114082c159000118800c084c3f7000160804808001672c8e1080600f75d0017e080010110c284823a01ab2000060802ccf0095ac807814309400064923d80014080bdef0025f080180808231000200814a032a940004054d1400028c8220007e09ce2db0000148018094b2a300002c806c08012d1002254804c089f34023a08284b10003f0811a0800b9913b744820a0316380030080011b013a88804401baa000240805815003c58801e09ec0c0030080153d0856f48030080614b000e74801e0805e07000e60802a67ffc4000608450430002c08066117ca4001c07d364005c0a92a4000408022e508e0ec805408c72350000548074080013d00c3d480960804c7300b0c0822c08001510d1da88324,
  0x5c73000800803e3303e830801c08005030046c8806634ae14008c07cf0400be0afff8003817b8b801c273ecac013802ab5c00e8794ebc008003faac00cc0485540022080023b94af88801e08002ef00ce348048080011b642f6c81160592300114b37ed8019808001bb201b48801208014210015a480120828f310001d0803407d6b8001253ba34001e16354800666bc4fc005c080671f001034800a33b430000c0805c890034c8806c05f520000608006c50155dc802a08000ad129a808068025a500076083083f000084801e27a7580024080095f3912c0806608023f3092e8c839ca043040044045df4002a0225a0001c176bf8001e0a4ebc0042082ca6d0000a880422fe4ac00181b15e4004a08005037f81a08016bbdea40068094834009a07de50036e0d1eac0022,
  0x803a7900481880080800f47001ca8803a080c25300030c80029e3c8000e2029b8c025a5f327800461393a40008080005308003371559cd0018531b7400848e645400041661dc00140a1dbc004c036bf4001808000470399b4806608038e3002a30805a080004f0adb74800e0803c290023608006080021d2a1a0c804803551c001c080c51b0003fc8032087ea910000288054962fc000300800e6b00146082800800e171099e0803c08001cd00ea18812207732c017a08001cf2fd370822e08003a10057ec808408002cf00733c80640855cf700012c8054b993f4004208001e73fdba8802634b31c003608000ef1a8d60800a0800ad9001ac4800608001af211080807212adc400120803f9104b168805a08b98ff00003c803c083784f0001a480e02c76c4003608000830249e0805408007cf002ca88076075f6c006808024c500dcac80400810bb300036c81c20802fd1003168801a080e761001ccc800a,
  0x80018d00991880069c5c3400027b050800ee395a6c00660804a89002640800208024cb0012f4809003ff1c000c13b3d40070080468d001c8c80e4080017f00d41c800e612140009c08013eb02d028807c13d130005408028970a8be8805c08004490d0750834c0803701021b5882ca862254004202ef800024080d7210052f8800c0882d290000608002080093500502480ae09ab40012408000fb08002cf0253c900c081fe28003e022f0c00060815f43002210803425897800260f03d4002a02b178002e08e8cc001a794a98009a084336d00018c81500810bd70044dc804a09c5c5b000010800a08000f1080038b01335d402c281d8c008a08001f34c3510808e0800d87028bfc81220800d850c01d080827129d40344080474b00100c8172032520008c0641c800280802dc7000f18802a3ad9dc005a1be4f000140800e5902d938803008002a13602a88010,
  0x8008ad2a1de0801e08006231f62c48046080038f0b7c788030729a38002a0a6dc400183ee41c035c134654002e08017c9015ea080505187400030080180726c72080040810ba9000318806eb5f56400e20ac33800fe05659c012c4df7040256080531d0362b880500800683003278800a10f11c004e081dd23000288800e100006b532664800c4f2014000a08005d50d8120804208000a301719c801e0803db5053160803cb3521800020801f85004d5c800c080049300cebc80720804025017468805a08074b70051c481aa08001e7080038f023da101b40800eb94f3878804e03de2400029885c8007208a762d0000ac800a0a6260005406a0980090080025904b6a880020845f4f0000d48046083af2d0001088060080026501f338805408008f900e82080440492f8027c080064d1b826082bc02fe38000e08001af00d0c48012080024bd83a8880040807f330002a08080611da00034,
  0xd93c80001808000470618908054344c280014037b8000ca080091d005fdc806208011810516e8814408003551ffee080a00800167abe6a0802a1a306400540e75ac000641c448001e08004eb0043ec8054080285b001fd48230080015d2362c480ca080599901ab8080b40801537003f48803e082d94d000194812c09c0c4013282d620000a158064003e0a66d0001216e74c00c09a3d8c011208a556b00004880560800e2700887c804e08001c92c1bc080a0082984f00090080321e49c4000471a894000808001070800161060d2500761f1718002a143fac00a22a5a00004e0801c0900461480020811ca70000e080fa0a065c0008480ecc023a6c4af80364048ea0001a01b254001808020a1102754806a02b968008008001cf3e37388076087338d00003c800c08018b90164c4801e0807685001398801a08005d500caf4802208332bd0005108008,
  0x4c61800302a0d28006418f7e000724842cc01bc0804e3701c20c800201acc0003602ba44005408af1c0054a9d744005808000953e7f9c8020080a56d00124c802a882f400036392bc400100800347007a348014080014b685e8c809a1cc7880036278e140008080f1e700035c8034069c24003e3d66d8007e08018d104cb1c8126a756d0004208433f70000dc80ea03f35804c2080149f030d848028c52bfc000608009850022f8800c0e33a00144080043f0060d8800812d2b8008841afd800360873f670000cc814c08000d3080019901c985013e0ae396f000008801c08001b15db10080124c17cc00500802b69001a0c802288102800420801d4102edac805408061c90005ac800808f7843000014802a115ee8005a08114c500039480de08b79800546863f00010080467f008a30808608012b5179554800c08083dd0015f48046,
  0x8593d7000048801e9e74bc005a1247e800240800a57001d1080020800abd26e91c80fa08072d700193880567a6144000604cdc0004e080034700465480ba08070bb000490800a07a5ec025a084008005a02bd540004363a740030093e64001a080cdfd0001888034301a10002c08011a7020a6880900804f25000da880700f18d800960c8c1c020a08002570089b881fa080817d00164c80220865ef3000060800208b505100002c801e080023901e920809a0802513001c8c80180800cb900c9fc808409db40300000c80320817551001b708030053c90006008048a10044b0802802082000060801b7300273c809218bf5000300803e87035510803601bc2c000a0317d0005c08040bd000778804208004a9010d9c800c08012fd064cdc80460ec070003e1808b40022081cbe30015f080140800c73004118846c0800dab059d30826a080277300066c80240805d190076a48026,
  0x3aa1c0006ea16f540024906dc40006080399b0007d08072108d8400460803a1500a020809c08038470008e8808a080411100a464800e080919900cba8801218bf14001c0800bf500204c8056bcce300042029fcc00967f1200002a192f4c002a08259ab0008088010080187d007968801e743a9c00de080dd9b0005408026080b3c5000ba480127ef1f0005e080e08f0005c48020086014f0000c480125f635002e008009070706b0832a21f2f400381f231c033a37a028002a0801543038dfc801e01cde8006204fc54001e542108000c080b8b70083508016616b3c00620800107010f608006080025f084304800c08005ab00431c80340802c7706e274802694ea5800129ad0fc001608000b501fc98c05a08005510864848026040dc8033619d3540228164cb40028080015b019efc806e10a690000a0800c0b002244802a,
  0x80026901c5e880660d945c004e07dd70001e08003f582544c80040800bfb023b5c8042081723d000348804813cb180056081516d000344809c080227f0013ac81e40810d2700342c802a0cd48800661e2f3400b4080059f0217ec800c5d1f4400140ba6aef00000480280ce6dc00c20803d2101ebb0800a0564e40092088506f000058808a0801b6b0016c4807807e3ac003c080370300040c815608008bdba7e10815c08184e7000a1880a808006ad04d4b881180801a1103bf888014817630002a9ca0e400a803352c000a0801fe7019fc8808408006d3002eb080020cabbc005e082e4170008d0800e080019901825c8082485b500074082521d0000f8801e08000ef01a954813c0809241004bcc800e08008ad20f7288070080052f18b988801e0811fd10008ac800c0801aad01cc5c80620804e95000460803a388aac000e61d4d000481676c002b008015f7174de082a00898200270,
  0xe25a40058080011b0fc75c80380802f27001e34804e2fb9e8008a071f84003608026dd019328801e0803167006a4c801e080013d9e8000805e297294003c098c42500000c800c08005952297dc8020080363b07324c804c0800551004af4800c080078b00c51c802c080119b00191c801e0803ae100961080280851857000120803c07b88802b80800067214b488002080524300b49481d40846cf700010480220801f0d05f658809e0f66ec0100c2f70c00b65e132000340429a800200800223223a488058080023b15412880f20800da300dc9c800405b7dc004208004d50040f8807e7a5fbc000e02b18001cc825918002c04073000280801d390069c0801408001392b2508800a0b49cc002c084dda10002a48016080030100a08080720804b5901254c847a08004b17e4c9880ba059b8c00f008345c50000b4802672719800040819a6f00210080261f1fe4000c8a8ac40012,
  0x577b5000282aef40005a29becc001433863c0004080428302ec2c80a82ae994006008075e50070ec808408002e7a44e1c811c51f584013008016db088d1c807a08004c102ba98857c11b24000cc080089f003b68800c97897000040802add0156d8804a099ea400540800fa3002c0c8016053e2000a4080006b08000b526a569001008019970221e8801a0640b4001208017d50360208010084a2430000c08006080eb3900201c803c08006c508006cd0031ed002008003770684ec80062f9d70004c080157d07d53880a8082ab8d000b588030080a1b7000bb8802a08001f707e27c8074081c26d000efc800608b0bbd000020803c61aab8001808044d7001e888082081b8030005f4801e328e4800480800e275e52b88054080002b08f640805a04811400ba080132700610882b402381004244d50c8001a080268302020c80040802303002664801e0817701000d50800c024768004a08004811b0b3c8048,
  0x80002b21b628803e088d2c00701064dc00721e8328005c110620002270845c001427125c002e08001cf018d0880aa08000590ad0fc83640e09c40036080043f6acf5080de03129c00440bf5ac002a023d3800228c1c24000e080142f1978e88082080e6ad000954802a428ac0002608016af007c548028080030103c6fc8038080030514fb8480221116f0021e0807c1b0004fc81e00f908c006a02ec20007a080164f016afc800a1040e8000c08001c105d60080380800377494cb0801808008337b272080580800f0d0120f0810408025730ab878816e25523c018608004bd126140802e08128bf00309c803c080af130003b480962bf440001831b6f0000e08052ff000904804803c68c003a08062dd0007b0803c080038f4c4ce880240801ad7024570800208011a7420c5c803a080010d078d0880060747cc003008714c500006c80122b9968008c,
  0xad67801c008e19eb0000188008597ec8000c08013eb024530804c1dfa780068a719b8000a080c25d000234802a35f7c0005408001d30134b88098040fd8001804c9a8001208019970a555cc01e0a88a8004e059614001c0800fb3023364800e0d36880034080058101b60080ae080031300a89c804208000a308001613940210006080004708007eb05141500020800b9338b9d080828c6ba400080808be100a6f4801808324d70001dc801c080004f080058f073465008001d72c00fa080013305cb20806c0800a1f03b568819a1cacec038408044ad02801c816e0fda30003008004cd08005650035f100ca083a29d00054c8006080017f041eb0803e081aec100038c801c085e6c000e8cce60002808005774f12b0808a08014331b276c803205d38800280b34d800240801247001380802a0b4654003e080026b05731080887286a0000e118b44006650352801d4080090001c,
  0x807a5f0019e88258080759700972880a00802db3001db88102080003d08002ef04511500b608010e71d6d0880ee431fac000e021ad000240f3d18003608012970028f480180801e07003fc4802a080e95f000118805e1c506c00c608010871de8f080200803b39000a30806a0809e8f00030c804e0cc72000060800e5d4d2854805472204c0006376920000e25b08c00420be9c000940800e6b0034c8821e04b4dc0024080576d0051a480481593dc004e035908057604535c007e0800c41011980801c30b1a8000808152950002f880641781d0001e08005a781897c807202ae100044055288002e249a7400420701580074080009d08001a5081b0100160800e1d00969c806e08175e1000e78801008007f7009798800e07ad94002e0304200018083e315000150801e09b5ec004405bb44001e0800607006e50800444a1f800bc06c3b004bc,
  0x80241900839c8016049680001a263644001208009a9ac6e68809a09113cb00002480127f84b0000e02bc0400220864751000030802c5ab7b8000a191664000c01c35c000e7c775000480801fa507c2408018462ef0007808000970f512080361591ac0048080002b0bf7ac803601d1580064080050b071910805603802c0078027c04002a080c88100070080a808075d1000f50839c485b18012a080181300291c816a080463d0037d0803611dfec0010567b7c001208003e501c4a080147d43b80084b250d0000a2e5d4400d20854d750000a880121e93cc00781fb8f4003c0800bcb0c31d480380cbdbc00a20808939001108803a6efe5c0048080017f074cac802037fc0c0052cd67100018053ee0000c080136907663880200615b800340205e0004e080197903bab4804e01ee880020,
  0x99ec3d0000188038080e005000488804008001c1080062300f3790152220f6400340be41c005abeae08007e0807d1d000924803e080017f5500c0828008002e30b1540819a084b763000044828cdd3f1c001408262a90000a480040803f59002d9c80200828fb50001048016044328001e08001f7080031d022645008008018d9006554803a080602f00046880480802d4d00ddb88012c6987c001485237c004208325db00008880064093cc001c080099b0185ac800c08cdce100003c805008003fd00959c807208019a300096880040308a0002a080007108007ed02781d003211a3280160022bd800140800c6d0039408016080274d02d0e4801a08001c90800469015d6100ee09c79cf00000c8002080014b08001bb00c081001e19f67c00281fd4fc00984b1204017208032cb00972080021ae264007cd9bbdc0186080883d007db885e801ed9800c0080011b063e88804456540000161b6bf400080803c6b009394800c,
  0x53bdbc00ae0aa8ae500000882e24073fc056208004557d8b6080960803a7900fc6c807a08043ed00b1408016129f0c0012288ab00008080017b180920800a023fdc001408e978f00001480229da9a000900819c81000240807408304790001488022352134000e080121d00302880480804255000f88803c08a82590000d080400802a6d002910800e80623c000c08099af0023ec800603d6d00004c10cf8006e080004f080026b058e5d003a0d8fd802ae085570f00025c84807c6d0c001e1800011270c40800409f9a800ba051c0c00440c75dc00d216ea88007e162914000a080035900478880ae126dec004208002a100b4d880080804e85001498801cb31960003c08000b308001cd0223f9002a12aa7c000c0800053b289fc800e10000672c19e080048922d80024140430004a0800bf50014748058021084000e01ebf000600800577004f108004,
  0x80057706ab60808c0803a150113f8800a0801ee300bdb480240800c8357d614806e0801acf002390802414d598000c136bd000e8081b9fd001aa0800808026d50069d0802808004bd0d8c0080241d1d38001e08008c327a3ec8006553cb0008c02abd80024021c50006c080ab19001ee88022086414d000024800c0801b3b0034d48056ac98b0001608331450000cc80200802ba30009bc809a080006d03fbd0800e0802eeb01666c80c6080e4010011f8810c05169001ce78b9640192080177b0016508398080485500086080421446940004080043f0223d480380adec400060b0218002808014b114d6a880060800a810a6644804a6349d80094080004708000e313d641000202c08c0082123b2800320297ec0022080017b00a8308014064cb8002a61876c00160800d13019968801408471290003408016040f14001e91a538005608079f70027ec807208044c9000ef88042,
  0xab1c5c00261c3160009c0b648800f641261c000a71a108010e08013d9062634806808003a9009b848036080029504c370801c080b71d0012488014080152500bdb080b8044f400006080150b04e26480540801af300255c805a080018d08e9f8800808024df110818803424f5a000b0080003533680080520ceebc001e08001918fca6080fc1d2e180062080d96d005a7482a008119ad00055c81ea080014b2dafb0802c7f3a4800640b5a10001e08029470324fc803c080096b28acc480484ef3cc001405b75c00340881c5f000054803e0665600042080b8bd000154805809c4dfb00000c8050080121f0027bc800c0806f4d0003d48028080d59100210c80bc08001850c568c801003189c000608006df69b400803208010e700e18c80ac080359902697c8006081014b0034c880660800a9901f6bc803208002f52a6778803c0805789010f90802a0f85f4002a9dc2c8070c0800c9137deb08078,
  0x1b376400220895bf7000018801808001cd25cfc880060c8c34000c0a87140026082a4cf00012880166553ec001408159c100051480a808024c5006434801608000f1080018502f5f9000e112e14002209b628002a081012d003e94801801f38c0024086656f00003c803008020e310eccc80500800c9501e13480160804783031fb080784e0840002a080002943c6448048081d8cf0000cc800e092aba3000040803c08223bd0000f8828e0803b2d01a54c80de5cf95000720800869071fcc800a08006d9471f18801e0c8a0c0036080005908003b909fff100440800b23006fb880460a74540072bea4780012080051b03d68c801a0800607008180804c080092500d0c88044080042db466a080c0080003d080044303d4e1028e084f5730000ac801e080245f0007b8800462dd80003cdde788003c085f28100009080240800bb9007ed8805a0800907005e14809c0801ad514aaec80540801f010361bc82ac1bd13400bc08008531725dc807c,
  0x80310300445c803a080134f00252080740f86a8001808ec18000a08001cf59414480061ce618001a08011c5000d0c800c080341300bbcc804c08017d50048fc802408001d30a9014800603ea30003208045f50003d4803c152aac002a0809bdd0008008184080051b1b0198801802ab5800b01133980160ba4998023c100003b593330801c0bf35803120800b23010fd480140bb9a3d00000480520920b8003e081651f00100c803408024af049ecc8008572a04002a08a5d27000040800a080044f0033b480380800eb70019dc801e0803cdd0055008036c59e04009a0802ce90967e08050080128f094cc0801e0facdc000a112950005008002e707ec5080160803a030004ec800e1d59d800f0429698001c0800223080061f008fd1007408020270008688090124ad805d017dec8019208040250004f4800a13fa7000121d7e6400a2080041b01f008803e08051350034248078,
  0x8007c30036fc809c08014bd069e7c8014716e6c00040fa0a4001a080008301fc6080420575fc00302dda5400100801093003414803608002692437508008080079f0154a0805e080bbf7003e7c80300814e61001f5c801e08978710000a880380802581006a88808e10118400f2303fe8011850440802542eda80002a052684015c0821d0f000d6482ee08000bf025d18800c08129dd000280809a08002bd1e4194801808000df08000f1012edd0018080022d08004a9007a35000608099290013e080500f56c0002a0934e7900001480161f4940006609051810000248056080abaf0002f8801c7cee7000200800ae501d8d080040800e59041508800802628800580837ce1000078801808000adc44088803604be040014c1d6a4002a0802033060e5080cc1fffd800467d543405780801a3f03eccc81b40801cf90c9b1c80e604373800e80806bbd011ad880480801d5d015a9880122ce8e40008,
  0x800e1706e118800c098040001e08186250022d4801e0adc88009203ad44002e2fdaf800427fb9e40018156894006e083e31b00026880285335c8015202d0740136066c4803a40817ea9000610800606dccc008e08c3aed000018805010000112ee998c0420801183001ec4800a0822009000090801ab05eac001e08001850b9740801c0800557896fb880b05e9ca8002a080074f0eee1c80125c6410005a22c7bc00160ec6d0001e08ccf0500003c80080806f1700190c80044e5b5c0024080230b0063cc805a3c79800006080337f070e3c80680df4d4007846187c006a08000a76e11e08026133b4c006008000b50291ec805a080055d007660819208002570557bc8046080078d03345080fe08500bd0000d482d607d2a800300802f2700f21880220a428c0048080534b01689c816208009eb0082b080a2080051708514c81c412a33c0064,
  0x243ac02a635594000880800d130024308038cf2bc0020e26262c003e0b77b8006005d4e8001e03aa74001608008e965e5008014080753d0003e8816c060000001e0800a990edf3c80302d9384003c15153c000248aa38000609941c00cc0854de500004c801c080134503f954806e08003d7009110802e01be940006080028726917880420800dab020f1c80022d4fc0013c1d5bd80014082d22f0001a08034097f68001208010c900114c806e080119b27bf08819e080477100754c801c08007370340bc802c18daa400300bc655d0000048016080cf7900156080ec080357101d3a881440800445afaf80834e0ad05c0072077f0000d008001a340842080300b4f00002a85506c00c82d18a4001208002bd0f02088064b99970001465f018007c08003f1abae90804e0804997001074800608003590b32f88018080038b6495a88030,
  0x80db31006f20800a18ad4c0032105968005e07cb5400560bdc80013e347b340066080003d04358880dc715080004a0800565032fec804208006110285588276128cec003a0818b35000738800604104c001a461588000a0800517004b24800602d168001208001f70237b480060d0ed800360802195009d2c801408009f52f5b4c80049be134004208015670074588032a848f4002a0800a57ce39208070081053d005940814601f7ec04fc0804c1b02040c800805336c0010220fbc002c0800151080031301a4ed002435b804001602ea40000808004270e6b30800ad85c4c003e9709a0000a08005953629dc80a8080004f85d064802408006d3106adc81d408082bd00057c80ba1f7e6800c80801ec100ac18800a080158f219cb4802008006f1863a44802a080a9b1000520803001c840007008001cf0800581010f21009e3df7d4007c27138c0050,
  0x80033b0475bc8042140b3800c203c8e400040aae7d700000c80c603f840005a080033758b6b48002081d12b0009c8803a08003a9080046300989500d20801af3010d1080987910c003ca03b28c006001ce54000208012410015688004080f2a7003420804e080009501a4548012080005307b66080f023ab400014080038b00903880840800e171020d08088080050900c78080660800a2102bd0480020801ca50013f080420dff6c000a080c6a10023e8804a6da96c00120800257013e2080040802359030b2880b0080014b00c2d880481668e80058080924700601880c60803a6300093c802a0208c80012080d94f0017648066080d247007e188014080047f0472c08012764f0c000c5c93ec00220800cb50033c0807e08004c10199ec80a203330000440811fc90000c882ec08012971d1360806ed7377c00520805b0f002760802a692e44003e0805b67000490800a083af370001bc804409b9d8700001c802a,
  0x327ac800a41ecf7000ba3c167c0018081266700028c80dc080139d00365482a89e494c00060817c6500024880042343f000b604c1ec0028080246b000804802644132800d00820a01000e88801408016e10b98c0802a0800b7b001d8c808e210270001201c02c007e106ef000020684d400d00275340002080c3bf005bb8804805b3b8003c5a268000240800cf1002ea8807e06fca4001c0800185015cb48014080007f080011531117500241af704004c642b640042b781a8014401a7300012039654025a0809df10082b8833a08556910000b4801808002ef008bbc801a080733d0008c080902fae20004eb85c3400588ccf1c002008042230015bc80300814a9700035c8022070110008a04467c002604ff10003a08031210820a4804a080109102a12880b4281f6000d02e2480000e08470170001dc8004,
  0x8093b50046a080280800313011df0807208012df1835c48080080015108e70c80d20806929015f88803a08009fd002f1c803c0831a570008ac800c2156ac001e0800241080036d00652900241e4f8000200803161033040800c19fcb8000a2a651c001a08cda0001e0808b93002c0c80fa097dd0021e08019b5081f4c85820904c45000050807c0802113006468801e080241901479c800e04ca60003c13902800060b407c00640803c2903acbc80120807e6b000d508024080094f002f2880de0802665097be4803e399350002e080048b5fab1c80143696a400040820a3b00129c800208004cd034be08018038f500010092cd0007e0805cc900201c801e08003711ccb18800c081b6a3000900803c8c5ea8000601f5fc007808002830996fc800626f280006002db4000122d6a740188080014b024f2c82f2336a98004e080095507aeec803c0801b590dbe1c803c08f21850000548042,
  0x801da5005f60804c080ec1b000168801408033b903f020816c0804dd7000918805a02a9b4016e01bcd8005aa467e400d4080047f0031fc80060804859000d30803404eb88014c09f122700001081b604075400d00803d0d002e4480180802fab0148bc8048044f640068ad2edc0028080759100903c802c0801c4f11cc9c800a0800d6900b088804408000e3080032904ec51003608001b101e02c801841571400b4080824f0005d480600801c130354ec813c080283f0035ac825a08007f738104080a008018710f2e80806c080300100d098807208065f3002664806e24fcf8033433828000240802ac50623b880300808eab01234880660814db50000b4806c08000a7140afc80140808c6f004b4c8048b43d7c000a080fc65000618801e080652101f194805c8bb13c004202d3b000cc08174800124fbc1c0084732c2c002a4b1808000aaa1b040086080188f006ad88078080769f0003288174,
  0x80f193000a5c801e080089f0054c0802c030a180096062ce401b4099744010e030bb801be0800fa1148fac800473bfb4004402cee400ba080626500f38880820830ac0048063dbc02ca08000ef080074b011bb1001e136434006c08044a100b0c48006080bdcd000ed080021370a4001c0800b1100c234806e0804a0f00a6288010082238700094880085226e800a207a5fc000408325c90006fc803808007570049dc825c0801f9108cd2480e0cc430c003c05c024009c0800a1339c10480102f7b9400360acc9800685760f800120800f470031c4805408004cf2e74ac801e08020a10007a08046024834005406696c000c08017e101674c8026025d9800845925400310080026509ed608032080454100065c80100ca6d4004a8add780024901dc000160800fb3392c64803802af5c00163e8578002a080020900b6dc8002,
  0x80006507a4cc803203e2d80012090034006008000e59f8bf48622086a573000150800e0800043040ef4801008058f100057c801a08000970b1bc0803c0800167199df88022081a11d00020480380806c83000e7480120800a8b0944908004cabeb8003e06391c002e92cf70003c080683900304880020c653c0006081f9b5000dd8807c080157f001410803008003a9136050802c080c853001b2880360fe8b4001008868c00f0080097794f7f48008080ca9d0001dc813e0555a000cc01bb3805740562200072aadccc004a02a8680016079eb400543ede34001208018c100c750808008c7a6900005080040a28e80008037418006a0801a17002cdc80020800d3d09fb008012b79214001e080024b00e320800408004bd0040688006cb796c000c080015ba06734801251291000e03ff8b00030089170001c081a0990003d8805047db08002e,
  0x597ff00020dabf1000183cb3c0000a01d6f40024080064d03ee2c8048097d9fb00002480020801c8b00d970801805fba00064080006102bf68812c08000df028f8081501d6d6003e408006a301f1588360ae90d800320ba56c001218cbb00012080015b08ec248016084e5b9000180800c02b248002c08009ef697eb0802e0800e3b0097d4801a0802303014c80801c0801d7101b078803e2c752c001808023c9002e9c809c080065b003e448030080191502465c8024a6b0d4007608012472d9f308056080059510e0c48004080029505988c803211af28001608006a10425dc80d86dcfa4001427455c00040800af100264c8024080028305fdfc80360d9308000e14b37c002a08001610d0138805a08003a104630c8048d1132c006689f1c8000608023f304531c8036b9bf00001808000c5133570809008009550a4e90800c1f1548000608019b10039448028,
  0x810b2f0001a4802a312a380044b62100004e673a9c00221617600074087f09d0000b88430080ffa7004d588020080e6d500050880a008001e72779f8801a0805e730129ac80220800e27217920801208000ad08001cd042c0d00960800de51ecf30804808003fd004500800c080502903b928801e080028317c844801a080824300575880040800bdd0153f080ec0801b73006658800c0a2680005a043afc0048085765f000044801808008e90039dc802e05b5f00024080f121001248800c0297f0005c30a25800880804325033e2884d6080480b006afc8004080007f08005d502069500320801181492bb0800a10dbd4003004f8e4002a080bdef002118803e0807fcf004fb480100809b1d002c4c801201f3c8001a08237f7000874804204d71001620800e7d00a8dc8064083cec30000cc806805b124002a0822b6d000c80801801ff1000be6391140038080079f987a4c80ac19c2e40104080214f00d394806a,
  0xcf7e0000638f1fc000e0a03939000008800a1f68540036080048100ce5880a880f688002a080183b02ed04806c3cc42c0096407e5000868dcb14001c080150500c0fc8048241efc004e75d020012e080139d00548c801008004550da3f4847c0800d850cfa348226084be93000360803e42d27c004808007ed0d9214802e08000430800095089dd900023d9ab4003c08040b700599c803a02206800380800f47234a1880b4343b10001208003d1005f0c800608043a903e5008028094db4d000030801e080236b0134f4800608006d300ca68800608048f7026d54805a08072770035e880660800af3880f74803001b77403a208003b94430b8805a08075eb000dd48026043868007c068640000208002cf1dc8dc801c05a75c00507735cc00060b036f5000008804008004691670e881ca08009c7001b94803612465801680842d9d000038808a08029ab00301480e208264f1000e70802a,
  0x8002dd05b3bc80e40800c9d00348c807e0800b23058f08803234fa74004c06a9bc001a08004433750c880185981f8001e0800e95001214804e046f10023a08001d305289481ba080015b1a596882d802afe8007e0218d40042032a88000a0805f63000d1480aa08012b32a2ff0801c08069bb000ee8806c080009d08004270189c1000c092118000208004eb06565c804c0867cf70000b480660f6b4000da01d18c003008001c903bcd480160800805005280804808002e71c419080600800257030c30800c0800db7012d68817608001330266a480120813ecb00170880164c862400425c4f180078116b38001e5ee78c00de0800fef0b4630808408002cf17efc880089f488800120284740108080029345427c815076d75c02e29305c00016024c0c0044080cac30097c48126080678500044080d808038cf00a990804808000293d10808004a81f9800a408009712d2cf08028,
  0x19e80013c3640f8006c376ad0001e08000e508001cf017e75004e08000ef0228a88012081ffc001e0802a5f00e748800208037df00d64c80f495625c0030080248504b78c802608008bd008f2080220800c6d004af4806e0800c2f0020c085220817371000284807e0800ad95cff008012080cc19002b9c800a024f48003e08307bd00070c81aa089133d00002880a8af3f28012611741c004c093fe9b00000c800e951158008807ca58005a080051b11a39c80060800b1504e918800608003a9003da4804e38f910000c08060df000bb88012080008b0800097057b65005427f15c001e0800f6b00831080120802033001fa48032080003b08000490546c90046a3d9dc0054042d5c0210081f6eb001134826c63a7d400100550d400020812e87000c58803a752184002a080081503e850806c02b7b8003808003a91702a88088d7fd48003c0800c0b052260804e08089cf002034804a0800097080010d06fc110052,
  0x1bed8002e0805c2f01154480a808038ff0012b48048080008908000bf606e05001e08001c1009420805cb6efa8002e02937c00027e7958009a08007730059dc81580bc3b2d00000482e00821d33000f9c80cc2be54c016a080240b06777880fa08552fb00012c8050020abc000a0ea6f00002087f45d00011c8030080008b03172c806608001b7080034700b8a1007e08002e3034dcc802810104c002c01d6a40034479bd40050080018520eafc806a080024b0490208026080037101fad4806a08020ff00db008018080457d006a50800206becc00ac0802a89000d448030080092b00ed6c815203de10039c0c15c8001c080000b08002f519d701001e0800f4d028cbc800e080281306ba888046233cc40032081aff5001268803c08000712179c080644823280024031bf00002080116300cc2c804608005ab0649e08032536e7c004e090a60010808016d90c5290807c08cef80006080033b0067ec8086,
  0x8022e1106130827c1a8a08036c07acc0002808074ab005670800e0806415019bdc801e080259d008858801608034bb0004748030325dc4003e08019ed0302f08022b1726c0012c0b05800840800a990184e080421a8d94002608011c326df10800c428948002203336c00120800bb90014d080240800083080015b0301c9003c08089570138f08036080704f00051c800c419c640012080016700b8c8801474a4c000640ddaa8000c08044bf0008a0802408556af000078802608018df032a5c802821dfd4003e08000ad0c6e80819809bad000280807e7d001b0080560803571001cf480a8080119b24940480de080036d4a3e28805e0803085030564801861ceb4009e08007cf05d3e08004080010708001bb00fc49002467c41000304574d0002a03143400020800907005228800603838c00360b542000a214cadc00b2080251900184880840804d8300135081bc08062ff003e8880b0,
  0x80076d08428880800a2195f00000881b40807f63000210806c21673800260803cf7028dd480641a868c000c080025f02c18480084f441c003c7b003400040c64a4000e39340000ba01c33c00180801697003a4c805e02e620000602f424001e08004090084d880ec080118d1a168080e408006850074f8800c09317f50000208042081b97d00008c801803aa24009a1bd9c8003808019cf1cacf880961aaf1401e4103914008408033d30578dc825808639e900003c833c0808f830002348014070234006a2404080014058f00001e0b8eec001c1bed8400060872ea1000180803e395a94007c2df69c001e0800101013b3080080807c6900fc4081382add3000421fc96c000403525c00860b46d2d0000088042083207b0001dc80368801380016023514009804277c000608b28fd000020809a08003470f54cc824e,
  0x2e7bc000c0802d3b0023cc804602f8f8001e06ce3400c617e6e000380833395000070800aa09f14005c08030d101b0448034c0c84c002a08047b1003d088036031af400680b88ec0016020100000608003fb00e13c801804bd1400ce2067280012080008908001190d420500dc40d5740048080050b01910480680803bf50233ec802408e878f00001480280800eed00e84483140803dc9004184806009142c002204ca58003e080085d0e815c806608001c100a8e0800a8fcbd4001e091d769000030802a080b53f000144807e31e0c000662b890c01fa080122b02d38080160801855001b6c8008276e140028262a4c01be35678800400809733001128805650d2d4007208003053dfbe880ea0800611009b84807602a82800f808053b900078880ca0818b9900030c8062080220f03736080100805567033e408024080912700a75880680803865003ff88088,
  0x2bcc8c0078044e8c002a04a790005c24962800100800f5b000f18803805385800103e947800120806fcb000aec800608074e10037688060080038f04f218803c296d00009008003fd0040e080da08017a510ea4c803003406c01ce08040f703a6d0804c127d58008408349210000f080c808000bf0f37008118083632f0004b080da030334002808003050c55d4800608003b304b840801a080025f0800425024d4d0016c7c260003c04507800060802c9f00890480680780040058080442302349c80800802519040f3c80b80804f7b002f04805c02161401ea0801c99087ae081b80a56b1d000010805e0594b4012e0825a450003e8820a068cd4003a080014b00ed3080a80800e8f143100804208012af1a6bbc80240800e6b040f74804a0802b3d012920806a03d8240008723fec007c08165b50016d480a20a7880002c4b9548000a333e94006ebf84a80036,
  0xf842800e81b0918026608028d500370c800408003b97ce03c8014080013706dc9c8006080031d012eb0802e08d7beb00003c8012080062f221e50800e0800c8300153480420801c5503ee308010080a88f0088b0801408895800a001c99800c246c064041a135b900072201d1c0016083e4a1000060801e25cbe4003c01deec001a74c5480066080049d012fec809608020470032c08064080018d013cc8800c08004c119566080920811d31002fe480e412fc4400900a2b3c005824ca5c00cc080410902f67c8054081341d000b1c803615f048001e01f14c00308f0f34001801a30400420800b510e75b880180b6fb8008c08002a1181d60810e1735dc00b808003a9010a94802a0800fb5178e00828a8877dc025808529ed00026c8004080076d0535a4800808000ef28f84c801e10b21800100802aeb00532880060800bb706d2fc800e02a4a00046,
  0x854eef00003c8068078c7c009a0807d3300112880720802cad090a5c801a080051711ac508130080028d0a99b08024b60f28021206e584009a080083311b29081dc0af74d5000008800607c90400040802b6907ab2c80483be5fc0018080877100057c804402521c00d2bee908004c07a5200002080058f05b144805e01e060001412f538040c033360006cc395b8000e0817e5b00203c800a01def8000808001f7016be8800c08003c701f3f0803408001cd05aaf8801205c4fc00300803dc10515f4801208047050022208014ae79a800240801d8906c4f08042080ca69008ad48048074bf4002e0801231002400839006cde0005c08012531bcdb880280c6a680026082033b0001cc805e01a19000267384cc00123eba20003c081ac95002198803002eeb8006408017bf000fc0800208016d904e7dc803c01ca0c00d6094ff80158,
  0x6c854002a11769800600c7d18002808296b100013880ae5ca7a4020677c95002e6080017b080017f05a5c5006c080115f02a0e4804a080166905910880360f754c001e08020650010108010080004f0396f080140803e2301b7b8801c080203302a09080c022fcb0004a9c442c004c1fd184015212fe0000066d127c003408037f30008ac809e0801b59000c70807201dc9c00ac0d5a74000e21dfd800280803af30005e8803608cbad300006c800c2d7f5c056016fbd401260844f29000188805e080061760123c803e02882000361d59f4000602d39800280b1dc8006e087222f00017c8016080166d001a7080126dea5c00a82cf6f4001a80c97800463f9b4c00e408000a71c344c80b61a9608005408017f50545008024026b58004068afa800b607d99c00160800f7f0296a0807e080096b007b54800c,
  0x8000c1042240807e62b77c003201eaa0001c0808495003af8801805290801520807dcb0015a4811802529c001e01c90801b0080116f004848804408000a398198080dc080055710cae881f4080055d1d70e080c00e18e0002e2cdf8400788e9104002c75a6940028080076d06549c8012080028708004cf007b4900a4180000747410080182c30f000cc08006f700513881ce080c34f000a84801019c92c004a0805ba3026518800a0769d4002608023a700a0d8801008af43f000018801a0271c400b208071db001bf080f60803d43000d4481c8080db1d00839480380b6b0c00ac081c7c900009c8002090e38001808025270f2a8880340801d21003cf0802abbc8cc02000800e4b001abc806a1977d8008408012b90017408066ceebfc02b2080035b51ad7080146f0728003601e13c0028082bd1b000bac802c08015430294c4801e0800209155258803c0801727003b208012,
  0x1a714c009a080032b004b48809c08001b70794a0834808076b7000c30807a05c5fc001e080dbeb003460802e05451c0014a141c4004805173400220827ba7000b58800e1062bc000c9f921400720800511016870804e080007f05a7cc802a103a80002207116c003224e79800de070b3400366591d0002408040f9011c38800c099ef000780359e0002a08752c3000164800608001cd08002ef01130100340800b575a67388006bf624400b608253f30000a0803008afb6b00004080180800a21005b1080be0801a23056afc801a080127d007a60804608007eb13476c806e01dde8004204214c006ab86aa0019408011d101a61882ac080358f016e208138036d300058081aef1000180800c080366100160880021d884c00a88a1d6c0070080004903b1248188080229d000b9c80428197a0010809ded0001233e864000a0809f6100e598800c,
  0x1b588800580845bab0000a880060801ad5005d3c80507758f4006a080152933efb880e680206c007808de1a300005c8072d091d8001017c568006c15fb40007e0802c59002c04807a146d10001c0800a63007758805c0b0ea001d808925ff000030814c0802ce1008e18807808002390a6208801007a5f8001e08770d500003c805c08004c127df9c80760806b59000ca880360800097080048104f71d002608006ad04ef5080be0807cdb0002dc8012081f1390000f0805a08001f301d2a4812001fa94004a08001a501152882320e064c001e026c5800328e7b9c0036088a0800180406d800121143c40034080860f005b1480b6089566f00011080280314a000a807c170000c080085100a9988012080010d00ffcc8092061e1000407b52b0038a03003c005004d3cc005a1980c800460411fc000608010e71facd0804e0800119080015d01c8e50044,
  0x8005b3004dfc801e0d8290011a0802225000b5c81980804813005c8c801608005ab9c8940801e71094c003c286b3c0012321c78001e1a8aac005c7f01b400225e61700036083e2490001bc80140801a51002c548046080277f004950800c1810380012334b24004e080018d00a578801e0800443023604805a080dbcb0025f8814c08039ef03215080880802a6b0387608006082140f00075c8008080079f033cc480120465a0006408001671b550880360a911c01160801a6b017d80800c5bba88001203799400888e6b6c001e0800ceb2b2be8811c04ef40006058550000280800c0b681cf081bc150708002683a61c00182cbd24002e9ff420000e0b607400180800f5b0aab24802e08233b3000108834e0436d402600800c5b01307c80220811fb300187880748b69f0009c0800f5301eb3880464d61b40012080b0510003188020,
  0x86de9100008c800c0802dc5000a54806a02a52800c808d0e800040353d00012027024005008000c108000c701663500d60db180033c0d7868034e639c840098694a9c000a02f0580032080045564490c801ca932cc003811d8ec00d20389680054080236b002ed08018088140d000020809608a7fc007e7f9b280018053eb80012080073700323c801608003b9022158800c0800089080009d099ae1007e08082c700830480445bf534000408089ff0099e48074082acf50002748046080007f08001070b86e1003608060d9024e7c8002a9fa5000420800cc702371c80040800a75043f2c801e051fa80050462308002e2377ec002008005ab009fdc80060621e000424e37cc00d8080050b271e4c8078080041986b244800c0773fc00ac65dfb400740d12f402d00215d40288080526d001b7480049bfbbc0006023760004a,
  0x801aff15906c80980800727004f24800a080492b01cb60803608018850162e4801a0803383003980803a07aa0c00fe080a3b70021b081ec0c8cd80186081207700055c80ae08001cf04eef080962d1f64002e08001b117935882c00803635002078802e12ef64001408041ab00037c805898ac6c002608005bf0411b88004449dc00024048288001e08016eb00461480860f71b000540800b570cb9d8805a5e7a44002808086a70138548036081f1a700109880602e531800380806c7d000268807c0951cb700003080cc67bf7800602468e801e2c4d2cc003c0801df5000fdc806c0808911000fc482803a623c01f8087cd9f0000e4812c12c84c000c01c22400080880479000164806c080300101ba6c801213f2e80018442828001207b0d40054337f64000a080001148e1d880a4087bb3b000040801e30e54c0022209c40000608001df09b0c48020,
  0x6fc0c0014080316d0016e4801c080b0ed000f248002174cb00016080474b03e40c8030048d8c008002a1dc00220800af1005ac0801240a7cc0078268cd401041c54940030080320901126480240803517007d44804c327bac008a08cdb23000030807a76046c000425d37c0074080120d00b23480dc06cad4026c080a2b300100483f008da64d00005c801608000d3035bb0800e080290300197c800a0458a000242da1b8007808004551dbde88008080006d7b738880280814c810001088024080076d19c5c080360a9bd1100000c800e0811525000278802e06beec000c083acc003e08001f7025c4880520f5dcc00600814ea5001be4809822c83401021fa7700018080008908000c1aa648100b20804e910018b4804e0800035080022d0afc8100deb64204026c16d92c000a08001f300c2b88042380dcc000c07650c002c03157c000601d2b8003a,
  0x80220903bce4804e0801345000be080342ca8b800081e804800d006c73804460806b2d0009bc80dc0dd73c0002410b00006a0800a21014064802a08000c108000e33d6d89000608028bb002ebc80209249c400dc54e5d400c80801a89035d048034080007105bca4800c080102500afec8018080074520efec800608008ef120cd880540347a000685d94d00010bdc33000684749a0003c61382800488d1d480006080095907687c80588afaec000208002bd2091f8815408002f5123db08032080029302b714800c2e099c002a08009d965d26082d008011d700cec08316080051b01140c802c0801ce1019dcc801e080c919006580800c08006f1003d18803c8d1990002a01b824003a0800e59010ba8802a082830d00006c808a080f787003fc080f202bfcc00600800e17015e74808409c5a4005a049160009a0800e5d00507c805423f7b40018200000d73563c8030,
  0x81a02900018c800eb96db8001008011e70f3618800cc86e500048080113900c000803008070870005a0801e18abb4001808102370001d480a80801b37018d74803c17382c0020071a2c005e9e31f00098044fc0003001dd200004081531d00256880960800bb93925d480060804135006de08018080582701b1b080141c8bd8001015ab180032083f1a50002148046083754d0000a880ae0285fc067e080004708000a31ab7a100c6309cfc005a08000a7c03720802008150fd0000e08010080074b8433c0806e0800607002b34800c08028c101c54c80249b3e04002a080033700ccb0805402be88004208051070394cc803a7d44b00050080153702449080840800ef90a7fa88028080f485000168801408dca1500005080122f34bc0018ce41e4000608338810002b0801605265c000201c760002e080100f0084b4803601bd98007a080016706595c815408000ad0db4a48080,
  0x80007f08000df0495a904200805c4b001ba880080800e6b002248800c0800f7f00cf808040080260b000c00803208005991a9da4804208004190628188018b9e328007e01cb4c002a080074b081008802a954eb400460800c613b29688074080ef270002308034019e480024100003b08000fb054de10002274714005a080383300417880a81a28c8002e06e1e4006e08000e301c460803a116e8c0024081833d002574801e08002a502bc08801ea315a400c20a6cb51000008801caaea1000325f1914007608072e30016e080d407e658043808002f9007f5881b00806a67002a3880d8080a4690068788078080b1110002d8808e0801271004bb4800808856af0001248022086481f0000d88042080a99300042c8038081ce1900007c80ae11b018000a0800329c1691480422ccd3000120804c99020964802a0800185022548802c0801c8102d5e0805e0801a3f1ecb7c800c0a4184000e080018d0ff61080340800a9f0112388012,
  0x85ec90002a628f8c01ca1d4718001c0800b5d01e2d08032080664d005fb480220895db5000018800603177c001e080004308003df108f61000c0800a1f0413b880120801aa70123cc801e470ce800020876bc5000124802a080037727785080220803c170009fc8086b1700000c00803497000b808078256690001817c720000603e57c002e177348021e1e8a140384080753d00257c801609d90800563cdc3c00300800a571667fc8016080003b227130800e0812a4f0002a480360a67f8005e0544bc001208008f90890588048663d68003008001f302bcc8804e1e2f7c00560871837000070815a08007cfdd214c802a025548001e03a1f4003c05f844007a080001f113800802e0800fd90014dc800808058c1000e2c808808004250d47848008081040900016c80820803b2305fd3080a201c7ac024008283a30001a4800e0a1f500088080003d080007114988100cc,
  0x8002230315f0817a0803eff004a94804208001250561d8803647b35c00260803e2900c9408028107f7000c608044bd00044480060807b2b017358802625ff3c006a08043cf0356e8803e3049f40078080078b03b43480540dc0c400ea09ecb0007e1a37c401d4180974029a066a1800c004bed801f814d3f8001008003fd01420880483a22e8001a05284c002818acd400180801e2b000f5480086f77b4002805cb5c000c08012bf334a7c815c08678cb0001a48012128d90007e0806aa3000c9c80300866617000084800208fccd100001080100800e8f5a9e708002082de03000874800a08000fb080011b031c390024080a4750037b0801808002c50224408002083a9ab0001c480401872cc00c20815e47000748806a046cec03d450686c001008003b301056c80063a71900012bc17bc009808001c9089fbc803c0c3a64005e080e8e5003288806c,
  0x802e0d01c26c83d4716ce4002268e17002a0081ae8d000450802c0982e80096083bf7b0002b4809a0a780800060a5306700000c80ba2ceb180042080e159000c6c80020800f0703031080064bf3f40018080d2fb00841480f6080f0c5000268804808003777a67c8800c08016db008420800c0800bf50013b8801008012c10e92c8801810b2580074885130008e096624900000c807a08101f90053008028056af0006208014a1008e04812c080260f0051d48052080052704c5f0808c080214900114880360595e40064bd492c00060801b9d0020e880080805c09009028808a080ac5b0087dc803c08001191d329c80f00e3c9c00cc04a0d401c604b738002c03e6e004200800d2b0041e080040800251030df880425b860c002a080ac4f00528080020802b6d02bbac805a475f48001c134610004e0800065b1e37c8002266c900004052ea800300800e7d008c88800c,
  0x5579c4002608002770a7cf0803008045a300235080e808000c1090b40803814f350000a42feac006802b0dc001c082caa90000b4806e08003d7013358801c08062270002a0805608124ab000494806c08032b70461d4804c03d58400840800d0369f30c80485daf2c000208003b91c4e8880fa0802ddf020afc8044080064902d7dc8454080006706fb1c80360afe180012080010d0555fc80120681f00068080e5a500404080d2080184303e50c800a3ca1280006080173318996c805c08045f5025034806081722c004608012b300ba788038840478005e08016f901299c801e0800e3b002130807e0837bf5000264806c080120d0032c4811a56caa8003087b7780014388780002a080157d00c6748006948860009608011a704b17c801203d51000069b591c002408006df087e9c80960800a6f36d0d080340800e570140588042081760300051c8092081c1d1000ac0807601e1d4009c,
  0x6273c00c80802113000e2487d86d8294000e08019330099508028080077906cc6080480800dcd009630800808001bb00f400803008000ad08001e71c5b61001e04f8bc0076080002f0800101094669001e08038cf023b5c800608000e508003050268b10006094443700003c80182aea0c0006080141b001ba88020027a48004202760400663c269800480222e80076080103f3e03dc800213a0f8001e01dbe400461d283000c008023dd0182d081641d41880012020df402ac70c594010c08033eb0007bc84640c15a4004201e11800040802a5f001920804a080826f0072f4805e0800da30070b08008080116901ce8080282971b0001e080368f03456c804e0800c950288a8802c0800251117200800a0800a571e543c8008080247900530c8070090fa15000024804e3d1ee0000c1607e8005a01f74c00242826b40066080004908000e352a5810012080028100d19480aa0322b800a6,
  0x805b2b0002e880440800d0f051a6082140800fe900607880d2080025f0a03a4810e08004d527b17881bc01ae80001804a07000741ae448003c07343000100801ae30009f0803008089ef0009908008080467902c4208012080f9b900250c8072d4d77801000886e85000048800234ba0c00300845c0d00014c801808038e10004fc806011be34000c080015b080035b01183d008e080019103dfb08014080cf79001778800a0a102e700000c80420504900002080817f000244808a1990b80054080049d061070801c08b0e97000078806c08005d101a1c08608207e50000c08011e70507c880461c197c00740800f5302231c800a4a1c300072080061101b96c803c0593dc00300a497c0008080170f207fc4800403273c0050c6c83c000a080b93b000be8805008005110049d880540800ed50100c0804008000e9080017524ffc100380809bbd006710802e0802975008de4802c0808405001a3c80a0866afc0048,
  0xb8093c0028080012508002090538d5009e09c9c800760800f5b00a2248020080187d0693ac800a0c0a0800c0590d48003c01c80000240803f4101852880180fd398002a6e5bb4004203edf000782af6c000c6934dac00a2080051b05b1d0807208095b7002064803608053f300b82085f0080027704a540800a01d0f400200805c6f00148c803605dd00002e080010f01c14c80200807ef10003bc800a480150001a080028d03658c80180803e57004a448058080092b06d1dc80147179c4008e0829f6500067880b00800139084838800c036880001e08001f707e784805a0802335000b90804608007732467ec80ae08045bb007248801408009551eff8080065076d4003c080aca900017c8034080004907b3e4805c0748cc00b808021f5107f04809008006cd0512c481e6268980005608162df00036480120521f000244d50e80072a168ac00481cb3ac0046,
  0x193e6000e00801fff000c20803408006ad49a238800862f3d8006a0961140036032058005c0a4f3000f0080325d00595080b82fa66000b60800283005b5480340b59740056021a6000fa160d94004a0b8cd800dc08019fd0015608006db1d6400c002d21c002c01d5fc003c0805d17022abc804608a0859000018801408082d5000710805a03bc7400f604dad0000a6edc3c02d8080009d01757c8414371b4c01321af1e000840800fd9220678800a08020470901148012039d20001e081154500141c802019acbc005e4549980068080531d0003f88010080016f0da928801a08046250097cc801697d77800262899ac000c080009d03c18480120e641001120805f11005a84801e08003ad018db0800e1228c400340801e17000b048012080366d00d938c0140edca0002a081ba130004c4805842c0e4002c,
  0x8b8eb8004408002e3507970805a0809fa30014cc802e08000c508000e9040801009c1fdcb800300803a13063dc880cc0805111006e1080f2cc227c03d008001fd02063481520800d8b0057b8802a2f669c0052063210001e08002a500cc6c80922fd2500016080009d080035b08cfdd000e280fa800101aa798000c01f410002a08000ef04112480120801bd10031f88050461df8003a03294c00080801b5500dbac802a0239600054023ba80076080023301fe0c800808002bd00ffdc805a01c318000402a480007e029ff40026135058013c084547b0000c080b00c832001b008265f900010084980800083055df0801e91233400340808ab30004ec80300800b29019a1c801802b6440026080085f08c870801c0804723001698809c080017b013da0801408000d329c1f8802e0800029080015b8780ad005a047ce8000e08029e90c260c804008003add665fc8024080027700c69c8072,
  0x2a891c0120080f41300024c80120806b0f000d9880360292ec00361489e00002091e4c00460800095080048b02cf11002c08366d30000f880a6080004f080006d0f7fbd008a0819b3d0000a88248081e67f00009881f20800043080008306fe8d0034080078d06fb4c802a080038b1a0448801405fa400046805734003608008050a789880d20c404400500408d401d808004cf08004eb009c5501040a8df4001e08021d70185b0805a0bda2400840216a4007008001cd080028d00bcdd000e080015b02b7188036c17254000a267dc80012080490d000a1480364f68a80108080480b00148882be0622140050080d5130004248280ac86cc00200800a9f0018a4800a01ea680060082059f000108801a08037f1003ae4805807ab8c0104029e24008a081412b0003e880120aed04000c0813b4900094c808ec0987000f247cd6400401321ec002c08005b3051d848042080136d061ab080ac,
  0x80003d047c7080120800067457b0c8060cf230401464388c002bc04f308004a0802a6502048c80460802b31005bf880ba08000716050f4815e080417b001298801e080011500d73c803c03f85400360800f6b04581881200800e7510fe5880d20801ad70052ac816e08013df0063f8800a080035f00711c8042080004f0fc48080080a8af00058b3cf40000c080026b006618802a080287506e754801808004fd0adab4802a080dd5f001950800c0803445004758811a48a7ac016e12acc8008c081c055000f5080220802bf301b93c80c208366770001e881aa01dc4401bc0801df90007cc80281b37a4001e0326d000180803ed7001140800c08003f5da73a8800608438bf00003c8026080149f0ea9108016100003b08000970f9ead00f802a7b400ba080b28b00184081c8ad5f70000c40f7a8002408296d10000d08018080654d00e3e0803438e308005608013f302e5a4801c06a704007eba3378001e,
  0x45588000c080263f003090803c0800377019d2881a408223ed0002108122080c395000754804801e674004201c6d80004052f5000ea080123100b55c802c08006fb08bd0c8010080335f00aaac8050080483100089c805a02ff9000a615bd6c01040800f7f02021c802e0800463041a00809840c91000f00801a210f78b0803408018d7071418809208312ad0000dc8082080d3a50001e08014087bd3d00002880640800239080072700b13100540803cc7004a2880682d7d48002208016d300b21480140805215000cac810628ba8001a00800377004c40801208000c112f434804206e94800040800083b4fc90802032fa50003408003b300d15880022094f400d611e63802e41fb730000c080013901fb08809408013571b51308308080090504502080180a595bb000010801ec42f94002239a95000200800083a308b0803a0802d1d0007d480080800ce302687c800a1b073800120804ee9001e5480a2,
  0x80fed7003ce4808a08001510800407024b5900c608005d100942c80200805b2501050480124174880042080020b3345ac8006b54cf800721888340006080e92d005078801803377800241324a000580b09d003f2080bf9300041c8028108924001e080006b080059302a3c1000c080138b006c48806e08000a708000b380852d00160ad820003c080038f023c28800808000fb00f028802a08075d90076c4801e2d6d28000c02c170001e0802f2900630480280800e350654e48014150c1c009cbb0c9c001e02b688000a01e4ec001e0806f4d0007f8805c0803cf1004f4082fa08067cd00031481fe8d385003480b74c00006080008b4bfa64808e081e3b90000d880020cc244002e0800f0d0014288026080a5530024dc802e203a900006090068d00003c803c08000a30635c4805408016970027b48006080039702c358804e3de0e4008c08049e100036480700800419004d1c801420533c000a,
  0x80f7f100074c802a080489b0003e08010193d40000c08007d309b71880021efc4c001c2465dc0048080615b00fccc803c08001150429cc807808001b7311afc8008086041f00022c81660800083080031309c019000808009890e01f8800608002e70d411c804c0817b310000b4841c0800ac1001bac808402d5d400580800a21043b5480800800c735f29cc808241d750000c086db1f0000a881b601fc5c0036030180001a0800c410134fc802a08012af3fd708802a088e77100001c801008039250057e48062080059500c64080460238bc001a0804e1d012d0080900575e0001808043cf0007708006a9c174005e0801c1905821880440803e0001c4f0cc8009c0e50500050080035b01b7d08226032c340090085345f0000848018036da4007a0801a110138408022764de4007a08000b501aba8805e08480a90000848008080dca9000374801e01b980002a08a061500004c813c080019911b1c481ec,
  0x87888f000044801e150d480030aae798001007c2d8004246545c00262116e8000c080ffc7000170805e080125300197480540219b4002408dc5400500803af306ff148040080a44d000c548204085b51f000114810a08106bd001468800a021384002c080032b19ee14802201e9a8001a0803df300092c8034025044003602ee9003c6080015109d8b482a2080041920408080300342e00006253d8c002a0802cef0b6e40801e15499c00040c252c00547b947401140800ad92e49948006089760000e08038d500436480360808f3f000908805253613c0008026524005e0800709007158804439e72000282c817000de06d3ec002a080037100a2c0807402906801de0722640068080042d00805481200577c403f40815c1900011480d4089d7930000f4801282c6a800583426780030024dc8004a,
  0x80052f4a9910801e01edec0002254590000a0800515aa5f8c802a29f5f800264243ac001c0846f3f00006c80b479c86c001817a0cc01b0068b7401400830b2100092c803a080577d031cf8800808005e7004a3883420835a01000194812a080096b00ff90807a080040900f28c809a01e1c80020080045d03c2a8805e80f39400bc0f3014001e080047f47c1f8809c08001a30979c0802e08049ab01035c801808016d909cd5c801e12a4280006080312d009a14801ea0e4b000380814c230006408028412cb0018804e0e0003c082914d00026880285b9ff8000208001cd36d07c80188e50dc008e080026b03496880360b562c0006080692f00933080f808004250054a080b8c0a7d0046a08004cf0133b48280543a2c000808006c5053b4c801e080022d978830803c08051250013d8801808018f5003118800a08000bf1f90d4804aa98c8000e8080016f03c0f0800e,
  0x80098f170e3c800646869800160375b4000c08792cd000024801e08000ad08001fd02ce3900260206840072b24b7803b40800833460850837808026590051e080460800af132184c80e608004b1010658802a08004813d02748006082ea0300008880248504e0005802ef50006008243b3000150801801ecc00062041bf40070080020b028ecc80ba026838000c07f53000089570800016080093503465c803608005293ce0288006080003b08002770ad37d005408010fd0624fc800e08027530930988040502bd8000808009770023c8803615892400a80803f7901c1fc802403b6ec004c0807e9d003fcc8008080141b16a44c8070d28694019e083aa290000c0826671f2e4029a081403500044081861b9b5c008413f2f4000403c2c4000e0806b410046d8800c03197000520800823001c14804402006c00280800841044d548002086030000a0803b39034b6c8006,
  0x3bb93800a246ece403cc080d77b000174808673d170000408000e50183d88002081087d0010dc801c05e53c0008080172300dffc8018080351d0017ec80221115880048ad6808000218a9cc005808826bb00012c800e0804729004258802422f2e000040805f3b00e23880620806fbb00ea14800c082b439000a848090080015d08001670103f501300407dc011a02dd3801641ef50000180809acf0008b080182360600060d3f3a000064897fc005a426ee00004a34e3800860847591000224817e08007e1014eb0831e08ba34002a08000b548cd8080aa080058f009f7480523ed558001e0801e4f0d6cec8002080e71f0002388028080148d0128e8801a05a10400040e2014004203ce880002081213f000224802808002090079bc8026080033d020918801208d078100001c80540817423000e548082111108000c9b60100024080074b004a88807a,
  0x80500300062c800c0800977381be4806c0803b890015a4801e3179c80108b99398000408019310146d080420802b8d000a7480540805b4b00168c8002549ac000780800f3100839080224e3ec4007e0804787001ef0801e080006508000d31b13a5004a0808ad10092c080060801369001054809a08091ed00d680809608001a308001c100d31501403abd5400060802ccf000de880040809d5b000540806008000c708001610744010012080972b0050f481883c8a5c04a4bc93d400060a2c68006a080060d084fe4801e08003054f7ec88036083ea4d000054801e080049301df4080cc0e7eb8005008004075b9e68802408000d331e8c080720804289018634807c08534410000fc801208019150443408018080003b76bed0800e61bd64005a0307c0002a08000592602b480521000025938448c05a080045d1c095c805609c8a85000008800c08015d7094bb0804008007cf00561080248b1d48000c0801afb00ec10801e080ed0700048c816a0ae7a00394,
  0x8019cf0009d8800c02a45000020808c530063348058080064dc3e2d4806e080021d044ba0812a08002870f300c80900800d2d3b6d6c805a08006a13c3c48807e0845af900012c81ac0255a400060809a7f0019a8800a080eee10002ac803c094cd4002c0728d400420804b25015cb0810014cfd000a2043a3401b8080763f00392c807608039dd000a50821608025bd059ab480aa13f210001e1dde3c0036035d380004165960005002d1000030080049d0046a080540800b1505f18880880816ecd00043880d40805123000ac0806401c4b800264833ac001c16d28c002008006551307a4804e08009fd65f9688154086027d00009080aa0938f9100003481fe9099e000fa29aa1400480800f07002184801e08001c101e5a08014082ad1f0004d8801608002ef0b819481b6080df010005a0806c08002691382b8813a0774140132069c5000340802e3701fc988096d4c5ec0014,
  0x80033b0f859880180804dcf00109880e4080119b05511080060806b0500242480a4080032900b56c800cda1d2400300800b2900235c80b20800a85a9b5a0804e080842500af7480a419b6dc00d0080111500369c832c0801c810027bc8156083bd8019ec4b85c00b472b134005208001e702b11080200800469023650806c0800293011fa8805e234834002c10dfbc004008a637f0000248026080013d08002810908f9001cb6eaa0002a080011b030ffc800e080394d000530803a1de53c002412ca5c000c0800097024b9480669492f000740394480022034bcc075608004251ba878801215eacc00381849fc005e0374b8001e0400bc002c0bdb9c000c080035f0fec1480600800aed00157c8054079304005808e7e3300006c806e08073c900a3d880a808003b389a328801c08000490c0f00801e0869acf0001ec80720800bfb05c520801a0800b7b297b2c801608314a1000780803c,
  0x95b467000024809008041bf040fa4805a08074a7003e70809013437000262d8a34000c08003fb011104800a08025730224888024083a7b7000150804808000e3014dc080482657d0000801d560008203bcf4002c08064c90058c4805e08039af000b28810e0aec6c011003c67c00341356e4003e555908008208028f700d20c809e08e6580058086a181000168803ec834740028080094d01004480620802b3f000e38821003ae880234033e60001008467890000c0807408003e507004880068b34cc00845aaf8400d2031c6000480806fa30003b080040f02e800180800107058a58806206d54c00164cfa8800420805a3b00aac48048080137b21528c805a09b820000c080004f1e7fc8806203fafc010c0811299002f34800c3543b4008a13ba80003e2cd1ac004002b89c000608007cd018588803008006830800821002e090048,
  0xb02cec00260d97e0000a1c791c005a27f5b80026a2c0ec01480823b7b00042c80501e829403f61a55b0000c308f98005e08c9e5700005480200800cbb0e26e480b208245c30001f88020080a1530002a882460800cb501f2bc8076106bc00050080122b38b8a0802208000890c9e4c80126a9ba8003c0e2140000236a454000a6a972800320801741010d5480300801b3112773c804c09c58b700000c80b4084f3750000cc80fe0316a8003a0801597007404800e08003b96638c8801c08008290433e080de3169d40072080319905538081400800e091fc300847a0800347009bcc805e1c7670019a51cf1c0024b622ec00060893c8000a0800133012d2c800c08038d70320048062080059f018bc8805a0800287252434801608006d9c6e44881ac17be20002802391000089a0e40004808002f90075d08022080060746734c804e5eccb00066,
  0x8000610289b08014080006d5cea68804632b464002a01fc680024034d40000608196b70010ec8006080a001000168801207ef0c001a059390009c08002514b8f98803a08dfe403602716d40012080ff07002940802a080309500603c80060800053037c208002080067900779c801e08001750136a0800c08022b70e3a888082a345ec00120809c01009f6080a20800a8502913c80d8080035b0494dc80385e6d6c000a1fb4380056083455b0000dc80180b513c0042080770300c0588016032964004408021a10023b48108021fec004c080009708000a701e8ad000808079c900086c80d60811069000b70811001ae7001f808002e3032720818c03d8280028080399b000cd880a82a6a3800b0088ffb9000128804664a10c00ce08345a700016080460801d7b008d9c809c01a87400a408017a51221c48030024544000a08003b907f0e080a222bb4c0014080010f03c02c8064,
  0x800f47002f7c81e80bf38f900000482380831c850000b480540801d530087cc80a8164904001e080049d08004bd003829005c4c67c0002808001a33109508006090dbc00025416a0005a080189b003c5c804e01c9d0000c0b16937000008804259f88400280801ecb000f84803ec51bd800281876080134081d953000350800c02fa58000c080150501fac0802e1e11ac039e1bb128028e080015d00cdf4809a08031ff00b868802602e5f40096081d36b0000a0800484bfb80024080bd710002d0800e665a7c004c08000250685ec80500206d400a00800be900a62c806802e8d4007c0a3fa40020bc1664000408008510f948c8006080452b0153608012080024b0cefac807e80b440006801cf9000a244f62400125f676800f6080a21300065c8024080d1d7004a24816cc5633402a815374c01f20814b5b000188800a081929b00096c8012,
  0x81b383000394813606a35002d6b64ef400302cfba4000801bf1c003a08007cf013620801a0a89ac001e8739b0000a2a30840026819230005808004cd222ea080540830d6100031880862dba5c01f808021e9003bfc8330052d840060d9c93c000405c214002c1ce95c00b40610ac0088082487d000084803208004c703dd2082e001a160003c79702800081217780012080163d019514800a0bdba0005a080085f0279fc802a036b580030080095903f138803c10000074950c0801402c218000408001510c2df0803897b760003a05637c000c210e1c014a0801efd00078081ec391ff8024ccec250004a0818a91000ebc80241c460c000a08000b30a9ce080960b2944000208054b3003830800c0c67d80018446d98000c08019ab132b30804608000e508002a102ad8d0086082e1230001288046,
  0x80576d0051888178080009508003290bf2c901402e0f880004080cfa900033080aa150dcc00280804609004584826a42e2f801bc06ee800044080872b0014f880064204e4001892aa24006608006411172b0804604809c00240e3ea4000c396d14003208015bb00d5a080100b238000200801f91001040800a08329990006548026080091d0594a0806a0800b1160218485100804a23001a0480325ced38001210a65c00f002437c002a08000a7039350805e15f51c009c0800fa301854c800202d96800060ea28c000608053990323608024d2255800301f63b8000408008db02ea70800c080170f00b4a8805008021d7048d488180111d78012c1a9260002e08035dd026a3c80360804f09005748800603b5a4004e3084300044080980900af288156080007103d19c807608000ad195ff0801e08002652c8b848012082e20d000810803c4737d8006e,
  0x2f85400340802a010061a4801e080092f082638802623355402a02b6fe405b821a7740046080303b00d260801e1ec0fc0024080795d00039c806e639f80001c080064d064818801a301e64001602d9d8001e11ad8c004e080012511db708048080007f020580804496bb4800460800071080009d08d085006001c6a4006020b50c000202fe78003011ff08002a08051a7031afc804c5ddf740038080a993000374811e8f27d000080237a0006a0800b7b01497c8044081198d002d4c810e03bea8026208027b902c2748152037f0002140803e87005ec880507a4c08002a035d74004c0805a9501593c800e03889000300806a8701ecb08058080055d005be08090080103910e3008014080227507a5b88058243438000608002e7049b548140080b72900423480164dd87000c6080057700564c806e09c5980016080008305f7e4807a,
  0x88abd70000248014026ccc0010b31b3400060840f4300007880142c4a70000c08009e30029a88016082e15100081c803008002a156d8ac803208723b500014881e62a6bbc004c0800257c0e2a480180800dcd003924804209ea900062080038f1312dc821a080062f00949881740801541002010801a081f3490000ac80160816b770000f0802644a87403d03b555400540298d4002012cadc001e0800d2b20fa80805408010c9001858801c080556f000ba080240800a930a9488801e21171c002c08047b100112c80060654e80036da89c4001e080008909d1f0805a08038b700128c806a081ec550018a8808c08017bf001210800c08004d500f9388030080069dc1bec8805408011fb002470805808044a101b120802c08021fb002ba88154080e1cb0004e0801a08009774f92648048026224001c0800a970303cc80320350c00022080017b01e114800e08000e30b3720807c0653e8002408124ab001920804a,
  0x80616f0018ec820a27ac58007e04d32c00100801bc5005a6c804e785b50003008048790008708072080b60900027c8080080094f01134480960d742000100dc440000605901c003008018a70034ec808a0800d2d001a40800c5a1368006001c8a8002a36f9fc00180800551070f2c80240820345000ec4808409ac0ff00000c806208045050009b080960800bf54975b48028080052716245c800c04845c0002073ec800422eb6d4003408001e7080021d0871bd00383689b400284c014c00d238c8c80048080178d09b028809608000e3262cbc802c08003590b37ac807c0470c4001a08013bb01d378802e0800089080013703fcb5002a065b38004805650800368c57c40018080bfad001a94806e0800a390eb51080520800f0b13e60c81980800223185094843a08056230009e881087a4de8011a080148d029e3c81cc04464c000e08699070000708004080a9df000198801e,
  0x84d35100003c80080329fc00160801a7b02cbc8808682f5f4002801fe240012083c7510006a88012080047f0182f48018055aac00546d1c040038989ac40040080049350589c803c08007f701c5248020098047b000014800c5caeb4000a0809e27000978803c080006708001f3031e31000816e4a000ae6b80f4020e713ec8059408003b9b6a18080020337840022083af99000138802628ab4c00609c3db40064080022365b11c8126080033708004a30150a9000217a934002e09409800140c73d00030080018d00c2908016080031d145a648054080bbdb000c9c8030080118101d4b480140ad7bc003c76c9dc00d803c584009acc9f1800b60d40cc01aa0801f0d007aa8800c0806f790003a0803a8c364c00120296b8000222d9a4003a82377000b40f3d38001a0a64bc006a273c6001d00801525006f808132,
  0x945e800e801ced800a80806317000438826601ca140006080089f00e6f08036057a4c0058080307d00633c802a08000c508004bd045ea100060800025121a4c803e15e94800c00800a7b001d088010698d18002a080008b0fb67c807a0803be3002e70852609a388100000c800808031d50012ac805468f944001c2148e4000c02ad5c002c04de24002e9f2e6800740804fdb024a40803c080021d07cb2880ee0729cc00eca8d8dc009c46ae4c0036080080f009b308018a30e400004080ba7d00079880800807d33001658805e0809c2b000984805a062b0800083ceca8000a0810dc50005f4803008003e50095c4801e08019310d2ca8806e080098f105964801606e880002408006df009438801e0803bff0003e48060080016106bc3480500803ae500430c862a05d0b802400804561006d48805408023950007a0800c233788003c080006108000e3103d91000608000fb0a03848028,
  0x8037010184e0800c080aa5d001158806208030e5001c7c802420b7a40060167d94003408009e30097bc8476081284d00032883ee0803509029e8c80020818d3100056880240806367001880802861e6f00014080049303e8b8801808c4385000038806c042400001679eb6401520803c65013330800a07b804000806ebdc000408623b900005480021df900002e03645c00260800fb3028568800c08000717be6c0800a080184900bb4480a80800c6d73a37c801e08bb8a9000060803246cad400222e1c5802360844dc00a60895ee10000c08120694e0000201a80c0002e080571f013a4c80bc0801279001f8480348837f402b40de2540160a3fb54009e08014cb075ce0800626089c001004f74c00080808fb900725c802e080dd6f0021a88086086f2e100011c802805ee9c000808017b30072ec80300806065000ae4800c02c434003008002cf07a52480de,
  0x35391c0036081b65f000c78808c034cd00066081f59d00049c805e19cfc800620825e4100028480ee08049ab00313881a408013eb000d2080bc0a246ef00000880280b1f18001a080210d00266c80d05c697c01b808005cf38c2c4800a42ba00001a1bbb6c00060daec0003633fc04000c09305f700001480722f67f8003617e25c0060080003b08003050e514500420804789003278800a080285b00111c800e082c88000a08002e339abb4801a081eb0f000230803a2f9394001e08026cb0028808038061af000361d8c1c003408000df037c4480e408092d70009e480f00514ec04446d9df4002c1579ac0018080006b076eac8048080147107a15c80160801b3702a9a88078c6f0a800200f4dd80022080715101d1e4806e0800b5d6fe518801e09cb0c00180f08bc0006080b9ef000400800c080a597001888801e08104210002e480281a250c013e,
  0x81a3b900027c80061f1fd00036080079f0020c480124d0ca000300800065080008b18ee8100f0080002950bfe08054080d4e1002bf88018081ede1000798802408000ad0800133103981004e0800a990149ac802008aeb2f000074802ea45d58004423a1c00006201184009a080141b00918080201a3740030608084650026e4810c08172a900069c803e11e460007808012b90b1cd0802e078f3c0096080009577b668805a34c0ec001408b5bd7000014802a06c068000c0807735019a2080040804e9b0044288018082556b000d68810e14efbc03e60802501001cc0800a1597bc004a080355101bda880408abd78002c25fc4000160800107080015b018cb5002c08039bb001444805208052c3001d88806c08000e903c540818c0800a750015a8820407ba200014080010103455880360800551cac3dc80362491a0001008000b50273008072080007f0eca0c805612a73000900803d1f0017b0801808001f3181f608106,
  0x80368f004c28801c24612000540279a800140827b000180802507023060805414cb78000c2afd60008808001190800151218e51001e1d9124014a0803c5b0003c0804a083791900016c809a08000610d678881e209ab4b1000014800a08003c708d360806c592ed8001e0241d400481a3a24004a0802a2f0021588004080065537ad60805008004d5034340801612b4fc003008006170046a480860803b21002b18805208007c303326480241c0f5c003e26fec000ba590e9c000429874c0012021de000b6144d5400b2688ad0013a080328d00d69481c203857801980800b991a4ef881c808008e9001fa880ea15425c01029a9ac00004080fb2f000858804e06213c0002080aa8300521880220b0afc0078952494001e0801ab90026b8804a080fc730002ec802a08001df08004c701dd41004c2fd168004e080011904944c805408000b308002dd01542d0174,
  0x2ddbc0006208005950a8afc80840825cc7000e6c80c63b40e8020a527924057027ea640010080012507d514800c0805803002dfc804e0801f010023a0803c08004e1038658801208001a301212c80187edd7c0044080c0910075bc80a00803f3b0070bc8044080058f1c363c8034082b4c3000744800804de6c000cbbd3840034080f8e7005304805a080210d000918806e080efb300089c80347f6ddc0014080163d223dfc80240800761722dec8034068c94001e28bf00005608e9e5b00001c805e95fec8006c0378c0004e080990d00140480180800be10839ac807a05f9000006033cd400280f288c009001c5cc0036080de4f0052688458769148004e0bb1a9d000004805413132400281c9d4c00140564c4003408000c1199824808a08001b1080025f01845100da080006d0800265037a3d009ab5ada801b8081f9430014988058080a6ab00049880421052dc0086,
  0x8000ad230450800a6587dc0078110a84005a08003df01c2a8804808001670414188036082e02b00081c8032080017f059918802801b7c800d408012b3006400800c0800c2f0b13988046080026b80bc748006080daf50006f080484ffec000900800a8b8111a080620801ef701bab480c4156f24033008005c9005364825e044e08024c71c6a0000611bfa400620a4caeb00001080660821dbb00020c80060800257010c48808e08033d3063bac803008000d30289ec80180800c110029348044c3cf8c001c031efc0014085dddf000064801834877c001e065b880006094c13d000014802a08249e9000958803c08030fb0009a0801e2f3d1400160801c27005e08804a08f464003c02800400061d4fe0001010c980000e08002ef65cbac8072bd5080001813e9b0005a08002a501bdc4803408174d1000cb4807216ba50003e080181d03cb2c80ac15c384001e,
  0x80d21f005eb48004080279d0008dc806e0800d0f031d6881180801675000e288012080051b003714800205df10002808040df00264080022ce15c00060800cbb1231d080400801597005df08032080121f466bec809408054530128dc803208010210633408030082eb110000a080ac080253d005808817401f6200024087f1c900007880200800cb53f1b08811a08006ad0034c4807c0803ec3001c4480025674a80034080002b052b00801408025f70009f8802a0800ceb1b80d48060080c45500193c80540822e5b00082c8042084eb17000118807008250e70000a880380802ce1000ff881f00a93980194080540007256d53c006a08002e7010c68802c9aaad000280802e03084ba0801e1adb04009e08001c100a348830604693c003aaed668000675d9a400428d47e800261a60fc0006083fe09000100805403e60800de080014b080040f02c4a500460800af3077af080685dc2c00016080124707a88c8002,
  0xc84a94001e08006cd0083088006025f6c003408079010003e4801a08059030009a08010802080006008000e50155408018080b8190007b0805a0aa2d5f00000c8018153054000208010030091788046080003b08000c10f48e5006889b1e40028086ef8f00002480380802f6f0006a4836695a4c0028e03bb1c001c08062a50032ac8024118e6c0006081dcc5000cd8806cb2d1c0002a08039eb03c9e480680816169000904800a080009708000c50182890048081e6e300061880089c0a4800040800d3d1c15e080620819ec500094c800a0801f7b094188802604684c005205953800a210083c002a03f900004e06984c001409facc002827381c00b0080dc0d0001b4804c961b24001e01e978009e08013ed01f7bc80ac0840f9100051c80ba08000950800397069ff1002006e470011e08159cb00020484da3d3380004408c188003c863d80004008007b50e5e00801a,
  0x801af3038b08804a35ef24014a0886f570000d082b00805f5d000ed081dc0c76a80004121f500042032754000c26a624005a080022dc6714080320816123000884801205028800460800ab50034d4800608032d1066660807408526fd0000c8803416d0700008080011b030ac080909abf20009c08024df0577d880280800c11080778808c07e4000052080fabb00228c802a14e36800564bdcb40018093214001e080052f02095080a81b9560008e0805219000534800608000b501ba088026a7747c00340802acd00eb148036080151113075880380832e6d0001188066079eac003a50b5180050782fa8001ca653f002640b8b78015e089a2bb00006480b4080005908c0b4802a08004c7003b5082620c387c0260080030500fd0c801e080018d00aeb0807808000d32d3b608004080980b005e98802c081f7870000808004081cf2b000c18805c080d98b004940801e,
  0x8094c30093fc8006080011908004bd00e10100120802aeb00e514800e087db49000040803408312c50001c88006a0878c001e08003fb11a990800208009e30703cc8028080023309161480022746a8007c0800043d3b3c0808c080c685000d5881800fd50800160751ec00a40ba82fb000004800608023f3013528806a42156c00620a23f01000010801008006fdd961d080ba08014590d497c803608004930225f083c68ffbec025203b2200026096284000c08008cb0074b4803c26305c0036082b2d90006e8800c19fa000052080d1b1000edc8012080080f7cb438801e083e8150000b4803e1800011799d8080880811bd5001cb0801a0833b630000ac80ea0e0ab80072398134000a08026ad00741080020806c6700040c80300c129a500000480063844000060080015108001d3029141003a05474400080800f9501b0448094080496d015834800e08543370000388012080010d080025f01183d006c0800aa937c00480220fe6e80030,
  0x19f780378020438002205a09c0042080163303db00800c2800003654898801408004cd9d8dc080280800097040bf0803620915400180d74cc001e21a248014636d6f4001e080ab7300079080a0080021d0800277010e910062080026b0bfaec801009ee7400366efc4000481917f00006080281b00074480480ec0dc001a098360000a0800a930113f4800c09284bf00003c8020146cec022e9b255800b4247250004008013f306a53081e802a5e000767666140012073bf000d297e1d400ea646458001419a290000c6306b8000a119a3c0024aa6b440018,
]

theorem S0 : RSFrame.seg 52999641000000 52999641997664 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100514410415155500514451514551051454511455555555555555411555555451455555455555555555455555551455455455555555555455455454550555451455515551555555551451555555555555555555555555555555451555551455555555555555555555555555555555555555515555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555554455555555555555555555555555551555555555555555555555551555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999640991808 0x0 D0 8170 = true := by decide +kernel

theorem F : RSFrame.finOK 52999641000000 52999642000000 52999641997664 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100514410415155500514451514551051454511455555555555555411555555451455555455555555555455555551455455455555555555455455454550555451455515551555555551451555555555555555555555555555555451555551455555555555555555555555555555555555555515555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555554455555555555555555555555555551555555555555555555555551555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999641 * 1000000 ≤ n → n < 52999642 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999641000000 52999640991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999641 <= b) (hhi : b < 52999642) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999641 52999642 RSData.cov b hb hlo hhi
