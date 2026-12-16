-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_35_b52999897
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:13:11.543676+00:00
-- url     : https://prove2.me/submissions/34638280-9f5b-4838-9df9-db2a2c6cd0c8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999897. Every even n in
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
  0x8001b108006a100a711000607983c000e0802353000928803603b11c000c08000a308c2dc8054080011908001cf010ab5001e04ff40004608128a10043ec802a08004270a19a080180800035062370801408015d7236c08806c0802fed00281080483ed520000610561c00cc082864300040c801e0244c0001e08098a7000994801e0482a8002408007eb638800800a1a8bb400020801871002e488058080013307dc58835a5d786c0506076eb8007c08013ed1c5180809c3b7918002408000830ce400803c0800be9a01ec88032080061700f17c8034045c3c00320802db507f6888006080067f05b33c802808f722b00002480242a4df4005a08072070105008050208220005a732b2c002408008db02ab0c80180cb75c0006080f5cf0006688012080006b0ba26c800a0800c9d433a10802c08000c7014968801e25afb4001c08155dd00012c803c0802e9302a33c803e232cf000480800aab29a5609614,
  0xbc31800de08009d900863c8010080becf00024c804a11d68800c60894f4002826154c0032080092300c2d88030081762f001cd88010c8c2c8001a080214106011c80220809017010650801408103e100087880d608199ff0000e48090080055700b2ec829a08017330016988114081102d0002a08092080044f48a79c80960acc100112082d77500051c82ea0800c2f08883880180800f0d0191788004080240b051de0806e08077c500230c8072080012505a4a0801e0cd73c0064080232900141c803202ba18000c080146f016660802208068870024e48002080017b08001e702bfe90016169314000c080056506bed4804a08173e30003808018120e9000241414580016ba1c74008008003712f64dc819c0800755044f3487382b350c0032080257304d6908028565080000608005bf00330c80920a6310004808001391fc040806001c900002e080098500636c800e08002cf1bbcd880880821db70002e88054,
  0x9eec800325462540010080051500704480800831ec10005bc800a0800755009ae0807a3805f4001202c488003c0802443083a10826e1a7804001429b774005208107ab000c7880440abd6000720807255000d3c80a002f7b40146034030003a0800d7900575480862490700100080037104869080960805fe700114c80de0800f29001608818e0822a6b0000f481d8035afc0014045074003604ad98004063d518001a0d7ad400a6060978000c47ead000240800595028db880b40803f5f033ba0814c08004070039f8808a40dbf4002e090528002415225000080800ce300ff4080ae080c8ef0052fc803410b72c006208008ad04c2f884240419700050080fdb7000130802808007ed002e80801e87a6ec00060e8578000e1ba8a401a2080099b046de880c61084ec000e5abf500024d456d80048,
  0x8002418119d880285179f8000c74feb00038080010d04738080040868f4b0000a8801a0ca004004c0687fc001a080fa99001748801208020c30f0aac802246f0b0001408065b90004e88474100000db9cc0081f2080096b427afc80b2d061e800b602236c02340b99df3000004800620b318006c0928000022096832b00000c80064ac2b000020804c0d003fac8022030d380024023fa00012080a7d7000204802a080d321000438807299fd74001208077b90008a0801a6daf14007006a20c001408b89810000148022199da00006088705300003c802c080048101001c80e415fcbc058008000c7080032901b3b5006c08002390709bc80069e08b000180801319001da0800e0801f4b00263c8328080007f0317048008034534002e7f8df800c60867d75000024800c080856f0002c48030640944001a10f01000060269d40036080066507e0988010,
  0x54ffc000e0ace1a5000008802a0800edb56fdec801e457d38001608007b500b58c802408003fb00c3e480200800305044354800a08027b3001a40804820277000265da00c00160812deb000198800c88bba000249243480030084a70b0003a880060800eef082a3480742bfcb40034083a8a300008480320805197002f38800a12a53c00260825fa50004d8801e080042d1cf8f480166c65d00024080107329bc688020082d8090000c8805e08cb4400120802dc50b6568809208b2dc00d86c1324070c08008bd00318c80360800fbb084330805a066e64002a08016db01837880263edcac00462e7490000c0801391002ec880920784240046081bc9b000258804e080087100cccc800e080594b0279d0807e0e18e4000c12136c000aae13980030091acf500001880987b3d8800d2080395b00076c802a08000e5012ce0804208002f500859c8054080019101675c804e,
  0x80010d024024803c0800e87009d74800e0822cc900083880880836adb000108810e080112706657c80a808024430027cc804473df0c000450c874000610e780002608001b701055c80160800029070ff8806208000fb18e414804208001190590c0804c08183b300016880986f8af8019608009c7304ac486c6080d4dd0009c0800808004a3d50250800a08009850035ac80122585e8003208012df0017bc80420805411000350802402cb28000a08002690a323c804a080016f827e60801008278a5000f00800e02370400060800e4b016c8881443675d0005e08036bb049ca4803e0813369000848801808080ff001be880280801051578c28804208001b100d5fc80b6080130d005558800c2e177000d80800773004e20803c26ce8800764cdb440036111c3001a6080065500313c813e2400380528080205f010688823a0800ae5011ad480160811fa5000138800679863c005408029ab0072cc801e0800241163e78805a,
  0xa247c003d20801d53002b548078080138b001b7c8046080015d0392a0805a02ddec002c080991700031c80309d0ea4000435cbbc001e08031f701eb10802c03b668000643c8ec00420800191349f18802209c2dc001208007793daca0809c02cc58005a09fb04001e5bb9a800200800e6b003a4880340807beb00621080620a3d5400221107480008081053d002d08806a08001010569948162038b2000f28c767402b05da8e4047ad5bd78000c080e6cb006bd0807208004c7008cc480141a6614003608001a50ca598801e08002811a4f04804612f090007a0df6c400481e0e44002a080653f0095c8800a0810cb70005948044080015b01c814800c08995c00180800d2d00257c808427617c00480800b1531a6248052084994500004880600801e6d009df880c00800481003be880dadce13c002a08089db000a1080480800095060140800a,
  0x8164fb001be4819478120400242b41d40084080048104b94480a6103020000605f904003c78cb6400260801723025c70801c08006cd05638880784306980014080a6e7000280807805dbb0000446cba8000e0800a210ae3a4800a0800985081b588014080c96b0006b08070c92d90011a02ea4c04da0802149064c688044080763f004960800608005cf15c7e4801e15915800a60cbe5c008c0801f0118c9c4802408861cb0000dc808208000b3523488809e84545c004002ce4400aa0f69f8002a08cbca1000094807c08012cd0833ac80c008006fd475a04802608000e3095d4080400803c110318c08096080877700054c80140802d4d00956c80120948b8f000028804e08007b5004ab480840800de5004a9c800a0801b3b0cd230808605701401f00803c17002f1c809e080094f00bc08814208008c3014e7480620803b2d006fa08052080202d0196a4801e1ffa40003e01a2dc0102,
  0x60588002a74c1e400ea2b1160004802a7b0004413793800041abe000030305ca0006e3347440030b47d4402320802ce9043800833e080019903cb2c8232080089b00f4e08026872c9c001e080041b0075f8800a0cc81c0032080211303caa0800a0800ceb009f9c804e040f50002c6d80e8001e0801fe7006094803a0801d090094988048022638006e0298b4005808005cf041fdc8032100000b5896e8800a104334002a080001308000df1603810066136a1c00420802c2f01e4b08012080134f0034d48038569c2c002e08178910003c080481c9890006c0802fab00061880025b5214009c2b9fc40046080183b00129080f2083ace50000dc809a0b77f800082941580034080085100f180802634f64c0322080136d000bd08122041d4c013c24e42400361c1568008c0788900054080280d0b38e88052,
  0x5f26c03e20812b110014e88054080006d115110802c080a2830004b8800ca568e0001c07063800502dcb080010089365b000048800c08000130800053a7c79100720800e271d3bec8018081cdc50008648068080282100070c8034134c9400540800265006e94805a08058ff005f8880200800455ceab08801808bf05d000068803608001cfd5849480160801c19001c208072080092b0175bc802ca4807c012620c968004e080020b02326c8058c313a400fc08002dd00506480bc080a4d100e7d4824a0801b5503a12881d6081330f00041c804008382ff00006c803808037d5001544809a0542280020baa1080012080564d03155c802e08008bf003fd880182205180014a53e60004603f81c002a0801d8703da408086040ebc00d80800d131ff004815c01d87c004040389c007401e934007e01b4780010177f7800180c9828003c0694200068080881f000b508004,
  0x81eb750004ac812008007cd0bec6c80be1d323800ea114abc0036072618002c0800751002fb0801208001371b68cc802a029d68003408001010178b080188db700002008002590652c080123f870400640802b3d00807c806e0c5d5801444a0d7000fa0202bc006e08000c104a66080600800de504fae0805a09dc3400180c21c4b000004801e08004b10fb8c08016082e6e50005c4805608001e70edf5881ea0802bfd07982480d2080023308002ef045511042c080555b028a888024026fd000860802291000a1c80062be3e8009a082c0bd0002348024039d4400083a8ae400661dd860003005ed0000344cd388006868e3a80060080675b0029f8801c080038b0fd0b08002b6b18c00040474540098566cec00120f62b0012408001fd009858805060b0f8022017fd4800321731d400880ded140014080003d64f3fc8258,
  0x800cfb2852a8800a05661c031e0800fbb0b1528802a128694009839134c001c08002a50384b4808a0809bdd0058f880380800b11005d58806408001c9167610808c080b6630005088006039c74003408036d100d7ac8012727e00000801e610001e18e8fc00d230f1f0037c0dedc8006808125db0000f8802201a7cc002a03cc30002c08008e101797880280801a93002a18801e43239c0080038d04001c08029bf001f2c81e2a47070015c03d88800b808002950100c880cc08008f90105308162c726540008626344001e08001c10c2b008018033bb000100803707005eb0802c0492880022080519702adbc8038151bec002402722c00900804729000d9c8064080568300066c817a0803afd010c80813820667001c80205800032024914005213e798021e0800f43001d5c800a02c598004a08005f3016f348018,
  0x1cdf34003c08085db0006b480260803e11000908821a08030010016bc80320a66d0000a080026b081dbc808a086aa030000a88164080074b06bd40834c020cb8003201ad2c002803f0e400560a2aa9d000008800608003df00a4248054403aec00227c05300056080015d5746c48046098ec3b000018807e02abac000c080612d00471c802408005d5478f44803208165790001a882b819053800e4a1c360008e0a0de5d00000c80120800c9d4eac20802608133e700247c8004093d5c00241dc07c005002f6840004be53cc002c6b836400340820c3f000a1480542fa81c004a021e2001da08006ad0a9d9c82460399a000280800509900390807ec68cac004e0800f1707774880b408b831f000030804808001e70e0100801e08001df0397ec80300881dc00140804133009b2c804808009c7031114806c2d138400100802ac50406ec80240803f3d001fa48032,
  0x8065c5018a98801e4da714001a08041ef000cb8800a5e920c003e53b088005208014b10ae0e480060806023002ef880180219180050155c08001e080aa7100022480240801a9305f61480400d5a2c005c0f88fc002e03c3c0000c08006f70060d8816a080c03100163480040b0574001408012c141e3c4801808019db01772c800ac3486000560800b51001514805a080f6eb00170083a690e454006c080013900d2b4802608024d9005590801e088be0500001c800a08098cf0027c0802c08002f5080063d006b7900700802a01000588809e08002f900ce1485a0d18aa4001c08000d306f414800c0825363000c9c8020bb3c3c00102d12fc001402b1ec001e1bf418007208c53bf00001c80280808e2500c0248006081566100052880500800161080016f131e89000a1a609400120278a000020e7554002ac48ce800ba08105830001fc8034080aa5d000e4c804e080dd230061b08042,
  0x803701065df0804247fe2c01dc0c12140018080230900191c804201bf8000300b20a0008e080017f59400c806e08017ff009f38802a08004c70042dc804608178210014b8804e396d2c00360800c89364bc0800e08004d50158148034080275f007314853608004a313ae10824005401000160800edb29d924802008001eb008b54804009cffc00362d6df8004e092a13500003c8048326a3c00080825e110000dc802808035bf01e8ac80843311640048622914002c0e3a14002208004636850988012081f35d00012c8068a1deb4007867d5fc0072091f8a9000010804c08032b7001a888030076c38001e9804b40012080259f004218800808060e90090b880168f22e400500254a400120abf57700000880e808000d31d8c38806608506ff0002c48002272dc801780331f80018050e98003c08000bf0b376086300800373070b00800c08000430d76b88048,
  0x163e98000a03909c001a05d8e0001e3d73cc0064039864002a118968001e04dc640020085045500005c80820822f49000b8880061751c40008080035f0800623007b4d0016227f40004405aae802aa1833b400680818d0900010c814a0800c8300638082940801a4d0156c88028080010f01c848812008003730325688026055b2c002a08039ef03da4880c6081f76f0006a4812c431ffc00541b677c004e080864100020080340b4eb80036080c8ed007dc4806608006230b81a0800c039b58001208066cd002db4800808013910041e4802808239ef0000cc813a72bb70002e232734000691c098001e54e4b4004207f78800120800db7038bec807a045d300408080036d026b0080fa0801591004a0480c01c4c04001e2fbb9000960b6fac0036082aea7000a68805a0804c5700080480182acc9c012808039bf03f914800a,
  0x8059e900433080a0080089b0429f080024a64dc061e08e3900048080035f0109a0801c0f62b8003c0725d0000c080092375fbe8809608003c701944c800e0800565043b108004080582b0005e8801ecc576c004847e104001409dd64700001480700800dab0019748006084bd2700010880540800095080065b039cc100440800b2337e358800a0800511002d3c8084038ab400086d9084001c0800e270556ec8126cb047800140814f950020e080ac0806ac90002b88024080004951edc08026b1c52c005e0810c5b00067880200805c4b006c088046584b4400ea1cc428000e12d934001204df0800168468dc0042396378001a5944c400902a38a4000c0800bcf00166c803401f32c0084080b45b0002dc81700906f401420800293008088810e42deb402f61e5ba0004e082f2df00017c800a06bc10026c08020a100a5c88012086ca0100005c8006,
  0x802ec10850808030080204d004320803e1aa2cc003a2e7a300026080015d08005ad00a5650096080793900818880de0800503003cf4800a0802fdd00064882dc0806f17001ad080742f2588003c0800e9b0a2a3080160807e5500183c801e08000ad079b18802607975c00900830d4003c08013d9034f4c805e08008bf00535880180800c8306b1a8802a0800d8b03b4b48284081948f000854821c02927c0072d893a0015408bae1b0000188026080c5470096dc801c05133c00185a3fcc002a1354b0004408006110032f8802e0a4db4031a069508002e080105100a3ec803e0800b65258c80803c042ec80054080a5d9001b20800a0815c130001ec80300800c0b00534c8042080078d009438802a1ac5d4005a0800029186d2080300801549034e00805c0802db301911880ae2ac98c003a175e780048042d080006080763f0005dc80a402483c022e080230b006e0880420810a4100154480a2,
  0x80095f03b43080bc0800b47001dd8802a01c70c002493420400060807967003130804206f25c001c08074890005c4806e0802f11000e088018080010700e9688058080377502ccb8800e283a2400a80801f0f013afc8052080240b0774d88026177b84004c08031f7044e74807e0616c80164080d1ff003ac0816601aba4012806178c00ba08007cfcd3430827a0800b3f8f5a7c808a03bef80092525ab400c05503fc004601b468005a08029050104648122080011508002f9026981002a080018502d0c480280801f5101e35480960801dd701461080aa02d374001608001a344a090804a08096c100073c802e080047f07c5c08026082f3d500005c8012080019908001b1066671000408011a5147d0880440800c070518c0805202d0e4013408148f300032c806401a01c005008002dd0062a4834602db40014401ddd80080080395b0017d8804209361c00180800649003a7c8052080ad650004e080f0,
  0x80fc970001008028080010d526470803c0ba528004208016cf00a17c8162080071f01401080441b66c800240b5ee0001608004eb050ba480987f17bc005a2b8a7004901e8f70002c5fbf48003001ba28002a07a084000401d97c0006624f90007808008590436e0800e08e6fad00001c805e080032b1c1f288002080006b17d4ac800611a3c8009a032fc401a4099f6c300000c803008001a300bb74801e04242000d8082a7250006f0807a0803341043b5c803a0392b800201b2c68000c080033d00be70801e08797030000d4800a0800f1700e3a08020080618b0004a080943d8e8800ec058f60003635f4140046024eb80026023bf4014201e58804b00d52b8006e080136d04ddac807008197e1001164806840cf6400520814ad3000d9880780801fff092ce88036080006570ba2c80380802e79003fac80120800fef08b4688004,
  0xaa58801fe61ae940028080b08d00129c805423a414001a080bb6900754080c005f3c000ac01c6c8005a0802159000c8480c008092b900fccc80d2080215f01c530806c055bd8003008011a7001518800cc2bec0001e0801ca5000c9c80060800755016278803c0800151779a00803c0800d81005838800c08007450121b08018099540009e083ce4006a021270003c080013748e86880140803f650006d08060080481d005150800a0800d87770e8c808034b7cc031c080005908005f306b70d00c208007d30d5d00801e08000650800167049bd50042038d40004c058a58007808add1f000018806c0248a000bc08001df03234880b808213e30000a8844624b12c000a08024fb000df8802a254e8c000c33231c00200800ac1002fcc804216b09800640801c7300096080140426f80028080091d0028c8804e0801b4f0009cc8056b09120024001f72000280800a8b001d108068,
  0x8004c16cd6b4828010caf400c2084706b00005880340c6db000060ebe24005a52afd0000c080ad5f00127881280da4980064080059f142200804a576a6c02da08098f50003a881ac7d0d20004e1c0984003408154c0014080a24300024480549e5e34001e0231d0001008000e5bd4a708012080cfd1000a74804201fd5800060802add000fb48012093d38002c682300002a08000e30199ac80d2128e1800b208003adc7e36c809e0b222803ea01d8dc0028020a540030084b7910000b48036080085d00607880360805297009a44802401c194004421a11404b6080df5b00029080280800779079380803803ffb00006038374003a16b4b000e611aa4c000c021e6c005208002930159d8805a080013900c21c80920815ba50003508010025fb0001202d98400300245f400500922f0b0000148102,
  0x83a2b500069c809009d6740134095e7d700001480902d48c402b208059bd02fba0813e1960c4001c08051b900da3480481a43e40042a06038003c08121f7000ae0809cb0c358000e0ba84b100000480640801cb700e0ac80180802ccb08ff04804208000e902c6d0800c0805f990149888012dad714001801ec24003808001fd0150748040080175d0209ac80605c822400a40bb5d4001608002e7005340804a0802fd100078480067533a000cc382a7800ac08001b7086f108140080496d00145080221c7b8c03260805e2b0029e081f608026ad002e5c8128059e54002a480c10001c0801669050ce8800608003b9011ed4805a0800de70027488074058bb00018080545f0015808022cda43c004a080487900a8c8805208032f900dfec804e08010bb05ec3880204d4b180060080db23000e388018081a64d000ef8800a08009591a25e48012080007f35ee0080500216200042,
  0x800c1125a2708012080602f0006ac800c08005290c840480220800aab0182d0802408320db00013881520819f250009f481d807466401c84a615402fc080708d0003bc800605adc00016080013700cce4800608005cf002f28802c79d8f0000a0800bcf0033fc803c054b4c0006080094d00ba78803608027d1005754808008004eb006cac80a83366640048080045d013a7482e608165b5001500803e75a69c009a08112910006f080781e0360002c08017b90f85788010080003b0400f8806e080af4f0002b4807c613164005a0291600024080f5470014588014056e10002a0802e33019474839c0b411c0168acc92401263c2858000a0b99f4000e0800a61072c38801608014990617dc8006a27560003c0700f800a208016e10019bc82643b2dac0086080329900c47080d6d5f6cc002601fa68002a08004bd3c4e2c801015e274001a03f5b00022,
  0x82ebd1000050803a0800ffb02e8fc80900800b47001e54802008004b1004ab48118121b6c00443a825400282bb3fc00148359240010039a14000c080152b00ed6c80c608008330023e880fe0814275000dcc807808ffc2500001c801e08006fb056a80835408002e701b3888042080033bcead2481fc0875c43000054819208044bd00511880500802abb05a20880180a6a87b000008801e096b14006a2f3f28015c08039ef003ea08092081068b00532c801c0659c4001a0be49000040802ecd0023888026080016101eba4802208046df001578804e051c3c00065e10d0000c1000017501018811608600c02ac4c1f3c0082117ed000420802063000c2480d41e39440016c0af68006c05dc0002427cfba4022c082c9db0007d48006080006d080018d545f89000e0800355005944803626aaf000340353b80066082436b000774801e0831699000060805c11be28003c,
  0x27554000a0783a8000c0800a85aba680801201f1ac00920f62c800c4084367b0002d080e408072fd006d988074080723b00100081aa735f8c00d2080011502b40882ec2b1610011c0800a3d02cc3880c035ae78001c080008308000a702ed4100a207b2940054080035b00552c801419b434005e0f1fb0002a080327500540c80240800fd3003e1c805c04a884005a9d8cc8001c08002879404d0800c08000b5042708804408000a308000c1077dd100d008003cb504db0806e01dc6c0162c6523000a80d1b0000c00bd280003c02fa280222058ae400de0801433004718816208004450ab724825608003b3005748803c0801aab031da0803e085fa6d00028c801028a1cc001e08270590009d880360801597001344801e080e7c5004c20803c080092301bc18803608043370011dc801e57e280001e0800fef00c264805a04ff50000c01d17800c8080149f007508803c,
  0x33b88003808072ef000ab8800c080013d049e8080f4054528006009fa38011c080ca93006760805a0471ec006a0800be103eaa8802608088a5002654803c080026b018fdc807e08001b101c79880be080065305ecec80304d387400bc3fa8040438370d84000408085eb007b24801801efcc001a080485b0157888028080abaf001b7880240800455009150801808001073712e0808a10000430fdc5c8002080303700416880e4782d8000c00800047033a00803a080023308004bd0177e5025408388a50000d480ca0800eed035d90805c08001996d5c58801c0800209143ca0804e0aa5ec0014053ef40024080b8c100a904804c0800481010af480d21e6018019208000c52a003c830e08001bb0345c8801008000c108001070ca3c9000c0d96e0000c08263a10003788036081ff6f000444803895829400540801fb509597480542447cc001e080214f016820801008030e5027900802c08d6223000088803c58c1b00042,
  0x8043f104aaac801c29c28c004e08008cb8f646080180351f000920269840154080b0ed00096c83922fa4c0001608018e504bbc48060080042d7d132480c808080f500940c806408001e700891c8062061a48000c0800293175de0800a0806d990008ac803e0824ec50008f080d0081e76f000c3080a408013f90e469882b60c774c003c8a2f94003802710c001e23a68800100f64c800120801e07001ee4801e072468006808002ef382f1880160800175198f6c80c8647d04001e11a1300006080023b4f1a8c82fa1e4af0019016065001aa9fa08c000e0903049000040807608012790420548026041b5800100815e210000a8801408015170023c0800618a6b4000408063430198b48012cf430800245ee3c00006082b06d0001ec801826580c002a080064900591080c208009a304735c807209f818d000008820a081e92300161c800403c57c0012,
  0x82a5e70000ec80040800c9100984c8036ae7200000c09110b9000018803c082b19900009080a80801a2f009d2080de1a798400f60800ce302a918801408003fd02a530805a12b3bc01a8080032902109c824c17f8ec005608001a303542880280805b67002e98800e102484000c11959400040801b55000d2c802cbd382c0010080118135f22c804a0e3050015404bd68009e0802a8908a3f482d408009d9007fa480140b06d40004080176300edcc801e550d58005c205940008a07271c000c05e04c00be0800f47012d68804a5c7d9c001e0888f8000a080511100273c80120808e63000750806058209000aa05159c001e1e55400060080050b01580080420803e230036c481624ec7e803a851b1980012084a94700046c8046bde388002a42398400022d7520000a0814ffb001bb4801e080180700189080620981783000014800c,
  0x80009d08002e3016ab9005a08252f700020482a289f00000461e497400fc080037100b3c48078091eeb300003c80c80828f790000dc801c01fca40018080986b003a8c80da08000f10102208022489f6c006205c9f80024080044904da1080546d9528008202d1740042083d3b70002a0801a0802ccb0142348028080279b000a448018087cfc000c97898400621b9c50004008053ff001cb0802412a7e8003c0803d75003bd0800601a8bc00240809a1b005d0c800202685801780d2a08005608070ff000344801e08008ef011560811876ac70006c18b8c8010ea6ef5400203d019c0102024e18006c3c55a0002a080e3ff00247480ac2454fc004e0800f4f004ba8812c034c80021e080587b00b12c802808000659fef648006080005908000fb21d159003c0800e7d0020d0807a080274d058f9c801201b6980054631f700012023b64000c,
  0x8024f500069080f2089e7a30000a48052080480b0003d8801808017b9003ee8801e2497a400480289ec00720f4398004e08073bd002f6480060306c00032020084002a0816ab10002a8801e0800a81008714806468660400aa0216b00264547738002e479b4400865f9e0003a20803d430027d480060800a49044cb08034080433902b278803611c5a40194080052f76b764c0b408000d302c044805ad3ad5800280800c4100880880723e02bc006008007bb0a3a6480420399600080130fa00012080026900c47c801cb895e4001808005ad080068500543d000c08096fb008e148018c15c24008401e294004a08002931bb030802808001370800239017821000e12079c0064208d4c002a0802345036d08824608016a900174c82e4081f2a900164c801e080329f03deb880420896b6f00003480462b96080002081de6700107c8040080952700050480923c136000f4,
  0x805a2f006b3c83300800a212f9adc807007202400c2082fd2b00038080049528a800c00800481006c4880445e357000245834a800240800aed02c060843208568af00004c800407f554002a1daf6000680807507000790801802f2a0001008000830558008054063c48001e0800cb545c3b480200de1ac0082080125307d4d8801e081a80d00065480180459cc0060080022d06e244805a9347e8003656f6f400681259240024dc6dbc001e080226302ce58800a0811a5f0000cc80aa080670300d7b08042048ddc007008001a500a14c801e541c5000240805b2b014928806608004eb188814803c0814011002f94806808012c1001e04805e44d85800d408003010ada7080640802b3300124883b0d91d98035a082742d000124800c0801cf901b6ec800a02dfd8003808000d31f376880be080121f006e648008120b14003608000ef022f00803008002dd048da08028,
  0x8001a315331880321b1f4c007e080c03b0001288024dae9a000d60b883c006e080076d002b88803c0807b1700a120807c0223c801c40367a000cc0808cad0006c88018660ec8004c413d0000b65c43740144243634007c046e0c001829763c004e071ef8008c080694701a3b0801c1deb7800140815145001970805408007e1002948812a5f7684023a1b9ae000c265a7dc0040081ac29001a4c80b604a51001c6046d1c018c080032b00cd148054094554002c08001f7015ae480160800295080045d018061000808065f300b7d0800c08086b300e2b880121ab9ac006a40260000d208014e322d034801a08013eb233db8803a0800a6301731c807e08000131b9dc8808008016e1076438800a080052f43e06c800c0396e4000e08005f3004df0804c08007cf123e58804408001a516a9b080ee08008bf0025bc8054080004f0300cc802c08038050005548018,
  0x1fa00005210b684004a084ac0f00003880040800c6d0615c08054080496d002a78802601bdb400647920fc004e028d5800c0419358003631781401f402f76401d208016d9041190801433a5b8005e4969a400144eb914002e083267d000618806c18c39000024f928c004805cd74010008169f10000cc814c080253d02b034810608091bb00097881520340e400967f36b800040e6d60001e01fc74008008088370011a480100800b8d650cc4811cca7edc01ce2f88d0020e080149f005d0c802608026dd02d4b88082080097704830c8032047e60003c0eaff800041a712000ec0851cf10001a88022046a7c0102baea00002c080489b0019188028080204d00c7f880244d445000080800f6700e50080960801f4b00ae0480222b55d002c40804ed70009d880500534080018066b180058,
  0x80035b0148b8801e0bd8953000004801608131e3000870801405ac58002a0320cc00d20649d0002408114c1000e68804603c32404281940fc0088c7d76c00240808ca700c5c4816e080618b00205881621d2704002c0ecb0c004004a7b40002054ea8003a5712e4001e0802b4b015f788026a288fc00280802ba50b02d4809e080156701003080480800223114680801808006f700a5d0807e08001c90dd73480965352280046080dded000294800edaa880004e0a96e40030080340f01a914809007aee400541d1694008408007e1013aec828214ac10002a0801cb5008ac48114048f9400702f7cb4002a0800e57003f00801808f49fd000030800e4925bc0048080103d00773c80120346000114105f9800100362e8038c08001cf0177e080160804fff00612c800808001bb03e79480300800bb923bf548028c78b3400da,
  0x76fa3400660800955268260803e0800623080080f002f8d00c604d7080370037f9800422b5414001a0800355006bc0806408f8aaf000048806256970400e80800d0110611c80502f7e1403d80800a8b02753c811a08057af00122080164a0f1c003808003b9d3e944805e0d00c8003c03a1d0004e080161900201c8018088ee4001ea5f7380024080017521ffc08084d81b78001e0802a2f0022d4802404a79c005414df9c00bc080290302b78c824622641800a21dce84004008421c001a0800c615420308012080031d00802c801608020c5043140806c691a58002608003e559d544804003bcdc00120801091001308804804c398015208043bd00cebc8174028f04001008004cd01c9bc8084080044f23d1a480660aaa18012c081c9330002108032439fe400400800ad902f034801802be8400260801db7069eb0804603f87c0206,
  0x2c8f80020256f580006080069d147214808e08002f95a21c080ea080496900996c801208006bb0f04f88006506f1c000c08000650320dc802a2c67f0005a0ebd7c000838b79c004008709870000cc80ae080073700d1d080180800fd33f3480801a0c5ed43000004805408015c10010dc81980808fb30002bc842c5358d4014e0800869346f808012081423d0000b481b208002f9062978804608003e529e7dc801808005bf06f444800c08008a500c9cc800ea41658002808008ef004de8809e87911c00e208e5523000018807a01d4ac003c054b3c001830d22c002e0804229013ec080ae11b47c0012026640006e1362a4000c0821be10000748112ae385803a208263cf00009c803e0800115011828801849c5b80028080e77f0067688038035f4800c68278040090080ca5b003574802808031ff0008dc801a08016f703209880480801a05002cd8800a080801d00021c803c,
  0x8d0735000054800e080bc41001f488046080004f085b0c802c0a651c00100800ce300bb1480320ca400006a08005cb39e49c804a7d54a8001608008f5004bb4806e1930700036081f4dd0009f4801c0803121017904804468c3ec00ca0800c91006c90806c0800139080029300bb0900e00807bb300114880469ce61c00c81fb574012c36f41c004e0801cf9000b08802888fb780150433c9801fa175844038a08009f502c290802208057a9001254802403465c0084063d5c0006031e900032080142111009c8022080475d0012d8801296288c00aa08007791aa770805a081ed7300017c805408001df009e8c804208000e908001af01f131015c080052900dbc880460935dc002ac5fb98000c080730300036080240800b5d00a3f880560815a55000dc4802e0801a6b0ba4508072080b3810001748030080582b00075c80b608007ed01cc6086ae02758400120301a000160802b3f010ecc8006,
  0x230b8008608f4640004c67d0400020802159025390804c083682900025880143aa1b00022066dec004e08009a9003810801a08018c1019cf480344c721400141f20ac001c06caec00321e0c50000c070c880034080179503ff3080320800949006d0c80844fcb8c001c0803ec3006bac8008846b24003c08004cd009fc4801c08002c503c36c81100e089403d829a164023a02b738005e0dfe0c000608000d3080055701b00100080e9170006010bd30000a080017500ce64805408001850102e4801208001b7080026b01ae510096080093525de74800204d42001a2941c7c000219e98800120932f65000014804e0c01a8000a14475c0020020d8c0054a5b68400d8080038f010cfc807c08011d12095bc80781eafd4015808043ed0011cc820e08091030039188198089d18024208121d5001d7480363ba238000a,
  0x8047c30003a8826618c584001605211000420803191000924802a08037d5034b18800c0800329d3cfe08008021bf0003c080091d0a9bb8803c033160013c08087a1015348800209568c037e03c08800100833cd700025880a2080006d08000b5026cc500060ce8c8008c3a9220004208009c7003f748244080953900042c80560818ceb002378805e0279b4007808003b957e58c801208000c70538c880300806e45000618800801d45800a001a98800c29dd9bc016608004c100e628803c080001308000951847a10008083deef0001d08010080006d122f1080060801b3b00099c80141000035b101ac804e0801b55012be0804808004930b36508012031424001808013af0443b4804e139a20005808002e38be9f0804208001a317b55480060811a550001e08026c531d4001602bdb8002a0218940020080e6d500499c80a0038dfc00440800133080044500c125037c08003f1023e8c800e0800a75225ec88538,
  0x805da9012284801808037a300e284804c04f35c000e413df8004c080008b025f5080cc08049d3025e4880143e711000042676480012080006b080012503b75500447c5e2c01ae994e60012804ac5000d2139634012008032630191ec800a1fb048004208044bd00462c802a01d4c0009e0800aa900ca8482340815f3d0013dc817e5330a0003008565f70000c08006080006b043e24803c08004eb0052d48054088c7a900009c80da08006d900b72080643df338002a0833c3d0003b4800c08232690000e4800e033190000408000a308003a90290e90014080142f0036a080300801349024e00814205e7dc02960cb27000122788e400060800f5b013220803c080289f0a1c6880183053f80006080786d0002ec801608002593555c080140800e9502b1d880220800bcf029a3c8038082a8b3000974801c07e7bc009c14d23400560800bb70d6da880ee08000c1c410f4807408666b9000094823e,
  0x8021d703929c805808102790036cc80200f233c003a08001f7029988802401f560003c0801ad5000af8809609030c00060804d0f0161708104080001709b84880b813c4b800c80822237000838802208002cf011874805c4011a401ba08186b30015a882e463e2d000581280400020020c0000d8ac5fb000ac081403500025881da287154001808006bb0479f4802408006ad5521ec808003793c00120800bc3045268800a08003592050bc804a080189b000d00802403018800346cf3f000200800dc90916f08132080f91100080c8058449b44000e09426af000020807e081b2ed001db480360800223082358805a0ada7c02e2080143b007d008052080045d298ee480fc36bbd400f6080a5a30062e88068b1404804200800a97001a68801208003f500bbcc800a06f6f00006a070dc001a08019970f5690802209a53c00363111c000d2080157f0020ac8038,
  0x80576102cb7080a008001a3015c9080480818dc9000d20803008005b30455408020180002fbbb2008022080be8d00390c802639bef0001203f6ec001e063010005aa209f4004020486400800802b9700099480120956c800129ee784000417ee2400060800281035580803c0800d870015a880b6037bf4002a203f68001c08019790013b080804969f00138100003ba2f9e081b0bf21c004bc50d1a80234081eaf7001120804007212000240806871007518801e080070900dcbc801a051f58001808000c1380c78800a0ec334005402889c001e0800061080006d059701001204590c004a0808609008fd8801c0229b0000c080006b05fb98801a022cf40004080905300582c806c080032900941480080800a3100d69c80040800b6f00786c80300752dc004e08000df1abcb08012171edc002ab50c98002a080702701124480b008a7b0f000034800c,
  0x81c8e900008c801e081b1b70003708036080e189004a0c801c0bf5bc0066dd460000422b2ce4001208545ff0002e8800611a47400125cad68000c08003f10071d0809c0800239cc3198800c0800283040440801408855170000988042080102500282480480225740034080003d0578f4812e22694004ea02361c01ec044db4003c080021d0a284c80ba27c5b800720774e4001e080c919008d4880320800709029d04801e07be1800180800de5030f288004563070006e0800d0321acf4801c080bb9d00065480329c9e3800b41775f0000c0454b8001c02a300006c08003fd1677d8800e0808a350010ac80700800239008d9c813a080332b00dda8805208000df0176c4806e08004190140788030ad65a800e8080009d080033d022a89020c08021e9131f90815a0811e9100021c82e808011e7495384801408019a300234480061fb3c800640ee110007a2c4e840006,
  0x843507000280807608011450aa0f4802408022ed00ca14800608007550279c0803c028cf8001815c4680224081826f000430811a08d195900001c807c02a5ac000c092dedd00003c803cc22a0400020e08f0003a08000970800251050eed0018147924000e4ab2b00006080c7c100113c804607a3e8001a080116900922c801c01aa24001867cb3c00120835155000168808c05c6200070080274d00b880801a080fa2100052c819608000672b0da080183cb970005a022ee40002080016701ce588016a461b40062080035b01a97880ac06921002b40802419003e788352080011b02223c80421dd120000e0e2a0c003c0806c83002bc4801c2b18d4002a08004692e41c08026b400a4004e0800b8953a908806608014cb00300480427a9a8801260573d4018ca7c464000c0802753001b94805810e39c00360804357001650801a04993c0048,
  0x1474d8002809b0e80014b391a000600802485009e60806608ede17000014800ada9d00006212b5dc000631e3b00004084ec3500022880200fa4380034772c8000620803fbf00049c809a203238001e080a3b700026480dab13638004608010390cdddc80380456a4009a0802983034fc884f83771a8008002583801c008fef80032080142f098bfc800a08000fb046c80812237aadc0076080049360b7f0801408034bb060ef8801e3ff9740024b46d6400280805eaf00093c804a02a7c0002e049104001a0809ac3006ef0803a1946c4000c080371b00f9248026497e780042080086900787c80460464b800681643c80186021bfc046e08023bf0a9c70806c196928003a0823e57000714800c080080fce7bc48066034aa000068885340042080684502007080120800161027bc480ce08020ed0029308048,
  0x2d3f3c00c6848b080104022d90000616a21c000c0476bc00483ceb4c004e0801bd7005d2080b242015c00ec08d176500001c801203bcc0006a080032933fb7c8014aea9cc01900801b73001ca484c40801c2b0011d480340800239c8c2ec80e60802f4100327880040792600042080103f0f675c80260800ec3061b108006080136d000fbc80103d83e4005a546e10000c0800d1f002a4880244178700018080009708006ad02cca1004462b448005a080317f00a6f48304b8040400201161dc0022080061f6e257880020802849000e2480a208023e30018d0804805048000583c8e5000c008000b3022350801208886a500006c8008080028d00abf4800c084ea1f0000ac801c08003cb01ca34800e02d4700040081178b00063080960803ca7002afc82b408003d700f62c806602b9f000e22131d4018008873130000cc80b601a420004c0800edb001f688278,
  0xa51d4000640b690003e0874d73000164806a080059345ff008042241eb4008a0624d8027210002930bbfb480ea1eecf00034a9c4b8024247dc4c003008007eb06d754800ca3340c006408031db00a7c480a20800e7102034080080f3130000a0a0c2c00260801d4b050b90810e08004099ba06480a0080095f5bf11c814c0801ee30114948082bdaed8000c0801367007140824e2c1394012c0805d5b000f1c801e080ce21004130801c080e2af0011b880063f26c400060800053041c408006073014008408002330300b4805608030df005f808090080044309d960806008003a1007d2081c60800b5729dcfc829c08002b307939c801e22e020001c08318590004c8800c08acf00044091710d000038800c082e3ed00005080cc846c680184086c10001a0e14ac00fa08062510077e88024085ce0100006080420411540018067ddc003008109d50001d48084,
  0x1bb24000c01e1f4000c084a8d30000c480420801feb00d258800a0803a79002b8c80240801f9109195c805008026cb0163f480040800bb90090b480960800ab50193388068080b3930002788066084dd1f00003480120802c870007288070030ac800a82638c800320802eb100142c8010080032b004e9c80860813a5900026880100821e6f0001c88038257888003608000c101d3cc808808003f10077ac801e0800ce5004b30807808013ff0337e080da0c049c009c9a70840624090c5ef00001481d41060fc002a18209000404495b000080930e0000a0804b0b00048c806c31b834005a08009a9022b0080540883ad300004880440f5a70000678460400160800503003048801804e28800060800313044afc801e08020c30090608018080addb0001b0804a080181d20f434800415ae2400260801c09164e78802205a714001806b484002492f364005a08006490042d8801e,
  0x800053213ce8800a08037f702817c8050082d2e1000424801e369188001c0800097026d0080240573480006609744003608000252ed04080785934f000bc08002bd0084b8801c080102b00b9a0864a08b9f5900001480c68651800010085cef10002a0801408028db02e738800a08adab9000024800e080009d018c0880160800751dc1ff4801e0810f510001e080081e5270013c080b6290007388006080044f01dc04800e0801d95001cf08018080041b53e8408042752ee40150ce24440028080451300693c807a080514900054880127dd32c0040087024d000024801e08030e5013f688018029fe80050080003d3d5958800408000530800301030ae1400c08006a3231df8806c0800d87491a90800605a3b40002263c20004008006d9002a6080aacb4f4c01a2089680b000048800808651b3000028801608007db00e6ac82f65ca3a001900800083080010f03bc4103780c20d00078080006108001df07c3e100061565f4002c,
  0x65ce0000a0809145003a14800c67904400e0081fe130000ec806a33ebe000264ca9fc01060835d79000078800c231390009c08008e105e2a8802c08016d3098320827608003a903cb5c81d80811e57002dcc8030d0967400240816f6900206480062ec9b000240a0b18003e08000e90800481042065005208016f7001ae880920806c5b0013c48070080083f0a7cac829c56ce6c00fa0800c0700a7588084633ab0002008016cf0097108040638010003808002870100c0805e080127d02d57c805a096150000e8e80bc000a0801271011fa0800c0801f4b060d68806006385800300220c800e00816711000fe88006059a340006082dad3000bb08018080e1c1001520864e080e23d00010c810008000a7234d2c814003aab40006080098501e6088082081929d00063c80120e9fd0005008000c1018a30802a0803b230009bc802e1af040005a0866ef50000b4802a081690f0008588008,
  0x6fecc0042080183502bc60801e0804a450061f4804c080f06b00245480140fd91c002a0b7370000a60b0dc0014080a7ab0004e480120802ba5000d7080341d2ea80024080037104ae80805059d86000421e9f14001c0800a61d2db3c80442facc400120811cff0017d8807001d5380072080041b090ef480802ea81c022e0c785802b0080050b1183688032080f017004924800402afcc0024080246b0019bc805c01dbdc007811a814002a0381c8004608002cf005fc4802a08000fb1c6ff880120802417009b048012100000b8dafe0805c410558000a081aec1001b24802009e92c002e0800565004e48835c080235313a6008238082f67700027080b02fff90001c350dd8008c031720004608025f900cb4c800c0802beb09dbb48026080696b000710806c4fa3a800c01d6b2801b008013eb2a9278804e08014451773c4803408004b1bed634804a,
  0x74a9780008080dfc700474880525058fc001e064578002a0800b2d22bda480a808082cf00594c801208002ab0e66a0800c6a1d780018080029311cbf8801208048a10151a48080080aec500c88c800a0800d5514c76080c8031330009a1ef6b401f40491bc000601b9b8001e087986d0001048036b701c0003a081b34700027c802a02bba800a80802ce300cf4880240c072000c80800eb100cf70804608013f3005364802c020d94002e02f9100006080433300defc801e080019104d028803817f818000c0800e5701fb40815a3acaac03fc0ea5f40020081a4c04423005700008027a40000a0800bc301140c806e0802813003170800608006a31638f4808853bd94002a258720000257eee40030080bcab003dc4801e0b1040001c08a6f0d000078801408334ed0000a080360800e2f6ed604801e0800647003718809a08001eb03732c8050,
  0x6713c400448516b4004601c0980096bbf6d400028a5ca80010080042500ce5880501853d8000c062e30004608000a74b477c802a9a2390009c0800a9f1392d88024081ea630002708018023760007e06e36400902846f4007e08035a100a308810a08016130161fc827a0800209080028302a60100a80803085009bd084f2a82cac00cc08002f9052c14803e08111e900540880128196d4000c08000c503c9448018048e0c0048100002f387764800c084412b00040c800601a7f8005208f70e700003c804e080010d02482880845a7170002c02f9d800580805abb0231d88002dc993c006408566f900005480601ae53c004a08002391ea978809c0800083080017f1ebb31000a081593b0004ec80d23996a800f808007b50262e882d01ca1b8001808143c900030883540f03d000883e79c0001208028490150b4805c01c37c000a0220b0003c,
  0x65ba0004608c02710000848014080eb5b00039480765565c0000208002830106b4802ea23960004803e9d000382279e000109daf4000440801c1300cae88006042df40016080bd59001e00800c6f2f580012081d43d000ec480360800bcf03eb3880140800757006530804008000491ae2908086041fe40012085e3190002808012080738d00a1fc807e243860004203a304002a02982800420809b1700098c802404265c0012958b280034080183b000930801a10cfac002a03a3d80046080153708d03c826017b6b401e40368dc0302085d2770000d080ccd6a278010e0805a3b000494802e08005cf4f728080ea080045d032c4c8024080026508002e3007b3d001808004c721d38c801a0805e57005600806a0e0ed4005c06a47400280f50ac00480f348c0006373638003c057d50000e668054002e08006550086888066,
  0x7b9b4004e4acc58002008010250031488004102540000e117e44001608006fd1533d8805a0802c4100060c8006080037700bec8800296940400520802c1707e87080624faedc004c080657d002bec808608243d7000328802e02633402120800e2f1ae91882861544dc018c080050b01eb7c800c080549d0215048014900e3c000a096174f000030800806da6000480800649003a90800c080002f22353880460800e350195e4800e035590002a4281dc002801b3b4003c4954bc0002080009d01acb0802a1c4ee400060801181160fd080dc08001150182b880860a0b4c009c05ebdc0066035ab8020408003770dd48080400800185049b00803e0865c1d00002c807808003df0a3c9c80100eab6400367f81080006080445102b3a48018564cfc0006157d40001223c2d4009008001a502a444811a08133c30021a88576080004f031dac803e,
  0x435afc005803db3c003c0c26f403da09ae8800cc4bb4d0025604374c00e6080397d000488801203440c0028081b1630004148042080015b0259208056746c9c001853182c004608000891c61e8800e080183b211e9480660800c9d0040108054030658004608035bd005bec800840fab40010080051b7931ac8036451080001e019f740080040394010c0806155001494806608018130328208020078160006a08043af00f00c834a0802ac507cee88112270e4c0152dc38d001ba080514900048c808c0b491c003a0969f000740fd8e8002a0801639027ac4806c137c54005a081c7e30008d88040080ce7b000b588006082718d000b1c800c0805afd0017ac801eb216280030090b880050557548003c24cd10001e080035f0c05d4805a093e103000020827c031138020e080f9e90007bc8032080164f0245188022,
  0x82a68b0004ec80e00490e4009a02509800d4080187d002f80804ec875cc00040803571013aac801e08016cf000c60803207478c018c081e431000e5480ca038c7000da088730500001c80de08221630000a083900380000010101d60000c080006188d35880f00800e591d3508800c08018d70b6af0801e13d13c006e0f113800060962740114080385f00479c8082080a943000180801417c1c8004e080302301e554806608f6163000010801c031ba8001e0817983000234803e0800137012b00806a3b138400aa0b4cf803700800be901d08883185ba02800740800df3002c20803c18d208002e3982ec001801fcec003e0cbde0009061a14000a80867e1d0000b0802a0223ac0042088097d0000c8801246a66c0006087db030000588058084a9030003188066094d14b00000c80180800713080094d002425003c082e3c0050081fff700007c8150,
  0x5cd5d00546080409103cc0c80300803b81002db4804e04e888002009a8f8000c02d61000a808005c90119e0803c0826b801600800e353392b880380802f7d00e0c880347c8210001e0802239003b4c802605fd68001e08002f903be04805208000c1034ff8805c0803d79003230806c77e2c800b808098c30006d8802408012230673e0811c2b3d0800040836bd1000420803c0ad9b8001408011c5001000814e0d3a9402061817a8008e25dd6c0132080158f0050b884080803d1f001ba8800e0804223005d448024081bee7000104801c52b9cc0002051d8800161c24a40002080088300762880240802287001130803abf6de4005c69114400a20311c0002e080268f001c448018080007f07ddb4802008115b1000574804c080b119003f848062094588005e467f6400060c69f000860803fad00410c807eaebcc80004080027708002ef0482410012,
  0x34814001560bf9a40102080289f02125082328301cc008009e8f400663c586003cc0821380054087bc3100002080341140180012080450503012c8048084c23b00003c80120801e8f0086a0804289f3940006080028d061530800808064490020c0802e0ab12c0038064d0c001208127130006b0806a08004eb09a32c8018080c203003f3c8018080017f0af9d48012080310300e5388054101910012808000ef080011509dd01055e080030115595c804208000e936a4c0806608030df05149480120800b110057d0800a7d489401262c74b00006088ad330000b4802008003fb2dd574804ca29384025e0801c13032130804e0441b4001208000df080017b1c4491001401b968002202163c00420802afb0079e08020030e20001208008f9048ecc805203d5480032093ed0d00003480783b13bc003c082156f000d54804808250f70000bc801e0800779319d80800a1a568c004e,
  0x801ac9130ed4801e07b2c8001c08018fd14a8a0802a083e8bb00003c80a40525f40024a63c7c01e0084cd9b00008c86ac08007ed2868cc800608033cb02b7b8802408000e9053430800c5992980056080089f0389bc805a0805a0d0004a8805a0ba104000c07a33c001c0803c650030cc800e087f78100006880ac48ab6000c80f42d0001c0809a9d003ac8802601becc000408000b321738c806c0800fbb01bb4c80021b65f8001e2efc64007605aa8000300812341002ee0800208002cf062824807008000df08005e7030e3503f608376ed00009081ce080009750975480480801a2f0771cc81c204eea0018c04f45800de080010d080013d01334500020801b470048888024081ead30009808006056b54004c0800f0d00558c803e17c2a00012434f5400126cde58004c080076101b180801a16c2f400366d05a0001e9943fc00047aebb400b448c564007a,
  0xa30e402460800119034fa8801c08062e900ce10807408001070597088040080269b018168802a08000a308721c808a083243b000180800e4b282400101132a40072080029505eaa0808a080df87003da480980800b2d002174801e0803ba704832080580802acd033090803c080a0fd000bb8807803b448001e874f74004e08000a308005cb03c3f1002008016750e3e90800ab0958c00120801e01010b18801a08406b70001fc801015bea40068082e0c10002a48004038b7400fc0886fc30000b4809e0801241030fc8801e24ff1401da0810033000508849c068490025a14cd7c001c080340100912c800c08028610c94bc802c084d15b0000ec80240537340024080303700053c800c08038d700091c801c0323340014080109d01104480a00859c7500003c800cb07a8c005a25c98000240e2728000c08047990005a0801e080006b066d8c804808018b900794480080574cc0016115cf80062,
  0x11363400320800599044e908024080510b01ed48805e0830deb0001d480781c85dc0006100000b47af90803c08039af003e58802a080122301563c8020c73b4400be07ffc800601e65b8001811035800420255e4004ec86aa80066081b877000b7c80360acc80001e70509c001a080019101ba3080520800ae70016ec8056080071fa32f40804c0cd6f80006915384002cad27a4000402bac4004865e53c063e051790009a3b8d1c001a08010513651088034c18ae000de0800d81001b2480200930c49000034809a0802ec1002d30800c029388000e081a8090000c4805807e15c002a1b1518000e0a025c005e08000bf0ca4a0806e0803c0d0004f4802a20add0004621bb2c0062080035b0a0de08010080019108003b302220100b60786a400f0320e9c001206e57000161cb7a4000e0802b4b008768859a,
  0x80103d03dad0800c08f05800120823a0b00132c800c0cb0dc00180929ac00f0b508b400141999f400c00800a3904822480cc080700f00050c801008007450a2954803e1ca63004e40800989018d38801e0800713003a2c800608075b90198c0800e081cbe3000a7c801015b01c004e3073c800ae086c6401a0080721100187c80529962b80014080004f0444808066924be4001008004c105cb14803c026784001a0803b81020a28809a058a7c004a0daaa0000a04763400a80800fd3000ec4803608043e100489080141228780022080005908003470368050066080091d00b478800e08c461300001c805a08045bb00d97880ae080175d00972480220684a8012802cbd8005e0593f4006e0e47c0015001bf2004088f86d00084080a2af0015e8819208003d1cea76c805a144eb0003a058b3c004e0800071080011555faa1002008015c1020b608016,
  0x84ed7b0001c8801a08008331cbd1c801819217c00121af7500030080035f00cdf08096080028d0095ec80580a0176d00000c807e080229f0028988042080002f080003d1ad90d000808057230012bc804002f8a40098080016103c704804608249a100010880260c1de4004c08005a703372c80020828d1d000a008022080068505211c800e0224e0001027e880000e080c2050006ac802208032cb008ee080de0ebc1401640801a2f000b54800a0808699012d688090080476f000a0880e603328c0012080b5a30007788016074424003c082d60d00006c80a40800cbb00119c85460cf100002a080172700cb5c8034080224f006c3c80420800d1301ecc0800c05e5d8005407410000066b1174000e01bb18002808000b508000e3a4b6090042020f1c001408277cd0009c4803c05187401b00801115000e84803408363b90000548074b6e504001e08012df000cf8800408002e700ba308026080010d04ed0c800a,
  0x18b4b40032065b40006c0741e8023852a508003008137fb000378814490cab000a208009070040bc80d808000ad0cbd54815218bae8000a55d1b4002096ac9400180826ccf000a1c83b4247e74000c081967b0007648012146830002e08012df0016ec809c080348b08bd4c802468a27c00800800805003cbc821418081c006e4c54f000ac08638e7000048802a436d64002c080033700f56c800c44e724000a080002f0f12c0800e080089b0109e480460800251006d9880960803ff100110480aa08e778001c0dae20005c0800b6f001c28802208003d729c07c80840802c3500585c80300d43ac001e066fc0001e2c466c00b6080009508002ab15aec9008233acd400800592ac000a080739f00768080e00746c0009442a608024608000fb0efdb485580804b85001f2c800e080006d080021d044cc1000a08766c002681b9200034,
  0xf4974003608097cd0003f0800617919c002a0800029080033d26e8f10026081b469000c74805e8f09e8001e080002b0648248056080015100fca080400800b5100fae080080871cab000050801e01b1fc009a0800a490dd76080060c2fc4003608057d3002cb88032081edbd000344807cb2d12400361ae020001a262d1404d2082bc790004988062080015b04694c8028080050315327c8030034644002404122c00141109b4000a081ad89000150803011bb90003e0802ec300083c80640800cc73ece748096080253d03e400817a080051b1a9b5c81140224dc000c08000d305904c80c20562a80028ac6c080014081e8ff0013f0800a0eb554003225d998000a0800709650dfc80622e9180004e082437300008c803602c018009c080030514bf40800408010e7411678804433c4f0009417a4f8000208005fb003194802e03e08800180801ba705a6d8802a,
  0x975ac900000c80845146a4002c0b1484004e080024b0064d8808e08006fb1833e48026080163d023470809c086382f000038803408047dd000870802c426718000408090df001530803608002b300ab9c801208025bd001fe080020807bb3014be4805808001193b53bc803c08088850084e483ba0800049080007f1a70010396080028703e49c80562d4978002208016f7003ef48060061b9c001e07855800f6085beb500023480d8781d4c000e080066561cc10803006be3000160800c9501a1cc802c37c7fc005ea5e1900012080031d01ae1480260800655009fe0803405d2280014080546d001090805e080175d1011b4800e098ac8000c0800ad91a64e0804808005cf0083b0803008003fd010e5080780800065485bc0839c45273804c20893b5f00001c800a08b7d0003e03aa240040066a74002a080031304e2a08030153b40003c6fb2980018080036d01456880380800e1712ff888046,
  0x813b790001b4813c080315d008cf4802608002b300b840804202824c00100f6d8c00140876553000074801c04c9d40008080428300035c800a0800049080033705f5c900a4257bd0016e0800115080026b00feed03100800a3141cde480080804813001154816808067c100096480a6075ac800720800565a64afc801208006f1037320800c94a7d8007a08004ff06319c80220801e9500a47080201fef50003002b4500010720bd00024088d2a100007880660491f400240802077001b9c801e0800125010d28802c08069d30009a0801008000df5cca0081d608028070adbac810608019ed000f788026670b7c003601c3f0008a1f048c07fc2301240006049458000808029ab00b9f8800405af6000020800101080016709dd85000a080b33f000dc8803c08000f1080025704cd710056062d2c0034054084001e1eee80002a35eac40018080002b064eb4800c0800cb317c58c803c09c48c006c,
  0x8073c1001768800a0800b6f0059dc80cc0801aab063ffc80022efa680004080b813000c90803008005090e53b08038080319f007220817808001cd008730807208086d700150c801808000e908000fb040dad000c05df9c002608002ef011228800a05448c01f2470400025adb23fc006c08063c500535c8004080044511b5cc80066572a000500fd0c0005208007090033e4823008307f100004c806c25b854002808001fd13e3cc8036a9b648009e080080501b2b4813ea52030000c5b00a8002817d82800244a49c001400a9640000c08024c502816880720800a978c480c818408022bd07bd8c81dc080159b0170ec80426800002971042c02208862870000248002db1d4800181be128002e0805f630131dc80a20804e9500136880304bc0a80036b73f24004208044ad0084a8806e059f240064035a84005aaae74000de0801e010095dc83722b7b20000e,
  0x84dbc300004880440676100018b71220005a0802ab90010fc801c08005515a3abc801e080286100328880200803c53000da880300985e8016e080351700c49480ae122a200030082743d000140801c0385f8003c0805e9f001110803e05e574023a05b220037c08001cd080028104bf49026008004c7007be880840806faf00202080700800329016e0080269c9a7c00520800ddb00a83080240800107244578802c0800df304081080366444f4001608075bb00061880180800a57215dd880723b349c002a0810f030000f080080ee3a000282789d0005a094b44500000c80360820ad3000150803e0c2d8c001c0ad9dc002a135dc8018e04317403e4082e50100016c81808dbb9402b2136520005ac60844001c037014008a0895200050162200006a080029598558480247c22ac003208149a7001b808004093df0500001880c60802c9f00321c8002,
  0x13e6c00032080098f9f2884801e278ba0001008006a301ae80801a0800175180c4c813208513802143d79400042028c2c003e08002ab03bec0801cc6ca68004a298ce4003a08031d5083b8080300800043080028705b1a1002006fd60001819a6b0001201cccc001c08001a50835a480304b5364007811b464001a08dff5500001080e208012790691a4804a1438a8001c0802f4503c540801401d558001276cb2c002a0816ba10000e08034096e2801ca0c19f4002853c9ac06d80800a9900867c800e0800683051758802e083b003000084802c08004091519dc80400801b4705e44c8032034f70003a0800fa301cfd4801e08007570e7cc0800e0e99fc0018080277f000754803408e57f300003c801e080065b03db3080360800edb55a0348008092911f000044802a080001d155a80801c01c66800060a2624004208002e709a068801a3c9a9c0016,
  0x2589c00f60805cbd0004b081ec0cf94803e406e430006e080014b00c17c8010023db4008c2b82bc00120a5e68007e028024000a080041b06aea880a416d20000c461e8e8006e0800ce511316480420e75f8007804022800220800971005634800c02dfb400020805c050004a880061be50c003c080085107f204806a01ef30001e01e114001e08005ad7ebda880e602831c000606d06000a0080033b2ab8e0865602475400340800b3f009f84806008002e3004e0c800207c59800060805437003bcc800a148a88000201df24001808025b1000a3480760828b2f0000d8800c020eb000240800c5f00f528808c635470001608016d900f264802a081a8690000908042080614b000b7c804408008f9170b3480cc0812ca10001e480280807f130016ec80d408004190185cc835204eb700080bb3450000a08099bf00510c801e,
  0x80155f005e38805a0803ab7005eec803065fb8c007e080b0cf001b18801e0822f070003e4807488af2c00c01ac1f4002e336018004a1603fc008208041bf022140801e2e6e0c007e0f06a800180c4728000c10ac40001a080003b08004cd05eb150004020cdc001a08006d90050f08058035ee000ae0957840062084e80b0002808076bbd04c011c0800be1062cbc8024088a65f00001c86720800cb90054d080900802d7100cb508010724ef000181000011080006b583441001408010fd041d28802e6030b4003c1e01bc001a080a6b500199080120810f73000fac802a03683800dc13f3e0008a0823d83000144804e1d2950002c0800eb70307588012559924002a08268b5000b20801008045f504434080300806c670006608084637c980018879ac800500802f810028b880a620b41c000e08001610237e08004025d8800780801a030031f88006,
  0x6630a4000c0801da700203c80d83c28dc00180301e401500807baf0003d482fa0800185009f8080c008016b506be00800402c3280054187410007408001f3051e0880100819c25000cd8801e0801fe101380c805408019ed0019ec807a0671b002102cbb50022204214c00ea08109570001488016331b84001e103470000c03a008004898998800060800b031264d4800e067d00000a0c837c00c60800223c79da0809608012b3002c1c80020c6df0003a6dbfe4000203056800540800dab28fbd0800a6805a40036395010002403433803b620b2a4019e08000950276208064080683f0007388042080013d01fdf4803c0800fa101c86c8060701934005402ed7c000c2c8e54004a073058000a080233304490480680804eb300b23c8024080006704d26480b8a33fec001e080782b001e30802001bfd00064,
  0x800527004e408042084f49500008c80dc25946402a80a90c402a008009710075ac815c90bc4400460801073006db0809640059c00083a1a6400c49e1bc4002602d52000165592fc0038080116f01336c80ac77243400380800823269944801e0800035095800802e0800b1b13d93480240f83f400540801ab107e984807201d7f0000c1ada38002c08016970576a08004024fa800e003cdd8000601dfe4001e080346900157080ea031a5403dc64b504016a080288100319081ea08880c008a0216d8000e082732900067480220493380054080003b37cb00800c7027c80038080082700d688804ea79cec0016080a8c1005af080ae2c2a64002401d66400444fbd3c004201ff0000220887d2b00008480981bc8e4001e0802659002f308036080148d0a441c8010080258d10d04c801445b8840048,
  0x8ca044001808042dd0133ac8088080063d12edfc8024080043f192c9c8002080017b081158800a084128b0004d4801a0707e00018080031d08003f501b01100480800f4d0b00208006090d94000a044e8000e43e7c780006080024b07ae5c8008080134501e1fc80162b95f0002c0800515004478804210000b50727fc806c08008151202e480420802f570009f880180800655003158801018000079f1698c01a08036070073548012023b10005808025ab0010e0801408a9e490000c880700800f310010c8802aad0e2c0302123880051a0800265006a2c80020800c11004c48803a34335c00122ab1900024080217d029ef8801808048f7000c78802c1e23e0002e0804a870437ac806808451d50000ec80160804ab1018eb880180c6ee8009608005950490a4804808000c11476848026080273700065080d80b4760003608064750181c4800c04dcec0012085e2350001e880660800b930eed2c8028088a04000e,
  0x2c300001da0801b730013f4806601e58001de0800aab455ba481647369840034080388f0006cc80185fe53c000e37c2980018082ba7700035880100aeaf8003c051480000215a2ac001802dff40012251308003c0802a5f002cf0801c0882009000078803c2b7a00005a0836cf5000564803002b074004808000a702a8dc8030080028d2950d4803c08000ef0d0884802409d182d00000c84820adc0802aa3021cc012c291d14003608005170307208086087d7c00100393840054a4b20c00d82fb44c0014473914007680020800021c4a8c0004231e04000e6fbba000340800dfd0d0d288036389bec002008004d5127f648022080008305a918805005cc98005403e240002e04a78400080800e9b002194806002d52400720800c771d507081960c7cec02e8bd222c05c0,
  0x851dc016a080018508003a101e8310346867fe4009e03d0b8003c08414e9000050810c08f735d00004880d80800c9d0086b88006146c34002601c5b0002ace75d400720804dfb013be8801208045f50044e48024252bbc008201acb800182982a8000618f1ec0024100004f40bdec80c20801a3f005ec0803c09f9c75000008803408299990005a0804e227d5400b0081ecbf0000c480360800335189d28813603c8f402120832d0100015882e0029c28008c0811abf000530803c0800049892388804048dd28001483ce9000ca0800293018f9c824608027950015f08074081673f0008f8800605abd4002e080039725800080665bd5d40002081be15000590804280956c007208036350123288012234a94001c3d5a2c002c7b379c0076080015b0366a88014bf6c00006c0800e7100d3188082080146f01efb4806c01b21c007e080246b03f3f08428,
  0x800d2b1acce4802e732df8003805219801f80801c8106b4f881440803c71000bb082c808001b7017ca081100d0a00001608001d301149c8036080005908000971bc019001a080471700098c80240800f5916e25c80a88857040034080179f01c32c801e08016751f1c88800c080002506ace0806c0801d8700859880a20800829228084802a034f500072939c24007e0e34300116080010f0140ec800608029210093b88006027eec007c08d02c100005480509011d4065a083c79100020080f406298800064b555c000602940000780842ab10000f080200800f07004f30803c08052b1025448803408001eb0800295057871001813a34000a201d40c0014074914005402428c0024706e1c002a6a01900070083b1e300009080380800ac133ff40801e1cb40c0082080010d01248080081e7bd0001608002ab02a60c800e08092b9009748809a94286401ce08018b9000d98811a,
  0x640adc000e01aca800400804e5f00121880560801835037dbc800a0806d0f012f7881340248500174af99a8005e082f9ed00014480427837f803f808011ab000d4880be08020a10016bc802a0812e87000a6880247e9360010a0804bb300bd04807608097eb000ae080240944b8000c01fa40006c08290650000d8800c7a1b100026080371b0006ac8054a8388c00120800359011be880d20fa424008e08251ff0008b8800c0802c9f01e660800e080269f000cc4801e0802d6102156880060806d3f000b24801c08e591f00006c80380801c27067bdc83ca08fdc003f20809af7000ee4800c66f3dc000a08280d30000f0802a09048c000608033eb00453081560800097123234800e1548380004080003b05c880802c0c9f88004e1491640018080b735000f948060064fb4002835244c00187f782c00742b927400ac18a134006208008cb004df88012,
  0x646efc001e115c68000c08005db43eae0800208128d500328481ae042f0000b4080003d0572b8800c95688000d20810e2b00011480a4454ae4002e0801aff01bca88024382c50025a17feb4028608002d70d00b0821c196578000c08002950a15e0801408018491f72788030047f38000a1a63f400240a06ec002c26bf04002a080016702ac10801207282c006604eca000220800e590762cc800808b7df7000034804e080121f0203f0804601b24c0014080006b08001c91224ed00780a0b7ab0000148022080008b2d295880320f4ae400240972ac002a06221802bc08000c10eead0826c0dea1801500803121051538806643e37402ee08000e908003c70157710046080283f00120c80265a57380006cc2794002e5aa7d000080800b51006f20804601f26c000c080110b00936c80840848f2f00036c8006080032900ac68802408072fd0022e08006,
  0x81ffe100166482d0d9d14c00be0806053002868801a3d14a400040801c990345fc805a081d8bd0000d8803004a778000608008e100c1a48066080001f099660811c0a97ab500000880d008008cb011c58835a080244100111c8008080130d20abcc801e08067ab007f48802a0817fd10000dc80b40860e5100008c801c1414bc006ed8d79800100406f8001a08000f11a255c801c0813a6900042c8006080018d017460802c029b8800420831e5900012480540c8e64000c0836fc700008c80709bf2a4002a080ca4b0091b080720cc33c0096080008307128080ae044d0c0024080151f0698f4803208003f10512d880f608007c302603c81c008001eb00915c8050020a4c001039bf7c005608000c70800115271221427408015b5013788809808083510005a88114559ba00022099864006e0841af10000408030147aa000d20807e6700028c80660808c1d0002508012da2d740012080276d04ed18803a,
  0x813f190000b480800802303000ddc80340800083027aec800e080187f000b9880061f18b4007c08000e9080015b030c5501280a0ac95000014831e52793800400800db70eb0f880742b5f40011aa399f400d208449330000c8801608b104003c6187ec000c18db3c00180800493402834802a0801127073668802a0800c6173650c80060800b2300310880380e3c78003a0803e81043e0c802005d3bc005a024d9001a4081138100060881d20c1aac0140dcb20c007c081645d0007a4803c08000df035454809e080430f002bd88010639b2800780505380108080120d015d088062970e6400a809edd40028080c917004a1c80ba2fa2a0007808000533620108080168fb0016608000bf01755c80c801eba4003a080017b061320807e077c1c00620803f5f0131e0801c08000530800269056479007a1ca45c0048085b89b0001dc80540800b116588a48114080079d06259c8078,
  0x805e4902a02080667e53ec01a408013070065548004075b94003ca8ce7c002c36f6ac00100803bc300063c807208005a7002e508018523d40009c080393d000b28807a080e0170018c4805e0dfab8001a0803551000b54801803fc94009a87c84000e6082059f0003bc80160802ec10009d8800c66c8700048080013d00eee0808a0801d0900117c802418f14401040800595004c3c8052080011902c7188078080944b002328802a08001c908003f100c57d00120801feb00fe10811a1a235c00383789d400cc01de7c024c080044548bffc828208000c1080037103cce9006a4f1544002a080004708000ad0f69f1008a0803991008d3c80380803037003ddc804e01ce1000e808000a3155dc08006085f98100003c802a13d820002a08028df00c8ac803005f97c0012cd1dd8001281bb7400145480a400040806673000ad4805a08009ad002880812c05aeb80056080009d080019103ebf50160,
  0x8678f800902b4758000a084e9f700009c80320478f0001c0800b8d037fc880e402f3d000240d9e78004408009f70028c0804e3a1024003408000c1239514800608000fb00f1508006a839e40072080035b01014080487ada50002a086e2ed0001d4800c080295d0213e48038080151f0addf480ca0800e8710e24082d05b9860003e02721403960853549000088800c3381e0005a080394d00160c801c08006c5003c2480120807e7300f0f0805c08004450074988058080050b489978803208013ff3ca85c806408052c90004ec80481885ec00321b7cd8020a08000a710649c8018b661bc000408000c70800373062e8d001e08009a90f24c0801e06918c001a08004e108006a1002f51000a01c2cc00060741f0005404096800027f5f440046488028003c08003050df98080180800977004c508042bc5fd401c208001c1011238826604c9f4026a08008ef00fea88024,
  0x1aab800ca080125f02d06c800217b190002408001b10219f8807842b2d8002208107650005ac80140801139007f3c80060800151061ee0800408022ed000c788036080181d13740c802c01f03c00b441f9fc0006086fcd7000020843208605b10000c4800c080062b2089cc800608001b74a8e688028080010d080039701993900184cb4c8003601fb2400242082cc00800351ac000608002ef0a78e8802e081aef3000b94805401aebc000208000ad02305080160861447000084809c08001c103a0448002060ab80040071f2800ce080d1c30007e48004661d4c0012080011b183ae080263350540040827c340008080848b00064480660824b6f0000b880280809f730022c8803808025430caf588058bf30b80054082d643000120811008808cf000040801208d1d2900001c80100a0ac4002a47a10800c80801b470301d8831e02f7ac029a0519b8002e0800c0b03cb7c8152,
  0x212f300042080075702f94480525840580032a2eb9400a2088797700002080304000002a103ecc016080003d080010f4b170501160805701000ed880c619465c0072963aa800600804bdf0004e8823401ed9002e00472b0002a075b34000238906800acb40660005603857c006c0804a45000b0c8070143b74006e0802f510074e0804608020c3000b04808601ed8800a60939cc00d2080004f080009d048a09003608018e502550c806e60a190008a0801a0309bf8480a60801d95000db0807a26843c001662e770007a080673f001e44803a0800cb90019f8801e0299c400c82487ec00a208000c101f94883ee080028d080038b00b3c5000808002f9033ab48010840ffc005408010b10016748032572f8000640807b01001548800c13f1a00036080016f0c7aac8126082f2b100010880360800e5d002064833c1ade34005c0802cb3000cd4800a080049d0344e88008,
  0x23cc401da0801aab014bc880fc080931f00027080089c79c0006c0cbc780018080191b0b79e8803c080008b120dc080120801da7000994802408006df00211480527e8790003c6410b8004a080150b019fac8424080006104f19481da08001c10c82c88006ca8f9c001808bf321000054806e67613000403c9030000801ea00002a08141d9000de4802ab7d8b8001208003d708006fd00524d003008000890810c4803c083b0ff00060480280808717000a1480202b19ec00ac08041930221f4800e0800b9b002548800a0811fb3000da480960caf680014093610005227e0ac048608034af062f4080560bcb840036081439500012880a0081ec73000b8882220804d9b001b9c8050080567101310c803a0803af3001290808c08002b3013f48801e312364001e08000fb25d200801208007f707f1fc8034259c7400b40800e7d002a0c801e8f6cd00006a9b5f400028751400048,
  0x348c0000683160c0050083468700006481e0612a4c00ea0800b7b00250080c6080460900c614801c080009d0f76d4801208012b90014b8801808003052cc02880e474fd600084080010d081018801e078b940074b6a19c003408013bb0012fc80840814e67001254802408024f70195cc803608c83c300003080320800503013d0c806c0800119154ce48030305b54000a0800be1157da080180800a9f140c70801e047a2400306d1e74000c08029d500f9fc80480930eb900000c80f808000a70800745020cbd001c0800151032d8480360a0d28003c4c3c2000a808003f104deb080301cef3000780800c11010e00801e75cd44000c02e3a4007a080223101725880d20800bfb2e9fc4809a0803cdd020a6081a43c7ae8009c0829ef300006080c608068ef00324c80d208450b90001b08006105c2400660801525001d8880bc08325df0002208054d84e0800ba29e8c4002403d24c0040,
  0x3df74001808085eb00177c808c09407c0004082d2e70008048044081a02d00008c80540808dc5000214802e49eeb8011a4b7794006601b258001ea19ff4004e0805435004b9080141509b800e8080116f002bc8808a080043f01905c800c256ecc006e080035f06f35081b4081a903000168802a08804950000cc820408010c907a9dc818607e840006008000f1024d8080cc08049b5000b58826478a320002c053218002e2a6ad40014093454000c1a846c003a0805c6f0019c88008a86668001809f664f000008802a0800a1f23d004800a03b730000808954d7000100806c0803fd300a4d8803c08009ef010a90800c580018007e03c994002a08001cd08006d30098f90084081d4710002c08016080006d080052704df4d008c083132d0000ac8022080317f000558803808664b5000088809608147dd000164849208001eb083c18801c051b4000300800059109320802693026c006a,
  0x21ef0000608308f50000ec803608002bd40f02880343a51b000d2080b17300120c803657d2600092080098995e0ac80300802cdb016f7c802208a126300004880f6080018503a9ec805469f18c001485947400f005b10c011a0a754e500000881c00803ed700a698808a08002772c18ac802a0804c33000420815e084d11700005c82640804bcb0007fc8046080325d0067b080360800a676746dc800c08000df13f3bc805a080483d00052881165512dc0022062838015005122800329c2bf40022080036d011160805c8c7ce80006122ce40082080164f040b78808408002690800859005df10008080275300370080763da79c00200cec84009608009550dc4d8801804cfe8004c080735b001860819208002e708004270094a50302047c3800c639a4a4006c0204ac0186080151f0f6718823a99fb5c004608003ad0afcc8800c1f1c1000022002ac002a06b1b8000a,
  0x80134f0145708088080004f08000b51018e1003c08001eb47df78801e08a5d6f000024801e08dc603000030804a080147500187c8004080062300cdbc805a2c5f20001208050290123cc8012080263f0011b880060541440024080092301b954803c080032ba7a2c4804e0abf300048080015b0113a08014080d53700863880340802c2f000f308060080dbcd00015080181cdca0000211906c002402fc740372d8e9f000a006321002a8080496d0009e080ca02f3f4024202e348006408001a51329c0800601c9a400841f1c4c009e78ecb0003c080eacb00104880100dff68001a08001010301248058115b24001a763940004c080078b009c18802c0a4a8af000010810008009050031b080084b964000100800101029fa0806c08005cb3c1d2880f6080014b01d0dc83c608240d90005d08068080074f38c00081085da1500006080042501fc04800a080112702bd1080c24a2e04007e,
  0x8011a500240080f208001eb0080d480d60802063003bd080620787ac000a0800683037608804e4653fc00268f30f0005e0aab5c005c22e734001e0805243000b00803c082f075000088802408007db426bc0805e080896300068480240801e13029f0481f415e3fc04300800355005f4c82d6020b68003220e924000a0844c2f000450805408004cf0068e8802603c514007815421c00160801327002640800c0f790800a4080443b0007a0804c7c70e8004e084a42900009c801a19d6f800101af898002408e7100008080059f027980801e0d55cc000c080004908002231b59a5005802ace400566432100012080398300464c8070036b94003c080007108002cf0d557d001e08003a1004d28803c7ca9a000141261a80028080057700364881ac02e970004215ca3c0216080509f002de0833cb2e788006c0801d1b0019d080ca0a8e940026,
  0x10fab0005208032f900f924804e08007bb003d50801e0801dc5145aac838a080001f082fe0801a080177b04f9ac80660c57e00030080274d0850c0805408009ef27989880100800df300ccd8803c1579800002080191b006ee480841a1d34002e08001750c3d9880bc08014bd0030a080ae823ec4051408004bd00c39c80260800dc9007b70801620c33400388ee574002e02fcb8004208001f7051edc8020080217d003cbc804c080013d02946c805c0800b57077a4c80ea080016f00ff1080100803a5b02c0108108d18740007e080158f000b7c80726a272000240c82f80008048478001e98d3bc005a2d7ca80084475630001809fbe000040951e4d000018808c7c1a40044e0800b6505f42481d40805c0b016cbc8018080052f008de48012080642b000f7880501bcc6800126e160400880800a8500158480260801d7d0031b8802a0800de700791c807e0801093041d98801c,
  0x805e0d0011bc8048083fd3f0000a4803c292f24003a080044f1f5db08068080110b0033208166124b24018208211490000b084fc080006d080049d0248b9002608001fd0165648006a1da40003c4fffe80046080008b06afbc8054082e75d00015c8014094822b000034801e28493000102a1a10000c5845f8006e01d704003058045401aa65dea80022066b7c000201e6e00064080033b0a4088803c024360001e0506f400540746ac0006032550006c080002f500388802a0ce694001e02a828002a081be110003cc806e0845f4f00003880520805afb000ef48006080011b0136c8803e0a829c0058082386d0001a4800e21f1a0003c39743800be06f6fc04fe073110003202b40c00240801d3508a8fc807c08020fb04e60c802a08002a10414488012081320b0009b4800c0af05c001a6bb4f8000c0272f00060,
  0x35268018608005ab0048248042094ae8000e080cbd50042d4801804636c00ba795028002ea092540002057ef8001c38e410000808001390339208034b11098000e05cc6c007208026ef00b1988036080037100a72480660210800088080025908002c5012cf100480800c7718aaa0808c01bdb8002a5acd8400900802cb7000f2c80180805107008fe481c80d59640040619efc001a0800493051460800c08009eb003ea8803008001b1080037700ff89004881f62800220802f6f0545dc801212df50006e07967c00a60801e3d018af8802a0801a7d194a9c806808006a1010ab485fe08020890cfdf880c0db49f800b40800313066e4080722d410400080801acf00127c800a1578d80026597e1400340800455446ae4800c0985a4006c0807d8d000b34801e080006b176c88806208e5c3f000014804e950f980018499d38003c0394700012,
  0x802c4101293c801802df54001208002b30724208198157bf0006608001fd03a41c83360801a0310567880ce03932c017e08000a301da6080b6080079d160d44817408028ed05658480b2081640500013880140cf4c0004e25b64c005a100015d0237d08048080b23f001ee0801e08007092013d480340265bc001804f3d4000208022e10b3b788018884818002e040b3c003c08005090065f48068037e7c00120590f0008202f22c0192084bfc50000a8801801eee8041a3e05d4018006d9ec000c107c0400300a14840020082801300007480420801181014f78801805cc7800123b67ac00661160080046080092b00cce4800e08010c9016900802424e7e8006c031ee00006080571f0002a4801808198d30000bc800c44881400060803ab706ce8080360800ac1175cfc80240800aa958bcf48090cb727400dc08050ef00af7482ee,
  0x8000c507dc28841619b83c00e208123fb0001f88290080832d004808802a0e4be4001c083d4b100003c80620803f410281d880103bae2800440800989006380801e4152ac005a0800a81001e70804c0279780002344f54001e08010a30185d880de09bd84700001c800665fe10000a03cdbc008c111f4c003c086a2f50000ac8022123dc800320904e4300002c804c09ec2b100000c81040800653005cb4802808013df001f5c802a08003a94ad8a080549a5918000609b76c004a55e4880058080cd63008898808001b418077e37df1c00906036e4003e0a6510002e081f7d70000b480209e158c000a08020c5014a60800c9cddb8005008000c11001d8801008007090d2f78808c0aae10000c08001fd00b2b880700802113012168807e08fa84002618e2100024080245f01d9a8803a080c767000aec80200bf29c00121a8f30002e,
  0x8b3db3000054809008027d1001ac4804808078d300030c808a08007c9010e188018080058100892880120f5d0c006c0803ffd02562c80661c0a7000260800e6b0894948006306818000a080374f00225c80120807d4d011d60803c08002232924e880d808f8c8005086ef58000c09a100000a049944004a1c7e28024c08a931b000040812072d580001c3673c8005a0805a950073a481e2080277f000cd0813e08009e300205c801008571270000fc807e0cba48000c037020002008010bb0c952080042d6a38004a0344fc00706af41c007208003d1080044300d681007e0807a690070d481c20801bc5002a00806c0272280030084f92100016880440823e8b0001c08006bc1b0c00180e187400040800e090061ec80060800b51034c5080380800139b55280804c083b18b0000788098080240b0023f880240800949004f70800a08004271ada5c800c0811e5d002814806c081ca690008dc8072,
  0x80066503e55880040800cfb0f975080500819f39000f10819e08001af196c3c806a080033d8320e0824ec1461400300804c1500c1f48012123680003c01b23800040801cc9001b008042031efc00a4640e7c006a02742000480810b5b0015308188080010f080017f237f4100243feff8027408008ad002550815601a9dc000c08013ed00852c8020054e3c002201e2b8000e08070e50008448064080012503b9dc800c080283f000684802c15652c000c080d9450036748058b837f401d666d180028e9e6c8c01b0080a70f00092c80460802fed01fb18800808035ef000e1880166d33a40024314a0c000e0800ceb27c2a88010080002f080041b0605b9003608000ad08002d703d41d0012080db4300037880a2080127326e704803808083ed0015f4800c01b64c001609662e3000030808c10b9e80114080156b00253082ac055798000408080f5000390803608005c90f612c8006030b5800f6,
  0x87dadf000038802208033a100045c809e08b07e9000028803408025d9000de08042080123717139c800e080629f0005c0801e069ecc001e0800841046288804e024f2c0012080154902b8e88072a8137c00120800293b64e0086d80842d4b000130801034b870001808026dd00180080080800dfd0241308064084f9d500007880300807f79001188800603e424009c083c9cb00003c8044a743d4000a0800599131b08802c0800c6d9979d080580801d23001c20803e08415d90002fc81aa080157f006a70800693963400060f73780018a03a1800d608008230af1ac8042093a6800060801fd308d5f4800c267abc00a80800bb70595748002080033b02e7e08016c1c29c007208001c100e310808402b548003c0820cbd000c30821c0d3518014acf213c024c4439f4000608034810748e0801e08596890000e480c805ee440006087fbd300002880180809b6f0053188040028ae80020,
  0x80052905be1480b2029490012e0f571c01ae06d998002008046f9001618801c0ba36000440805345002ac882dc01fea0028808037d500383080b4080009d08001152786090006087f35100007c8058088a4c002608003712ea0e0804e5a37cc006a080391d03ed90803008010c908361080142feb98000a0331a4006c344e8c005c0bb934001c01a7840030080166900717c800c1fc494000c4c9d7c003c0cf084008a08001070582f08026020d0400420803bb70166a08120035c2000a00f6ba0006c1702c800aa08028310724fc80520860d0004214091c00fc0221dc0536940f880004081938b000120800e0483040012841de0006408013c3000bb880d29c26c4000e080160f004738804c08016bd0e1000801e0800209647db480bc04a6bc0078080420500815c80be045120001a08023330016b48072,
  0x80cea70070bc802c76cafc00be080059509dc0880540801c4b001a708380080227f074170801008025f70020d0807a0800e1d28afa480a8097036500001480ae5ca970019e036cbc00248e7b840060bb2394001605070000c86757300096080260b098cfc80ac084a9c30000fc803808004070182a480040acfd8900000c807e178d88004e0802fe700608480ba08007cd0137e8803644c784004805157c0036080001164680080745e1e88000a080076d1cdbbc800c023e14005ad8d6f800480807ef100a1e880ec0833817000050843008005b3017d308032d56adc0156b9b420004621473400120801b41123c308008b32ae0004608001a505beb48078082c2250000b4800208d92fd0000208058721230001e466eb4000e09d215f000008803a080023b0800329006fe5001e08e6c3b000018801208000ad080080f01bf6d000c0803be1004674805a0802149001098803208046b10279a48030,
  0x80357100048880f47488600294868ae800bc0802581000d4080700f606000380804e67003110800a08000ad4c971c8020201cec004208006f700a7c8800408000c5080016f2eb451002604a45c001c080019900f90c805408dd04b000054805008021b301db1c80480e893c0102502370006018c55000d2021be40204080011b04aa7c812a080dc9f00621081a007f1f0011e04aeec003069e37c001e08041930035288084a78950003608000ef08006fd01aa0d0002080d09f000820802a0807b8b000aac803c4a8b1c001c35550c005008057890002e48084c70444002e3f6f18005c080015d0d67e080940de1f8005c0801529029cc080ca01deec000ca32f24001a080017b0452e0807646d8ec000c199b3c002619e8f00088080b7ef000600803008002a100daa0801208000df0800419011ae50030080008308003b903104500d82d51fc002408000a7080013904833d003c,
  0x802e57000604803a02f388001e080006d6389ac802c4b04cc006608006bb0063e8807808021c100185880ee05084400aa0801c8d00276880460800269019224806602ac9002fc080722501b3e8816c4600800026081a0ff00008c80040826f35000414802412512400800827427000bec804806a05400a80845540028080004f08002f502d235000e8bd39800c00a24880010083b113000168816206339c001a080049313f600800c19ea180030089288000c8a5d100138080021d013300806a0802c69009204807a0b4bf800420801b410020248018080ada500097c8064080179b0a065c803233a178019622ca340084080058f035f3480d40802c41000a24800a08001cd0222d881700812e4100020882bc080003d05ae108012348b34003e08000b508002510e33f1005e080cf19005214809e29a758002452f090000403769800740790c000c008004c7d98dc0803c,
  0x3c0440016032460003005058000f0086c32300012082b80b63d0004e082a121000144804e0d0ae8000e0b74540006d151f0000a0800049072d448032080037317b53880a8bd287800181e389800ac080011508003e5015a810026080a9eb0047d4804e0810c4b0013d8807c080040f0043e0800808069bb019b70803a080230300146480442246bc04aa028cc000300800ceb07daa0801208040b70032848004083f0410002f480b608dd5cd000038801c08004497609b080120802fa504365c800c366804003208019db0048b08046080dd7d00096c824e1b1018001e521e34004808007e1343e8c8046874ef0001a0828d0500094c80044e8ab4005451231c00060806943005100804e08013d90f56c4804e0802e8505b338812608010bb066f2480b008eac7d000014800a2bf27801ac021190017e08000950f387c800e3612b8002e0801bc503285c801e0800f171455008032,
  0x8068d70221348006080404302a60080780a8a50009205766402e208001cf027a28800608056830031e4802e329dc0001e18eba40014080065300c7348036026230009a0801feb0049a4800c080501b000ad480360800cb5495888805625daf4004c13d3dc0096080006d23b4288008020e48004c0da2e000c60985fd5000024820408086b3000354829601cca0000a0807aa5000924801208005db0213d8800c07afd0002a08000ef0253d4801a4cdf48001013a6e800320801c55000a4c80cc0800c070071748096026540022c5b2e88012c08004bd107a9080260800cbb10eb5c804208001f300df4080641cbc48001a11233c004c080aa5900128480d20800305030f48813e3aa0f4000208014a1019c58800c0804b1f0014b0801e08000f108d2b4806038eacc033006d01c007c087d03b000054801e08069c10049e0801e566d84007808039bf00d5cc8014,
  0x8011e700253480360800a8b008d98801008001fd0c0a38803c05f79000380802b69006b008012081928300112c80ee0800a39048300804810000bf16b9908012c67d34003c081a9750000b480fe0a7e3a100000881201771a800340813bd1001710805408071cb0004688138088d880228080008b16edc882040831c0017c08007610811888072c4b22c001e2b39b80114080944b000680801008010fd0715e08006080044502c6dc809014a2dc000e08000d3017578800a0813b29000174803817377c00cc080203301bfac820a3feaf80190080161b0071e8803c0800ae50031b0808a080269b03b00480020592b800123016e400420816a950000b0801c0802f4b0308e880206bad4800180803e77043a1884500800025110a8880340801e6d0fc42080181d4bd00078080004908c1c08006082ce0100006c8006080098505020880080373a800ea29e9b4008a080019108003b900c7110034087d731000138801e,
  0x80058fb76aa8805808c35e700004880241a64c0006008001df031200803208c47ef000094802e08063710003c080141694c800663bf9cc000a54bbf801ce0810b2f0007d480fe553120037c03ef5801c427e320000c0802acd04c50881a20800503004e6c8044083c0c004899e4c4001008001df00be44804221bec800b408006fb31ab20806c496c080008080e129003368801e07e0a400360d02b0003608083e901064c800606ce78003a01d064002605e088001c08001250a6920801e42c894003e1dbf280058080319f006468800e0ec17c000a08075a10006d880420318fc00b65d6f88000a2af06c01200801ae30061d4804a0800067080056504519100ca080085900528c82120800815003c58828e07b29c000401f43401160807a690002a8810e0800d0f0036ec81f20806e15001e688022084c72d0002ac8012080004f1b4a408026,
  0x8003c701538c85d008002b3008914801206b8000028089afed0000f08014491ee8000a04293c0032080f4af000af0806408128cf0002588036080c401008c1c801808000e9012dd480ceb952b000120b88a400120800eef0da458801c4aaf3000060801a3500153c806c01b534000804a27c000408383d5000594801878a43400022350a000400837e59000060803203863c000a0708480050066c0800d00812a2d001b488008080028d0aff7880cc0509800042082896700062c83ca082f93500007882c0050be800780802f5100ab58801c4a9dc0001a080094901c154801608017ff01c02080262272dc003414d084002a08059e30002b880380800de501aa288246090934008ec8d24000020800dab026cec8054080032900499c802e7eb74800300c7bd8000608003df006e4c802c8a4064000a082892d0002a080480209d0008c,
  0x8001a50b3b24801e081aaf10000e8802408013573bf42081f2081b0250004cc81da8b85c80250080075500970880180800a8500d6c8801a080035505e2dc80120806253016f608046080793f002d0c800808004277d4de4801c56286c00240a49f400900800b9b00726c80201000013be42548030069f5c002808007b50a850480367f19b800480cd608004e193c5c001a0806b8700294880ae04a8c40106080006b0252c081d008003d100452083fc080d8e9000a58801e8b1b4c0018313804006c15ca3400169a8df800060803079007aac802a08000df0a66f8800c080010703ef4081b00808fe1000ba0801e221b4400260862191000038803a0337d400120800493005f408086080028d0544b48058080f7e7000294800e080169f1ac7f8806021333800948145000066080005908000710c149500140809445003034801211a81800220819675000114803202e9c001180802e6f000f3081a6,
  0x80410b0005648032080873500037080300800199080031302ddd100280801af302982080840cca380026153bbc0072bb2698000c080026907ac90801e0b8b4c001c08026f501184480381fb03400b8080015104d91c80f201c56800cc081a8f700010082da080026568e65c800c2dabcc006e08fd68003c0605e00046080044305580c80180803dcf00a89c803c3d5c6c00e4080010768feec839ed96118000608053470261dc801c0b36ac00602297ac005c0809241005bcc8004080e0030012b4807208008cb0bcd00801a053bf4000a02ddf8010a0216ec001808111d30039748030758f74003c043154001c2b9cec004a0864f610000b0806008000c1091ff08064080098f07a9b8800801b3f8004c118da0003c0804291000b8881fe567b3401dc1a33e40070080050965a09c80125a2fd00044029f78001e081133900121c8024,
  0x8000e30173848012061f58000c0801ec7042340807008013690275a0804e08858350000e481500ff954043e140b38012c080a129001d70803cb76108003808005ab004678801e09686a3000014809a0800517d42758801408001f7080052f00d5b100d223a47c0018081471900016c804c256f14004a78cb50002a0805f65001c0c80900e8b74002e080044563b280801e026cdc003cdda48c001eb964f00008a0738000423223f4002e08015b5049b608014085af2b00002880720801a7d002a8c806c794c7400060d3eb00048082ad8b0000a0806408020ed0a00c8800e085b61b0001648004080096b00354c802a59d4e0009e10301c0004058704000208001fd1a280880a804a9380238042a68020ac2c2a40152080e25b0006e081a808051a1019950827e0801543018e148024110524000403ad4c001208000832b5660809008060d90054c08006,
  0x80049d031da8801e65098c003c6d56dc00a0080041b003e1c80cc0f84b400380802a25029b1c81bc0802ba90020b4803008079a3006244801c089a5c100003c800c080065379491c800c08109db0004a4809604d040001e209a84005402042401760839c1d0000b0812c7e366800c00256a8002808004cd004f98806808001f7d4efe8800a080265900471c801e0c5fb800740801039003440810c08014d501168880b6752af4014e959ee00002080e7f1004e5c805263d7580042389e44001a08c66d900004083ca0801c4f021bac80ba08002510674588014080305b0799f08040080031d011a908026084c6ff00028c80be0800c2f00562880660801297041a5480600800175080017b00d2b5002a1467d8005aa1d65400da5c7100003c2ff1980036081057300032c800a0800f6b198f188008142ef8006433de30000608213c50003cc802a080b1bf000a50811c0c9938004e,
  0x734dc004a0800b470057e8802223b4c40024d6440c00389c040c00300801583000d248100a6173c005c08000b308000df01f4b500d20800281d100b0810255ab9c02b6080044315e34080620ed6d400a008013d9005514807815e85c004a01b938001c05fd00002608006a1097aa4801c0800dc9049224800683091000ba02eaf4012c36917400e064eb84007c0806d3f002b4481c20800ce30579d8805676e5a4001205df580030080051109855880120813db300055c805410b014057a095fb8007e145e24000e2848a000240801c8b03d1f8802a0869ca700007480340805aa100b5ec800e08004ff00464081120800305004b24803e0972477000020800632d3f400160813b8b000768803c7fb870000208091bb0016ac80580806fe90024b4802607e1d0005291220400420822cd30013c8800e08140e900020c800ca1cedc00f6,
  0x801ea116ec20811808012410d881080b640f97c02580812dcd0000f480ba0800a1f7634e08082031b5404ee38cd4000160803d6f00bd84801a1000101014020800a100006108850c803e046eb0000c0816a9f000448800a0800fef001164802a0802581000e70807e08071e100747c801e0800ceb0133088002080083f05265480941f011c000201cb98001028c6c8008c0802b99037090801618a344003e7b1ca8002e0802263086eec8066087960011a08023bf0812c4801a1be3a8003c01a08000f00450a002f80800d0f00327081aa080013901b14481f208006852801e8800808005d50042b8800c0800b89005fb080d216ba1c003008017e9188864804808197270009ac800c06c1f4023a6d26b000643704280018686f88002a0802d07037a64800c072dec003c08017ff003d5c801408031ff009424803008037d505a8fc801e08018431303308048093b000142,
  0x7750f8000c080048b0d3770806602937c002608023a70924c8802a08001f7021bcc801017bf14003e083534d0002f8808408091270059e0806a07503c001e08f730003601c17c005a082b1050006f0805c082fb800f669a334005a4eea0800840332f001500bfcf0001003339000240801069002e68804a0c4938300000480a60216d800300c2d18001408005f30138208046080804b007fd4800e4fca9801545a837004ee08091ed00019480b20801ad7000930802608028ed06958c8022082ef3f000840802408698270000788066080141b01785c801eafe4b000f602fcf4009637576800060f9924000608008dd8550c0807a094d3a100001c800608006a1018940801608008274e09e48026a9b5680018203a08000ccdb380001022632000180800e717562d0801a08002e701ad4c809a08004c10071888068071948000c,
  0x525300048083d5df00006080060802485001224801420eec4006a08043b500067880541a87d000a472a6180082020b44009608002870738d8807e097872d00000c8014080060d007f0c80065e43f8005a0c992c01146500a40016076c800440080169701720082c42470880042c8fc84001808006237fc084808208000df019ec08018883f50001202745c00360800e1d03f60080d2082ba8f00035480e00f2254000605fd50006c7a4988000a76854c002a0399f00012081ffc0012080015d08002e70382990030081afbf0002288084153420005c081762d000ec8806a08a2340098973ccc001e080009508000e90adcc900520802be700348c800c03759c001e083e3fb000090817c0413f8019e080157d12772482c807865400f2080ad450002d8806c7e10d0001e09941d10000148004b3a1ec002408172450015cc804e,
  0xc5201c004808003df026924801c08002576241ec801208949b50000f08036080010105f964830c081e911001044803c076104029001fedc01020bc17002200aed5000260800d2d09b3848030080249b0b8c24801807430c001209144c9000050803a0800d8d00ff54800cd15fec00440c7bc0f000004801008011c500beec804e0800199080033700e341005c081077d00017880400800cb30096488138080032b088518801e0b1594004e080033db2d9408002077d44001c080010f359cf4801e0800f53001a58806ed54bbc006604b0a0007c0432a802940800373006f008086064fcc04ba0800b7b01de80802a0800bdd0d401c804a0826405000f688042084650700006480046821ac0008080215f000fd480240803fad01307c801e0800bb72f21988048080303704d648804e0ba6b11000004805a38dfb80016080827b0006cc805c08027b900087480060800db70017f8814208a5cf500003c803208129dd0001408028,
  0x2aafbc015642834000080801583108f10806608009350051ec802e1553b8003208052930138c4806608001fd2ded0881de082688d000204839e08249d30005208012080e54b0040cc80660800c5b0106f0801c21e4480006080143b040b0c800c080026900a3d480260800943015d58803c0b05f0002a1c2c4400720802635004f188078046f88001801afd8005e080021d019b6c806cadda2c00360800d2d734c28800e066e6c005e134a6000e605e454008e4491180120080118d000d38822e080085f1fc3a480e40ab81c003e6a8da8002a2f4244003093362c0144080179b00243480d21d1218023abe56dc004e080051101e74880dc080015b64155080aa0800b8d002aac806c076bc4002a0815151000110800c0800aa90045288082044064001826f66400420800a9f3b2020802408001392028a88050760b88010608000650570b480c8,
  0x1c71000262387b4000c08013d90060ac802a871f88001e5b2b4400220a1a78002a080110b01aacc80f0080044f2cf754801296a0e0002a3494dc000e209110001256dee4000c080109300179c805a08030cb006940804008018550287408006080db6700018c80b403f774015c0806df70068ac826a08006cd289ec0806623f0340024282924002c080beb7005b3c803c0800c7718c0d4800609a631b000010805a0807e7d00093480420800dfd02c648800608001eb613154803608003970ede608040080005308000c5061861001a6123c402fe0d809000967da99c003204c220003c080122b0f9088801208010250052fc807e0801bc50009e881303edfd80110159898002808006790043f881a60ca70bf0000048016080152b2eb78080260801ba7001b4c8024081489f00126480460807f330004e080360a00bc001e08002d700850880f00830df70002e880380800f470ae298817e,
  0x56abd0007a08125b900022c802e0800989159300801e080a76f0003cc8002080177b019dc0816c0920eef0000188032492f7401c802b87c0004036b04000e01f7500064080023300931880f00cead800140800035369d00802808d8700014534cb8005a080142f010c6484380801f0f0585dc81e64d45c8003a085eea900006c80420801a232395e0800c08018b30081d880901354c8006c08003b300a5908020039e300010080062b63f6f080541294f800120a3153500000c804e08009f7166ae8810214eeb4010a0800c95003d10804e9fd3fc004c080222500186c803e191900001e080812f00060480708a5cc400b60898453000038804208ca8a1000014800a080001f08002dd287761006c080260f0209588018080082105f568805c08016e5001a2080820e6a240030dd922c0080080052f0040c4836a08001673844688086041a4400fc0800923001b44833408017770029f48066,
  0x835d5f00075c8062082d701000050801806f6a00012073aec005808007551774748032026368000a323afc005a0295e000188cc6d00038265340000401d388004e08007cd002bec800615057000aa1a2d8c007808008532ea444807208d69b700003882c8154ff80170545f0800e20384fc00d2081030001e08015bb083574800c025bfc008408015c508c3c4807413dcbc0324c60b0c0024227e9c000638e9d0004c08000bf3d957880200c8278000a03eb8c003008001e7aceaa4801e0532c80036271764000608014a104f470801e08004810455c48044c5b18400ae05261001b008007b5012590822e4956ac020a04ad400082b464ec00120649f800060806fbb00054c807e09148b10000308012031f44000670f1a0002a07623c001470ed4c000a,
  0x1a214000202bd9800ba0809faf00049c8004080016f01ee648074c1f80400340801df502d33c80420984d2d000018801e08095cf0018cc8054553a1c001a06b6e0003c08001eb04f8c880a04356d8010823e09800e4152610006c08000c7080011901a9890018097ea800200802ff900a5e8803c0826081000070803ccdec38000a08402400140c1b931000004801201ed78002a0e9f9c000608496d50002a88054080038f095d70801813c3c00064082ef030000a880140800167080033d02b8b10096080293f000eb4800a2611b0000c0800829007b48800e0347bc0006608a1000360800c0712d0c480d03c4f1400de0800ed10080b88014025a6000363cfd6401621efdf00208151b60027651d04400b6917398020e0228e400e0080135d02347c803a08000ef24e0b8807e08005d509c3e480021e5bb80048080016f066d48800a,
  0x821941000d688018080075505824880021ff0cc000a0c2b50004408202670007b88048081b6d30001b8800408004450328b0802c08023c9003118800a08068c500843c802c034cac003c02af2c005808161210006548014081b16300076c8034440de40048083bbfd0000fc801e0800d03065f28804a01eee400540830ec004e081311500181080460805aef000b7c803c080127105940c83c853c0ec00a2080f8d1000578822e035ccc009c08004a90d1bf480880810ec10003848012080016136963080020801ac900436c80fa080059526cc588014083da0f000050805e080518f00b1b480080807eb9001f948078080399500064c806c01c444003460315c006649e5b800300f22080030080038f00ebc8803c08000a325e6308078080002f124f80800e0387ec003a51ef700014086278000a70ab2c001283301000de080690b00887480260800161026a9884f00dde68004e,
  0x665fc0126384ca000820800fb5012bf481d6080014b080030503107100100800ed55f9310801a44ba9c003405e2e4001e080305908b458804e0801da7193c8c8020088190d0000a4803a18256800080801981002128807082075800b6080277301082c8042080c1330024c881361dd57c0266595190035808011590b2e60801a0557ec0072839878009a0801b2f211d04803e791ed800580bd738002a08005b300bf4c80063000003d762e8800edd0c1400060800bc30ab4a0807c0804f09001ea8800e08200f900018480c40811ca7000c54805003d27c008a0831e0d0001f080d0079ef0006e0853cf900008c801c3dcbe400ea06ef880012125c64001208001c90800295019bc100360800eef00a4f4809e0860a1b0000288018177448000a2d156c002c080b0fb0005cc807c34cbe4003e0800a99001a4881a208122d1001f8c8294725f04035c16438c0016,
  0x16193c0130082a6770005c481c208000830800397061939013808000c5108b28800c080003b26400080c6038bbc000808010a513903c80600cd25c000a56d930006003cc300054dcb4680030080b5e7002688813408002c50083e0836407a3580054080232900855080200816c67000a1080120802d7100070c80460847839000300801a1344ac00240804d8303259480128e37e0002a0800035086fd4808a0321f800b40800e172e91b082a60800e6b009efc805e080552b0313c88056080058f03c0dc80585d31ec002a01f068001e087fe7f00003c804e08009fd02b5008018277fb000a80802f7500078080c030ae0000f2080089b02f5b48046081d20100039080080800e090b3c80804608221e9000c3c8006080350901165880062bee94008a08000df3a660880800803cb5000b188082045114000808000e3351904807c357ccc003208002a10dccb8820e080062b9f615c810a08021f10dd398801e,
  0x80003d08001fd08ca010014080060d07cb2880121b72ec001008004433063cc8092080f42b000190809030a810001e08002b3007dbc804e08064db0006e880845ea090001e08025cf01045c80101b70ec009008024cb050f9480424dfa30000c756ca8002a08005034a034c8032a98e60003602eb4c004608038c502b9688054080038b0800493005101042c02d52801c20880a5900003c802602abd8002a0f4c0400480a943c00760253c801b817b67800760805d130072cc801403029c001858ce3400de034228001c0845c470000608044a5c5f8010c3183c0000609ef94300000c801e080008908002ab0ca5190012080015b00eb2c8042080077932c25080140697e8002a76b7f4040070a2d4000edc26b800ba63323c001e2260e8002e0805855007224802608e512700002080060808b5700c77c803a1faee0002448c7980056,
  0x8001072151f0802608001f300d3e4804e08f51a70000288018080061702396880040800fa10016b0804208195590019448042403b4800aa04b794010c08000a7085dac804a08022b703053880100809a57004518801806e598003c08009f57ce240800c157e48008aab4df401220871a3d00017083a0080957501167080cc04621800f008008ad00583880a80472c8002008034d3014e28802860919800140571900024080042d012ef88030080e1f7000418804008009a30212e8817c56f75000a20750f400180808fd50006d48078ba409c0046928200000c08002690660a8809e01dcbc00540803847003c2c80100808c3b002e5c8006b87148001808002d70569b8812e081988300008c8126080017f017300840208001070b3c2c809408007610cbae480f29c0770003a05e4c400360803f9102be9080a8100002b549fc080c6081181f0031d480780704340068080cdd9002794803a,
  0x998b28004e0617ec001608000e5080013d013f5100980800ceb09a30080820801f0109a5fc803c08207ef000234801208000c70138608080080038b0357a081b608b355500005c85681e7df40044080d96f00017c803c5bba1c00a20ab560000c0cb858001e08005cb004cac804208032b30005c880ac08009ad765090805a05178c00120806a8d00e0888030094acc500001880429c74f4002405454c0012080a2d7002a78800e35894c00420801b25001808800c04cdb00094080166f02d978803c08006bb05d87080860dcf340082080222b0ac1a0800208016390032848082115d88005a426d2c01280805ea500a38480820800265ab6f30801808011050031e08080080112700d0608070080002508002cf125a01020608001cdc7a774837606dbd800b009b6f80022080013300f624805008106550008ec8060085707300016c80b4435fec002e0802dd3003840801e1f67c4007808003f1040ac48072,
  0x8007bb02a3c0803e1ba2c4001e1411580004080148d004800801a0802969000794800a2efe7800b6080107b00351480484fd03c001008011a52f2efc801e090ba00036080055131b4a480d2b3b590003806e6e0013001c08001fe08040bd02769c820c0419d400ea290fc802f808004a929f2688026025ae40022039258002c0800f53006740801e0a7294001017dc54001802d8c4007408006a30172c4800608000351f5040800ab5889400d208036310095888014080004f067520802803ac5000f80800ed50032e08040303420007ed68d2c00e008001af27eb3c81e60805123009c3883ea08085a50003ac8036042b980010370ed800180800ad93f7ea8805a082acad000c54808a3993c000c008211b70005408150080029500aaa08026081e6b9000874802403d18400220800bcb007cc880020829e850000648064080008b0d5cb48002,
  0x803a1f00d474803c081884002a08001cd08003e50127790046080178d05de94804e08569cb000210800208002cf10511c807608016a90d10a081282cf3f000060806a910038cc80120925a0008e08026ad003f0c84da08018d907c710823a487af400025d4778005438a530001e080a4ad0009bc80f40f6264002408097f7001b3c802a0804adb0055508044219e980078083681b000218800a080061100ba84800e081f4ef0002c880100929b8000208038dd002774802a0800a3102ed50801208007bb295cfc80220827b7b000378806e083632f0004b4810e2e40b0008808000c103066080020800025080051708822d000a2ae058012e0862d2b000044800a02f088010a0800b51012b9c81b0080015d032bac81e00e50f4030c086ab1300021482d6053620002408075e500f0b8802eac7fc4002a080010109bad8803012a098000c080218501a2b0803e01d7ac000a08004fd007c20805404e258003c,
  0x94674003208000350800191076e0900180862a0d000278804008ce0800c039aa58009e080091d00d9048016080040702c2e0800c08003d13548e88048080b465000318802c07eee0005a0804e8b000e3c81da08003cb00459880160800bcb00258c8038d026040030028aa40028949974007ad6c2e800940801b3700291083060802fab00ca1481500801aab0009e4833eabf81800060f2564000a0802db30193f880500800329186178803a131a0c001a081ad23000e808022096c00f00000c801e08001390189008078080179b0d65908096080002f08a9b4803e09ce5f5000008806a08005cf005154802608001330376e880d808104890010a8800608013ff0015a4800c4f41ac0010226e0c000c0849a0f00003c802603c4900006042f94004203c6e00030bd820000d81364f00040378ab0002a080166d2a1e6c803e1e4d0000300800af301a0e08022089ed35000024802c,
  0x53214c003c7c45bc00929dd4b0000412f828008a220bcc0092490d30004c378ac800c808037f70131088030c70108004c62f8500038082459b000400801c080c51b004ba8807e087c375000024800608003470a044080a40800251adf60885c441d97002880800a75001ee0800a0802fed08f52c800c0800e8f108fe4801801d4b400865531980012080042d0a45c4800a080000d0800287735b41001e080307900f6548078080ee0900012c8012080006708000e50457b1000608024790246848096080486d001008801208009fd001fec80320801da5004bb0800a08039bf00cc3c8008080065b08d34c80180801ba7031a2c8022378b28000c4a3580002608002930630f4802e4c23a80018080ab07001848809608062ff001854824808007375fa1e4831608001bb2fdcc08006039b640006080028d00a248801808001df01c2a8807e0800c0700390c804e08005d10167a08012080926b00c0e4800e08001c900e7a080e2,
  0x161f1c007432eacc000a08c268003c080004f07248080060818f59000fcc8006080006d0800265076ea9002626a83c000c080bc23000cbc8018a1a4e4001808023b10007b48004097614700000c82820733f80114080009d08caf080c2130f34031e08113ad0029b08232231084002c0800e870261a480180800d1f2ce15c804e080017f01880880a0db832800120b91b400020831e2b000140803a419064001408dc4cb00005c8028080170f0015e4805c080011b0284ec802ab9081800be2a2f7c00120df18800cc12a29000c603aaf4002409f5f40006284130003208023830053ec805e045e100074086044f0000f880940802c23064680844ac77f7c0336239e80006c080116905575880020833fa10005cc802a08cf4970000708060080b2f9000370802a02e4d4000c083d1570000bc804e0895e6900005880165417dc001a080004706a1a8805e,
  0x23f600016080018d0201fc800208188330000d08006089829d0000bc8004080101f1d18f480320948c80012145b2c000a8b9d4000260c30073000004802435cecc00361477c0002a473aec00f44b4c740042080017b6fc480843a08012470027ac836c79de6400487a5b5c0048643fb401cc0b02440014086545900010c800c51c734005a080076100ffe8802e08009c70032dc801857f18c002c08147c70015ac800660dd38001c0801d75015960800673dfc4002469c0540078268e0c00380d77440064080009702ea7c8036034188008a08ddbc00500ad6cc00340806949015e34801a08002d7041488803a08021f500264c820035080405a44203e4000e080a43b004570801e0802a1300d7cc800618fd2800283a4778007e080179f00d50c802c0807d8d0002b4815a7167900032da1a9c00ac,
  0x8000fb036dbc800c08014a100516c8084080501d0003548050080169f001394855e080327701aa5082a011977000480e67a0001608132a1001efc803809381bd000014807c087046b00009c8012080004353c838805a08012df005ebc8006027648000cda36d000a808006b90033c0807e080d36900096c80060520f800260804d05004c9c801601dc400008080289f06f43080100800f7f002250801e0803259033924800608007db250ff8802a01c95c002a080eb6f0037e0802c0cfae800cc05d71000420780ac000463a08c002048ec440042083bb490000a0801c12aba8000c0802500018080037100d9e083b0b9a800026e083d93100003c82c40687fc00de0ca260000c08203090010f88038080eac7001eb8800c5ad0c0001c084f1570001f880540b93a0004876e09000860800e0900ad44803408003cb192c24804a0802f41000e18803c1b0a900018,
  0x1f8c0001210fa1c00b4099523300000c8056023e48016c0808b57008a90852a0800ffd002a74802408094e700026c805808046130018e480201485d40004412b5400560806f110135108012284edc000457bc7c002608d6ee90000288004080a0fd00093080300a5f90005a080280d002dfc800248683800100834ecd000708807a02b4a4003a08007c3017610800201c15c020a9fa048002208000a308000fb031c15050a8e4b200038774590001e5d0f64003a032ac0003eb93c2c00100f5dfc008c02afbc001e080143b197030806c08035bf019358803408029ed05a6908014d1d5f800520811f63004314806c08011a103e5bc805a080013308003c703d42900d2984dec003c0800ce500119480081e8dec00420802f29076d08800a0801697001e0c803c089a43500002480081ee06c0084a7a40c000a590730001a08002952f44b48118,
  0x803121001f8480ca080a7650003c081b6c35bbc0074080048b75d96480cc2a8fd4002e0801aa70d6848800608001a3077c7c802008006ad002f5c805a55b758004cb0b02000025577ec00d6080494503e73080080810e8b0009e0801e0be6dc000a1447b00012080013308002c5032f65001208ffb0f000018807acd283c003008c455300002c800403351c00aa0c5d38009c080004910f4e0827612c3a400100804a5700f684806e0800355093188809a163d4c002c934ef403ae358b70003c01ad080006080952100484480280800e9551b454804a0824ae70005f880360d789c000450cf64002a71dde000120801e4f006c24801e08039b300d440800657c3cc00020816619000550807c08001af080044f03037900600800a21a5d9f8801e0801ebb00335480020806b0f0013488028080100314515880560800265a6d12c8084080006d2cac7c80ca021060018819a6300028,
  0x8008054bc2c482dc09d780900000c804e08002bd05a618805a14e86c016213fc2000380c4310000c0801a170dfb2880240929127000010802a0e46ec005808021c1068a3c801408044590273d4801e080631d017b588036c6c4e40034080dded003114803c029604000e0cdcc0000c33d678001e0799b400c03b85c400700801fe703e43c80320800185080021d02a729007808011690058288010421b480036081badb00059484200390e401a4080085fc56c64803202b340008a0800bcf001e94807008004a302d83480981a86cc001e323aa0001c0f6e28007823ef38000c0834471000060800c0800e3500a638802620c30c0006080cae5004810800c08d14b30000288012020644002408000bf47be94805e08fab2b00003080d8080028d008c4081f4307b58000609149c00340813feb00063c807404038400420800cb90064d880c60800509050954818c,
  0x80fd1900528c81a00802851014dac847e080920300d8908098d50c20002e08004090681fc80320c2e60013c0803ff100064880a8082345f000a9880381c94d80022115df4005008017270211e48034080047f045b04800e08000ef0212c080720800bf51a302c8064084403f0001bc804e0800acf7f8bb8800208066310059fc800c080017f01464480040810df500014480060800125080048b01ab6900320800e755592dc807608013af0017b882b8dad9a8009214f9cc052c09117ed000024803ed207300078022a60006c0801a3f002608808808001df080060700a9690024043170000c08000a3042d6880141fb050001e1aecfc003c08002cf08002dd006e85003c01f8f4001c0802fcf005f64802a0801183000e28806c0800f67023fa080020800dbd00455c801c0803d33001914806808010790d4a5c800608001c15159c880cc0801c55000bf0802208bbb05000084801e043b90000c080d4f90001688018080572300139884340800ed135cb40800a,
  0xf5c60025221008c007227f09800283d7808003c08225430000908062086ddc500017c8408089672500002c80060807f13009ad080161a4a8c0036080be7500724880300800e95051e58806e0800175025eec802a08030fb0106b8800a0b01b400120800071080013d050f7100420838d4003208462cd0000f880960800ae70088648028de144c00842bbccc003e0802d43001aa88076080181300099c80d20ae768002a5341ec063e251ae800220832440024080587300210c80680d9eac000408067450006e480380d8484003615bba8007c080019908001bb06807100080800115033e00803a081171d000bdc805a01ea980074080051b0682f080e2913e6c00f80800337004edc809c0542fc0096058978004e08044510423a4807808015971fb73c80460f1d40005a08025f90166448026080011b08001eb0170c1004601b3b400180800ed11d8974801a4ac3b00022,
  0x803d9702160480820802bf90014b880ce127ba402e2081d02300038881ce0801e9505c044813e05b580001008001510800595013da10026080188500516480060803299000e18805404b4a0006a6031a4001e080048b0075908068080015b408380800a0817b9900063c80060800a610155a0803608125cb00062480a2139ad000a808071e1000a20801e080060d0e8f2c808c397274000a0801591009af8801208001a30484a480960800cb30b5c98802609ba440082065da8001e023d24001a27c41802520822d0900007483ee08008714359a880060802f27024dec804e2490c0003808000ad080042d029cf100300800acf032db080a008008510126308006080109d1dcc1c800e8ad538001e080da15000bbc806001a85400221dd1680012080003d080017f05bfa5006e09b93800160e55cc01aa08013ed005ec880d813c128004408004fd00f1d080420c4a4c9000004805a08057e5022898803608009d900b8548066,
  0x9f91300078034fa00028027ed000800812e0b0003b081cc05146800088552c800127a2cfc00460800083a0c368800c0800a3d09b820802c43562800880804903004c688032086748d000104802a080c18b00a4008094083ae370005288002062f6c0012023a50006408018fd0febc8800c082fff50006308026026cb400b4493d2400d60801bd7010e90801202d14400da0df9a80090080886101230881d408143e1000610807e08623a500014c81c203a31000de02623c0046080102108f95880a80c103800784ba818002401f08000062303340026081dacb000ff88160081dd1300007880c6cf6f24000c08005ad54ea84800202b240000604e34c00040800827040944801a08070cf0036288024095eb3300001080280800175414ae0801808048590129f0801a6e2a5400a608001a56cefd0801408fbf3f0000288040090dc802c6,
  0xaf9a700018083476b000840800227fca4001c0800c2f0070148002080002908001cd3a2c814108080560b0031908012146cbc001001baec002c080172313cdcc801203f890001e1852f4004e080206500b7b8802a09dc07d0000148016080048b00f378809c181c200072197fc401200800061025ddc80e00805e85003f6480ae4a89a000e22f760c01dc69391c03cc0514ac000c069184001e0b01255000008802230123c000c080103d10f20c800c01d43c00aa08064670075508024790678002408edcb3000020800a23465400fe24bf50008e16c3440180080202d02e59c806808024d900ae148034080895100030c800c080024bc4d45480246cf99c001a2273a80004080b9d10052e0801a0dff54004c05ce2c007a6d5b60014243a5d40068062a7c0388088b5eb00014482280829a2b0006b48056043d000018,
  0x812239000bf480320f6608002a043ccc004e080028d601cd88022087badf0000cc800e0811ed90047c8801608027b301d7548030080115908331c80060801613040770806c9d0548001a55946c006a08002b300e9d0800ebb4c9c025e186b0800220364ec04bc33e5140018080415900986480260826941000f408034080075500643880aa0803d850004b480b8080099b07eb0480de081ff39000348802a08115b10000fc801434b0140078be6f9c001008007610d24a48096080009508001e70269a10014083a8bb00015880180821df3000818802e088f4bb000024801e0801e4f047a30800c0801dd70007f8802a08023510007a480023f20c0005e08066b500474c800c02e3ec00300802027011eec8036048420000c0867a2100004880b014c198002a2bc0f400060809445002128807c080003b08001a306b611003e080013d054ecc804e6acce801f60b2e24023408050e301eccc8192080867d0003c082e8,
  0x8001a5009948808c140690009653d16c00160800cb90020b88002096f5c00540380ec000408435c7000084800230286000a608008ad11fa6c806e08146a100011880469ad724002a0803995038b988074067f10001e087fac000601c9480064a3fda00302db32bc01d406364c0336056918000a0807bc70021e4801419daec003a08009550f4c3880600807621000fa8800c1bd8c000b40800b9b039a08804a08017f300226c80944def14001440caec004c05c34c00380840fff0005bc805a81c878000a080058f006d14801a080955f00bef0803406c168001a08012fd00322c800c0801ab10026fc8058080ab4d00b394803808fa01f00003480ba11c128010c080028d18e8b082ee0800029082cec803608006b90042a8808a02ebe40008027784006a08008c301a1f080380801597185f6082ca01d23c010c080380b0007ec815c,
  0x7116a4004208022850066d08028080023b1a004080a2b503d4010a08016d300588880160800ad907ea2c83f20805b79000988802808000c708001c9142ff905b20800de5045a2c80323539c00006080753b0007b4802e089e76d000078800c0800269019d4080380800f4f082a9080184416e0000a0806e7b00d3bc8012080079f0ed4688036cd461c0014080166900457c809c080343706ad9c803408050d5005004803208018fd0078b0803408aa053000018800e0800f2900cfdc80220800cc700709880a20801cb50011348024088af400e00800cf70087bc80ee739260001e0804513005cc48008085012f0002e480462a6c7800080de6f8005408005990936d0802a05f854021c598334007e6208b8012a08002ef2ac06c800c1c0674003e052ba0001c76bd08057008241a90008b8801a237f2c006608000491cd158804616e5f4002008037f701874c8010d0290c002408912590000548006,
  0x8157b7002a44802809c93c000c0579b4007e9b50f8002c1508c000100d58a0005c03fdb80012080043f00c6bc800c99d784004e0800abd00ba50802a080a295000244800406af14007e023898005c0834961000580805a368aa4006c69b32401a474e49c006693322000e40800347013c18800408152330005d0806008000d301a8b0800c08002f50132788002081b9650000bc80a87a2fe4012008000bf026f0c850e080056512b29880440801dc50b4400802e08132ad003e6480060848bf30003d880180800d810162a88036040104002408000e3058f8c80560800fd1040688801e36044c0094dbdd34007a080001f2ae990813208da7c01c0086938500015c803846d6a4002208030a901a178807a0800095080035f020775000c08011f5041bc48048155d34000416f01400060800a9787df68801257e244005abb4190003234697c000c,
  0x30fe24000415c15c00960801139000dc8804ab33aac00dc08003fb0c71c480022559e80040100006b4a50988032080d16b00362c80220364b00012558624003e18b57001480801c4502c6a0852a0808ce300079c8370906bc400120849dab0000788008080629b00db688028080011901681880243e67600018052a100018081e1510014408006080566b0007a4800e1990a8000607efac002a1e7f580018102e9801261253bc0018080665b019214803a08003cb100ba880080e808800060a815400d80804f8502c95c8004077c9400620ba980002a0805d4f00040c809607910000122782ac003a01a92800d402a4c000460804adb00122481be2a4f58013601c8e40018144d2c00442c1104003cb3a95c007008006ad003ec480bab7cdf801e0090d4d300001883360207240050,
  0x87a1650000b4807a23c840026808000f19eb950830808001b1041ba0812c086e1eb000088804603770400b008122c90004c48022040c0800300800b8d595c98801a08050030022e4802a080613901f0908018080033775bec0801c0667c800129cb97c0002021aa0001008003fb012cc0801e58125c00ba0800955001c5081c8080013917e80080ae62b914012005664c020608001c922878880b8080041900ea78808c098ff000242853e8003c519af0002801b6c0001208003a90944c481581a0d9400e201ac2800f613f854001808002ab58e3e4801408125c90003bc80040802fa503ba6c80320807e7d004c78801e0801d390210bc805a05661800d0380928009607dd84003e2cbfc0068e0800eed0279848048047214001407f444002e0ef490002c08000fb12c3688042083256100011c800c199dbc0018080091d4152ec8078,
  0x1f471800025c9734008403b80c00e8081f9210014ac826a0a44a8025403643001c61542cc00ec08000a32c32848022080142f036fa8801201d5ec0062081293b0008608072081f79b000094802808001150800223050395002001c0540046024960004201eb7c002c080e1710002a4801008418cd0001a480720802da9002700801e0540b4000608004cf0424c8807a08029030010ac80280d65cc004424d75400360801a1705c18080c6080f413000ee480d20801525001e108124083f8a70000a881762bc37c02c2366048004202e194019a4105a000b408029d5004718805e9fde84000e08580c900016080a20730dc001c20951400480678cc000c0804601000c84800c08021c705cc7c803608003c700814880068dbbec00ba080008909b988817c18f88000ca428d8400320781d8001e080114710f64c80f09b7adc001c,
  0x44e274005448f194005a28b7b8006c169c30004e44f87c000ad98000000c088f0bd0000a88038268118003c0800eb90385008018085a5d50000708006080ae0500145c800a080074b02e170802a8fc58c01981aefd401440968a13000024800808044ab050f8c8090083904f000554801c0803f7d02388c803e080055d0096408012274b8c002a46ea48004250cabc02e215b00001925b596401b00ddd8c0058081830b00012c806c080092307ab2c805a2915400038092c6c100001080a00f6f30000608016c3045eac800c273234004808198950000e480420800107022a88803e08002870059e48076080275301563080140806d0d0002f8822e0873c2700013c813c0911dc00080805e9f017efc808e1120c80008102238000a080b0e9000cb480240635f400d82b8fe40006741c600020081a1c5001f608028080207700ced08024,
  0x21846c0012b1f990003c0228a800a208028810ea96c805004a74c0012388f1000700801d5d00ae908038080040f00c5c08004043de800560801885000c04802808d307b0000248002090de37000028808406da30003a04257c001453ed8c03f01a3b04004628f878000c08014cb0028508002080118d0052ac800a215448007e08569a700006c800c080003508000717d6ff500840802b3d000da481be48082002be080060789df14819e08003a9035e18801e2bccb4001808000f104a80c802823a1ec002008004a302650c8046028320000210bd94008203e3580026c9f20c000c08007e101888c800a121aa00024416238007802a6a8007894fd5800d8080040f3bce98805a0f8fdc02240b8e8c001c08001150800335021ffd00a8086329b00026480320802e070006208052b9094c0438080037319763481da584718001a,
  0x80061f0451488048027a4800400803d3300325880ba2ea9c4001e06b628017640bbbc002e051390004e,
]

theorem S0 : RSFrame.seg 52999897000000 52999897997552 0x410400000110500114410514100110514555054514115154415410115414114145545001555014411445514051545405451554555550411455450551545551451511511554514551411555551414554551511454505455515541550451455414555555541455554455555551551550545555555555555551555451555555455551511555555455455551555554451555455455555555455555555555555555515555555555555455555555555555555555555555555555551555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999896991808 0x0 D0 7603 = true := by decide +kernel

theorem F : RSFrame.finOK 52999897000000 52999898000000 52999897997552 0x410400000110500114410514100110514555054514115154415410115414114145545001555014411445514051545405451554555550411455450551545551451511511554514551411555551414554551511454505455515541550451455414555555541455554455555551551550545555555555555551555451555555455551511555555455455551555554451555455455555555455555555555555555515555555555555455555555555555555555555555555555551555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999897 * 1000000 ≤ n → n < 52999898 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999897000000 52999896991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999897 <= b) (hhi : b < 52999898) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999897 52999898 RSData.cov b hb hlo hhi
