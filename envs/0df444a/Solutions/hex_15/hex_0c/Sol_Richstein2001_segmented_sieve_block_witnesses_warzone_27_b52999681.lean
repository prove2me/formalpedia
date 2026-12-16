-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999681
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:37:30.611249+00:00
-- url     : https://prove2.me/submissions/e4b5687c-2c09-42b9-a82c-8c85e54b8403

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999681. Every even n in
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
  0x159aa8010813838800101d8608005608a7c03000034800a287f8800361ede9c00060801319000f9080a813d9a0001e17ca84000c15197401040800e7d001cf480420804e2b001400805e04a9f400fe0819a890000f8801805990800760c6bc400843c6c9c0492080036d04260080b6b3b024011e0801b7f038b0880020af24c000c159bfc004608008e1dabef0802c4fadc8002808024cd0033488024083d2790000c080681190b00082080119b002fdc809c096e64004e0a4d18000808bbed7000028801c28e21000860807163002b6c804208005f34547c0805e080023b008154800808053ef0003d4801c3bd48c000e01c46000128ba18c002202d7380026081d581000e14802e32e1d0000210df74002a04de5800062fe1d4000c08006b900853480580290640042ad02201574,
  0xd31818004e167eac00540895557000034802e30973800840803275015750801408186d90003088028075948000868ee5800721c62d400220800fd3001c80800ebcc72c002a08011ab0132108046229a7c00309bf7540254080188f00133c80e808017d5014eec8044080076d002264829e08009591e9cd88348080095f001bd8805653d6f4002208010f100d2d880480802ac500b1a88078080025901ee88801266d74c000e08012710a71b880120801cf9013a748028080025700828c803c0800971501cfc800226b6b8001e01a51c006a01e4f8003808056e7003838809c08000ad08001750352010064080015108003cb01d269005c08031b10006808052080139f091b0c80260801b4f003470801208d650d0000148004c87da401704c55e400bea0a56800bc08e030012c0800527002b48801e0801607272dc4818a0800a3d00c4388152080006522b4e480600802fb30028cc8142080013d00d2008134,
  0x3b39500060080263b01e8b0803c081437d000748805e0801f490019ec80060fbf70002408001e7253ab880905e1718003e824a4c01180804d29004f7480fc0802a7300089480da0800fa7005c3080221f3944005a08f408b0000488078403848002602f5fc0034080571f009e4c80180800b47001c448014081652900023c80100802fd100060c804a0807c6900078883b80813ddb00205880f20802273018004802a08000e9027d00803613cc6400660806443002288804817c368003a08007790070bc8030080101f1deb5480240823b790000e4801801e87c00c20cf6380006080232f0335ec802e76aa00001e4019640038080089b001c0c80b4080317302128c80220800ddb6718c882760800b2d4b351c80c60800a7b02c55083d40a0fd8002a0807255000b9c80400804fb7021dec80c80aa86c0018077fd40066088b1470000e88042bb61ec0022c0afe00018106410002c,
  0x100002f70253080460851299000054801e08043270384d88024c48ba00008d0907000060200fc000608004272c2888801c0801e17017040814409450f30000188006080618b006eac806608008db005be080ae095424003609d03800360802b2700360c8002080d8550004b8801808002230071f880220806f79000dbc800c080289f0031bc808a299868001a0800161b2ae7c80820801edd03a050801e0802e79003954802403132c02580802aeb03303c85a60800397025170806c2a7c38002c08013f907f0a0801e06995c00580807aed0007bc803208005cbdce970803c068f38001808005d100ad78804608001fd0aefe480140e221c007c099556300000c8006080e1f70019b0807216a784000c0800d8b0a619480080801ab91a446480ae08018c1001ef8802a07a524003a031d40008008008e1013240803601afd404ae08028750376c8804469edd0000a08004d507fddc819408006a3024d1c8012,
  0x80022318cedc802ac6ac080012080269f000b0480de080118d012c188042080d2890006b4832c08040db00080c81e40800a7b00716481322418f0003e08009fd00d57c800a08001df08100081380802a2500105080125db244003821742c0042058cd8000a08046e5021f6c803c30509400320a2853900000880b211ed7c006e0337b80024384b00001601a8ec00969ab438000e080704000a619fc80008124ac8001c08a390006e08001b7542464803a08012b908e9208014448d98002a08115090001548054081fd2d00007c804e0304a0003aa09614014010ac5c001c53b58400480800b2304e4bc801e04cf680072041e5c035002f4c403f0080161301142c808a08023630042d0800c08016cf0f58e880340270f0006005ea7000140201b80084082cb1300064080040809505000e58802408013811cfe3080e0,
  0x80035f02c6648012080013d5d3b40804808000e9d1a330805c0847a17000038803458515000120800ddb01b0cc807e08121d500015080480ecd60001201cb8400200537640102078f580010080081500bd18801407fd30004c626358005c45f7a0002e0a96a400c202d880040e0a74f4035405929c004e087460005a08055c90017fc802a229678004c0803a6d02f280800603944400241f6a1c000c0273cc007e080163d210c18801a08d7a8b00001c80180708040004093a2c00200812d610020a4800a0823c590000a880140806c91001690809408001d346b2b88062080341b00094c8022029700004e08006a3071d6c804808ad5c0032b5acb0001077e6b000301e2a9000380801ca30dc880800a742c44001e12be50001e080366b009f0c80360800935550b48800e02b2a40016080fc4f002ac080ba,
  0x8093f7000700801c02509800420801633005de4805605b238001c080033b00e220806e41b754004208007790fe20080182c74300136080ee190008f481100be716f00000480066d96d8003a22d91c001e091a88000e0cf9ac00e4191d4c0022438ea0000e02bc94002e0269b8002402b7a0016a4fbff4035e08059db0117f0804a0800a8b98e9cc805ecd4ac00038282f70008837fbc000440cfcc8009c08000fb021880809608385ab00019c80f6083ee990004a88234142c0000640801091001188801e08765b3000054800c080007102268c801210fd40001808002e7129ff0800608187390002048018081282d0006e48026162bc8003c0801471000f5080b2080fef500015c812e03ba10008472fef801f20a3f8401200ca2f73000004801608088910007f880300800ad90137e88066080005303cbf4800202e19800b2,
  0x833547000770804608015f7011a848006080016700da28805003870800460805dc7001c2c80420800083034e18802a080705700861c803c03f024004e08009770398a0800e3c21a4001c5d8e740038080028105573c804825f594013803d3340052080006b0282788014081497b0001f081da0321ec00520804a8f00b388803c0800805252d8080185821b00230341170029277b3bc0020080127300110c8058d963d4000801a3240028080021d3945cc801273ca8800240645300126081182700044480480300fc00260b62e15000008807812e4f80016080195b0111fc8044080006502a494801e0802965000ce8803408001190800259018421002a080204d0047ac8002080a3a50069b88082080d95100152480120a2d20001a052d54003408015371c346480f21b3a6000e8c71490002c027c58006006bb58007e080004908000b5464f9d037016065c01ee,
  0x8228c50005e88014080003b8d5300809a080075100cec48032086068000c16135000120811ff9004bc4804844d44c000a0801a2f002808803850f3480018083f8ad0000588082256f8c010a08000e9080017f0e317102260817ed900029482162efc08000e080017bb8092480fc28c01c0342082022b0001c080102697600002081a65f0002d48006080157f008d108016bc9c4c002a080a0c90009f0809608004270644dc801a080184d00443080400800617342870802a59166c00a80801d4b000b4c801a086b2cd0001d8800608013f932ff44805819074c00300800dcd01181480144442ec005a69b4a0001653f61c00b0085f7a100007c80ea106a00008a08000e53adf54805a3365a8014a082183f000dac801c0807b7100044480060800ec3003ae08006603e3400120800bf500cc30802a3822b400800803eb9009e248190080062b02a45c82ee087de0006e01db94023a,
  0x80010d22c308803830ca28001c08077e1000300801e07cf2c00020808d710008c0801c2113980036096e1c00120625980066085aa6700027c803c52095c003c32475c000208029d50007d8801008070bb00304880184a91a8000e08009fd0050d4802244ae2800840dcf800006083ac010000b48026ceec48000c0801f4b008cf08012164ce40070b6cf4c002c0834e470006ec838208008ef3504f0807808001010342c080120807e470007bc808a080a2830002e880502724e804964cdf0400c00a2b64005002e334001223c1c8001c08003f5003840802006e300003008549b90000a0806404f30800025c45fc00242ef0b4000608005c900998080125fda1c00d204da98004c01f620013808000830379b081a408033b9000f788026080026b0800313009bfd00880843a4700042c801a0804d9b0005c8800404bb700054,
  0x8440210002b8802a0800cf100e67c8030080033b006f0c803e0800655850e888024d126d00034080024b00bcb88012080654d0150cc8020061564002808001990800727008e2d005c0c48bc00ba0804135031d08801e1124840082080020b014f2880c80c7c1800be080058f7db824808c0802fd1001acc810207d0c000400804e6700054083840804289048df880080813f19002788801e72cd9c001c080018506a4ac8038080b7f500197c80364173e8006609d9573000014819005355c000854221c000a173e3800380801c4500e9d88012080141b0f2644806a0a0fe0005c193048001c0800269140f1080320941cb900001c800a46e4680038080a53b00a498801c0800233237cf08026080148d02d35c80be080160708d4c880620a61ec000a0800c8307ffb08018080343707e480806e0801c3306b1bc8372080013707414084a4081e833000128801c039e40006c1f6f3800563c56ec000a,
  0x8001a5022c7c807201e418003695a634009008407400520801aff00da8880900476280002080006b08f23c803c0800d0f1261b481bc25441c0012080016701f3708010080144d000cf0802c0803a79006bd88030347d0800a0080007f235398805acf498c00b614d1e8005a080011900e83c808e25a86802221800011788bec803e08003c700ef68801c0b95500002080ae5900335c80460801b310b1a208098036250015006fa9001b003aa900042084e54b000314802810cfa400184b009c0006080181d0b8da0805408000bf080013d0336d9005601b5d400880809af70003cc808c08120790000ec81e608008db20276880a80a8a18008808003f5006498804208068d1002a6c80440800f47007ba480167e4500000814ff3000220800bf57c3dac80300800b931ef99c80aa495b3800be0819d870013ec80da0803d1b02595882bc080003508001071a3c11012808028ed027800810c,
  0x9228b7000014804601d1000030080159106822080363eb11c00c608011c5001ab8800c0e841000b6355a740012080009715d90080580800a6f008070814c0be8b800880833b800425c4abc006c09b587900000c825808001f313e38480260800653276b908034080269b0010c880bc080011b086470807647cf6400b008043c7006a4c80e20389a0003e40af5c00d80809f8900263c813803a3f400480803e0500089c808a1e51e001207d6020000401cc08002a08009a96047c48044046fcc006a47c20800380803d91000d28804c33216002c008001991baca080460801139003aec8018049fbc0060080cd5b0059f480300809c7f00017480480df73403a803f084009e0b5208002e0800a490059348014081480f00106480121fb200007015a260000808003cb005390801c080000d0800199117ee9005083b198001804d8480006,
  0x241ec003808037ab0005548078bfe81c0202080273700c948806208002871aa96481fc0800f290e00dc8066080003508001bb665c1100500b513000c00ff97000a00814d0b000ab0803c09174a9000018832616ff3c000a0dcae800061b38f4002c08004e100393480369d7fa8001008002c508004b10061c9003e0561bc0018080145901aecc807c08017d50014ac803808000df37c7e4800a086366100006080148c5018004ed1fc140498020f8c0040275e2c000208042b50015e8802808057230210d8808a08029a7008d0c804e0804eaf0005288054080059f00750080060648fc004808060f50018fc80da08000c106d97080fc080a4ad000f5880481800011d3fc2880ea0800bf52c86cc800a08007c914d2408024080063d098748804a7513dc00960801b7304d34880a60801e6d173eec8008c5552c000a27e4d800440ab2c00028027150000c0377280024080af43000f908002,
  0x56520000e080023b080062f00955d00300826f400720509000028157b30002608080a50001fc802e0292f8009c0801a21000c9081d008fe10b00001082b608013d53a2aa4803008000b5057594803e0800a6700180880762ec5fc00140319340012028a90004c0801f510332288026098be40048082552f000a548022084ff9f000048801e0800dff0ceb8c805a080064d51eaa880de08025971011fc801208055390062b880500800133080022d0e9e89013019fff8007e080c3010002348002080079d024928800c08018670213708012083a9bb00053c801e080068500a69081e403a2d80074172000001c2367180038080642100189880420fbe6400ac080092f0087248200080019900a2ac8150080b98d00035c80b80804c0100249c801e045a500068080b9390002208040080016728b7e08020080189b00f560801c09253d7000018805c0721300040080166d0010b0802408001f7372498808a3588e4003c,
  0x801cf3003ee880120289bc00620800aab01f04080160807fb5004914803896181c002a08015370014508018080011b08001670e40a100be6c72fc00f04f5a4402a208000670365008016321a2c000208002599d39908082080251308efd4803e9949f00058345de0002a0b5e24002c087476700004c80400c98dc00020ef0500046c49524002c08d176500001c808408133730001cc8090055b44000a0801e71002d90804247edac000c0800281005e2c80b608014cb0c2a58814436e3c0022601eedc007e021a08001a08057a1004484802808091c100e394805c08105f1003184805a0817ae50009088028a4acd801340813ad7000230835204068c01440805a5b02b5cc8038081f1830001048016080052903d2d88020080321d016ad8802e08015c1000ec480020b45d8b00000880de0800107047d348064080059901f4c48096674cb802240802065000850807004eff00018,
  0x81e3d70000a8800610cd040020c30d6402ee6ec2a001740805f57000e08818a08042c50016a4801e0802ba900f798803c081e637001710800608015bb1869fc80323dd900000a022df4004e080227301c950802008009256145308018080003d08003df1ad621001e30ce14016e080b417004558804c08231d70004b0805c01dc3801142965100004080e5a30001f8809608033670020f4800608023d5008cd0801e02613c000c080127d015edc80120819283000ee880660939ad700003c80fe0808fd5001df08454080009708001eb0f97f900200802881002138800a16cb0c00c251d450007008025ab039b708012080178d0ff264807201e408000808a3c2b000028803c080007f08000f189f9e100120805dfd0002b480521a3f88000e071384006a0800de524bb98801430000028787c8c016564d14000c7711bc0038497bcc005a080801d008ea8808aba8cbc0118080008b031dac825a03e9e0007c,
  0x8002a56bd378807216869c001a08009ad0103a080280316b000540802a8b05de88806613f4340018083550d00009c806202f93800160804bf70291fc800e0800b9342ce60801655961400140350d4003a08069e30114a88014bf05d000360802b6d000b248042080150b108c808006080fa5b0010ac80b8080249b007d1c80500837a1d0001e480a208024f50375a083a2116e6c00c0083241700009481960801300218081d177001300807c08986510000a880140805a13001060800698f98c002808851d70000e4801208000d30229e0800694b3b40078080023300fa5c800692ad98000603b04c004808007ed907014802a364ff800122e5774003008008f50c33fc80300800107021e7c802408016cf0c04148086082e64b0008f08018081e151000700801201b1840040085968d00006c80862627f0012408026530075a882300cdca8008e3d92fc00320352b80070,
  0xc1415c0016080132d00549080060812aaf001f5c801a08053630052708046025be4001208034f1004c2080483e43f00044154328002a9de59c004c0803f67000474804403709c000c0818fad000d84804e0806817000a60805e0cae840026189bd800660b67a400660800a7f145ac0805e080ca25000624805c0800f29190e4c81b0080844700a1b485e26e14180154417f00002075f44000040224b8002402d2d0000209dfc400120800833015c9880164238ac0008da7a640052036b58003822fe88002a7c856c002208025cf07ce608018b6bfb000140801d7b0155a880e8080890b00cbe8800e04a79400308f936c00461c1df00008aabae00076080c5410001748006080486b001b7880aa54a654000417610c00240802e9d009504811601d6a804b0064b98033a1d89740006,
  0x8289cf000b4c80420f02a000360826db500009c8012080047f01419081220810e1700035c820801e294000e5c4be00006080134f000e74806c0414dc000a08a1995000048800e29b3e4002e080100300e310804a0bdb6a10000048016080d2fd002af080800809a25000770802e080195b00186c80420a1af000300800ef9009810800c08009c71077d88014080062b08006f7003711006c080064707b42880fc080099b0027a0809a0833abb00006c80920806c670009c8805801b1f8005008057d10005d880524bb67c00740800043080007109b475039c2a43b4003c0803445006d9480c6080480b013bd08016080115f009fcc800e0800cb3001bc8800a08069c500051c803814bfac002e1afb08003c450510002a0800ed102ef5c802a0802351004518808a0805dd7002b2c80081aaff4008e089d72f000018800608035dd008874803808016d91e5b9c83be0ddcd003aebcdaec0042220650006208009250ca31c8048,
  0x818ac000e01cae0003cc62a8801cc047fd0001e0800377004f14803e136ac8000a080d631008034806208016a900f5c0800a023db4001ec3c090001e075d44004240ce9002060863b40154080130d000c3c8044080c73100350c80280808bbb006b94803c0802e5b0030fc800e0801f9d00be10801c081978009e0800ae50e64ec80b239d2d80020080035b079658814e238e240224080033d0d86748084080ab7100290c801c080004f08000610e6005005a0343e0002a08039eb0537fc801408018f500196c801c08147830026f4805c0801b59002924823a6531400054090c21d00003880040812fe500147080020802ba9005204800a041928002c029060004011fbe0008a0d8144000e08003290a25f080100800a930253508014080eeab005ed8805208030c70972cc8056081d2790000b88108082df9d00080882be10000434f3da4821a04ddd8004e081d50d0015cc800c,
  0x80013d0511a480440ba004003a080006d080037105667101fe3d80fc01321afa30015208002f5d7aaf48436082e60000808001af03d5b0803ccc6bf8000c03a840005e080023301497c800608000f196b0b8804aa89f7400308c28040006020458002215f5ac00664830a8002c080d9b5002950800c0802363004088802a02d694000c08004090a2adc80100805aa1010eb4803e0800a612704f0800c08196f70000988042963c1400ac40c40400444c7f8400be9c14b800b608018ad001fe48100552aec000c08001a504dcc48012080013308001df021ab10054080031300706880500834703000278804809636801987d9098003408001b106f7e08374080002f2be2c8805a0691c400421ed040001808009a90020b08004080183722fae880660800fd93a1724801879503c001e080872f0021f0800c0821893000f78802c08001b700c4a0810808bd6ef0000b0806a,
  0xd48970010c081c835001a5883ea0800edb0041ac801408151cd00025480369b83d00046b45c64005609042800040800ec3011310804a0813f3f0002cc801c0803e330030fc804a5baad000780801f67000a6080600800259017de0805208000e5020dfc801e2532000050080611b0003a080604f1560003c045a1800180568b800121685b4000a08033fd0486c08002052c1c0052441648007e080d21f0010a48032031e9800b467b6500040080139d0085508056088ff401380809deb00077c8444d80bd4024a08005a703fc7880260a76740048080114500161c807c0801e13089cf480300801ec700192c80120800eb7038f40801215108c00aa2260b8002e08024f70686c48012714e28003207406c0046080024b508968802a0c4524003c7213ec0042232f0800a4417640001208026cb0be4e4800608000ad02fa108022,
  0x80028d01a0b88228053bf8003c0fdda0009e080015b1cfebc80040415ec00c2204ea8000c0802a6b0008c0801e08010f30349048094080017500ae8480200800dff01807480c610000bf0b0c5081b408039dd03184880320895f0300004c8090080020b0800425023d8d013608004e10049f880b009ad980030082437300008880700800bcf322d58800602565c003e06e530000c08003010ac7f880100801ad50dfae8802c0800481003b0080e208016eb0281f480a20bfd48008a0667ec0032080586f029180832a0235dc004e1e9c50003c08003a9697e0880180847dd10000688030081bee7001bf880400800a75060e5880c80bffa80010080550d000528803008155f3003168803e0b228c00040806ebd00474c80cc03b694008c0801a17005df4800402b7940092083a3c1000068803408000c161edb0804ab9eef4009a0800167c38da880900804d0f0150a880c60800e3503b1b4800808008e1002b4c807e,
  0xa0411f0000108016bc2a640012080006709a320800c09a7b8002a08014a1017a6c801aa27300002e08b231500002480440806475005464802a0800ac100f698802e080368f005f64804a080008908c69880b80a1868016209628c500000c83e604620800ae199a6c01a20313380014080031d0134b080160802a4003cb67ad400682f37f4018002f734019694cef0001e080023b0079148006084e9290001088054079380000ed8508400d807b784006420211c000e8b1350001c028cf8002656056c00640800e09007f5c8066080470f01cbd881ac088aebd000020806408001a5020e98802c100b40010e085b3401ec1a14ac001808003730280248052080fe69003138806c08022ed000c60807e068f7c003c080683f0058448030c89f7c002636628000280811c0f000690800c453f780048075c180150,
  0x80e61d001ddc805a59ea280024080017f00df208068a517b00004080015100bf5880480854da9000258801e08001c906faa4813a0801de100d3a8802408019db003d4080c62b123c02a072cbe400ea0800d2d00d5e080a60800a6f04a7cc80a2080014b080015b0b6251004408002e702fc3880720804fbb005c3c81b403512400da0801391107a2880100802ba5000588806e197da40004080085100c00c800608084f1008988803004726800240807bef011a908048083acbd0003c0802a01d6f400980832d0b0000a48042141ec80082039d8c001408e6431000064800a095ad800660362c400240821301000354805c0bf1bc008a2bbe18028e08082b1000994840c1f5b64001a08051790020b0804e048fa4003a08005e70126608140080013900d1608034069b28001260e424002608003cb5fa0888052080846100830480680804bbb000ac4800a080116303a140800e74cf3c005a,
  0x803b1b034a14803402fd3c002c0806f9d00352c802209e39bb000018802a080233500486c800c0802db3000abc802a06a6680024080005935ccd080960804a8900030c805a0800047080017b05ea1100d42f26d802da08bb9c000208028bb01d9308022c91074000e080e5cf001a30800a0c6024005a032418000c08bfd890000308164026a9800c037cb5802be0802d71002c14804c080078d12a8cc8036080047f014a4880360ab24c000e08006f7002180800a33e3c4001e080013d2970f080ec331d18001e08001510800469019505002808c8e7500008480240a51fe900000c8038096e901000014805e0802e330005b8802408018d100267080e0080c8ed008170809414e9380272080cdf70007c4815a0889fb9000030810408ae08f00005880960ef6a4018c0800c4101183c813e08003b300ae58800a09eda8d00000c80780803ca702c49c80180690fc001408063b30004f4802e036990000204c61c00b8,
  0x800257106f488006050024003608093e5001210802e01a84400620f92f000fc0801933000d5880180824c370007d8800408012b5132a20803c3a7178005c1f0c30002e3a52dc00480819db3002424815608986b70000d880c60806e17001f5c81be3530f0005e25d3dc004e0800053080040909724901b23036a401000883ed500003c801408334b5000104800a020aa800f8080dcb5001448800a0587c4005c3b518c00a8a7d28c01ba0800755067278800208002ab06fba4800a074a000008bab530000a08024cd016bfc805c0bae9c00820421e0001e080a5d30034a4806c26bfec00aa08006653087e883460fa11c001a048e08002206e5ec006003ef0400ce080154302c4e88246024d3c00a60804d65008280800208007c3d508a4804e0801b59082060810e04c0c4000c08005ad55f03c805a04db48004608010933a398c8008,
  0x800a992f297882a41deb9001760801c13005764804608000f10800265046d59403e080163d02d244806c0632e40072708c40004e08003b9008854808a08023bf00209080a008003f10632108098080035b05366080fc080026908006cd00d4d900120800049035624803a0803ee101f9b08050a4b6d0013008013910068d0801a0800c5b002f54805e083478100012080142b5e980010054c78000616e864006e09d270000a082702f0000fc809608167b30007b0800601a004002a08009250412508048083592d000240804208001bb0807b4803c080004f08002930dd9dd02f008001fd08002950089ed011e080303b00568882a815161800a001e318000e0288bc000c08007e1bee1c4801c0d97040042080085903b6e880a4084e4630003e0803a0813a69001c5c80141d28ec00160a957800480800a6f001ed8801408023d501d8a082100307c000340801583000c18805408003fb004230801e08f97a5000054807e04f8780068,
  0x801c731a58ec808a0922cbf000020805e0800cc700207c8056080666100fad880040800337183bd080240802dd300de78800230bccc00d01604dc00720801c8d0b4ea080f69fabcc000e0801169000d88801008004a3004938802a08001850a31c4805a08005cf25bed0800e40dd1c00d0080dbcd001224801a080aced0001c080044e1f980188177ea8011225bc0c03069bafd8000c053d60003644618400c20800977003ef0807e080dd57000a4c801e080bafd002ae8800608016db012194806a033f1800200801b2300e24880340806ae7000270806208026c3000a6c8024244c840004080170f030b1c809c080008b08003d109acd503181946dc0008bb0c0c001008008ef666474801a051e500054043ef80036080009d08000fb0442fd00103c996c000e0800599004d0080520800595007bfc802c080588d011af4802e084835900007880081e0e9800480800c7727a088802208000df0be8e48086,
  0x5f3c8000a258d14000c02619c004e0800ceb01bed08060080356500b1f0805406526800380805a9501a1e880100800e6b456f78809677856c04b80804e0500045480f631ddd0005803f72000507771c0002e0803d19004ddc80de08de043000078806c192510001a08166990000d4801c08009890029dc80124af4c00014071bd80016165834000c1190640006080006d0333d8802c1434100012080037729483c80acdcf32c016e08003b937e3a8805003aa48000408019a9011d30801e03890400624357f0004c080031306c8e8801e043c14000608001f30315f080720827b990004d480546330fc003008000fb080041b017995002c27b41c00100ccb6400020a85f80084080014b607b208040033de0003e08033d3003bec808208005fb0dff20823c0800bb7069b38836c08007bb899d50815a08a245b00009c8026794290004e,
  0x8000ad08003c7015fa1003c0800c2f2ed728807e7fbaf40094080077900600c80e432436c00c008001f304569c83082c9e4c00242b192400120800c730075408076080d3fd002ae48018080953500066c80804071ec00b40c482c00126a4ac800760b7f24018c07287c00121110f00026477fac000a080003b129d5080320801763006af4800c6f05240006029788005a08001c908001eb00ca0d00163123d800180816a510004c88014080cf9b0001f08222045d1c00a008000c10800407031d9500861e6dc0007c0ce268005c0e8f30002a080023b080af4827c029b3c023a082523b0000b0802e34e624009c080107b00b9dc8014abbf44007211cb90006a08006fb07812c80687e227c004081186c00180850cf50000cc803e628f600024028168002a35cbac003a065a90001e080008b08000c7058495000e080035f005f988090,
  0x92ff400a2b212f800020803c4f043414823436cbcc022c01b87c002408007ed4502f480081d7a1c008808008f900f4148006080205f057f30803c080320906cb8880a201e35400140800e5d0158d4801c080040922419c800e02bfa8002408084650073f0812610117c002e01de98005c08007b5495f10824a0800e2f003744801e080082100b940803808031d502c57080300386b001f208004a3035b4c801e08000bf1c4ad0802816f080008608000b5aa5984805e0801e2f001f98808628d32400760288c000c0119c40003e235ad403520769e0004208037ab00e844802c04f214001c082b5830000e48012080004908002f5061b49001203b454001808111fb0001448008192b5c004e08007ed9dd21880060802e1f015d6c81540802c41075924818608001cf1774c880d808002776b2c68802608058b50008a48006034820000a080082901bfcc80a408343bd0000a480d2,
  0x73cdc002e03bbf8001a0506e4006c08000d38ef3ac80483cd924003608003018531e0800669520c006a080004706aa408014cd60b800541c4d1000600800dbd0055f0800a0803edb004344801201b8e8000211da64001c09783c000c89d99c002a08009a914f010809687fb1c01140814e0d00048c803210b3b8001608008ef01386c805c04894c00760620e8002062b70800d00999a800fe4503a4018c0802e9d00436c843008159ad00174c802612c848003a563ba4001a08000ad01550080180800577040130800c0801343013e98800aa51eb4001e080153700e9e8801e0800f6b002f1c801e080107303a6b0808a0803ab700042c800c08000c1080094f014c950062079c00000c08000c708000ef03fea90070080009d16d7d8802688deac01fc0800065216a8c810822f764001a41a580001808028070012b08078080040f080045d00bde1003a,
  0x801b6b11467880065b1f94007a33de28010062cd1803fe403d8c012025f1ec00040800f4d0014f48006020f28002c24bab0000c080f58300012880101e3318000c08022210006c080d4927de80108025b38007212944c007e080097100198880104269780014080a3c7000520800a0800737582dbc801808001fd01941c80de080002f625f2081a608082310052b4837008004698cc514803008645970000b4804a0801e1301c240804008033b9010140807451183800780306b8003c0804963021bf08114209d880004049ec00042023b2c005a1ccb18008a08005c9003b34807e6d91e8004a02f71c00523d11c00018080002508002094e7d11001408072d7014378802408002810222e080760dbe1c0020080100303283480e444ae5c00700b322c007a0abac21000008835e66ff0c032608005ab032050804e085aee30000348018,
  0x802ae3005b98804a083ab6b000314804004a3dc0012080021d470f40801e02ca9c00021c4000004208020b10d4824802a0803e870318f88034080075100bc40802064aa80000a081770d0009fc801808099e50044dc80141c3bf400a00f776401c8024c9c0074439b1c000c0521ec000a193f50000208027d100115c807e3261d0002a0804b2500539c82b208632bf000058825821acb801989a076800cc0e9800001e0f2c0c000409a318b00000c807e0ecc400024080041b2789b8801e01d4fc000c0803aa9000c54803e871468000408000c7450de0804208020ed002c948044080052701fa84802e1886b800aa094f24000608084cd001dc8809a33e31c017c082cd290005cc813008189050009548012081363300241880120403ec001a08000252208b08010393a50008604684400e2180001108000351f87e100480809a130054f0800c,
  0x8000b30181e0828e081df2700008480780800c2f022d04800631903800140805c750045a0800a08884ad00002480bc0801c2b066b7480e201a79004e2080040719cc3c80c4080774b001cbc80240800223080023908082d002a080045d03dbd88002083a19500005c80241d8bd4000a080a3af0035e8801408001c1015d608064080016f076098800e0856add00014c802208003d708004b100f67900020800bf500184c80641c0674006e0803b23002b708058080e73d000ba0801e0f1fd400600800347043d04805602cd58010208043bd002b2480166ecc8800020801da7000bbc80061bcfb8002e08015c100195c80260800d79010f70802a0804903009d3c80a03a4f7c00385570e40052cf8da80020080402100054880040800f0b0a63e080180800d8701da30807a06e8f4018c080240b0992b4826e082450b00046882240800dd301c700815c1d6e58009a0a209c01280801f01000b44801edd9b580016080078b0233348072,
  0x846c3100007c82a00a2d9c022608162a90002288036232584000c024054000208007db0f0fb0802a08041b7002f2480220301f8000c0800fb55fbfe080301a2800007e0800d55009da4801216abe000140281d8000c02a86000be08104530050ac801408011c532ead4811880bf8c00860800b11018dc08004080063d42fa98801e0ae684008a3c3b88000c08001bb00db30803008016750b0e50806e2da8d4008a2392000130080052700f8a0860208009f7882584801c0f20f4000e080430f0004e88042a706a400600800a6302a6a480066c2488001c0939c00056259454001c427224001408006cd006bd480300800e270fba048012080059f152c3080669b0104000c080363100097c808e0818b93000090801a1a5f7c0016052f500026080015b031d6c8004d43ae4001e8376c000ba01fdc400080800737006f94802e,
  0x33b414002408d08f100007480062828e0001c48e7780008080033d0399b8801c08008db0eb9e0802008000a3017020801c039b88003887e968001c080a795000480807e08009eb05b0bc8054b92d04006c61f404000c30261c009208023c9009778808208badcd000084806ec91bc80040164e680014025b4000280800a7500471080600800097049170801408026ad000a5880700800191080065300bec900302faa98003e080008b08003df0a06f5006c988aec016219dd500190080131907bf90810a0644bc02a008118fd000d0c804604119000300801b3113dc7080380802f57002de0800a354dbc003c9f983400260800fa30a4b48811415296000840801a7d00647880703c9a98003c080035514d1808006080651100480c8014081474f0000ec80281d7e4c003c078abc001824f2c4004e08000b314fa78808c1992e00066083a7db00032c8258,
  0x6eb0800aa0800acf0101248090084084d0000f48018020dc4002864b024001aa49620000a33870c001a0803481001468809c086b2550000a0803408011d103a2a88008080010f08001fd0468e9007608027770005c4802c080561700333480960b8f7801e6080a72300022c8018080518f0003dc801634ff50004208001f706e58c8050a36aec069a0807e0500dae8801e0800b1500be8c800206e1880034c167d0004262cb2c00a20bdf48000c0801f39003bd0806e08020c302711c801c2164bc001a01c738000408ad7770000608044080013308003fd016fa9001618663c00060d00e000200800a818cd520801226176c0022082ab8006003e628005004c64800ac100001f08000612c9ac10002117f2c000a08e093f000018804e0801fe100594c806c08018070016ec8032d69210007e080d44b0002b4874a08001f708003b30166c100042c53c80024080039700eb50803e,
  0x80074f00ac3c800403c8dc004210c5180008065cf8004c083a07b0003608018d30bf000560801d75075cdc8192074fe00022179cdc0024083f27500003c8012081b35300015080480819bad0001e080c608376550000e480681f03ac005a08024d7006c508070bbc1d0012808005d16efd20801cb6a5e800aa0805d170022b481061330f802ac0d2150009e0801e49000e8480a007256400380801693006ddc8082255d8000541047d8000c080015b08003f50249c100e008012b5008b008046d19fc400d204fef000680809b270002008006080150502a82c80540805f57000fec801606daa00018080049d0091b0802c242b58003a0800a57a23564803e0801159001588802a0abe54003a080189d000f6080744c9ec800ea03056c001e0801f0f021358807e886e6404a254d248003c8c49f00042105054001208006a10194e88060,
  0x8099af00028880b4037a70001a0803d7b000604801208009f503875880849d0f300004beee28001a0d7cbc001208dc10002808004090292e0802c0801df90121a880a808000bf08002d701c8b900341b5d3000120800f5919134c80200803b39001a1480a21ad9c8003673270c0004080d0ab008a9c802a080087101b960801aac60fc000c08006650cb4c4801c080007f08001250f0e4d00fc0800aed9cab9c80d417dee402bc0826f330000fc8356080371b005978816c08000b50a9f8080c0080000d5ac000801807c2f0000e0803341004e1c802a0c4be0003c0800a1f02d5388012080010108001750604fd00460804b3b0011b8808a08002e70093e4801208016e5007b00801ed4f73c001408149c50002fc806678109000b8080074b00e76080080803d1b00673080a8080040f02030080302970e00070080008b0837c080c8080074500389081567e5264008a080050b56e370801e080128f00116c800c0800449010c6c8084,
  0x803cf7057e088010808ab800080801597001c2880040800053047fa0803c0825807000498800c1c503001aa08000a70800139036b65002a0801a4d19054880c003af0800aa0c70dc01ea080064d0114008090080a4ff0076e08054080356f0260b8818602e1dc029a0803979007158801e08308a700024c802008000950f0d34808a0d1ae80018080279508dfc8801e08007b500af1c800612cc7000061009ac003a1680900026085f4f700017c803c080017b057544807c08115b1004134801e08092030005e880c208272570001648036824af800061498f4002456701c001e14577800240800ec3097c70803c080002f080032b0953f90054b7811000120801cf3036f7c801c080003b18f63c806e091416f000028809009da301000008813c080ab5b00d5c0818008024f500e94081200800e754fb4808026111c8c0016049608000c08462a1000210803244a0f4004208c258003c08003cb00faf0807c,
  0x706174000a0cb9d001040d3388007c08015b5005c108008452b00018408040a3001158807a02972c03843b881c01c8080e3d1001cc480ae120ad0000a08002d70800623006f85006008057a901524c80b408006530095ac80025a95b0000a0800841342eac801808000e301203c804a0805455000bd880100463c80060082dd0d0008e88020a7cbb8001001e8b80020ac3ac802dc089ff8b000040801001b1e000021e7d8c00040869cdd000024801808383590000548054084afdb0000fc801263ba78001808003b31c6d288006080051b013ac4800c080a12f000bdc801e08148e70000d880204bd838016208004c7012ff485dc080943f00c91c802e08000a38bf410801a216f740016082d35f0007508008080c919005c80807857c830001835c2a000101fbe40003c0803a4b03a908806e081647100071c80469317a000180611100030080048100cdb0805c,
  0xc62bb0004e080124703bfc480a808002d700e2bc81ee2670f802ec08027e30011d0804a0800a61001a248030080074f052c7c801208002b306f47881983a40780010080007f0800185031ff90006023e7400080802429005ca480823d30f800aa100002f1f636c806a08000e90df74080362b2054004a08007c336adc0809633fecc00248afefc0202d64e98007e0801871058ac4802008007370384dc800c0911bc001605fe080008022a08001c08003354fd58080127d3b2c00720800cb50068e880300803eb9000ac880a40801cb7000cb0841808006110073e080242d1368003e080023973cd14802a0b4638000c0a3f72f0000108168080065b1354a080ea1d2bac005233cb88006e0b944c0012080a373002018807c08016af026a30802a5a2604005a2986080036080038b5f8fa4808608011270010d0802e03414c000c08004497dd5ac8048080136704041c8044,
  0x10000d30376d8807802a68800de9db03404da994a6801c25dbef40084080594b003604802808071510048cc800e4944b0002a08002090fc92c8016804b100020080098901c21080a602da14003c1322ac00260800257021080804602b20c00560800727c49b588004081c4fb00144080661d94e400727dc73000540c27a8001408092750002c0801008005651511a0806c080084108ae88801e08001c962de7c80922a5b580010081572d0013c8800834ee3801ea0d6eb405f0924194002a10000950306d0804208036f7000e9c80460802c5900c8a08002080fe69001dd480700801ddb014994803c5192ac001a080006d041c3080542f4d5800102b63f8000e062e3c001001cc140014080187d00148c80820801ec701b120805a080904f00ea24802a07d3b8001408001af029e10804627bd6c00440800fe9003944804e0ab98000b8,
  0x80051b0059e8809209a90c002a184e100138080a1fb0031408064080503500793880b0cedf3800844fa630004c081d4a3000198802c3c0d6000a808009f50ce5908190080001708000a70ae51101981a988001ce0801c4b00201c80189f8124005608034af005ac88022dd652c0008020e6c00a60809ac30002e8803805b8e80012080015d41c66c804823a37400b802679c005409d0ec015e0955a610000108006080460300989c803652a228002a08098a700034480b8251eec009208018710046d081726efafc024228a158001c0800065a8f570800206016400c6097220008404a2d8007e08e55c008e9630c0008c080008b283fe8800408037ab05cfa0803628ea14000c0801a87009ccc803c080195100387c804a0803ae5000fb08036023ac40034080028d1ba404800c0291b4001e080850d005dd8803009d7880170,
  0x4d0b8008408005090042c0803008001b10166e080d80800ac1065eb08270038d3000c6224cdc005c098b3f900001c828608002c5013800802008001910152c0800a04b03c002c4b9ff4009a081600f0019e0805030cb80011e1c524c0018080092b1d3f34809808005fb00d17480580fbf94000e062b1800160809aff00072c806813a19400cc0f42d400122513e0000c08598c3000038801008007132968388066080723b0024548044083074002215d7d000b04d3d1005b002667000302a0090006696be7400141c7f44001208006830b47d8810c08000171b4a40803008002abd3f320800e08007f70843f4805211f5e0001882c9500038080022300e0808166080091d023afc802608b690500002880be080002b0ef48480120800761002d488006a14ffc000e080017b0177e0800c0800f3100b6088094080149f000c60802c080004738f8488070,
  0xa9dbf0016808035b7000e2082ce038c34004432785c009a0e20980150080009708000bf0b0bc900e608016a90533e4806073a14c00420801633035a98800408019330dccb08056080988700058c80283dbe7c0018080007f080015b05c58d007e0a7f58019817704800020532b400160851c7d0000d88048080fb170001f880260800f290fbbac801c14ad5c0032081b42b0011308018038b600046080258d00b6c4803805d23c046e28d108036605b5c40042177e38001608004810a106480121c45f8001e2212bc006e08000a301ccf080a2a311c4012c01b3740034080017500dcbc800e6bfd700022080082900b7cc80120800e7100b838804e049e540020022d44000a08005f306952880c8080022301a518803a0800029ac736480d40815ad900035c8052256938001a08002a501961c805a170ae000a608001cd080060d008d0d00c21448500004,
  0x1ec9000e0080062f00f6108004084e9070003a8808c0802ff900515082a034b470006a09315c0048080637f00f9e4802a02f5980012080011508002950944f500320805f650002b0804e080010d07939c8040080042d28467c80360800cbb005778801e02069400ae0801a9300147080aaab91ac000a07bac800440800125080092300fdc101680800fef0023f08244401e38004e02508c0078080615700252c801808002590417b48038080467b019f84802a0683f80012080110b0012bc8034080040f05c97c804808a50401503d9a4c02d608000250800049c65a0100180801afb1ee190800208209a5000104800401a97c005622e868001608118610002dc8032081c09f0004b8806a14d504002a10de2000140804e950013d8803c08000e9062840806608021b3005d14800c0800047502174807208007bb012248802a01df9c002a0800313163d30800608045c7000404805208001370565e08018080043f02b6508080,
  0x8131c00c00801d690c5b04829476098401a22266e000620800d3d00182c8010080060700a5cc801277c628001a080cd9700491c805208001e7042cc080081362b00018025000002e09c239700000c802a03ea3000485bc2c002060800c9572d45481f208015112568d0804c1e70c8003001c51800480800067080014b02c989004a050fcc0016025a58004416c400008873b2100054080854b000228800c0e8e900026070e4c002a3598f00036081136500057480a608002570145c8804e4dc85c004a0816ebf0008188088740c88002c080006d0800161058c41033a0a9494003e08008a500e6f08054030e680324081b0d70016a081140800a63008f18801c01ad000060027cc000140a98d5f0000088004037350001408022850ee4c8801c092130003c086ef3500007880183e5bd8008a0801543000b94809c08005810094148006,
  0x816da7000440802e8ceca4000c7072bc0006b75040007e166374004a4c35500192080a5c000408007570072cc802c0802f110067dc80100824fb5000ad48072080582d000a08800e0801a510990ec801c10c41c004e0800097181a588018039678000c0801f850274508108080ca09003ae0809c080b5ff003df8805408001c14e270080cc02af78008a09072c005c039f4c011e0608a00074080015100c358800608012df129ea4804608000355cd1e0805008001df243c4080907876a0013e080031d09862c802808001fd0143dc80920960bc1000010828c214ff8002c08008f914cb40806a08123dd0010a4809e87fd30003c08001a50392f881ec0804bbf002c6080400800eb701b660801e0804061010794801808066e300b5ec800608004430353e88024080292305f460817a08002c507cf8c800c056ff4003ea22488001008001193fead880a408003dfb40170801019f9500002,
  0x2d8ed40078080030503879c828208001f7080025701a6b903320d928c005a08002dd17b690801009623a10000308018080001f080015d1ad8410060766800000c0804243001c98802653cc14006009129df00002c801808002ab101a0480b80ddf64002a1c84680036088c8010000fc806e0865ee50001a08006da2eac001808b954002812411c003c080062f8611d4809c039edc00060857ce90000788090137d780072080013303237c801eb5c968003808acc7f000088804e0800a3d04ff64804e0800a310de490813e081776100011c802a13eca0021c6400780468081e4750003c88046080e101001aac805a0800c2f155b6880565c8a7400040803ad502160c801808005150e133c803c0804ee9016dac8002083bb670001288028081752b002bc8801e083cef90002c480065be5a00018080020bafa010806e08021fb0333dc804009365400480804325020b5c803c0800dfd01890c8078020454000e,
  0x8003fb1c1778804e08089fb000234808404e3b4001a081d9c3000140810601fe9c0030080048b09441c800e173948001808015411fcbe8800408043f1000d80800c0560e8001201d064003205ad6000340808a4f006f78803c3678000068d017d00042060424002e0557d00078080025900df2080980815ea7000170808401f348009a09886bd00000c80180a748400149995a4004e0800043066d0080360800281036f8c80ae0830b2100087881967091f4021202d32800cc187d50001601fbe4000203de200060098bd670000208052185cf40054080128f2a76ec8194096b9c017242b17800cc080405d003db0801a0800757016f3480642f16fc001a01b7c00078080068500a270804c2e2b88004a28b4e4000a08016c3038790804e88b6e4000c04bb4c00620865b3d0001d880421de204007c,
  0x956a0010405a6b800121a97d4000608066070070e8803602974c0046180000b3a08f081940804f6d02175880ee429bf4030c08000b3015fcc80a208017b323c790820a080003504c344801e08159110015c080060aa94c0036080276b02a1c8807408048ef000aa0805a08054410146a480580801bc508aaec80560805701000a90805a08126ef002fd48024744e74002a08055b7014180800658070c000a0802a5f005220801498a6b800e86a9b1800900800c733ea5b8801402eba0001ecf023c001005d2dc00662a32b800da081121300044c805a06b71000903d343000040800c5b00ca9880e0284c4800340801acf1a454080060288840078080616f0053ac80260bc588003408025730035708032080009d095f24808a1764580090090e7802ee5df59c03d01ee34c003608097b1004e9080380e3a200022749f7c00a2,
  0x34fc80048be7c28000e068cec004c0a7964005a0825c2d0000c0804237f08c0036080082309e19080d80800925251ca083320814603000b14802a44e64800040cc660001a661804003408020110029ac80427098c0037a2a2ce400c4216d5c0032082aa39000d60800608244210011bc800a0dd7c0002c080164f086cf8809a0801615044a6c805608087cb0001a8801c08284d700021080260fc134001c0800083552504801a4ee158001061e2e8002c08074150041608060022ba000183f92f0003a0800fe90ef69481e23e8df8004c081fbeb00096080540801877009408800e027cc400400b53bc021008000c52d9f9cc3b608003d7007df080fc072698004c03fd80000622d3f40050080d1d5000694802408005ab002d64801247b1f8004cb3ff700018080035f3eda20802a080be6f002b5c808c088f0950000dc800a,
  0x80064757f4d8801008e968003e423a94002a0391d801180810cd3004ea88008939a8801562b1264016645f9f00014080be250026d8803a01b95400fc122694011a136f980384828240004a08014e70b47348046081d7a1001320801458ed58002e080aa3b003324800e0d7300002a98a8b4002a088b1ab0000b880302b8338002a02cf6c0028080244d00eb5c8006083e8b5000108802a080684d000384805c080016f080025100c79500420726e80040080134f0089288030080177709fdf880f812d6e8032e080029501314c80600a5486100000c80200563ec0036831920001e066ac4002e08066310008e8800e0868447000094803008117df0011b480d0080d20d000b7c819a0801271025378817a22b94400a2080046902e90080227cd0f4000e080050b60196080360a1d1c000c4802d4001822ac84008e0298b0000c,
  0x29c2001f2080002f05c9b4801ec109c0000a08021fb00138c802008036b902678c809a54c408001860dba800068b0b2400060793b0002a08024410010ec806c080112d0035ac803c0443f400301ccbe4001a02aea8005a396bd4007609488fb000018803c0805f11000360804e08001eb080029500bf050072080164509e9a0808c63f45800060802231081a24805a0802af10011f881420814ef7001f4485c602b4f8002208047cb003dec80060801f9d006108808a19da9c000e08001cd016928801c4ec0000036063774000808024b500b3cc80a006c3e4004408008510a684c8004080003506ab3c801a0805461010180802808001a30800241011671005a044124001802eac40038085b021000064805aa2f328004e08032c9002714806402a0fc003608010b10101b8801404ff90003a149f4c005c08a6ae300001c8030020bfc00040802c3900b82c8032,
  0x8011fb002484801a08030590006c880ea01c20400100803f910003cc803208169e7002e0080be080fef3004e6c8014080074b00846480164eedf0003c0800287021228800c106920001e08002dd0800443014995002a068c70001a021d04006c08061b5006ebc802808022b7011754807e37e798001e01dc4c00ba06e5c8001e02727c006e08043af00037080c60801ebb00443c802a083e66500005081cc080048100d72880482ed958000208031a906fab4800a4b093000a408001b1023288807096e9e803860b0ee400be141c6000742b0b0800104c333800323b14dc003a0800083080013901c8c1008a0c510c001e08001cf06969080200801c55015b508006081908b00072480be0283380006081b569001f74800e3b3c00006608018ad009e0c80844ee0a4000a08094630007c88024080028d08007370067510020575f30019808002bd19292081da0803cf700067482a6,
  0xbf6c401da940cf8002408004e1282ba0802a9ce94c000208008c301ec98805a5278ac002a6391c00178080dd350004b0812e03d3cc00ca08000e5032ca0804208000977c0ac4819e0800fa7053fa082d80803be1000d30800a94d9f400083d5694004e080042702f2d0801008001af1c0fb080862730a4002a2520b0002a30ba1c001cb3a45c0012080560b0010808002bde69c002202d1c8001e17061c00308ad254008424fa8c01320803109009e708032081f9d90012d4801e0800fd300613080c0080a18d000a70814208002e3033924804e02619000300801a3f004dd080180807faf003120802c0806c77008068808e6affa4000e08223250000b0803c1dcbb8003663cc8c008e251f7000fc2fddc8003272260c0274039abc00140802e5b0283fc801e080070900386883ae081599500055480889346ec0018,
  0x2f1c3c002c08149530000ec800a08008215dad28806e03d2dc0018b1511c002408002f99a7ec481e60803c5300534880c00800a9900bd5881a20800e27492c6c806c08009550019ec81760801e0106764080e256f28c00380835a01000094806406236401a008004272dd4e4803c08002590fa294802239b658000e08026cb00e8cc800a0800925097848801e3a82f4000e01cdc0003a08001fd06a91480086daf140004b30a3c00480802abb005f1c8068080ebd500013c807008001cf080025f01dcf500205da43c001c080cdf700092480089852bc01bc080144d01177c8024086852d00021480040800bc337d84480562d0f38023a01b9d405340805c7502d76c8028a8e3dc00183e391c003810bae4002208007db003dc880320800d79011f3c8006440b88000a08001f308005ad008ebd000e2d0e7800280802a8b037ab8804e0800f0d104b448006080575f0097b0803c0802c87000798801e,
  0x29e680068451eb8000a0801ee3092f1c803c100d0400240729b400244f07f400a8080015b3560dc805c07934c00a208013bb013e8080880761d000240813c5d001db88024080009d0817e0804e456da400368388780008581fd8003adaecbc000220f7100036ad3a34000608000610377a880040806e1500edf0805602f95400226e7a20000e08045410003f4805e085c9330000a880602ed688008408003d70056408522387924019e08000c5099cc080f60a2654000e08004430803d8801808000fb21b1888042a5928400040fb91c009e121240002a24e4f40006aca72000184028f0004e08049b5000a64801e080009d08000e302af5900040801ebb0e0e50800e080181d002674802208002d705745080b6080d9d30061fc80be01ba3800900800d5506e4188068176e880058080049d04a44880c208000df5836248088,
  0x17427c00420831a800840800dfd0672608044223e68005a05dd54001812892c0018080d7a100054480648bbf24002a7c5df8001225d2d40072135ae0003c080058172073880083168e800700222d8004e0808e7f004704800c021c0c009c77322c000e0801ddb0183b080281d77e0001208000a308003c70a9165001408205570001cc800416da840050094f0f300002c80a00941ac018e0803c7100259080280cf5400096082ca490000848006c58008000c084baa90000f080960800dc90023dc8020080098900ea5c801e3277e80016023fc4005608001c900b9f080c60801b4f002fb4801070aa3c0096081903d0000a88018080029508003f5013879011a661b24013a0802f4d024940839680ef3c002a134240001c080102509a7e8810a01bd84001edb7168009a0803bf500e94c80123494a0002a080076d037d4c802a,
  0x342fcc00240bf3940006080092b05cd3080b00806f8f00f370803c08000c1019c58800c0800f25024440806007718000220805b25000c548026080085f0a4150808e08c4765000054803e0d5bc8005812bce800061a907c002015935c000a080003508000670dafe9015803d868065e080029305667c808c0805d67000494805814822400420804b770021f080240926d3300001880085681f8004c080395b0022e08002080895100067c80040801837034cd480e417d74400422771e8002c092e700042284914002801a21400020807a930014c8801c08014e30f2520803e29b0e400ee05b728000c08050030095108030472170000e2d631c008201d9d0003e02e0ac004c08000c5080011912ef9500082531b4010808010c900d5a483fc080ece90002d48300028a3c0004080052f03488480b00804bbb02fbac8016080187103a0b08020080e07b002bf08082,
  0x388a4004406b11c005803b0c4003203081801548a3f90001e01a9640050cd10540064058e6c000e019e5000220810967000354802a29533800125f763c00f20800ab5009fb080c001cc3001d42b05980028080e5370003488002082b34001007d04c0014080708d0019c4815402dabc001408050ef0220ac81d808000e5024fcc8012103e1800b491f2c000929d8ca402fe0800da30bf5e080262a7334004208002dd04a1b080cc080149f000c8880ae40c26400120800e355d9aa880160800959006a8c801e410a900030413610003e0801bef0036d4c0760800e590170e8802c08003370a7f5080240820f270001b8807c08016e5137730805a261f840492995bf8023a1c73dc001238c580001e0896593000084801e080127300b328802003c18800060800c0711c8e480a808012b5004bac80f4,
  0x4c878004a08114f5000d4c801208016a9001ea080d00803635003600805a047d54002c01b35c005208002ab156ab0801e0809d2d0003b4800608218e7000168803e069964000a68f3880062080023b04c0cc804808077ad000bbc800acc1fb0006008002e300d8f080149c27f801f60800be900fe4c817634a39004d20800e1700183c80140837c690002fc802a087514900005080ea080a1ab007ccc806c217ccc002e080007f054f1880741c2c40000a08017e90147248006289560005c08b5495000038802801c608000c037b0000266ab344003c387a6c0030080504500292c8028080179505ea4c802a081ede1000f18803e0801aa703d8f4802e0cf4e0002a08004cd075d5c803e0800a57b1fd7080f008003fd0137308136080340101025480a40a3cfc020e0800ad96b3e2083c842e3f00012ab28cc00160dce0000061be72400540801867003cfc800c,
  0x229bcc01d6080017b0234f8806c08001a511dbe08058080025f027d5080320806697000b8c80d608000a7080032b09d861000860365000180801471002de0804606d83c000e0520880040080dfd5000c788066080db310051848056080d60f000280802203b994000e08013af208ea0806a028b0c00440800df30ff9d480881a9ae4028e7343b801980af84801da089da7700009c829408005770082a48092a94cc800220800f290c363c80143d46240042080008908001eb0212c9001c080059929d54080205000002a81646c00a30dcd4000e028f7000220804dd7001a6480600efd54003604afa0005008039b300c640801808004a914f77080122dc7c400120802a550029c8803408016e10587a0800809ae0bb00001080dc080044908edb880a40659900042a2af3c0052069ca806ba080092b0073bc80081f0fcc00728563c0009a080a8a900c09c803c0803dab00267c801e,
  0x80103d001b6480161304e8003208002cf08e7ec809a160d100042649e0c003e023f30005827ace00066080130d003b9481220817d7100065082bc101e9800b60800fb50064048076030180009e0800709004934807208000c108003350278e100c608012fd0104e480a2080002f080073708f41102260800da300399c802c08890c30000ac8034086e4f70000b480cc080094d05e20c80060816d330001e0804e208efc002434638c00863442100040100007189d510801a08017cb20b6e48052080dcd30039a880180800647006528800611c2a400780c3b7c03e068f4c4001c080003d0f7fbc80200802531016f648012457db000640800779a5d0988084080002508000c13c93c1000808725c50001908046080043f02bd048014338d940054186c74003c080ed070010b48060081cbcd00008c80823f9918013a0801d630058c480d60801d7b0240d8800e18370c0010078a44005453568c0078,
  0x813f0d0009cc806e080c6350028e8807c01e900006e0800655045e3c800a08099cb000810803c080e7c50006d8801e0285fc008a0804e91000438802008064390164c880280800cb909e14880480817a8b0015a8804401e860017429a6c8008a0800fe9078a04800c080238f0049b4801e0a09f0003a05adbc000c080c2cf0003e4801eb387e80006080187101ae8c802a0803a1f00085880aa08017d5139e6480120837e2f000050807639f4440032080040900ffe08016806844004e406218005a0800d85594dd48060080159b01479c80560805cbd002af8801c080083381bf40800e0800e5d01cf3c80780eec0c006008fa8c03127ec85001fe0807f610108a481d408011830026b4815a02b1b800ce08001b108005db0164fd000a96f4c800360439bc000208000df29150880820800cc700864c80128bac7000020800bb70335a4800a0fc648002008041770034d8800a54afbc0038,
  0x2d22c003a23b2c0002610e9040040080b7d100060c805a08001c908003a9029c41008c0aaeb8009c08000890380f081240bd58800c67a64b400320800b234294288070080010f08003fb029569003c08000470848a0809e13fad4007c080e0f300071480020806ff1000238801c322b30008a0800161363594806201a0a800880800925002d4882d0080059508c148817008011d1002e58801e080114700b1ec8048080047f0074b4800608090af000730803408002dd034098802408001d33b5080802008001b103dcc08070152760012209542dd00002c802a08009892f0e88802208000b508002e30300b50048172bcc00442889c4006a080039710168880680ddca8023a08002dd071dac80040853c990002ac8008042f2c001c080f04f000b1c80060800151016818801e085e88300006c804ed5d02000020801069000e8c801c080021d1dfb2c800c08168d900017480cc08005db00bae480ec0382b403580801f510fb9dc806c,
  0x81522100011480080800209080051100bdc50046080049311e158803ccd9a10004e083565f00035480060801357032ec8801e09a09f900000c80265df220001e0810c4f000e3c804e0394b800040b4900026a47ea040098080017f080044300a45d004008010a304659c8042080060d47eae880b4082e30009c0ef08802c41000047274470805008051070047f080180800d4f056500802e08015cd12d6ec80ba080007f3683d0803608001330194ac803c3d64ac00560800e8f0197e0806c0802dc5038498803001e578007808006a3009808803a080594d019bfc80a40d184c00d00801763045bdc802a17e7e80002080a3e1001f24801e081393f0013e8801008000258f8248809e0f610c00d20b3c3801c8087e94300003880280800313009438800e081724900029c8046080009d08d000810808000fb0c99308024091be65000018800e080894500027482d61d2c60015432149800740803d370068308012080003d068b4c803c,
  0x22b9f800706a2fa8004234d67c003608175270022f880b0081736f001bf8800c7dad90003c131a580028d91f88004e0376a4001e0806d7b0096f0802a26e104003e08072ef00496080040800151080016705a379000e0802d710659cc801008000b308002a105bd7d00980801021001d9c810208018d1095378820e08073ab00aaac812808075910007e4803c0ae86c004e080088309ea58805e701604001a190dc800183269980058081a915000e888062aede74001808e8e9700001c804c082122f00020480546658440050080f3c10002a4801e7794b80028169ae8002a01d8740018080066516764c808c03c904001608000430bc9d0806ebd1f3c00ca0800b9300810080f6080f8d700069c81580ce8dc0010080132d0382bc810808031ff00df44803e081f6cd00035880a80805e75000fb8847409cc80006c1bb9a800ea1089dc002808006232553548030,
  0x80041b3533608004281cb8002c0800f67001d80800a01dc940002080024b080a98800a0800b9b59685c807208000351b7350803c0800b3f0110e8800808001cf08002d700b2b9002a080946d00032c805e5464980092dae67c00540804ed100998c808811f61c00aa080082705a62880c40800a9305ffa0806edba8bc01901d3bd400549407c40120080085f06630c820a0805921000af8822e080183b000fe4804408016f900215c801cd34fac000608001eb01bc00801a0810cff003afc80640802047133fbc802a08007510976b0803808016450064c0800c08007bb009ad880540800107030280805413866800403858180020148bf8001e0cda95f000004804019fd94002a029658000e0884935000044806408083b1000d74809e0720f8006c0ca7b00030080446f0003d0812c17def802860802d1d000594814008003fb018aac8234080827b00103480363bfc0800e208002c50256a4800e,
  0x5c3910003c0a804800900ff22800900800dc701a9e8801806e8c8000608156fb000a5c80860846b002440bc8f8041c1da4f000063c8f0c005a0801e17026750801e08004bd003c64808a080a5f7002980804808740f3000050801c08083650003d8803e080680902425c8012601ef80048088657b0000c880040801349002e80805002ac20001008000e94824c0803e0221cc002a0835d0001c0800a8b08800880200801b91008618809a08010390021cc800e0801da7032c38802a08000e5453e84800408000c1080010101d3f50006db0cc0001808104450006f0805c08007d3020788808e08010fd0ab15c814c0804f19007b6481e408028750222b483fe13f6a000408f6160001a080bb2700026c80cc31eb3c011e080156530d608800c080038b09a5c080020800ef9001ed4803a08000c70800191032fb90048051918003c080007f06abc0803c0967da9000018800e080bee500467c801e033e300048,
  0x80107b188b7c815a080499700ab18804e1a0c9400420800a61003288803c080210d03aad0808c038b4800280cc978003c080033724891080186eb020003808017f315809080100800355080076d007171006e080903700044c80160801b0500094880c0099c4b70000188284080df73001e40800408040db01c0f88014cc7c9000340a81c80014079a80000604603c001e08003ad8207088046b5ebf4005a08005d10043f8803e06274c002eb86560001a08b7f5900005c80a80801fd30b91ec8048081392d003544809a080acf90001f8806008124090002e880c2080432500e12c850404258c02103408dc005411db74003a08015490569d0804208048b9002cf4802a08017a51071d8802002fde8000a080f8630002f4800208021f109d7e0804201df2400b4080085f001e8c80580800713010a1c805a06729000140801d9f0ca118800620f9d4001cd79d3c004208000e5014d608048,
  0x852d3f0002fc80420804e79008ce0804c08069d3007fc880081629b8004650e98c011a032dd803503564c8000a0205ec0038082bd7b00007c80426a1cf000280800223056a00803004536000661441ec02a2080001fb895b0804008029e90571b081aa0800209080025900e005000c0800c8303f5ac803c08004811048d4800e0876945000070809c08001bb0f03e8802a03b08c00280c7e3c00200800ec3002534805e08012af0fbe08802001c0e80030080b105002c08801808353510000e880160800a7f38739c802c0805eb700639480340872eff00003c80140800d6901e794802808004b103eae480aaab04f000229a809c000827c7f4000608000891c2fd08022031cd400b604346000b40800c7308e4f880068fee040040474fe4001a080091d06db288066050c7400ba080cb990007b8800c08000ad0402e0805a080397d04d4a4803c0832bb700008c80a0080005902cf4c82fc,
  0x6d8e00010080050307584080260658fc001c08000f1169734805410be4c01461f93480078055c58003a08084f70023c4807e159b880018d25aa800060e17ec006c2224bc000c08059b3010e248074650414011a08001f3080058f017421000a08001a308001fd0089dd000608004bd0114c080360837b1f00014480560800061037e2880408d90d8005a05a054001a08000491ac240802e0ae57c0006838d58001e08020e700c33c807a081f8c500015880700800d3d06ccd8813a0809a1b0008e48334066a8c0230085ace50000ac800a0800d2d472d5880960830479000624800208035b7004cb880760801da5015d2c80cc5080ec002608308c30007a8802243fbb40006165be800320952e6d000014800450abac003c080429100246c804a5584700016080037100abcc801401d77c00220800b9b0014b88014081542b00053080048aa8a80098059a88002a,
  0x803f0b00bc5c80180801e8901127c800a267d08001408013691f1c20807e08b0ef3000064801c0800581009cfc80020ae4e8003c1ecc10003c082457d000578800c080139f250420806a02add4007e08000970ba0308012080087101698c809e08014b702b9d0808e080044f3ef16c80b43cbae4017c1a68fc010c080062f61f8b485043df14c008c0801393000f34800a6020280018091ae800981d1488004e080997d0004ac802e0801c550026d0800808769bb000040803a0800cf7007224801e0800955598ad0803c080327500ddb8803eaf9684006c08038c9044b9c8078080258100b84c8028080022d02a0e4805c08000890291ec801c040d94002008002e7009f7c80422bfe500016080edf50008348054051c3c00729867a80002080034708004fd00e3bd00185e4074004208003130b7160803c0800a1303bd0881720801c2d00ab54800eda2858029e08125650008f4817608185270001c080f0,
  0x8001250441a880200282f80054022d90001808000b30bf8c0800408004cf0577f8807e08001f306bab48174294744002a112f8000300800049080006b1220a10044036b480096048d9c00060c85600018054ef00010412b90000e05e19c00cc0994dc011e02f8e002520f1df4009c2cee0c0002080015d07d3c0807209edec00100810979000ce4803e0803c4f001ac0800608001190a99c480047f94ac0008080082900943480703821940026080046900a4b0806c2b43080024080112713b850805408002234c33e8800607c0040012378518006c6947e000340801ecb00eaa8801208007e102d99c8068080038f38d1c480068595f8006c0803d33000b60802a08080db000a648036357a60013c08005f301dad88062081acfb0001fc83b8080016f080036d03b13d028e08000e3033bb8807203e70c003e082c87300066880120809ce90001dc8084,
  0x34d64001415f52c00120803e1d0004308072149cbc002ac57908004c0800dc918f4208012080154913f734803c2fdd4400060801d41000af8803008c097100001880029d8874006408031b100971480244a8d640002083bebd00004080a62bb60c01c408000e5021f5c81b0086f7370000bc8118080745d001494800c0800fa7003a14801808110e3003c848092031250036c0800ec3001dd8816c08006d97ccd40801425089800040a6350000c08518690000788030080085f0164e880180210d8001a080ed550021c4803666c758001c080089f007530803c08072d90008e88012083f1c0054164b740012081d1fb000348802a061f74001a08bf25d000020807e03543400600817c8f0000dc81420f0120004e022bb40002085766500004080a608002dd0091d48024080048b015a14840e08000c104c5f080123a023c002cc340cc00120806f1f001af0804c,
  0x801505070740800cb5e3780018080011b00c948800e08097d300485c802457433400060805d5b00b3f880040812175000300806e0802b7b08111c802a08002a50138d0801231aef4000608000ada0c96080ea080352d0011cc80ba0800cf10022a881ae546aec02300805035011494801207e4e8001e03a7cc002a9bd9c800101aede80080032888003608bc86f00001c80c608058bd000eb0800a080dc49000744804a0801565000e7883ee0800b1b002904801214b968002c052f700034080025f8cdbb8800e01b89c00480803daf00ff14800a1d431800660803bb90009cc805c116594001c360b4c001208228bb00025881580ab72802da01ec9c00a8080134300195c80061440180006162594006209c2e77000008801eddfcb4000608185d1000110802808251090004e0803808027b30091d0808206ad940068285d240402080048105f278802e,
  0x5d0990002408034af001e48800608c81ad00009c80780800c8303cad48116080010f0847c080584d5e9000141035380078bf01080036023dbc007c08015bb006f9c807203a830006c01add8001e0800c9d03bb14804a08228950001e8809a0857787000144802a0430800030080003d0997e0804808017bf2087d080140808a79006ec8805402f14000d60803ec300db5480aa08005db0030408570080003d08000895baea10018081d8610004d0803001ed90000a02df9c00420374b8000e08087a10006148010080285100bf4c803c74c9f4002401d4cc0092080393d007d7880de08038210009dc803a0803605021c788008080074500261880c4080d96d000210801e0808bdb000c2480420678900012a0c1c400aa02ba6800ba08532e50000a481261a5598016c4ff500005c13a7e800640801efd00948080ba94af3401ce08002512c8050820a198a14004e,
  0x52872c002c48c1e400460222c000f20b71dc036015d634002a2add48001605aa44007e03d6200024080015108001f70c9ac9003c080003b1319a0801808001670800641015931000c0802a6509841880123eb644002a0800755089b2080080801979000f7080400878d00006bc1504001e049698001e08000b308004bd0150fd0006080146b00d0808018047af0002c080071f0272c880340801ddb04fa70814008001f30c7af082bc08fab7d000048802c04dfc0000a08001bb5a2a54800208001b101d1c880165e24d400420ac488005608002dd82679c813208bb45f00002880c6047ac400ae08005fb020180838a0d50dc0052147288007208127bb0007a48018caa15400900c49a400240806871001e84805430240c003e0800dc90013a88082120684004a080005308000670383f10010090dd9d000030801808005d500fcc0801e53709c000608072a3000be880e4,
  0x8022db04aa18803801b8f8001c0801115007740806002c580001ada6e1c002450062c0022042fc00018a7d450001a01a38400d20805419016118800a0ba1d400ba063510006607ffd400060802d49039d0880600801da702c778805a1f3c4400540d8384021c215bbc011a08009a3040bf08492080061f1b68f48126080097700372080180801dd7000c908018054c0000329c260c00121a30380016c6900c003e0800dff055f908060080a061008890808a171f44001e0a0840000c080016109a49880300805cf90047d8805e08002ef080032900fb35002002b84c00240800463005fb48012a833e0000c0a2008000a283e6c000e9bab9800060800779115544808406cbcc006c080004708000670bf7ad02ee08042e3000af0800408134090001c88080080020901a878808a45a7cc00cc24c80c0022031d88005a,
  0x8cfd49000018800e29b78c003009ccd400ee0800257060d208050021a40008808002f9020cd0801e0713c400d808017b9000b04805008001394a126c83f63127a800060822d7700067c8016080001f117000800886899000468ea3dc0054abe4cc00360802485015210802a0804dc90113dc802a0803c970556c8805c0810d00064083ba850000a880aa020f5c00b808225490003cc80381432fc007c080125300b10c802a65f1a80138080345507aa788008080220f01e488803608000fb28d524803a08004fd3b3fe880800808dad000fc8802a080089f018e54824c14a1f4033422923c00140b47940174080008903f48480240c65ec0028263f4c003c0815d57000c54800e101f1800580813163000438800e421304003c080023302363c8028149424001e0534d800c8080060706cb188022100006716e51c800e045688004218fafc0046,
  0x2c4c48000c0800f29172ec0806c02cbf8004408000670e1fa080cc2aeb48000a0800c6d038b14813208003290800655005551005a49bf2400321d26a80022080085f141c6c8038082c03f0000648036080386f00294880300e4428001001edc8001a225f440042085de0007608022e1001434804808001df01c32c800e0800a930048688018080327b00a748800a080130706bd0c804208064a300a38080a81dbe9000509b13700084080a5cb0078988006080050b03558480407bcabc000e93a36000c00e79a0020a03d51c044a0801381003b3881ea0801af30682a480540800e7d01d814803808061ff00d69c80120803eef02d368805410000070800059c60401000c081dad100012880041ae260000c080009d0303188012080033b03a8e480780803e330054cc80560324c800581db608000c1371c00018080dbcd0002108024045b58003c1416f000740800de70b27c88058,
  0x802d6103b8c8805c08ea3e500007080100803bad00d11080126f735c000e7b2f90005a32582c00280800e8f0d4064806608050b702bce080060801a21002634804477a8b4005e48d170007e080443b0121148038081112b0024dc809079783c0052080009d022ce0800e08013431e8f9c8130d416fc043a64cc100016a74dbc004e0313f8005a45c504002a085b5a100006080300829dcb0003c080de4163f400f803983c003c82012c004808004090ca4fc802402bf5400ac0800e95002f9480bc080025f6b3944802201bc90000208007eb0926ec8058080009501e51c801e4c224000140800be108abc8803c080109100382080d008001370e5b0080fc0801c1901201880980ffcc8008a0fcc1403a00800df33c288c806208002bd02eb408006029ffc000a01d8e0003805429000401b2250000e607394004c0803979002b748012,
  0x50494800080a61c80010080071f0c5358801e080b7ef00024c803608001e77f9890802408000c7017f2880501f7878009c86f15000a00802f81008d908018080003b410b20800e080f2ef001ae4807003618c00785cc0c400180b2404005a083ea1d000510808a080006503315c8006080214f032df0806803aee00052080f02b00269480300807e2f00be44802608e3ad3000050804608004cd11c5ec801e08269bd0003488020084b38000608038330005548034080c41f00012c8096075558001208013870051fc804a0448f004860804aef03571482b208001d300ab408034089ea95000018803c04932000240800355009d38807e03d68c0036080007f058b30803c0802ac5002a48804208063ef00aecc801e0805a290300d880182cef680048cea8880036ab5ea40050550ea400180805e4500f5bc802e7e47a00042080004f0b63dc80080801c990bae6c800a085dc6b0002888018,
  0x81fa03000c7c80a60800fd904fa88803008002690f12a8801408006c51da3a0804803179000b407eec8000c06f0b0008a081f46300017c801e0800841006040801e13978c008e08001070c8298801a080ac4f0078d48018081f9430007f4801608002570088f880cc080155f010140805a486ec400b4080031300b364852e0800d550011b88012080035b00528c808a0812509000a50800e0805bd50079e48036080751f0057b880105ea0b8003206cb4400240358540018080028d012f148036d594a000720801e070192d480960768b0002e080006708d3cc805088f7b4005e0e8518001a0b956ef000004801e082aa810000688034080002b0cf300804e0800ae5061fec8032080058f01fa0080f40806fa3002718817c04942000821e08c4001208018b312289880080803835042f388042080087105a19c85460828ac50001d881bc01c720002e080130d00a404804a0600b00028082da0000c,
  0x80a2430009b0801202236400700876cc000c3d8b9400142dd1d4003031b35c009018bd4c0018080a7ed00081480063f96d000280803335001d40801a03a354000407e99c001e3530e8004a0801fff0fcb14801009c766f00000c8032264050003c08001f70097888046085fa3500023480e002664401560804061006f40822613518c01c40810e1f0007848330145eac002809daac00140acb74004603a068002408000350992408030082f1d3000060806c2e2138009808fb580012080263b0008fc801c080d823001b9c8066080028116305080440810b830039c880400320880008080d427006478801c0b5b600020697760004008032a70029a0801e0b6f0401160803dc10105e8831e08001373dc03480347aa7440060174f0c003667a8f80024482b20000c08004090129a8803608e23c0014,
  0x73b05c002a0808587001d0080960dfde40112080004703fe708294ab87d8001808013072f4eb883f85648a800c009e2280004080026b013b608006080089f0087b4805cd11994003c0804945000c8c8046a28f8800480801a93187668807802e9080086088edef00013480183aa65c0016052a70001a08224a10009ec809408007730803ac804a080069d00524080060805bc900140c800a085320005609d784001c080698900b73c803808544690001248016bce260001e0803fe9015d74800e08012b304bb38803008029650a5aa880280807a9b00319880081a25e80004080052901db8080260800355028804801208000c7045b508004080022d02cb9880060804efb017f34800e0800f07001fa080760576b400ec080586f005cb4810808012df00158c868e679ad0009015fa50006008010510020d0801408004d501641880ac08004450e3430801202d6cc003e095b100030,
  0x83d6330000e8805408007cf0020e0813c027138039808027c102c0f8803c0800e7d00290080287652700030094dcbf0000308002080023901891c80360800425025960801e0d9a8c00220804369000360832ab556b4001e01e510000808008c300244080462800005870804c0020c8750003008084af011ad08016080007f0376ec800208b3327000020802408008ad044db880ee095e5f100000c802a08001c908005d50142f9005a0807a27014ab4801e08023f9038ec8802c080657d00026080243dc8b8002a067924001c13cf2c00440df2bc00061f0b88006c0809c1100fb20810027f36003ea08003df0196a4802a082608002a081d0f900009c801416040c0010082e5b500056480360a50900008253660000608021a100454480180800161121744800c651c2c0012081551b0008088034068e80001408005db0525b880060800e5d0024f4801e08161030023f0801e425a7c00c0,
  0x801c130b8df880c00b54180016080b0cf000d7483e4080041b0092f480020ea9d000526580bc001a08003df0760e880300672f8003cd564a0002a0801db701e42480960307a0002892eb90008059d1100054080079f2489088058080e53f0007f8802c2773a00004080468b010968801803f258041c0297b000060816dc5000adc801c08ff6ad000024801aa923b8002208006df00291c819a080017b2f978080f0041660025c08007610192788038db287800ca0800709ce1ef4804e08001df08002e700a069000e0805abb00050c804e021f70001e1281940036022b580010292188004808216910002e880f808003f5372788801c0838c03000270801e0802f11017a54801a090f385000020806008000f12445a080ee0800aa902cd3c814c0800335356c2c801603e0400030080b98d0001e0801829c370002601e05c008208016cf012d2080ba358e540092,
  0x80040f2d2da88048104b68016a082235b000bfc816e082ea8f00032881ea08000d3080035f015cb50066080307900e80881f41975300094080684b00136880240804aef0007e0801a0812d0d003e6c802a022058003c080003b05d5e0802e0800281008bbc808608027ef03a79880660697cc011e33ad100090080040701b27080300a56f0003808000ad3726808040107d00014c109448008808008231bffa880200800f31005ee88012082520d00008c80223f1770006215b6bc00c0bac00404ea08016a90022c8803c080006708000e36da161003008008710b7fc08078080026508004a300a7d1004e08964c00560803d1f01f59880c40800061069000802a7262dc009e71e490004e7bc614002e099fd8001e0802f09000534801a3482a8001c080074b281370801e080df5b0005ac817408016d3006c8480200800dc9008dbc804e080064913d17080480806ddb0004c081420a19c4000806b8f40012,
  0x8008bd00446083fc17e0880010080a9430002b8806c08030b9017670804e04725c006c080009708001cf02a99d00a40820f5700052c8066080327500578880101dd918000e08019c703c4e48022080032b7478e880f220e324001c0800a49004c74802a080035f080043f00fca9001e0800cfb02a42c806e080550d000460803c084f08005aaf0154009a080246b046800806c0800b5d004a58802608006fd0020e4800a080167502acd88030080006b08000bf02b33900fe138c7c00960244c00576153074001c14aa5c0036bf37f000320805707000ecc801608005d5006ba080120807039007dc48050081a99500036480460812319000e70801206354c002c088aba700007480a6083c5b7000078800c080123100345080600f3b7000ec080039700a8c880100812aaf002aa880140ac5d0005e8d3fcc002c09382c0010080838f00327c808a080a2a900568880800930fa3000028800c0df9f0002408846370000888028,
  0x80128f002d78806626d9fc001e087682300006080260800a6f0233d4801c0869d3d000054800e080009711cb40800606ba74005eb20b4800240804c550008d0807e69b484000808007d302f86c80600801a2102d2ec808e268c98009608006df9cfe64822408140d100082c8070080006d03fa5c80a20248d0006c076728013e0845be900006c814406b13c02e20800251152610803005da50006e08001a5080069d01109d000642a318000a103f5c0008080045508005db006095003005ef9c00840801b410b5c2480120813f49001978803c770ce00070080013d03fe40801213329c0008222d7c0060080dc3900245c809a080010d0b374880fe0d042c027419602c0044483a9c002e583530002616353400460dd71800f0080092f79b348803828f1c800549a0b80000c0307e8005e2013b4002a10885800a408b4b00018,
  0x8222910012e0804208013bb120fd4801c085e7c900005480180801d9511f3c4806208006bb33aa9080647586b8003670b59400240808eff005ab4800e080016708003e5012519004608002bd00635480060800de70016808002779be4001e0800295a0414080643b9da800740c3ad000160800d4f01a25c8090083861b00018c800e2df71801144e0a000268080670301aa90810e598cec01bc422a24031e0800e6b0f7e60809e08009a900193c80285574cc004a0801085259c408024080060746ed5880180800751006988800649b77c0016369ff0005a3b5644004830f68400320e8958001202430400e405d64c003c0cf094001826d1540054060b240016037c80008a080aaef001d648596080c3010013408306080d45f0003dc800c080c8ef000f1c801002b32c004e0802ccb03036080200374600096081c58b0001f48012281fb00034,
  0x80046901d940801e0801bbf02340c804203c000001e31707c001e0800133080014b036c19007a08006fd02a6bc81020805c4d0007d080940801d5d001a888494085e825000140810831aed00024080bfe1002288801c1676d0003808000b502114080100826585000d20801eaea8e4006c08021d700785480b60800de5005d2080523ca83c012e048aa000f40800527004518802c0802b3f0c7fa08006080df3300014c8010103014006808079d5013a6c8016020c88000c0801c130685e0807808014e7000d5080240803b1100dcf8800c0806bbd013dd0803008002dd01b390802a0800dbd0055148032080002b080005906c099003002856800340837e770000f08020026ad000300800bb94042f0803c044b8805ee10c8ac002201f998006c036f60000e1f0174004608003290583988072045654001808053e900e69480de0b7888003008001cd080020901345900240b12400066080032b4df97c804a,
  0xe1d6000223f5a24001818186c00260848e9b000320812c15542800b82c281800320544040012121430006a0b75dc00900803f5f033dd480baaddd68017c0a0fd00022080187d002a2481a608008710893608012083988f0000d480880801583022cd4814c0804e2b02e48c80180c656bf000004803602e9d800700809b17001e78800c08000b5218e80803801af5000a60802b99002eec802cd9dcec01300808003000dbc816e044a90003e08006830107fc80360800c110c1058804008003fb07e0d880060804937001b9c801a0d469800be0802a4f04824c81a62578c002040d3058002408016750013f0801c087e8f30000d880300813dc9000258804809e8dc50000188150100001fb1e508804807ad78001e0aedbc006e08002f903f70080fc0806f2f0003b88042080276b00dc94807008053ff00a53cc00e08047dd00497880463deef400120800065254538800c,
  0x141eb40016084151500009080140800713002ba88006080052905ed848022080224f0024a8817a080013700fa14812e020a38002408007510031a08060082827d00076080400801915000a208002080011b08001e70172dd002a08029230063e8815403816004760dffc4000a081eedb000ba0806e11e0ac003a0858feb0000308008080042504c0408034b0d1380056085739700004c80169337800014049228007c0800d01013c20803c173508007405f00000b208002592bbaa481b25b0dc800640800e710099f0800208023c500097c8036081093300020080280c76b000140adab8000c1554500040096c90008607184c01ce080089b3ebef8831e27a9e4004c0a4acc001201cbf00096b0a77400060830799000918801e080db2300138c8068a68794003a0824fe30009d8803008456d900010884108f219800340803c4f0114908018052c800050,
  0x8b8bef00009880040f789000240205c8001408006a3035500802ac532e400be08000e30413708026083d66300009480429c00a00060088e1c30000a08040a88e200074022d0800340803661006930827e08231b50013c480fc37339c020e0800241015fc0800e47c4ec005208000b3033c00802c080fb75000428802a0800061080017f47b955005208009fd19c4d0802a0848e5300009c804e0801087001d408092080512300041c80f609de2f1000010813008042c502de708020080428501207080467d5bcc005437ed2c002608916f70001108028110040003c08b925b0000188026080108500931c8012080189b003c38800c08023d500bcc080162a822c01202d1a7c024c083569f0002dc824e08069b5001660810602790c001809e364001a0801f99003110804808007ed06d4e080060800da3361b348034080e32300120c808a0800d4f001968801401dc30001808003a1004b40800a08168dd000c9c8008,
  0x432654007408030bf0007dc800608016f9002c608058080b8270001b0806647e8fc00260a8128000a0802e0301718480b0080037100453480120883aad000040803c080c8b7005908802a9b818c001e25c04800100841f5700052880509602a80022080092f0023f480b0082d72d0003d48054080006b080009504d39d001001f284002c07fa14007608934af000048826c2fd0d0004642411c001208001c101d4c08018080944f001110807e08019a9170a0c804a20bb80001e0819f51001d5c803050587400520951c0004e080028d08005cf0069e5007e0bce9800f00554b800a4086107500008082860800e174a46fc8114082c5d5000054802608062fb020500801208036af001acc8072080007108000b3029be900180309b8011e2b5a7401fa08088a5005078801632fa84010a0800b8d002258800c07e2c0001c08005cb89ef0880141965a00040497a6000660c5d0c000e,
  0x1b83b8000e080862100b52480420801f0f007c2880401800011205fc8803613854c00300800b5d002bd481768d92f0026808004a90b47808026080374f04f5dc802a67f8e0005408049ab010238800ad562c40030a8fec40032029060049e30be9c00120abd00007029f1600036591d8c003c08003df11e2b4800e58efe000700804bbf001140801e080038f4348d4803c080122b0657b4805a080b25b000378806c080000b7cc80080023af7d4002e414060000c0805f630004c8801a08052bb01643c800a3f774000200253000058080151f000b70805c080002b0800151053ae900b80816a75000dc88036080822500327c803e0260c0000a3f00fc00f86aed4c02f80831b4000c0c16ec01ec0801d4100342c800c08019cf00c18c802482d46c00140818f9d0005b480b8488844001e088e480086081313b001424823408030c700f04c8010,
  0x43e9400700804e5300bb44802c16e6ac0244273d4403609e9de4004a0802821000928800675ea340016722220004e08ed8cb00002480240801e4001a0800d81009f38806609cef0b00001c803a080510b0025088008a02a180006080dc51000ae4803c080337f01b03480424f7770003c1a9fc800de0800371009d84800c0800853009e148042111520001e02a01c0046080079d25ed38806e080058f0a1824805a02a7d800400800e7d061848801e082410f0002f4800e08002d7029cf0807c0b971800bc022c40004e89ec24008408133c30016e486ca495588000601aa6c000ec70160000c038e78000a09a254005a0700800002081d8f900040c802ed85760001a9c82c4009408007130463bc804e0800af355a6b880140979000064080a021007788801e08012b9004d1c80722e9308003c08001d3097020803c,
  0x813f2700034480544cbd4c0078080238f0d921480604afbfc016c08270e900033c80de08366c10003d880867297ac01720801b7300286883ea08028f70257c4807a052a90000c0832ffb000148805407357000ac10000d30ade088078021138002002e948000a05007c0012520170003008000e3081a50801a29e2c4001e047300001808063670010f0807c4ee028002a080f89f004bcc806e66f668008a080007102764c812042ccdc00be21559800480802ba9010488801461b2e000240855c6d00003880427acf0c003008ddb6100002c80468a8e0800240805761000f60809c65eff801702d6e68017a3cbf2c01620206f000120817beb0002d480100809cc100aa34801a5670c8001217f95c0046c9ec28002608013f300355c800a080b96300ab188012080c56f000cb4820a347970011ad448f40038,
  0x68a7405504feffc002c0802f83000cec801808099170006348034080594b004b3c802c080008303b6248004109b0c001408003010f6d5480165ad9f800840800955002a60802602fa1c003603494800d0081e22f00028881400800c2f005198801008057af00efb88048029838001e8e920c004a84cea8001e080022db030fc80f60830a63000320801c08007eb08605880201577c80022080065b5f98d4802408000f127b51480aa03fd18001e080042d013844805e042b7001b608000a304c4f48480080d6af0002c48204080426101f02c802603c11000060803901013d2c803003a5a4003a0800aab9795f0800e080116300e2c480105885f4004a0aa4e000400800aa9218b20805401ea9800142f6630004c03598800140800f5900e270802a50c6d4003c08a8cc004e081d203000a48801808006170042588010080909d00523880140800935007cd0801e,
  0x68b39000164648bc00720802225002e2080500801a05001d80800401b228002c080052702f5a080060800833034cdc846e0804f8500b188804c082d46100072080240829aad0002e88030082102b0006d8802a085d6400263104f800108ee2b8003808001c90bda48802e0f3714003e0b6c500034032a18004a08001fd0473bc80a27d2fd0002a48d7fc0052081057f0023588024085eb110000f080120d518c00480800b030017ac804801c88400260802113044a208274097cbeb00001880aa08015370187ac8070080018508001cf03af5d00e4412d94000e080268f079d20802405ded8004c633600013e0a9f2c00c80803f4100177480068cfc1800ac0800061080007108967101c40800edb291ea880be038eec006e026830002409c12800100800043080006d049ed900320803e3300465480180b5474000a52f4a00006402eac0006080040f0788e8806e,
  0xad80b400726b159001f22727ac000c0805df100ceec802802b704004e54b4d8006e08009ad4bd91c8264080041b004f9480280d51bc001e080098f035268800c0802b8d0006008090080224b006ba0800c047748004808000610800095ae0ac900601738680006046584005a439728002c080ba070016a0804c89b0f800245d0480003008000bf043920801809927000300802fed0019508014b900c8003a430554004a0804df900be6080421c9fcc00c4080029500599480c20802e07002050809a03755402181166540016022ec000a4034c780018141ad8002e0800e6b01455c800e080025f0a961080240847dcb000038800acaa94c0030023ea40098080051105a2fc8064a08a2c008008001a3080022301a9fd00168e383000060a2fe400960800bb92e83a88062080630d01cde482d60a3a08001c09ce1000b0,
  0x80a94300667c80ca08343f30000c0801a2000005968ddc805a1bb228001e02c7f4000c08f256f000044804608005c90486788012082ff650004ec80c0080de6d0003e480480801181030dd4803c080487900045c8008080015118b6b480a0c9713400440800641065f548028aadd2c00360fe7d800ae0803c6b00f3b48096080721900039081fa08013f9004f8480120800d3f00981880160314f4001a146d88001e080457f0045ec80820800853191928802608c48eb00004481b0080e8af0017d481c07d691c0296187d60001c983a1800740bb18000e20a4844000e08009d900c2e0801c080015100fd3880140800fbb0286c08064b528880002080d2fd0008e4800a08044290030608044249a48002408026590008908028080483d037440802a080116302eaf4800c19dfdc005a0245a000621c942c00160800841007770803c02d82800240800c0b003c30803201a54c03fc,
  0x80470500a8d080040804fa90007388026095ae1f000014801c376854002408011830015e4807808007db023f0480fe0800f25009df0804603966c003e2fdfc801562664f4008a0806e89000f28805e0802e1f00299480360232e000540f6eb800a8081e8ad000078815c0801607000b70811c366d78005808006f70054d8800808011630013a8805213fe84026c6d6eec0090082924b0001248078080f8590052f4800a08051f700fdf88042080f595002ea4811c08011c3001474808808001df00b34c80480804dcf013fa48056083669d00007080b803fc6000420e9bbc00240c64d4003673d02800320bea385000004806008a79d700007c8024059bb4004e0660a0005208001f742435c811a08005513a63c881640378800412080605300102c80025a7d4800580801f51003c78802a08004b10bb6a48042132f300084027678000808057ef011938802e7892ac0044,
  0x80023b609144800e0800089149e00800c0811da1003fe8806411e4a000143b6578000a08059f3000474801217b2c000504495a00042081a3bd000404807e080015b205c6080120805579000fd48042076028008a0801633016e3484b08de27c014a2bd570001c129fa800a406e6500064794ec8003879bff8001c1eea00007e0b14ec0060080001f1babfc801e2a2ad800de08689fb00006c809e01f4f0007216f3ac0010080105104fd94800801bcf4000401aa9c001208006fb00fe10800c0800c5f006f78801a125e4c00880753fc00300800829160c448006083ec890005b8801408177a7001a20802804bb700096080097100d86c805045ccbc005a082fde90001f08366026abc005e08448790002888030212a780048080008b47bae8805014d788003046d6380040731f8800903bdbb80014,
  0x8002570094c0802a02ba24002a080954b004478804208001af45e2648016057108029401b9c0043a0800a6f23fb84810e169bb0001c08009eb1b0ac8803c646080000cd9e0d8000e55e82c008201d478000e0feedc00420800871001b8880666d31d4002808042e3000b048002190a9800241475c000180807b5f0007f0801c080595d00052880683d8db80058082d48b000468801a087ebcf000044801e0812d2d000f58807e08006b900e93c80040801feb00bbd48024081cc9700027c800608001b7095970801e08618a700003c804e1c0c98002a0801b6b06228c80080801ec500127c802e0be158006c080a4ef008b20811a0c2f3402d8088126b00007480e8080034705b29c80bc93ed440088080dcdf001d94829a087ad77000030800608014e307b96c805406abfc002c083b4b30000c480040681fc00621eaa78004008018c10129d880120800c2f0c294c800c,
  0x1f3140038080006704a9d480902efb64027c08007570fd28c80ae6aeee001e0261ca002040902dd900002880163ba174008008d43c00040815df7000c3c806e0801319030718800a0801af3006264801e90b358010a27671c00460800419511878806c080038f0c27c0802008001510a5280801c080037786b3f880421930ec00324c03a000940a4298006008072fd004668809013f788020a0801549000c54801803a2e400201bebe400840802f7d00164c803c2d14ec00520800bfb0180f082d008058550063308132127104000ea36910005e080010101b27c8002080067f4f10f0c01807e0a000581c50f0004408ac280012180b9c00181e0dcc00120849c5d000050804808000890696a08016027564007208007db003090800c08492a100007880d408216b3000070804201a944000a0800e870103688018083f2350001988044,
  0x8001855722f880f80800ab50350a8800a0229a40048080048b330d8c80060801c73031b7880140800acf003e30801cbac0d800740800137080084100be3100900800a81011e30807c08059ff0201188060379458005c080283d04ccc0803a08001b100c54c80b416203c0018080354100237c8026080119b001ec8806c3d6bd0008e02d03c003008001f302963480684beaa400483c146c0036080078d09d3b8802a28760c024c08128404ce080e84f000740800608007550220048028c75d8c00301ae5e4007808001e71081ec8006042a080038019fa8004e08033f1015bec806c0803cd1001b9480220c37e0009008278bf0000c08020080074f0f898080400808d5b00090080b07022e0001c873558000c0800b470537f081200806803001290809201a35c002eb8e750003c08012b50ac878807a08021e5006b14801c0803c2901b95480360804c5701d58080147af078000a,
  0x80008301b45c80440806fd300062c804608000bf04b70880300800ad92c63b8806e0800b991f65a480340800eb700d2b480480808207000b4c800c03324c005a080413b000828801204c23c006208010a300e29081ea30bd6c0242078aa801ec080191b0080c081440f54980006080543700053c8040256cec005094711400c608001eb0c3800806608235f7000fac805e04ae080024473e500008080010f026aa0803a080019900dee480540808c5d0005f480a847c79c007881288c0062080006ba50a008030a73c6000280831cc90003f080420783b4009c0800cb3007044805c024db40088c8195400c003ab9c001208075250015d88452080034702942c8004d8b91c00960803d2d009690802a080e7fb001fa4808a08000b3141ee8801a0adc24003a080bd0d0039c08006076dc4000c1ab4f40032113de8001e08303df00008c801e08024fb11e5408004,
  0x4f3a1c001208024df001818804808011a50094988014100001d30ff70801608004a9028e54800213d5a000180805567025e1080840894b9b000028802802f5f800360803f3700096c8032716de8001808019ed00ad188048085d0af0002a880486035780070052a88007e0245f4005001f14400120803a5b027e08808808194810014b880ba08000e308001cf04589542520800f5902ec5081dc0279e8018008054b3002278820e0953940036081fc330009f0805008083330002b0804c080552b018498803008039bf00f46880320a54b40004080928300033c80660c25200026080035f016ba4803a2d8ca0003008008159ac500803e0809a0f00337c8048039a0400b20801cc90013b08002080841300089c800c07078c0046026ec802900bc7c8030008db980234080151118536080120800557013664801c0801e8f00cb64800e0800e573846f8805a13e86c00580815a99000834800c,
  0x81429f0001d8803a041634010e165d9801fe18069c0008080011b01d6b480300804efb00b86c8042220fe80010145de800266a3edc000404c254010a40f72000180800371017690801e1b0fac00160625680038080009508000a745f8090040080027700d3f8801a1fcafc01b608caf800a23b536c025612b868005033f548000c08001c10466908004b47188002c08f490f000010804608068d1000b1c802a03ce10004a0806e750035548054049754003c451c9c004c045354000608000f106475880ae0cdfbc0072080102b57fe28800c03c960002608ca97300001c80360873c0f00006880107d8a88003866d3b8006c08005e70764c0806a0808dc500a8cc805402d05400c008388690006e480e0267b1400820ba000007a08004eb009434854437f14c01402e879c009a0801f8500a3508012,
  0x8086c3008b2880880a76280018491ef8006602259c002008064db00028c827607f7000076080373f0008ac8048086ff49000114800c080b173001524801e08200830001b08012d29edc001208000e90503e8802a08094970063cc817408048e501f7048428081539b00040c805a08008ad001a48804247249c00ba08008214e53908030088a2db000130800c33beb80022080015d07c5cc80540876337000024801816698c007e08003cb35fe2080d408000c10a83b8815606b9b40028b10ccc0008080007102b21480160800f4700dec0801208012bf0195b480500fe45c000a13cab800181ae7b80008142228002e0800d8d0027e48068071e54006a0800c8908ee48801e08008db5c9f1c80680c10e6900000480b2426eb8003c0812400450080055d00b76080180894300038080069d9bc600808a08083e900076480300809793004d6c804008006d301d88c800808b30c002a,
  0x800199127f2880d62b04040050080403100160483300800c410042a480cc5a10940004787a7c00b4c80bec0072053f40005608013f902a6dc8162080c06d0069b080660201140028425db400307929cc005a0805dfd000c60803010000b507a1c0800c45e89800263818b4003a0807861000cd8803c7268d00042097be1f00000c80d24d6b08009208003d7007ae4805e0802ccb0026b8800e08005a73951a480100804c210003b4801a08002932667b880120805b79000e1480b40c44bc001608020e70021c080120541a401c2035748000e168c8c0094080006708003fd06de8500aa08004c15eb50080d60800191033f9c806c0800a7f077094801a041c38016e1e7eac027098727400160800cf11960e080c822ac90002a463aa40006545ed000900803f91013fd08064080078b3ff1c8806e913bf4006038440c00460217e00014,
  0x8f28570000108024080223900152880820800e212f8e6c803c0800c3102ac6c802c0806859021d9c802281a1100060757a70003e083f01300010480520800d3f004050801a0803ed70494fc8016080006d031830803c5943180026089a040034080028702f1848032282f800352b4b3c400183010d4001a0806c05000578802808010e7085f9880440801d630ffee0809c0f61d8004c4e5bb0021e4f6dcc01aa01e7c000340801af300dcc8800202200c006a78ba00002a080061170b3cc80660801f7b0034e0808c08013df000ec8803c01a75000342f2c9800264294dc00640800b7b01a99481860ff948005603529c00101d3f4c00f6126ab00020091a90006408009f50156488038348088007e0801c8b00469c8024080e2ab0001cc804e92c5b8001602b9bc00200801b37043d2c801617b0200080020ce000e4,
  0x802669001a84805a0a7ce090000088042a1ed7400b208009258aeeb0804208009850019a480c80800fa101e0bc80ba08073ab001e68801c0814f15000150814c080002b08001af364ec9025205fca4045008044bf03de2c8028080d0e700093c80120800511610620802608058df00a6648016032f28000e081210f0002ec80060804f910032008082080ca25000bf4808a0801b41082788800c0800089154f508014053d680094db8280000c080044305eb78804e0802e790267fc806e0800dcd182990811408003a1007c58802e08009a300dd04804edd3eb0001808008059c58e08014080030101c898802e46638c0002080058164b42880a01f3a88005003072801b00c5938001c0578a0000c08ed580008080bb2d0007588072080010d080021d013695037007934402c0080267b017fcc800a080044501ce60802408529a500004880240801a2100951080ae08007cf00291c80385eaf9c002808021f50007bc800808087b300122c805a,
  0x8000712ded3c804a5f69c000a2069824000a2f9b3800180800095080017f02a589000208005bf004d44802802d3fc00300809ce300126c802408147e30001d4802408005e710c05c802c01a00c003628be30002808019cf04d5e080fc033888002a080060d00b4fc80b408005b31630d48048080164f0052d4802cbe9724024a051e100042080760f00911480de08000c5033a508078080068552140080a20801da700249c80083fff7c006615d2a0003a0800065080010d085c2d04560800eb902b440808a08009590056f4802c0800449029bac806a080214f00078080208dfd40003008002a508005b3010ea100300b7380004619ec0c000212d31000367c72f4003058922c00060801c8d0015988046095cf9b00000c8056081b4f700026080400800bcb08b260806e054dc4004690406800380807685001498806c23e690009c080109d002348806081db380012080096b24289c8024,
  0x2ad61c009a3c1cb000201286f00022755f7c00a20800acf48b688803c0800419023cd0800c0801b250286988048080080f00229880960808b930004448056114130004008002ef0070b08006a45a4c000c083e971000054803c080026b0935dc8030080031300c51c81a6080260b0029a880a60805cf9001674815e771700004008265d5000180803241f2f4004e10000671182808016080cc6100039c81160f854804a8024f48001a0800295047b9c802847b08c00180dde44004208000670ac320802a08075a70093e480021f0948001e02176c000c061d24004c080147507b714800e0800373008e40802e08000539ae0fc8036080064d0800773004369001a0809e870001cc815408005ab04608c804450fffc0402121c7001da971f5c002e083405700030080aaac316c000a0800e270055088042080514700ecf48032062a700028082746f0005a080303ca2000096,
  0x8218990001f8801e0800bb718864c803201d8e8007e080148d037b1c802408016b5002cb480220802d9d027c60803810000110800097a346b1003c5fa4e80004085b30000e02329c001606fd08039c080356f05c310837e0f816c0008876bbc007c222dbc0038080b5d500afdc801e08000ad4ee6c08034080013308001390bb27900145cc590000c0295d8001c084535f0000608026038a2c005e08068ef006ac880260808db5010b4c800a177678005c026e40000608000a303a96c801608079ab000ee8802046cdd800220800c0b002f4c801473e4cc01ba08030710835688014080040f1e71c0800c081603d000838802a16bf640082080001361827081b808007cf387fa081c80800683008110800c08010a30da2b8812c08007c3003da0819208bd4c100001c8004226a1c00780614dc002a245e5000a8080006b03d9208006238e3c000608007ed1423c8802a08076db0011c48038,
  0x8014b10052e0806cae1cf80036176d5400140833b4006414ad8c00f808008510c202c84b6118270003c080739300a768802e0a08caf00000c80180d67ac0032a3a1f8003c080023900b5308036082d41b0003bc800a08001af08003f5011bb1003c08001a3014b98802a08065fb001254802408015c10fa10480a2080ff710051a88002081244500013c800a158d00004208004eb9c4e9c80120800989576168803c09a7a0000c08003b9007008807a080c21100307480480b02e40012080013d194ae080580800779103bf08054560aa8004e080cf37000114805008000a308001910667dd002e08001cf055b3081e20800265009b8c814217cef8016808022310009488120080975b0009d88012087ffc700002483e409fa4fd00000c802408044a50032dc80020800d1304bca0800a08000fb01260c8002a66b880042106e2c00c6080462500e318801e29cd94004804d0440004080079f08b884800e04c7c80040,
  0x8003970133dc80101941b40062080413b003a308018023c0000162c62d400260e7ff8002e08039dd03012c800269eb7800a20bd8a4004c2e31c4002408002c5013b54815265d26000609d226000600801ead0008e0806008005d5007c60823408059170099c880d808029e90ae448805a0805ced0251fc803a080003d08000a72844610018080824300b97080300811d4d00087080360800c610862ec805a08057470098708036071bd4000208001fd254540804008001a307fa4081020800f310325ec82e40802f6f001354800c080eaad0018a4807c1be064001a08002f90da6908010080134f06621080de0805f7b0107c480140810d89003d34800c4e4bdc006a2aabc0000e03b66c00ae0800d790014688046080477d0003b48018080560b00d3d4804408007c304633480161202b8008008001eb023cf88316080a60d0003fc80080813e1f00294480180808d3700943c80240238b4000608001bb00af48801c,
  0x32fa6800300800071089f08803c06d6f00072095a44003a58e8b800503beb580076080025f00b1e4802004e85c002412b7d4002a1a69900070080f107002610806c6f718803b09459c8043609d80c000808038e30337ac801608750c7000030802408d708002a0802ed3007a1c801e0808413002aa8804403b7b0001637cfbc003e034c5800160849e400322ba668005e02c214005408006fb002004804e0c63180030080103f003af880140976c5d000010801e08006fd018a64800c0800cbb3c04c4801e50b400005208298d500009c805004b77c002e14bda0001e08001f70129fc810401bca402ca0eee8804c22ffbac0028ab44c4001e68ff88001408075eb0032f0805209a62c00660819883000360801804f9b00060b9409000060ca8b4002a0802e5b000ed0803e,
  0x800fb5002b90805e08038410005f4800e065348001e081d08100190c801e081eac90008e0806a6bd594006608003ada07940800202720c003a08002690800617009fd90014a8f02000640207d8000c0f2dc000fc4cfae8019a0800b89017434824a262c80009808009f57ab5b0804c0812d55000798800c45e16000360e20d4002402b6740032080085f008458801e080240b00206c80520801b650ea7c8801a0829ac1000254803671b738006c2055d001bc09867800960c841401b408000950691a480840801aff00a5248032071c38003a1289dc000808eeac90000448024080c1810001ac801ca7a00c003e6645e80022080015b068b44805403c6b401b028b0fc03440210ac003a0801d2103f45081da080105106efc480840800af124f87c807e0f5a78001e080283f00db9c80260802b3d03a450801e38293400180bdcbe9000004801e,
  0x801c19000db083f22dd94c02c40872e7d00002c804266df6000401b642000082598b000303d673000166b0f9400481e6d440020080018502d0c480b2080095f1efcf08012080184d002f1c804e0434d0005c080067f18198880761d2f440018070bb4001e0be2000020141340002e08005fb0ac56c800208016e100ce20802e0809f7300bc94801808005090c396c8084080ae59003e7c801a18f3080016081df1d00195c801e08042e3032a9080062e4f940050192dcc000c0802881000ab48166084038700006080663ed29400ae08071c300c6a882226127a403ce0800e7d0109d8803c077620005431c6d8003c08002b30f1000800a0800bb9106a4c800c0d58f4003208018d9013150801808006a30023c0800a07404c007404153c004e0850ebb000128802208077cf015a5c814a0814afb000330804202a90c00b656ffe00018,
  0x1b4734001408000e503a3f48070080030500cda4800c3a071c000e03215800486faec8002808787150000788014080027700cee0802808001010b33d0804aab5e4c007e0803929001b80809608aa9c500008c800a0899400078080004f03cc30807a0800b2d036a0484f8063cac016e190ff000348b99980012080188f012c3c8014080228700f8fc8030080059300296c8028034254005c08001675f125c8052055170001e080083394458c800c0800e4b0016148108063864008c0272d4001002f244001e080130700d8d88018080022300e7a880722ac4bc002a0803d210312f0802c0aeea8000a08050ed0006e4802c080047f0c1fcc800a0fe838004e0e41740044adb97c0072080103f00b8f0800a05550c003c08014a1001e0c8096085df790001088048080be210045488018b59818002a2275a400260800371b592e88054080314b0010108070,
  0x25928006a0802a730220a48006240378000603e90400c808042b50072c480160800655714ba0803e0618d4004c19fd3400144b3ee400727b2fc000a008033cb004c8081160bf95403fa0d07a003c00634200018070590001808000bf080013d01f381005cd86328004808008151d0828803401f53000140802e57001468803603c23c001e08003cb02930080600abdc0003a0994e8d00000c801e080b6b1000ab080086123800072080183b01eb8c8012089db8000a1a9c7c000c08092ab00246c803680e320003281fbd400180804c070255a4804e08003fd0b29d08072080015d080078b00b9750004080024b0470ac8056082e735000248809a45672c04280ead3c02fe9433c8011c08006831128e08010080050961dac0800c0800359028938800808005570337d8804c0800089020e8080500818b570000e080d20291ac002208003ad051ca8802a,
  0x8039af01272880ae0800e2134d044812c03049c006a074d6000663aeb4c000c096624001e0800409041c40808008016130059c083720801f39065e9c800a08c658000615f234001408004190378d480fa076020001801c650001a166f34005e0801afb030900803c067938003008013810014b88014081c80500020080101115a0007834c230000204ae3400120200d8006a08004cf005e5c80243b3ae4004ea07a90007a08065e30193848106080246b0a3770807408211c10000e8811480b90000e4080260f005cd88286080526d00fd4482300e86e400b809be14007eab2b200048081565b000a50803c08279cb0000788014307af00084080f8050016b8801e080036d057794801c08008cb02cb8c8050063d1c005e299aa800240800af304ab50804e080008b09734480c05949e4002a048720007e08387b500042c800e,
  0x38db00002808035c3008f7080f0062250021008001fd0305108006095b54f00002480b408000c101358480960800a8b008c70803c034ba8005408ebd8d00003080240800269026508802c083f8290000708006137974003024aa84002408003133bbcfc802a0676880156088a50f000044800609a8c330000108028454a40003c0527e8013a7f8f0400d0054c5400803e0a8c014420feb40042683d5802500807b5f0072d881b00807fcd005598803c738d500024080cf6d000ee88020080011b0d41e880181c6048007e080028d4095d4801e41794000ee02d69c00b0080402b0055e480041c9f8c00482d1a0400661a69a0006c0800de7023898811a484c8c002608055f3000cf881c2080083300887c80580d608c0002112b500030080667d0019108006080384b00534480e20800a576fafe08036a13904011c0803509052cfc802a,
  0x80089f05f6f482c009221c023a03e110004002adb0007e0802e7f03312c801e0805083000a08804a08001df037c548048066404001c1734e4004a21bde800487abcd800220805419000c9c801e0808851000558803c44de4000aa36b9a401d80a2bac006e06a36000de42c15400102466e4004a6d90f0001c08003fd034ff880a208000b508003d105ed7d001e21f61800bc08000c7090c40824613e13401ce0df768002e08001a5097af48008028ebc0082080021d070ab8801e03e9ac00600802e9302172c80420800e5d0420188030080043f06df0880320c875250000048082080bc23001260800c08000ad0318a8801e08016a900189c800e02f8d0001c080083f00a8a8800c196320010e08001d3063654801203d3e0007e277fec021e0805615001478801c08244450010b0801e08063eb0164dc803821c13c003607b8f801ec,
  0x8039b300070880208cf45800100803c43020e98800c055b900012086b9e90001bc80180809b8d00078c803c1d7c540008082f0e70000dc80c63f27980106080085d00adac811057ef1403ee08000670800191103e010006100003b7412dc800e0a0ef8002211bbcc007406b44c00180800883021ff4804e08005ad23ef60811208047bf014a6c8210029c9400302ae964002a0802a89000768801223913c002604db7800240801cb514b5d0804207356400946b582400420801b41055200800e63823c00161dad08002603c22c00180cbd9400a808016e1001414809608004fd01c3408156080050b00bee4808e01b9a8001a039454001c046e84000210f0b8006c080399b001f3080040808491000b28803c3170d000bc0d8608001c0a098000720881f4003c08014990020f4801208000890a6e0080867a576c0088,
  0x800047080006116650100060800c950094d4800e08017f30cbbe880a801a728008231986c003e08006850192688126c073fc015008003290723dc80240987c4006c051454007e09070000300b4d60003001aa4000180800acf00689080762130e4000c080016f5e63bc80080bd158d0000048102080467901d6c880520809947000b348116266e4801c6080123100408c800614523000120e29440018080086914826c80e4124b0c001808005bf005664808c0801a210050e48022080ab1900022880d4021ac002b622a19c01221e14b000240809e81002698804608006410a3e6c805c0869c6b00002c802479116400acc8247c00300820bf10002ac803208006fd00b7a0803c080038b080067f004019003c08016a9012b50806030fad000a83c1a6000120810339000e2480900800d4f14e4e48154080017b01e54c804208005959c0db08020083f1d900007081564301b4002e,
  0x8c9fc000c0575840060d1d454000c0940e9f00001c80100800cf7004eb4800c08003a104743c80140800f0b0011bc8016080b7cb001458800c0801b250072f080060800581792da48048088a64002a080a8370084c0806808000bf08001cf01cc7142eed52bb4000608001a50c7618801c0526b0001e08000e908eeb480c608009ad02b54880ea080154302be24801201da30006206a1e400040801d3900483c805a0499b000780850081000060803004a1c000480800c896928b0805604b604002830ee2c00303a43340006022818004e0800fe9001a3480301449fc005c057cbc00be02a49801fe0800223006d8c801a071338009c0800727003530801201aa5c002e714cf0002c0815ad90033e88046080143319bef480c60802ce9000b40823a3b70cc0012080176300d5d880562c2e7c004c030c3c0014080119b001edc800c03bad40052,
  0x94b34f00002481e8080f2ff000374803a369408000c08000ad080011b0370e1001208010b10212dc8032b60738008a0801db7000a7c8024080006708000c503c43d004c8c123400140800223027434802a0804c33000388800c08004e108f3b0801e0800dd300181c8006903d780004080051b002f4080900802af100132080b0045bc0006a416acc0032080263b0007a880300803c0d00059880242803a0005e080bd590008c480184acb8c006e081aa71000c28826a0c6494010e152bd8011a080206500496c803008012530d9ae480228a3e70004208000e5080017b035a85000e17b270000a0b0c9400723fbbf80096080204d00ed3c803c0801f0f0060b4801a14d860007c08727d90000a880960800e17509b2c81140800da3005c4c81080930cc00022dbe0000a0038f40003e0ff2fc00420cd840003c0800c9500f32880465aadc400ae08029e3002520837a08129af0004548294,
  0xa38924000e7293f800284120980012080153d0a170c80200808e910003bc800cc69494000abaf8e80018796ab800740857c1100007080585f0040003204bc0400105ea904001a050eb801025ba4c400060801a7b00152880c40800823274f508012735114000604c140002408010a504b2e880441d8450001c7125780158b24df8011208002f9006024809213cc40054c56cc7800c009e7880028737688007808005c903c7688074080151f01300080062a276400c40aa6f4004803dc14002a08056d50002e8801808007cd142c088002190dfc0016080e6950004f8801e0801d9917265c8030180000b626b8c80440209240010080021d00e58c80320800049057c808040133500005c080187d03c5c881481061b801a41a6cd0007810000c1bd9d80816e6ae2dc00aa01fab001ea,
  0x10ad64001c080aa83002d3c80200293fc001603f0a8002c087d400106083b97700029480360800cf702290880d8053d1800189fc408008008014d500837880d20800f6b01cb448030080005357650c807608000c1023058803c0800199188e808096080353300054c8056081838015010000171652d880340c20a0006623b68c00ec08c6cc00485b1cfc008808044230009b480480801d8700297c80c20802afb00071881440800e5917dbc0828c1eb388000c48399001d408009f502a91880680800a93003b088088080041b5fce6880149462e00052082001d000084805c677e7c0118080205f022a0480080800b8d0052b4801008009eb02e0d4801439be4c002837257c0078080279500fffc800208016db0030e8809a09acbc003803677c002adce2c001240800bcb005388810a0800dd500413c8264080243d05d66483be080169f135060800e0373040040,
  0xa75000060cd2dc000242758a801980800167064e98803402d5a0002a02757c00380821f190000a480181df89c00160800f07000fc08012084a26100006c807eda86e00006080a0f3000f84809c0801b4f0015cc808c08001f72358d4803c0283fc002850f94c00680814d7900347c8022083e83100031883a46c79600090080a10b005a8080300815d2b0002208070080089f1142408036080073700e2bc8042143fd00042023064000e08bdb00042084d98f0001048054667c640010080ac39004e0c801808003b90f22d4803802ff440054033f9401360de87001820807a0f00170c80ae0382f0008808072a3007bc08008077db000166f63b4001203c720003605c37c00742796d400b4080c88100647c81ea08003c72111708338080e8010043a08034080109307fea8803808484c10002a8803008047230006f8800c08006530046f0802a,
  0x26d588000e08028750022e4804c270cb4000635950800080803299000bf8802e08006790036e480124e79c800980f735804002c4a08011035fe5800cc0fbdd0007c11ec68009c08000255e19a0809e0811b8100367c8094046cbc008c02f1d4000442861c000e088a131000100806005d4c000720807a7d0136fc802a0794c800480de21800460802fab0196bc800653e5600068138cd0000a0840fc001241cf580026080605300848c8040080045d005afc801401ec5c00c60811f6f0021e880ac24930000780b1510009c08000c5055458818c05e5c0006c1010b8014628649c01e40811a1f0002ac80320817b87000fd080660800cb90011848046080867d0025c88018daf7480038080006707b8c8814a13471c015caefb0c004e086fea1000190802217d4a4003c0800a6119c3bc804a,
  0x8005950bfc2c804e375aa80076079d4c0008085deef00002c808e08075e5010d10802c02a7e8003609b9b400060851e45000040800607ee140004390edc004a059ff800cc0804d6b03aa00804206e1940018206e7c004299962800c40705c001f408090530007e8852c080b569002700814c0a34a8000a0800f4f202f74801e08007c9099318801408004c10a68108076080bef900093c8086081154f0018e8800608007eda3738c8010080142f045bf4801e0253b00008031480004c080006503e3b8801e1af394001408017e90084c4803c8ba89c0060086489700002c802e08003770669908018b35bc000e00802c6903fd00801608a537700003c80c001c9ec010a08008210043c08052bf44740026080021d008990802e090c95b0000548006080158f0095888032a9d0bc006602f458000c081f16f000fe081000802e0d00e6a0808c1441280040,
  0x8004bda815608008080038b01fc108028418800005a60a68c002c0814413000b2481d402fe54008e08011c3023010820013f39001d408ae57b000088829e83c544005006ea1c0024080157f00326c801e08372110000888028080dbf700088880d208038710014ac8002080520900b090802a03c39400420821229000c288028021d38002408006550048c08006080004922617c801eac00f8002008008590026a8801008000c708001c903c469003e0816ebf002b0c806c07f4bc004608003470d5c1880a408000b308001eb04c391000a08060d900720c803c93a10400208bdd5c009a0806cf500e13080540806f6501fbd880303779b8002c0800be92724108088025f800086080092515606484ae08018370e41c8832aca2d2c007e02a8e8007e0801a6900153c8038080010f01ad748016ae537000080ed62000120e666c000c0800223147f44806402bb9c000c080715d0005948020,
  0x1354e4000c1b3794001e0800025140cf880049427e0005005684000600a55000054080616f000cc88022053274000c08136ab001a7c801201e7c800a40811e1b0022d0811801e420025808002871ac1f0806c08002bd1511e8800808082cf0007888088080b8550033d8801850419800240803acd00b640808a03ab54002adcc068006e322f4c001e25d0c0000a08008ad038d54806810d5e4000a080658f01ff3880e60802209008a648024080033d0061ac806c06787400f608027af000790801e080e80700018484480800dfd0028d48014087394001008002e3019e9c8050080035f00b0a4806608009852cda7080a208334400f02c6a4c00906ef58400280800f5b018edc800c08004a90bfa54800c02b1ac010e080b5ff0008108048029700006e08051f7003eec803a078450002a080028701026c804203a72800360f83ac0006,
  0xade7e8005634a0fc006a0802e5700061880540954373000030804408c22cf000058800a0800a6302133c802a08008f50a3680801408008ef01e1d8800a057414004402b2ec00600257e4015603b4700018640a60001c08479890000a8801e1000175102b34800c08005d5181134810806dfd4008c0800c7702192c801e040030005a04167400cc0800e75007ad4819c1e7ee4011c08003b902f1a48006080031d1c7728806a08470bf00003c8014080655f00484480b4080030101c78c802208008294ac1c0804edb1614009e08524050000c88040084df5f00004880b408008dd3729008134080215b02c188821a0801979000bf4803c5b0dc4007a0804f750003c8802a080057704d354801008082c70096b480800ea4f40022080a3c70008408008080015b00feb08028374e200030080009d08005cb028f81007a0cf1fc00ae080475d000ef0807c080d50b0004c882d219ec040064080156b00fd5c8008,
  0x8000fb01b24080500effe000880801367002fd08048080184d0c1c8080ec080bd3500393881ae080422902c0f4804808124790004ec800e083b099000620803c08015110356c8807c0800053061590802c0802543006aa8804602085c0026080009d085700801c0801741111498806e0fb52400a00803aa50120b482120807a650009288388d61b08002a080016f080018500e70d0062d893e000160aec84003204381000122b20d400420804db1001288803609b86c003a0800eed006888804a04fb04002e080098f1cf9f8806e08022850c18a4801e080170903f5c0805e43455c00361f7238000e0800679144d64802e0810d81000de0800608329c50000cc807294f230003c0de888014c0a6220001e080378d00071c80182e3a3c0054a83df401ea080005908d9a882280800295012c7882ba0803f3d05d07c809ac03840001a08007450314bc80100801d23011e7480e6ade4200004,
  0x1d19780056277ae400ae3d0f1000a25322c4001c05052c02d0080015d0130bc80d8027a5c0356190ef8003a086f30d00012c803c854454006208053ff0215a8800432bc8000e401f42800080859c750001a8802a08014b1011d6480360803a1f01c8c8807ea98184000408f40cf0000548042a055a000620800e5713f1cc802e8a3e40000e0fabc4001e080021d326368800c080035b0050f0800a082579b00012c809008f7e40006080022301d010803208016cf11ff6c805807ed2c005008005ad6957d4808e0800b3f02f1c0802608031030a28bc8016283ea800500696b8003c080dded004d30806c322e98002802b998001a08004a300fa4c803a080276d0a7d60803e0983ec0298038d0c001e08009a30d4bf8801e0807b4f01320c82a808083ff00c3bc801819231c00820e1d380020080e76b00153880c4080002f2852d08018,
  0x57380015008c4a7b000020808224015c025a6fb64800480800dc706c35881e00c3c380088161cb8000c080024108004250096f100b4083ce8001e080370105b914802a025db8006c0800bfb011760800e86e4240004536cac000233e4880064175c50000e0800761002df480b804aacc00423f8820001a08005039c00a48022080009d20f448802408000ad08000c1739ce1008c0746a80012080083316a44c8070a641cc018e0817cad000128808203990c009c085ed0b000114827008112f9002b74809203a0b800d00eafa80014095d07300002080060801639000d94808e08000e3080021d0bba59002611a0f4002a08008230124a8809608024cb00260c81fe0801a3f04b050803027aa30003408003b300dbd88054080017b00f1808012208ecc0008078dfc00300c74589000004800a231378005aa8fb7c002009761a7000014800408000490725f48012,
  0x5f884005808008e186be5480140433c4004861bb740004080341300942c800e080148d03c44880423e44cc00540819481001334806002d25c008865be54006c8f3a3c0042c610e000444414180030080010d01bb9880a20800e2f08fa7c800a378420002408003c700af3880ae085df05000084801a0802605001c28808808003fd010098802c08058ab0162208106080134f0cb73c810407fb3400460800dbd1b3f0084e20800199065a2c80a8039214002e080037708004a3007f51001206bdfc000208016c3005bd880580800ec3005868805c05c000005e083276b000054802a18399000ae24d22400080801e2b004c3c8052080025108002e701242100440811317001ad8800a08003ad003f24806608395d10005b8803c0800c7302b500801a0803d6f0448f4802808023b1002184815208d9ba9000068807c080002f080003507f1a100e608092bf0018448028080217d0017f480504c74a4000a085f85100003080c8,
  0x8004d5023aa080c0082ac6b0000e08156081727500077c827610a698000a080028d080033502dedd006c5365bc009e0834fa90000a08034080476f0086b880124f680c004e20f6280006085dc9d0000e4801223dfd80014080006b08572080a80a1b3001c2085066500008c803c0827be7000e9c80700800ad90fddc4800238a050003c06e3d8001e1435940064080023b0473948006080a2070008e8800c0855ef7000030805a5e50cc00063d7af000188b2de0000808006c502c1508036041ee4005e02c028007e088eb91000054807e19b630008408065fb020a48803c179a9000020800bdd0993bc803a08014e7002028803e1148b4001cdaae4c00306ad93400c608013af332f5880e60817d2900011c80fc081adf50001f48322033d5000f208013870160f481ea0801aad0d3998803c08000bf080010d05832100560801faf0150a48022143010001275d7ac0044,
  0x28092c0042154b00001208088ed00645c809e45b1e0000a08000a708b704812034d01c000602d54000500806b0500a2e080820e63f400720800b5100a278803808045ef0025b8800608005db6bcd9480dc6e2c74004e0820e330000a880060384cc000613e57000bcd3f508003440a0100048080760f00a62080380a0a90004808be58f0000a0802808003e522f470800c08007f701cd5880060803b7b00d404803c75801c004a07682000a0080cfef0020a0802a0800239009684804e08011450f2130808a08322f7000294801e0800bdd00c4e0804808001391ceb10809c080063d014148815601acac01880804b310097dc803403f86400b40801a2d00f4bc80240864fc005a08141070000f081b008196f3000210808a08001bb01988480140800b8900152c80180e04bc000a08421cf000090800e080008b6277f4800c26f23c013ebb388000661d432c014a,
  0x8247910006a880608d2bc800ba09c5ac00bc80908c01480430440048081946900018c8032abf50801480804a870007088032080375d076c64801e080018d046f78803a036ffc001e0800d13001698804a0806cf500034c80f624dfa8000608094a50009ac803056261c001604b0c000d80801c4f01cc50801e0803f0d0007bc813ad045600082080293f005ae48026083506f0001f0803019b7700166080022d44c6c483ce36f38800be0806d0f001f1480242de7e4003e041078001e5353f4001c0800ddb01620c803c1d963400cc085e0c00440806d7f00206c800a027c18000c0809c490003308048073a4000bc0801cf31aaf0880244cfc0000180801d7b1348f0803a0800f7f001644801e041be00062a151a4019e082e28b000b60807e0800a57ab1c9480660800b93009e488070093587700001880920bd867100000483ba08016d9001de0802e,
  0xb8b5840024080834100a5bc802208003a94a7d988038085c13b000088802248021c0060080836f003384800e0811d4f003758801c5363d00050080022d00c670810e0869e2700008c81441fcfc4047a1c26b800040800b110f13508054083a187000108802a5537dc005a05cd000018caa190004a03a76c002a3dd67800220ec7e400120481800092046e7c000c08005c904d0e48022080111506a200803c0800a9f003588802663af3c002e08000e9024de0806e0867faf00002c8016080044f05e6c88054938850001e080003b080006506afd500140804483000f1c8054080565d00043480960a9d397000008800c688120000408005e78884688030082ff6b0002e88078b90da800142ef2e000460804a390008f4805a4d1f60002408004eb7712e8804805f7a8008a080351d00d1648050080153d009644814a08037c900070082d40800b23007278805a08000f1189bdc801e,
  0xafdb98006e08086f5001a8480160800185076a70805a025bfc0036080276b0107d0802c342158003c08004691284e080c00800119080013d092361005e0800e2f0019a482e40ff994006a08020330342d8802c02a9d0002208002e74c8bac800205b1f8002202766c0024080077300227480e608b032d00005081cc081e50b0007f8821ea5b41c002e08015290434a080180802f0b05511080742b36280078080015b458908800c08000d308001a302e4010054080bf0b000178800a04ff140006086cb8003e2e4234000a729af800020802ba5002cfc80900be19430000048004080b867007d4c801239a3c800f0080493701ebb88048080195b029d48812208542e70001dc801c1070340036080028d13d400803c08014d5007758802c031610007859dd40007e080308500634480648731a4006801b4b400468ce7a000380802395009c50803631addc000a080013908002e3023d910176,
  0x80be5d005298810208066e3003aec85be08069830024788080084c3910001b88004080341903a3808054086a98d000108802c0800095021580803c0803db500cf38806c0829cab0005508030082603b0005908060100008b13e1308012965a34007008013af0174fc80080802da90020ec8012143278002860574800c80800e1d0021988030196e88002208a9adb00006c80060d16580018030348002608021c10051a480189b806c001002b5fc000c08009ef040fbc80740800edb00733480100881b510000248044035164003c080684b001f4c825e080020b06fa60838807671002d20808891007bbc802e08021f1000c3080180800565039ba08024925d880012085d6c50001d48020080ba070002bc801e175598000c248aa000300803dab056e00805e080031d08003fd004f2d005608002a55aa4d8805260189c0066080729b007ae8802644b0cc0028057f540056ace76000460801e01033564801e,
  0x800ce5001ca08060080041b1c1ba08306080ba0d0007fc80a8260f7400a0081b0b900171c803008480d90000b4800804af54000648a958009406c7e000b4066b58008080f8180004077f70003c4d9178001e05b7dc00440800ed10039a480840806c6700d1cc80063cf46000401a83e0024c0817e330003188314022e20006c080fd0d002ed8800408059f5000900800208001c1103d24807c16db8c002c080142f0016c4804c082740d0007d481fac620e0004e0800b992952dc8010253074008c07064c000a08117370024a8802008125a10002f8801c08003cb03b1c0800c0800f5b0052088020032128000a08002e701bf3c8014083cbcf00041c80161e060000b408002bd06d36880920803cb5000ba4804808000c108bc34800a08015c5186510811608005ab0f9f4c8022080005308000a305f221001205b07400845c6e7400184e1dac004a044b900034,
  0x800f9500196481c21fc66000c00800377080047f0117210070080001308000bf1598410072080074b00a134803c105f8400a2080872f00df2080a4256c18003004faf800b28b4a840170045374008208002f92bcc5080380800cb90bec40807820ffb0006c05db78000a0801b25001ac480080809faf00094c8022080004308002c5172591006077907000fe08359110002fc80284186440014b43514009c0801efd001414803a0800985713d30810818b5e000480800653c57990845c01d178004ecf1254000208008cb95b9d880182c4f28003c08016690223708030412e50000601c86400520804423014a00804408010690a8508802e081b2f300014480540802e93041c64801a0800137010dc080180a2d10014e0800071080010f18882d015608020ef02efc8802c085355b0000b080b8aa7f0000145393a8002472c890000c52edd80030080a577000338808e0803941005eec800e,
  0x7355001c208000ad080018d06a78500a8021224005e08069c101452080201962a000a008001f3080025900a62100540366a8001a0b7d2400dc05925c009038553c00a453f98c007008043b503bf1c8068146f44004608003f1005538802411ef20008008022bd001f60802808040bd0057f0800205d3dc00460726c0011c08008830026a881f008010c900625880d80800dc701c458800c080bed9004aa0806e01e6d400c00800b11036b74806415dc1401d0080cd25000e8c802a0ac3280066080035f6a21cc806a08001fd09f8b8814008000ef03579880341be7c00014081bff700084880280800829017b388008080138b0070888022020d6c002a097aa0006c080d94f0010088024dd9b80000c0800059080017b3ceda900320802db30097f480820805219011d0080aa081d0f3001c84800c0381f40084080015d00da4480400aeef400d201e46800ba4a4e640128,
  0x8000c70151ec802404958400620453e00040038e20003008000e308002a10db241004acb02f4001c08280ab000594803c080010f0814ec8008080138100292c805a0804a39001b0880280800a610035e8800c08460fd0003f080440806dcd001e288064080006b196e008054a76da80074080618b0005508018080010f8a224080f408010870012a8802408075a100111080bc08004c10ef488800a09ead1d00000c801e9b2ae8002a0800871008ab4809c02781c00146b326c02aca31504008208000b5082638804401bd30013c08023590d954880540827d4f0005d0800c080640300bf88805608008bd0028b4800c08018c10055cc807608000d3027498805a080088305a38480200a96cc00d00800db70129e48008080083f00c0ac809c0800239354df4802e0800445014910802c08129e300072880c4080035b00a230805008003ad0049708018da37a0009c08005f3aca78881241764600116080074b006dc4807648bb08014c,
  0x5b4e9000d008002237f131082ae135c44001e1c7a680016080092501a7fc800c0210b4004203a470000e0debe4000cb17e6400220805c0f0009788020080017bc52088800404acd000140813ba90005d8800a080024b02a21c80c23cf0b000fc12644802b60800649008a54801a0835c1100020880041d5230006e08ace2b0000a480220814491000db0802402e1e8002c0623f000461f4934005608002a56d6568804208152650001cc80580865e5b0000248032081f1a70002e0807208003cb0fbd648010080dd9b006b4c802a37b10800260247540034085a62500003c808a50184000380bdeb001da0803cf1003394816c0887c5b00008480a8080154103942c803c02e374000802ddcc002e08003fd3dd49080060808927000474803c02711400a40801b2300d6e480e408080c900dc9c83d608013d507ed50806c5a10380038330118002e,
  0x801655007170805423a2b80024082df130001e080a4056458008a080637d0113fc80520812f05002a60800808005951269b08042086337d00025c800a0800f17059e38803c0800745063780807a2c895400280801e8f0da82c80542d2a240092063a100096081246900010480120807a150072e0822808009359ba410844a080244d05e99c811417dc7c000a040e00001e0800dd3009b1c801e82ff08000e0800e172598ac80045c9604001e080464303be68800c08000ef08001e716ab5100560809589000a3c8004100674001408001cf008bf4806002006c005a08002b301874080040a6ff800084bf1a80028161da8004208114a700450c800c0800a7f00344483c80800a850b0df48006080178d0ec960801c06e088004e036bdc0072080039701c6c8801206b25c000c46181400320800851591838804c085dccb0000f0804e0802b4f056e5c801e08086cf0011888066aa98bc00fe,
  0x3b114c001209a53800220804e790007148060428934005a080634f00168080187452f0004e40babc00063a9f380002346f0c001c080009508003370e32a50054082159f000f6c80484dad740012075f900006084c2d70000cc803c07c20c006e0805c1d00ab10800a05c51400ce08004e1003d00808830ce100258053ac001ce0cde0c034e080928d000588805008008bf003788804003ba78001216e93c0020080028d0800377009155002408098bf006b8c8016080c34f0031b0804408080ab0021f88072080467f00059c803c08025310164bc803a08000a308001e70298390002098e9ef00001c80e20c58b0003c08029c3000d08803e5246bc001e080033d006040803608263ad00082c8004083eeb10005f480240800d6907a1e4805008003a1005434821c457ed403fc0a276c010c0820d2b00039c805a01c6080006100ee4002407cd0400180812d6f0000e4802a,
  0x53d00c0006080263f0404a0801a08012d10014848078080085f98e024805408155110000bc809c09544c006408013eb000c24805003bda4004e0b6a980046625cd4012e0800515008b708024030818005e033a5c03060afc2001bc0319f8005012efc800060f1f24004208001cf764f78805e08164710002dc802008001c108001df05b39d00b208001390338288104080a98700a990804208007db09b404802208058a90002b880841f7e8000324b238c0078082d4ff00008c80640801e17072b64800c618d44001a0817acd001808804c0801733004c80801e08437ed0000848042080005308000fb088a4100860f298401f242ed1002040bee9802dc0802b33001e508022bbd28c001209facbf000018805c080df69003230803a08000bf3abce480aaab1e38006408011d745b3a0801e19520400de08008410220c8801e0800e592a9fe4803208023e30affa8818608000b32eed9c8030,
  0x18000352816d081040917f800180807993000388806a08b4ac007808003d701f73480e00555a400b25ea0d001460803551000b2480c4080147500a6d4801a0800ceb1132a8801254ca64005e0801ee3002e3880260801aff018ac48054179b6c005837e2c4014609cb131000008819c0829ce1000b40802a,
]

theorem S0 : RSFrame.seg 52999681000000 52999681997884 0x410400000110500114000114100000414410014410104104000000110004010004104004505105001145511141401545154514144105555155551545504441110551540555454155550045504455114554505550555104141504115515155411545555555155145144555555114155145555455515544555555555115155544555455515555555514555155155555115055115545144555555114515554155455555555554555154154555555545555555451555550455115555555545555555555555555555555555155555555155555545515555555555555555555155555555555155555555545555555555555555555555555555555555555555555555555555555555155555554555555555555555515555554555555555554555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999680991808 0x0 D0 8054 = true := by decide +kernel

theorem F : RSFrame.finOK 52999681000000 52999682000000 52999681997884 0x410400000110500114000114100000414410014410104104000000110004010004104004505105001145511141401545154514144105555155551545504441110551540555454155550045504455114554505550555104141504115515155411545555555155145144555555114155145555455515544555555555115155544555455515555555514555155155555115055115545144555555114515554155455555555554555154154555555545555555451555550455115555555545555555555555555555555555155555555155555545515555555555555555555155555555555155555555545555555555555555555555555555555555555555555555555555555555155555554555555555555555515555554555555555554555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999681 * 1000000 ≤ n → n < 52999682 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999681000000 52999680991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999681 <= b) (hhi : b < 52999682) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999681 52999682 RSData.cov b hb hlo hhi
