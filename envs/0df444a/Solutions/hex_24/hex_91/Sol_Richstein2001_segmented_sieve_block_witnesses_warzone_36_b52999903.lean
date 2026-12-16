-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999903
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:13:46.424476+00:00
-- url     : https://prove2.me/submissions/54ad521d-06e8-4872-aecc-b36d0f22bcc5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999903. Every even n in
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
  0x19e048007e05076c001e152ca0009e08161fb00295c804608001eb04c90881940801d7500adf080160807bd3000dec8014465afc001e08005ab10cb2080a8021eb000dc2a6468006c089580000e0807d1d0003dc800417822400020817d11000b1880040a3bf000900dd4900050327c70007e08b99ed0000ac80220871b39000090801e08000f1039b04802c4361fc029e08116a100498084b808a430001c02d1f8009c0800a9700dc208030080181d000cc080020466e4003008000c108001d3069d550060080100320507c80244bf2fc001c08008cb17906480b00569840016080043f014eb080021c423c000c102bbc001c0802a130b71d48006bab91000c8436a60003408008e1025c3880500871b8004608008299ef3f4803c080ba29004bb4800808048b9016394809072de5c00529c12c0002601a14c0064505e6c15da,
  0x8078530065408036188d840024080023b01a9648252080180700bcb880a4080109100de20804008009a30229e0803808000e37da9d080360f1a8c00120808a3500032080160a302c0006060138000e044e2400160874c050000608042028d3400544a307c0030092e89d00000c80080802291002bac8012232ea0048c1095880166b5854c019a08001eb032e88816c080018d814ad080180801d7d013bc080140bf0c800240802345001c1081320800373016c24805a177e380018cf3a48002e0809bc500030c80a8153fcc003c3d29240018080003506504c802620f7880016080016108d90c80500808d370015748010080a13500162c805aac80d800061bcef400740858f310002bc802208fe50005a0800f4304cc1481e80801ff30010b4842c0712b4005e4277b800123e661c000230c53000d20807a5900057480042d38c40006,
  0x802231000ef4800232d43000120e9b04000c08052090003d4801c080368b000594800201d58800460804633002184804a0384580022080dbad00054c8014080c641002b3c800608022f7003a40800608000a30af6f48066080259d0109b8812008097d9000578805e080958f0007ec80500800e754072cc81a80800821008bd4804a080002f14d71880280801d99010cf8809207012403fc080d169006efc80040f0d7400a808008ad0e3db4802a0805f0900147080240800c0702b1b8805408000530fb820800608035770007a4802012fa34008e080098539478880246502b000ec0b1d8d5000008802429ecd0007c03628800300a1d18001e082687f0006b4805a0d84f800a80820c7d00007880720ef364000807c694014208004e101c08080300851fbf000120800c081770d0011e880500809cfd00eeb88036080134331a56c8052080016f0291a8822a3d9f24004e0374180064c2b4a00030,
  0x8000c1164c04802608008cbaf8d88804c08011a51390e08096080483d0005c4801e4910580018080686b013cf8835c080abdd0077f083c0084a23f0000708010081a6b3000090806631c89c00860b4e4800060806d4f0003348016b705a0003808c4d0014e18c0e4002a0800a8b001c8080da41bc4c00300800ae500f7e4802216e048002608143690003648012045b78000a08000593663fc801208009f70f85808078a8681000022d1d74001808000b304859c800608004250095b0803a34eb34001e08002d7402d20803e0800137bea9ec80160855e6b00031880960802f0503818481ac0807039005f3c8004ae164406840809949003edc803c1d669400061bcd2000021305ec001c0d095c00380823a7100040c802eb15058005002fa5800040813685000570801808004d5b5200080421c6f44000e080089f1214e080183e5c3000064af0540028,
  0x80136700a140804808010af19a8b0800c0800ec31705088012080062f82821c8032080003b080077303d0f1000608022bd03f2248016080013900dbd880300801b47021468803610aa6c007a1431b800040811da70014d080380cc820001808000c1034b1080ae0355dc005808005b3018bdc803c60de0c00140823f150006f480780801369056c848022080356f0071108038162ce0001204732c0006044410057c08190bb00051884660815fa10002ac8006076b60000c080018500cd988008021ae8001c25b240002c0402f8001e8b9ccc002a080098f070e38801008001af207c1880120ba4740014103ef4001e080023b080025907b051006608113dd0004c4801e0800067080008320e799007009343f500001880260714bc0028080055101361480180807f8700cb048018062a6c00741adcec005e0ad6b8006e08006fb10447c80100250d4000640c860004e35bbcc0060,
  0x800c951f91648050080036d01997c8024037c1c0034367d94003808024c50020b480069ec950004c0817f350008e880122ae994007e337b48011403435001a4209568004808011c5054f18807e0c558c001a080005308001f3074db9002408199610000a0805805fc10005489ffb800920c4a689000004855087f5ac00140aac5c0024425c44001e2921480030080109d00701880109f8478006e1833ec0006080a459008d10801e03425c004e061708004808f668001c08012fd00fbd0806008001b100a6b0806e08a19ab00004c802a080033d088360801606906c003c20499c000602ecb000600664b0012803eda000a2080460300121c802a080d96d00222880120645bc0028080440901c3bc800c08414d700006c80721f1e98001a3c9d3c01542169e4065c080708d01829c81926605e00010,
  0x800d01004e48800c080008b2105d0808035f11000b8080021d0a068080800800ddb00608080845e00480010080dae7000348800c0800611047640800c08008cb42f8b8801e080c0d90018fc804408392cb00012481c8a901a40010080149f040a7c8038b009b40034d85f4c0024238c2c014a315c0004fa10000595372748006889600001605e68c008605b4f8002e080d43300030c800c0805399002e44801408037df02d32c80b2323958004e08141c500027c80ea085aab700010880c008009e33e4a9880380c1fe800a80a9a395000008803c0802b13007e20805415df28004659850c000c0801da501346480427e18f00002080043f0055cc804208047990007d88072257c740148080059386784c834208000e30210f0829c04674800763b202c000213aca80010538f98007a08006a103fa0c801215e3b0002425bd8800120279940034,
  0x82a08b0009c0810a67639c0034073c44000208a2c0001c08018c702cbc88012080341900072c80509c5ca4000c57d5dc004808022210309a480162217f0017c08011470d2da88082080292101c17c824c080273703b8ec82120800a3949604882da0806e7b00f1148008352f640046080692900025880120800455008a2480141b6a3c007c0828cbb000084806208008e101afe0803023b780000a080402b0260dc805a251a780024080065508006fd002e51004a08007f70031648078033fbc00ea3efbd80010b9a948005c451b4000040cb11800060282e4003208059e300de08811808000670800097056bf9003c080080f0ac2608084ca2bb8010ac357ec00fc0800fa73c382c84bc08057010055c48052082e900024080010d018a388050083fb090001b880d0080157f02a0188014180000d35c5c0c082237984000c0812931000564800e5bfeb800d80801f1b0345588028,
  0x8255eb000510803018a2f0000c088687f0000a88012080637d005d54800605adf800660b2854006208001b711007880ac08005cb01f0e0800e0c1df830000048006080075702e74880c614bb6401b008180bb0001f4821a080b327004a588018567918001e0d1334001e6f7290002422cdb80090082457b0001f8803008002a11e967883ce3108a4003a0820cd700055880aa0801471040c94800a0800685663c90802009daccd00001080300804d6b000ad0802e08019ed13bccc800e08009890dbdb8801c08000b50b2020801e08485f50000b48134bd8e0c037e353ec0003408008e90089e8805408919000380800fa1001240800608008710068ec8016080059507579880560307ac000609bdebb000010801808004630cf1a08028958890009008ce7b5000030801e080fbc3000234802408019a90c41ac806805a1fc027408019330017348008080279d00142480640353c4001e08089cf002ca08090,
  0x807e550112fc802eadb818005a08c43c0014056134005a081534d0000f8800a0800e1726529c80181ac70c005a04f8f000f208000bf0503fc80be4d715001f81141e0005408085e1001ed884ee14a1040004080025725fbcc804a0a5b80000630961400b403346c001207a39800780805d650055a880580801a7b079068806206c1f400280801307001ddc800608039a1024ee88014a5b300007810af3000cc04d188002e54c4a4003608002f50fae30807208f844004edab65000540866f550000d8800604e264002a08f633500001880262146ac039c03e804032a7f985000240801ad7000d4880700800a750bb368800c08022db0047708032033404009c14a244009608000bf04b7a8800401c8c0001210e534002a4c1868001e08ab7c0014084f5a30001ac80b80311340042,
  0x807a590007b0803c080376101a4a88002080061f00b704800a0800595066900803008062d7005b20804802e29000680801e4d003dc0816e1a6204001c082b2400264dc1a0000a080010d02709c80120803623001668803c5f8290007a5652d401a80801fff010cbc8072080030100b4a8806608009f7020094813a0fa1480222080016103ed1480fc0b4c74003c08025310cf584806a01bfc0005a08021c700b664808638b880002e01cdac001e0800115080024b0733f9000c08015d70134708026d16f44000408007090134c480660352b00032080215b0d7b0c802e080028710d970801e0afb540002080c0650008b08058080004308000a3045601001e08017b900605480f0a2c63c00a4080043f10d824823408020c306f67c82322ea310004408015290b9a688004283ec0008401fcf8009e42974c002e091f20002a080006d8e9dc4801408087cb0024f4802a08003f103a3f0807e,
  0x80035500aaa885e0378648001e26f8ec00021b584800420993b8b0000148018084e75b0003bc801008000130c0e0480663b3f280062080af4f001144802a0fe3f0003a094463b00003c805a08008275d4008800c03ab90001208126f70001a4806608000351710008026973574000a08023bf0023a0820c0806fe3000998816208007092540ec80ba08175a3000130804601afac01ac08629c00b47a75bc00c4afec3c0054035d0c0008080a69100080c804090984c001e0805aa30080b88024b601c000020804d59006184800a02af7800440786e000b808009a30023d0802427d0f8003008003b9348a3880b40800ab58f89e080d455ed5800360809041006b2484aa080543b01e17880661e4c0401860830a5d0000a08004678618003608031ff000684801a0bca68001e080092b1650f480060831735000190802a0801223002294801203e6980034,
  0x8000610800125071eb5002a090e22d000010808808002cf02c100814c0802353006cc8804808008a50138388010080009708002d704684900504f0ad800160803209062d6c840804d7cc00860a21f00004080619d025ba8800601dab40038080031d03b804801023184c002c1d93b4006c08023dd004714809457950400260804c4b0008f880040818e29000180801a080040f01b6a4804008191b9000bc4814c4c85e400062bf5e8023208009fd00c87c80f2080d45f00086081180802cdb0016b0822408016190025e88046b948f4005a146208004e08002650776dc800e4f6ed0004e1dae9c00b2087ff0001208003cb04020c803e01b5300076dcef6c011a06d830002008000e3092fb081602e70d0004a04106c00b839abe400b60289c0004011e8c0007a08099af00850c800a0806b2700115880142fc6f000940801fd3065f88805a069d4400e6,
  0x5af1e400f00c64f4005e10bd3800cc2cd690004e08007550049d481f8090a44001a04a0b00048020980000601b4c401140806d2b000fd481080863dbd0000c4807e08016f7051440801008006a300a6e080500811b6f001b8080045f63580026080136915f65c802808018c701209c80e62deff0024608b505d000044816886d0ac002e082e5a3000078803c0807217000d2080720800e4b069abc804473cc3c00281b9c3c010e0800b6f01429880de08000e5037644800e080221b0751d08054080016703be588052ae46a4008008008f911e28c8100028e6c02be08011470612d8805405b140000e080095f66829c8042080f35f0024a0801008001510294008014037ca8001c0801a1100b6a0805c080134500aac8807cb764b000f601efb400da081d2ff000170833a28b03c0030023a5400200801b3b00e3d480460818449000150801a0821c070009ec800c,
  0x1b928041e158e8c008c080354100101c8204085d92300004c802811f43c001e0807c0701980080aa0809ba1008954810e080ba61000170814408004a9079058801e184934001c0804f070004ec808c080004f080006512361d001e08023ef07f94080b2d9e5c4002a064578003208069a300e9fc80160803c8901c57880127d72c4000c0800097080072701b6cd000208001510512f88064bcc070002408004552607788002348fac003a08015250033908026019f84000a0800e2f13d01080d808004c700882081dc218338028c039bd002ae08065e300e8b4801602014801080347e8002c10e9a0003408087a100ceb880200801723001bb88136086deaf000024815e080aee9000a70803c080089b25b8f8804801a968003c080025701ca90801008136b10002d08018080052f005940805a0b8fd4003208009550024f8800a080265300296480180801d87000b1c80661d3e68002c080051b2f4dc0801e,
  0x8000b5038bd0805808023f3000ba08186080044f02147481bc1aceec01d608036cd0286d081cc2be078016a0800397005314801208021a1014da0810608395e10002c48074080afb70005b48018061204002e08001cf1fde20800e128ce4004604cae800080809c3500081880520cadf40012080547100fba0801a08040a300ea2c80520800fa34304b88090080029500a6f8801a0800d69108614803602405801902fa618002610870c007e0e6c2000ea083e1a100010c8442080a59d0006d8822878b3580012980fdc00140b036c001c08124ab00459c808c08000f108001f30d2c4500160800d3f0a2510800c081037f0003d880e0477f28001e08006a11a883480426b0528004604d19c001202bf08000c080016f08001990c8b510024080db1700016880360d400400080829d070000bc800a080046961fbd8806008065fb012198803814a0f8003008064f1014fd88042082aa2d00086c801e,
  0x254c807601864f8005c27422000100800e4b0034808054080009d0ae5b8806008089db00cfa8800210b6dc00121fa77000400804193023c10803808000b3014f0080280a041000260810e1f00027480360b67091000008801c08094010021c08018c22c50001e03cef4004a08007f7369140804c88e8b80072c44a0c005a0804115008a90803c0800679014dd880140555d0005208033b901d6dc80020893a6d0000e880a203dc7c00c60800bcf01572887ba08eb8400480d188c001a08027190089c0800405d468002067a768004c080045d01fc20800caeb80800600800511aeed48805437062000205d2420004208009ad030a0c808e08000c10a8000801e08109750001d4802006fd04002408027d1011cec80040de444001e8d5868003c0804c7900ee80800e1ae4bc0042305ea000300804c55000f80804608075970018e48152,
  0x8dff00098080009d24b8a083a0080001308005f30df861007408150350003f880ea6524840018080247f0054bc80be075b280024080016f06f510805401e648000c0800551036ed0801a08003731151d480182cec94006012684401720c343800080802e8000c0233c0004608003a90a2b34806c0805aef003e34801e170a6000fe0801ab1034fdc8052080008308000b55a1c81006c0808b91000cd880ba0825fb10008dc81760801a231925788244080009511064081a6080063d37df3c805e087ee590000a880fe0800805c27ac4803c080078b001e5c80700804e9b00051c80180803cc70059f4801e584568005c0803f8b001f40801e9dc45c001e01ce08008a0800e8f1fa0ec800a080118d013c20803c0800265bb5b58800c080b71d0008708002080008b01db0480340800d211c863c80060346980008bd6038000a4ea4f40078080005908004cd031285001853e9d4003c08001bb3d32fc80920afbb850000088150,
  0x83f3cb000528802c0341f0005a080bee5001fac809a080090700235880240800a93c47b20807e08036e303906c80304a94fc00069a1388000808002b301c798803c080224f0034f0801c0800761047fb8806c0757e000d2080404300143480680942bc0052081230d0001f880e61380f4002878fc84002c0f883c00780800a49346b1c8042080018d5a04a0800a5b79ac008609eec00010464be0004e082464d00006c84bc049c7402f408003fd06930c81f204a640002c084e61d000038808a0905c5b0000148054a657b4000608008ef36dee0802a0804bf70002fc8088531174000e71abe0000acb45c4000608035bf01b780804a0839fc002408007db00269c800a08986cb000030802a026d5400021e6028000c08152000c60936ec003c8977b400160806ebd001cb0803cbf4228000e0800fef0032a4800603e9b00040,
  0x2a4d9c011a304420001608031db00318c8006c176b80036080efb30022bc800608000ef016e908026ca372c000a054210001a021d4c00220800af11581d880a2080da7d000b7c802a080163d136bc0806609723c00360635b80018053898002a33867c0006080671900061881220800ec30334dc82fa418640006008039cd011500802808005d53bdcf08002047644005e080283d000e70803ca2aa2800780b3d1800129b316c00667163b8018608003f101956c80961b43e000aa01e8e400a6080118300ec40822e11807400320800e9b3e0e00808409e36800280800ce3012d68800801ea18007e08007bb0053b4801c01b87c00980899a8700005c801c0be254001e031140021208026dd001e7480e408016f7000e7483480818fdf0001cc80160800a3115a21880fc0800d0f0836a0803036834000600800841997e00800c,
  0x83da290002ac8006050460000c0803cf70011b8801e335b14002408007d3019224801e080017f058f3880720803635007674801a0800de71676b08010080085f00e850802691c3c40012606760005a1acd7c009a080013392602880362c42c4003e08006d300eab0806c05172800523cd944005c0262e4001211e978013616dab401224672d8003c4698d005d6087274015408020a106a224807e080067fbc3b8080080835b1b0005908006afe67c003608031f7001678800a869b44004808151a9000834803652fd880080038dc8009c02b870000a425e74000c0800359af38cc8030080057700a32c804811d03c0026b02be8000a03a59c007208018131e2b50803006e37002000800ef909aa30801206da74004e080428500331080ea082f77f00020c804e03b9c0017a22e79c02520800b5d2192c8808a,
  0x14d2b0005a082aa400280820dc100050480620800d551535d8801c070590001808003473a27e0801ad6b4940054082110700019480120800061058de08072080285d020dd48024080027702c68c8094093734d00000c803e0818251000730801e08000250800233091eed00040866ee700015c80324c8638004c800430003c080022300f07883d20812bbd000204849e080335b04909880300811821000108805484c030001a0801c270016dc8048080179b00530c800c080044f64d4d4801237fff0007c08067850103f880080800329014998804808011ef000cc880100800bb74f0b788096081c5c70000b480080809a7f000f44804208005290053c8805402ebb0002e0800b890617dc802c07a6740022080037300ca6880089012f8003609c33400240cd334003a0813c99001260802c080735b0048e8816808010bb015a8886180800425021d8881a408000c1075140801607815c001411287c000a08004fda783f88096,
  0x11d2dc0012080006508000b5030f01003e128134001032c72400080a0904005208046cf007ad080620813b6d00011c80423f86d800360417d40018080011508006bb014e950030080067f036664803408248f500009c802408003a9041964802a18661800a21f41e4001a0b5250057c3a53c8006c080062f0c706080900800f5900c200819e081a4ad00112c80d802b1e4009008063c100bf3c802e08007db00e118805a08009a304e15c804208014b702fb208044129988004808020470048f88036cb6fe4000a02d40800780369180036775be4000c0800c070fd2b480486f1434002408001850414b4800610e33000180802f11028bc0802a080146b010a7c8032081a9750010b880960800061080025903064d000408001b1011b8c80ea0fa38000ba0810cd500027c83ec0801f0113a73480fa9bacc0024ea8107c007008003d102b14c802a6923d000420800397006ce4800e,
  0x1f1e90002a8c7f14006a080011b08002510212b9002008018130ffde88018c38ab8000a080ea110003e4800608007cf3b1708802c0804eb3014e40809621e104009c08007731207b4801e86d260006c02427800c4240b400006ba95dc002a38a7e0000208004c700731c80407e66e4002a023b68007208229c90008dc806e080bbcf001628836608006fb071c548072047f9803b20801b6500fffc80920a78f0007808006d90aaaa0803008015b5019040800c5a78280012080402101b6bc804216ab0000180804e9b00fe90804016f230002a0800b93062b8c80240805d3d006f5480120801583003b70800c080001d2d1ab88020061f180052080218501308c80120800071419310803c177768009602af8400967a8fe002e408013af00a28880a81ca138032a080016f00d08481b6055d7800ac08003fd005910809637698c000c0802429000d748084,
  0x800d1300a45481f608008ad012fd884500dd9880006025d1c007e080006156d8d080140888cbd00002880340a692000420c0a8c001e0feb2000380800755013b10800608ce3e10000148072aa0f8000040800b99120cd880020802fdb06bef480220d2cf0010a05f56401ba080005308000ef1e5839008a707d6c002c081f921000304801c4cc29c0030080002b0ac0bc8152022400003c08012cd014198803690bbc4003c2912b40042080010d08002690327a10126dd4ca400ba080351d0005e080640cf348007a09fe5c000a1c2ff0003c080008b04dc8880322b88ec002a0801e0700cfe0803408030850181088006de1c8c004a080010f01190880b808031610028f8820408015910043e08306080006706f53481740831d8d0004ec808402115c00080c96bc00b80826a1900018c807414aab40066081646b00013080060c4aec000c08024bb0536ec801e,
  0x801ec7036b74800a08004071d12e8800602997c000c08352c002a08515d7000030806c08015bb042f18800c08005ab051300800c080074b0679688012080635f0018e4804e03adb8006628c11c0044417bd4008e08000a708db88805c2bf30000223dea5c0056083714d00011080c403e328000829a5a8002a0805d3101165c807c49b1d4005608000a708001b70264810256080a8d7001a4c80e0080023b05ce24800a1e6000002025b7c000b21d5dc4007e22f3e00132419424000804d36c001c8beffc001408023bf000bcc81440cf3bc02a4087ad6100003c801208022db0133c8801a03015400d2c72440019e056f0c000c080398b000424800a0800e8f2897b8800c04bfc0003ca8d7b80066080a9310016d4809e080409102b6408096080a8b5001a6c80c42d09e4002a3586f80014047ef000461a84340020,
  0x800da3003150802034a2700096080224f00142480060c8258003408000ef0546908056080336700a51c80f616a09800be0800e7d2ae22c82045788d40116a535c8004638b494001a08139f1002318801c08000e9037ef08014080240b0086c880062f0dac00d67ff950005a080075704401c800808019cf1e439483662cec0000e40808e6900f3b880280802a650049f8802cc9cfd0000657185c0040b53644005a08033a304479080560800305008324800408019b506ae0c8002034f18004c0802fa501b300804e0579e400ae1744f80066ac38cc0056160f30013e080f60d00104c843808007f7007c7c801649bee8001408000e909b690800406f198004e6c6f0c004808058bd003024802679255000580804d9b00096080540800c31147a6880181715b8002a08005fb0af8fc800c080355101431c809c18114c0078093e39d000024811c,
  0x82f4bf0001e8801c01d97000360802aeb0014c480420800989176c40803c0803af30018d8800808001b100b2d88034080035b035bb080a4080312700d37880dc080fa9d002d908018080bb97000720800c080276b0fe17880180800e1d043c68801408005ab150370801e08010e7019e5c809c08002774ff5c480a8156f64003444e47c003204592000dc063ee800ae732ec4019a08000e3080016f31e8d90352041bd400d80956dc003008003350db8c4803e0801d7b01a3388046090fbb300003c800e08036b9016600800a080c2050075fc801a10f658005a08038e1039bd4801c581ab400182b9e2400bc0801655003c1480300800dc90057ac8010080017b00ebbc800601f518000e080031d00b9ec804c088242d00012c803008127bb000d8c80d408101bf001aa4806c08003b900502c8052022920000e18d40c001008003d7731e8c81c208145e70001e0823a08009a3006cfc810e2fab7000b60801c2d0d2644800a,
  0x8048590027588022098e5c00320802303007b8080220536ac01ce0801087003420800e05c78c001008017e125914c809c06c96c0228080aaef007c1483260803055000cb0802a081a2c100008c80220b2ab80044020f50003a01f734000e06f62000180821233000130800a15d41c024008000ef01b4bc806c24bb8c005c4b95fc0060026944001c0800ce3001efc80380b63e4001008001190151bc80260c0448009cb39780002e080113900cabc80c80e513c010c09f369300000c80e0080684d0002b4801e080576100f880803a080085308262c8048080032b00c084800c08004bd507c6c803c0804e19008d0c8036080051101638080360835771000414806e0800b8db16b488330080daf50018c8814e3e23a4019a0432280046024c9c000c0b4984001a0a415000780800059d29740801c081487900055881c4080317301fb80800a08013ff0010a48002,
  0x29db400261958c000a00801df913a10080c2080933b010904804c02a77400f208011ef4981008424080010d13807881380d7388001404fd60001c08006cd00ebf880020884a39000034803602dcc8006008001f709c09880d00803d2100376880020808edb002974801e388be8001c08003c70158a0803841bc30001e081e5cf00113c8142080037100e3d08144080014b080020901b5e90018080222b019ea880020805a1102cd44806c08096a7006c2c800a080124102ad688054080005908001390f4aa100a20494c4036c08370e500012c83aa080017f080034703de71002a4a8184004e08002ef00d240800c089ade700002880360803a1300486480780820bc10005a4801c0801da7040adc80200a147c003a0a03e0008005726000ee043d940084080038f007a1c8014229174000408003d78e78a4803286c0a8006408080f50175e0801e08001cd01a01c8008082740d000184801208633d100005080ea2ab8e4005a,
  0x8003ad1dd0cc80aa1a3198002202c49c03360814b4b00040880cc080032905c88080c0080002908000c707f80100cc0801069000e5882ca08001af080031d014f7d00020800f310449308022082ecd30005ac8086080b3ed0008808018145810000c08000df080023303e5490090080c91700099880226adb5c003208016b51ae6d0807e080116329f264800c0dfbec000c63361400705ee6b40050083134b0000ec804e080e545004228801c0cf7b0003e12af940136025c98000c0801709041010807e08003c71cf67480621300f00126080188501cdb4849e0807f63008c4880460807b3b000504803ca07214003c1f68cc001e08008535094f080540802c9301dd78803c08099d700993080b6654f14009a14a630017608006113bda248084080176300399480362ad67000041cf2480050080f17b000d7880100808207000318800845c71800107524a8004208165b500258c803216d99000b2,
  0x55522400be09af6800ce080046385980480040800edb1a5f448018080b9990036848014081e92500009480120e1de8007c080026b08005a700a0210056080164500125c803a080295d0afbc0810a084113500010c820208008330f17588162080aed100020480600803127096dbc800c3a3914000e0800293006c1080180842a55000040803c2123c80036080017f080044f013f9500121e926800ac2e33e0001408002b345dd98802e08000b3726504800c06c62400025071400060a8268000d80aab30038e08030d706ecf48008083acbd00016c80dc08149f300282c810e06ea90015208002dd39164c803c080187d00530c802a080a6e7000920806623ee04004e044be8006c0aa5a00028184a700048080f40003008001b702f3a080966b8104001e08002830ebde8804823c8f800b00800095410f68807e08cf8a100001c801261dc38001e026b7c00780815ed10000c48010,
  0x133de8000c080003b08000959bca010024222018000e080581500196c8004080014b151c8c8002074770005208013450043ec8006080587b0106e0802408833390000a8805029dd180082136c14000608051970115f880de08006550070d480c0080792b00039c80aa128a98002e0854ded00003c803602ee3003d408003df051d18807808002a10111b880120837e3100011c80420801f670c86f080242e7dc800a82c77b8000622123400100d22f40060080064d07b7148090157a4c009c0800bcf91ab2c808408017b3029eec831ebe695000a206210c00260deda000180c865000300ebdb000b208000a70233ac801208007c300613880020801b6500535c80281c5174000e083537b000128808a081cdc5000754803c4ed9cc001007e354000e080122300905080600813e9700107084a808003a108fac0800e080009708000bf055d7500040801a23016cbc80060846bb5000090800e,
  0x22d08002808001d3b574a8803c080410b0004b0802a2a18b400ce072e60002a10b63400de08000c5060a3081d20803941001e0c82d2080060d0ef03880780be7080034080017500d5f0805a0a4b22b00000c801a042008001608022db0303548048080004308000470768e500847f5f84000e0e6fa8012401a9a0002c08067810049d8801808010af28d248801e08001750322f4803408002ef3d118480b42d83f400800800c9503664c820202995800120800d130459fc806808aa4a700002c802e085b4bf0000788014253c3000cc4f1c78015406b8b0009e080909b0001fc800c4e9934001c10cb54002a081147f001fb0807eaccb3c004a08018d1032020804034146001d01fe400026a0801d99001dec804e0800d8d002c5081422c199c00660800191013d4081ca3ba8bc001e08002e7cf57b0805808012310555c0800e89d3a400300a3f0c0016,
  0x800b9b00c2b8801291e75c002608084ef0113c881020826f81000164807c25dfac001208000bf059358809e080013d0800277024c9501ae08123cb003090804a0800d6903411480a2130eb800101e9ee800140806901004f1080400800089310770805a08049ab03c2ac801218000250e6dd880500af3797000008801608005fb039e4c8060080042712483c803008000c508001152cd75d007e08060cd001170804408004c101b068801c080358102dff0812608054c501af34845208015c51e71c0802a13aa94001601ac4000080feef0005a08007790893cc809606aa3003183c75e000040802be7041358801e080063d047274800c0800d8d68fcf4805a08002870068108068080085f0056c080280823e09000bd0803660573c007e0421c8001a071624000a0800e093564c0803208002d7028294807657465000a29fb94c000c08000c708002a109246d002a080011b08001bb054b41001a080007f04c9dc8030037394000a06cd380020,
  0x8003f501c6f880060f485400380c17b4011a080084104a8d88348da3cf800b408321650001d08024233ac800880803173059988800e0805d4700df6c801808001a502026c8028926f040032287a88009c080176304aa208006083d45700004c8010080368f0004ec803c0801b5500b69480302dd7940050080c905007bc48046a760d00018109080009804a050001e15224c000a083f10d000300802c08001c90096b88070080071f00bb08806209b2b401ae60d578008c08016f7034a9085b0082b2f700075080a427ffc8000a02eefc002a08006f70232808012056b8c00ba095adb900001880380800925003548801208b9c4005409ade5100001c8028080050b07068c804e0800083080009501c5c100b408006ad0207d880140800c5f003430804608003a9027eac801e0801223001338803e0c4947f000004800c08027d100ad6c81bc0baa09500000480ba0801d95000ae8822208005030036ec80d6,
  0x133860003c0aa8c8008a080194500615c801a05cfe0001e1b8354007e51840800184efb480006723694002490f664002813fac40002045b300060086495700011080b408001fd02873880ae08b9f4001e0800737014150801cce11980032080017f6cc85c80660b753e900000883f4080075500de00801a40cedc001ec118d000460851e9300003c808c1c528c002a080051509f96880a60800cc700759c8038081057f000c34800608002f9a764d0804008005930372f082a25ef3fc007833dd240042082e5790001e8804e12b2b4000610ae90002a080586f000e9c80a0080f40d001374801e2b16a0001e08000fb03ad04802a080cc43000f30800601d184002008f0f5300001480b208018070e4060802a08004d50071ac80322d69c8000408023830010208024c5e608007808006851e7b48826c08022f70009b08124080c8e3002e9880d8,
  0x81066100039c80ba08021c10010e080260800aab0ddb24828e080045d0cb19884b06769d802040858feb0000d0802a0442dc0028084d66500003c80360db300000e0800bfb0f67f480340800fd302bb9c802a084417f0001088008080003506bdc880524e1bcc001e080048b0187388024284190002a1e812400300428f400140461840004080038b1323e4804208004d5039ac880140800493023c20800a097a2a100000c801e08002f5145bf080360264840038080010f01271c80101fc0a4001a080411504f6a0801250252c000c080230302bb7480ac0800f0700165c801a081fe800040801343009b10800808071c9011800803a0805441002244803c01d16c01860289c8025808007eb0281e88354054e70006e2b2d840030af1584009a05f94000240b45b8000e0809e8f00098c801c68723400c80800a1f00710c803c080059305e894804e08004c1080067f004d010010,
  0x1bd5000080080159b00c400806408007cf6d2d98818c20a1e001a408024a106cdf883084256f8010258edac0112465060000603cf24001404208c005e0eae10001a1f6eec002208008c30078d8801e57b76c002418747c0020080f0bf000244801c158f7c003e08000650427c080c60803b71000bd4804608035990323b880060800b7b03dd9480743e5bd400c6023ee80066080071300cb0c80546981f4008a0809f3b00a4e081ba08ac0c01c206115802ca0fa6bc02ca08002a5042480806008653930000c08054373b78003201fda400660808d41003008809015daf8004807f328002a1e8fa4002808395d100005480140800257007d0c80780801727002ac4803075f74c00300806fcb013264807c814d1c001408000b3027bfc802e069e40002408012af0c8ef880301863a8009208004070124548010,
  0x311ec4002a0802ccf003dc0824c0802b8d0578c884540826b3f000c0080320806a93000f0481e4b74494006e084f577000068804608000c7020fc48056080014b438d40804c6de1c800ae096e67f00000c80020800d8d00f898800a0e3a6c0018077eec00140813f2500246480280ae86400260316400010080002534536080420987d8900000c80686e93d4001e080019164873081ec01a068035a3be54c002e08008dbae5058808c8250b00076080011501032c80de08006d3002e08818221e134008a080575f01e3b0800604acbc004e0335a800c0080006b08002e3021569001244d3dc006a0800923253110800c080059300ba18805408008dd006ff0800e40b1640034080994100030c8030253fd4004870d6f400300f77940024094a44f00002480541711bc002a426288003208022e1000dac80520824a5b0005d08044093698003c2589b00028,
  0xf2b940160039f0c02d6080179501240882c00804bf1032288801c08c7c69000060808a0800cf10cef0481ce080023b053d30804e047f0400080800e57005b24800608001c9453758801212e90c0030080109d001d7480ac08000bf080016103adc500e6080c499000350803c0f4c280006080089b2c6b2480240c8914007e0803aa9003cc880040243c00008040550004c076a5800f21e81ec001e6daee801840800c61031d1080980800bdd02abc0800408040b102a1f88044081002b0040f0801022b450028208000df0800313010be504680802291132954800c080179b001a7c801e08000b508000c76dcab900680800e9b004ec8803008007d31bdd78804e0f0ab4003008004a9bca434801e0ec80000460811b13001bb480780e81640018180000d5ccd54806608004ff04b048801e01ccec00320803c11013d488010080905300043880440bda40001e080629f0006648024080f6c00122648d80102,
  0xa4fac40022080151f000b7080621aba5c01d40804c8d0008fc802a0821d490001f0802e080011900f5c4804811a8dc01a66b5498026412f37000040830c4700046880140803c5b000b2081ae0edcfc0014085e2170000bc8004080f2f900032480742f430400b40803e290057dc804208087850001c080280814e870025b080e601cd0c001002d8ac003c08000e956430c81220800ce50141b881fc080775d0127b08018080038b9d84e08084080028d080042700a9090014080a59d00059081f008001cf0870f0801e08020330066e4800c2a83f400080800779d3520c80be080010f080011b0ed211022a080039700976c81e4a1406c00ce08003cb99b5488006080c7070049fc8028080003b08000711593fd003608012fd0115b08044080120d0acf88800623462c002808134050000fc80420800fe9000fd88008d39d78001e08000ad4d6f6cc07608017bf0285f080200802be700b710808e086b2e100006c806e080442900086880040809ac70015308086,
  0x910d0001e2b991c003a100000721c000814408003d70051d8801e08118ed004a34801e08000c7080015b01fb010012080080500c99c800608004634b16b0814c08005fb003fe8802808006bb01bbe8802a1c4eec002a0800373004a40806202ee5c001601cb3000360802e3901749c80420801cb7004f208072023364000204f6780048080ea11005378801e075f14000a081b67d0013f8804e08007f7605f7c802c48049c0030080f40900690480340448440006080acbd0004b080180800edb41f2e0803691fdc4004808007bb047694804e059a78000258e65c00220804273004bc08062b68ed4007008005db00d4c481400801307000bbc80401794fc00b05f9e64007217afb800160800c8906741c806c08085d500446482be03685800de5c29ec000283cde8002e8de94c000208054fd002f18808e080d8cd000fcc80e65cd470002e08011e732c97c8050,
  0xb01b8000a08001a30089dc8032080060720c440800617849c002421e14c008808003a9b4cef4801e080035b00db608050080038b02da00802808004eb47adb08020080878f0012d080580800d0f0012c08096080079f006aa4802a1f8fc0005a0fb64c0030349644008402ef5c000c08015670032f48032bde61801d204815c02ac46f9a404e608000890800397046ce10050080002b1c8c40800408243af00010880300800257006b5880149c40f0002a04ad740042080819b000268800a115d04001e01dce8000213c78400184dfbcc000a052ec0006008079a300168080300800bf5002d60805ca007f80018080a03f000968801e1ae70c00180809145001124802a080094f0639e8807c1f6680002421e14800f0081baaf000ac8808608008f901015c801e8517500018026320009c867878009008a14805be1eeb3400ae,
  0xfa950003e0817065000d9c8030225964001e08001856e86e880580800d8b003228802608005d1010544801004800c00e0237b44002e48072000cea293ec016202438000404b570003120848fb90000548122080062b19c528807608041bd000ffc81ec05d144002608002b30a05b88082133584006c02a24c00260814d710003e08072081a73700020c807605a8700032024284002802ff1c000808000491adee4807e01d87000280800119193f80801a09be4c007012f8940056b559400100080060d0a68c080cc09b7d8000e0800d215443b4801208000bf024bf88502080169f00adc4801a08007e100bb10823a07ddbc003c08234370000bc806401d4cc003608044a5000b70805c0800e350019188006035ffc000a0802abb067368804a1644740042080045d022420804608006851719848012081bd0007e0800b1b003dec809e,
  0x34da40046cc8ac000420df2b4008a0807f390003a8805408006cd035400800208310c300014c80720821c61001538803435ccd0005a080019900d94480080d9c6400420800151174c2880302aabc803b2080062f01242c808c0a973c003608b75b3000020802408004a946bfc8802808050d50006d88024128c40001e0ee8b400600321cc0032024fe0000408000ad080032b01f78900080802303103648803001d1c80046744bf400f8023434017e080260b011850815e56aff40138085634004e10d678002808000d3b2fae8c03e08056f302d1348016080353b0043b0801e080100f0639b4808c7d366c0012080af9900051884de0b6bbc00144b811c001608005991edf9880268e913c000431ae2c002a453900001a0800e4b04c234801c0c77c4002c4e73940172540eb800e48ba1f000fc081ef29000c7880b4,
  0x1775140018035f3c003a903f60002a08020b10010ec80d801a16c003008001e7009b7c80183cd0a400065d7680015e080655f0003c480d84fb65c00100818c3500012c8080081746b0000c4801e0802ba9000ef880420800b6f17cf2c802e326568023c1882a002b0080146b109500821e0e4c9400169d6de800860802ba503ed7c80066f48800082081b9c1000174804e080046908009050042610026080c595004114801c08015d70011648006080092f15675080d20800bb700186c804e080bc3b002b508026080049d05cb0c8016080013d02b338802423bdd00032080303b00857c8054166c8400ee0252d8000c24ff30003e14d164007807f00c001cbfd93c00440805215001504805802232c007a08003e51371808130080029521e160827e0824a430002cc801c028e24008c0812aff00062c805208000c501c17084580803a2b01da80802e08015c1004344802c,
  0x8016ed09640480660829a6b000190813635c58c00ea1fd7f000600800c2f01c2f085b20365dc0006083249d000360800e099ca4000c46ecf40036034dc000180816e07000d10800402cfb8004808059f5000558800e080169f058984800c0809aeb00a2bc802808003477e174c802c0887ec001216d3d80012080016700ac94803c08004250157fc80a0080ecbf0021fc80320f2558001e0826db5000794802a08028d9008678807808008e9b05898802a08023e300065c800ad5f4b000265cdae4002a022df0001e080307d00368c802230171002a808cbba5000020800acd40f4000c07b5340014080025f102fd4807008088610005c4820008001dfbbe55c837608004ff0030c081881fa470001008006fd01d85080a208011a10ead448008080009504a48c8016a009b0002a0801dd700251480020805a1301ce68801c9dc8000048928f5000080824ae70003a0804e,
  0x8000a3020a008044080059f00ad4880d20f530c0016070db8002408007d38f26208002115f94001c081f4bd00008480869f4e3800120807d0900ef9c80f00806ae10003348018563e4c0036199988007c03cd80000208d59eb00001c80040aac040056080263f00e158801c6b34f0003216516c001c080ef6300120c808c613c1c002a58d1880030080e6090002a880ee02eddc00ae377190006208144ad00292c823408014d5001a7481c80c9cac028e05f1e801a4618130000a92cea400184525d400240801afb046cd480440807e7300606480241cbaf4008e09c108009641c09400480802b3d0018fc801201b7380008274bf800400806a9300f40880060801e9501c104815802dd1c0016080afcf003300809c080004304f5d8803c08005a704f83080540800a310024d88056080015101bb5c800c737ffc0024,
  0x8001372b179080020872abb00007c804e01e9b0002a835574004e0cba20009a080247d00fd8c81320800bdd326658823c0802cb7000cb0800c080914f0009b88030080049d0079788034080059f089910808c06b25800f0219338004602502c003c79e93c003009430b300002480480800b5100ae3c80fe455168019608089db00020480c608be10b000030800c08000c1061848800808ba85f000068803a08023c503c6cc80126095d0024e5f813c00a208009050025d0803a12ce94002008e664d00001480400b5b9c001e41e44000540355c8002004eef8000a08000a70800119019885005008032cb01578480720bbc4001fc0801bd702be4880c04d2428002c0858195000070805a0800a613d3c4c801608003370368d0800e08008ad03251c807c0800b1b014e448032248c0800dc08004cf00c9608522061e24001a08020c3000a18804c187a700038080061711daa08070,
  0x85d659000214805808040910021b4800297bf70002e041dfc000e11732800100800209080035503bf890020293f980100062418002008031d5000488805408015830b9530802408195a300020880340800071279720803eb993d40018079b640034b4eed4003008003fb042f0c807808755ed000024806e0801a2100152081b40808f8d0005b880243dbd500032080143b0565f480180801615017794803003175c002a0800b99002a2880ba080be930012ac80fa080909d001e0085eaa635dc00048ef854005448480c00620800dc90e79288016094396b00000c8056165a6000a00800241009120801e0801ddb0293348092760540002408fe58008408217270002b0801c071c28012008005ad02812880d20807beb0023c48002c525b00004080e70d002a18804403f140000608013ff0797e48042080a41d00c8b0806a0800371013ca480ea08053fb001f98804e08001250800503015c3d013e,
  0x2ff4e400307479fc0014574a6c00640854dc70001748084080044905763c8042080005304be10802a7c8504012808025270012dc804008004eb2aa25481100800af13a7fd4804e08051f70013f08078096e367000020800637e2e400b809c2df900000c808c080066501b0ec800c0804c2d01b14c800a5e8ae0004a0b7f19300000480041867d400560800e59002e888034080279b006630800c01f1e8019204b5c4017032490403cc08000bf01dc44824001a2fc002808004192670b4806e080064724905080a00804229001d108044080dd0f003788809a094362f00000c802693b40800123180c400342d1284001208082f1012bb88024080047f00e9d0803208003f50a02d4801c08003df09dbcc805008011830eebf4800c08b305900001c82080801e1300daf4810e0800503053a30802608005e70d261c803a0800abd1bb9d0817404f4b8058808008e13fc198803e11db2c00b4a48a440018,
  0xd129c00425a7cf0004e872114001c830e1400661360b0000808000b508d0e08022080033d0191ac801e0805deb000360812004cda002b40800abd116df8800608048010035d4805a1556f8006602776c0006080b4e3000220800a5dd62c0018030a8c0014080386500c5b480760afa28002c0b549000cc083a9f100009881080800eb1001a9881d80800dab00217881dc4e26e000705c5380000608062830002ac800608001cd08004cd017a79003208481730000ec807828ac2c004c08004cf129d14800c0802c41072da480aa0967ac500001080280802b6d0294c08050080025f008260803408063ef000be880180800061046d288110080817f002d2880fc08003ad1c4870814202df9c000e89795000240a53b8003cb10f70000a92e314003808047b10076fc84f00dda2400240800359a43e2c8032080050900be00802208016552c481c802408020290ec7fc8054,
  0x800277015f4080040815daf0007988018cbdc180002089f937000064809608f368000408003df007c50801408008f5127b38803a539b140104425d2c01740839ce50000c4818a03e130007e01da6c006c0800b2d057e4c802aa1c328007801b2b8001a0fc81403fa0d5330000e080021d00f0bc8006081e7610009f88078087282d000038800c4c0040002813dfd000503b99300004080006b080028d0ca489003008043e700ab788146a0ef6400060800371013f708076c54e4c000c2a74c40054080718700042c82e408010af0039dc80840f2cec00c025d4a4002e0839e750001388014875110006a04f5e400180b96dc002a0805df1006f1880361ced7400420806ca1000618804a14b12401000800061051dec82100842efb0004448138080055d008f3480f034b174009006465c003208008dd002c80802408066410007588012,
  0x2ecb9c0068080751f0008b4817808010c9005a3c81ce0801c4512711080ec0800ac1003e988046090e0d1000024802a080092b11b54880200800923011bd8804208003fd00cbbc808208003e5008af0807441bf88003024d798000c08039a103bb3080d23bc2f4003a67d9e8003e080cfa900011c80be0801af3002c4081da03e0ac020c080bc770034b4802a0801e7100de208010080101f160800803e08014cb05897c801201ee60001e699de4003403cf6c0014059b9c005abea62000100bd0c0003c0800dc92a4ae8803c0f3090003223e2bc001e01e1f0006a08215f50001748030080455301434c823a08013af0189a8802a080010102d534808c08015970c482c803a0800df3008bc885dc0801bf7004c5080b012e750003c080010704dab8800c0ca300002a8fe8bc0066080058100dea080880411900030bbff50001a14a2d4000a0536580074,
  0x8000bf08001f32072b9001e1f92e40044c154b400347f5fe40002081154f00279880600c1d4800600806187021a28804e0800ddb00266c828008007e100fcfc80920800059bcc0d880cc08283630001c084900358e000540800f430ff5b88014080083f134a508004107d7800a40811cb9001e80802808026c304fb90801e02838c002a4cc0e0000834717000060f9b8400060800d2b0092d88010080061102a828801408017ff003070809a0819edf00009c803608af8590000308024a42968008606d4a4002801c89c00f6080015d08002cf013e010050080d957001b2080c61b91ac001c1882ec000e080043f009f808046200dcc038008004d51c477480ee2eca5800740831faf0000b0800a0819c1b001aac802c8e44440016324fd8003c113820002037b82000520804eb30121a4801e080131908cd0080065864340012559e900096db204c000c,
  0x800b5d00c7d480120809feb00cb58806c08000250bff40803c0800b6f3d52e880186940f8001e06977400180804b77000d8c8024080377f032e2c8092ae61400064080707900dbd88084080c6b300399080060816a6b000e7c801e026d7800060802033121464800e08003d7008000802a08005bf0029a4800408028bb047dcc801815e43c000605dbe800380800593065888803c08041ef006b80801608041b700d26c809e06a4c8007c1fce60005a0800883001d94801808726d900005482400800a93daf1b4871a0801cb7070c08803c026490003e085dd40076169fc80032af4c14000a294cf00008080017f023d2080360803fd300482c80720800ad901ff70805408006f70485d880341e8040000e0800251007c1c8066080006b08000c76084e90034043e300008dbc860000c0808e8d001ee8804e08015170898b480480803a79001544808e080205f02a0008018074250000e08032ad00287c8076,
  0x4d840001e65306c0022080206300c3c0804808000e9ae35d0800e08017a5010334804c08019b102dbf480120800e7d001b48826c251c80013c6af36803480800a3d00670882ae080004304d134804608009070a2d50806c081c0fd0012788002080044939f56c800c080931f0017a480420806109005b88807c08029d7062820800602f0dc001808013df02bf148020088084004e0809b9f002d5880106b4ee8000e08145cf000ed48012080014b080035f038ba9003c021c50001815f7000024956398002a1f4ddc004c08005fb385d7c80c00801697001af4800c080c49d002cdc80140c39979000004807808008534e561480240801aa702c5ac812607d03800640584400128087cfbd0000d0855e9a805c001edc7b28004e1b056c00a006e0dc001808014b70e9874804a08086170098d8806a10000c50248648054080011b03acbc801a2bfe2800e40800c0b07c360800a2cc55c0048,
  0x250f800080802cad00dac8802a08001330184ac80720801afb008860844a0800469096b5c806c08005030255bc80ca2720a00008080399b009fb0819808082b100526080ba08142b1002d448078080800b01157c80107c3e5400120802e7901c39880323a1e9c001048270c0042051090004e0810efb00507c80240800347061adc805a05ca18003c02f5e000084c1110024c92af680030609a480034053bb0003208002cf00698c800a2bf72800122eaea4001408002d7006994800a08006f70b5db8803c080009508003c70241e1032c080a18700089883e80803d4301c458801e34bcb40012d92a6800720806949008f1c801a043b80007c11dfd8001a266224000a25914000501ac860021c08080ff0008188010082c13b0000d8801204740c0014023fcc00460800119011310800231001c00580809ce9000774802608017630043d08018,
  0x8095e3000eb8805c080055104be80804603a0ec004208000c108001f7013291001206bd9c00060395400230080c27700382080880801a3501653081580801d7100eaa080e40808923009568830008c8c6f00002880a00800b5d013038802a08110c30001bc80320a4ae00010080002923754080020821db700044c807c080033b014484819a08029ed0159b0806a08038dd036ccc800217c798004608212150000fc8006037da000200806e9f00dde080181447300028080001d2cd7e08006080e431001a048020dc0f04005208001512d32d08038a39a8001c002fa0001b0080010d080049d010c21003209ae23d00001484cc080a11b00aaf4802a080002f055b90800203383c00be03915000560802f7500421c8004080044f00ae0c801a08008bf15e42880540802fdb0587c08006b33e4c00241229a40010080860900369c804e74b770000e29af14003466146400063a6ce0000208007451b19fc803a,
  0x390abc028e0802bf301a20880123c3b34006c02f45400660802735000db080081901e000480800cf70014908034b7d7580006080316d000bf4805c56b4240096080610f002948800c08001670554e08064170ad8001a080005902f6fc80be08003b9004308802013650800240804bdf0003e0801e08002ef0718ac800c08007b5542cd480960800de729bc60802a08002b308005cb0092fd000a080002f054528809e2342a4002a83fff800b408014b100cf40800c0800c95209468801e08018ad000af48036030b8002be324ac40282208d00020a08045770021c48058022404003202ff4800a20cde22300000480040803d79030b34800c080060d86937c80844d24f400087b505c01428aeec800f202ab8c00361f958800340800161025260805452c96800060806ac10006cc80360800e171f3500808a08044bd00decc8012089d7030000788008080042704e7588040,
  0x34c84000c3ed85c000446f74c00c208028f70a9af080a2027efc02880206cc017e3dc7a0005029f6800192c9541c000c01bb2c00be080299b0010388008080545301a168800c548a200010080007111e6808086080d7cb000134801c0800de74b1494807e08004430039c08018048ab0001e08565150001bc803808002ab080030100c3c5006a514170001a62b5ec001c080188500420c80780989dc03060800d131d4108812e01b0c400cc33185c0196080136900187880240b1e40008c7705d801a4080377f0164e081f20801669004f6c802adb17f8003402dfc000380392900018080328d00f8e0803c145bc8005808009a90035e880261910e40036048f4000280628b0000808004d5015fe08004334608003004f758001202736c0030d17084005c0801147114bbc80fa100000b6afab8841a,
  0x898b2b00002c809c080052f0092e4802a080015d76e710803408000e508002bd01c849004e09720c003e2d2bd0003a32e3bc003c1c99a4000c082149f00078c805a2ab29800140a8cd0001c0803103048198800c0e4720008008000ef0474a0800c08058f100897881720801edd153084808a02139000e0080509301921080640800119c396a8858840459801a434a2b000e00800565003010803a080074f0035648006062550005608001670414dc802208000e305b800803ca375380018080002f0b3a48809e080178d00f7e4804801d7dc0010d6d604003c081b7c700051c80020895d00078080059f85fc00800c080116f0025188048081db79000658803c082be05000220801e08333370000ac806a08009fd729cf080300806475004710805008008c3027d90804201c7bc003013900400420293f800340800dff07170080c808522a700023080b209b9c0500000c80ba080055708da0880c2,
  0x74e14003008150f100240c800c93c7a4000e0801f4b025b58806049c5c8001e08011a7079144803a08003710800455017b69013203200400a80e38d40048080a6030042b480620561e00010055d4000140e2b6800165bc6ec00668855a00020080963500d820808204f1ac00fe2c2420015656f39c03160801de10ceb0880da0844cb700019481c80fab640042080134f2a4540805409c6e8005e28b7ec00020800a81004fd881a408008412fedb0802aae0f7c00120800db7280c5880760aa52c0006093660004e085a13d00027c80021e1d00003003cca0003408001c917bc38806cbdea60004e69ad34001808010f30a6ca4803651bcb80024080052fae19208024080002908001616017890026080467900084486960800bdd895e20807c08007450204788194082635f00080080060802911001a6c8040080122900e79c804803a4340044,
  0x5998d4002402cd24000e04f4c80024082bac900017080bab4b4bc001020b50c004486dab4003c2e684400840432ec0028045ccc06200805e2100061c802e1a5ae8001e030b040038080021d00add4802a033a7801000863b801885d7528003c080006d024220804871f630000c080015108006c500ad390054b7eb30006408001618582b8800e08f7d8300004c808a01fd3800540fc8900010c7fdd0002a08033790161dc8012469128002c080037304f9008022091d761000024805a06aff800cc032a30003e01c274009c08020b901741c8040080032b023c7c817005f86c00de0800089097a60805e08004bd0048b480a2082f55b0005a08048080017f009cf081d608001df0087f482b20800bb7003400816608079d50096b4803e482908006c08003550803e080363675bc002208038410021f08006081485b000144809c,
  0x80008934b4b08066080004f03d82480e408004090360cc80660359d000fc0bcaa8031408002931793508004b5bd38003675ea6c00020800c610915c880a2081d86f00031480a2080078d0033b08094085bad70000a8821801a3f801560823aad00006480403c6bf40018584064002a080052f0b5e7880020800a67001bd4802e080afab0004c8804ab733d400484a9c54006a080089f00e3d0802a0815ad500015c801a080038b03c0e880240810c5b001fa08040087f60005408a50290000488020080f92500017881e0080002b08002413f3ad9000a080518900abfc80380800f6b004c7c804808003cb79dcbc8268384e6400d452d744005e080703900567080da634ce4003a082f551000078804e080025197b09c800c08000ef04a04c8084080035b170cc4815206b4b802bc01a6d00008080030132f720804c08280d30006d8804e08034bb00a1c480a808004cdd63c74800e080082100310080540701f8005e,
  0x82b18008a080009708000fb01ca6500e008002b374ddac80c00800e1d113854804e09e8a8003008006533df298805adc8aac00be08006ad0df90880480811b550001c88024081eb5f000330804a080010d0fbbc4816808297c00a80cf56c00040803f410447e480620483d004e008407bf000370801c080134f0020b8803602397c002abe19e8002c7b4d20002e03a914001e08008bd008b08806cb29b9000ba1abf5c001e0815b23000600802408050c900c9788014141bf0000a080035902994c80380802bbd000eec8016536460003c08028bb03ac6880b408000c702190080d804c830000c08012cd010ab8800c08000c1020fa0801a080022301249c8084080010d10561c80ee080024101300880aa080cfc50005ec8022030630001e08020651305b4803ea8fdd8001c08001152a8580802008006d32ec1c0803cd42f58005808727a30000d8800208001a5008c84801c0811bdf00105c8006,
  0x81e83b00018080180814075000570801a02873c006a183dc800aa0802519021cdc81ae06385800fe080028101ae0481f20805deb0074d88210110828003c11d6e000580800f2500795080968639dc003e0ce6a8005808026050199f8801a080045da6309480121774c0000c080224f00ec48805e0811abf00015c802a080035b00aa288002080661d001f9c8106080002f0800059051eb901ee087fa3b00001c80040858dab0002c4809c0802b6f00060c804208b6221000018808a08002c5016c8c826a08013f31f3b0081da1fa85c0012081a34b002298805c24fad0002408398270000c88058080244d0118f8804a251a04017e08007b54b490882ca41da4400142bc42c003c080013d00ead4802a080881900302080b20319ec004a08006a1005048800c08a8e9f0000b080e4cebbc8002a080102500478480121077d0002808003cb00edc080020800b9b01fb8c80180800821366cac80c0c14fbc0082,
  0x810e0700463880560801f97005e94800a0800fd90216a8802c8db660001e2bd7440096080249b0013588046080040701644c801217527800120839ddb00015c805408829eb00002480bc080029305936c80ee0800a3900400880b0081f16f0000888090080016100c80880160800727003e1c812e0800fe92176a080100800373011640804207421402e2084815b000048817408044fb00abf0806008003ad0fb8b0800203d4fc00480800d13002b2480960804fdb00211080be0811a950005c480902335a4016e8ff178003808006fb0828e8801205f824001667f36800c008001070800161015949005a01ea7400929c908000428c86dc000403024c001808005091d0ba4809e0800b93004df8813603fa5c006e3064c00084080085901bfe880300815cd70006688072761b7c0274080166900e9dc803208009d904a0c88198021958001c2094c000061da6e4002c1bace4002e,
  0xc7a5c00240805bb100052480843ed58c002209586cf000018802c08002f500cb00802a858784000a037668004a080127102d934801803a954013604849800e6080bd0d00043c80de08005936a41e082c40801597001208802e0c264c00120801549006a3880420800a3104869c8020082acad00017c805208163db00027080260808c39008bc482ca080033d00a43081540800e6b1d6f8880720807dfb012c9c8056d054d80004080875900f7b0806604a22c0002080016100da80804e1e689c00160803bcb068298800c0802ff9000f60801e1d3de4000e0803d19006128802a08002bd0103248034089034000c08125ad00036c80cc085d39d00018c80540ee4dc006e08038470005a8805a019f94004608004d5003438812010b0a800ae312a4402cc08227d500033480de020108024c083257b000190801c0801b6500ba48804a9ed214001008001b7020c94801a080163d154c90801c,
  0x80511700a518801e080045d00606c80422dd278002a08013ed0017f4802a08073df006e4080900802af101b5a080068d7ddc000608071ef01a65880180800bc30280688134057b3000fa08010c906acbc863e1c25000046028adc002a080006704dd60800c25ef78002437b54000027ffccc004e0801087044a20801c625ba8001a0351a400d208015bb026ff0801208af3730000a4801e0667d000100800137041c10800c08005810eb1b88018080003b10ebe88030080739f00100880060809743000d2c8054080157d032bd4800208006491fdef08054031a48006608003590046b480220815fd30007c8806c153a2000ba08010b1001134802409066c00ce09b618036aaf3224034e075fa800900802195091ae8806c0e3d60006e0cdb6a5000004800a080095fc89910809808004d5009ac0813208055630004c4804849c8c40078b6456c004c081833d00015c802c,
  0x3308a00138080161b2a2970808066ecb0006a0809aeb004a7c844008001bb0221d4828c1e4764004208006833f2a0080300aeae0003808050a1000650805e0dfaf4001821a914005a1d26b000480828b2f000900801ade1d2c00720803a15014df8802229c04c002c6e726c004c0c6abc00320ebf30011a080061f00382c80dc082794000c033e4c002a0be2d80014cd4b7000400b859000140800959204ea880487c65c8000c0803a5b00fe80800c10000478371a8800605864c006c08001c9080052900ee3d01bc0801615000c04844804b864018809f4963000014817405510c00064513b8003c080009505dd00800c08039dd072448800c4e623000160830af30002dc801208006d910c68080120826a400080803f6500407c8040131394009222b6f8003c0800b4700b4108010080969d0001b080807c46300034,
  0x8186b30002cc80100800c0b00459c800263fec8002e0800e6b046f5c80240802c39018ce4804e7403280038080426100ef08801808ff7800100e9658014c082a95f000230802208000d30120cc8018113fc400360801d99000bd0802a323454005a09e4d800e0027818001608000b508002f90966cd001e0807a57000960801e03f87c001e81a7b800120809a550004a4802071b13c012608003a1c70b6880220800151080024b01218d056037dc44005808001011a781c8030860c04002a08001850800287010e31004228c7dc002a07eb58005ca1ae80006608003f1008864801808021b30510bc819e25c9280030215548003a567474011003eb34002808001991b473480440465940010080198100c6e480f80949a8500003480a20fd2f80054198f8000040807180008081fe1d000938801c0a7bb000481031a0006e080006704255480b2,
  0x830f950002c0808a08009433190cc80820855a950000a88012080006b080011509f5c5018e0808699000f6882bc091341700003080060311f4002408009fd0288fc804e07b180002a02eaf4000e0815a570005308030080032968ca5080481fc22000d6080006708000c7057a2d000c08138ef00396c803e0ba16000280227100098080534702b5a080885a9330026008060d900155080a20800b1b001d24805810e1d400320805077033f588006081fcd50000ac810c080e761000c84804802f7cc00da080422f00157080ca081c049000c5480060800e57024f90804803456000e408233dd000078802a23735401ec08a8ce900002480cc07c80c002a08002d70800655008341003e08023d5000e6c80240fea1c002a080015b010e28800c116c90008ab584fc005805d2ac0002081e763000de8800c084a90300007081560deaf40274042894006e02b94002f4b1021800c008004430b7e088036,
  0x23e25000460800329014bec800c08029d500365480740801697009e0c80540804133000fa4809c08028510490fc80e808058ff00504c814a08006790112e0805008011813f230083720b9af4015c0810ad7000bfc80e20801543011e20824808490330000b080060801381012de480180309ac00100813f6900024c80422211f000120d0f44000c0271ec000682a988004808013c300f888806e01db9400420802b33007118802e0684b4000608051e302ab708018080055701e420804a10001a300b9248084080078b0846ac8028078e4c009e082f15b00009881360808911012d5c859c8ee494001c0801a0500a50c8014080924700082c800609bf0800ac1d99d0002c080377505f978801c080059500aec0806c080002f0502f8802008012b50544a8800606004c0018080630d004474801c01c1c40008b03374002808001df9c3f84804808017e100189c80901d99dc00061f8588002c,
  0x800be105a39480602d713c00b8ce4d8c006e0801faf01dca881d208005cb00ef7c803e090c4d70000288016081069f0008f4800c08013570026dc80380816d8d0001f4802a148ae00024159e48009008020e3020a98814808000b308000c1083659016805179801da46d094006c53c31c005c08020630024d480466f463800ea0801b2f004b2480de0800419188aa88014048350001e0800ddb00d96c80a8080a24d00118c80be79f3c802400814f810015d8806208009fd006754802a080092f00517080780547c0007e3970c4001c08106d900020480207f1b9c003026be9400288eb24c03a408118cf000ab480c60a7ee800a008001a3080033d0140890006039d7400241645a400201734c40010080139f1da1a4800e0801223160b3880843db5f0000639b5ac00480800b030024ec80480881ac700001c800406a86c003e0800b89048800800a075954003e,
  0xc670c001c08016ed001be4802c080cc9b0034fc803608007ed003ad880100804603005928800ec2ea440054081e33500096480101db2840024080187f011e4480120801073005298806c080748d000a508008998b4000a2080003d04694c800a08071ad000618801208002650236ac8002742ac000640801aff123e28808c0807a000fa0800a9f0222cc80a808087dd002cdc8194292b44019214b5b001f0080028d622d70813e0805ed900045c80c8081edbd0000a4805e080028301fc68803c6b86b000381a894000ac08007c3d39848800c044cd000327b8ce4001e48f1d000dc081075d0015d88038071dc8002e0801da51457ac805431ce9c0002080036d440c00803408003470171488038d3b208010801cd48002e61629c006008002396eb8fc8012081cc0d0001088060d891f8002a0806983006dec802603cfe800d6029334009808262bb00031c80e4,
  0x2d5f340032278390007e08d7b400a0081adc70017dc809eae041800940802cb7063150806608047fb002afc8002081d8eb0003a0801008035e70030c08018080024108fa3080ec0803eb900c0f880300800517026618800c04894000340229c800020803cb500c994800608000d33793a8802208000df080028701c6bd003222d5a0007e01bc74037804c87c023236a0b0003008003553f9f9080240803bd100cd6880745bbbc00124049d8801a633bb64005a080042d005b58819e0bf6ec000a07c668002c05ae50002e089c295000024803202393000228b1f34001208005cb076818802005e058000a117144009c01d28c004803e3dc0002148978002e5b6eb4000c080064d00729c80087c82e400a657d8a800f80805b010017c8878c0800ef90043708040080300d02e2f0800608003df00e3c48006080a6910052f88002,
  0x1a31c022a0cabb8031603df8c00020323780004080629f000270802aab156c002608002a502df7080065d8024000a025d70002461e018002c03bcb0002408096e50110a8803616b49c00600886927000064821693a8d00118081774f0017408030be152000120801105004d1c807a0802f45002978800a27fd74004e0804c0f0009d88096aba3ec004a520a6800223e90dc010a070f0001900802ed3006ba0818e622a9c003c085c6d70000348100080f8a10000fc8006080ed7900084080360257dc00360801c73002ad8800c080038b022b308062080943f0006ac80820800833001b78808c08003d1005e90808808069d30085e0802008002571ea8208018238f1001a20800481004a94805608005cbb18b00807c9405a804261a973c0026080059f3a5cb0802a08016a901f7bc8042069848000c080114501a080807007c8600036,
  0x800617002bd48044155f14001608002d70107e8800e3628cc01360800fa7078900806e0801de1001724816601b2e80008bb8b680022080d2470006b480545a1b54000e345f4000580800773002a3080480802b7b000900800c1d7af8001a08000f103963485340d1c8c03e403dab4000c0800cbb02d6f480120800b6500213880166a77b4003e08fc3d300002080280800b03007b308008d22e4000220f6bf4008a08852fd00004880240800a7f10a6a080060800d210260dc800e08008f5137548803408150c10002d0805453a79800121fa2ec002a080260f00d65080120b3f94001a080710500e6f880288b9848001e080017f00dd94800c0813c7b000384804809ac440042080205100126080ec453c08003601baf4004609bd3000900800e9b001110807408005d100d5f88022079bcc002408013c3003ce480a2082f893000168805c165c8002c2,
  0x502b9c004e0840ccf000258805a092c95f00003c80c808038ff051964805a05578000704d982000120800a8b011e2c803008075eb0001ec801a08000a30800295066b09001c08004e10a5c9080fc236cb80056080161b00157c8018080a7c003a08001b7080026501f9f9000c080654b0125d080121187f4000208010c10425f8812c0800373024890809a6e9eec005029461c00429e6c4801e09e36d8046e08002ab1ad89c816828a7c4000a08443f5000198800e080022304570c80160800f1700a6508008080010d08001d307b6e100ee0801867198d2c803c0893ca300003c80c606b340000c08000b5013c68801e080010d080024b04932d0032043328002208069970004d4805402a324000c080098f007224800e080123708cb4880a608002bd0ec43c8036658cb0003c0389e800441e4cd0020a04c9cc0094046b0c0042080350900f51080384800002a1f1a6c024b538f800a008c4d8001e,
  0x3d9188003c191b5000d80800f2514d66080ea0871f2900015c804a081b0e30000f8806a08007e1408f54800e0821f730001888042036d34007e80cc08001c26d1500066080285b038e8c800e0804e8b006f5882100a5de2d000008810e080d37500499c837c5c471400080808c53000d6480460805ced020fe880800819fb10002a8807c20f8e0001ace3e8400c09d75040028082199700062480260a9790000c0807033013148814208002391bd31480066b7b28002605ded4000a28a838000c08000fb080010f02be31002abfdd5c002608000651238b0801e094b3c70000148064080d5fb0077c4817c0937f41000014808261e81000c0302d30026c0ba8c8027c0800115219c4082280418700018081066d0001c0800408000590800139068fb9005c08003b901cc00806404a718004a08c8dd300004c8054080adc30003bc8016080049d004650800c08275ef000a9880a2222e7c0030,
  0x7a3b9c0052238818007a080631d000a9c80523087f0003c09f3ef1000018801a06bb3400c00805b1f0004fc8024083b483000494807e080c0d9006da080420803ba701b4f4800c47bc3400580806d310166d48012cc4d70002a080f107002814803c2e89fc00260afad97000008806608000d30443a481201d183c000608001a30319408010081b4190001e0800e0b902c00c45b3bb400860800cf10031d08060080017b0543d08022080fc6d00216c800e0362f00078503ce00096080005908005570845d5019c4d4b1c00ae1840e0001408014bd142cb8808a02d284001c08518e900003c8032361f2802140800097080025f024f6104f40800e95001018801c0801f67010c80800208003a103f2b480220802fed006138804408018c70020f0801e0952fc007808002e300d24c802e09f16800560813b0b0002b4802808008c3094c748006080006522d7608096ccc2ac000c158ea4002a,
  0xb5a440040947a54009242ecb0000a16e27c0012031a5800440ead30001846f5e000460800c890b097c80380801d1b050c44801e0800257026b88801208ee74008418b0b4001208132af00024880fa080065526760c81d0065e1c01f249cd2001ec0800f53034fd88052086af73000084822a08000c5d5f8b080ae01d6ec00b208000254b447080142c1758001c08010c10187b08006080059500354c803007517400020800617a2a3c0801e0800ffd06b5848046080184d000b2880900801cb70439c8802a08000c708000d30b5dc501a6080017b01e1588024180eb0000608015f7000b8480ee0800ddb005688800c0800b1b010410804e0661440014026434005a080c905001c2880460801a2d00170481c83d50b404148e3d940012080a44d0002d0802a08003f1116cac80a808000e308001370c3ec5005408005bf79fecc803208002c54965e080400804be9016320801a0d37e40090,
  0x8b0c1d00003c80260897ba1000020802a0803f3b00044c84728550d800240838e0000e08003d10379cc801608006f732d138803e03746c003a022128004e08002ab62d954803e59b19000ca15d3d400780ad754020a0801edd00097880ea1167cc00a20800649005be0800e9b302c009c099844f000014807803d8c4006608078970021b08042080da5900065c801e107bd00024080020b094858801808c18670000888064080085f00f9f080a4167728001208000f1020a1c8016db2f88001e1fb2dc006209d6e80370b19e28006608072a300087c8050080128f01c5ec8024080139300dc3480700801ab90057e4804e083c52f0000a8806e0800f29001e74801e08071150019d080180810d21000ca08034025ba80122081503d00041c804e6436e8005a039bb4000c080595d0061ac802846743c005a080e1970009188060080422f014d48800e046174003c,
  0x4778400ae080013d2de3408006057f6c001e0c0918007a043d0c005808001a313cf2c8026031528000a080016738f33480d816719c014608070750002088078060ec8013e17698c000a02cc88006e08004070830d4804c54d97400540b8a7c0036093bce5000030800608050c9002e1480244f78d40060080016f7e4a64802a0801df500091880241da1800014c994580016095a9c005c08030cb020f3c803a08008db08700080120803b71014814803e1122e00004348fa805e4080098516015080f0080e4f5004df08010080037308007550051f1004223b40400120800fbb0832c8809647522400b6080d71100011081f8081857b0002e08088197e500006080040f062dcc804e08001f7057d68800c39df50000204783c001e56aaf0000a0815ccd0009fc80240820ec300006c8018080266500063c8026080007102609880180a77007000008802e,
  0x494e800060801f0d00654c80380800b29484fcc801c549d8c001a0800c25428d708022080033d093804807818707400a40265f4000c080a057000634808808000b3080023b14940d00660800b3f00cfc084c41c5a88000c1821a0004208d0f401480809e270002c4803e08001b108004c102675100840801e4f014798800a080283d0069548030065f7c00260800655084fe88024bc3f00018408129dd0002e881400805c1d01cfa8800c230f200024084b17f0000c880b8029808001e080ac7f000594800e080068300769080d60804c9301215c8006080186700856880560ecb3c001c0803d730528e480620a4ab00028026160007a080044398e26480667710e00010080463300654080482dc9f00048371ca00008080138b01cd5084384f702002280800199076130801c339c18002408092470044d080328dbbb40040080048b0041f480265f866000160802ec304449c806c,
  0x80006102580080026401b4002e08266f500006080aa090a89100003480660827f35000280800a04e87c004e3c099001b8080771b0050e080cc084ee0f0000f881900801b83063618812c0800a8501f89080b408023d5069df880480202f8001208d4f4d00006c8048539994010402b904017209f348013208000fb065ff48014cdc1d400160800e093c900080020908ec001e089ec000f057a5e0000a08001cf022be48060080efad00012c8026361c400018095e135000010801c032f2800202e70180024080035b00475080541af40800ee8623ec03140800c4102ec6481b0080059568e8a4800c0801edd0a61ec801c08000352e296c801808005cb00309c8038080064900274c802a08008c3036280802e0907b9f00005480ba080283105ea70815821aa00009a08001910098f4803e08035c3003a9080ea08057b500269c806409b70c00b0080239500718c80220800d811b65d0803c,
  0x806b39000a14803c06255c02e40808af500b0cc80e43e804c0028080309101173c8038080403105a28c8010081f313000fb48032020a80000a08021130fc33c8032406618007c05de100078080b983000720800e024bd4001608000490323e8805491263000122f8e0c0056080ed6b0053e08082172b24010e08001d303e040803e0800337b962fc80d613e1980008082d977000958801e080770500647c809608affed00002080ee2110ec0158080045d00c8cc807e081f4bd00048880ac08004690824408084021f18003c0372c000420800095d5ef1c800e8039e0002e0800dab00c60c803208034a5002260808e64863c01aa080067f0075f0824e04b8b4000a0219c0005018f5e0003c0291e800102d21a800565ce2ac00dc12e01c02000801ddb0b8e4c815064ddc4004c08032cf002a9c805608005d501fcc08046042fcc005a,
  0x807a1b000300807e02cb2c008a02cdf000c0080078d00bfd08032080060d00c3a48010052fbc004a099e3800b208c339500009c80060802ac5002ef88002029cd4008a0800313005e9080f008007c900c550800408017a5009ac8809808bdc80010407dd80008061c58004608055a902627480de08002a110f2c0802617f3ec005a02cd400022136464050a08001f34c4a4880c0080fd55000a08802c0800bcb61d170801808002b300f7a0803002558000940801db300f0d88020080017507d578801c08006a3002a608048849f90000e08ef6e700003480040803be303b01c808608ebac500002080345c0bf8002c08055b700d4e08034080c7e100985880b40801b591c8f908018080073706db6082060818ed7000484812001eba40036080134315d28880068098dc008408a1dc006402717401c242e77800300800107080079f0145c900b6080654b0024d480120800e170d1b788046,
  0x9219c002408005d144430c8054055e6c005008003b9086a64808a080009d08000a763a8d100049c2da8010206fa44020aa3227001d40eaeb804e2026e24002a2008700040080364f034f508096080c013002e44801a76fc30003c08005f30031288012080cc8900236c800c088d169000094802208093950002b8806805c5280094080037711ac60802008a66310000e0802a08367af00016c80460806b110145808012080057740050c801a080ac5b0001e8800c038770001c949a28003c08009f500f060803e08022e5003e6c8004305c7c00260800be1020d10806a08137c50004a4800219ff2800fa0800fe901523480308874fc000e08161a100261880120c9d4c01020800065035ba08432080b40d0004f4828208017cb00cf98805e0be32c001e080035f18dd40806e08000c7064414804608156d7001c68803c29b920004808005571837b0800208001f73d0dfc8078080c03100092c802e,
  0x805a9d0007408028080091d0054f0832a080110b044b8c801a080042502ba488652080006b10e17480c00443f4000ec99058003a1e1c1400140802e9d0073cc801e08219b5000430800c01c258000408000890dee10804a0c472a7000004800640f030003c32ded8002a0af83400360801ad5086c78803a1a5ddc003e323768005808035dd0406988012080145900120c80c2080037709823080403eecb000e0062fb0001206cfd4003a08036ad05e78880240800b112ccd90800e04e9640022b3ddb0005c1b27580402080016f1a2ffc835a080059362d820802e0802b69000aa48068080645d003ea4802408001f3007acc801008018d7001fa4801208012af007ed8805c073af000cc0381b8009a0800b2d02a48c800c211a4c001e08000df0928b0801e08003e52c3d3c80186ee944009e0800aab082fd8803a0814bb70008ac80440800b030020ec806608065b90003208016,
  0x14930800580806d39002958800c3bdc60004801f6b00026080019100e3bc80160bf9e80032abc95c002a1589e0003c0815511000178801c08005bf003e70809e44032c01064d4cd802c420292001ec08004d50226f880fc08b7700024051a68001408008f5057da0804e0800d0f01b07480d8dcf68400782804bc002208015b501aca080360800e35002b74803805a3bc005a62e870000c0800ad906a9288036080046906337480940a6944009e0800ddb5f2378803008032ad004fe8800a92ec8c0038081c6210001ac801c432f3c006008d3fc000608007c90169808008268870001202998c0064080028104859480260800727b559b8806615e21c00180807091006c14806013450c004eaba520006008022670008e0801e0bff5fb00000480304eff7c001e3394a8001208136f1000104800c080044900a0048066,
  0x8006ad025f1481460854efb00006880220800709030b7c8012080001d0e23b0803c0808551000258844408008530065d084080800b152a10e08012777cb40002081c2170000e8803a0801f75064824803e0801b7f065d28800a080187d02eee480080802a830a4c748048449d0400220981f000021e503c002a0af30ed000008803c08001cd0a9780803a08000d301fdc480080800c958c39fc80240803ffd00576480180a1e0c0024031414006008006bb0192bc801e021ac000160ad34c001408aa6e300002c826e459d50028a08032d1001a44801e0803df300b6c0803a1729a400140cd69b9000004815604296801a4090c841000010819e73f91c004824dc54001c0800209011dcc801a08002a5146cd880060800da300a4ec8016d51440008405e3c8006c08016330046e0808001fd6000040802e2d0021a88074080194900749080160801cb50203f4801e080051501ab68806c08001cd060bd08104,
  0x8013811de45880260d310c038a080387100177882b20217c400a838ed2c00acc09f6c001a176c18002a0800047094bbc80be080092f0019f880300800e8f00d7288044080023300e360802808003971df250800e0818b350005cc800a08004817b6360802618b884000a0801e170492008020293fc0007e0806ac9007b2c804608001f7008dd8805408040db0152d08084070ae8004e08001a311ed94804231222800740800985023980c0420238fc0012080221b063388806a911a0c00c808007f70a47948042080038b0108b0803a457d1c01763fafd000580801ec504bd20825a028c9c02c8051ce401700801c2d07d114808a266f38003c08002ab0183d080703155d0003808009590084a08042080243d0ebbec801c080003b0aa82c801e0802905001488801401c4c0001207617400044dbe0c005a5d7fe0003808327310007d080ac080004f224aa8805a,
  0x801391004100801e1c783400524b38a000300800ec30012c080507d636000280d6dd000360515dc00a408017bf0051c4800c083eeaf000064804e42cc08002e08009f702a5f4808c0801445010754804208002691459108250022d10003208020b9034d9c804e204b30003408002dda053d88002178c040090080022d87bfec80ca080480b028b90801408004c712d0b8801c08003d10653d080cc0801ea1007fc88230081529500033883a203fadc000a08000890a5600806c080146b10cae8803c08021850220b08026080223909d3ac800a080006b29b4d080500800a632c14f08004080043f0145988012060edc007808009858b761c80a40802b6f001084801c0800649068c64807e08000430800259126f19019a4ebb24002208005570048608080089964d0000a0810c07c908006808103db0024588070080169700e23880387e2f98000446c3e0000603708c000c8ca18c00de080009708002390409810024,
  0x80030500691c80d83108bc01120801dd70011b8801a0d56740004080a2950004d48038080d5130032b480a20800dfd007bc8801e036884004820846c00281e4e540008af3de400160801f970049808006083548900012c8090080082357a14c8026025ef800060821ea50004fc804c79d4e4008a0884d001e608753403068a49c80060080d1d500202880de08001c108002ef00d14d01ec037cd400ba0807baf000d5080600811db50007b08038080794b005c808028043ad0005001ecd0009008b93650000708018080aabf0027408034080195b1353a8800e080035b080044900ad9d0018081dda1000484803608009ef00c8608006080a8e50003c4802a0800cc700e9c0808403c2d800061c62640096080244d00a48080060b4be4006a0809f0500f960806ec3f9ec002808018c709b2bc801e024f1800208e00e800f00800a8500365882c8083ee37000198830008023270963d88044,
  0x800aed00189480127dd0a000060800593005c0c800408003290c5cac8060080316700957c801a09d2ae30000088058032cb8001408025970029c0800608035d5002c2c804808001c1009fc480b2bc6f4001a00800cf7008380812608032cb001a1480b8083953300039c80268061c8002208192110020ac80aa0fcbe000426e4754007008038650058ec81e2c0918801180806ebf001008809e24a99c020a08003553b34888006080715f000d34800a65155800260b077400040585240012b3c220004e0812fcd0015fc8036087f480008080071301eb68806608004551fdfbc806c08005db610f1c803cdd7b24006446c38c00e401cbfc0158080098f008dbc813c08000df08000e301f53d0006080f071003378803208099170003c480100797ac00789e1204000e080060d016688802e0d2294004e08121d50003608048023af0024e707f9c00700711fc023c,
  0x845025000314803008029210e2edc803a0800cbb145290801a082a0f70008ec80720c25e80040080811d001f9881aa5ba64c024675cb2804820809cbf0015ac807e08001190de9b880c0080f42100050880284dfc5800123eba340002080146b013a80804c080227f003f18802008004fd00c5f88046081e0d30001a4802a52ebb8003808008e9111f888036103a54002808001cd275e74802a35c4480008058cd8001608002f9133f1480328ee358004e2ed24c005a08044a5003b08800608003a9003f0480661c868000160599c40008060ff4000a080033508caf087eca04fb800840801ac9103830800201a6b4004e080132d008e30803008ca70002e08020a10bd804805632d728007c0800c4102f97080f0026910002c08006410025d8800c08000e53a340080f00801a3f1014e0800c080aa710006f880640809ab700e1c080140b0cc1f000008802808082bd00a7e88002,
  0x513d9c026208121210007208174045df8007208002e300aaf480a808002950cd19483f208c560002e255e34003e080050b19f7a88016080166d0083c480061672b00014b1ad080024080521f015f20801e6f2fa4001e49a578001e0eedd4001e0310f0000a27f87c00240802acd03c92480080834e290000a48034080009d017afc803608004ff00831080140803a5b006868800a0800a991c07c48018080b0e1002784802a0800d01046b9080320800dc93b351c805208499250001388044080098f005320809005d2c0006008009a9001900809a02ad2c06783e225402e20807f33000378800212ecec00460800251080044f008779005408515ab000120801a081b1550011e480180804f8100f7ac803c05f324001808227a70003dc800c08001df0778e4803407cb9c004227e2b0001a0801e13022bf480040806917015564800601d5980026094ea400242003cc0018,
  0x801b5502f27480120888300006a0da9c00aa08000430fec308018c3f3a0001ea40084001047badc00ba080384b0110d0801e080006536216c8008086f93d0000c48018086d8bf0000448030080006d08000d305623500dcb9975400084c3504000608000c51596a0802e0817a4004a0bf0f00006080849500a0b4805a06559000723fbaf4004e21cf1002aa0830bf90003e4831a439a7800a2196054003c08000f10143fc8072527c48003007cf1800100c5bc800d49ac9a0009a058af4010e081f9e50002108030080477102a4b0809808000650800119b6138100040800c2f0069a880b40805527010b908036080382101904480020805f63009b6080580809ea1003ff0800226279c00060325a0004008c12d30000608024024888000808028d500069880180800167029eb8804801f3a800300800935003a58800a1d63f4003ea07f3801da,
  0x99300f00001c805e0a356000085e91b0001ea76534009a149820007e0800e4b00137480360486d801ca0863fe50000c480d20800f4303704081d208063c101713c8018080028d2a396c801a0803fcd0043e880e808054a900511880120804c1b009e4c802a080010101c2f0801808004bd029c4080325e02c4034e0802f450053c081c60806f0d0162cc80240800737274e6c8062246bd80006077e64004c0807a69008d548030182ea4003e080aa8d001478802a0806dc100397c806a0327000090080082100afe080840b4df8002408000e9011a30809808006078fede080128dc9440012080b17f0025888022098d50b000024804e0800281005a78c0c00802303127038800c1000049042c608150080004f0800065da3401001808001a308002e7049a11009c08089570002588036085c0410001ec80080800f5b09e12c802a08001fd00fb9880b41bd4e006161f44fc01868236f8001a096a24001608002930cece8805a,
  0xb867ac000c080581500066c803208000d3029a80804c08022b7079d88804e08825d10000248066b31780005008643fd0000a0805e08074b700c384803c21fd5c004208004b1063a3880021a341c001e0800ad9005c38824c0834ed3000050804008000a72137b08006040ac401160801d3f021568805a2643ac00ca0801fa512b9708012369a14005c08011ef003dcc8004808ddc000808001fd0147f4809c05d434004c08000bf08000c10a44b5005408086d70005f48024085ff1500024c801a0350980078081a357000848808208003550079a4803c0800cf100120c806e080040902b66083226d887c0042080a45700d2d8803c04cb600090080bc8f000240805a080011b0421a4847608006cd05476081080923f0003673c484008a08003e500cfd0802808027ef014640802c1000059047a08804608024cd0254dc8036031c50000643716c00243999b40008044cec000a2d5508006e,
  0x800d8500a7c08012023b0c002a08181f7000658800602a4540036080db850056f0800a01d78400563a3db00082025bfc0032024d8800040bdc60003003c240002085f8800090080033d1c81a080c408ccfbb000018800eb9a3dc001e0800d01018e80854c067088000aac7ebc007ec51e580014a2085000120e042c004608006b904e600800211b30400580800d55012f248098080242900ba7c804603273000b40800371009c188048035088003c08001fd0094e0800808380b1000050803a083ea370000fc8002199bc8001e08000e514350c817a080e747003338814a15ad5400d8958dec000a080019130ea90803602b074001e7b2ad8007e06dc74001808075a70002c4809c1f39bc003c0800a7bbc364c8042080a6bb008ef880360806037017e2c80120ba5580116080115926260480de26699003ca,
  0x1e308075628ebd40058078654000ebf8850009a080774b0009b480501500c4000408009c735277c805610000498151f8803c080a2d7000170802e3f4b240056080d2b3001a68802a08023f301b46c8010148fa400fc02a4a400140806d5d00efec801c27ad34003c8b8f3c000e08cff650000388064244980002442a93800420a360cf00000c800e09e725f00000880360801e4d0f952c801c08001610f2d3c80300341dc0024092926b00000c80e01c1f54001639c42000660801f970034ec8096085f01d000288812c22f8f001d4080031d201c788360080041b08695880c20634c4002808007cf1816bc801e271038000c080009701ab80802008021b500bd40808408079b7007e98808a080018d08005fb01982d0012080003505780080300e3ce0016c319c98009604857c0024044244002a06090000544a1c480054329d900038,
  0x81449500092480020806cf50010d0806a080e1c1006564807e5d93c0005004e0e0001e02935401200800b8933d55c802e080045d0102d880421d1f6c0012080055d504ea0803e08011c504c18c8012087ff37000100807e04ef4400d20800685003ee08022080f079004adc80d211c2f801200801f1b010428812215b38c0418750c0c001408058c700121480060478900028080056501b240805008058f100112080b23e979c008a027fd8008a085f3dd00008481080801a870153cc805608057470222c8801e08101f9001c1c805a08054e9000368802e0800191013a64803c0907dbf0000548014034f9c000428a934002008c1e0100008c800a54c9f00020082cc5100007080480834da100034080180829af50000b0800471d558005008008ad0246e8800cb11ff000420926e400ac01a184002a69462000aa2d397c000404d0dc00a250c580002c,
  0x80e2af004214808a162718016008c9ecf00001881280804fdb0041f8802a080de97005dac803a7d1f30022a131c7400641f23b400a2488d9000e003803000340800d5500eda8806813145800d00800425004098819a1bb43401ea2813d00012202ca4000e080411101157080a60981fc001e0809ce30004388036083ecef00006c8018084f9c00020800e6b16e5688012082dfbf000a5480180814a010000c4803a01f4a0001808005d108ca308080080429d023bd0808a799ba400dea25de001ba25af040056080040fca3280816c0927f8d000048822e345f0c002a51c34800140809527000290803017dd300012080030108004cf0064650046082529b000b40804a0824a4b00013c8004080019908be248092025600018008009eb00530080040800ae7005268800c0bb320001202fb14029c081c50d0003d4822601d628003208273470007e480a0,
  0x2cb4dc000208004a908005ad003279000c03e7a0001663e154006e1ce89800eab7e5fc0160397ac4019808004fd003edc81be08001e70136d88004085b835000090803808057af0020e081724f4154001204f7280056080080f010b5c80340801e2f013434804a486530007e08001c902c1dc803608acbd700003880120800161080030103f17d000c08001393d1df4800a095d7800540f19b0005c0c4018021472cab0008c0807e350073d8803008025cf0093f88064080079f003b1080682eb7a00004cee308000e1f709c00100807d390028bc807408008f9029f9c807c049a4c020409839402a8082be650000ac80240800b23019ce4800c0801f51004c6c8028080023300999c803e0801247003a58803a080e6ad001df4804e32f7a8015cd2f8d0002a080483d0007bc800e0802ab90286c0801809ef24b000010802e14466c00140ea5d400a60d3a400002,
  0x2844e002ec080e9330032e880600802a1d01156880780800dff003768803219497401c6671c280134444800000a0802e3903c5dc804408784a30000bc8036517f18006605e594006a0fba18003e22ede400160801d9f185e50803008049df0036f08030c596d0019a08017c904e50c800a14f2f800021c108400640801159040b24806002be84033008000d3080017b01806d006e0804393002f2080360801b4f002b6c80340801a3f186bf4806659d840001a080413b01022c82f2b00c2801d60802bbd01d0cc8028220cec0026080726700d520807c262db800060237e400180803fad0006b4804408009ef5b4ac4802a08016ed1826b080308e53b0002413f6d80090534d480066d77334008825092c013e090e18d00003080a401b8d8003408005cb00720081b205c05400ac08004e101f6bc808a080166f01f8f0801a9eaca40040,
  0xde1b0001808016b50016e0801802aff00048080599f002be080060800167930e7c8062080013d1a2ff0809c04f65800400823c950000d880542bff5001aa0814b4b000e94803607aaf0031e080062b0c81cc800e414658000a08075fb013adc805408078e5018b7c8098080406d002ddc801808056390074b4808a0c25b800c69cb40400b808024f70494dc8042a2ae18008c08018430622f0801e0805e2d023ec480583df1ac0024080230306672c81042d7b8c03000b23e4007e13632800840dc55000d6083131300024c80ba1aed700008022fa000be08a218100002480d808013ed00dcec806e688df80262028f2c008a0b9ac0001a095a6cf00001c800c0221140016085b2710000488062527f9c0046069ca8000c080064d23df60803805045000400801bd9002070803eaf025c003a08017bf03d80080b40803fe904dd48805c,
  0x4c19d00044022ee8003602ca44003a080187d0046388006addda4000c08028130021fc8078081a80d00030c8020039c14033649742801b4080208900762080e402296801bc0801e4f11da20804462d658000407e6f0001e08001c102759480b408056ad000e34809008003130869f481be08029830008f080600805cd100ebf080347433880038078fe8001e08018df01cb448004080007f1664dc804808002bd00ddc480120829411000900802010009d9006740805a0805a010002d480240aec2c0084081040b000e2c83ca080510b00b8c88032470f44000601bfb800640810fd900057080141492480016aa55b4002c12f04400180802c350a6c7c800a51a50000de0801615007bfc80c21b4e400004080273700aae880149867b001b0080119b0205d08082080205f009894803e08001670252d080de12656c003615ce68001699c1a40126,
  0x26ca5000a002c970001211af3c000c081437b00021c80969221880062085869900028480361450d802580b6ac801ce080107b0b68fc803c8a348400041ba4c400182f0b2c00f20809851006368802208011a704551c802a040ec0001e0800ef96262a48030d0671c00e608224bd0010488016080668900de6c801e0800727011df080080800923023b60800606c5cc000a0800bf5044640807808695090000308254082242d00039880c0101e4801720d56e4007e084178b0001c88024080003dd1e080801808002831e65108054080013d08001af0353890038080637d00d7f880222e290c002010dbac0018080660700785c807804bafc000a080013704f080801808000651e1e9080020807115000c1480c4021da402de044bb8025208214b500022c800a0845b11000450800602dc840008223c940012019eb000280801e491953c08020090c800028,
  0x80003d04bce4803208003c7017c78805e06f54c002c08045af00284c8046100908006e18802c007c5b44cc00300805ad3001b6c80e63deb18007808001a5036f38812a0895b6300006c808c080f25f00073c804608120370013808078080e9a100045081042a612802260800d8b0015e4800e08cc539000020836c039dd8000a7e2874000c08177dd00021c804e0800cc7003780803814bc10001e0b81cc001006c0fc009008cbc0b00006c803801de0c00940804b1f0036cc807e0800d69721b00801e0800a9f00651c801e08012d11e0d6880c696ddc400080803d0d04996c801e28b4f0023a080652f0007e48082083f48b0000788072080024b095dcc8018028a0400060f715800d202cf1c006051299400022f11f0002e16d8a400420800a992129d0803608019b506d80c80320800859d5620081740800e0900c9688246080015108001fd0da55500a608007130548408098,
  0x808909011b688020115328001209820c000c087900d0000dc800a083aa03000078800c080010f080044503cb7100f20800f59020dc480040806f530007d4803806efd400b40800ac14a9134802815641400e008003c704f00c800c0bdd6c030a0800a8b001e90801806480000260801543001edc802208002bd0aedb0801a0247ac01f608011d1017df0805a854acc013e080292302472081b6080064d01542c800c08003a900b874805a080122b0550c88026080075104c42480662794d0005808002b3080033700cf6100380e20d00054080095f0c95f88004080060d008d00801408010fd08c278802e08060230010bc805008043eb00079c80a208000d3015f68803603a8bc009a14617801ec080006102fb2082528c859c01fa0804bf10049e880fa08001c9080026b08280d000e0806731002998803c080bb1f000e00801869dbd000640928f8003c38dd50004a08035dd00452c8030086d4400de8397e0003a,
  0x43100002e08015671143b480200804e19001dec80782ea84c0022083b66f000570804a0e1b0c015a080024bcff8b88078080008908000c7033b89001e066aa400360812f170003f0801a08005a714146c8024095c3bf000014800a10914000c80813e7d000370801c080013d01e828802008000f10d6ad880043bc3d0001a0804c7f0097cc8022028d58005a080122900138c806808090b90007f480e208020fb0187b0800639176404a6080017b08001df06f749014408014990045d0810e05fc54002e0c67c8001408120df000410801606fc3c000608002690800a67005d190006126ffc007e07d730000808003f5012da0801e08b30f300001c802a0801f5102e9f080040800fd9025bd880680825915000308801008005990a7a788234162b100090043bf00032b6be34006c12b70401b680f1980046080c6cd0008dc8368022eac0118021444005495db1c0062131ab0004c,
  0x18ad54000a080101f3963c080060f0cfc00620a622b900001080a0080018508001c10ca231002a080030504bd44806c08029ed00f9cc801a32e490005e641ed4007a2406a000ba0965b40300083ac430000448004082b28b000684803c0801ebb08874c837a080079f0059788042039a8400668626a8002208006c5006534801408a39400d66b8a100128080401b011780806008068b1002e408012035dbc007c214344003285e14000163776c40012081683d000510806216321c00220a987800604ee418006608017330092c4801e06fde0001208007ed00740480c80800067080017561addd01de0354f002ca1544ac02960802f5700ee3081e408000e31b1008800e293fd4004615dc80000c08f1efd000018803c080b281001470805601e154001c08b3b7900006c8006469e000008094f3050000108034080089b054dc8801208001f3036fcc8032,
  0x332d3c00840801b4f00d854807a08016bd0015508012080103d001a54804608007cfa33a4080725330c4000e54cac000160b1d140002033610000a1352ac000803a08400a0080004f27cf548032081103b00075882e205c3cc012c08637030001648004869bd4004e07d028002a080233501edbc8050080100f12d36480300804de101bcec80ac03d944004205c89800ba080123703e7e480628bfd20019c374b9800365bb2640042100007120ca4880140801ecb17e930802e0804c0703654c802a06dfe0006e0823040046080010f4a2a88806c08127bd0041a08050080003d03e6c08096080277301f3c4803c2b591c005a0803f9101d3a88004080549101f260807e080011b080016f01b8dd0012080022392814081a0080026b00b500816c08010510157c880c01f1e68022a08298f30000bc8042382cf000160d1f0400bc08974c0022080092b005418804a,
  0xb7f661000004814808008271480d4811001da0400b208021b3000e1080c2089de7d00002c80a808003d701298c8034081ba0f000ad4806802555c00a008002a5137a9c808c77eed400401856ac003e08001510c877080d603f5f402940800e9b0af2cc803e0808e730031608066080069d4ef9a48010090ec4008608010c900182880a0080047f12a2a8826a0d54bc00260801633000a4880422792e40012031ee0000603e924000401c80c00d808005cb00717c807803eb4400b0082475500034c804c439f2c003208001e7023ff0802a40f174000a08001fd02890880960805441029f4c809e08009e315428080307465a0003408016c30236b880c84af6780034080020b065ac081ac08058a302726883b45d730001800800373080085d005201002408089cf00431880220801ec102927480480800b2901472480ba05db10000c0baeb8006c0800035153d80806e0800b110474dc801c,
  0x2c5484001c67b0cc00320800cbb017ea0806a01a544000608002931b288080121f080c00240801a23024e34805a5c6be0010e0800d8b0eeca4801a04baf00028c5f1c0000204f154009c2828bc00c00810b8900105480400503dc044a025e30006279868c02d4474f54003c37d25c01d0334b14000a3000003542db8800c08002b34a4840800208000e5061aa4805a0801b23000a18804c0fd290000e01a9a4002e08001c100dd8880540a761000260fc044002801b0e4000e0801d41007c588024ce6cb000480802da1099bc0802e080249b0033b480320d44800078afb85000f403c5e803c607e3fc000e83ba0000483fe870000608000536cebfc8016159ee8013e163dac004e62d4e000020abcac00709e0c34001232aca8000e4ce044006c,
  0x770b800425eaf04007408060f5002b0c800a0d3428001e08027af00189c80bc06235c000a080005902cb8081381db9b002f009e35000340800aa90357d88038080655300fc0880581741c8009653e71c010408005ad00bef481aa0801445009fa0819e0b284400be048b880002c92d2c008a02b1f000060800935175984806abd91b00030080a6490045f0801a061154003a08007db0b93b880b03a9ee80018673ca800700803a6d00c9d88006080010709996c8018080ad6500237c80240801d350bf00480b6080142f004e6880240804bbf0112c0805e0805d790287c4802001d554001008000671cb36c8044795cf4007008005e7ccca2c8026081898500275080c4080048b00319880928d30c4043002f46c043a196e70001c0375480056080043f176edc80240803daf061e4c800a5f88f000080803853002060800c08023bf0051588006,
  0x8028db09dc54804808002a501e1fc8082d5ab0000620c9e4eb000004801098e86c000c0809e81000fb4805c080090702a6a480ee0801a2f0ba0908036080dcbd001d94847a080009508001b70d33b101e801f6c0002803e3d000380801b73003c808042080009d12d0cc805e08006ad69f240805008010c100a760809a080061703dadc8086a8a2e0002408012af0198688034165b70001408000470622788028080006508002d7095e9900ea0a147d100000c801e04c7b8007e03b8bc000e080033501811080240802821013948801803be780012080321d003dfc807802c62c002e0714d800180818e8f0000a8807a0801ebb00209c8114bbcd44036407f26c0014081c463000e2c807e40c750005806c2400278025d9001f227dacc00121ca9a8000a32f85c00020800f5301c5b0803008042cb0005f0800a087aa9d00012c800c7025f4008c0800d550e4a7c80700804f87001d348072,
  0x8073c100a584801a08003010063e0805408003fd08007ed003b7900280806073009be8800808d847900002880220825cb70002dc80323e31d00042080177704e41c80ea05ce28059e0801d0900330c80301d2af4000e08512000460803d6f006ccc80560800a6f1e90388174081df1d001880806c436ef8000402ad200038080b6b300023080462178fc002008095b700421c804208031d50255a0807c08209290002b8802418036000367527fc0032dd6a70005808016e506162081c40806e15002218803c0801337004220806a09998d100000c8078de1ddc010a08004492dd8f8822608032ed00ba6c83380801c7305f68c80f00516d4002e0fb55000320523e400060808b9300bae08052dc2054001a0b29e8002832f838003640a7e4003008a742f0000b480cc08027b900e4e480240823419000294808c0459d400ac080bb2d00753c809608011a53bde7080422a7e24002c,
  0x45c1c000681be10004e0806629000d648100c55164003008001c90af02c806e083a0330002d880120258dc003610f31800400803fad000b88801e08155830000cc801a0800551045c0880121920740058c9c2dc01ac080161b002114807232e0280340039c480026082e27300052c800c0447d4005807d6940026126d58006427fba00012080eb390001bc803c080820700543c803c4baecc000c0da73c002c080112d1783e4809a080ea89000dc880b68c819c02d40211d401040f366401980d8cf4006a0801a51000c788002d067cc001e08009a30557f880282c413800a206002400661e6e58007e8bf25401b8080c4eb00058c8022082d34f0002e8802c0762e000602574a000040892c8007a080059f00ae4c803a080008b023070802a080015b00ea9c802a0803bf5025c6880442f51c00016,
  0xa142c00d0080077343d604809808016ed024d6483ae080d5b9003898847a0800be90102ac800a071ac0003008026ef001320802c0804e3700659880b40800a31008c20801608002390bc5a48050080bbc90004cc806a4b0f0000140802e0300c0f880700800fd3009738807a1b1064002408014cb005f8c8016080b8850014708014080260b00b9a8803a0805b4b00792c80666dab98001e08003731659e4802a02e93800860800a5701a2dc804608056230003008006080127d00857481ca08047c3000620802801e3f00008080033500b90080468d79440030080438d003ec4800c0808b0701352483240810505001f5c853a08008511c17c08008080819d006e50801808000bf015700807e06cee4002808010bb2ee4ec80080804bb300d81c80180800fad35d53c8088885b0400067166e8002c12e0000042abb48c003a0820f27000378801e0800853057bdc80300248c40054d9e56400380802ce30035d480cc,
  0x8029750030788078081a8f9001e48802c08018f50058a0811e13ba5c0024081a9ab000f3c8072080146f0054a881d004bf880142080108539f51c803c0800a1f0023dc80080483c4005a0f968800780802d0700122880700824e7500034880620800c110024dc804c9b4b1c003603c300005c4573d800280800599022218802c3414a00006262dd4009408062a50003548054098f4c001e08089270055f880620801945000c94800aa3fa70005001c3900070100170045e748c0401800804ce1001454803c316fe402a41b5c4c00360804339055bd8803808f922900002880360800a8b003f8c805e08001510800481013a7100500294b00004a7b8a8002408077a7010ec080020817333000e2480520387d800f80800529024068800a3021cc004a08041b70065808036080521500c6c48028080096b36381c80140800ce58dbc6c800a08015d7004fc880240d80c00026,
  0x9d80c90000088016080127919bbc4804a087c10b000068800a0875209000054802c13157c00160800359156360c0680800f0b18bc9080882bfc8000800801cf302db80802803e7f00006080035fd11a74801e23e908004a08067c10007f4801c080217d0247d4800801c89400063b8a00007e108e84001272f320007e0801367016084805e0805a67000a08800e08001eb7ccfc4806a1a1e2801b8080064d00e7f8813c149a9002660803139000764818c08004fd0124b4815a2d5118017c0800c0b0bfa408016080309503713480205c167c006c17797c003c38817400b20800dfd028e6080449c2498000a0802b130118d4803604e0780042080006b6440f4800208009fd535430804009084eb00003080262d4b7c006a08001df018870801e080088305cc048060080cc4d003eac8030288a8c019a677860011421b638006a081495d0016a4800605b9c80018,
  0x802f0b01e14080460800f173260f4821e0800115021a18802a12116c05b808002870165a48018081834d001da4809c96e44400520803bd70009d88002082e8b900068c800a0e78d0000808005cf0b7980803408001fd04fd28809e320b0400160801feb009990800226db5c001008005770d86e4800e0808cdd0003b0801008013910011d0802a093cc7300002480060800bcb004c50801ec2535c009619cea8007205ecbc00b0031c6c011e01c06800540803c53000ea0802408020270449b8801208000fb01d544803e0df05800280ea13800bc080b3cb00025080c40800d2b04cf9880740800527004fc0803a080d19500324c80129494b8000e15073c001e72643000240800cc70048f8800c023ed0001c0814107000e8880840809ff5000b1080f8080004f08002950f5b4102e6080122b0931448014081f5e300014c83f0080460903f64c802208006f10955988006080219503ad7c80d2026fe80020,
  0x80034738183c8166211b90003e04685c003002b61c00060800101080017f033059003c080100f028f10811208000a3998a6c803e080038b08005cb0082f1002884e04000a22059ec00e4080010d2fa51c800e08008334bb788803a2abf04006c08000bf04e71480020801ebb00a328812a08050b7007d64803e0802755009d88801003fdc8003603ffe40020021004007e08001df04867080520801051001164803816723c0072156218002a080036d2ad6dc801e0800b5701473880300a18ea3000008801c080037100951084f4083ce5d0001d8801e063e74005e091d251000030805c065228000604c2ac002a469dd802140405300176080006108006f7032abd0040bd65f4009e088c48001608000e908000f12ccbd5002609da300022080138110031480c2080130d188ae8800c0800ed10324b080580802a6508bd40802a080028703906c803c032d84003208287fb0005f0801c080226300c6a8814c,
  0x2100d4004e08004557d1d40801008008a5270ea0803c080006b08001332281390024080b8210005a0800c08017c902c0e8809208066cd00534480a60801345031578800e3176740048c5a92c005801d5a4000608004a302649080725848ec01a6080796700154083a6055224001a086ec0003414ce0800846dc6500060080033500b310802003d550006c080bf71002ff88030089078002a081054900076c80160825009000a08812247338c001c0804d29001374816a0aaff80006082eb6b0000f4800a08007130d4cb8805430fd8000063432cc00680802d9d000cc480300800a93002b8481b602414801180800bf561fa88803cd4859000021c1204007608000c7076ec0804807689001ca0804735000824802e15834000fe02c6fc002e03dea800500744f8013c0801ddb00eb50804a0805e1b0005cc80280800b2d06189c807208008210667f88296,
  0x80092301ba0880081ea05800060e5094003a081794d00019880240dc2c0002005a500004096a980002408128e1000f78802a0801f01000cb480429d3b60006e08062270193b4805408129d90009bc80ba0800185013a7881800813c250005988078022108059e080098905dd2c801208045110441488002117fc4001602d7c8009804ed780072081102d00016c803601f61800fc083187f0001f0806a08054fd0233348030083aadb0000cc803e081596b0017c08016080103f1f62b4800cc4a67c00060800133080017b244b91006c2e75f8005c09d12000343f25380012080008b08000bf01a16d01b8021fd4000c0abbfc0042125648002408002ef1a320080040caab8009c0800ddb0273c0806c257a4801b0058398033c0853b0f000090805c1b46d8002408003d112f6b0802a0b79f401fe6800c001ce0846c310003dc800a081cf01000090801a,
  0x98f3000480803091053c20802a2a228400600800a4900f424801e08124ab002030801808006d300cb608040080002916296080140e5d18007852b7e80048750238000408412e7000510803691566c0068022ffc002acd83a000186c889000041ef88800240800de70f9de0806e128ee40078975214002401c594003a0809d150002b8805008006d9003b18831c080363b010d4083ba08021af01931481dc0251e40022085c5f900021080480800a3d007ec0803c0800e8712c498808c0801127009350803a080eee10048b4806e080370301c720801e108bec001608006df012ca880ce02fcec00044f9d6400140e8154002e080067903fed0801e08004b101755c800e068c08003030bc0800300f980800700402780426080030501ec84802c08002ef0842bc801802e58c0052206be00008080187d016870800a1c3f8c0012,
  0xc41ac003011a714002a01f23000bc0819cc9000a88802a08007f71d7c4480460801c5503c678807e071a84000c080549d00cfb480420804045056be08038083f7a30000d0804c080230b039be88020474c3800841a2c900012d73894000a08000a308000c560ade9009c080dc7b0002a0803c0800281005cb8822808002510440e8804e080102b03288c801405b8d4004208014bd00385081c808002a50fa780850801a2b0000e0802eeb01ef5c8076080afcf000528805a031ac4002c0800d21001c1c8018197804009c0804e050003ec8012080025111f650802a0d892c000a08018d10b3508801e03a77c001e080e33b000450800e05f42c000c6c0a34000a0805efd004038800e08076b7004514800a0800049084c78816208001bb022d648234080003d0d503cc092080972b003178844e08002e3af22c48066080243d009cc080da082776700008c800a08014e33578e8800eafde7c005a020bb8009c,
  0x180000508000358db1e100120815d73001b8c807002eb6c000808005ad14752c807008048e50005dc802a088b9db000048804e3ec4fc000c0800269109554808008016b502ea54833c08003a90d709c80040864d0b0000848014297ab4001e08007d300df40804608042c504dc1c8012117ab000500800c2503b6f08156080a7d1003d34842411df0c002004af44005e026b8000180801a4d020370804839f0c000440a004800e20800551019b0c803c0802345001f8c80f6100003d0f4cb08014080020908004a300c8490010334a280078080111511f5f8801e083e1cd0001a48050080032b00814c804008005a7003a4480080803c0d002c4480a60806faf00c2a0803808005810d2a90804e080020b082f5480300a184c002a0801d23000da0804804c39000405a2eb0001a0898d1300007483c0080689f017344826a0802185001a088150093e3800480fbd88005e0d089c005a08009553c7728805608002090099d4807c,
  0xf15cc001e0812619000168801e08007bb02880c806669a0e0003008000c701fa4080180800de50058b0800e3ee45c00160802303003e58803e01eb140058085851300003c8072c410280008080615b0128a8801208649db00006480342878a402e408000b5080025f02d64d011a0801a050063e08042080023902e7fc800405ba94006c08003df0146ac80260803b1b00bb30866c1b33b8000605aa3c0012080357b0643a8802e08006bb042dd48026081f2d70001c08028041430002008001611373f080100800269112fb0801e02943c00320801a690145f08034d5ae780012080006b1c89b4802a080049d010fb080623eef7c0004080c07d000234801a0800107080011502693140704fe150025a4759040060080179b00698c80280805aa1000f3c80d2080031d088d8880cc01cb30000808339290000e080ca2bde2c05b80b2a4c0002148868002a0801aa700098c800c0eed740006,
  0x8019ed0045ec83a681a50000140806607006da880060814a170001048058081da07000594801a08294d90005988144080448301b2e080040a81c8003208005e78363e480480808c89001f9c804608067510174188014080289f017ef0800401e1f800482feba800540803e290053d080c60807a9f01949480ba08006b9010dd0817608015cd0043b4804208003e500680080180803dc90042d0800a074cdc009e082126b00028080cc3926a8011e2d8124007808002570c45cc83aa08002230517188004080146f294c6080da02d58c00e808009eb02334c8008080fb7d000dac800a057af8000e01f7b4006404230c00320858da500029081181815c00026100c24003c14c584006a2c38f801c4080015b7bce6080180800a630068908018b9bdc0004cb32ed80348a064b8015e080f3fb00065c807e0f06e0003602b784004208031db01e410801896df40002e,
  0x19f200014080b8cd006308801e9fa3dc00044a8aac00020805a1100659080d0080045d0a4af080140800eb1005b7880e2054d8c035ad53750006c027a3803cc080011901d4008032080045d04d6448006080329f003c7080182b7ae000580336300008687b60004c08004090124c88072051564001808c49a900009c801e0894a8000203b9e4004c08018fd002094800e4a78000012080020914f96c800a08095f900f8588038080775d0023f8807c08008db022aa080080ca5d0004603bde40152260fe001a80bb890014c9d4398003c25aec000b808000d3080014b187471000208008510024a48028080004f55bd74803207c53800be080075500954c802c831c8c002408007e10039bc807070061400bc080014b8b2c3482920800ce343bf00800c0801b2300e8f8803003613800200475b800040803ab7000540801e1ee52c01dc,
  0x802543001b18801a06c14c0030080108700149c80245d7e8c009c080204713009c80400f0144004e40f9f800f2080ea7d00022480360800c772233188004026040008401a08800920849a0f00015482aad4cf40017a080457d002c4c80f83e9adc00660800047c188b081c20811a4f0049848106322b000080080410b011800800a085341900003c8020080180700349c80520859cfb0000488008080febd00021880060ec264004608002bd1949a08078024690002408004c1009258800e080285d07f12c8028083db2900042c80b0081138100034c81540876dfb0000248134080259d035a4c80e2080108501972880ba5a7fd400120c77100032672ca40028080062f023b5c8002af79d8001c03c60001220833e710004348100080032b06105c80aa0a55380070080010d05c508800c08003b9867ed080500800a9f015a70816e0935b400160800d030370c880440b1ac00010,
  0x801edd037190802208010790bc1fc80184a2ddc0020c2c144005832f4fc02ee749430019e082fca700048c8002083ac01000070805a0801ac9053894809a08003e5007668807e25eb34002408135af0004ec80480801b310a9494810e69e5f8003e08303c006a38a7980014169220000c0800c31006c8880124239ac003aad5770004a0cc4b4009408002e38b1d0c8014020bfc00160aaca0001ed48d7c00320879ae300010080102ee8a000560801093003b2c801e12cd78007c038700003c0cf6780098080017f01ae78800c50e040006c2243680096082244003ccab764005808210df00063c801a3ec32003a008003370a63e081ce15cf2400b41c84740108080a05700222c80900800a49026a9c80080826731000794807008090b90021b480aa1ba838001208095b10004c480180258740046,
  0x80021d1ff0e080300bfd00003e0800e1700463c80282bda540002080044f32ef908024adf768002a05189c001208036bb02af10801e062adc00040806ee30028ec80381b67e40066418250005a0800cb900193c8070026c4c01d6080139f00ca70803c0800f7f0608f880306f7318000c080031d2848c0802a0865df70000c480ae080144500781080fcb0051802340807c8b000dd0821c61acc800c4080c15b00357080487a1360002402215800b434fb9000360800239134c4c801e082ad6700022880240800101018fc0807a08016db00521c801e1d7130005e0f65c4000608002835070a8806c0835b070005d0801e08001750392ac807a0801d99126c40801208028c101187c80180802beb02049481ae08046010007b0803002cd30002603a52c0028080ac6300015c804208050fb0334b080140803e05003c888006da03cc002805b824004e08005db0039f08020,
  0x8001cd02f4e4817a08a114700006080a8080c6dd002a30807a21856c00608c8424002208007e100d7b8803e087682300002c80780800e750013b48058081ab6f0000fc807a08141f5000cb882c4146480010c080db250047b88020080348b008128806a086b25d000174801a2a15a00198035a50011e0830035000204800608016f9054f48801a08034c9000c948048120fec0012030d40001608196c007e08004ff00a218807a20ae2c0004080010f08002390126fd008c080210d029f3c80b20bffa0001e080099b00bfac8020025dfc003a089489b000090801e08255f5001044800c08030cb0165cc8080b6bcc400522949a802f401bf3004321ad2ac001a0dde28002208001d301670480d8d94a54004e0732d800320811cff0000ec80721f0ba0000608003d108006a3005d6500060805c890041a880060802b6900a064800a023118006e08007135f977c805820133c00de,
  0x80be270003ec8046472410006212544400642ea96400aa08845004420635c400300a1148300000c8084081aa8f000384802ca8385400220804ab10006488092080e2d3004d2c802e7a0508002a0802275012c9c805004246c00be09b11f30000188044026c5000fc217c480046083f3a700018c801a0d6028002e080204d00408c80440a456c013e0800a210418e880ae179ccc00b208004690e39e8804e0800f530318e4801e08000b304920080660b14ec002608009e3026ae880460e865c01e2080158f00581881241a1a5003620802b27010c84803a0803cb5002b08805c02f6200012080068300970c800408023a7012d44800c0d640400aa871a38000a0802c2f0aeaa4805008004550058dc8012024490002802bda000380805d670009508142080018d080029303339d0116080a349005f80806a1b77ac006c080030500b034800208435070000d080be,
  0x28c2000369b9f04000e17043800300f4948000404b630000e0801afb03aba4809a080028322a0a0806208001e7080024b00bedd000c0805633021f4c80841204f4001808738c003408006a100693c80260800151093f988106080017f08001b1009f9d005008016e1030304809008497fb00004480b80f9f0c00724f2a0801e808002b305ac5880180800449023b28801c080001f0e6580808c0800bc300eea8808a08601c30000dc80f41721940032080187d15dce8843c02cc1000c20812ca300025480160801393000ea08024080015d00d45880961276a400200897bc00489f857c00222a6b580020160dc8001c1e74a00098045970003434f938002a0800e590020c48026080cc4d001948804208000b5080015d02ca9500dc080b989009804800c0800a672c42648032053ed0008a0cd114b00000480cc081cb8b0001ac80c0aca6a40154173304007808024b5018e4c8008,
  0x2cd48c000202be58001c08018d1048f00806611ec5c00548bc9d4000e572c5000840800a49007238800a08000e908001a5075ef5001e08076f10072d8801408002e7072830804015fab000126030fc003876ee5c04087ad4c4007c080058f0fe01c801a08003fd0ecc20805e037a040024080429d00675c800c080351701ff14836803caf4018a080022d08006c500d26100329657040064080028708003e5007675001a27e2c000060ecf2c0022080094d05abd08018088bc001401415c0009a080075551d3748030067b24001208017cb041bf8801a08080c9001a7480362c8ca8002e0800a3d00545480440800ce517756c8010080021d01a64c804a26aa90004203bf8c00c002ceac0156080025f076d20807002dcc000360bb41c008408097f7006324801408f6cf100001480220821aff000a20802401ace8035a439ca4037a345eb00088,
  0x133bb0001c18d818000c08000d343cc808026080060d03130480a0080022d041f1c8012086d30008a080f96d00054c802c0800871060e7480b208006490fd20081b6105834064e0ab70800a2080098f0213fc80140802ce90041d48024081c2a1000154800c15f7540024080202d091bac804608000530800059034a89001e0801d1b005d9c8086084d0e10000d0806cd0649800700e179800120800df3026fac80300800e7d015f9c801417cf0c0018a71e5c0066080ce2f002b908028060660000813c790000a080824f00fd4480208830040018d2cb9c00fc06d40c000c08016bd003964802a08001cd080024b016fe900940800779037ec08044080031323a848801e78ad5c0066080326b00323080b4029af807a408008f5911c0080228c8374001208031ed089e6880a4080119b004fd0808274847c00621f2208003c087fbd30000b080420af004001608000250f3a208012,
  0x8007270f25808012a12374003208004c70435c8802e08015670096548050080222504ce5c812a0381780048295c3800240c12f0020c0806f0d007478817a0800233006634808407279c00464c0e30001e078084002cc7c6cc000a08005f31239a88054081331f002fa080300801ae3002580803607995c007408033a302047c801c03e8a4000c082225f00021c81220800c1166b048800a081058f001a7c801e181cf8007807d6b8004e0829b69000e1c801407be2400400800035133104801e0801163009378803c12f1e000de0800f4f004194822ad5d210004017dcf0004408000ef08002950b984900180801a87000ce88060080a033001f188460dc89a801d6080436900afb48078039404001c030024000602632800060800199009d448002049838002a22a6a400ea0800a631e4e80801008005ab040aa08014081b27100041880423d55540072,
  0x383b8008a051a2c00ae08242ab0001c8802c01efe0009008035e7053f008048c09bb000b40807a5900035881e6346f8401c60800977019e908014080065b004738801c0801c73000b10800c091bd050000188036051f84000608006837404c0808a07149c00c608001a30385e083867f4084005a6de6a0000c080605f008ee8800a07d3040006c608b8002c60f1f0001c0800b5d044538802408004e14381b0802c0800199399d4880161635cc005419f284000e0200d8003c02d250000c03eb28003c415d0000640807277017658800e545b2400100800be1129c54806008005ad00cb3480e029b3f402d60800ae511ea9080186065200190042d80000e080cc0d000e2c800406420c005a158aa8007a878ce4016e5c9248028208058d500030480d21800013644d7080100948f0003608001cd0d452c8012,
  0x8002590de8408006080009d11ac9c8014138364000409116402ac0802cad003a7484da100000d10000119cf2e90048569d18001a080127d003cec800c04e55c0030042454002433cb8400400802d8900087c803c0800b47024f0c8074094f9c000a08013df014880802408001190de46880681b12f8003006a9e800482c72f8001801ad68002a08025ab0019b4800410d0dc003601db8000fe04c2dc01200800e4b00394480ae08009f7007e0881cc607cb0001a0801c81000a6480180802acd00b084806c0bbb94001c154b54000e4b91c001cc0211f800a4080047f7f172083e808004ebc9957080240852cb10001f8801a396764005208009eb40893080060800139012c6c803608003290695e880c60801b830164f48140080275f00238c80669a1fe0000608016cf014674800609f9f07000008800a08047fb00041480320cb8100040630c300054,
  0x800c8320e0c4814430a1d4036603c22000340804a1d001bd8800608054eb00495c800e060170002208068bd008844805450acfc00660847d370000a8804ac6664c008e08000bf08002870a7aa9000e08010e70738748130080008902372480aaaafc48006a0800c07002c1c80c643c158000601eb64001408029d501d96c8022080327b000e40801a0800fa3001d44800a0800abd0481c8802408000b301e150801408001335c8e08816e06eb540082080e08f0002588014080050316a3008046081d44002a8f3a6000420800277022b6c80cc08002a500804c80ec026e4c01ea051e58028a08d27ff00002c80060b4d280024ba91900070279510003e06982c004601ccf8008c084fff300011080060800b2d5a2e04801601f5d8003033ea78000808004ff021bc880820809f9500098480f20802735005d208072039c04007e8a0980020208030d7002424801e,
  0x5d7e00038080016101ccf0816c11fb0801500806a930064c880cc100000dd61ca080122eeb4c00a8080618b003354800e898c70001eab47d400241101ac001c0816aff0006e4807a0803e090008208094223c980002080059905d4e480a8080043f8d4b748220bdd49400920801ad71003c0802217c96400201fb194006c0800eed0400e48094080bcf3001af480500801cf90028dc80a808033670401ec80240801c2b04b10c80d62b33f80110080226303ba888384c7afb000126798a4000a1b62b8000cb91720002c08006f7010418803a085093900015c806c0800083080032905a12d00c809e27af000014823e0804eb300081080f8c8b3c000160f2664006808014991f541c802a08023c50077b0800408fb177000018801a080062b013844808e0800259215b08800208004a900934c80400808dd90122948054186ad4000608005950712e0804208043f900039c80420800f4f00aa288152,
  0x81077d0007208162080028102904c814ac30dc800a21bcbf40024088669900003c8008080281b002edc805a08044c9001498800404f590007a080e8e1000a7c801e0800493080089f003801002e080ea2f00021c80260aa10800ae19c4e4000c08041ab0006d480300802e3f00af6c804e0806efb005ca8804001db9800926dd0e400a2047600016e08007cd005bfc82980621e4002a9b6160004ad33e8c002e080042701e990808c1b138801d2080020903d6448044080580f001e2c81da080dc5100398880e408001cd00e65080760800cfb003fe4800615fb28000e083c28300009480108a18cc001a080064d00f11880700c751800620c259c00460801e890127c880442a8ab000060802e97020e24800408092210002dc801e0809505002280805408002e300eb6880b60803f0d02d724814408012530545cc81f010242c00140819f7f0000ac800418c534000c080eb090001a480ae,
  0x18aa60005808002ab01d490801e2a98640024038064004e081fb3d0007508014025d68009c0800529044350800c081495d0000c88076080448f051f9c800208015f70de008800ac899340014080110b00bbe480d608017d50010808050b510e0019e07541c01f0080078b00b91c80742b136c00c0051ee402fe56c6a001a616c6dc000a01a400002c0273c8007e5fd03400400807925010a648012033258001a0819093000a1c801e16e5d80004084abab000450800c0800c6d022098808a08009c702f3048048082a71b0005c4801a080f475000460801e080ad5f0009c4805808b18cf0000248014080afa30025cc802808008db02073c801e080002b463e0080200800dff001040805e0c53c4004a2a4fd0001e080187f0872cc80540484fc00760800151080044300b9a101e00802fed0268e0800c08026ad0072488044085ac00012080134f0084ac803408000e509699c826a,
  0xd033380048100008b5ece488042080017501616480c008012790010a480da08123bf001a20803408000a70fb388803e080026b0fc23c802a3e98a8002808059b3023298803015031802cc05d620027601d00c03720800815025c10800c0e05480034196110001a49622c00162f6970000603837c001e03c4c800540801a89003cc08008641630000c0a605800760805eaf00f0b4801409a6c75000014802a08259f10000b0802e021d140066080417b00c738801802f748004401ba9000100d9f50002c021658015a080428501fc1480ba08033b903ccf0801a08002cf00724c800a042c48001216fc44014c080160901985c803419fb8401380800c5f002ed480960802e0702cdd8803c08023dd001230802613de3c000a080e71700057080e4080043f008b3884260800cf10224948140031c3c001e0286000010042f600020,
  0x1d1d800aa08c59bf00001c803a0801ec1000f30800c08032350004988042080150b187be480080800ae5008a04801608000f11ea2a880140801a1100587080a008047990073508096080092f012354805409093a5000024803820c68c0028999c9c000c0272c40044080050b16af4480a80c011c0376080317303f300810237019400fc0934d9d00000c8042068880024608008c305718c802a08002410181e0802606dc64007608009a30135d880a4080383302b060800605e90c001e08023bf01fc48803408049e1001bf0803207e13c0084049604006c08000bf37a1bc80460340e000740811be7000ae880641c6e9000320802f11000acc801e49c3d004ec08000e5da3e4880706758b80036367d1c006208007e1024e18803c01e6d001f2080397d00049c807608051e3001620800e0800047033304800a68d1b00014026e1800160804c0700069c804408086170013848076,
  0x36eb90001808006ad67b1c0800a0807e67000d448026082fa590000a080166f68f400020817fcb0003d08100298fb000e40810d270002b880e009edd570000088024aae1e0000c17e8c800041d5440000806d13000c6080028d4163ec819003c7bc024804b83c022e10fdf800285bbf18000c5578b002760cc32400362cd6a8000e3aab04004808005f32e0e4c80184ac8940040935d24006e08008ef002a20802e080a3550001bc806e0800ed5052b88801831f61800280723d80012080002b2786ac80d208017bf015ea0804808046b1036930805c0810bbb0054c88036769484001e74f510018a0801bf700b8bc82ae0f0bc00264035548021008036e300dbc880b4080908b000e3080342800c800300829a6b0006a8800c080060d0fa7d08032080025728643c8036409640003008000a70166a0802e48c6240006,
  0x888fc3000078822a0808af50042ac8006025d78001c08054b3012540807a080534b0237948016283860003c0802eb7003af8803e09fc8c00d604968000245128380018080007f03502880740fb660002808001330cfab08102080078b05c0648048080263f000ffc8266,
]

theorem S0 : RSFrame.seg 52999903000000 52999903998064 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014114114410455545455154545155410115144105554551455454544555511555551155155555555554555555154555555055555515555114155515545055554514555555415555555554555555514555555555514555555555515555515515554155555554554555145555555555555555555515545554555554555555555514555554555554555555554555555515555555555555555555515555555555555555555555555555555555555555555514555554555555555555555555555555555554555555555555554555555555555555115515554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555515555555555555555555555555515555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999902991808 0x0 D0 7562 = true := by decide +kernel

theorem F : RSFrame.finOK 52999903000000 52999904000000 52999903998064 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014114114410455545455154545155410115144105554551455454544555511555551155155555555554555555154555555055555515555114155515545055554514555555415555555554555555514555555555514555555555515555515515554155555554554555145555555555555555555515545554555554555555555514555554555554555555554555555515555555555555555555515555555555555555555555555555555555555555555514555554555555555555555555555555555554555555555555554555555555555555115515554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555515555555555555555555555555515555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999903 * 1000000 ≤ n → n < 52999904 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999903000000 52999902991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999903 <= b) (hhi : b < 52999904) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999903 52999904 RSData.cov b hb hlo hhi
