-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065004
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:13:46.649012+00:00
-- url     : https://prove2.me/submissions/5d243ff5-1d95-4773-ab4b-f4695d90f319

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065004. Every even n in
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
  0x8073210140d08060081313b0007b0806005d45000902b48b0000e0273d40024080026b00d0c4801e3ee0f0000c061738005871be18003208072ef01702c8072048520007e0436dc003c45aa8400be0b5cb00038cae14004b6080193320335c807208001a308f410801008027c501c110801e0558fc005c080029504beb4802a0eeec800120804f0900073c806426ad4400320369580058080077901c45883020800139028a1480160998fbf000018807e080e8690052a48090080004f100f1480263388300048080078d00ede0802e0da70c004a1ab9f0000a08018c1002bbc803c0800527055764801208003cb00dd40801423ccd8005408008050193f0803a080646700036c8006066cf0001808030bf002640800c080277700211880085ed5e800060a8dfc0042024c38001ed2c14c00180809287001f248066080011508f570962c,
  0x80b1e50062808036214e5c0028080023b0b5f448002080022d00b2c08052b616840038bf4f5c00100505740006080b2b700bb80805017b060001c5896c8002a081900700012c80660c17580084b20f80002c01fbc8002a10be2c00f43b8a7c00a8045a5c02dc084d8b10002f4803808008bf004114805408001190cf76c8012080a9df000f6880301c1fd8002a080f58300013c8082080016701e45081500804261008f10812c08e7e8002a06a194000e147bd800361d456c00ea0848259000038800c049b70001241a0d4006c081e55900042480041afd84004e08335510004508210080013d06f45081800800d87013590805603f21400040a1daad00000c80680800f4702eba48010085f6a5000144801404f064001e9bbe9800ea9b94f4007e04f4c803343e8a10009208834b500010480821edf98000c,
  0x9508cf000030802607f874001208ce60001e027e840070692874001a3dbc70003c0800737465b7880fc2ca560014a080ac6300457480820801b3101b828804e080644300b04c80a20a0758001268cb8c003cbf1534001a08b2289000058806a0dc4c4001886ee9c0036082008d001308803e0823035000dfc800408006470025d48014081248b0027bc8046081753d002130804208bdbef00003c80320800419c802a88154080234500ee20834802085000ea057b04006c08183cd001344802008002bdc442c48018199f7c00421222100028098a6000080807b2b00463080940800301010608819a0800161232f1c811a28fcc0019809cb3000180800c1100b26080049d4e9800240802e1f001650806ea00fcc0072080038b080045d005ef100ac080016f080061f00e179002a09a8e8500000c807e364128001a4ffb7c0210080624b00e0cc81c008110e1004614822a,
  0x800e3502223880362a7b2c0024080230b019dec80040803a130085bc800202d4a8004c0800427139a7080080801003000f8080100800a7b0feca0807410e848006c081806b0000e08070080055702f940802608149c5002ad4800608003e52873a881840842a002d27e436c006a080422301fc98802a0b226c008a0805e57000780800208178f10005cc8010080040f0f4b548176080062b06041080300800449085cf0800c080bd7100108882820801ee3007ad481b408030a9000a1480181f6c1400560801a2300ee70802207fe9c00320800d850010d8809a08048ef03912c801e790ff800203651280012082ce6f00046c801808040a3005204801c8383bc00360803143001e608024080a27d0001688014080015d317b3080b88f5c800024080aa59002418808408685b7000210800808000a716f3a0803a08004c1012984842808001f703818c8204024d3400669421180016080158f022014803001d4840036,
  0x130208001e08083b1001a6c805e02b3b0002a0802b3f0542f4800c080098fc2ef14800c0807f4300a41c80240800463150edc80c607c5480014179c30000c2b8ce800160800c9d002b2c815c83499c014408000e31028dc82f4031c2c003203a2a000300c19400130075f60000613113c001a0870e00040080007f5a0ea08024080811d000b88801808162df000648800e0807a2300cebc80de0d8970016c08001d301534881a40826ef1000bd080420801e95029f1c8008611ca400241d17cc00060ba8f8001008060df000618805008d07d1000028808a0800b47059684805a080771d0110c0802e08048b9001224806803f93400c0080028700eca4800cc02f6c0058080010d0800191040e85002608007d3006080803c08000df08000f1019019000c0806bff0064f0818a0b29a4035a0800cc70017888030080110500142880500e20b8003c0800af1006e508076156474006e,
  0x80015b0f40448012050910002605a55c01740802d610128cc80be12f84001d08edc200028080b8210001508030ce5bf00024080017b01b858802c04b3d0006c08101bd0005c880a20bd7840076081c90100061882f602ee3401c606b13001b0048690003808234e300028080220800c6d3b5464803c0800137080026506d92d0062028400001e080030502333c801620ec6800060f821400626f2ba8000c2bb970000c9e24c8001e10a524002e521a00000c0557580062066074001e03f8d8004c08156a70012f081d00801faf12da30814408001af04fbf8801c1a883000c84b60e000405d2e20003c0804bf7005f58808c0807a0f00c73080403ddd90003e03193401ce78783801ec080dae900086080f00804787013c0082701c6660000408016a9009288802ac28b6c005a08009f701c5908014,
  0x84cb3d00003c80480803f59000d8c801a08384000163ece5c003e0361d8003a080115f02eeb48002052be0003a45711c009608000e9198c00805a13833c003638472000780801979001170803c08001cf0161b88006080033b00b7fc800808003ad0063a480480806a67008444801601e8a0001e871074000c0ce6c4001808070630030cc805c062674017e08163750002b880f00800edb00a7b881c808000710677b8810808038c900cb8880020806697001f9c8006053638000408895c7000030807402eb0800300804d8300056881001969f8043e0805c87008a848018290d84001408058730003c4801201f67000102e31d0006e160edc00480811b40030081e0e90017548024d35a0c007803769401e02477bc00401a9c04001407e19c004208336c70000808018019b70002a080363500b5cc801e0d82c00016,
  0x7e4dd4013807c12c002e0801d6300fb10800c0800aab5ce51880180801ec70094f8801810ba680048b09b680014080021d08002570086610034081973300073880de08005d16b78dc80f6080658d000ff080a20800185689b44842e080f59900013081d840b84000320880a0b00002c801c0c165c002408001bb09ee2c8018080040f014fac801a04455800b40417b0002a0800eb1014bcc801808024dd00407c804e0d41b000ca6fc54c00862224d00018080151131b560804c17443800481ef52800843179d000021565cc016e08001f701603080702bafd000120f77c4005c080d6a5004f64813230271004bc28bfb8000a2efeb4007a042eb00046080316d01c74c800607cbd8002a080051117ecec804858f5cc00600206640050d650ac0064083cfa300039c80501a666c01560801f4b109f00805e9d89b40060,
  0x2a7bc00662a2f4000360ca20c001e080028700cac8802c4b1e4000241973a8004026e518002608201670002bc8030027ddc006643b980001e32dafc001e01aba8035a01e934024408002f553888480740830e650004b4813e0800b5d08b198802e080658f019b2480420372d8001e08046d500117c803201c6b8000608010f303ec7480a8276c4c0010d64a3c00060800a6f01536080263f04840028090447f0000548114085f19b00006c801e2b15e0002c3b612800280e1f180048080008baff1b8803c08001e72b93508032091696500001480220800449005868800e75070c001e0803c4f001fd0802808078e500b0a081283b11f001c8080422f03598083b80804dc90067b08014080159b01d9f880060800c5b00757c815003ee84003023ce3400600800a85603be48016080010d24f270801ea423ec003e3d26e8004e,
  0xd57c80004808003fb08fc108020080c289000130804c0800305005028800e0801db710d3b480042943e4000c49beac004a08002d7034d3880220800b5700309c805c080067f019a3c800c0807ba1018214803c08011c3001064801c0cd80c003208002331135a0801208128dd000224801008013070f1e24818e0802ce905bac0806a080098f7daaec80905be1ec00320802c9f00356880480808bf70067b8807846af3800101f1f5804800804f2d00cca8807a0d49d4001e08015830043d8804c1000017080003dc42c01000e6b98cc00420281e000b4080010f011198800c0c62e0002a0860eb700003480600210d40072185548001283bbbc000a64485000380803a6704c64081a8b6f550003c51bec800500839e11000068802a08050e3031694805a01d4b00028080015d7d71808026061e64003008047a500cecc800c1debac00240804223002c0c80840809c110054748070,
  0x164e6c002ea46838002a080094d0a5dd4804e396b580054080005902d33080c808008a50524c0808e080e017007a048012080146f06378080080803ad50018b080540801517013c58802201c2e4009608006d94575d8800e0824b6500043480e40d927404621280300196080328d000e7c81dc0801f75000eb480100813fff0001a48048080017f0392f4801a08001c103c248801008006471f9e48801a04d7c4005890795c001801a6f4003002aef4002a05b500008a08015cd004434801e1e69f0005a0d0a34002c01a95c001008000d308000f117b07500721e25e0005a080092b00711c806c1c8e04002a08002bd73a04080320801f490013948096080015b02b190801808020ef01000080180c66d00024dbd58800340800be17b2460824c0291d8002008093730094e8837218da5c000608201d700077880464a74bc003c01ea4400600cfa2c038a,
  0x9a030000c08085630005d8800a16019400720804eb50091e0805427a9f8001a2f317400060b23b0f00000880d20836cad00019c82bc33a9d400367e8d900018080f79f0005408050080011554616082080687300134080025f00a898801e080015d093d3c802201b228007e0800a7b02dfb480ea080259d010b48801e37e00c001e0fb3a00060080007103c5a08008080016708001b100e0f1005402e688005259f4e4001e080079f0ff3188170c38de800d20817959000344810c7cf95c000e0801c2d000a30804c08014cb000e88800803bcd8004208026b30681048276268c7803640536d000e6084f8b5000074803c58246c004e16c6f00036027fac004001d73c0032222dc0001001fe600078080db91000930801277b1dc003008081a700e48480080bd41c005a083ed110001d881f00804c1b000828804a08039eb030cac8018,
  0x806a4b016240802a0ba93fd0000048042080134502e018807c0318f000380801c4b120e80803680a11c00220303f0004208f514004e0800ec3027270800602c0ac0036611c8800302794f8000c1cb0c0006c05aac8001808046e500310880420886ed300003c81d00454e401da08008e90ee4e081ea080038f01e1bc801e080563f000390801e08002650e8e6c801a082803d00056080100801aa715c84080300803a7900c2a080541734a8001408a290009c08008db0efd6880840800e5d13a150803008007bb1e485080a20fb2340036449d40013008519fd000060800631e27c00ec08071d101c034817e080251902958080ec0803383007838824625ca7400040a46f8b00000c80060800655085db8802a080465d00071480120802ba90161708020024d9000160807a1501293c80320a1e4000ba080b52d00024480d2080061f646748809005b43801960801a69004d9480b6,
  0x8010f30017dc807e0516f00054080113903fc18800c08001c16f38d0805c0800241007708801c0807741001fe080b612c7540082080026b106d1080c80846aad0003a0823a0365cc00340976ec00600664a4000208002d708002f9009341001626f784001a08211490000a0801c9c88c8003e4a0a74003a687be8003c3000003b75b40802a08000c5080bec81e80455d40084082c0f90009ec802808004090074048008080c7670060bc8160080003d08000df0e0de5024c87e37c02acd1b4f4002a0800727011310809c0804fa900796880500fe4e8001608018f500105c80080497b40022937cc800500800b1b003b48801e080555b0013348078362a3400100e22840068080623b005204809a351a98016e03ea3c00ae08000a7042750800e0800a85003ea4803008019cf000e9c802ab702e0004c12e98800500803eff0085b88036907d5405340820717000d94808a,
  0x8002dd10c42c81480c5bd4008a02664000020800371ad6e8480640800e9b387cb480cc4db6a4000e0807877003a4080365db1ec00be0801fa5013c98800808007cd003ef881a80c8aa8000e080860f00020c832e08000d3022800823608c92ff00002c80ae0826d800583ddda8000809caa80084183fd00036096f2c011879317c00aeb66c88007a05a064000a0801591000c308026081c6f70014bc801608069b5000708808c08006fd0456a080580808d0d009db080480805c29000960803608096a70069cc8090021d140020080808d0038cc805e080040f004788801487cbb002f8080035b009000801408055670005f8802e13167c003e921700000c08630b30000f8805a080095f001eec81da08005c915ea80802a080006d03319483907294340012092c6370000288004052f200018155610006e0800287091a54800a9b43c000562c48740004,
  0xd25e3800361692540096080011508001f70cea31001a0803e8101ef1480780826315000f64801c0800e6b03ed24803608007cfce4af880080861589000028803a0243cc0006019998001808136bd000a08819a107dac016c97419c004408005e701174c808e08036f7011f8880bc080507700370083720807115001a3c80fa08063f5001b7880200a4368009026ad88000a01a844000c0802aeb030534801e080020918a920800204b3c400160820a950007b0802c080035f00c578808e08000613d6d6481d404a4b401ce5ae178002013c8c80006288784006608e3a000120803d7900e1c4804608007e1019a708014080050900e60880c408001a5068400800e0804973003eec8054092e4c003411e9bc01b81536d403be03889800f80801337083248800a080230b00d2b4804e0829155000b88800e08130b7000f2c801608004cd21030080080808ac7004690803c9c8de8014a,
  0x8071210014b48028080618700173480800810c1f0006ec80720499000088285c90007205847c00080956239000014800c90cf94004226b760002e0468540422080085901354082080801f4b0007b0806608003378add04802c0800a1300194c800c605dec00040863f07000054804a04fd1800480e526801d408194690001a0817408007e103ba88806c0800ab59fa5a0800a061b2400020805281006a18801c080038f0dee10805a0806511009b94800c08ae4c70000b4806e0801b3b1d9ae8800c0219b0001c24b238003e0802593030cbc801608001b708004a901b511003601e81c01800807a590049a480420802a2f01b90083d808017cb00d230827808198d3000a60800408009a9103788802008395ed000118800c01a800001638562c0078080080501023c81b2080281300268080428d671c001808296c30004e4807e080029308006df005ed100180800577005ce0801e136c3c000c05c6840082,
  0x80017b08001f3055c8d0084b62efc00960800269080042d00b0410002517d9c006408076b7004af480260804087004358805e08014e732da8c85dc02b35c001a02e40000540800265065558801e0804c7f015d0480220800335006b888078080001d093498803608057010019bc80200809d15006364816e08005096933e080165aba2400120803a13031830800802aa00007808007277eff7080422294ec001e0800bfb24c95080581c33e0000c21f4c8003208732c006a0800c07001950807a080ba2b00115c806a08000b30af2788006080019106eff48018359bec00c21e657800b2098724002a0800277009690805ad6ed8c0038029224013c0815c8f000dec825808120d7000324810a039df00096084224b00008c81e0081fc630000dc81f6080013d01309880480806085017f58805037a378001008006a300223880200b5d63d000008801c08003fb236a9080120282fc00540800dc97b972c8008,
  0x572a440168263104018c84740c012008415150000ac80cc086e940120080de97005474800401c29c007e080006d080009578ee2100360826f2100078c80140823a0d00014c802814f994001a0fbd8800160801ba70045cc80742b0a8c00180802231001d54803a11283000480800be9136bc0800c023a180062021934004c01ff440018bf86bc002608029a1003e30803434f75800c0212838008a4d5b54000205e7b0001e0829fe9000d24802208737590001b0812c080422f045c78855a53971c0228081581d00058c8046100002b542838800c1226d0005008002dd6bd6b0801c0800e754dc9e8803c01d100000c08c388007e080015d0181bc800c47dc54000e4afe28003caf70c0005e08000c506477c802c060b7400dc0940db900000c80980891efd00002c813e0805d3d00080880061ceba400480800ce52abe6c801c,
  0xc9fc98001868c4e8004e0801a69001864801e0e293000164ccd4c002c067e34005a080047f0162f8833a08000a301dd2480c66382c80020049be800180ac1a8006a01bbf4003c092bb8100000c8018083728b00005480481d10b4004427ce5c002a0807901016b20809012e600002403f598005a02245c002a1c50b002280800bb70098e082a40801d2103fc78800e03b11c000a082a5b900040880183a0998001a4a4c2c001008002e30dd25c803c08faaad00003c80f00800f175b42bc818808007454fb61480cac8c98800bc092faf100001080241154c8002a08007eb02af44802a0a0100001c03a27800da0803ebd03bd2c80d6065e98001a0d2bb4004608010a5006858803c047370025a0803d73000eec80be531600003608003cb064dc4800e08276f100024880220803e7700165c804808bb6bd0000248140,
  0x516e8000603c22401685a9e240070088b20d00003c805401b48c005a080429701ff808072080040702837480920801ba70068f880a8080acf900104882882e96b8000420a4b000140f4e6800dc0801af30e1330830203df340060080042501070c8034d1613c002a4c3770004e1b0324013408000a34c64a4800a0800e717102c8800c080163d0f4980800208024d90380fc803608039dd010c1080220639e4004e2b35900002080041b02f2cc805a08001eb08002f904d94902440800095080016f045e1101b6082c5e100012c802608006070026d8801e080035502d544803c08006fb485a4c802a08112a5002cb0803021aab0002e027654003c085a73d00008480f808047fb03795480581e49d40026080006d584c50801e1e4d5c007cc437ac0402026e680032080374f0149e4804608438f1000198801e197c1c002c03388c00121611b000040802f750353e88038,
  0x803dc10006788024080064d146d90802004a510001e080240500184c803a089cde50000608096019eb4006e064bf80010484a88005408023a7006c30801a080025910be1480a00800d133361ec800e468c4000060b64c40060080694f00044c80540c699b7000004809c0801279009fec815608005992de06880240a1ce0006602a22400b82d4974005a080132d003c908096080032b25d1e48132080094d021660803e0806b39006d6c800630a5b800240802d9d0009708018066b6000240e3528003a080207d06a50c8026669f6802e6080a0e50002348012081739b00142880540804c2d010b00800e0816f9d000cec800c080279d001cfc80d014f36400de6f2250008c8162a802d40800c11013ad0815826aa000034396a98000808041b7018518805208363a10003fc804804cf44001408bebc01140803db500331c802808002c50226a48002038b30000c,
  0x8006fb00efa080361a87c400a816a88c020c2993e4001008368e7000564806e081da67001310802a080d55f0002548010ccf48c001e0805ddd0004e080b00800b47007c40808208075d900932482d608005b32aa530819209390150000248092080112d46c1f8800c611570000408000470bf3b880120804ab1001fec8002080340f0008008012b062ac00781d59c4002a0801945007a68802241a0e404d407a22c000e0800d691841908024051788001c0800abd3d821080060816ab1000d44803802a794001204c870001e04c834002a08031c3003620803c2f634800ee08b22b30000248024080e61b0013d480420828d8f0000c080502820e001ae081205f001854827608038cf018e88804454b77000240804ecd000478802aa3334c001c0802ba9007854805c08fa0f9000014802a527bd0006a3afddc007a08049b5000488807808f18800160800ed10057b4841a,
  0x80141b00156080240800347015e2880d208011054bf5648080080266905509c8070080016117d0cc812208003370063b0825c08109990022f8801408043930015d080f00740b000ae04299400f00901e4014a0349c0000408009890467e8806e0800bcb0015448046a45530001201b594003609ef40002442a7e800cc76f260015008009eb439a40802604687c00663eaa58004e08007091d651c800c08010250076fc80284f08e40012080006187cd8080ce08028d900cdc4804e080017b080048b014499009408004272693a0801e0a38cc002a085480500015080960800f6b0016ec81a00ac2f404aa470f30009408002dd0640c8800c0802e930445b08026080bb9d00076c802208196b7000300805008004071750608012080006d08000710463c5001c0802327064d34801406c5d4003c07dbf4009a0da1f0005a0802159011874801807c5cc0060080003b0c25a480140807211000f5c8022,
  0x4c3b3c002a1d0d48003c3d45200014080d6d90020688010080b249000b58803c18bee0000e0803cf1000b24802e1b595800b00800eb700d4d8824c08000bf08002390184f1009613132400a0c7113c001e080064d016818809c227f7001680d524000e0080678100458080100455a00014080568902d7188048081bc730002088046c946a400320800eb1004c188264165890006c0800119109168801ea2f31400220800d8512190880540801387008130805003cbf001d808001a50eaf60800c08006cd1f6308802608003a100cea481a202ce68016401d3f0001e08013072ef0fc804608083a7000228800608007c3005244808a37bc7800860808e8d00074c801e080cedd000400804632cdcc001e11b4b8015e08000e5080021d078ebd011801d82c024e080135d004c70800c08001eb0800301021c890022080164f000abc800c06bf1c005c14f09c0048021064000a,
  0x804109001a248004bd49a40096080819d00222080bc08e4fad000028810299d39400281e009c00020800305009a108040064a10004e0871249000054805a070d40009605f364026c04684402140805e570196d4800608001390142f8808605a4b4004c0803215011f9480540bbf5c0024080ddc50003fc805a3d284000680dc0d001da3a89ac00e8080041b015fcc803208006df032fc8800cac8b300042ae23bc009c428fa4006408020690009fc8018105b0400360807d3f00081080424ad4140086063340018c07f62800a20b629c003a1f9650001a080303b000574806408003fb02706c80260804a41008d588184082537b0001e080a408278d700006882bc08003e568712080c802a37000220804ee900090c805c080305900049c807608000711f2d98803802dd18004c08014b1002b2080ae080155f046d94812827f3bc0064,
  0x164f100072080156b00554480300800c2f00b4b4801e05ac30002cad78a80006c8819c000a080004308007cd05e7b90048068028003801fef800dc08007cf3dd7608038082ca67000070803001f3d0008a0820039000334823a156008009608000c508d194806602059000fc0801979074e8880960805c4700041c804c080508300297c800208017b30124f0821008003d1722270828e1423cc001c1cfecc001e08000c1190b60800608085a90026c480600259d4001e11d64800060802b6d0062ac803c080555b00fb04801e612d08001808000e5026718801e080a699000444801e0710d000f60878d5b0000b4803e08001b72b460880346d536000782a861000060819a3f000744800c08001150800167023b5d0002d3b838002e02612400780802b7b00a01480545ff4840014d3871c001002079c007808001330102fc81020822acf000b8880e632ed54003c,
  0x80016f012f20801c02d798007a080028738f4dc8046080036d14d6d88050d0e87800160520ec00308db2ec003208000df02b408800408000f108003370669f100bab96964019203f49801ec0810a75002520800e0800b3f003454804608006df029f88804a1eb80c00be08051f50198d880988ff1b80046194f1c00361416c000cc08478e500004880380b95d80160181a28000e02081c00366a8910001e05380c013808001b70a66e481b646f688000a05688c00565714380010046c08002c042be0002e037dac008a05a57000920802b5501bc148024216074002269828001b608005ab0764f4816a01bc40001c0800e1700ffd8800608005cf02fff4807a1673a800360809665007c7c8090080502900c91c82500801b4f052b8482ee08000c508001df1905010050080011b07ed60805443160800b20229440042,
  0x80625f0024e480206688ac001808019db010d8480280800cf100260480320843c3f000298802210a7b4000608a83c1000018801e08331af00009c807e080028701914080c20800d0f10ea8480401df0dc004a930188003053b6280030080f18008e2c50ec002008006f16f9d64807e54cbb001d808001f701ffe0826a081adc7000ef483120800115017148806c08015b500f030801a6af1b4004c092e42300000c809c0800c9d6200ac80140b41cc001e6a5ce8000c160db00052cfcabc004a08006fb0b54d88010380598001208000ef01223480500800455035b7c80885d699c00920800d4f010b40801e58aa2c00361d450802080800f53002dd880ec0800b154884d080f00800de505e99080246b7b78012402fc400092082cce300043c80b408f404026208517000e60810765000f7c800c192cec00460800065730c80802a35337c0026,
  0x802821003cc0801a08000e508002410d3325000a0801ee3008868803e14c534000a0801537001a288008067a9800662d88fc016e044ab000400800425378c90806c0800f0d449aa88008025978072639872c005208002651e5208804e080f8f900014480024a3558001e06582400340800f2514ed7c804e03b53800180eb698000e080358d01c7a480541f81040012a375a000b2658c74003c01d9c40036c2911800480813f6d0011288012351b7c0042080002507c020c01828b57000260738d400769a66f8006ed9d854005e08000710f4e60801a08ec1c00160803e57000780805c0821fe9000f588066b0bd74001c0524ac004e18efe80020085adb5000038811e14e65c012608000fb033c60839625e84c02f6142b68000408022bd046d4080320801223008b3c80847c1e9400a80800aed02d47c804c,
  0x8000f101e8e8800c080c9cb00012080120862a4001808006a33bd654808a728028007808002e30ea2588008080049d003458801e08311e900008c8004080026901422c802408689d70000b481e21de7f8005a08024bb0927bc8154080006b08000c1025435001e08005ad010170806612675c0038120d5400520800049189e10802a080360500f36c80ae51a140005003d820007c03ddb801d604678400100801e2b0008dc809c0800089080010702415d0050080051b00d51480060575a8001e038dec000a0800e7d020e688050080abaf0004d8806408019b101f2c0800eb3a7dc001803917c00540755cc001223ceb80082b243dc004e080015b033bb8803808000a3119e88868e51924c00a208008c300f018808c08004cf76c6a0804e080e40b00181c801615f258004e06b3c400300820ba500029480a2692fe8003808fff2f0000388118080155f00e7a8808c0828a00010,
  0xa7424005c2e4f3c004e38e3600078033f10011a080092303efe4807026c4cc024e080061f036200800c11fab8003a0813c790018cc800c18c264001e0802a8b08f0a0801a080c1490054c480180801a0504bc2c801001d8bc00480e22e4007a054cc801200800e270010a881500801835002f488208a5262800740801ca50066408022982824001a0d0978018a05a93c00f0080345501a66480860801d1b0055a881b42974e000ae030dbc0008080cfc5004e3480460800685083748804808029110027788012041d84006808023ad033ae4803608135310012f880d6080032977151c80120802141000f78802c0b9270001862a9e00066cea8740082089e8d30000f0800e083a8190001b4812c044ccc023a080043f04da38822e02e204001208000b5121808803a080ed6500258c803c1199f4003c3c5a2400422712000024,
  0x802beb007a9880dc08005d5252f00800e0800e2f370ccc800a1d27d000c81556c0000a080417b00117c80c20807ca3001bc8808e3fb43c042808756d300004c80f60800115044690818c0803d2d001298800c0801079010160802408121db00038880220806f8f000e04800808007793bb94c8022080013d080032b0114c100c60804f3f017eec80a806d9d4005a02dc3000a808003130d062080603f2e2000240801a4d179508804808000710d7748806c08006a300ab90802a08115eb000234804e08003b3003c00801408010e70d1998801808004070c0e08803c080098f00365080041dcf8800540800025089280804806b7f000120804483021384820608008bf0134c0816812467001080802275007d2083160800647003f9c80425a22b0000c08000612eff088042080193303b2bc806608069e3009a388026080138718d55c805a08005992601e8802a396584000a0801bbf002ee0803e080078b008924812439e91c0042764f580012,
  0x21dd1c0020cb024c002e4551f00026080041b038ec480fc080289700071c803407baa4000208c7e1d00008080b8035910007e080004f08000e918609d00ba08011ef0032a081922559e4009c2d5bd40020083a0270006a4805a080edf100109080cc082d80b000418829e054684000e05aca003c623212c004e080035b06b548802a8cc11c00120800737220040801208e85fb000064800c082a2c50006d4804e64a528001c099e100090081eaf3000090801e31b41400080800dff027484802204da00009683ac9c000608002ef080035f013039007806c7c800fc0bcd60004208041ef002a9c803e69c3a00034681b58012c080072756406080f00802ccb001740800c0800a813c7f988038080096b9e74d8801808001c1027478800aa3598400560800a13005938801c2d5a30000e2d81f4004e08020c50203c8803c0800097046820804e1103840006,
  0x8052c70003cc8006080023b05dc00804a081a4c700019480ba5435f8006c08a6aa1000020802808016690266d080380823a8900076080280800053047070806c080425b006048803808016930579e8816c0800191010e30806008002ef7cf5f080425d920400363567c0002a080059f218b44800208081590007d8803008000a301a88882bc080fe030000f0808605b4bc00180810cff001d0c8018080b80700073c8012029180005203a19400d248b2980066a2cfe403f6276d8000060851bbf00009c801a0804b490071c0803a12f7a400200a2704d00001480940850beb0000fc8018d285140014083be8d00004c801c080832900af148020a1a10c007808000df1b9a64801203188000180801c4f007e7080601993d0001e080187d1c08a480185ec96c04ba0803ed7008910810a0807b1700139c801c08000c108002c503e93500501bda2c0006bf3528001e275ec40042551d380016,
  0x274d400ae0804faf005268801425dd50001e65768c0060817e6400161c5af8001406b180002e3d49f401c23350a0061e080004922d76c818603eb08000608014cb0ac7c480686a3cc40006098e90001201e9640016080025f3f51608020080abd3000220800c0596f8001008000f1018ee880026325c40028080015d02e224800208008332259b0804e0801d210009f4801e098578004201aaec003c0805243000374800c18f0c4002a08011273ad410807608015111852a4803691c608000e0806b5f002dac802a3a6a38003a08004fd080064900408d002a080051708958080bc0803cdd00be48807c080178d00a5908014248f08001eb2bea401601586f4004a080124707bba8804c083c7d90000c080080d27f00012095ac402580235b4026a01e8780240080044f05756880a60801d391b7ca4800c0800ae7015d5c800c,
  0x801c8102fb6880080800df3020d2880280cc1c8000c039180000208028d5038f8c80ba08011d10057588036082ae400280d2264008608004eb0ea040801608010fd3f384c80440270ac007e080d4e1003d70801806c5e0003c0808e690042f88048080bd5f0001b880b879c848000808016bd00ba288552080063d31b1b480227f8930003c0801a2d00130880140807e470047308040080015b0242d080f208000ef0800397027105008a08000890260188012106db4001608025f7021828803801ad680022033ad4002a080de9700018080182b4f7000ba219a8c0050046e34015a08004a90f2d788090059d7800120522fc007e08009c71a09e8800e080072700e2e4806c0800713002b0c812a734a00000c5a1d88002a09581d100000c8006080023b145ff8800e040604001259cd8800460800ed107d9c480180803be3001044804a0572f8000c08000ad0672a08046,
  0xb11b300036080139d0011dc800e08012cd000c6880240202a00034081181f001068800c08f6a0006008016192c47e080209268a000520815dff0002ac803803685400480800853002e7c80360e27b00022095145300002480140d30fc00f414d66c01283dbc8c000a03b59801b0080028daf444886d408025ab00d9908006080ea43000394803a080ace7001410801408584d700005880243e1920001001c50000420803c2900524480320801a870031888004120ab00030073e3000300803bd103bd30800c59929800140314f0000c080061100c668805a080178d00569c807638ecc800de0412a4001808003e5025e3c803810210c000a08000e91a9238804e13a0ac002a0efef8008008296d100006882740803e2f001d108048080cc9b003d80808008030e5007a80806408006533582488090084268b0000488108080560f009a98830c044a9001bc,
  0x18540c000c08001330491dc80120802d43006c48802c55d2700004211368003e080166d000e9c801e080378d005e10800c048c28006a08015170058a48024183dd403920630980028080123700a27880480800f4f0076988050080011508001cf113b1900fc080023345ac00803a03a67401081ac2ec001a05d9f8005a0810a2d000974803a13faa00050101980019e0a30f4002a08081c70072d080101000017ca5b70800ec49abc003a382bc000b4080038f096228802408001990933308060080011904c8f080729d7cac009208023830007e8850a0883cd700001c801c0841a130000fc803008618a700003c805a08001eb00b38880020808b090001dc800c050ca4006a0800305012d68803c079e000126165d44001e0676c8000e0800d4f024ee4806408035bf0012b4802020245c001808034f10009f4801c080259d09ec04801e08002e300bcd080ba04b0540006,
  0x68925000083c10a0002837c890004a080a4b900106c847295a58800900816361002e988006080159113c734803608002e7106b008042063c5403f656ca3000180800d870265e0802a78cb3400080802e0700385c80240762f400540809c67007d2480423b888800121f5934004e0a2418007c05265000560828fc7000b2c802a094f90900001080460812323000aa480080814bf300053c80120979d001123ed60c00a2025c08010801b1f800cc080b6b3000c0081f43141680030083af510000c8828cd4f6a000c601da9c00020407f000a2877804006492ae4c003c081234700014480380805441000dfc802208022250121f88042080787900738c80180607140122038ce0009c01b008001226380c005e081d93f0001f880500805a290221a8806c502b7001c61234ec012c1180440024,
  0x816cdf000490819808000351e802080220802e0305e97480300801ab1030b7c80320810ae90011c88024037a3000e20af32c019a0800a570266988040026538003608078fb00800480a808255070000b4800223f948002a1b3e0c00280939d8d00000c80d21865d000120800065029724803c081836d000114802401a67c0038028f240024080003b08001858e27f5005a0800c7320e900800c3d9e68000a01de4401020800ec302c01080541d7eb801be135254017ab58398039c0515800006043a24000a0800067062a60801a28e514004608426dd00006081020223ec006e0ddec0001208000ad08001671cf91d0064031e84000c2dc1a4000c142ca400183e11a4001e4000980038115168003a080f69b004ee4801a08120d70023e080460882bfb000054802c4070fc00940802e33006e648090292bb4000608005931ea398803c,
  0x52163c007e08000c51901308024080151f00ea8880400382080198097c123000018812e080d2350009148186a2541000360802ed300e75c801008e5451000024801208004b136fc00804eca13f40032080016f063b00802a0803581074b9c8088080010f08001373567fd003c08002952a87cc8032080314b07bf408010080be5b0007e0802c07a49800480800199027a88812408031090006f080a8060ae0003208017090074cc8244080010d08009e300e1b502960d1eb8022c08018c10ad1f080a2080443b03d46480260582e0006608b29f7000064803cb7857c00040803c5b000fe480060800907017b38800808003010359d880180826fd100065880fc0822cc9000070802e08001b7013d94801808002ef05f6c4801a08001150522108012033bec003c0461fc007009126c0066081fbaf000a98804208005cf00312c80b408114df00023480500e5b1c00664e7af0005a080867d01408c803408699400da0800649c21fa08408,
  0x837f33000064807808000e55caf1c805a056978003a080f940296080021d4d6048801e0c2f9c0028022344000e0802351003760803008593c30000408048373130004c08001c100d72880c608013810846cc80200809a57003304801808047990005bc803c0801d87006154801008000fb019d348080200000720d7f4805208002a506432080089148f000dc145db8003801db8800640979e0004208001df0800259007b0d027809835c01a20800083190ed8804409f3e00028080078b017010807408b05430000388082080003d0788f4822e08000890be3f88062808d7400360800a21012478800402d5700084080003b101148808c0801dd7000910801c020208002a0806845001c5c800e080079d294698804606960c004a0b5238002a080025f01d16480580627e4009608000b5080023903643900420804d9500048c80e608021dd0c1b58806a89405400f817d994016c3cfeac01a0,
  0x270618003c3746d0002a08057a900051c802c27916401ba080dd1500483080a4136fd80366080007f0c2da483e4c08834000a0800ce500366080080804d5903cb508024539a2800220801d89006a74801808000c10450cc800c851c64003c08064db02211c80360800551002e98803e7a1f5c004e08002e7051440800c082aa15000898809408003fbc6dc8080b4080a4c5000678803608004eb069ef480240800481008fdc80240800b51181eb4801808009254cc9a4801e0805c05001710801e05e2b400ae0389b8001e08001c90777848002080e6ab003de8802e199254006e0800371018ce080460800119080017b0245f5001e757d5800140802029001310801208004a306ed4c800c03050c003a08b200002c080dc990021b8802411342001e4080029305b54880300219a800180baa38005adc299c00cc0807c4900516c826408010031f13dc80a208000b308000e50431d100e453ea58006e,
  0x80014b08001cf04e81d00aa08a5ed7000038800a162dec001e0817203000198806008041330546a88006080914f0028a4801a371c4800223133d400380801343003944803004d1c400543c2e640070081ac690005348120608364006608000650f3e40806802a430000c0800ae700f3e8803608003370800359005a45004e1195f000300930d000461ef21c008064fe64008e08116dd00070887340a44a0001e46b344005e080c56b0015d8802a08006a11fd0c480260800f95006f0880400247680026080006d08001190977d5001e080004308001c12ec84100b4030fe800840832f510000d0801208229e100097480520802501008aa8804808001150204a8806c0d7a600020080006d08000bf064721005808031f700123080a207dae4000608002833abba080502cca4000280803ec5015090804835af600006062b5c00480800f2923b3ec806215af000022080d3a500015c806208009d903158880e8,
  0x46a178005a02631c001e08011e70067c8805c025c30001e5e7ad4003a0803a67006d20808c4f1558006008003ad0173988040abaff800e4100000d080001f37c801003e080730d01aabc8066943af8015a03c03c004e08005f3a6bc7881686aed38007a0803be300f104805401973c02b210f228019808024f700779880a80897e350000c8800416647000120812f5b00084c806c0f747c002a0803c1f000e40803c08000a301dc88802002cf48004e0b872400c6592d6000b20a947c003c080009d08000e90b5c8d005008045f5002d5c802e0833977000048806803b69800a6097e64b000024807e08000b5d17450801811a240000619422c00200801c8d0033d4817a08002ef04b280817e080bd4018e428c1804bc030cb0000a0524dc008a08284110003488048289338001a08d727900001c802a08000bf0ce090802a748c840028,
  0x1eb10004a0c914a1000004808e080059f07b30083c8054070003a08476a500021c83000800f53518274805a0965b800149a7420000c54e2780070080136d007c6880d212e37c0096082b82f000be880140800cf100cbf080300947f000300800ed506a610800a028494003603b13000080809f7700172080ca10000831edf74800c02e9bc001a08000a71c0700800c0800dcd00125880280803871003078801e0802e6f0005c4804ece5a40003e08121b10003a480160800853001ea880300894a7700001880a223d11400120eb35000380800edb0119208018080a6f1002950800a64afc4007e08000e9020820800c0804a810072d8806808392b1000178804237e77c03ca1186e000206f9f2001d803657001ac0819b250016188046bd2ba400300281f4003608022db00240081fa6aacfc000a08016f921667880a2038064001408052c90002b4800a,
  0x805567000534802c1483b4000c083263f000064824c080ef45000c64802e08017d5000a80803c0809ba100019880420800d8b80c5148002026c80002808012af01e1b0806c080db85000528803c080110b073aa0804457218800400818017000198803021973800301c64880014080080fc8347080c4085121d0001c8801e0501e4005a080085d094fc8805408021dd12ab908024080676f0062b88014080a5d30002e080ae0810823000964810005cf64009e0804eaf026e7880060469cc002e0937e000c60466bc00380803e1101689482e607d11801e8060c88007e080c9cb0014748030164674001c7742dc00500800989010ff481a2083b8610003f0803c02b338002a0800bcf001d4c800e086111d0001e8808a20efb40016080007f092538802c0806b39009250800c08018070edc388054080028d0800649009d71001207f244002808018eb08856c80a23064680008080110503ae28804c,
  0x801d53003030802c28b9880012080074f1b45a480340804a5d000324802a03442800c2191bf4002a0ad8400048032a7000ac080038b014d18800e08002510089248096022610000c080010d010a6881d408002d70a48f081f80810f070020e0806404d5c8002408b47c9000090801e08008e1004f1480060807cf70091688006115a9400a80487d40140080f06b000e2c8114080033d008c6c800a080586f000db080b413ebb8003008003a9a07958805a019fd400084e69d4000a5df750008a69bab400c833163c005a0836d330001588004080001d2963d080660a98b40026080fe41000ab8800cac55c000040800da303e89880a22b1b1400140801bd7169e14856408009f500751c81ce8d453800160800acf001a64802c278804002802befc008408042b5037cbc8012080275f0143888018cc1d5800120801e9503bc7c80120836f350002708006,
  0x80944f00309c803c08004fd0445a48242082b0c10001a0808408015cd084448805402f6b0001616f044012c080022327c1bc80a4080007f08000fb0607250018085094035e2a4e78002c080040f004460816c08007db366b28801e08359ed0000548002205d78001e080042d38183c80340803d9700063c8012792c0000268795d400040815dfd0001bc80380800dab0c80cc824a0428b8001a08001fd9f806c800c0800cf7001994808e1a3ac000504422a0000408018850011b88060080d433000138806e92bbc4006c0800463060634804e08002510800259056e29001c080026500a6b0805459ec980026c3f884000408022e501e5f48074223ae400280800133080022d02cf4d03e0381e140046080109101371080620800095099fac810c112f44005408a709f00006c800c0baa440068082efcd0001e4800408005170381cc802a080064da32b88802c081574500191080220800107881a248210080122b1693ec813e,
  0x3166c002e74c2c8005c054d9001867e257c00ac0800821004af482180800bdd22fe34804010a6ac001e08000c508003c7025b010024099b88001244f4cc002a5f76c0008a08009a900393c8060021894003208007cf003a78802408072cb001540800c082acc7000ad8801c036330002c080a6f700812880040801c810022508024080db8f0003a880084b4cd8006a05eadc001a096fd5900001081140806d2700fde8816639cc2402c6072110007e0800ad90017a4803001a0ec0010b440d4000ea3a0f800e20800061241a7c82b40679e40036080564d000400800a080061f055e6c80862ac320002ea0e66c0030088931b00006c8032c4174001020801e2b155dc48022023358002408029050748b0801e08000970600cc804e080112d1383d8800e05c5dc0076082824f0004b08108080062300b1c0809e08037df0008a4800a080a8970009f0802a,
  0x279bc00f002069c00e42042fc007001aafc0062080127d0010908046080040900a4c4802c082ec3100095c802202482801082ef938001e17c484015008004d508007b5004b85005aa8b98800028bf894002a06c190002a0df06400280801cc9005094802cc68a1c0054163a840066081ff2b00092080180da210000c030728000a08217c00900bd8640588080015d0569dc815608000e90629888110081d86100062880960800a990037c4802e39594000204ac2000028081740700075080f6080102b0284ac804a080ae71000fd0801208000bf0800133015c5d00303da03c000a080b0cf004338807e022764001a0806fcd00f848806c082100d0002b080040810f7b003a68808c0802969004750807608001bb013344805c0801387098aac80060801475065840801813ced0003c652aa800ba03e48c00f4085869f00018c821208441c5000038811a,
  0x4482000423e54f400020801ce1007c188016080d45f00879c80740805cd700d19c8066a806f8001c080003b0e13c081087e0990005a08095e9004aac83502d0ed40024d04c3c000601ab18006c0883dd7000070801c16f4b80014168370001c080051727457881760804b4900568c80de080a8c1004f3082a40803e1101c5488120080010d08001330276190054080035b02f640803237360400601d6aa4002208008053438188026080078d007c4c804e08009855c3b70802e03093c000e080079f00c6588006081d4c00120ae6980030040e980076080694300036c8072080116f031c08801e0808d230042fc803c081d6470001148132080023b006a808108029490001a0d809400d60e77b0001a224f3c00a2232af8001208000472e9bd480a00b3604000ecce3c8007867449800d008001a503a9f88152080444b00cdf4808e4ced9801a6,
  0x815ea7000590800608038b700b6bc801868f39c000a20d66000360800b150f2ff4802c08026dd01f37c8064080088303929480480ea00c007e081be2d00025880a408014a1000bc081a20800107012a4481b801fef400580b46cc036009dde4d00000c818e085f8d3000200801c0800065246468802008033cb00e318800c089f3c500007080223d2c9c00240801a6b01062c804a06a150009a08001cf00bae480420809fb3001848807a080015d020ddc801e0494f8000c080454900359080a2080080f4a104c80880a7db4001e042cc000cc0d6b48013e9705e4014a1f31e8001408047c30008b080122a54a400ea0e820800060957a40052027af80020080fd0f000ce8831c78e5b000c616712402a2065c00002a080268f053f44803608000ad7946c0802e03cf6c001a79dc90009a0808edb0118bc80541777d4005608098f50002188064,
  0x8000a30800259061735019242e2800368080f1750020908058023a0000bc080061103a8c880902f39f800b2d4e02c004e080051b19cb78801408000971a4ac08066080016101f41480160800841804ca8806e081268b0005e48012092fdbb000028801c08613000200ceef000d208188950009ec817208356e10007f880e00655d80022081275b0004a4801835169c000c529ac4009008003a100b3048048c73bfc002608000c5080011b01b201002e959c9400ec08184c90000dc86ee1ebd90000808009a30171e08006080ef9b000374801e0f0aa80006084160f00022c804008000713ea90c800e01ce70000c08001910ecc78801e206e54002e08011a10012c08050080a80b00046080340804ac5004d28802a0805411020124807e1162c8005c0800f6b0511f0800c9af658001c072a20004e0801ddb002cc48020079cf40058080c697008f34807a080018500c6a081020808e7901052c8036,
  0x9c284001e3d38f8001c08080cb001bf0803624f8f40048080446f0028d4806c03203400420800419334a888014080014b122150801604194c0032080096b0ab0e080fa08017cb00542480aa0809f8002a07154c0012040ba0001e080067f00332c800408000ef017a6c804e080092b1e6e4080200801a11054700807c08051a70003a8802a31e264003008015110acadc807e13d718008067ed5802680a2078005a0800409065de4803608025cf0495d880aa080881900078480ca76a280013a08004550f2bc4829a0504e8019e085f1d7000044807202f6680012197d8c0046080725500a57880180bc238001801bf48001e0c606c00060827a000300800065038d0080262b0da4003c085486f00010480be64104000361755540036080074f45601880540a50c0025a2e38f4002808d72c002c26d80c00a0,
  0x8574c300019481380282340546080ae61000c50816601b84c0008d29ac400dc25aea40080087fec001608006f7241cb0801801d2200060252ba0000c1682e8000c0850e250001b0803c080937300088880120800925001b54804803828c003c0424a4000e0806511001a3080160f53ac00020a7000001696c84c00d2080d6c300015080260800593002f9c808208002e70dc020804208014b70039248020080991f003b9c8106026c70007e08009070136ec80b0080030100b86c8024a7da64008e08006fd01809080380762e000365bb41c004608007c9010758801a0f978400cc080bb4300025c826a080058f130da883363103dc003c0802a890561f480282507ac00063e3178001e91686c00240812a4f000dec801809825d500000c802a080003508001a36d920100e40800883237b58805008025010f5548802a0800dab003a3480b404a45c003c,
  0x80556f00708480460802a5f001b0081a00788c00108730150003a080560f02364c80120800a3d0036d880200485d8003004ac180016080b387003b648006080300d001440800c0800fa30081d88030080002f12b92880060800e171a105480420a9a88006802fc48004008053f5001278800608004eb5773ec80320443a8001eac903c003a09b379f000018800211e7e4001052fb0c0050080045501974480b80800ac100255c801e080011b07eee880e4080637f00027084163d4d1c039a0804fff0002d081b8080058103c14080340800a990352688008094228006c6463900006d480fc00580801f1b0aec0c800c097337500000c8018040a940006037ce00044080160f0010e88006080dae9000e5c8040080201d021abc800808037750009ec802208039ef000f48801e0802eb1008de4803608016f9000cf0805a080babf0015848020080149f0be47480040802e1f00cedc801e0800b5100bc888026,
  0xa7b48c0010ceecd400540855543000054807e14e5c00012085d4ed000084803019d7b40012080062301c6c880600800d6917e3f8804a080079d0a441c806608102ad0002f8801c0800dc7001bc0800e33743c06240805245007d9c804c08200b10000b4806e0855fe5000118803c2eb530001c08003fd385998802408067e50009908092083bc2d00006481860850aa9000140802a0da42c00289c0f84002008005cb004e64802802b62c001a0801dc503a958803a080010703198c802408760c0024080438d000384800c08001cd0725dc801208000ef475518805a08777ad00003c805a382e30007a08bcba500001c802e2a822000360806415000da480800ed10c000a08032ed000d208014080491900ae8880520827cbb00009c801403f65c012a08062ff00a758802608001c1087574800a0800745502908801a0e9e24002803a7340054c319a4014cc372ec05b2745eb00042,
  0x8018c708518c80be01c6f8006c169e0001560818df70001748062080059f05285080580595e00032080078d1f83a4800a216a0800b6080ee49000154800a0800301029ec8802c08054a90020b08022080064d0329ac802a08000b303cd988002692fb4000c080244d00131c80dc0d6bfc020c082c91500011c83d804783c00d20800f9508fb28800c08017f3113060801e8ddc0c007830694400223c2d30004a737ac4006008000c506a7748048080260f03639480a20ce528008803d1e8002a9e316c003208000a701fcc0800a080001f08000d30e946d000c08006df57fb048006081e859000858802408004bd02064080380804d0501c7f081d408007eb03732880c4080048b0bf3a08030081cd9b0000c08006080025f02ee9c806608086c5000e8880bc08002870a42d0801608003cb0990fc803ec256b801ce0802dc7015d9480067099a0000a1a5be4000c08150df0001bc8006056e380032,
  0x72369000306c9cf0006e3619f400d80800c3100fa4c803408005cf0c7bb4805403a17c00080249ec001e16d828001004bf18001e08242ef000aec8036080223900bee0806008302e300006080660860e7700003c800c0871c6300006c806c08007512ba994800e0813b79001f4880ba01f9b40106080224b006708836e40504c00be081a7370002d0821228918c00dc0825b400c6422e6800c2a8900400240250240006080b1730007108004080022d3d9968801a0b2b64001e08018d70012b8805408e9ccb000010802a080035b01b5bc80180806fbb001024810008671a700003c803c4bfec4003cd7cc4c001208008291a5848801a1b77b4002e01c9f80062080f18d0054ac800c3ca0dc00d007d9ac0204020d24014a13839003ec469e280036080041b04c49c800c08103450012648010080332b02cb8c800e080015d3d70788012,
  0x8003295197d48074080145929beac84a201d580003c0872cf700004880180800c116c4428804202a48c00080362d4006c1f435c00ea080088301743880641238d000ec043eb8012a088ca4008c08006bb0055548004080234508edc48002464c80003a08016b50041f480c608001cd13c6808008088550004008001154f347080260803bd100094c801e40b7a8001c3e53b0002008001fd08003e501a4510028c33de0002605f34400420801a3f003130804c080c56f000d9880723d89e4000e89cb1800180867c4f000038806c086df4900005080460cee8c017c06b29c00b409551a700001483660800d79001dd880820811cf9000564802a4da06000c802867000300534d0029e02fb5c0018158e8c0030161f94007ea4bd88000e14f9e400100809faf00564c800e08071ef0005b0803401abc8002c1369300010,
  0x5baa8800f0088574700009881aa0800d0301106c801c4c7d6c003607d88000300804c0d0009608002a9c5dc001c8b5bdc001e11f6e8006e03e0e4001603b460006eb76f34005808149530004ec825840cf2c00fc08013ff005d9c80aa080adc30029c8802a08021c70022e480600be99c003a08000530a8bd080180ac320001208018df0735b4806c056c64000e080013d12069880481d54780208080016708003fd00a9f900bc080032b08004cd0052110238491c40003608a9fc0012081a4a7000210809808030bf00c400809c03cb180078095b0bd00002881f27667d40072082fab5000130817408008bd00248880040819a47000ba0801e0eff3400600806d0f01df34800e07a85800420827b590009f4800a081359b002190806203fe9c001608001374ab980808a0800dfd092a848012080023b11bbd88078080010108001f709fc19000c01adc000240200280126,
  0x802fe7004c4484a6081df0004e08145430011b480f03cba8c01d476e6ac00165eba2000200862a0000408003dfc161b880140970c110000108142268eb4000802e7140004080017f080033b02223d4006085d017000138803cb99af00014082aed50001588124082aa570001e0804a0803d6f005534801c080025f0088d4802615e2a8000a080040f01caac808c082cecd000ab4808201c728024608018710037d480b608e0ccf0000208238080361107cf50803c0801b731f6f68804e0addcc00f07e4014004e08000f1911820801401a618000c20e360000408c658001a08e0a49000014801201b8c0004604c4940104080013702306c8342080017f01a308802808079b1004488804e080187f18db8480020b3c48001c080010dbdc900802c1fe388002e0800db700111c80301952f400ea62b848005c06b060007208000b5080018d07cb4d00fc0dde3c0216,
  0x80044f004050803c040bd8008c08002dd017620801603753c00020801d4b0026f0804201a02400102ed49c00d2077aa80014081e5b700008080600aa8c0000c18777802504f0c08022241d3540018374c4c003808008232a182c805208336d3000180809808000ef06fad080ae0805a7f0047ec81f608007cdb3f80880b402a12000620b644c002a6c1c1800f008006fd374c6880120820b9700023c8006080094f025d18800a3cf9b4001a040790002ab58e3c004608000c703cf90c048080f017004d4080920809e0b00017c801e0801a69127960807003fa80002055dbc00022456084004a03bde80064a18aa0000801ba30001e0806251003ebc801e08005650449088028080025f7cde68806208016c301a8e4801e935ac8004810d498002a1e73fc006c08008bf5a116c817408015913170b480167274e8001e,
  0x8824f30000608006078c9c0042aefb10007408da639000028803a031fd4002a080008305cee0808a024f6c0014080285d0c386c80040f7c44006e08003b300b9c0804e01a5cc01da0802dd3000a3082984e7d4000b07ef8e0001c080723b0041e880080801a2304d3c8802a08019b1000bfc8048080058f09d33480220c2a3000720800a6f02649c80b4a372ec005c080281b0008cc8190080004708002bd0476dd017a080017f20c8c8810a0801609014174802a31a33000221d5b6c00300d25ac002a08085a500028880ae0800a9754bb74807e0800373005ca08128682810002a0861de7000034814a080421901c118813e175ad401ec080121d01003c802a0801549003440803c064468004008000c508000df019c9900500828885000928802812c7c8000c08001753c03c080480800eed004b3082060802077142e7c80cc08001c102167c813c087654006c0800233020c64802a0fa488015c,
  0x3164800dc08234cd00108080240b1dc80032081143d003a84814e080010f056148810e080042d0131948060080242906ccb4828a0b71880036080025908a9f4801e01a8a000300bd5c0003a08170870004ec802c02df44041406e6fc005408b3fc008806c27c005403e5a4000608001df00966080660800ae7839154801e080017b02c8f880080801e2f00ad68804008028bb02a61880240802ce900bd00809808057610140f0809a03a554001489fe64008821375c00a8080025916cc5c802c0800f5302a874801e2c4080023a046364015608016190050e081aa01f0cc00401f7e74005a67786800ae4ba8cc00321a438800640800773004ad0807e08def4009608015d71cf2d88078be04b8003009141c300001880a80800d8d06d6c8806c08127a90001b080180802a6d04fc80801e080993b0079ec808008005b30ab194801608003adaa8a58803c,
  0x83042d000154804e1406c0005e0f9084000815ca340034080d177000cfc802008071c3001a6c801e08049730167f080640800529014628807e0800373004d1c803e080280d011ab080880804bdd02a240800c93e658000e03bd5c0042296a58000a08005090267b4801408003d10749b48046080048b5d3cc0815c0800c6d4bf22880fc08000c501a130804a03481c0076a38870001217082c00263473200042aabdd4000404a4e4002a08012bf2f9040808a17d714010a0803d1b0050f883c03b2288016c080031d0c5f40803e0800829001bbc805a080191500997080040396180006049c14000e080061f99a7e0804008013ff0da0a0801838145000c80800cb304352080ca0800de50d365c8062151138000c08002813a189080a00803f0b002af080f80801b231dbd00801c6f89e8012e92a6dc0082080002b0dec48807e080bd19000d148002081910b000cf88018,
  0xb6302c002e79cc680006420234007803af5c003003c7d4002408004e101317c803c08015830048cc80180803fdd006b4c807a2dd9580016080003d0800043263b150008080a5770005b480a208004090190d880dc082869d000060801a0494d4002e17df3001d4080019101f668821c08028210007b0818e06de5c02e20356f000be08009d904035c80f252a8f0002a0d66cc00b408001cd5c981c803c0bb5bbf000004800a06dea8002a0322a4004a04340000166afaf4002c97d084002e0804d59006ea0801811ddb00080bbc070003a02169c00440c0f7c000a0801d5d053820800e080562f0111c4808a097270012a080016101a04c804a082d39b0007b880700d5f1802600805c890029a88012080db8f001f04803608000df14c608802e0ec2d4001e054600003c080727f0081d8801e05feec00724ccc980506,
  0x822d51000668805e08000c508001851b3edd0042080003b4e0c78801402e270001e0800de7003a348004be719c005087fbec002e3e76f0003201fdec00840d6054024608016d31463a880100806d2b000438804a0800409046124831608520150000d880180802905019968809c080170f00a950808c080153d08898880ee0803bb700285c814c08172330000ec80ba081d201000af08030082d4390000b080061e9dc400220814fab0000c0800c0804b77000bb8807a080326f02de5c8016029c5800ce08f3cc00180cffc4007c986f04000205bcc0001622c77c000c08001990800239013585002403ef9400081b3d3c004608016db000a38820c5a3580001c0fbce807640fc380000a0801b7f00204c80261beea0002a069b14003008000c1080031d03c8fd00040865a8f000024804a62b0d0002e0801565001efc8042080146f1fa310806c04c308002a035e440008,
  0x80194501122880340806073000930806208981d30000c4801008039ef00132c803c08069c1017a6c80200802b3100085c8018078e54004608015110fbaa8805a08122270004a482a608079cd0002b88050b44b980052080743900405c80620b8b70004608000b3080017f01824d01160fcf080156085510300002c81747c5d0c022c08047b100038480a808bfd40050081a3f5000394803c0880201000044800a080328d00d830800c080ab9d00ade8801808fe3a500001880386ff24800180fc248002808004bd054d38800e0833b0f0001c4806a08008e983e72880068dc17400d2080329f029928803009bf9a700001880740800abd003a30800601e44c001c0800a7f061be481383d46f400da08000c702f608816c0208b0042e130534002e08a71830000a8802c080033b010de080240887d80004444930001a0804e91000cd4802e0803b9f0051c0801a0801cc90608ec800408077f301af4c800805d7e4004e,
  0x8004ff56346c80780ac3bb700000c80360c1b00002608002e708005e700616d019c08003970242dc80560802da1006eb0802a08006d90033f4821a4d0808026408189a1002580803208000fb080018d01048d005408022090b75b480100800071080010d89eb6d008a4b75c00014080f547000d88804008005ad007f38805c9720e000a808002f5006370804274abcc0010080263500b7b480540800101080038f03ce65033e0894f8000602143401021c6018001c080de61000780802a0b471400080196f4002202bc08000e09fe7400543e0e24009c0801fe1001ffc85c2080004903aa88801406b65000163eff7c0026b56b28004207e1c4000408002570cc0b4800c087b4c9000024800606b148004ec394bc0018080047f09bd6c808408063410003e4817604f228007008000a701678880440516e001000af7a000f8100000d08000c1da7291400c081959d0005f880043440d0002c,
  0xe50fc00820803d73001d4080544a3298001a132994004c052ee4000e080a1a5005dd0802e0800f95003054808c080240b003c1c8010080eccf0008ac804e0800101011880802408007511fcb7881ee080aa83002edc80840216c400ea0800c95003680802e080470f00416485580847b2d00018c803e08000c708000e901bff9004808006230036e8800c0801951001690807e097e47d000014801e15aec8009a116d84003808018130adbc48070085d1670000548012089df000480ba5a0000c08007bb09be988006080676f008afc800808007cd0241dc8034080006154621c805a08005d50051908066080191b19f74c80020800061080010d05d2c100d00217e00050050f8000845c93f8007e080246700d87c800405304c00323b4eb0002419a438000a0b45dc00180ceb14009c082e12700030c805a080bea900025881c203438c008c080095f084f94805a080016700be78803a080019101077c803c,
  0x804b13005f988042081258d000c1c8084080214f007c54806408008e101509c80503fed040006080015100e878807808012cd02c87880960801381001ec4805e164be000422e35b404703a68740030022edc001e18ce20008a080fccd00251c8016817aa0000c080835300085880b408001b70080a080a408015b50523b882b60800bf502951481501effcc0006853980000805d2b0000c03c008000401aeb000740809d9700725880220815e45000fcc801e041d1800180809ce3008298805a21f4d4004e04a7180014080003b2e66c0806c0848d1500009880780802e570007d881261addc400be091ad5b000030804408001df00dd6881a20800f2520f3c4801801b4ec012e37c318006462433000420b1abc015e080478700055080a2221edc0318b348fc003a480498000c080044f01fa7080148169680064082746d000360800e,
  0x3caca800de01c2ec000a080177b000b28803808001cf02e86881aa36e0b400040281c4002008009eb1d5a9c8046100003d8aaf2081e808011690171d084d8039ae0000c080007f3b46d8808604d3bc002209c77c7000018801a7b25540028080044900a46480120801693020f10802608026c301203480040804c99023a2480180804d0f01472480920d73a800220890ac002c0800e75030794801e0801073002e108012029fa4004608000b308000df399ae100f2080055114f77c810c08002770e748c80ae08013bb388c088072080015b08001a506c4a5000c091d0e300003c802a08006a10974b8802a080125309d71c804e08010b1001f98805c08010210011508036080007f1f4fec817213de8002a00804b430003c08032082892d0001048022036138001e080022d00bfac8024080134919a67c800e33a1d80006082d5950008d4804016fdac03240802e85003d8c800207436000300800eb90029c080160311dc000e,
  0x4c20fc020a13905002008dfbb0015008ad8b7000050802808009f50294008048081037f0004508060080022d011430809c1216f801d4080003504bed0800208a8e1b0000bc8060565f04001e08001cd0faaf0804e70783400540800223011af480300c4324001c08000611c1964804a23c6e0004c0800b89007368805608004450352e480180801105000de48022045ac8006608023d500185483120800dbd0034f884c2050fac000208040f900acd0801c080068529815880480a7c88000e076274003c121504001831f75c00040804b0d00162c801a03c8380036b3af94001208001bb265598800a0adf3400620808867000d008016080006d0289ec800224b29000240884fd70000b8802a0cc5ec005a957b8000163088a4015e080064d05dd2880245b3db0000a09c084000e0800095020ce080240805cd7001628800644039c0042,
  0x8181f1001878802c070c40000a080014b01b57c801408002330656fc80460800b571580e8804a0874311000094811e080051705023880e09dad8800fc080d565000ad0811259bf44018c080068500321c8030082d4610001bc801e08bb18006e0aa50401680957d401b6080007f07fa8081fc027708001405cc2000061409440006080035f2470488040089eb070000d8802c16e7f00016080067f079eb480de08379f300004882f6081ca6900008c807001b1740038081956b00047c800608004cf03ea40808a14c3e4002a08013c3002a9880400800d85002ad88014080128f008510800a0800abd0994148014080085d319e148028043fec002a1c6290007238f934014a080028700ac9882d6080405d000c6c802c83c9ec009a0803b5f00ba6080140a6f315000008806a08004bd003abc8074080007f02fbac801e019780003408013eb022f08800222bcc4003008013bb0044b48058,
  0x80d50b0016c0800c080020b05b6a8805408a56d3000080801e06389c00040816741001ca480027c08f8000a080004f08000713dd2a5011c080603701100c8030080045d00c3c48006164080000a0805f63021fb4802008490090000648036d789c0002e0801181053dcc800e080771b005c98804208000c1080029302a56d00ac08000b5080059f01afc5012201c8c80534080afd5004ac0819008005bf0139e0803c080e3270024a88108080d9a5003528800e0c79dc001c08002a52dddf4804809e85c001204d490000c08440510004c880140801615122450802a19dbcc00221d221800200803127010888808a0803cc700074c812c0804d05005a7c8144b874bc00a60cea78012e8dd1140172608268002ad628040080080631d00042480f402b2e40038080057700599c80523e81e8027e080364f00ab0480ac0802e5701230c80480801093320e8c80181a39dc000208010b1001c708072561794000a,
  0x8028df00058c803a0803b81000720802461ea98018c071700011a1d52b4008008012fd013f4c81bc082b89d00092c84840803d9101f5548134080244100109c80100803fad003114804a01b1f00004080035f2e3c388008080017f22a3088030599d5800180800da3005af8803426e920000e02c9bc0016150108005a0fb61c000208312eb0000e0802ad5400400762f6fa00008080044503cd7080340825b5b0000d8803232699c00765c2c68005c091de00028080f241000ed0809612a4f4001e0f03a802f402ba40003605a5f4000208006650849708030080052921793080a00c6330000240723c005e0ba870007208119e9003e4c834e0590d0016808003ad0b2aa080740804ded01f718801e0800c5f002aac80300e264c008e080006d08003a9050101004201a34c0008438a4c00420800139c60a28800a08000df080044f03399d004a,
  0x802b2704b52480100803ca700ef34804ac7ca380094043bc000361c50e4004e301278014a08248630009fc81c80de93c0266033a4800ee429c6c005a080491f002508801804d0b801ee100bf4007082a67c0014059aec004eb3c3c80040080042d006ac8807a5a12c4006c08abe57000034804616d010000608183a90000cc8002080669700eba080941097b8001a0aeb5400123fcda000101ae380002c04b68800c606520c0030289bd402860805e0d018870802c96104805740801f8505bad080060801163039d8c80142dc38c012a080122b002bf8801409d7c0000a08b47c00480e09ac00080ca44400102395bc0074158f7400521817a000b008005270927808064080051b0300d8800c080080500a6e0800e0803ebd000ae4803c0c6e0c00889ab3840014,
  0x800067080026907ce4900123fefc40014082343700010c80180f66f4003006fe8c001e080013300cfd0812a16dff401aa03c19801b6080028d005cdc80c008003d15d5fdc8026678d3000880800095032ee084da08d7b0f00003c802a080050b19bcd88012219954002ca6c2340042080690d00f848800c0800607a36d00808a0800e1d073564801e08009ef0016d0800c101b18000a39a8e4000808012410fe77c801e52bc28005402e2500004080008304ab38801a080034703781c8030080098f0a732c804c0801bd10d45d4801a0800259080035900711903129d187c010c08009771949dc816a487a380136080022d015234800ca945a4003c08151cd000144817a08006a3006108815e0802fb3027a24804e0801d3f005630803c019b38005e0801319054ec4801e096f600042080005908b974802c0253fc003065ac5c000c082db0300005c800c13b92c0040080d50d00036c802c,
  0x31ed98001a08004ff08cbcc80cc1233140268080298700099c80480800eb9026d9c800608027b30a3ef0805608000830ab3f480a67583e8005c0f464003ee08970cf00002481e60800f5b003d08808c08008ad039880806004fc400016d4fd6c000c0807489001dac8018080733d001d34807a0826c27001018806c0800a7502f380800c1bdb68007607e87c00244b1b0c008607af78008406b4e000520802795017e74805c024f44010208000f10212c08052080c5a700525c8006080141b009ab0800813390000220819cb500036c816a081225300125883e80806521004ba8828a0217940036055688000c0800241345f8080589a41f000542853a8000c102270000e080a5a7002b6c801821608c004cbccb740036171cc000140806d3900d808802e080016102163c80ae5b75e00056080187d00138480100800e950737dc809e08024cd002ee88058,
  0x80259f0f115c8052080015b0306908024080204d001248801408175f30000a08016097966f00000c804e080378d001ba880140822c5b0009b08082080019903986480800330d400e20800c5f0031f8801eb18a54006c4bd9d400620e227000480848ba50000808070080021d03a6e08030080006d08000c5030241006c01d35800f20805b790016c481b604355805222646a4001e0800ce50013e8800408001a308009850095d1002a0860cfd00003c8018051a44001e08006f1537ab0803614ef44002019e13c00dc080a931000834802c26cffc0010082e9c000e0803e0500536880f601ea64000c42baa4005808001910104dc80120801393045300801a2799ec0040573bac001808009d9436a4c804e08000b512408080185f0c10002418c1f8008043571801300818697000678800208006471050148036a308880004068c700006027054000c18e1240072,
  0x8011c30369488002080368f025ff480a6d7f0e8000c080a79300d89080183815a000263750bc002849dbd400260800985057d7881a40801c5518dfd0800c8a5af802b008002578428f88116267d64001e0265d0009c080020b01a49880c40807217003ed0802a08f73db0000248012a750f800540801a05000ed0804a075c8c00183ab364002a080023300cea880f427729000380acfc001c08355c00080080001f0724c08028065e50000e0808021002624804050fe14003c080128f0b457c811c0800f7f00556c8046080d289005748803c5a46e002d208012790480a4804e098878b000020819c6eb3c800b40216c00024080a24d000618808c080808f000fa0800a08000a3088af480b6081e089001420801202ecfc00a008004b101235480202f3d44004208546830000b880960802b1300505c80780801ef70342dc807007461c0176080071f0e5810804e,
  0x1529fc005a082443300111880900803aa90096088054b5b3d00100081aa29000b10802a0800c2f023c1c800e707c80011e080045500738c81d00801f7501405c84860800f670035f88030148a98001c08003a105c1008066080114519d124806808beadd00004480220800f7f00ac20800e08004fd04a21c803a30c4b00008735980007e080340f00197c805e080131901d748804208000ef0578f4801822b9fc00423e1990003c08b16770000188042086d64300012c80ae66ca08006002c718000c08012d1163da080d808002690066f080140805dad00128880600813e80018080aeb9000218804c080062f231f0081160803b23001a0c81ec27bee405da08000590800655060a99000608162d10000cc801a08028db06ad6880360806811022564802e7b18c0000e765734006a0b1390000e0802ce900079c807e2417f800100801e0100ade88080d27ec8000c3f07000004080076d0072a88060,
  0x2a3a68009c130b9000320838bf10002b4801810675c00069ee43000164b648c0090020e7400260802afb0013b8802a1080940042080018507df00800c1d7d480012080163d0aabf480a2080005303748080160809c4900bc7c801408005cb6f44d4801eda1410003a06a794002622d17000040800a61012d08802c08004ff018a9080360801de1040a5480fa08000258375d0801408031ed0017788028080074501747881fa119e1c0154504e4c051e0892e07000020803602726c0094081925f0010a480180570b400180985d41000024804a08004555e43c880460802f57001bfc807a08009ef003a788018071fd8002e1171ec00742ea234004e08003e508006bb005f990130081b9dd001398803c08003fb08005930057f1000c021dc8001e08128cf0002f4801e08001cd03036080aa08120770024ec804e08008152a13d0804e0277cc000c5b096c004204a1680006,
  0x337f800920800a6f0016e480160826047000588801208163d9001554810e1a38f8000e0863ec90000bc809c0805e0d006734804e080277301668880c408004eb13e9c081082c1f90002a0800d81006504800e06e9c00030c0826000a80800097038090802a080032908004c7013a8d0006656d70004c082728008089f2a8000a080f7eb0021248026202c18004608000c5080035b0129e5003c0c042c021601c1580186100002997107c826a33082800ba17319c003c08017e900cdec800e08085a5005ba08084099488001805f458008e08001d326cdfc80202339ec00a60363c0001a080083f032084806018a024000c0807d59001534801210315000d208007db0f51a481920e84f8001c1880d0001208010b119eb04800e24fcd0001e0804c8d010174801008003fb01a13c8014081eedb00016480e804563c002a2ff538001a926af40496,
  0x800095080023b01bd9d00c40800cfb00bd84802c01fcf400668f32b8002e26028c00c271c37803ac08000294a61c08114080010700ddb8805c08000e3080017f0301a1002808108c7000210805065a890001c0443b8002a082f3a100045c80060804327000df88002080653f0011e4802a080e43b000100804e080476f00e86c8066080585d0099888024bef6f000283945000336083a69f0005dc81ce080cca3000198815c0cc24000142a8938008408008c30ef5d0800c71cab8003c8bb380002408047c30483c8801c56e200002008013d904024081de0801dd700690c8014054c1c0016816ff000300884db7000090800e08005ad00fbb480480800e1d1cc394802e083e0e300007880aa080020910886c8036214958013c2e8330000808051a1004c008022080c547006084802a0800a67031c38800e216b84004c428b74019a08003e50a568080d008655ff000060834a082df830000948082,
  0x668c40009c08041e7005bf8801405926000e214ae4c00120806c67005088801404d870003c080486d000ab8800a14f88c007a0854557000050801601c71c00567741e800d20859a6100003480820841f9f000270802a08052ff00a35c817a34def800ce02f44c00cc08008bd0a30e483e80ce1cc000c08006c5044cdc800e027bb00010100b30002c080685d000ba8809c08030fb0024e0822608001f3007ddc8008080e56d00284c801623bab8002ab97cfc001e0849ab90000a8801e0804aed00035480744aeba4012408000e501a96480680806a4b001b4c801c0828acb00008481dc080010703985c8006080451300043080280800653402600805a0800dfd01bffc807808017a509e0dc807e0f3a20000e080059331039c80ba0800e7d2d6c7080a80804393041f80832ed757c4002a08010bb06def080180361e0002c04ffa800460ec37c006e080300d0007a0801e,
  0x8055d900030c8138268a64011009370c00781a0c44002801c2240134123a3c00100800043080006d050a8500ec0e92f4034c283cec00481818840026080f5b7000968808e402b1c003c08168fd000294801407c6dc004e06fbe000c408001c9080037302de29010408000c70c9c508054080014b010fe8801e0a66040052081b1c30009d880305b54f8005026582801f62f646c002c06c83c0024082c7490001cc802208008bf2455988042080334703c294803003234c00241b28d40030080217300186c801a7c8668002e080649f011394801408008c305b0ac8118080064911c28c81044a7f3401aa0de78801740840463000040822e01c26400161b9438000c08000a701fce08038080017f0731908022047fac004a08002230fea68809a080aa1700257480240a5c3c0006026c10004208001a54c2b4c806c08bb87f00009c805a,
  0x80397d05be60800c084dca500007880841cd64000c802d25001fe080358f02774c813c09d50c0092082a197000058802808004196d2e88805a0804a6b007ee4809c01c85400720801087392b0881462b9f9400780805db900152c80360208d000460802e0700072c8074080236300c10c802a907378001008008ef248a7880b0080033d0116c880e20800f4701ff2c81f202a5a000b08edd40001eb25f740054081546f0000d4805434f8bc008802a8c402960800083a1b23881ae080088300bf7c804e072c00000e01f4cc000c040724007c2d422400426d13100024080010d04c068803c083602b0000f080200802a250011f0804816f3c0001208a411d00002c803408b575300006c800e08bb207000058810808005d115df5880a008dc4f5000018801208000615f274c803c080135d0acc7480ea0dbdc800120891463000054803e10a61800121d9384001c,
  0x36ec0001838cff000240808261011648809a3ae12c00381413ec0018080025f38f68c806c244f84015a08005c91279688060080106900be6880060801bef001eb4803606d590005a08092b900048c80306e8044003e06992000b804bc90004aabd08401ecd513cc02e80804d8d01f18c808422ce8c0058080baa300170480020c2b2800040800e09029bb08042ae8b5c0014081d4cb0000dc8028080010108997c8050040eac000408001750121a4806e08005b303ea508010142170007815b7600020080062b0107608028195330008a0809fb3000bf480e6165df0028c0800565044b68812e08006230a7dd480060a1090008208016af0759cc80480808dd30003b4803c090594005037b1340016080295d007488800808001150161d8803aae897c008608000ad080017b2ccb19007e0836bd10003d4805e072870000808012bf02b5808010,
  0xf4ba4001e328d08009a080080f25c19480120800b5701ca708086080155f0324a480060809ebd0002a88016080044504a9c4801208011c509391880360800c1178f18c8252080244102a6a8801a09e4340006c02128008e098124003c1af214003c0800859004be483302545bc028403e00c0012028be0001e0800089032adc80340800ed100c78c80a8088db0500003c804a080085f00b318800a080010d02c69481400807f87000814807208000a7c228a080040e6e680020081b7cd0000888006ad9134001e08021350749f080520903fc001408033730008bc81d4080010d038cfc8016055bf0004e0872daf00012c808a080c767008040803c0594a800180728880042081e71b000084809803e8dc012402a29404e8082051f0005848090080115f00175480640800595002e74801407ed1c00760807a650024908036756dd400720208800018117b700008,
  0x800fa700c1d080120312a4003473752c002012a6e4001007d604002097a164003008019ab0d0264803a081b8cb00123080140801349006c58805a08046f900acfc80041844ac00ce0800c0b07d570801008007cf01a5b0806c0800481bf1ac880de22845c005601e370013e08004d57d59fc836008233230004dc8510080341b0298e48004080017b028b0c8006080010f05b14080322f857c007c04b5c40080423d94000a1fc2f000140837cf10000c88046673c5c00080800df3005684801834796c0010080ee09000b94807808009e300be5c804208073ab001fc8801225863c000c0800757001e6c804294bee80084347700000603d6d400540800fb5001c148002080031d004e88802216d8a400060800175208548801e0800ad9029724807e08000e9015540800c0281e80140019ce8004e04881400fa023d48015226a10c0078,
  0x80137b02d1188004080202705b83080320800b230ac8bc812c05250400e479c954001c08001c111eb6c80900b47d4003809520400524b2ac0000208012d109bda480b814cf7c001803beec00200872fc001c0926c4004208002b3029460802408565550000d880142b0a9000240bf6f80018077d88010c08005db16086081d6082c03900005c82bc08000c53cea8481fa26069802820831bf100062c80a208029830815c0801c21bda8004e080059380db6480660801ecb0229208050080026986420080220890d630000248030083121f0005f48012da8158002a5760cc00425c8860003eab160c00180a74bc001008bf11300003c8002080521f006df0800a01c1dc007403bbac00f60800557020ca8814a1b5d4c002208cfb030000308770168b30005208008230a30a48006080a82b0021c08002061924000a080127306b568808c,
  0x1ac6b00018080dbad0043c080240800dfd0016588016180000b6d26248002024a58004008000350547f8807808010bb0025c880560752d400603f1984015608019b101ffc081a408010af017578864008008e9041568802a08015c501896c8006084c807000078803608065c5004a94800e080a3c7000590800a080229f0047dc801e2d54c0005c0430580034080014b01b2a08006cb4fb4001e0b4d6800020276dc004883fc54001007bccc001a0800a39007330801e6efcd400d86490c400760808047002928803e08001c9032a64800408011f50010bc80180806b0f0011c4805470c824006c2d594c003c08050030234248026bf0ce00028080613900b070803e0370640076082351b000588809808003df0ab60880dc07c38000c003a800045e0801567001f7c80344ed4ac00020800611047218809a0807f3900dac48020722c840076080051506a9388020,
  0x801a8901c1fc8042080023b006b0880280801d4b19435883c80807e9d00ae08818608a38d900001c8006853510002e8e920c0012080552b01b27080020816e7300017c8034509f340012117f60001e03be5c006c100003b101994807218d5d800260803daf00da848022499a88004e093248d00000c8012931818015c080031d065e2082840802cb7005f98802e08000ef0dde44803e08007730611c0802a0446d400100290dc00320801025351f28802a02cefc0004081140b0006b4804a08007eb7c34d8802e08068b1005e1481fe0801241009d20843e0800101211f7480141f16fc005847f7e4006e078dd00006046e64008a082d97700025080ee01e03c005008093dd002ddc801e0800829032848805208009a300b2ec801e0800185011838802608091db00a3fc8016080181d02a3c080140800527004888800a08008a53f7164803c5cf64c010e089bb00066b6c544001a,
  0x80003d080006b0569c500186fdb240036765978002026f3a800642d9f30005a0801777009f54804208025730d83d8804a08041650047b4802e08016070702d88012475f14009c431154001809e860300000c802c056854002a13823001c001a1f0002408009250275b880ba0804c7300d134800e0803cdf00cc58805295d77400802772dc0132a5b9b00508081260d001260819a6ef75c0010081c9c005008608f90000d480b4080e833000d0480041709c4016e023a6000240800a990b63b8802c02fec00004120be8000c082ae4b000060800608301910006cc807a7463600028093cf0000c08001a5516ca8801a088847500008c801208031c7010960802408047cb0004a8808a0b7964001008002830800301028d65020434d40c0158080aa5d00785c80360590c000ba080277701e46480d2da5928003c0bcd50002a0590240018,
  0x80047f7c27008072314144000a0801e25001c38800c08000b50cd9b08048074fa0001a08aeb3300004c80a204a308002808001f739b1d8801e02b584009848151c002a9ffbf800280bac78009009bda800b0080297502b7d8800427b700002a5e1dfc00260800599320ae08010080151f08454080180538500072a3482c0236046840059a08f17170000348016b3a4e00018080127d0143d0807e0ab36f100000c8008080bd3500041c801c08050c900030c802a0e7d98003c08099490103e0801a0bb75c00a60c1560003208008ef003ba48108da293c004671fb200050090e00000c07f50800640824ec90001e0807208001d3016f2c817008032d100397c804c080195120c9f4803c2dfa2c0084081759100029480a4080328d0056fc8222021458038408011c300875080a8080029508004190094a10004046728005608280fd0003a4804c,
  0x404fac008a0b03700014080a5fb00053880844166800004080016f27caf8806819f628005a08015290011fc809a080005302c7c080208ee880000a10950c007408ae44002808002091f19f480986342ac008e0805abb0005e8823008019ab00b788831c8e0170002006ef30002408121eb0005d880180f0ef80016080130700135c81640802a4f0145dc81f20808b570001c0802234719c0014080971500025c803c40ad64001208015910076e880701a84b8000689955c00720804d41017178803c08004630f47d0807e25b594009c080051b236c4c8018318bc4005601e56000b8d80ff002303f5ff001bc0eb888001006478800840e8710004e081000300126c8024057b94001a0a41c8001286fffc0036080098902b438833c0800727ba94108292080059f28cb3c800c0c2934000cb3508c003e,
  0x8008e1c14340805a0800ce300840c802a08007cd01abf881ce080224b002cdc805c149dd406d030a74c0038080010d07dcd48012cfbdd0000a7c8e340014033a24002402053c005e12f270007e080457f01f67480060f283800180802753000768800c0802bbd001fe080080819ee90012b080243ae338004605793c00300803577007bcc802608052090029908058080017b05b6e0801a0801c7307075c8036080bb430040c0801e080023b30589c8070080062b02b14c800c0803a15004a7c811408610310000848278080041b0ee4e480700800a570cb09485e208004a351b730800c4ec8e8000ec5933c006408099f10005ac80260ad218001e19cccc0024080040954764c803c6762c40036080aa710010a080420b6734000a4b95b800180842763000138801a080013908006b900d6b500181936cc0006087c561000058801810c628000608010850142648022a2af380012,
  0x2f35080062080262907f85c80520a38c000540800293006ca8800208046df00161c8046da6358000c337950000808006c50042e080660c046400346136ec000e0803b7b00667080420897f0f00002c804008020630753e480201746d4006c080158f01704480b8082a8390002c4800848027400120367f0004c080006508006d30320b9008c08112e5000b2082680ac710001847472000e4080ee63000558827e8495cc03cc0cb70400840815683000314801e08355df0007008072080258100317c8046a0fad000200803bb9007b708012226f54002e080069dab8af080180d0ce000140805c8700d2e88036054fa4005850e1dc002a44c418000c21aad00036084490b00044480e6080388f007d38802a0802ecd00058c8004059c9400ba080025901a748802a080008314b974801a6cc860008e9795b4004405552c002201f908009c,
  0x2ce3e80046080c95300033c80cc08218e3000864809808137d500170c81123dab200060080045d00c120800e9cbeb4001c0800cf10f0c0c801ab16de8001e080175d00ad8c800a0800199018258803202207c00241359440012024fe8001e080bd9d003d9c80f602147000ac847d580710080f475000178800a0805d41000804803811d7f4009008060530025048004088751d00009c801e082c383000090802a63a884000608099fb000c3080363316740056082464d0001b8801608004c100372c8002394e0800b830a57800480433c800360802f81002304804e080035f1440c080141866e8000a0ecc0400080800a816a06e4809608a384300002880780d1c68001c04e1e0002009506000300802f0500fb8080660804511034c248090093e7db00001c84de31e5e8008a0800751053a548284080017500ac64802e0808245000f6080727fe954002a,
  0x4f010400320242900022c9be14001aad5ec8001030553800740801e25001a9080640809215000258801e08a8f4000e0800e6b06131080222895e40194082050f00019c801c62ffac00080211f40006292e50004c080032b2f15e8802c02caa00022037d1c002a035958000286f3cc00168af8e8000602916c0032952dd80022080652f00051c8014088beeb0000a4803a08b0cb9000048807a021f1c004208000ad19c6708388080bae30008408042080152917127c839808000d3017b9c80480800b7b002354802808225c5000684803e080107b03aa30809c0802a6b0233988036080094900190480a608003597b00c080860808fb90101ec803c08011a7001b74809617ab5000406179d0000c0ea2b8002a08006d9080083f00252d00020802a97067c6080100800065a49700800837f6d00046645b34003e27f448002808001e706d21880e0,
  0x8002330391b08008a14dc000784adad0004608414cd000294802608329e30006c8800c084f6df0000a08064080006d0244c880200801c2d047ff880700803e090003a8806e08018b9001e7c807802134c0004080006bb19b4c8066080051586d0a88036a3b354001e08005bfbc14b0800608d39c004a08004ff003a30809c086a2b900002882200da92800ec04d6c0057074d52000062b0d5c00660801c3d17aea88076065d3c003c081d65100014480060284b800120801ab10635ac804408006d9002f6c8028028dac001e080138b07b660801e869124003c080215f06be2c801208be78000c08000b3547b30809e01e0ac000a8464e0000e13c27400161456c80006c69864000208033070016888010066858002a0345e400726459f000300808413000db080780977a0001a5426fc02da080031d00d4288416c30994007c,
  0x8009ad0063ec8022021b4000060815e47003264804a0802e3f00a8e082e2398da4020e08001610ce4c081e6080013319815c81ee080040702a5688064080044f1c34d0800e01a434002808016e1001584806e0802c87000bf8801e15de1c000a0800c91443f588012080fb1b00111c801e0862357000168807a13cdcc003c1d775400580801a891ec3b480500800e7d00aeec80281502ac001402efcc003a0800a8b0347d080480800059080014b781fe100141c6b28000432c730001401cda8000a080049d05e0448068103e7400160804e1d03a458813a085bf370000748054080179f000cf4805208002e300ddb8801e08018d70013ec806e0801a1101c660870c080026500cd6881b60801bbf089a9c8030c647c4000808064c7000614803408044f90136148014080378d050ce480180835e6300041c804622d8e0000e080553d0004fc80340800a99008a84800208008230036e880100804d59000ee88038119678001c,
  0x93a54b000014801c08002c50f5e44801e084d7f7000150801e0821d330007d480421a3a900032080246701cfc48024081c3390010f4800c84071c000612ca60001608000950fe394809e0800fd10c2ae88028080169300703880fe0933f40010080e52100107480a4080050b002e0c816e7e06e8003c08147910000b0802a62f9e4004e08051230007008244081237f0002e8803608054a90007d481521e43a80034080005308004ff08a301003c79738800260d75b400289f360c00120800067477c188006087f9df0000e4803c0800e350311348018071e5c002a0808b210003c080860800cb32932e4806c02110c004201f1780042080358d01522c80040800503002dcc8344080790100248c802402cac400ee08009c701332080180800cbb1ea350804e0a8c3c00540803dab001b0c803805f1a4007c3ad9c4004a0b4a7000a60805a850002dc8008560a5c00581108140050,
  0xc5da9800b40984c001fe08005cf03d074814a0801931002cd080141a34080012081a98f000604803a080fbe30017108042509c64008002339c001c26de64008a080119b477ea080320800b650025cc802e02c52000501c3840004208001a56fc32c80665b95b0003c081ba0f0001d8802a2f1e74004c080006104b30c800e23f9300024080130d00ad9880c0081d1fd0000b8803c0803bc3038470807e7292840084037e4c027a08003a101bc7885460457440036850bc000021ec92c007009b3c4003c1b8e2c001a2246f000180802c41000580802e08020b1001404802c08b4a81000044800c080471702e6c480120809037003c70803a08003372050bc804a0804429000bc880540801945027aa08042296df4000408029690022d481e0080136d0088d4800e080292105ae78800608001eb080021d008bfd00041eedb400021023a000600806faf00f460801e,
  0x42691c00cc070e4c001e0800713002e6080c40804a6b041958801808046c7018e28803c080064701a2b080120803bd100e6dc80ae10e8d000560805f77001e8c8022080001f20460080b40b8968004e0803c0d00042c8026063dd000cc0da768051c08de1c7000020801c080f8c90047b8802001eb08002408009ad02cc20800a08008bf00ee8c80542b862400ce080149901352880baaf1a9400c6080005308001390450b9003419f2600036439ca4003c30d49400180647040078357c3c014c0dd264000a94b0f000ba08030fb01953c80124e01f800420814c750002f4800608002519e4af880da0801a690f15448168cf5344004c20418c00081a980400820801003004f68806e08002e310d04480f008002bd02d704811e0802a650011a082ca08f90400080879d0300008c803416fb6c00023941b00012080134900cd0c801c18b85c0066,
  0x801df900233880a835beb8003c03a5b0007808149f3000100804601c1ac022e080036d17d79880aa0f706c0052081360700102082c4086332900007880b40800301301830817615601400540801f01098cb48084080ae8b0066bc8046080017f017ef8801808004e11565b880548676f0001408560ff0001d8805ecec40c00080800185080037702e055003a080045d6ef2c880682132c8005a020e6400660801c81001bc8800a082092900009c8026157e6800240800f7f00149080ba0802d4d003b84816c0800191af8ccc816eb018e800680814a4f0003c8812c08001eb03d480837c0803e330116e8801808f7c5d000018800823b468001c0803c65005eb0802608001af0ad9cc804808120d7000154801801f92400580628440044080005308002cf13478d00340a5107700000c80f80802eb107943c8016080067f03d7b8806e0800623008d94807e0498b000220801ff3000ffc808408001cd080030101b5c500140800c7300988c8144,
  0x800e1d0062d88024080134f11b120800a0801085000f9c8036080121f0046e080020815d850029a48064080024b0266c48098080098907f30c856e08005993209b8804208112b10036fc802a94d6d00002094964001608212d500018080540802e5b002da880784d3568005c299f5001ce4176c40012af267000e80818abb0004e08098099e859000010805a088b1470000ac80b80a8cf1500000c801a3c03b800120802a83006e448012025f30005e0800119019ac480422b11f0000ca54ba80014080e8010011b0802eb747ac00ce5bedd800c408000950aacd0825208006d36abc84831e0801b23000d50805c080035504f9a880281d3c58000872d88800bac0960400460805a5b01b10880422e18bc00803163dc003008001a3010f548028080049d06336c801404270c002a1cf4180030019ca800120c775c900000480ba198010000a0d39a40032,
  0xccc48002668b8f40052475de80006080040f00a3d480020807c19003f58803408024d70072308012083228d00018c80443a774400480800bb7001724808a083372b0000a0804608004fda5be8c805426d38400ea01abc8006e87b77c01300800713004c1480c0080080516dbec80320d9d9800400e5848000602cf64005a2569980008081c891000f68811808a5e6b00001881b8922bc8009636445c00280ac3bc013808019db0019ec80180800dbd07730480785ecf8c00d2d2b8f800180c1f68006e0959540048080035b4dad24804c0805d95016fbc805c08079b1003694800c44e1ec0006080006502a0f8c072087c68d00010c830c080800f00031c8078b88d5400460800d8d001f508078388b60008a2d29ac003801d1a400488509e400a0080005904662c804e08004cd18351080540814233000378808ca6e3500024,
  0x3d318003c0802065018aa0801809471cd000010807005073000da06547c00a20800737002828801e536114001e08009773afca080400800a7f016e60801464857800a80bf2b8068408000bfc2bbe0801e08002873acab4802808873eb00003c8026133cb8005a01a94400a2080163d000af0805808090c5000de080600805e49000360803608001c91150a4801e080074b0155588036080179b000a2c80ce0806f7900059080040800199b47f38800616f434000c0b8efc000e080159701b998803a096fff900000c80060803f5900a69880140825b31000800800c0579b8001c08000a701c170802a0801567137784804802b86c00960e48a000600800a85004da08126b98434027e020b48001808011d714ddd880460800b1500e004801e0810f570016e0802c4a3488013205706400ee0e3fe8012808028ed03519883360800b5100b39c802a056698006c484ae00004,
  0x8005e7552ab0801e4f43dc005608001e70086c8804008001b70541f880620802e25040d6c8012087080d0000208034080045d02e2488012080c59b00053480860828615000068804e0824a5b000104809408000972e0fd48014037664002e080730300084080543b94d800d40807db7005690802a02977c001c278f1c0012080004f07a7c0803602909400308e5954003c50f76c001208009eb2a5dd880962182a400b6020e400142080211300ff0c842e0801763001a20825008001990537c080d8080017f08002b300d6b10084080036d0042a880141e1b2000340800b5d005fe8800608184fd0005dc802c092d21700001c8004080070908d7ec80a2186528000c7cb450000208c6bad00003480a008002a103252c8006410460008003592000360e38f400300804a230005b4802a796ac0002a0812dcd001204801e0591b000b802de400006080326300a43480140819469000224805a,
  0xc448c000c03e0d400280829759000d1480260851aaf000280802801b5d000020c283402b2080af3300131884c20801697046c1c805e080050b0a44788014c4ef20000a70476c00a8083af5100024c800608015c101b750801a0ca4e4006a08005271ad948803698c4b4001e08002bd0411c0803805be5001728343fc000c069d14002a080cb9f00858080240859291000078801808010510be248803602f85c00142f52ac000408000bf03acbc801208011a5002148801408008e9005aa0800408001f75e02a880ae080664d000fcc8032077dc8000a611a3c003e0fd5e8001631edbc0026080d12f000370805e080013d02f55c8042045e70003e02464c015c2eda74066014a614018c56d7ac0010080629b018a8c804208145390001e08012081b9bb00027c80603a8dbc00060803577000870804408027b3000c9880360804801002df48046,
  0x800a8b271bc0807e0800a2100d8e480c8087b2cb000044814e21a428004208025d901490480320a2b50000408031a90004f880300831ffd000528802052b628003408000fb0674a08108d2501000921b223c0028080023b25566c8014080aea70001ac80180731bc001815138400521557f001080855e3500012080d40801625099778805e080037105bbfc8008080071f295f3c80700800cb900147c806e08087c500d990815c749fa8003408403d9000510802c3dc7a8016008002812db838812c080021d013ce0809e1967bc048a083cc8b0002d080080800f31022b40800604f334000a08035ef01272080125228c40002756628007eb3afc40052035a18004208009fd02e944809208006b9015a708064085eba90000a8804201d22c00480e3394008a08089b90099c080f219b6f400ca0808a410011e8804a492ac4000608051c100671880b40843bb30001c08006,
  0x8038e30004808084080124703b6288072080ded1001c14801e8eb4c801be74e56400f073a7440192081a993000d18821c08001a50ba6a08196080013d0653ac802408030c700c6e480a8081224700015c8002080003d080015b0ec909000a08099cd0015b480680809a57000e0c80160801b410016088096080277f0021848008080b82b0001dc8070080281b0a9b3c800c080003b10c17c800206e1d0000408492d30002e8800c08087a1000870801808248e30000c0806008006bb108d8081040800097095df880fa18ac2c00fe0800551be6ad882620216cc001a080048100a730805808236470002a0815e1509f40048080035b057044804008227fb0000848024080045500693c801e08000a714aa50808402f3e8005601b5d4026402dab40144080b599000dcc8046080074b019e008054081ad310005b8801a39fff400960806221005c48800408000650800101028351001808003cb0057c080148714f8000c6900800082d3ce54031e,
  0x8013f3006938803408859000263e8e1c00ca054ab0000c04f2a80014081ee950001d0808e0801ec7000c9c80269215480096080690b01f86480e208028d90699188098080094d00e7b883ba4b6b5404680847797000044800c2a82f4000a080003b059208801209c153900000c803004365c002a01d04000060800151089e8c808c080245f026fbc8066595330001608043e701bf3c808404359c0006082665f0000f0804ec36c24007871d3cc0020149e0c001c0800b990e409c805008001cd3723d4801808014d502e1b4806a080035f62737880d42f864000280818c6b000ff08134664808009c080157d0022f0804c0804b2500d8188086080db730028f4800a68f9880018080d4630002b88056080184d08a25c805a080d199001c28805a03b47401800bc9cf5000004802208c861700003080961ae254007e0802f2900244880600800529017d78804403f2600010,
  0x801e170a5308803c41117001c003a8f006b60804faf001b4480040802d8901eaa4800608070390069f0801808000b308006ad015241006008001a3080027708e0810032080733d0019dc8036080af5d000670803a051e7c003208272e3000ec88060096968000a08010a5528da4800c09da940098080041b0075348060052cdc0046082f0a50003f0804a0800ae58dae7c801c028e24000c08001cd1424c480121bdcf8007a6010ac000c08085a5003bd4800614f7d0003c278968002253564401ca1bc50000ca22fb6c013e081f4ed00165085520802e37000fcc801a080019900da48801208009f7128ccc804c58c68c001a9092c80078026188001c08002e300c0008054080102101345880080800469840f08800c9bbd50001c049bd8004808001a50eaca8806e0807741001814801e080ad650084708006080eb39000e14800c541ab4003c081199b001f7c803c0293ec0012,
  0x7379c003008007e102b78c80f008013af08aaac80660a6c60003adb897c0012080033d01def880027ac09c001e077038000a091fe7300003c80120804f09000e70801a05f94402400819edf0003d48108080544100064480280803a2b01050c80c6754a70007e080326b00348c814a08006c504152083f60807fed002acc8012080015b4913d0800257ba040006080107b43b2c0800a034aac005c0d294c00340801f4900603c804e0800989001d108002050ac4005a08090070087e880c4054cf00086081381d000584800c06752c00f6080afb7004f6080160e16fc015c08187390000b48072039a9800740800a8b00e33080c002bc30002416ef0800042c1120002a0529bc00868cbfc000400800fa70033c080380a4dbd300001080e803b10000b624b3a400a001ea5c003e0800b1b08f578805408001b757fef080160800a9f8e25c4800e,
  0xe941c0072080095507f420801e080132d025e5c801e6c8a08009c08036d1030d90800437a6e8002c066cd000041bbcb8036c04fad000a20806ff1001d4c80780800ce500369c806e037fa0002a2b69e4004808026290076b4805a10fc7800280808f65000318810e0801f9700b58c813e08072fd0076e082d629f09400141d10f40066080118d015400801e79efdc001e1a4578001eb82a7c000c080040f00ec2480600478cc0040a495bc001208000df7543b08068082364d00130080180803e8103a3d08040755bb00026082187b000154802a586df0003a0e11a4008a2e4fe800200802029008638803c0789b001c0d36770020c080a44d0004e88258080044901a588800a19fa7c00020808a770031308004215748006008080030015a880d8156558000e08131b30029b4802408000b50831448082080008908001b104b6910002,
  0x800b2327943c804c2d51cc005c18a784024a0873f1300003080e00801f0f0105b0805a11bf3c001c12b2a400e491d66400d43d255c003601e098001c98f91001dc1b4d48037e032dc40016af02f0004e080032b41187c8002081596b0002f0801e0805d1300056c801c02796c00028be5c8000a083aa4b00026480360800125021588802a0800a935d9954801e080009d08002d7061a590048080684d000af8808c08f5a000240824cd70000888070061788009808031c70013b880640800dbd471cc082a8ca513000060801e4f0293d480540800ab501f87c806602dfb000044379b80042080319100a524802408006c517898c8018084067b00027c80a86cf09c011695afb00018081bb09001dc0801c0800581132588812c0803dab00075081dc08000c1080010d01c9b901f008002c50b80f880065ae93400680c46fc001209b068007e1a4c5c000c,
  0x8000c70bd0008084020058005a02db7c000c6397bc00740812605001c1c800c0804261000e74821a0804d8d000b888014080078d00ed70802408009e30072f8808804729800fe05e8ac004008012c1012ef4814c0800b4718f8e480b403d3c400280800337bf17ec801e0801d090044708008a542a000100ed3c000061038e4009e078f68000404fd10003e0800f9500145484505f3224002a08001670b7e808018159d10002e08000f110bb3480180800dc90021cc80267de868004c08064430044a0800c080013d00b47880f008001cf1f4e38806e17c3fc000c8fd32c001e08018f500b788801c0e2680009ebdf33401800826347000d24803408022310078cc805a54e6b80012087534700018c8002081fbaf0001008144943228000a02cea4001a022190007c0e6928003c084d0fb0000c0801e080264b0d575c8054080a39700131480d4,
  0x80f6ad0001a4821208044bd01793080f008117d100023081803ead1001e60802e0d006b4480160803ca7004ba88062095f9c001202935000466579fc000c13679400360337800030086457700006080320804a8101a774805808000c5080035906ea3d006808491d100003480dc0805f0901d1fc804208001d3092400800c081263b003af8801e4a3bbc001e0800e5701fbf0806008001a52b2090808c0814dcb00218880540300100006080011901abdc816808010fd3953d483400802e9309d0bc80201a3ef4002e08203e70000a8807e080006b302bec810a2c396802b009a2e1d000018802a912fe40050080813b00125c8036023eb8002e0b7084003e095346d000010800a07bbdc00120317b80036b170d400360800c2f0060c080b6083b8610001cc801c488ff40060080de4f0002f4801424ca1c000a0242a000ba08f4e400de08080230070b0805690fa940262,
  0xc13d730000048018080006503df8480a60800d130072c0800208002f920de9c802208000c10537188288080012504951883f0087a49b000168800808002cfbf5078801004d59800380a8cc80022083767f0001ec8006031308000e08b2d21000034803007f3e4003c04394c006a0800dc7001650803808003e50069e0801226269400300804b4903ab4c81181cb3e400c008011273ef124821c08001b10389f48056272008000c031e70003c080052f006248801801d37800540800b1b00196080c4080e43b0015a8806ea39844009a0802e6f0392b8802c08003050051d0802a26d76400640803929000e7c80a40803b1b00741480109b9ab4001e080007f080010d679591001e04413c006e0810da5000878807e11b034002a08064270014f8820a03fcbc005857945c00c00800727047124800608000a70804a8802058f05800b254531c003e080060727ec68804206d1840070,
  0x8009559f39fc82be0811cc5002a30803608017f300381c801a0801f51176c90800c08003a1005d38805a1e628c000a080246b002970803008756c70000f0811005d1d004900ff4b000440801849004be8809c080ad0003a08016c300b9c48006080042d00c870805608010e70041cc804606ac080014080076dc0a150800647d31c019008003b304248c80500801e8f03a69c800c01aad4022e082bb910001908018080279d0016408082080010d00d65c800608001df015270808c033518009a080771b00699c803808004a32d8354801602044800f00c04f802ae0b70f25000004806a080025f18fe88804221d98c000e15a8c8010e080290500110c80280803dc1001b5481200810283001e54801e265050006616d214007e0801b4f0027d880020c5edc0012080293f001cc080720c85840006083401b00005080b2086622d0000548036080283f0085808030116ca0022a08ffe40108,
  0x34b670001e03896c0028080cbc3000dec804229820000066e69c4002618000134e7238801e1a1a24007608010e7043f80802008002f9056bc08048042970008806c2a000680f8fb0014a080bc5d00813481de080ecbf000a8080120805cd701316480aa08011ab06966880780800251021908806408434050002d080c8081ed8500154080520804a6b000bc4802408001e70c899480e0080199901c2048214080680301f49481aa08007730701e8800c64f38000021394ec00220204a8005c150b800030080ca370003a080340e9ef80126080804700a2b4804401c6dc027603c8c8013e088691d00008c810208002dd07a0d8803c0801297324e0080160801b5501a4b48048081ce0500183c802408041bd02e5e48036080010d0800209073771004e2a78e4002008069970068b48088023e2c0098088edc000a08002b340236080480800281005bb0806260d36c0036080169f27eea0809a,
  0x816c370004a8806008000ef26bee8805408006230064c0801c080314b0006a8802408009850186c0802008000530a1e008048c05e10003c0802359123b488058064c08018808636800ca080b96300168c806208315c70002e0805208008cb04fd6480fe0801e710163c082dc080db11002d2880365049c40054233c9c0354080326b004484803601e9200036026e54001601f518000c0864de7000030805a059f34005a0c1ab8000c080059f0279f0803c042c180006080147517120480b6080ebd5000940802e080281301563c801a1608100010080187116e45080360804cf10010d48024080add10016bc805008023b101168480d608077410005108006189264000e1876180100082ec09000078835008007ed0023f8800a081429f000144800e3e4d78000c0811f890021808072080015b040454804c080026b0544bc803208f8cd5000020807c08019450178f8c4ac080785900c83080d630684c004a,
  0x8a725d00006c801478fbb40070080756b0022ec80180800d4f003d1480900800067032274805a072d5000c208007d30039dc804202b058002e08016a90036cc801806333c0024180001355328480320492b0004c0800623bab5088044083990d000590817e055a6406fe0806c77009218801808019c70227788028080022d4089788008cc5878000c0800d3d095690803a8d806400080800d2b52f06c80722343e8001240798400601c945c002a08c1879000050801c080078d00889880180800fd900b088801a080089b0c1e7c8070290ff4003c0847b0700003c80262faef0002a08297b900076c808418f9440034082a6d7000054801208020c3069e28811a080076d005dcc81c8031efc02fa080121f0140d08408080d6bd000120800e081362700023c800a1c8c30002c085738000a2e62b400560800649066278803608003350094cc803a080060d84ebf8801e08004930349a4804a,
  0xba79000d20c5c9fb000004807e3b8d50000a081ada3000d5c8198080d1c300039c80de2ef1d004040800089166418802841ef98007e080017f6d476c802c0802e7f00b3bc800a0800a49058ad0801a08037df0066f48046080a43b000270805a0a798d700000c8026081e00b0004d0803a0801c9900210c82421819e8007808000f1080024b01cf89001021bf5800aa0809cc100dc1c804e3578c80006080c01100037c804c08c82c0092020cb0001c0800c77852c18802c07aa20001e66573400520800017080006b0b9401007e022bb40098029c740078087d5c1000074801008009230596ac8002080102b04e340801e22d8dc003449d73c002a0802fb3001278801e08001912760fc801208005a703c978823008007db0028d8853a13ebec00ae08091ed00bd6880ae21d91c0016080002f154230802a06eb5c006033f0fc003808006fd00b54c8078080021d012d34802e3910200012,
  0x915bc8004c08000675cd750808c87b0f8013c080188501e5a0802a08009e3480ce48300849dec042212600800049f7bc000060806c73004134801e080008b034d58808641e784000c0f0b5c0072080040f008630800406e0e8002603c17c007208063eb00026880120801147155a94806c080014b1a302480a054c93c002a9084a8004e0806809007b0c81104aaacc006636c760001c363f18007a3fec6c000a026820000e080ab190046cc802408048ef0004fc801c080493d00192c80140e38e40042082296d0005f8802802362802a23991b400de5ad198020208041350004bc80240e1864019808267790002ac801a080a10f0005088006d5b2b400900809bb100208c80fc060b6c009a1c56c000060801a35001c5c80cc080685d00a3448018082f0ed0007d4800c0268a4000201cd5000a83e1e800018,
  0x745f48010e1d150c010208002f50164188030080abd7000e1880ae080963d000acc800a20179801c401e9a0000a080e61b001b3c800608051970092408110080016f4e06a0808208037c90006848038427654002a01c7c8003a08107470004a481b808005ab005aec80ac7ab85400c83807340076bf0160002a080071306b72480660800133a53600809808006fb2468b0810c0800ffd4fb22881be08070790031b4801007958400123574680026ae0614003a0816057000b8880560350e400dc08000bf03ae0c805a01aee001160821187000374814202925000080ef0e0001eb097dc000608031f700159882a40803d73000b708012082ce63000054808a08000475496d8806814d50800600809751004808803413bea0003c3c937800320abfbc002408096c1006814803408006f7047acc808c0800049080010f1a5785001e0801b9d0404c080360801c55054b0c8126,
  0x801edd12841080300800d010028f08018089777100010080720801f510213ac801008063770003cc803202b798011208008e115696c803201e17001560802e8500080c80640800c5f00774c81620801a5104900880b0080018508001a5024b0903fa080023362e1dc8050049ccc000609042810000588004019cb0000c080019100b8388018080025907c3c8809c0800445006db081b20800a670067dc803608008bf027980800408006df005f888014090d1470000108010087797b00003080329d7f1400425966080004080586f0006c080743701f80022041e2c003208044db01465081183a3f8000f0080f8cb000120808402875800801676a8003404425004be2ef33c0024579874003c024a04003a08033eb04cf80800609e0c40014080236b01334c801006d2cc006603666000240803cdd03bd4880200adf98002a080016104d39c802a080023b00a2508058081f4dd0013808014,
  0x80204d00917880524a4f9c004808295d30000fc803c0300540018080141b0348fc80502e8a6c042008021b5003e8483ba080109d0031288024bb20e000240547b800520800067026514804224b6d0000e0f2b24000606a088001608000fb02b94480ae083ac630002408054080031d00b808805405ad50002a14f3f4008608003f571d1108054033b18000abea16c005c71c66c0028d122cc003608001f708002ab03c361420ad3bbac01681f23cc00202d651400de12e780003a080358f0742ec802608000a7843dc0800408016f90097c880260800529005df481de0800511157a7082a0acfef001b62b83240026112978004208108c100485c802402379400120803217000628808203f59400200b0b6c013e080025f009bf88082080366d000864805008002811eed8c801802bde40034080179500687c805407749c004a,
  0x1d048000600800e5d003640801e080153d08774c80420800ddb036200802e0841b0d00003c8012082f0e1000180800e3357dc00de1f7a58001e080028d1575ec80360ac100002818825003f808003cb015640801008018d7003de0803620700c0114080254300218480680a58240024230c44005a0521c0003c083a29d0000c8804861fd38001c080003508001cf224701001e0806c55000564810408035770210d480fc08006a10c1aec8028c55a04003c08000df080016f1b0085001a08003352e944880f008318c50005d880b808056890117188050be8448039474e35000180801369021d80802008025e10226c0802eaa4e3400bc080a4630009348048042c5c01ce08008db03f94080e8081b08b0007b0803608001b71c8fe4803e08000c102de38801c080f1e7000330800c0801f0d03e8c8808a080059377d0fc800e0a0884100000880120a2454000a080092bae6ff0804408007eb01421880180801d4b001ee88120,
  0x9bdfc0096047f40000e03b29c00040573cc00c0080cca300567c800e08014bd00bf808022060f2402d60800c110161d0849a01f72c010601e4500152341be4000c0398d4000a7a1d800026625d74000608a5a800047864e000f611a21c004a047420001241a9c40030084ff69000034802a0910a4d00002880161541940006028650000208000a308001f705d6c5002222a6e80038080150500c7d8807c08000ad018ae0805001a3c0003a070d0403360bbe60001e1cb4ec008a02ab10003c2c22a800bc08001cd016c60803c0800f530d707880400800b650072188060080120d013a88804a0805db9006eec809a0800bfb0024608020055fa0005404c1d8003a0801b2f001df4801e1f069802f401eae0004208053870192b480542479ec002008002bd080032b0090ed00ea05f6200030,
  0x6722c03a608002772ed70081a0080f86f0007c08148080006b040590808c0802da10005a88016080059300a83c802407cbb4002608006df005908801e09b6ec001e08040f90003a080460b50bc002a0800c6101fe0080540800115d24278803208335ab0001b4809006a8bc010e081005d00021880040ea63000121b3e4c0084080043f0cc7d480de0802813002e08804208000c7b8ec3c806eb305880022040aac000e0800727299f3880420815893000134805802b79403260802cff03f62880065f2264000a085ef630000a88012303d2c02e40274dc001e08077f9000ec08048080160700f610801c0800de502aa38800808053ef001fb8805499c2c000ba088f040078020954007208004b100afa881000800f7f014898802c08004d504076080220805e210003548038399404007c08000890800377046bfd0018099b64003208000350651e0800c01e7b800120808b9100a784801c,
  0x3428001d804f23000600e14b0000e080f55100020c806a06d560008c08398150001b8800408008bd0855008018087fd75000030800c080195b02c628801408000f104abf08016080065303435c80080801c3d0e77848016080033d07eee8801a08014cb000cdc80700803623000e4c8026229d0800400800f470d2b28810a0800e4b002cbc80520fed3000c224c52c01660c21c003082ffa5002be081903d0006f48052080003d0e74b080a8925a400048a123b0000201dbe400280809feb000bc480441389c400420802ce9008050808211e9d4001e314850001e08007d30e3c7c80a42465d4007008000b3027744804206bb9800140800481008480802a8f93e4004619e120003231d69c00a60800a6f01719080fe02630c0186042aa8003a0800503003d2c80300a5424f00000c8020081f75d000c1c808e06f8b800a2059a6c0014,
  0x525e4c020608001eb0e4478802808000b508000fb04cd59003c0802f29000cc08050080077300416080480cd1b000fa01eccc000e3f008000400800067037b00803c080040902bab880300800da3050f28802c9c2bd000064388840046228cd8007a0380bc00de86cd68000a08002ef007bb480600940a4f00003c869e083743f000298801c080243d036540800c04c45800300801795000be8801a13d3fc00047da26400504557ac002e08016f70088508018042c60005001a0c00034082557f000318808c08016d9000a408196361e9c00a208001a30d5090804202904c002c047d4400120d09d0001608246970000848026080875b009cb8800a0879ceb00003c80020d2ac0004c089a47b00001880141c2080000a08009fd6c3ccc809c08014b1179d0c80500863ef90000ec8030080031d055e7c81cc0801faf001b3c83bc08079cd0069f481b008005cb0528dc80a2,
  0x27fabc008a9e39a000300801de1001ec08020b9f000026abd12140004084d7a900018c80060806db10007c8808c08003131016008004080188f00508880620805e2d003cdc800a0801675013ce080360a0f5c0012274ef000d4083fea700012880580805fe7010038806087298800b6081ded300114480fa08008dd0f0438805c0f3260006608046b101fc7c803c3a4234009a08016070013f8805a080079f325314842008009ad26a03c804e0800c9d4ae87880420800ad9033dbc804209634270000308038080127d0209e0800c5a87e800480800e710039c8802408000c12a247080122ee04c006008001bb02488c80120801d2104c5e8808a04162c00220818ac7000ab08018080263b0778e0801e3a7e2c003e08085ff000938800a080002919565480445d0b8c014a11cab8034e1ce79401960800c7301c6b0807a08a75cf00001c8070080116f13a3dc8026080024b041e90817a080ce15001c848004,
  0x4240780028081918d00025880801cbff800160801051022ca48054081741d000c0c80ba82668000d40804e9b0083a880c40526b000860804c33002b248012269da0000a080189d02b85480180808d0b00054c80080804eaf00494c803444db7c00060800841423c188036a8729c00240803cf7004a4c807a08003f100e23081480ff5a0052205963400e60800f430042708024082656d0000c88018080009d165a4880608d5978011a080b6ed000d3c802808000530c12fc800c1906d4000603fed000125c60dc002a5477e80044080428301b1308028083e4c50001208050085938100004080060331b4008aa11c20010e49564402b22d93200006080089f00d6948016084eb8002a08000c508001f302a0b5009208035bd05b430808808b25350000608024080052f04b70881b811b68800c608015d704831c805a080078d185008807008013811af7488008080048b00e3488022,
  0x23f2c4010608008e90ec7c0801408000b50854f88136399504008064ba1c01444ecb8c0016035a7800ec08001af00c9e080640800e1d003c7880a209398e900002482ee3c30180026080266f02894c8054080064700b2248004180414002c0879a0500010c800c080079d005d14802208dbb35000018800cb14d100062dc2bb401720879837000108829a6b3f1c006208015650013d08010374c100014a64098001008013270047888080082924b000088802808000899ba19880d40bcfb00036217624004c080508300033c8068080115f4fbc64801e1a1fa000660802b2700233c803a080422903e6a0800c08009eb010428801408007573ee9a0801e07493c003006212c000c23ec54002a3eac2800881477f803bc053a1002ac0424b8001e1920ec00c4080377f0426548060b1eff400661fec7800020fee540006,
  0x80514903970c82441537440080080cd150079cc80220a7310000e01c3ac001033db6c00060740b80002080150b0014e4801e07a888000c7e8e300004025ab800560ccee5f00000480400846ceb000054800c08003e50800709004b3d00120b370000020950a5b00001480460f861000442d0788002a080e52100062c803a05f9a0005c08005fb004178801208008bf002c5c80c40442bc037e0bdfc0007a08182e1001054816008089db00fe34809808060bb013364829833b34c01ce080065309cbd0801e104064000e0828ead0006f8806a080004f4239848002100de0000a468c6c00200802f110726d4801e25ad70001294df5c004208001372ab1288052080f4ed000ec48050258794001e0808bf70003e880220800ec30daae48032081e3a90000808012080698300056c80162c9c700062080222b017f6c800608008413948a0800a9a9b840140,
  0x3e46180012b0c0c40002082345f00022080400802da1001b6080740808bd50036e88010080049313e9a88018080251300991880363e69c40078080f5db00165c80ea9ab5580048080042700d608801815301800141791b00010075a50002602d6bc003c08012af04238c8016080018d08001d30ae3c1004407a4f80066080c4f700013c80240580ac00780801b2f000dfc80220444f000565590c40492080ad5f0003208262080826101640481a40800f59002c4c80180800cfb00723c801e08690430000d8802c65ec10000605aa04000608020e302e1a8802a5711bc001e0800bcf05bb288006a0730c00240806c5b0131ec8058080045d77de1c807e8b939800240217200030081500b0012008056166b640006d3ee780022081855f00014480426ac38000380202100018324aa001c608005fb003f9c81220801381007f9080e8080062302b5c084b2,
  0x801bd70016d481fe080534101a3a080da08010691ebf3c80160356400036082652b001044801e08006f119fd88805c08043e100bc2080ae44371c00225ad2c0009c08059bd00424880560800b292b5ee48036080031d0b4d30809c3f207800ac08007f70425a080740806023000a58805a08014b106bc6c802e01ae68001232b95c0056bfc4e801960e396400801110c401f0472b540036080014b012ba0800608124090011c4800e080385305469880464398cc0066219f6000960804e2b0018fc813a69cb80015a0802113007b54802c0642ac0060080268f00091c803008006f100281c82be22abe8003c08100e10004a0802e4c5c0c000c0801acf0323f4800608025930e3fa0805c080043f00b1f88154080001108005ad205f810080d09b800036080bd1d0008bc800a026d00000c0828e2f00019880ceb06abc02267ef90003860901dad00002c80100aa3dc0006,
  0x8024f500efdc8006089fd0100007880dacf2ee40118137154001ebc7b880078080010f00d39880480807759000d9881a63ff89c037c08116770000cc823408310550000fc801a054c5800249ae610000a091c440002081374d00260880340802e6f004ad080120806b05007d4c806277a998001e9cffa4000a08667f300007880260f36dc005206eb68006208038c900307c8016d7566800320804111016c2481b60e2b28001001b168002c5f8c1000460807beb0133ec805c0800061073154800a08054b3000708814a2ef20c021c0805fd500201c80080cc4240054080aa15002cfc800667fe98001e080fcb500032c804c08072190008f4800608003f518b6b880200805c05000328804608110830001ec8026080a47500055082260802af10206ac823c08000132a5a0480660800a93b0512081c608001f70074dc804208016db000ed08036080ce470034ec801468962c0010,
  0x80033d022ff881040802afb034330802209357e100000c802a08ab78d000078804e080401b05a804804a08004550208e880781130f800f608b8f8100007c805a080083f00234880162e6bfc005408003ad0fe49c801a08d651d000050800a08000b508001d3051edd003610c6500006080010f2c8c7480186c2d6c00a40800b6f05dfc480e808003f1048bac837a0803d790515688126080122b000e4480280fc14400060c6de0003c8e6548002a09289ef00002480420803a5b000570806e08031b101aca4802a10d56001f6081600900033c816407e5fc01bc160eec001c08000c101539c800c023e44000608008e919e9d88042101844004208010690c70b080080801885007b80800c04e2c8000a03e88c005a02f760009808068e1004a90803a0e5a4c0018080092f18a8cc802c08036370040cc8034080158f0efc04802c08bc64001008007ed00855c800e106ce8001008001071d9b3880ea,
  0x289e40016080001d0800029a8c001004808012b5036e1080a808261fd000d208018084a111000030807808005a7034b0082120800cf708179c808a0801fb501c7388060187a980010080089f00f0d880364667f4000603bdf000600800f4f00b8b080260801297002644802e080160f18bfb88024033540005a08000531afacc8018080093500294c808a080014b028e78809c08019b51ffb908048080043f006900803c080bfad000168802a08121d500384c817c5bd28401ae0881e3b000060809608002f500540c802a080005307f32080745c0738003c08007e1014500805208165b30004bc8006080cb99006b1080200800137011e908012080135700757c80c4076f8c00500800eb716d90c80c40801e13001f2c8044080315d009c64807c16851c021001ad2400e64a79500126080405d000a048036080f89f00023880100825a29000138802c080045da25d20802e08018ad00618c803804a2cc00f4158904010a0800d3d0e02188130,
  0x321c9800540805761006200800a08471770000cc810e08009a90911d08144080119b23c988802c1df770003a065cac034201c96802e208001eb00ab0c803008003cb0047f480205d04640058270f24002c0809e2700637c8006483280006c19fbf800060800c5b04535c802e034440001e081d6f3000f3c804e08015d70014b88020039238006602e814001e0800a8b002ea08058165f3001049a742801720800b6f008cdc809e01c768005e37533c012e674bd000a0080da5d0073b0813e01a37c01460a4245900000880ca05a474021c0801fd301d754807a01a0a8003a08005d508007130043bd002608002ab02ccd880280800527003f188002080067f008fd4805e1a6e080032080d31500022c8046124b7800140843613000040804249ad04039c081280b002104803c0ab394002e0800a970020d08014080433701146882100801c731bace8801e,
  0x8132830007d4800c08227ff00120c803009fb04002a08002ab18c3d8806608006f107b9548002080149f0200688028084c44d0003788078080a9070091f8801eb36fc400a4b0dd840034080138701197c800c08000b501d724802a08438490000608042080312d022164801884596400a4081911700014c804008148ff000954807808036b901a84480620810f19000af0802a0777c4006006febc009a680a78004e81f5c4000c044544004e08018b9002e688032080be7500026c836a0800191080023b020be100a81c6ef0000808000497f300080180800c2f0012b0801c08414fd000048804e0869cf100003c802a2b7928005c080181d0013f08468080e275001be080be55ba14004e02e8d80012080fb7d000174800c0a9d940012081f8910000d8803e080025f24052c801e080ebc10002308096093cc400660802813075208806001fe98001e080009702512480180dfae40010080b7ef0002dc8002,
  0x80f047000a68801e0805e070020ac804a082ea510001788526ae25a40200080011908005bf02226500281de3bc0078043b6c004e3a8540003e022d5400dc080009765255480b6081a7a90000e08064080015b021df8807e08064490047048012080018d0169f88006080062b3978b4801e08006d31202d08006080051b132cfc800886e3c4000406da9400143ef114006409abcc00020800427629728801e08e45c001c08066290134f4807ab7383000400803daf0008d0801808005db006fc08056059404002a080014b0913c08036081cd410000d48010044ebc002a080011b3eeaa0802408001a503f0d88066080027701629c80205bd6e4025e0812ef5000170810608015c100f5dc805a08005cfbd7d1080480800503009300802008002811c5c40801e080bf39001834804002b4ac0042045a80003c080575f001458800e168854007c0a07c6100000c806e080153d001268829480d010002e,
  0x2ea1c00ae080001f1148a080481b2eb000448e84e8005208002b300606c80ec08003cb322d8c838e0800071080023b1bc331001808342850000c0806c0800ae7436d888206080ab07000adc801c080058f4210ec800c84e694003240eae8003616a8ac003c0931e8500001c801208005090b8d60805209ba54008a08009f7011838809e09381510000148048083e25d000454803c0492ec006401e1d401d6080b8f900043080ac08cfdd5000048800e080296f0764b4800401fee40012083a14d0002d080366902dc009e0a7bb9d00000880120f1a2c00160f61c803d22b58f403c871687c004208004090a5c208022045c0c00140fef8400060832a950000988010080428300421880840800c7305b1408006138e4c0002081782500037080760816ec500105c80201250d4002a01fd9000240804819001aa8802a44afd400160806ae7000b8880c01e24d80018,
  0x31a710024c0d42d8032408003cb00b7108022080251300cb4c801e103410007a080f7b10046dc819803dc9c001809bbac001c080013d04ea5c800208001eb010c008082080163d05b77c803e0a658000047098480002080079d007b34800a080010d08001153179a100180f34b000300804a81043a10806c04f998004896a3380002285524004208038e302f8a0803a0ff96c008408002690ae2f4802a80d510003204e244003008003c700b4dc808a0802c93004b68814a9f5ffc061208005f3021c80803c6432f80046b9a9fc009608016c30196508044049228004e0802af102702c804c09ddf40012080009d1a5b9080427920e400020804b59018628803c157cf0003c2accb8002218365400240800f29032514808ac86f280068033de80016080008308000e3131a6d00cc0801c811071e4804a01ccd000be0858b4009c,
  0x800a2106264c80540800a9f03ecf480440800595cb3bfc805a0805c0b014a20800a08019b50033e480080803a51002a1c803607d9f00060ccc3b0005a06f69401240800a310032348038080064700334c8046080082701606880060acd62900000c813e080024b12de3081c84eedc00002531434000c1e904400e408206350002bc81c005910c02e408360d900018480520887eff0000f0802c3ddbd8004e08ac7c000c08004d500692c806a0800335578910803c0801d990b6058800e02d2b40012080813b0028d8805208017b91bb964802c080203300ecec804c080259300126c806e3cf4a800d6086bc050000fc818c08003291670ac80080805f09003254800c0802fab006e2c8012183098001c080047f06b7608030b73fc0000c08001a300d9f8800208069710156dc80160800d8513dbf8802c587020005215f324001e08001850837c0806208001c908004bd0084f5003633a5b0000c0828f810001a882c4,
  0xc9f5e4032a67ebb003b256c1fc0042492498001a08002e709482c801c0800fd902d0e480200802ce300661c802a0800139124348822e0ca544005215ade800667f5b4c00567320d00004956bc80006084af9f00021c801e0802d3b007f80801808016e10052b080060801d63029d24801408064f7008ad4801c080424301338c801a0919d31000010800a03acec00125bb70800421279bc000c08185f9001a7c8002c719480016080065b8b224c801a0479c800040801b730090f080180800bb97f4dc0802c1301a80046ba14dc0096080c9190006f0804208007519f5e448036080013301ecc0810208002590602ac8554080a3510003bc800a080028734d88080140802ac50008c880cc1988c0019c080023300b568804e3ed894001ec103b00156,
]

theorem S0 : RSFrame.seg 52065004000000 52065004997702 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010510004414414104500104514414114510400510414104110400504400114410104114014104110400114404014110104414404114010000410414104510504414014014500504410400114410504514014010500104104414000010504114014114410000514014114510004404404100510504514051144410515554411455411514555451555501555554515555551555554555555515555554414550514555515555154515515554515511515555554054554515551555415515515545454454555551555554555515555555554555551514554455555514551515155555555514555554455555555555555555555555555555555555555455555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065003991808 0x0 D0 7589 = true := by decide +kernel

theorem F : RSFrame.finOK 52065004000000 52065005000000 52065004997702 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010510004414414104500104514414114510400510414104110400504400114410104114014104110400114404014110104414404114010000410414104510504414014014500504410400114410504514014010500104104414000010504114014114410000514014114510004404404100510504514051144410515554411455411514555451555501555554515555551555554555555515555554414550514555515555154515515554515511515555554054554515551555415515515545454454555551555554555515555555554555551514554455555514551515155555555514555554455555555555555555555555555555555555555455555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065004 * 1000000 ≤ n → n < 52065005 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065004000000 52065003991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065004 <= b) (hhi : b < 52065005) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065004 52065005 RSData.cov b hb hlo hhi
