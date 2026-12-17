-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065478
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:13:44.757918+00:00
-- url     : https://prove2.me/submissions/151986e3-20ce-4137-ba1f-b430ef0457ac

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065478. Every even n in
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
  0xa6a48d00000c8006081424b000a50801208011a70535a4800208015d7000ed8803408001fd40e300801a05d014001004926c00440a44c4001e0d3df8003a0cc6b4000ed59598002e0d0584008408000670282fc805a402e400024080156b0018a8800c08001b7409f208020081f2e50000e0804c083653f000678805a08c16b100006c80720812c9500015080fc1b09780440043e58020e02496c00e698da3000dc27cfa8000e08016f707031c805a080b2fd00ad6880240800edb002b4080240535b8003a081ac99000fe4806608005cb027e58800e0b2dbc007008000b315327c8026beb910000403a0680050070d68009408002090823208008166970004808002f9062c0080224a619c0054080008b16485c803c081fca300084c80b60805e2b000370801e08fcc8b000014800a42cde000202b29a000760801b41000a1480680841ecd00004c95f6,
  0x803acd057d2080c6499ddc0018080016733eb44805a02d210009e576cd40012080084101135080186b4320000465f868002051fbf800461f3ac4008c058034012a369420007208002d741936480f208019a300bfa8837824e018000c3c5350038a080603700139c803c0800139103a9c808408e55c0060031384000a045af8000e060844002e08024c50012f0801a08094b50005a4803c823e5c001c7fa52c003008011630fc954808a09d03ef00001880060aa16c007e0a8750003c080f0d9000438804e0226ec0036080a907002790804e0800a8501d31c80ae0805a9502b6c8805408003297f86f0828a0813c7b001e2c816e08009f71cc600819e0ee0c401562cfdf8000a0800d2d001e3c80540800e3503cf2480420443b8007208c8d3b000054803c52d6ac007808005e74a046c80360b5020001e1d21dc0024,
  0x80232701c3c08016080337900065480260803023034ca880180801a1701ce288010242928000664320c006c080023b01e1d48038440e6400400adf7c00140c76cb7000004814a21044801840800305008520801808000d3080069d013ad1001408029d50079a880d00800abd08cdd8820608009c710552c832839bbd4008608000d301148080300808699005aa08028083633b0000f08078037e600048087990000c08029a1003c188128080018d08005d500a2f901603dba38001a641f44001e30ccc800240804c79029a7080100800e590d4fd080a25aa47c0014084679500004c800c1d771c001c0800199dbb1fc80060ba9a800de080015d20862c803c0802593012da48050082050f00008c802876ea4400120800d3d00354080fc0801ab905980880a4080013708004a3014e01010202d70c01660801da50348f080c6080085902f8ec8390bc92ec000807a78c00781891e4009618afe8007c,
  0x1e9e000240800175052b38800c0801223006f408012080af5d000224803602d790000a08001cd04d06480620865209000028812c211d8001ea0801445005514804a66e188000a82d1e400cc0800a13003edc803831f29400460802a4f0b3af0802c07f2b80036063bec004608000f10172e0801e36a1940038080020b05f07480642fbbb4003c083597d00006c81be6dac38009c08000bfbe078081ba080003523d51c80ec741bbc013c08016af0089dc8068c2044c0034152b7400300803d8500f63c81101848f40016068508003e1d39b4001861546400340c7d1c0066080043f204c18802a09d11c000e080016f0bfc68802207253400080800d3d00215c817a2eaec002bc4c6f68000203613c002a080438b000430803c271ec800a0112db801983b9d1800aa326c5c01301e624c004a,
  0xdbc98004e02f96c002824ec0400660d3d40000e080a9bb00296c802a08003a10412d08012019b44001808010930028ac804e082310d00046080220807b19004e9c8006062250006e080016707c984802a18b4e0028c08235750012d880380950d800b89fcfd800446772a0011e080e1d1006f8480320805e270002c081ec080013d02f878824cb88dd0002e08006fb027ef4803008000670800089110305003208915fb0000d080700f351000140ab9b8002e080244d07173c80a4081b240036080106904e538808e159d5c006608010bb002cd08006081543f00183c801e0801a93016ed8804ab75a7400101478c401b2077b700012105a04003accf9d802dc08000b5015900828e263dcc0302081348d0001a0800602222c000a0802cb7001a4080140941ad30000288016081ee57000594802a0a24c8006808069d30003688016080023b513114803e,
  0x80035903453080180f59a000380809497000af0801c080094f136db88048080194506d21880260800de7004e8c8028080179f00273c801e08b4833000030802008007376a4c30801c0802a5f001e1884381475b8012c08014210017d08050080010101097080345c14f8000217b7fc0024082f40d00045483880b829c01c408008510c35e48006028e88000a080179b041ab480140800a611b5a44803a31c038008608001bb6d5c64802816c9740014080211300173c8016436c6800060814aad0000b4800815e56c00ae092840003408003a153aa08809608341870002dc800e080009d0200908010303b700006080015d02d5dc807a0800047032d50803c0838f9b0000b8802a995e64000a0800c6d0ada9080c80800f5300dd0083465aa77c0516080083fb661488012080d8a10012e48014080191516b9ac801c08000c508001cf01b06d007208004bd02b26080300802285000d8080a208000e308003f106cb6500aa0fb8a80078,
  0x13bfd003ba080159708f7c48112080158f0025c88006082123300018c80240890e6900006c8006060798000203264400160800c07007ab88006080006b08001e702f6ad00660800ed5010ad080c81611e0000a08005ab09f8ac80ba08002b308b93880b6080011b08002330b3e3500ae0785900030926410003a08018ad00396c801e103740004e2f3ea4003821397c02bc08001bb00aca480068b4430002006f010000c08003715c4b7880100814813000168806c0803cdf0020a0800c08001f7345be880620338cc006008011a10124fc80b4ba730c04320a4b5800b40847f0000a5f043c000c08003a103b40c803608021d703b2988008080065b0aec88801608016450260c48012080881b0099d8803c0800095024de0802a0800a9354dbb4803808002a112b434801c911cdc00b6065158000a0800959008bec809004c47c010e20e5780236080026989ed24811a01dd38001c,
  0x855b2f0002e084ae07416c01b60857af10002b8803e08001010800119032a8d00040802db502ef74801a21aa2000160800b1b01241480080207c4000a080a6df0008708134080210d072c8880160da0ac0012bfadc80020126c68002208d332100002480141d28a40036d9ce800004505e7800020805e490008cc80be08010af0b1108846e025f5c0146080cb9f00385080060990ac0012080070908007270035610042080038b0800647009d0d001c094fdfb00000c8264d55b14002608025cf0223f0808a0802e3308d89c80a8039f2c00100804bad000edc8060080052f20c7cc8096495a2000620802ba5001c94808847c10c00360800223007c2080680800f3120d9d080960804a450008bc801c0802e97007c748050080157f0195dc801e52df50000c0813b890015f8803c080a9130002c08016024c54006008000ef4c098c800c9d54bc00200815d31001c548150080021d6114bc812c0800fa315ba1c80ea,
  0xbd548001010cdb80020083adab0001e88024056b1000100805c05000e70801e080010101eabc803801994c0004396f24000e050f80005a0a066c001e0399d0002a64913c00180800aab1244848078db4144009a02494800180800b65001ae8802608e5c610000648012080031d0ad58880660802fd10a391c808e081692b000120803e047e9c003a0a5f30006c160d28002c0802b13070f4080220d92fc01dc02b45404741f84e402560808eff008c10800c0802b3d0010f880620802429000ed4800615738800c00800b11009d58810e08008f904e034804e06cd30004005d9f0002007a570000408006df0a13588066080555102529c801e08183250003c0802c0800e952b6b58802808000df06c9488056080385f026b9c802808016c3067674806635aff0003c08007b50075d880248ee750002c080151f00701880283746b802e4,
  0x3ece800260802ea300075480464589700042080031d00b60480a401ef4400c003bc9c005e089607f000018803e07563400220801ca3006a98805401f9e0002c08064f100080880d00b1eb80030065268014633149c00facf9a3800cc117c300476080b5bb006914805808125210001d4801e61b2e800323d38f4005208000170de5d0801e080a5d90043bc81b0081b5c30006b480080324ec001e0803b2301b008802a0803703015364800a08000b32ea100803008007cdd13760800229ede40078033c8c001e0801e250080308006035dd400060566c8007ecd1554000c4f241c00fc0811a7300059c801c02235c005c2aee6c0018082161d0001348060c69b24005a082ac7d000128804c08104cb001fe0803e217c4c012408022bd0324e481aa22e318002a372624034e03034802ee01d2bc0092,
  0x801b9d1812c0801a0978aa700001480580802a2f007284803e08003470807a0801c080b14d00973881ee080c3cb001bf4801c0801843006edc803003c71400483e0814006e080c91f009448806408007bb00528080d40802b31000bc8801c08012b316152080848175d8003804f2f8020408de979000020816cbafb28012639bde4015208016f9056ab880583ca1880072077f940014180a7c002463f3ec0022071c10000808001fd0a280080542fcbe800100b2908003213892c0022093cf000060b796c00a81f6914017c08004e108006c500403500ac09827400fe08011e705c3f8807e0a97a4003026453c03b260ab7802d60800abd51e76c80020824fe300029880a20d10cc002208087a1000db0803202edfc002a08004bd093ff8800c08000d308002590576e1002a02b8ec001267cf1800100863ab10001c880361f0f8c011a,
  0x11f0a800fa091f9d500003c80020801c2b01ef4080520c8e5c01080823d590001d4836c038a3c01f41799fc00f45ed12400360800ed10dd41880144214500012082059300008c801e08000b509eb10806409751800500804393007b9880d260d664008e08041ef00046881700800f170016a88004c09de000246781f8005c0800a2100166080240865e1f0000f88018080c383000958807e15454c01121f1388000808189a10003e8824408006df9c3330829c0a4e88000a1ba53c00189d4604000808035d5024d4c80280833dff00021c806c040c8c0096a706d0000e0801c73005fcc80241d30ec00060800bcf3129e08096081fd3b00070c8112031f50008c0818ee9000ff8802a3d264c00de41e258009c0806f0d000a10801004743000180766e0002a3d9974004e59bbf0003808002cf00b500803ca5b6c80064,
  0x199d58002c08001b700aa30801c0800047059b38806021c4080056080d8d7002f5c81444fb464007e0350d8001008005110188588018081564f000c78801247739c00081c47c4000c0800a93028d6c801c087d03b0000b4803e0805f6300e7088100080b263000378804a124b6400765e9188012608144e900152481260377a00020038720005e90ca14006028d46c032a1490100300080702700b5b0806808514bd000080802a0a0e14001e08010b10cbbf0801808006f11fe7408004038ad8000c34416000560817195000cbc809402b3bc00e00806b570005fc803008000df6249a4801e02c510004e080413f00c95c80180801d7d00d2348010048d440002d2c080002815c75000207d77d0005209b784006c0800ec3003e4c80267a4a18000a2a38340002a944700028080044f0408c0801a0bb4fc002a,
  0xbe120001030d44000140bcab800400801c4b00b868802c08019fd00ca40801e080775d0007f4801c080c6f10042cc8002242428003408003fb004b60803615f1d405fac67e00002a07b78c01c208010f318b898802610a03c001e08019a32447e0801617fe44005a08002e708afc08116a16b64000a080024108003b900fa81001e10ffec001a27a850000408051a101189880320a7aac00540801517007474802a0802f4d00785880221466dc002a080f1750000f0800c08178d50000a88050381908004e080eb5b001f5480de1d7500000c08001757aef58801c08006d3c029d08066080096b2545ec8014080187100eaac800a0802fcf006e888026080bfb9000f4c801e0474e00060083db590004a0801008066970002408008080374f001ed0803a08045e3002f9480a80800295011a8481e21301c80102355f24009a05d27003a41f095801da02a17c0016,
  0x80affd000224800a3b64a8003803e078001e7ff74400044d30c400de080309500e56880443a8530000c08008c30028e8803a080175d25ce3c8168081880900141c80600a2c52500000c82541678840006080775f002620801e7bc06400520800d1300c180804e0be2e400f8080148d00476c80fc080027716961c80820800035144858835c0800abd0080c080761b3f8400560800f31002308807c084775f000210801a0809725001634801008005bf14abf48018080003d080026929accd00b0799c940028489144000203b638000c0809da50006a0800608ed3f700006480b80679ec003004f374000c080beb700420c80320bdd8800e2a0413c03a2080545f004b0080720515c4000e167e0000427497f400040801e71003ccc80200a571c0012080003b0aafb0800a080d5b900072c80d208000c101882880f008434ff0005588056046d3c0006080007f1311408030,
  0x80a723004cb4800408093430002dc80600806d7f00b37c80c666f7f8006202bf340034080008948cfb4801e68f430001408065e3007ad8805a0ef534004c0808e15009f0c80240802e25005ea480085a200c002a08003d13599f080181f11800052487344003e1f7560003008045d900050081082e7d1000304e36500520080013742f99080b008284c3000370801c0801eef02b878803ea2d0dc011a080146f01cdc881560809917000184802208010390099a8807808001750309188050080438d01d108805e097854000c020acc0012080021d0094508066080017b00ef7c80260442e80076082f92f00030c80362750a0003208007450246c48010371bbc000c15ac1400381076e4001610001390f9c1880320805a1f01ce1c80c624096800dc06a5c0019a0ea8a402a404028400180313140018080013d4a6c64800c0803f3d003c9c8008,
  0x1af610003c08373330001f8800208f1d5300006480400801e4d006dbc8018636b9400663e34d8004a17b324005408011810afe1c803401ca3400140800a973b32248012352a0800220804ce10028d4806006108c0018080018501f5e480085fed6c000a0800a5700f4b08078085f0150001e0808a3d848c000e0807aa1008e90802a0699d40046080762d000b10801e0813b29000fe4800e0800199080037300a749008e080909d00b874805a0864f75000078803e0804459000db4801008001a3088614800608004550753c0805a080254f022cec803624f1200024080121d002598805a08001191bf984800e6dc3a8003c081827b0023b080340802ddf0857288018080068546c6c88030049068006008021590111d8803608001f7027c3c8066020ca002d001bf00054203361c00d208002e7006c98802a0805cd100b62c800c5ec7b400820808e01007428804408140330039a0800cc146c8001e,
  0xad94c00d40801a2d0043e48012095120050a080152b00211480ac0800e876e9934802a080269f009a2080240806689001b48805656c77400060460a00040166320005a08592670000848096080003508001195c880100c60802b55038ae481881497d4003601ba8800dc0840f6300024080d20804bdd00665480200801d8900c79c800c1b7604001608012cd002538800830575801240957c000140802ae303506880a80a16380514080009d054a20803c08007ed20f2f8800808000652bc118806c4894c0003c0800bfb8bfaf8804c029cd000388b5ec0007608003775c1d1480a2148a700036319404001e080c66500064880320809b9f00855481bc4fca9c0048232954000c15256c003407b42c0006086ed590000f08030303870006e08032d101f5ac80a60595f801d0023fd8001009848bf0000188614597400003c08b6183000028801c,
  0x80008b1144cc8546d53b48004009cbb930000188008080096b05be2880161c110c00080800e95603bb4805208000d3089118801403f3b0002e0633cc0048080357103b754801e083385f0000788078080065508dd38800e17c7dc00a809106c0010080018d0800251025825001e080477d000f308020080020b07c1f080161a910c00a808002f500d05c800e0a0628001c080080fb59b60807e08000670800821032d6d002c022e8c0190085dde10001bc826a0802a6b00b74880440800e091cb110804c080078d2ea4a8801e1c455c008c37eff402980800c89014a5481762c4478000a01c4040056ca2ec8003408001390475e080120802b8d0009b4800e08006410042a0808a2422b4003408175130011c480aa081538f001490802a08005bf44ed5c801204b178003408003c727d23080aa0452b4000a080024b1dabb88032c3920c000408003b95326d4802c08037f700542c80063267c80046,
  0x1b6600060080bcff000c60800808002f90216d0804c0553680002080015b02bebc80300e9254001808236570005e4803a0800859169ef0802aa4f49c000c080115f002934802c0721e400103b78dc0024080019108ea1c803eb116b8002808038c502a0788026080016104c52c80820800751069528802a080028358826480da0805917001d608040080399b0013e080080801565006eb080c40809715001458802a02ac24005a080025f0486c083245d4368058a059c84000a080019901f65080120800e590e25cc806255fce8002486fea0000a07e654001a0800c8919d8b8804e088638700004c809a09e628001ec9726c004217965800540462600002080059520c5048036a98f50004c064e78006e080007f13558c801008003d15dd3ec800226fd08000605ec6c0004925f8c009c0801fe10b22e48032086dc15000068837c08470510000f0809e,
  0x671640048070d3400a80804f75000dbc801e080001308003730c18d90048a89bb800360803bc3031a6481920800a9700d36881b601c47c03546c096c000208000ef02c140802e0804723000d2c801802b9ec007a2e2f40009a0c51b4000e0808f4b004c308030088cd1300005080180341600006080c401001b4480ea08000bf01dc00803608002f530d354807c080747b001c2c8002080061704b098803c08143450002e0808808035510004b0806209728c00723b6048003402c700002c08049ab001d0880060802a4f009fbc801c08000f1018a5c806c08001070daebc802c080dbeb00353c8046080003b0800359151ab90080c217e8001e205f5400060285e0000c080029308005cb00c239008408021f100e440801e0803635008bf4801e01a16800b401a06000480802fe707d1708342080039702be14854c08000ad17705c806484e3ac0060b10e7c004a0800757001e988046081190b000c9c8036,
  0x46a3400f008053950021b480d4080006703bd9481de1328a0000e07b6a4001e58b9f800420801c4502646480700b843400120feac000321f333c00280800ac1006dd480ba020868001a080032b8ee9dc803a08002dd08003010203d100680568a00028039b10001a01a59c0042087d68f000058802e08000bf3803c4808c01a23400160803fdd007fc8802a5a5484003c08004e1013f448042827aa8024204a8f405c4772a14000ac0b50800ba08097b7004ca4801408098b1000a3c804e6df4300066080503f02132c801e080a7d1003fe880160800a75014394801a0838e9d000478802a083d52900017c800a080000d2df000800c01f5780008064078001608006850075cc8020bc3704002408007c301a89c80523f5580000608017c91d96dc80d4848c6c001c080b8550064ec808c18e1d400340428c400ae0801e490008b88012,
  0x8006fb002be0816a01fa44045003da3c000623e96000280815fd300051080060800cbb02c754803c0800df3001be480140800233006d9c800a080c1970042908026080010f011b6c8046080150505932880060a2903d00000c801e10a430001251689400480800923007af480620aeb301000008803a01e7440018080043f0c6c0c805a08297a3000ba0805008001bb06ddc080284889d00078081cfe5001c80802c9a99b800be08006491da534803c3c4cd40068049a6c007008016e5022c74826008041f900059c806017344400cab5d79004f45020d800a605a57c001a08002a106830880220800b890038dc803208060bb0224e0801c08270a70003d88002092f4cd00002c803c0a74c400182e1cd4002208003711483988032080074f086294800c080512300083c8010080020905706c800c08060ad000c54801208011630041a0800e080015d01103c808a1fb5b0000c081317b000128809a,
  0x33194020228dd30012c2ded1800e00327b80004080010102cd90803808010c1004480800c3e1a48001e08048790015f4805815fec40066080a37b00069080140b2a9800dc08003711f7f70807208001df00d1dc802c7a0cfc000a08130af001c808042081e4c004a081518d002d58821408001fd01c5c0817402bf380020080dcd3001bc88006081cd6f00015480cc08002b331835c80360b87f8002e080db8f000fcc806002ccf401ca6ab338025e880b4c0004080f6370029348006082697d000a0880d81868e8002a022aac0044080771b00215c801c080332b0006e480f2089ac6f0000a0804810c15000580203a00066947d9c003c5197a400140a17dc001e04d168003008017c9006dd88450353728000a0b2734002c09a58cb00001c80361a8760003c0802c5701a558802e10d64c002415c2940012,
  0x80062b291abc805c0815e1b000274817a2a5b480022080a80b00186c80b0080cdf100510481025036c000049a60f8001a08453bb00005c80426f9e00007c1abde8002408000e508001a3044c41004e78c2f4016a27cdf002160800b29257fbc8096080b2c700126880400821e750000d8804e16830c002008002a508003370149e5001007565400063acb3000240800067259248801e08009eb001cd4806c03d8cc0024222f3c021808001b1010fcc80223e45e8008a57a53c0062080138b00208082c8028a1001460843ab90000bc80900bef24002e08062d70005e88068cec4280076080040700ae24803006e814002a82813801e201dcb4008808011fb02daa48050080033d0065848016080007f0d56d880120427740042080568301e330803223f374003a0809b63000678804e10000ad114f548266080743f000a7080040295080050148898011a,
  0x49e358001608042290073d4805a0804d65004518819e06366c00b65e0510001c10af8800920ee2a40096080006d074ac880e40800ae700de2083282b5390014c85508800160b1cb400128cdbe800a802839800120e349c0020081006100053c801e1728e8001808028810cd768800a039cb400e40406bc00f208007b536f1e8801801a2b8021408320f30000f080860804b07007c04804007bc9c008c08d081700004c80e804cbe400660800a1300aa708002b932cc00060a9f6000900ee1c0001806acf0009a1c317c008c0e7b3c003008017b3000c1c801c080030100c3fc8054a7cfac01520805363012f2082bc024c48003e08000d3011d04807608005cb685b00803201b97c005408042b50009448064399cb4003c0387cc0086082e9b5000278802e0807ca30147cc806c83aec40030,
  0x1b87ac003a04669800020800be10820348006cd9808000c08c174d000080803a0273e4005c65e804004608664490001f8802a08053f30017f4821009352cb00000c80080d690c000c08002cf011944804e080079f002d50812c080a39f0003e880f008002e3005ca8810c0c0cc000e601b8bc000c08f6ec006408011d1031e0c8066080065b080089f0031f90032089c4990000ac80a201e4a00046080285d01950c8086042c08047e0d779c00661bef4000263d57f4000c080006507f01c8028080009d0c132c801e0b04f0000808023030010c0800608006a10778cc803008078bf0003bc801c03bb8c002c0804e1d000a54807608030d700c7f880c8088b38004608046d3000f9c801a08173ff000a488004156780006c0800c7383713880b6260c2c01a208000b508002f9029bf9011602b8dc003c081c80b001474802a122f00005a085f60f0000dc801c08022bd0015e4800e,
  0x80039706610080e83d9a70029031cbd0004602e11c006811956c0088c9606c00d208017cb02ee00800208000b523de248012153b7800942ac1b00014174668001602f1fc001e08023dd02ec20803c08029650019c88050495ef800227f3644036e0c96880052340794000e08030b9072418800a0397a4003c03c8f40054276e1c0014b7481c001246962800183088b8005808005a706151880c6382c8c00080808b9300019480160800067220b00801e08000171f926c804408758400520fb8380048080094300718880144970600028070a7000920808e0100960480ca080adf5000438808c08000c1143fc0806c540d2802e0037cc803c604bbf4013e2071e0008601a23c001208000ef08002f50a77b10018083ecd7000440801049b42000120800f4d025014800e080141b00ba2080a2,
  0x80037732733c82a20800a3d47183882a62ade7c00fcba652c00c408009596dcdc480321cbb78001c08196d3000540806070ec00008c1f9f58001055e3a800140800a130830e080a208000ef080011500eec5003401ff14002411cb1400140821d4300033480760803b23003198801a080309100740c800408000d31e633c801808031c7000a2c80148e804c001208002f904a9208034061578000c0b4c600026322a0c004c080125f001d0485e8041244005cd31074004208004e10e5c308004080038b0ebf68808a08071db010a7c805a081fd870005a080b6070cb4000a0800089080009702a7e1000221bf0c004e0820e2b000080801e081966f0000bc80a80d339c003c06674c00120e8ec8000a0869f4001a080025f008ff0801802326000962ca53c005e08039bf06c0788044080881b0043d080121b15f400601557a4003c080b4430006d4808a,
  0x8077a70015b080de08235b100035c823808013bb2f1954808c080092f00316481ce253370032808000a33b1540802a0800ddb0191f4800e348070000a08001912e272c80060ad9d0004a135fa4000a0894349000048808c32f83000100871cab0000f0800c5a817800120805347001af480e6080148d339e388012080eef1002024802eac594800188b05a8009008006077c78c8808408006fb12e6d0800e08075d100433c809c03679c005410b0140072080490d00ad3080480800133143d8083b20801951000a14814a0800515007f0882d00800e3b002d78803208a21400163f1ed8002609a08f90000148012080085d0065488018581c3800066a691c002e08001d301be10801a08000b30441c480340800029080005307481500120800cb9004a10805c0803c970007488016080363500c00c80500cb9d4009a1850b8002c0800c9504e280804608006d9005e14807a08046c701880080a808b6d001a2,
  0x2d0c4003c1cf634002e08050fb003408801e336684024608018b90c6d80855877ac90000808000d301abc080160802a25002e2c80b408029ab023154809e080470f0004d080280868a95000060801e06216c018608016550013f88002080f7bd004e34802a080a4e1001c00801e41d70c001e083758007601f19400260802a4f003fb080223c4cec00920b02aa9000008802801b52800020228bc0018082b7750000c48010100002528cfbc80a80c3e3400c208003d11cff108052080e98f0069cc80920800bb72cc06881bc082096900007080a6033c0c00e608036bb001a6880b408000f108004d503377101c003a3b0021e08003b30062848040080002b0ab60c80300804f25026b14803208002cf01f370800c080477d000388801c08039a101146080062ac84c00b0081ebbf000fbc80100807ea701235480da080fe95000620800a109bfc0006080abdd000300809c0996d8013a08009350036d48072,
  0x7b1560003e080051117c50c8030085b8370001cc8028080101f0024548086085633900014880f4321a8003a411cc180022080815f00942c807408009fd0018ec80ae0801087008450807e3719b4000c08002c5005dc48024082768300007480480484f400280802bfd027bdc801e0802ba9013c6880120215f4002a08000c502bd40802608601010000d48022081a23d0008d0810409b7e8000607accc00cc080c5a1004e9481721514a000d423fc38000408003b90196b0802c080164f014978804e080fccd00071c81566ff790028c080017b017028802c1191a002dc7c72e8000a2fcfc4000809c224004010a18400020826d8f000e80809a020e44005407d37c00320802807084740802e0a383c0002080ec4d000fa0801c030b58003c08008690d8690802c7735b800701f20a800380804f67009218801c072b10000e08001cd9ebcc4800c,
  0x800cb30024148340080012501cc8c805c0800089080023b191b65027404f3bc00122697c000e60813fff001624809c08000c50375d4809c081027d000104803a976fb0003e08000e5057ddc80160808225000798802a08017b315891c8030080266501da0c800608000c50193c88036080016f363bf4803e3934c0003c0801d090018e8801e04c21400be0f0b1000a808009a3663fc080620ca2740112080065b040ed88038081505f000118803408005f30c9000803e080fa1300028c806a0801e1302af30802a50d204003c0cd194006208000c7080012501dce1003a0800af3006c6c80aa02f45800c46efc1003b408004a9006858807e08015b50010bc801a14e688008208000df15e87480120364b0000652c22400c2080001f08006b90ab981002a080505300ebcc80d808016af0bf84c808a0c01a8000c08005090c4e50803601ac8c00180800acf008e248028090a8c007208004bd06408081aa9331bc0246,
  0x80078d01648080040776e800080a42b8003408000950a9500815073d6a002ea408fa4006c0816fff000b44802a08058df000ee0800a77de34002422f614005408002f9b72ae48024080025f2495dc80301fa13c000ea21828001608001c900b064802c0800e4b009514803c36ad3c00d208004a94891b880102ac918006c0ffc00003202d05c002e08001a517904080b61c636c008e080f5c9000558800201a3bc0030d28d7400960800cbb001e0883180932e3900003882fe08090af00029481b80c789400f005d3a400a27389e800945ca6c0003c08013d9150018803008da69500001880020801ddb032f8c80360802a73014db8801c080055d00dbc0802608030df03a82c80160ce9b800780800a6700b088801e080006b08002b304eead0002080766900e6d8801003f318000c0b4060001a02044c00601e6c7c007c080138700861c81b8,
  0xafadc063817711c0282160ed0000415df680042080014b0c038480120800bf50013e0803e0802b99001024806a09213000500b3c90001c080013701c6c880361541c4000871ba240018022994001008b1dc004e0c57900024080040700388880086fbe28003a0804dd7006b1c802002ab74000a08076db00add0801e080078d00465c800208000e501add0802e0c266400f20fbdd0007e0801ead001bac802e0801ad70207a880060805c770021fc803e26fb900514081a5a5000b28815c08004e10112b082d2080357700da24800a0969a800024ec04c0028039ec400080df7a40024080015108002090142cd005a6e4c8800840800191241d50802801be40002a08005a70102e4801e08105bb0002708012080b3e1002d3c8008080f8d700016c8046080210d015690803808036b900a4808082024b7c002406a98c008c6e89e4004e,
  0x53070004808066470002a080bc0800a99008818801607977c001e08011ef11d300810408e46a70000688048081133b003998800608024fb000d34801e1e40600012d547140006080e2870012508018080112d03364080067ae6640024177e74003c56c1ec005208016cf063ff0806c085458f000258802008016eb2936f880a808006f112f2c88288394258023e080374f00068480563b419002220809c2b001814822e080136d002890801c0803eef0004388036401214001e08001a52e91d0801408190210007e8800427de0000021ce6d40064083a98b00012c8084343e6c007a0816f6f002518800a523d4c003608027c10edee8804208005d50048248008100019902bcf480281b2d0c003c1762d4009e176ce0003c114c9800280800e8700ab188012080be5b00216c806008001af07d28c8006057cd800080801f7b004ef8801009b590b000018807e08002ab06fb94803c,
  0x36522c00180804c55002c94812c09ba6c00780800d3d0257dc80261bfed800240804adb03a720802212a6d4013e323520004a0805f090031ac80be0805fcf01e030800808049e5004fc0800a02accc00ce0889d000040802c35022bd8801a81e7440024080946300d8ec804e08017e900a090803abf5af403f20822ced0000c8809602a3640036082e459000080806408af7f90000a880fe08039eb0015648336bf581000220828459000c3c8024080065302522480080805d1900569c8022080864d000c9080300801cb508511080728b0e240038be3c3c000c0b818d5000004804e01e398001606222c003808069c10115c4802208000fb012528800c0823cf50010b0800608644d100003c8044117f04002e0800593009a20809608064ab00078c802635f7b803fa080040905cf1c821c080002908002dd24bdb5007a08010f10066b88006080050b0c292c800a36b41800ba0801b830a809c8042,
  0x8002bd049aac802c08d5ec004c08019ab000924801e0291a8000c3030f0000214a2fc004031b114000208014cb0210e880121435040018080158304affc80240814c7500167c80720822d69000148800c08071c9001a30801208009e3007ccc8364080010701395c803008006c508925c80ec23e7d400060801a7b00154080b204ad9c000e8a8240002e62f57400540801609000cb480320800c5f06cf2880300811861001838804809d62800e40800d2d0028a081f2071edc025008456970001a4800e08005fb9194008030cc596000280800be101e8d080301c4df0001208001c9080025f00b0dd0066080009d088e0080300809bb70019e0800e09a1cc00480804fdb000a04803a08002e3029580802a08001fd016fd481409d7774031e2dc8b0001e0f42c4000a08004090119a080480803401071eb08036104a54005408035a100ef948024258ad4001e0802395000d388066,
  0x40bac002217a1e000a2080a56100468c803e1cffa0002808003017008308048027a8001580800e59021010805a025bbc000a6fb118001a0cca9400640800ed500131480860800a7b064c0080400806ffd001080854c0803577062358801a082d7bd000674800408015650063848018081e04008a100001f0800029267169002c73ce50000a30d6740030080109100606c80080d0a8400124b38c800ba06f1540064080139d0599c4803c080025f02d33c80181e4fa4007e01cde800140801e25001e2080640800c9d003d08802c04ffc0002428661800ae02bfc4002a0e87380004081dc0b0000c080621b0a0c006c33f20c002a080463900143080f0080095902137080caabc2c4035a32668800800b871800940803ca7001b00801e0800c6d0011c4800608ea57b000048801428e2b00094080248500b89884220ac51c0028,
  0xc6dee0001c03e9b8005c043a50001c0801885001608853c114b80017208002d7253bcc805c080265300d9c4801c0810e89000ec4800c0811299000c9c80b666d048004e03e6a4000c25ff64001c080022306af1480140816ef5000c7c804e08083dd000488802208014cb00c0b48030080030509a56c80240cf4d4003e03ab10005802ece0003c08001c90692b880180800137058488805a162444002008012b3219254808a05c110004624cccc003c08020e70460a4805a08013ed2d190880060802f8302ec2c8002080017b00a208800c03229000168679cc0032093ac0006c080068500ce4880280330a8004408001fd186af0802a264a7c07328a8fc8001c08a50d3000060800c2292a8001a080091d0161d480660805e0d0026d8800610f834000486421c008406cccc0090080c03b00330c8018026c1c0030089ae4002c,
  0x3cd2a800f209b9cc002205d96000028f79c40012065668000642838c00402ecbfc002a040218002a059f3401040c4c1c042c08102590015a48004126ce40060080055109f63c80360800043080008b04d1910096069084009c08008291348a480180804ac3023e5c800e0808e1f000ac080f6082392700058480a60812c1d000ca880181d7e58001e081cc130002f480300911ac00a20466c800f808005fb004a088070024ac8003c01a55000140a427800540800d8100cc20800c951848001c080025f025ef08096080a9a3000594805a0816a0b0008d080325ecf84000c08020ed01ba9480363b5528008808000e908000f103ff49000c0bdc60002a080010d12dadc80300804cf100045c8038080be7f0004ac8016080207d006630801e0808509002db480620857c7300013080a076b9f00036086d85f00009c80bc58799c011808002f507d7e4812e,
  0x683948006408000a7028710800e0800905001da480640b5b3c00420800293033678807407d5c00088b1d230008c340cd800fa08032770012fc8068140494002808112e5000ccc80120800bcf006f6080021000013080006d44182d001c77a78c000608031ed0004c880480803581001d88805408000610be26081a0080570500406082260800047074cac84c208006659bd2d080147d0288003c080217300119080540b25d4700000880340b31600018080044f267990805c1543e800be0817e570000b4802a054108001a19cc9400040804faf0004a4800608076210013e0804a08002ab006b74801c080026b8ffd54802c105794003008aa9c00122474f800722e540c00180853f5900005c80520808b5d008ac080aa080033d00733c817e57093002dccf3c48001a02a094003408006c578c834802a08002775f7ca881940803dab00aa20807201e82401a40801979013f0c8136,
  0x3e14d0028e0843b3100004c805e02d318000e024c74001667f35000d80800067080010d052f81009e080015d01c514820a08000bf097090820a09c3f7b00001c802e080ae6100174080180fbeb0009808005570089e0802ed526f4000c0dc464001e33c870001208003c70bacfc80080cc74c001e25f9c000280800b6f493fb080740805e850108f88054080349d027da08022108a8c00c646ff50000c09bcb801aa0cf984006e0800ffb002c6880ea080035501562c803c5ce20400e208050c900d4288050527b8800f64746bc0268087a4ad0000b4807a09aa68006005904800820802ba50cb934809618ff1800ea20595c006608000e301c42880120805bf101572c802a29cb20002408002a5009498803c080002f07b660805008003fb368f80810e08023dd00391c806c020bb403cc081cb250001048016b0d31800320801d7b064a5c8006,
  0x15d3680092369af400640800977074a0c808a08021f503d8a8801208025cd0a6af48048080a7fb00192c80a8080011508002f905634d00260800581008c3881aac70ef4013003665400180805cc90008c4809c0800059190f2c80d409366150000148004b2368c000808004cf003e74804c08013070069248014090e98b00004480100811f5100231c802c7722dc00341fec6c001e080050b9e034080301df22000b008001d30157008082499ca4011408007eb01746c80840808ac100273c800808746d700008c80c00d3cf4010608041ef0006f0843e080065b08c94c8002080159b184d50801608001af0155ac80fe08011c5001fa8808e080bb27001f2c803c08012d10795cc805a0800e2104ac40806608488bf000054807a08012410036808006230a140046080015b0cffa88026402d6c000c0809caf0046dc8004080eec010e6af620005608004a3017ffc802a0800067d58120803c08129d3001a4881020802911021124814a,
  0x8001a503b790802cc543b80010081090d000ca8807208001cf10a2ec8024145f8c00500800305008a348142b3ad68002a083dfd300006c80300805683000edc802a08002591596008018080bb43001bf0809038763000f608074ab00084c811408006d3013f8c818e21e3800046271c8c000c0803bad04aae4802c0a8d1c002207b3c000024730fc005822b234001208011ef0072d88030080024b00cd988014806da0002a0805fcf00ea4c808e0800d8100165080980805c47009ac0801e0b8b34004208175d5000c80805a080183b00bc8482b0080020b00a164814c3f032c000c0801bd70e0ecc80065f19700022954dd4003c08009a307afc480307c536c0036080080508008bd0020b9001408000351bfb008072083ce5300004c82ee061cc0018c0842afd000058801208346a3000364803a08013bb0ba810800c01b858003c04da000050029ba0000a081da190009fc8042,
  0x3f4140030081bd3100012c828808080db0018cc80603573cc00ae0368a000380da450002e080281301665c806202957000660789ec003c0806db1000a3c84c24b9ea8008428b400002a06d51400120804d9b001fb8802805cc88001e08003770084e48018080428300129c8018080643900051c8020091fef700001480c00800a13623ecc811408008ef2012fc8024959c6c006a0800f4f02767880500805989004da8805e1062b400f808003710060bc815c1079e40040081780700017480789148740012c25e00001e2ff58c006608015f7000a08801808063d900e6e8807808096fd000768802a0800161029b44801247f82000b0080c17b000200800a11f16c001e2b1a90003c0800a3d2f96888024d7c490001e08015910082148036056418010a08007bbc2432c80fc0c026c034e08004632dfa60801605d3540026ac101800ac,
  0x80006d08000df1193b1007613f4f4002a025170002002e5b0003c02993800100801639005928802408002779b37908042344e8c00320853b803040800b57014a6082785d91f00018080009708000d336be010046082126b00098480026cf250002a0845f590001b480a60828300018080035b00a4a08012080013d08001c100d6ed008a08003fb1613e880020800a39024784800a1bce70000e1a25f4003a83754000bc0801ee3070d78803a088b549000114804a08184c70016408024083cad900017880ca08002d700567c801208004cf31c5c080de08017ff003b4c8158085ca2900009480e4761b0c0622039f780006085aa990000cc80020801ab1059c68800c0800277028120800cb843980064059ac000680800bfb007e50800604b274007e059a38000408185e900036080b00801b7f067e80801e1c71f40016089a115000018801e082214d000084802a0ad6580044080a141000b00800a,
  0x87ff57000140800a080001f08001010e946d000257af4800880825e010000d8801e08001852849f4875e12ec200006081f5e300035c80540d873c004204328800220315540092080108700b900800a02178c0026097ee0002a1a370401b6084d36f0002608018437210003a080033506cc3c8002052ce8002e0809d1500036c805a0803ba5001968800e121a2c000c054b44002208003550374d0803602445c001e2b9548012c0800b5126e110808420c2c800320949dc0010452b44004a080b435000d3080460802f75019e0c802c08185d10005548016080002f06c480803c080a6930035e8853408038cf0226e0806e0813ddb00095c800a08004cd004ad08048080023b40eba080080396b001f2080560f003d04801e0810a83004d308034080358f000fd880205d224800301889c8024c08004c102aa308082360ccc00080812469000374805a4b27f8000c,
  0x1fe14005e060000002408000490faa2880120fbe5c002c0802da100050c81b40d8bdc0144080037700465c83ea08156050015a88096080135d00cc848050082f1d3000194804e08003e5229bd0803008005cf00d7f08040100002f0c8e50814004ecb000a608031990022ec8026088df23000128800a03fe34000e4e9548000a080028168fe7480620b815000120ff374001e0aadb000242a1268002e4c7214020008053ab0295c481fc08009eb0ed60c815e08012fd0088b8812a01eabc00480802335000a14809e080114500b3f8802e080ec690006e480aa0804e17000b38803609d5ec002a08000bf02f198811a22b0340024083a2d30000d4805a081dd6b000098802808030290094f880363d536c0008082c93300006480340801feb029f3480240803cbf05901c80060806fb5016d70801e080344500a6148008548234001c08002ab13c02c80360800b47245fa080380800f171706b08078,
  0x1d39c002e080ba4100337880021001a87002684802808031190008ac801e0801c090b65f880849addc0004e6c168c00680816c670026a4809c08001856b04f481125ca798037a0803fcd000c5c80c6025d68001c43ddc0001e0800dff0f60cc80300800d3d00710480060804115001ea881401000017726b4880f0080f76900044880124f9e74008a190780007c039d38004206965400a806bb74003e201638002a3bb97c0010db3bf400360800a13004ea8802614af64008e197a90001e1baf5c001ab1ba80005e08000d3080065b0159250120080040f009aec804e06487801380800283133c3881f2080078d25a2a48282080004703615080c8080003d129800802a17e1bc001c080011901c674800e0620a80036021cec005a35cb4800221aabdc00020800503004ff0807201adf40138080312d031cf480dc0800d5500bcac8014,
  0x8016b52735f0804c0800fd90053b88024084af95000030800e3728fc01a4180000bcc4eec80700420cc00aa08063ef00075882ac077d4000602b160001200817e370013c080900802ce1005a2081b608018f518efd480ae226f58006408025bd0e23508024149718004e08000f10250ec806808008cb0134248016080033d03e970804208bf8db00003c809626fe8000660801f1b15671480308311d40036080001f14b1e8801a1bfd3c003a0800b5d0063c08006a777ec0086080c6a1000818805e0f749400a2cbd28801220809b2f00112c82e2241ca0027c01e128020206663c000c05d6e40006075300000208007790d349c8060080796900cfd4800c080249b0105f4801e080036d005488810c08001eb019770801e01f04400ce08001b7079a7880181404b8002808a34c900004880540824fcb000570800808005b301c840801e0ac60c01d80802d430081cc8050,
  0x80c4eb001f488010080060d0338b880ba08006175fa2ac81a405cb4403b608000c70799c08076299db4003002682c006e1c86f800040803b5f02a2d08080555ad000062eac8c0064034e3c000e08000c11042608028171c30008018a6f0001c95de58002c080026500c64081b40806817000c18810a134b64004e08000d307b5f8802a41f044003ca899dc0028083f30b0000fc806e0571100010079d10002a080024b04ec548056691990051a0804b250007a48026080503500ac70802ebd68dc0036084eac90002b8808c081052f000a7081361145c400386754b400061c0678009a30408c0006082abff000b588062080024102754481c0024f54002c3c62e400f6da11000004080909d0002e880240857d210000f0800c08176ad0000d8802601cdcc00660e6680001664e1ec00603d09140002,
  0x800305110148815683f0ac04380800c7305c484803208008410266f88016023cdc00065eb0f0003e090bec0010080753b0018fc803e049d68000c0979b130000208030080009d022100803c080020b8fb80880120806c2b00043c804c080ac090009e480c601a64000b60805a85001e1c80e25aaf5001d608001b100871480fc4d9a1c003c5c828c002a093924d0000208010080015d08001a5039a81000e09d2f40022080046903d020800e08001e700e5dc804808029d500af1c8196080095f007ff881220249dc003a08002650e877083569a424c00280804bb3000774802448648c005603de20004e0801ab10041bc812a080118d165990802c0804633007e08800a0ea444002408030fd018aec800e080a10f000ce08004081abe50000a88060065e6800e6080055100c13c8024043594004e99648800d221cd1c001662662800c242bbdc00be064a880008,
  0x801bbf0410208028080247d0036f082d00805e0d004170803207b62c003a0800abd0052c880120815151000fb4800c08005f303d4c480300a9c2c006202817800600802b97004348801c0808a350048c0805a74cd9c0026080187d110bc0809a60171c008aa02b88006e0510740028085b8230000fc800203f758007e39371c00dc081a85d00198c828a080026b02a580829408001fd08002c500b9c903720805afb00092c800a08007db080d60802435a4680020080004921fcc88018098de8000408045f50007e080600803f91000660800815bab000a20814e7b0001dc80060800e2f011f80800a04554c001e0800445d2b6d08054081a7d7000d38806c08001cd08002f502e0510002081c0ab00151480b23095b800300803871000ac8802a08007c38d0eac8024080003508000e305253d001a044b1800580800043399e888012080385f02eeb480268f88f8007038b0f8001e0800a6f03c474809808009430022e480b2,
  0x5320c012a0815a43000168802a3e92a400da1e58c000a832c870000608121f700439c80640b841c01800802f570021e48282080160f034008829ccaaba00016082bbd900021c8020092944002e080002b09ac08c01a08003b3083d1c8090082fd85000454800c08214e10002bc80760717c000420803901023afc80269838f0003cb9d5d8001602889c0012087735f0000a8802a01d82c001e035e38000ed4360c024011063c004208001bb8e2a88869046e2680022080035fc3195c8006185538003002563800184db39800260817ae50005b48022080011b0864a880320bc99c00061850d800340802659002bb080120b142c0036080e40b000a8080144efcf8001851351800540875d7b000080812a081641700021c802a08645670001c88020080099b086a68803c0818e290000e08118491af000e002af5003a8,
  0x4b1550000601fff400483b4efc00108ec674000e0808909004ce8802e03a26c00d29271f800320860ba500002c803608022390043d88088080283d00178880868756ec004e080016f00d43080120800e59002b04801021180c008a129c1800080802e0d00345880122af4fc001e0800f0d000ef8807e0800dd500a24c80d008019c707926c809e173090001c03562800140819e2f001e70805208005a70bd6b480320803b390057588094aa7720002a081157f00486c80d40c2f0c00520800aab0057008012cd4904002a0f85080038080032b006838804e51d8c4001803e11403ded7719000a6103dac020c2b219c0084080014b07bbb4801008010a30aaba4801808006851193ac8096053418001204b9fc0006be5b5800020800e090b539c804e080277702976880700e48b8002c080206304d7e0802e080025989466c80d4,
  0x890edb000038800c01b1c0001c0802f4b001188802008002ef005a28803479746000140513c8001608007372f7a8c808c081c09f0005d480240800251080025706e9ed002208005bf002ce88102080014b080024b03b64d003008009c705e4ac80140800b6587bc5c80340564fc01a608010f303245880101e0078004408001f707af00803c0849980010819678004a08001a3ca424c80ea080013301c400832a080055d002c5c83720801ead001b68800a089acdf00005480140223ac00580800e7d040a7c80200800e9b0bef9c803a04a74800120800a138247cc805a0852d6b0000f08002080004f1c2c4c802e0806f1f000cf0802c0849e370000e8806c0800c250058c080700810189001f2080c6084f76500030c811611f398000a08060d900075c802408777f1000174804a02f57800160b7bc401bc0801a4d000c2483126e84d0001e4750a403420800989017d308032029ec4001c0801efd001f8c80920801d21097e108060,
  0x81a4fd0001fc804c080016f130cd4801e10cc68005a09e054500000c805a0fc06000080801a3501543080701f0b90003c08013690025c880089057c8000a08012cd008784806019b27c00b007f1b400222903d000c80807a69000560802e080069d2023d4800808000f102f17c806003da9c002427cf1c0094030c9c007a080122b0057b0800a0800f7f02481c82e208005ad0301f881460801877002734800a0800101080036d058309005408067510014108026096dac026e0231d801ec03dad000686a2ce0003608009252eef74803064f154001e95c3d800220811a550002348018082c09300006c804a0806a3d013ff080124e0124000a0802443053b38800208055fd00654480ac0800fa7449dcc804246651800146d885000280811bfd000780859408bde35000018800e193b4400a8080090700fd0c801e0801bf70679d0800a080139d000ec480500a337c0012,
  0x2baa40006405c3e80038225ad8003608021dd00079c80060802ce9028730800a08000351af2d4802608008db00c3b08034261768000805d568001e08004fd0075648016080038f09105080540f4c3800060800065080045502970d006c080316d056ea480a2482880003e080658f00757c803a0802513000690801e03663c0086080698900285883583d0518013a0578e401da0807f61002470808e0f94d4009801e6440012080017f1ce8008052080d45900096c808a08030b90135d88002452c8c003a107d90000801c1c0000aae6dec00060800277a380608008080160f004ff0803a080009d0a0f8c801e08000c110a9a0801e04b4ec00020807925008c20804c08057230154388002080ab0b00088484128b5ea00362080510b0002fc8070457824005430fb7c0012087e9d300003080440801051012368803006ce9800242fccc0006c080002f04c7788006,
  0x8303410000a88050080018d00a0a88010441dc800446b249001c2cc325404a4080e969002d14811a291370001c0817d19000168801e080088300954c801210aaa80002ad843c001cd62f9c00421c834800440d7c5000a60804c33001bfc805606e828002e4dd3fc000c08021fb0772748020080457d0164d4800603c208002208026d5009a44806e08023950016b88082046cec000e082eb130000b8802e0804a89001f44802408214a9000294800e0882c800dc0801b23005400809c0800e710129a880cc080041b00b7908024080010f0ac9688072125d3c00244ca784006e02cba000540800fa10108b8801e080467f000b44804c08688f100003c81ce08c08803c608008bf023184836c02a4ec000e08003fb034e58805206d4ac000e4d709800062e83bc0064080112d00774c803c01cb240026dc24d000a008005db23bbf08038,
  0x80351703374880d038a94801222ed1f40310080059509999c84f40800c73002044801e070490003608158b100016c8010272d9c003630e8980026200b94001c3acbcc00b6080011506eb288010080057702347880680800fad0632388010080154101e4c88038299d680088080110b01f6f880080802867002df880040ef340006008001c901ad0080360d14e400380801b41006f3480040800d4f1ab32c801a185fa80154383940020408006a157c6a8800e0831b95000364858c0204b40038607cac004608003cb47f68880a81b9cd800080800a9f048418804608000a763afec800204839800480e0d3800100801ad71786f880143749c000480812c2500085080340800257006618800e080f9710003ec80160802c9f002d0080d2ae342c00320801327001888803c09a8800058080af750021f080200898dc100005080902fa430015a0e47140012,
  0x80030500eb4c800626ab2000548c9a980072a47a0c006a08019c702e4408060080c7cf000c00806e080d9430002b4809a0802ccb01af70802a0801bd701200c802c01d5cc00220315000056c1b62c000406042c00202ab8f4008204d5f8006c0800949027f3080545d0e88000c061230001e1f661400aa0830c2900022081362ba39402520805cd70005d082a008002f9081c90818e0806fbb00041c81240805bf3003ffc8044080240500d1cc8072109e400006444f6400040ba72c00120800511613848802008000971dad188024080314307d80080aec9b9fc002a080576d00d0d0805e0373a4002c0814b490026b4802a0292780036080026957c034805e0276c0003c0800251655a2880609a75f800240801e130204c0806cd681f800444d206000280819a890000f080120803a4b0007ec802c0a977400100987d7700000c803e,
  0x80003d08000e5574b91004a0801d8700119c806608004cf086830801c070758005c080079fcb732080a011ac6000364c2dec0042bd8670019e080043f05096481b6081042100019886ba080146f0181bc8006081fcd3000ac8800e08051250036d480c6181160001c3ca48800180487980018abd0080032080128f0018bc80060801a0500170880180d8638000c022330001e08004c702d62c80ae170528001e047ddc00824b328800861ad9f400220324a8002a5bac94001a082fd490000a0812a08008db0767ac814608018b910a6c086a2080058f04624c808e03ff6000080801999022fd08046080411100eea4803208021b308a760801cd82e08001e080083f001e3c80140196cc00846307c400520800409caa0e88032080160900169c80221b2430001e08002cf008874800e080612d0011c88060080025100aa98802e08028df06da948024042c0c0044,
  0x75e90001c17a198000c0801d4b19e7e080968e78bc0108080aee30089ac8434a73d5c011a1a030801420210b400441b6b6c001e152cc00012080821f000bcc80160800a1f3654f080080800e5d05aaa080464147a4002683dbf800060802c9f06793c800a34baf8000e08229cd0000d4800c080142f38df74808a08019fd01ee20802e0804c570005c4803208007c3002660805e08a98c7000024808c020b4c006a0801cb700e50880060800095179f9480120800071101bf8802a0800d2d06a464802c08157870000ac8054149df400700802acd0017ac807861be9401d60801a9301ca4885f4269590010208009050b95c48016da6460003803b6f000280800fad5173e0803e2c269c00245431b40040202d640092087a18000408024dd003db0801404e418002e04e09c0006083628700006080600800137028320800e05d31c000a,
  0x9af4c0246030d7000580801d090e2a40828415a9580256080792b00312c800608001014d190080904858e0001e08010fd001494803208062650004c0817e080a7950013bc80b4080316700078c808a02c9b8005c0bdd7000280951c000068ac99c00200800239048974801e09b8e310000088024080260f0215f080341ca1d8000e08022bd002e6c8018080031d4c10ec8018080a72d009f1480a20800f4d002e5880c4080249b013ec0808c03e788014a08002e30306ec800a026e80058e0a78d400383f92440018080038f124ed480060f11c800343f5070005c02a7e8000a0801079002574807402e96c00f002b954001008000e52b5a2c802608000c50800125018111002e08148990006e4800c0843163000294800e01dcc000223ab1bc002a08001df29191880300800e2700ec58805a059fac00661d10780018107268002408000a71ef6908050,
  0x8002090be200851e0800a3900c58c80240800161028d8480180800bfb02dae4802e080103f01f950801208026ad02dc5480060806c73000240802c0e3108000401c260002a080446f00f36c80540800175038d0c80200804325040eac80280801931000b04805a10c7a00096c70ac40014b4779c00280802735003f84802a080153d000fd8803208003f169694c80a6028638008608001d3080033d02201d00a802579c00a03875ac000e08006bb01b2c080041eb208006802a998006a0821ea5000dec801401a54c022211058805a608017ff0058ac81ce12a64000600d6d000004080fa3f0003188026710f5c00045741f40018c19f8c00180566c4002a081825d00021080060800f7f00a08c8018045dd400060801bc50415c88078080017b5475188002080019101459c803a3528c00036140c34008c0800517011f548042080ab7300647880160802e5b0475748008,
  0x80220900a050800c084e4630002b880240812f17002a90802a080b45b0057e4801e0805083006ea0803008004e1003000802c044198004608002c50defb48020213b2c00100335040008080d7a100013480283fb8a400320a2fda500000880ac9ef160005401a628003c0800607bafd808060080341b005dc08020080ec69005380800a0fc96c001a214bb800400a846800562a18c4013202f6f8053802fb9801f20a1cf400ae5eb4f800266a0d7400180802c81006d3480f60800b9304b5f0803c080036d00a9888022094b57f00000c8018c34f1400506de8e4004c7eb7e4000808033b90007cc80167364100032080cfcd00388c800677d940003408a803b000018801a080138b0562e4802205922000140800e5724bbb88030087a1cd000028800a080300d0004ec80aa083f85f000410803c231388005e0801aa702fe44802626d37003b8,
  0x45b5cc006608092a100722080125c8a7400a00f68ac003e31d5000112d605b4005601f870008808026b30157208068cb1d70004e02af7c0034086d54900006c861e080050b093210818653037c000208003471cd000803408000d3062f888038080017b233368803011f97800040939c000200850b9d000380801208102130001848028080149911a0fc806608001337c554080380800455010db080220800107018a5c8024080096b00288c80846ba80400d416379c001e081e8b300015880ba57c664002a08038a7017d70802401a3c800360e5ef4003c0801d9501d2fc806608be880042080a1b700760c801203857000840d2d4802a64ed1fc007c0846eeb0001bc83b606c4b8001c080010f196e00801e0800b6f2ca72c805c1d698c000a1c5528003e080115905ce24806a080011b02ccb880a20803dcf0234b4806e08072110032d8801c,
  0x4c26e8006c0801a870a2110800c0ccc08004c08075890010e08008080a97f000fd0801e0801a050009bc8042512690004e0df0640006080151f000e988066080122316b05c806c01aecc002e0801b8300fb58801e080a9d9000324800e08b9d0001e0800b2d00352480781bd9dc002403b76400d2080344500713880c408001df040dd0824c0802a6d06ead880200228f8017e9e193c00840281ac0014080363700853c801208712800701d3f880056030b74001808002b301981480066cafc0000c6eb9580060082f3e90001e880a60800067080017b140f7d008a6ff49800aa08004c101a2cc80e408018b90085848046031560008407a778006608002ab080038f010045038a0800c830698e880140822fb100019080469b8aac002090b45c002e02224800180807e790007c88032096658b00001c8006968c98000a01a6c40056075ae8004e,
  0x7b55680006081c92d00009c8006080044f0a9e60804a080a4e10033c4812c88b664011204a9d0003c08018350010088048159d08000e056654022016b54c00800371a4017208009f50219a880720800b8d0018e4804a47bbd0002e366d2c009e080033d484a98801e0bd91e700000480340807b55002cdc8326338a8800900872827000038805408008cb0ff100806687bf54009a0800e6b02cd008038158e70003a080061f04230c802408006ad0041f4802603cbd8004e355d540034080135707365c80427b78000042981324000809282ff00001c80280801a03002b1482360e1a10019c08008bd03928880f032bab800321b4cac007808001bb008944803411e8b4004e08001d3021fc081440806e9f006e5883300810d27000ca8801e04d5bc00a80801a4d002c948038075584002804722c0026042bc000060baa940006,
  0x8011690357a0801ecaa4040012db580000be50199c00b421411c02f008401fb0000648052d874b8018e019924005474e504007e08479350001b8800a12eb5c009008001cf1ee73c802c0801a5100d12c8006030ec000360801a2113f244808805f25c00bc575a740078b1a03c01fc0800d2b0b5464801833c594001e08050e30005e880620807d8f00e24c800608017b90033c88052613c44002a3723300042a59774007408002ab2d4e1c82f208019990043e08290ab49c0006c02651800420828ac90000ac80521179c0000c2dfdf800600802af105df788014877640000c080e95f0002f880280832d1300052880da080135d00eecc800426e794002a08000a708001c9019b79008a056544005a08006a1117a80804208000bf0127a480181cb714003208000c70800241013799003a0800c9500f03c804e029b68004a080a0750037f48046,
  0x8bea80060080db6b0002588026080e1f700262c8046080148d00261080fe08034d3000b7480121f397000120800fad00154c802e0bc6d000bc03ff38000a088fa7300009c804e080003d55ab688692980b9400d8086afd9000034814ec1a0b8000c080004308002c505e2c1009e0813a2d00232c804208011a51bd6008004203448001a08543550000bc800a08018ad26cf7080980e21800016966d44000c2b458c000e080009503c6a0806a085b2d70002648024080e4eb00021c80c60800bb70012d8805c08016f709ac40805a080393d00d5ac804603408000140805c7700edf8800408024c502541080421ce9cc011a032298025823221802dc0804c0f0017d080da2dc554008e0804789000660818e4115ec006a032d3000022e7da40046070620002602ad4c0006080038b096ba88060080210d0c11d880580800aab001b7880020a07e400520800805d59ed08008,
  0x9ef0c0028080993d0104dc80145d7b2c005e021ca800380800989044b8880280800527046578806201ef5c00189db9640058be4484003e03285800281981c8000803ea08003c0800581c1fe8080400b1000031223399400c8da7884000c083d14016e89dcc8000a04272c001a08011c3003970802e0800503016a94805a080005905dc0080c011538000021940e400f6087516f00005080ae08010f103a8ec80940a020c003c116c4c018c0c2034006618baf0003008038210059d0800e080076d6cfcf480f00a8f9400160800065080008317c6890062081061f0049cc80120800061029540800c080094909c418802e0801391004464801a0810843001208809089468800a6085b3750000cc80263f10a0001c6cc7f8001e08002591e0d5c802a080230b006738804ed3ffa400120804bd9000738803e080006bb5e604809a,
  0x81f657000d48810808018df06699880f40800269009720826c2283f800b427c6e000280800469b82330802a04194c0018080933b007e0c8014080881900034481b402f10c0054080726700897c801a08010bb0037a0805406bd9800540971893000010800608083d500c6c4804601f278005413dbb0000e13f154014a081fdf9000220802808005fb00d8f0806c9656b8019a0f5c440016080010d0344e88042080017b04ba7480140815faf0005bc800a080079d07e1688042033d5c000808036b9000724806008003fb08006fb004c95006a12045000064e375c00a45862bc05a408102290004a4807818efc4005c0803e090003ac800a0800101da8c98806e5de9cc0028b6bdf4001e05e29000200801073004f90801c049cc8009e41e21400be0800083080045d02f40102120840c790000bc80520803e1d001ab8805c08015bb026c8080300a4920005808001c11237508002,
  0x801cf30fd688801c1fdbe000026bfe0400540802a010012f4801c0809185000e3480782b2fe4001208387a3000348800208010852aa94c800c24f88c001808027b90089fc80221d9058002008001af08005d500f3c900ba04658c0030080045d008414809a20f070009e0800edb044e6c801208025bd00e210800604f5d4002408002ef0935448058029484001438bc5400180800653017a4c803c1ae95400a8080120d003b74809a077418004408dd17300001081aa08145d9000434817e08006f1003480815c080047f0a195880d4080015d0d1ba0819808027190017f0829e14bf5c0018080006b129c54804eb9b518004e378c54000c5d6ccc003e08026b3002e48804808082d50007b880245a6220000c0b92d8009c096d10000408086870020e8803c07893000505b3730002e08a24c00ce0800cc70015c880600418e8003c080023b02abc08294,
  0x313f8010808041ab0013f881a008105bb0011f8809608001eb017764805408016d9223e6480040801ecb0044dc8074080020b074944807846dd5c03a808004fd5cbcb4800a0808fb90002d0800e23b744002e2c08f80050080363b05cb488016080032bcf14f4802408004ff71273480180871f2d00009c80061c7e0800360800287018ffc807e888fc000143436880066080266500b98c801c08030010023948110080028119821482e60a528800d408012fd1e18808166080149f039b7c803c080187d001b9c81203120540002236df8001e151f9c001e019a80001c08000ef0c88988002156afc005a080f1e70001d080964620640016080c91f0011b8801a4ccebc0072080332f0023e080460805903023e8c81da0d63e000028917b400481f5ae40048080033d080035901af7500880fe9ac00200b8089900000480e808030a904ea448126082c9db00039083ae08007cd005514806e,
  0x5acf00012080148d002c0480140809ba100358c804208004cf057400826407b3680144080b417000350808a0357c400dc080133703af14807e0800b9b003d3880840ad52000180813d150001508072080122b00183c808c02e09c0048080089f006f7c801602a0d8021c080048b079d4080200807b2b003080800a08004090391a480965d9fc00096080008308007d30288e50006080003d080028105fb69000e082542900059c80060213e0003c1234780084080214f00b12080580b0e50008c0802303001d38825c04bde0006e08005ab5ca2bc80400804a0303a3d48002080028d5d868080220802c4101266c801e063c0000920d59bc00a82be11c01febcb570016e08035b7003d2481b6283108000c080233300ce5080580810015000180808a0b51940018080b7cb002d9c801808007ed100dac805403a95c003008012cd000bf48026080ab89000298801006b2c8001e41dce40042,
  0x34f7c4004a13bc98004cc779a0003208041590009c48022080032b005538801408013810724f080100800665007350800808004b10af8e080244f9eb8002e2ce05c000e4d776001c2080c4f1009af484c20811ca500023880160470dc00380809a7500823c807055551c0078080181301ce54802a469338004a08059f3000c3480420800083080008b033bc100c4080013d08ef0880200802203103838805208065ad00261c802c10f82c000c08000b3114d4c800a4de590011a3e5e3c008002d6a4009a0801ce1036ca8804e03cccc001e08000bf650850800c06e23800180835a3b0000488020087b1910000c880cc03c1d00046080086907680c80b40800907030edc80ce08026dd00082082c8038eb000300800ae50417308012b059ec006e1188d0001608008c301091480300801cf300255c800e0802c9300399880e808001b10e113880e01c6a08019c080005308001f70ad7010018,
  0x1a286c002008007cf3b0a348010080051700ae9c8036210a68019489ad6000ac1231f802461a28fc00e661e8f00390368a50013208000d3080024b08b895001cb2e84c000c7fd244003c08002330c1aac8080080097737d7c4800a0f86d000180801bc50198608044080fabd004e98803406729000621506bc00460829b0f0005a0803c080050301c9f8803001ae0800320806c83000cec804c15533400080808ce90022dc8016c1deb0000608005510223bc8062027500009c08006df0133e88108080243d00810880fc297ac003d60800ac10172bc806608098c9006a0883c809eaa93000008801c20d780000808007130c359080900800d21003ef080120800c11027614803408001eb542b74804255d1c0003e093ea4001ed14ef8000c01fd90001c09c4c80048081808b000cd880120717b4001804845c00060804bb502f238801e,
  0x5449800260b7ba400f00f464c002e080059900a9e080380803f370340d08018080011b08001990862c1001c080cbff0003a880140800e5912c02080849b0f38000608036af01e1f48004080072700f204807e0800cfb006108806608044a500537c8096080113913ef90802630ea94012408e9a7100005481860803cd1004530803204fb4c010008cd00d00002480c008004550a7184806e081b4b700037080400938991000030817c081049900050880ba12c2bc031008006f171a8ac8044080399b00439c800a0802b3f03019880620801591001144802a0801247003970803a6129840020120cec011408040610035ec8004083426d00018c80080d546c002208179f5000a988086a831f402da36307800140b64b0002e08433f900033c805a080041b1f0f8080242cc388004e080214f007bcc80380d9324005e3c5430021e08010c9008ee48022377b500008080156b034ca08030081929d001b808016,
  0x80ca73000ae4808801fb9c02220801541004cc881085f9a48000c4df3a000200800859003fe0800608091f300065c80060830f95000328801e0fb9fc000a01f57800260800851001d84805a0801d5d000b488052080ab110022d48006080035f04f308806e080019108001b1027d1d002a08031090013e8801c0806dc100762080301e5c40008608054eb003e7480ba08000df08002dd086e4100400801b7f015840805c8a836800760800c31003b048134054c7c02ac1a555c043250d96800ae080061102483c811a34ac68000a01a154003c85ab2c001408019cf00cf74804c08003e506075c800803991c005e06e3d0001e019b6c004208020ff00b910801a0801997035bac806008004cf009b8c803a2d823800360801223000f54803008000c501c3a4809607b3900048080babf0007e08224080092f00e1c882b60805e85001f5c824e0938a9300001080b8071b20008c08000ef0365f88070,
  0x801241002d4c802a3d83880028080013701f398801a0800067077efc805e08056f30002e880801aebc80198080049319b0b88058080017b069df88390080107b016d28800808003770520b8803c13c15000220801eef0026c48030827f9400080800815053efc80420df1980076080002b1e2a9c800608004eb0039608014080033d0b7da88040051f4800b6080003b63f43c80eab91d580282080254f004844807829fa2c000a082f3a70000f0800c08004630c74b8800c237d800032080025f959b04809401a454014017b2bc00160fa1e8045c0800c0709e07080d4115388004cb2617000140800d2d001d78804808040f9032f7880160c1c2c003e0cc05000dc038f8801b80800df37b0418805e0805f7700ba3c80e008028db002bcc804602c040000238f1ac00220567780050a811d800ac080000d08001151ed981022429f76800606f1748004e,
  0x80016f1f3f10801c08009a30ce5c880360800727010974809c1a03940036370a5800260801ee30351ec8012096f3800ac080002930c00080bc60b368019608007bb005784803c0c7e3c001e08005cb1f4628802408017410736e08026410a2c00be08002a100f0d882340811b0005a16f974003803a51c006608006fd04aec08054d2b39800e208007c3030444820a080062f0566408008080121d001c708018b0bb80003024c0a0000c05b268000a28893c004a2c71a0000c05e358008208008cb001a7c805c05a544006676a6c002a408006cd00787880483e5fc8011408325d300024080a456cf3800302adf78001e1e6734005402f12c014808042730005ac811a08048310003f08050196790000a1bb22c00140800a9701c664800608007f7007058814e08025f9001d1c8024081f25b0000b48020082d9f50008a4803c,
  0x800209009c408030080871d00ad608016084cf7900003c804e0800a3100211880362c090400140801e4d000e4480760e4d68000e6ee83400180c6979b000004800c10e9ec001212eab0002a080017535965c80180bc3eef00000480c60d588001d2bb6c2c001a04c7080028031c9800080800b9b004bf8804608123df0045b482900800e8f01153c8474080041900657480040802065003d5c806c08005156d44e4801808002950c7d6480146f43e4010c08002e701f50c805067e25c004e080052f020b48801608003b32c35ec801a120b78001606552c009608000e50ed7b080140cc8a8002a08005a700662c80240800101080032b04b56d000a080028112622880543301b000242fb24800f608001cf16e47482e432bde400ae492548000a0801ead00a6d4803608268c1000c48800808012cd00d7c8807608575c500008480023e1868003c08001c10bebe0827024f34000d8,
  0x25bd4000040824b9b0001c8800e8ec79c00600803577022dec8036ccc7d0007e26873c0046083721d00010880140925c0009c1735b8000a08012410029f4833c080305b000eac808c08012d11ce05c802a0a2850000c0806ceb000418808a9f51640096086ef330001b8803a2ac564002008006c500a5648108074e34010e73860801c60801433001b5480501cf6ac00160800b93009d808026beb58c00c4a75a6400420534a80008080266f00b2b880220cf9b400c80850f3900018480780800e21059c0c8052080024103d2908042b3903400800800df301085c803408534410000b481020f234004325f4234000208ee90f00003880960803e770003dc806c08009ad00945480d0080904300065482520800175080017b02a8110032080016f157c7c80240800c0b007864804e032d28003c08004c708a17080066b3eb4000a046a7000320801d410097948006,
  0x80934300657c800e0231b0007608176d7000bac804808000d30800185051a8d00ce87f668006c0802b3f00d9c0809a3c19a4008408005ad350e5c801862f42400240800dc71e4c448024035a0c00260807af500a978802a0801f9900323c809408002e33c7104c060080015b78d3d481c2080092f007098802c0819211000ce080a0080391d0298e08140269360001604e5ac0096a07c8800500800bfb003a48804808000b526b3e881020800815013bdc80b80803ae50004bc80060350e8007808098150035e8802008042f1003f08803a0814a1d003534802008079af0047bc80be080016f49ea68803204192c00ee08002f52f0328804e2d398401b80804177004b048016083b66f0003c08044080a4ed00c80880060800ae777a02c807e0351b0004e08008e101d1a480d60807bd30015a882a60800be1017fac81d408005810581ac80240800167080044f00ca2d007e056130004e08008e92da38c810a080010104bb00803a6fa7040026,
  0x19ed800500800481444c8880180201b8000a0335dc000613e5e8002a7600a40014088364000660f79000160807e710180248026242c98005e08004c100ecac8066080564b003c90800e078b2400360858c39000088812ca5095001a403bf0801d4091820010808000c108002a50e309103120801c33000b5480160801da500a200804e08000ad018f9c80262ca2d800d619d58c003e082498b000110801009f33000083ecb40007c14a108004808005a70081a8804e083873700024c801e0808803000ea080120a8b4c0012080b609001368805008074b1001498804608003594f566c807e81dd10000608000a708003770209f5006608003d702b218809c080137b001e6080382cce90006003fbb0006401c638017c02e63001260813ad70039f4800a0824c59000ab0803868c0e000c617c71401f808008db00229481b024ba14013c,
  0x8004a3003658801e08003b307e53c80220800d2129c2388020060278001e6dbb3c003a0800e17028968808a08098dd00099c802c0844bc300004c80a60879f910000f080aa034c24004e08082930016a0816008002870cde60806e1f6724000402b52400260800ce30045d08066027cec0096073ee806c00340d8000c027760001008a0c000300800d0f001b6080182acd5000144526d8003c0804109000d10806a03d44c00060852cf300003080180702000056080037702260c8012080005906e590800a08557cf0000fc8012080da7100016880302c63b8000608001d301542c800e098e7b30000108004082ffe70000d880d208178cd000bdc80240810651000594804a08018d70022b8808a0809e5300017c8052080003d17db10809271da4c022c083a459000144806c0507fc0060080025700cf84812888193c002802fc0400ea080346d04c7b8845808001513b69d88028,
  0x809ba1005118803c08003711b83708018324de0003c0800557002d18806008007b50d18f880360b0e74000e04f36000780d04b004a808000591a1c6081700800de56f1780801e087823300002c8034080875b00396c80020801c8d00252880ba088584100004c80340819a4d000564806608f5957000030807a17eec40012022828000a08000bf080017b0265a5001e4103b80002189ae4001c48aa040026146a40003c1fd6c8008a0b63a40018026314000c0883e150000f4802208002ef108138802a08130cf00012c81b8083c353000424811a080025904c3f0801008001a500fab0802a08588f70001a4802a081d7910001f88038128cd8000a030144051e02411800523aa304001201a3a00042d873d40078080060700368480140826ac70002a480101abd640030080030501dae4801e0803215033be8802a02268c000e1b5ee80030052e980060,
  0x80029302c70c803e08811210000b881720811d5300365480ba064b90000e073dec007e334e880016080061106c06c802409b93400600809a8b00cc3c802602fc78000c70ab000022080009d080010715042d000208036530013888078080160f00e858801c08a295b0000308056b6decc00d69cac3800b008007f701dba8809a083ad9b00009c822a07b77001900819c87001e30834a0862c1b000224801005e86c0050031ccc003c08009e3001e64802811ccf400900800dff0ef70c806c03b244003201b90800060852a290000948034080166f013e84804e080afd50002b880780287b8000e043c3c0028080e8e5000414809c08004c117673c800608002cf0d32a88074080260b047860803c08002690195c880480a701ab000008803c08002e710786080880800683003ab080865b6f0c02681c688400ce37f8f8001203a0c40034022aac000e08174f70007108034,
  0x8132d90006d880240800419024570803c08001910141788038080033d080065b006f690102080074b112ea4811a14cf30000408098cf000cd8802c0800b29005ab0800a3782c40014080091d0095fc8054115a1400a8080673700d30480120812a2d00035880100805d6d00af6880300801597003ac8800808004c7202b28808e081858100231c809c01f9440048080244d02cc7c805a04bc300014052b9801980800557069ec8848c0416c000dc08007cf255f18802033c0c8002e08001670499bc802ac2b30800302167680012859f2c003cbdfce4010e080ba7f000a8080600800ab50017408038080a0d900037080280805a01008700806295c21c003c0e954c009c03a2bc00400804eb5000dec80029940a8005a0407a400160f08b800a808004cd00ccd881a60800aab00254c852009a80c002c0802a5f05314480042e6df4007a01b838002eb3f40c000c,
  0xcd725801b6081ff39000254800a08010870097c88012080c07f00012c80620804df900035080045218f800060a310b900000c8024100005344aa2c801e0806ffd0123a880603f9198000208232010001c4806001d5f4000a08007c918a0e0807a0775c40040027bac004e08007e1008c10801e08002f504184480260806b0f008b88804008005ab005718804208008db67355480660cac68042206d66402ca3cbc6002740800119080045d0164e9003c083b1fb000600802639bf0c000a080015d2dd020800805c9f0000603e54c00060eacb8003a0802897079014803608055fd011268800c080148d10a5808036080007f0dc11c803801c63c00540800cf700a42c803402010c001e0738480012059b74007a0530c0005208012972f013c80560939ad7000010809c2968d804483c16f800504c7908000c1a3ed00010080768500a950800c7d03e80120,
  0x8001f7011904806c01b8ac003e1d7158001cc61ad0000e1525540094080015d00d05c8012061488000c0804fcf0110d0800e775ffc000a0800107313500804408002f52c1aa88010080095909a878803608182ed000bac806c080015bda396481e0080975100722480180a149c001403adbc005a1143f8006c080115f00245080604ab25000d8080299b000b00832a08001b701fbf481fc74372400600800a8b003b7c8042080760f00e310801a0802cb700616c80760808dd90007b0810a08001af1428ec801807a57c001e0804e3d009cd0800a0675540078080018d01a3dc807e080003d0b4db0804201d2a40036526e60001208016ed07f49480ceb72de00010080109d1b0f00803c0839faf0003a8805003d6e8006c53d890003a082aaab000b7c81625fd828000866996803be0821e8d000384805008012470024a4811a02867800a2a94e5401fe,
  0x1ed428010a0800c3105f56c80280807e6b0095348038050f3c0022219270001e08077d501ae4480080a97fc003095329c0106070428006008107db0002e880320806c0500c31c845687351800e802d168002a08005bf0fa77c80b039ea94005202bb6000d408045af00131880247f8fd0011821f1800156080577700210c80081bb834007e0f8438002406a1800048054c50001c2f398800c87b617800160f126c003e08bec4b00008080040384480024049cb0002c080179b001058800408001f700a350801ebdc45c005a0832e75000060800c080222b0016c8804204ebc4000e0819c810001d880d208091f900bc8c81a4081e2bf0000a4802408027b90198d481d438df5c00b401a51c04780801c2700fd8c80140feb9c002434b9c400a008000d32b200c80064af7d8005a47f31c0024,
  0xda784009c080013900f4ec809e0a390f50000108078080031303448080280802ea30036f080923052e403a80800f0d02040480d0080132d0092ac80c2a11728026a08007c3002a1c8070080097100843c8116149998012414f490005008192e50000d080240806241000ce8800a01c974002a08018ad00b5e0800246a0d40052080277f00a9088024d984b0002c03b64800400800f0b0097988018570b8800660801ddb0bf274801401e52c005a0c9280005808001a51701f080480803e230018c08050080539500196081ea019d1c01ee0803ba50108708040080280700c1b084800801ff3001e90807208277190003cc807a084d28000c02b58000c4080b5d5002ce8803229eb4400220800d8d09843080b003667000224c4f1c0056081093d000700800408086c3000d08806e080127d032c2c802a94dee8006c08122b30005908012080092ba126c4803c080041b00512c8076,
  0x79dfc00520800907002fd08008cc47e0002408155f5001cd8803008766b1000148817a0538cc01de01b85803c608003b901193481260843def000150801aada0ec003005bb7400b20279480026081474f00082c8034080189d168564800c09a0a0500000c803207d9080124080a6d50009c08074282c88000a0cbcdc0086d41a2800061b06d4001608023dd002100807e026ab4001411c05400c01e544c00c05942e4014a0b56b805160833dd50002b480ea08007d30bdaa8805e233dfc002a0816c450013f8803808015cd0973d880280824eef000348801e0800ddb1a8614802a06ba780002081cf8500098c801c080228705040c800665d8a0001409df545000008801608017e9005b2c801ec56070007270794c00ba03c0780036080061766e01c802408002a514ce2c802a094950000808045130028a080540800de504f5c8800a,
  0xa7c3a000b408213850002b881a637a01404f608020ef1494c0803c080007f2f488880e008096cb0027988036080178d00154c800608010f302c630809a081408300141c8002184228001c0fed60001847e350007808000c10bc10080806e5a000022d952f4002608006a307a6b08006080112d1db9848082061920002a4a0b1400180b61e4000e09d7c0000c2f3cf800400844d67000048800808004a30066b8813c05c0a0002a08085eb000b7c8026080336b00800085b60222cc03b40805e4501cf448038080010f052dcc80f40800167036264802c0c5219b000004802e0804a1d000a20806808009e3008a508028146d00002a469974005a080040f022ab88026024ca4000a0299b80002080067902c69c803609d718002808007374a34a8800205c92c001e0803bad016148804608027e3020ea4805008021850eaed4801e0800d2b015c70801c0804b0d00af988032,
  0x35ac4c01240812f5b00012c8170a8953c018c10253c001c09b4ca300000c8032084d677000040802819c1d00020098fa0300001080280dd2e0004e09aecc0008c9e17c007c4f97c4001e08002831452008006080042503852c804805c2440042147060000608000c50800371012fb500180800bfb003cfc8002c2b460005e02ebb40006077da8008c0e0240002a2e220c0106080026b04c260842809b0b0023208008c30b38bc801408281f5000244805e6d009800ba080035901172480966f2b38000e08000f103a6dc8010080082300567c800208011c302e9a88016482f04001e08005d501f3808008338930004608061b5003a2c80800bd34400520811a3b00024080bc1350880034088b0870000608008047db0006604906c004e2459c800b2080213505405480720832cb90001208020028ca0001208163d90000bc802e,
  0x1fcc40024081341d000a9c801c08016eb06cf5480620800ad90474c8800a08001f3034f44804e047958000c08003d7005cd0802c080406d00c028808808022390009d881a60b86c1b000004800a0806779007308801e080033501620c801a080155f05ee28800c0800d6902846080160dc824000808029f300076c804e4d7e08002808fe381000048806809c6c8004c0831bc1000090818c08003c700862881208d400801b60808f8d00c0e4801ea8417000440893f7d00006880960800abd024a2480902465ec00c6083165700005082e20800b15002eac804808050830039bc819c3f42840030026f340020063dfc000c02fffc005e08056ad006cf0800e0800d790031fc80100802c09000dec80020801d530052d080460802051000924802c0803263000f7c80360401e000f41bb9e80030080176300430880b4797bb0013a0311e400780250b402fe080031d00771080840800599005ef88056,
  0x23a0c00360800a7f00261081b008005290244b0824004209000c808329990005008048080cf79002050806625bc0400240bf7d4010608011a1003090803808002ef008ea0807e0807e2f00aa8480060800337059d08802208000b5047de48008080146b000b3c80ee080864d007e188020d8255801c008001f7080028101411900120bbdf400740bfc6b90000048006041e10001e0a01cc00ac080154300156c802a080015100b7d8801a87a604003608002d7043808805a06ec3c007e080136d0084f881068c0e8c00a8080002908000490635c501948efb14011e2ab0e801ce0800a1f017ea480485b56b400240800f2501e74480620348e000540803c1f00398880423cf61c00545ca05c00100800f4d009f3c800c082520d0000b480020fcd700024341288000c082f5c9000050807c080368b01cc3882cc089570b0000a082700898fa500004082d00ff4a0000a080a5c1006c9c8068,
  0x8012d10039f0803c08022ed000f18800e5e7f740018bbd66c001008053ab0032f4800c0800a85001fa48048080009d0ba954801a080217d01b79080220802b27005e8c802401abd4009002061c000c08023e300876c801a08009e30021988040080103d034038801e02e314006021870c002a080438d0013c8800608003f5080052f0097d5001e080159700fd8080d80800071030870801e08b000500006c8024080008b02360483020801fff00408880e4080004308001af184581032408002c50354288016092364003621ff6000360821b9f00078c801a080922f00350080100800053060a208030080298700b58080b00800c951f9ea081a82c5ad0000204c3f400c4bca4440018039ce4003608005db08006f7002d49001411df80002e08338810004bc8014033a6c00360800511aefc1080c40805623001c3880e40800277012e4080300432600018169bf0007ea8690c003c1c401c002062954c0010,
  0x1541fc00d201fd80007208003a1045b2c807c1fc35c006e0800dbd1f9bc8817a080026b08002950110e501ae1b7308002c08016af1221a08010080004905550080480835ca70005d08024a05fd800565b4bfc001008000df03b5ec80aa08721750000288078080101f001798805e0800e8f48843c844086da640142080052702f3e8806c080028d19bd80802a080038f005cf48108032ff40006192150000e080040f08006a100649d0040081bee7001cbc818c081eab100024c807423534c001e044248007808001e7541bc880608f92880058083514100058880020800dd551e5dc804e43e028004c08024f50bdea0808a0c8a8400120800277040b78802605d40c00463953700056080585d000934804e0444e80288081ceb9000988826a1dc6a400880800bcb12480c806c0800c61006e7c80020800abd006668801c080095f002c4080621fa6bc037e02ac80010e06a8d4000a,
  0x8000c5080016706b875001e922cf80086080254b004bac80160dea500030085c4f500003080080800239080046300de81009a04d0f40006080368f01fa40801e0800fef00468c8030051bc40006314568009e0800a9fa32ff4809608003d1491a5080a007e330004801b720000e259c7c00160802029003e5880122a4ac400180800557005b8c80384bfc74002a08021f5015e008118080020bd2a4108080034010009a50e02c002a05adc8001a0800cb508f2dc80040808d2300e184802440d1fc000e785cd8003a083acd500039c806e080026509e46880c4085698d000270832007f810017e080e327000c6c8030083d9b50003cc802c08ab89f0000348048214a9c00280861fa90001bc817a0800d3f5f9148800c080155f0d0a10804a0ea154001008026ad01998c800e080ea11000560800c08009a90021e8800a2f196c00120802c9f004050800208009ef0265348028234aec002c,
  0x824fe30000f0800c085b4b10000a88006080277f000b4c8018047d54006024d6a4001814b3a400320815d570000b8800608000c18e96fc808208011390619388006082d8db0000cc80180801aff00741c809c080063d08006fb004eb5000e0828487000e1882021a8dc4021009872402340800b930044948018080188512fa14802a080006b0711d880f2080b10500147480ca02844000540807c4900b89880ce08758890000bc803608000350f34708004024ee8009214f29c005e06028800440816add0006e080840ceea8004625be64003816eb54000601f690007c03f3480002080bd6b000244807808283c90000648106d58fe8006604ebf4000608006c5007bc0805c081a1cd0016788174080023b014360809a081282d00035480020800a7b114a18821c2da37000c606886403660803be30004e8800a4946940006084f75700010880a8080b735000ee880302bd0b80012,
  0x8010210536748054178ffc00220c28e0001808000a70d75b080202d1f10003a08059ed003a7480240803db5002c7c801a080041b080043f00e6c100960813d1d003cc4800a47970000440800125080037702ff99004c080020b008fa0802a0832e6d0000b4800e08031f701ee5080180800a7500cf40802a0800815144254808a6540580052168c6c0048080403f00357c8014b40ed40046080036d08005770067510008080159b29572080841f11b8000c025b4000305b78a000ba1a79dc0046080abbb0095a0800e08084910007c4800c367e44001204997800700800cf71419488044769460001e174fa4010013df4c00380814ac10000ac81200edf7404801a6e64023a0b68c001f80801b7305e8708010524eb00024146dd8002cc80330001e1a2d8400183da3cc0042081fb3d000ca0800a080103900867c8012082ffc50003d8801256b83c005a,
  0x8013450129bc802808000f1080015d01755d001208017b30454f8806808001cd0dcf48803a080008308000e9c5eeb5002608003d700cbd8805a080d0690015ec80960802813003c8880403d069800b00800b6f004c58807c324ae001fa08179450000c48384165e6c0016080b66300016882ded695dc004e3483e0002802a870002a08209a500008480ba1243c8002c08019b5000f10804208048f703b8e480220f3d38001a3b077c0066080008b0800161064329000c26e81000420808461001324801e0809df10064f0807008d6e05000030804215f4a4000602ade0001e080aea7006714804e0800fd101e3a88002082f7130001fc803a0e06100002433fe4000a080cdc1004ea8800e01d39c002e080d40f001080800608003df6309fc80360800ddb00d3388018082723f000228800c0800529138e4080180808047012210801e01e624006e0a0468009aa9d39402dc0864a2100012c8044080224f03178484bc,
  0x3cb40004802e8f0003208002e3741d34804e08b0b7f000050803a08ed7c003c08018e500450c807a08004a900d3908034080070924328880240690600024085ad030001088006082301b0000b4803e0908e15000010801c080003d9a7ec8801e0c07ec00b601b8b0024a01beac00969d9e9002e808000df04a5208002080010f01109c802e162d80002008006231f5ac0802a080085d0074bc806c080315d024ea4802a080d9eb00074080360479840006080093507e7188010055758002a08ada29000084807803e58c00120808bfd00b04080180802063007b9080361245fc001e0506880098080191519b9c8806c08000e91fd8608054201878008a99a87c01180ad91c00ae0865017000228835c08079a3002de0840c0370c8003e1c95dc0034035e7400320800b991616808078080d343000cb0801c08000c108001e7057bb9000608009f7033d5c80180800c41015d5c8080,
  0x80037700e25c801e080021d09ba30802408022b701ebe8804a1666e400ac036204014c0932ddb000034835408286e1000134801c5922cc002ac8e8f001020830dff00015c81e208089b3004bb880b479cb80001011166000625849d40052024e28007a08201a10006d480be08046c701cd58806602379c004208002dd7202b8804808067df000318801e084bbcf0001148002037a9800580809de7000df880262038fc00047aaf0c003c08016db1f7a6c8012236c2800804818b80030051bc800400800595004d28801201aa54002c1c912c00645026a40018080020b08006ad008ba5001e08099ad0006d8809c0261000006107214001204665000501d6590006002555002ac08003fd007d48817482fa50000a0800089080063d01acad001805c6f4005449d5ec006608009eb01d26881e21a9264002a0bf6e00010,
  0x8017ff02b50080c61d469c037a0800c891db2808040080023924c6008014064b38006c0800269242f00802a0803ba50059d4804e73bcd0004c10d748008419d7f00080301cf000420800cb909b254809a080aa390007c880f008029830038888146085328b00011c802e01dd30005c0806d0d0008f880300804717002eb88040080061f0b14f8801a093631300001480d60800fe9002a18817608c1c21000074819e0800b650039b0813c08001bb00b5c880f0080135d0053888042db048c00a80801945018174803e0a7608001c541ad0001402b078001208006a12a3b2c801e371ba800120841ff30000f4806608092ad00147880780be118001e0803d1b000f64802208002650a42388030080010d0214988048267df8003808003710150b8829e16515c003e0864f6f000250813c0810b7d000918800211c59c0090080ddcf001ed4804ebf4958001c0800257012c00806c082a95f0000a8801e,
  0x788d4c0016047dc00030046c2000380800a97006830805e0e0ba4002a5131e000c208fde3b00001c80ca0800d69255288837a08095ad0002bc802208000e90800191019a710014080016f49c3b8804e080b56900370c8084109eac00e2080038f009d80800c08001a30093d88044080063d13006080660825285000134815a08030a9091ce081fe03bba4000c08005a70077c480200202fc009c01b35c002a080221b0534808016080416b002afc804463be9c00460a974000623bc62c001608005270087f08360024690015c0d4fe8007e03b004000cbbab5c0020084da230000f4800c080082702e1848006080e243000fa0800a081fe1300092480200800abd03e2e48096080005914e0a08052080016f2f829c8014081e44b00113c80065d1b280048029fc8003008000ef01713880180801cb70009b88054088b33100004080160800a970f029480a2080491f000750815c08005f36a45c8800c,
  0x80387d01099480f40801241002f0484b208006df00c5d8809ab0a02400187edd6400262e9258008a0801e710017bc80280801c730a70ac804a0584f000124f6474001c0905a2b000024800c080115f200364813408007372ac58c80f40800fef007adc802a71a108027e423ee4002a080748d00d1488064080023b90900080320811b15000fa48004318654001a3a4b60001c22e70800a8062d18005c04a7a000a00a896002b264ac04010408a1b4008a07cba000840807ed300bf38804e082139d00017c8030082915900020c804808d61c00dc08069430158c480c608008f90065288174080120d191d608008147b300040b200b0006c0800043058278800244ae54007e07c1180010080014b08005cf01741900560800649007274804e08024a1000710801808003fb042520801c0801639058db881cab0966c00480809749008ad480780800fd900968c8174,
  0x800773052cc4800408000650442ec803247e760001c0808e910001f8802013f46800b20f501c000c08007f700b91c80549742a40066155b0800480474180006080016f0f1cbc8078080fe8f001efc800c180f24002a0800a1f0ee0808032080041b387f4c8084087a0c04b00a39dc025e080addb00c9b88138058208006602cd8c00460802027117090800e77a2440022095612b000030801a0804aef001b7480840804c7300035c80fa1937a000089667d0005a01ff0c001e0801b05011420802238e59c000c080363705430c803c08016af0e70fc804a08a2a8002a0805fbd00e18c800a059010002a080069d1e195c801a0335f800220802ecd001d64802a02835000d80800b5700ff00804e58b4bc00aa081c2170000b0805a32a9d4002e08048a100ba00802414fe3800120801079012114804201b9300096080153d002f3480e0,
  0x2591c001e08013f3004058802e080139d002934800ebe595000c60803383000b2c802a08029d7014930806408b75810000a880060804e1d0024b480140800133567524802866a4dc001e06c3a80014025ac0006408011630410b88060080e4a900634880261e93a400a80801a8701f34c802a32e8e801a408017bf01a7808436080017b080080f00a26d008c080006508002570a22ed000a08a9e3b00007882600801f91000bd8805434e38000160815f85000144801408010f101c25c80884c188c004e080020907c980800608018ad000dbc803256a610001c0808639000c48809e08258c001e04be600022084a27300006c801a08001c13dec08801e0804627046b2c801c08232a50002dc804208001e7039ff080e4050a1800ce5da984010808023f300335c87b0097979d00001480a808038dd0410bc80060808fab0007c080100800115064e60800c0855a800061f35e4001a08009c7001d98800a8360dc0074,
  0x8000b340b870829c0802a730180f8802808034810007688104080062f234d4080c44fa478030c752be00038050410001203fed4004209dc28003c35a2b0001c16732800061a961c000208009590048f880580beb48004a0c1643b000004800c56626400360800097080015b07798100100800cb90019208038080025f07a3f080340805273001308801208382ff000564804e107568005c08005f305c7b0805a080b44300588480d00800e2100156c833e080109d127340804608013d905fff4802c7e5d8c001e080959b00aee0804c080033714ff88802a081b52f00201c809e0800b5d024ae880182af8a80024035f800048086584b00005080be12ab24008c081b1c300178481060800f670293708236088927b0000348072038200006410e46800420655bc020a080003d3d6260c0c008002d7a5dce081b038a9c0005002eca000180810f370010d0802a0c8fb4000c,
  0x858c0c0036036d38000862d448002e0480b4002a080157d27d2d8803608007eb06e88c806080a264015808002cf125ef48024ba2d7c009408006230048b4804a7c335800120e99e40054081986500013480280bf97c009206ac4800640800283044f70801405aa780262143f3400660816c43000138803c08002cf0858c0803c080215b10a7788152024b6c00cc05341403f60809ac300272080fc08018ad00a168804e080357b04f3fc804c08023b102271c80141283440004333e04002409cb4c00240805a1700198c8078027c54000c0804db101a19c802408043e10128648032261b8000d60a1f2e300000c80320213b000160803c170009548042080018d08003a10189c1002008003df034880804c01eb58004876a2c800780800047083fb8800c08008ad012450800c0801a69014448802675e5dc008a0c8258007208007cd06f6ac81d2,
  0x8043390006e480066ff6d8003208071cb000284801006c3cc004e08023d5024258801e0802fcf001074802a0803143000528802c08021350034f0801203611c002a5494480148786be80096080049d003d8c80080801c4509d0e4809608428c5000320803c03a2c8014240881c01227628e001de109cbc00da0800f6b0026b0801804ea000042080048b7eb9848028093b04f00000c80200802f81042e3c81980c96ab1000004817808000d30d5abc8038057cec001802279c0064080042d01056c803c67842c001802bdac002a0818b1d000ca8801e08000250800043cd5dd5003c0af4c4007a08001df08005150127c1001c080008901b468803608175db002064800e9ec600008408007c91ea8e880a0030a98036008000f108001fd01bd0903565697a4000c08018df00251c80160f616800380800fa347e5088004222c90001e080041b07725c8056b0cd9800040b39a0004e,
  0x4def540168082b50d0001f4811a87af4000100fe5e0000c08009e34697b88026080006d08001010359d500040202bc001a4135000016081c54f000384803c2bb9fc004860e8bc004208001611ab4e8800c1dbf50000208005d1003f1486ae0805dfd0130f0805804c860002a080924700084c801a080321d0245d8807c0310e0000c08009eb003ac8802c08010210021b08042d243fc005e3cc8d00014029cc8004c08018c70046b0801a080030500f4c4812020cc8c000a6603d80066065acc003c0800b7b037e24803c0804fbb01647c809602f94000301a87a0000e4d0b540070080162500cffc80240800175009894802a0800ac1004248803008129c7000168808608003a13bed0c810e08035710020c0813c03c8e800c6080025f0e2974800219845800707642f80044080006b1c0d9080720802fdd000ed48118080928d00dca48162080065323b668814a,
  0xd1628000440e4028005408004cf0076f0801c058bd8001e080625300675c800c03480c002409abe4001a08078dd000478801c08022ed00ea30802a0e0ebc0006369930003c08002a108003470137b90018b556d8005003a9d8004e01b52c001004206c009608000c703498084e208279f100007483a8096c7c001c027ce4001a080189d0eb70080060801d3f0008bc804004f80c00600a6494012601b048002002b228000a080f121000e4c801819de14000808002690149fc80c408000c108001150af47d003e061b7000040800d0302a9a880960800133835ee48006080061105d390800c0bf20800240aae5000141c1708000409c30000440804ac301bb988084081b4d90018508256080033b04d9f480480962c7100000c828285a790002608f7a400300814c59000e9c80283de03c009020b704005015274400d8,
  0x26c858002a0a876400404bf2dc008a080118d05e2f0804e083bd8b00003c800883ea9c005e081345d0001f8801408002f901c720804c04efd801260c2fdc017c080037104ed6c80b2080002f0709e0833c0e20c8025810e4c8007ad159ac00582927f4008c0800bb95b2d24802a0909aa100002880180830df70000588018080063dc81148801e08093a70002248006080778100034080040800fb3002028805a1e92ac0024080d03d00621c803c21a014000825396400be080042d05e84880740806c290009508066080094903ae448022080032900b640806c0802f830680b8810a0468c403484c78640390080b7f50002e480ea28e4f0001c080015d0941b8802006a4380046a93f7400180800a7f00174c802a0800595006c48806c68f73000060811f330015e4802c08002e30084a480640800c7305b044800ea574f8002e0801d39000864803c21a254002a,
  0x8027a7022a9c802810c23c00020802327017978800c0800a973ffa408042065504009608b2c1500005080360c653c00220802fdd007ce0802c3413f8004c136830002c09ad980042561fdc000a080424300588080544699f800565a653c016e326830022e080599f00112c80c603a0e8003a08007c9ab69fc812c060cb4019a0800c830036e880a090f9a8001a2c188c00066e8228004808017e108ca5880be08002c500516c8078021dbc010e0a5b70001a0ced7c00ea0836f350001288016080013d02478c8018082c52d000084806002c3c4000e08b43000348edb680054082874b00018080784f4670001a081f2e500079480b8080051b03984c82a8d8b1c40286080025708007d3007cb100680800b11003040807e08b979d000064804e4f4c3800340800653067d40801208004e100338480180301bc00840800aab0043148086,
  0x2f278001e0801eef0a11ac8010080028706b2ec80140801acf137a0480a8080169f000d6480b82640cc00022ade40001e0800ed501357c80a60804a41013e4881a6083ecc022c11649c023c08143290005b4806c080f30b000724802e08283e5000c4880120800de50252e4806630a8d80056080017f02ee6481200893c4100001c803c054d54002208000290c411080c0083b5000240800f312f21288140116cc800781f3c18006c080047f2acdc0801e080015d2c093c800a0819b25000150800608023bf00c2dc80068c6658001e08012cd00ea9c802a0827509000dc8800c647310003c080708700c138803c0e0ac0006e080cc8b0027ac80360665980036165d0400ca1dc5f80254080003d08002510a6a9102c808003553879c0839619367400c0080044f015c9c80020805e49003d30804008001c908003d10082b10036346ac40006a1c418006e08006f70141ac8006083089b0001308042,
  0x80cd630007f88026080115f05b24c803c2c12ec000c54b974002a0804333000c9880120355fc000407ec540092086b62d000028800c03adf0008e09459c003208011a514371081620c6cf401260850dd10001c083b40800e21002a58802215daac004e1b9df8006c0252600078080012504be10802c08220030014a880040800a1f05ed108036533334016a0805bd5001210802808001a5023c4080120228fc000208315d90000588058080049d0064088050080334100c08880168174f4001e08002577ea26080a4033ea80022080018d08001c9050db5001a0800b3f0042a0805e08000a763d344807ec2281800240800e7172462080a8d06e9000845a031800060804d6b000564800c0de56400120803f0d00ca80805023686000cc0814c9b003808800613b424000a084b781000078800c08010a5513930801208001f7017e4480e408fa65700002480600309b4006e,
  0x423fdc00280333b4008c080061f1c7af4800428ecfc003009863400020800a817e4948804202d2d4000a0800ae7001e60800e6ae28401e60dbd78000408011a7008d30800c8d44b80006083c9670000b480080af6dc00182904c40070080285d07e8dc8044080036d23d88c803c039b54001208a868007652910402760801f67001f50849e55017c000202273000240921b3d0000388060084f5d9000088803008003010263a8800c08025d90100f0802408051110004d8807015f46800a2080064701f32c800834461400780329a400160805491001ae8805a0803983024bdc801a0801723157750804e080044919606480520803dc9000870807807ecc00096080011902d384802005cd4400841670bc00105f373c004803cf8400500800b6500fa6c810091494c019a6bba68001855986800420822a870002cc8016,
  0x1158cc0170080018d1637d4801008011ab0020dc807e09d8b5b000018806e0c92cc0006080b3ed002620800c299f98000cbdc790001008002a50440708008b8be00006408002e3110cb88050080028701a398800a0309cc000c08084250008ac805a081f2fb000ac8801208013bb007fa480720800851b99af080600cdd10002c16f26800520800025064c1481080803401006834805405f52c00de0805b0f000480842c08263050000a8806c0800925372d50808c080445101b9688094080058f007410838a0800d1f004a7c800665b8f000202591f00006080d8fb00037c802a0282d000360469f40012081f691000340800a080009d0864e480740800dc701c9b4800608243b3000088803c0804eaf00134080460807e910006e4801a080038b0800443003e8100a2080b99300034c801601a7f0008a080254f0fd86c803c080022d6dec6c806e08005cf26945881380801ce1064378806a1a159404fe144048024e,
  0x25a7400768501a00002084a0b300031c8076c8f5b000300802bf90011d0802608001df076954800408069c5005ea48032080184304c5e88064080b449000e70806e080019100e6d4808404525c009a0802867047fe88006080fa3f00132c80121444f8005a1ae284021e04bd880424080036d0205b0800e0801237002e9c800c08005cf0332d48004080848b00b76c8044080050900d7e4803002c45c00461bfc60014c08014bd017f088058120318008a081dcb70000e4800c519a1400444857a4002a420e50001601ac94004ecbe96800020814a2b000824802408010790185fc805e0804f2500114080260803ec5005884804008028c102391c8056080102114c828800408000352dbac08062080253100092c800c0800251009d9c8042080001f0bbc60804808002e3006b5081f09d02f000020800a99003cdc856402c77c0064162ccc004e06d8c00066080914f000b7c8018,
  0x72cb3c005e93c7500026080035b0076348046080032b080038b0092b9000e76ab5400365044f00106080009506e58c802a080123701a190800808038e104a24080180441d00022022fd4005001d02c00600267ac01a201a508016a12727402a40800f1700155480e608009a9020e408070196ce000ce0801a870015648124080a1ab0001a4800234e3c80088040758005617761c004c02f27400180801fe100095480420267f00098083e40010001ddc000480806cf5002850800808019330040a080060802d9d00068c800a099d80000e080fb7d00324480d6d49f880132080750700039c806605c6e800b60806fcd00b3d4805a0813e970003c880a006c198000c08007c331a25082cc080406100c69881c0085fb4b000138813208007451294d4800e938068002a051cac0018083266f0002d4805a41144000900807a570018a081aa,
  0x8000c50de324801408001cd64fd44800617361800720801afb002d74801608000b58c287880201570b800a208748910000748028100006d4d9e2c8054086654b0000e4800608010af1c9d70809003303001800800c730023d0843808023a700888080d4080138b12df28809a0e8a040132080d58b000540801a02d2bc005a08000f108002e70186c9005a08533c3000154802a08255e30002f0807e0376c4002e080023b080031d021979001e0800fad22704c8116965ad0000c0802fc306b3f880583df96800120806cc7013b3c8014080079f0e09d480d208096e5010d3880300823cf9000088804808273f50000c88090b37758001830d7d8002e161c94004e0e92e0006c08002231e0e88862a084195d00006c818c046914000608002091349d08036080f91d003a8c803008007510a4424801209ff6000e0080170f0009a0800608f2b03000014800c01b73c00480810799003a6c8012080015169f328806c0eddf00012,
  0x1f8920001c384a38005a08538c0002080040f01d3308040080772d0018f0802c0213f800420f05d400060800eef0751e880549aebe001480922b0009c0801d690e857880389f77d80006080021d00968c808a080cc1d0003c8804207217c0004080e545000504801a026d0801da0305bc04c6080082903cbb8800c0ccd500066080464303f5f4801a022330000cd4c9c8005208059b102acb48012129cf0008a08004a302fe2c800c08019db12b87480320800c5b001600800a0801b830055bc8078121e9c003210fe38000601df3c009a08016f9017388803e0829e6d000b6c8046080172705595081460801b9d000d8481cc08802c0032080017508001910761d9012cb86af0040602cb8c000c08706690001148042080048105b3f88096080091d0144cc800c0804e4f0004ec802c1470ec00ba080320900138880b2080094d09369c800e0800445244928802e,
  0x44f4cc002008a1c400160801d1b070c80809805611000b2710d3c05700800119015cb480440f7b7c0012080014b16c7e08018450430000a0802d490089048030080017fd4bcd4803e08006a10095c08024415ca8008e63387c0002089db8b00005880dc080010d0be020809231a6b4001e08000c708003550157c1000a071dcc002096614c00061ff3a0006a100650b0004a4806271c8d800a2080062b002f2480120d7260000608012df002f84805e0817cb7000288801201a964008c087bc71000104803a36c7f800140800239077a4080e8080002b0bcf7080c2082376b00031c80ae174790009608050b700c2bc80102b038c007e08003df04e8b8800c085f7a100021080800800095065db080ca0b745c064a0800f07000f68800a57f20400a20ac9b0002408014d5014c58802cad1cd0000608027e30009ec802808014b10048e4802a08021f10013208080,
  0x39eff400b617bb4001960875f3700009c80c00800851003a5c800e026398002408005110bb490808a121624002408008210351ac80120994365000010800a0800de701ca9480560806b87021710802802ee60000e17b96400ba050e7000520813ea10001a480c60871ce90000608036080c09b005844803e08005652e1bd8807e0800eb1007684802208002cf15d668801e07a6940056048ad0001e6558ec004e1142d8003c0802e25007f00800c080038f03bd08800a3be50c008c0801bd100526c803c08003c700422c80b40a14b41000014802a1387b800060803d03020a64804817839c003408000891c40ac802608002ab0110a8808a03907c002a0804aef000b90803c14e588001c080201d010e6080380b81b0001e081bd6f00185c80640803ec3001bb48008067f0400309cbe04001e080068502120080160806b95003c0c8044af0b0401d40808c0b000b5c80dc,
  0x800d3f21efdc8056211d500058081c9e70000c08066080017f7cc7f4803c08004490084848032082898100038880e40644f00010031050012c0ab618008406153000cc0e05980218080025f08005cb0121d9003002abd80046080083300eba480360800425100dd080980801a7d0a4e0082160d34d400a01a354400200804f250085fc8084080161500eb1c80a20357f800040803a4b0066008032080824f00a63c80529cfd3801202fbf680072081886b000e948044080c499000c1c800a080817d0037c8803c08003f5c7614080980403f00274080007f0fd45880c80805eb700089882569686ac0038cf166400d6082e19f0005708032080157f00de0480160800853004740805c090fa830000388034031860000808001fd20ebb0800608182cf00082c804009ebd400442651ec0046049890002a57f5dc017c0800c0b0d3984803408009fd28590c81262b07d00462,
  0x805cc900bf7c800808009f50022e4807208000d3272e7081500802267003550800a080eadf000504806808061390012dc800a026448000c08004e19fc1e0801208001bb05a39c80566c21b0018a038c7c00380803b5f00853c831c08b00d500008480240e784c00d23899880014080179f000a00802a080258d00081480100814057000114807a081afa5000c58803c080997d0006e080be0802ea5001554803c032b2c000e17e09002940804c9301206880e4080041909c82080ba0800925002d2c800408024cb00438c8030d196c4003c08000df08002dd01019500ae292050004ec2424c006002ada4000c01ffa4002c08027b9006f1c804c08007e1003bc48014093e2c003a080b28b001a1080ba0800427027ef4806e0801ec1101860801c08000c112ebc8809e04108c0028080bd5f00a79480b6080023b00b39081980800191c425c080b8a4f8b000240801b59012408807a0800edb01243c80ac08006c500d2fc8090,
  0x800223032f3480301645bc016e08030710007e081da0c9dd400060802903005e20802c0803a6300e0c8807608003b301802480200f5b84001c08005e742d68c80b4159744003c080064d002634800e080643900c538806c01b190005893c4200080080016708004c10122210070080122b000f00803c08001993ef5f880780804dc9036d08807a080de770039a480ee0800aed0037c880b4080025f3ad5e082240800bb90320d8801e112874003408009850041dc8036bcc958001208019a90097ec803c080049310cc4481102eccac005ad7ded8001e207a3c005a14ee68003a080580f00c8948012080012500d11080f001d5b002f00463f00030909bb000d2081ec59000dfc80cc1ec23c004208002a503f2f080049fbf88003068ccb8004e0812f9b001f2c80e60d6e2000be08000e3080040903d02d006c08082150003b481a0c0cc14001c0b0604002609c4280082,
  0x82b17b0002bc81080807655003064820840baa400ce08001b70b1850806c0800d796ce2488028080002f0753a8801808006a30f62288084080058f04acd081ee0803c8501e6148070a180ec00080fc1f4002201a5200026081d18500035c802208018550061b080bc18a828014a02630c001c08992bf0000b4800808030d1000854800455a2ec005070b9ac000a26dc00000c2cb99802ae08009d9003a84803a08002f908db8880fe037bac004c2ca234000e080108508498880422425f4010e2d5888045a031df4001a5d2f60000aafd6f400480802b970125ac8036229b90001e04b1ec006839ceec002e283128006208028df0023a4805808006d90614f4803ea561d800c4080097100a71080ec03420800f6080011b01192c811a0800b15012f68800a0800649b92bb481701971d40072100660004e0801a930026e48034,
  0x8003050057008024080033704072880900817c8000e0d351c0088080166d00122480320805b19000328802812da880054088230001e39bd9c005a029160007406d6a80042092bcc0004080bbdb00602480060800b15007ce080180801633199050801a31b3ec001c08cf87b000054808407454400380800067032a64800ad94bf8012e08010c900117480ee08002c52871c0803008000bf082fe081d00802345034dc082e008001b701698081e20247ac0022080804b013ff8800e0ead840084081520b0003348004080074f3e5b3c8014080181d00cc7c802e08006852ec9f880b42e80600012080035957b0c4803e08018d105ec40812a0448ec00565320c000280800e0948d170801274bfa4001a0800ed10fe7888016125afc00ae0ee170001a3829e4005a080229d0accd880340f00c0005007c460007e08057e50012648040080033702325c81ac,
  0x2c5978003c08002f906dd00809c0800e270010288010080881b0008e8800e080241900730c804e8314d00006042a6c002808007d33c5694809808000590382848028113c1c002c7276fc00360809a550001d08064032d18001a02728c002e1859e800621b9034063a0800b7b014ac0803e0804531003f7c8030031f1c001660af380014080394d02731080060fcea4005aaf02d0006c2538080024080028102b730801801e0800024ac13d803586bd9d80026039e9c0004081522d00057c800808004810af1a4800a080141b1196d0802a21c6840066080906d000bd0800e080a9fd0063a4801e528188001637062c001808004070c8c4c80780eeb0c00a83ee17c008c08333df0004b4800c04366c010008090e9000b0480ea0800dc7002628819a0d8ed4021617d68801920806265000fdc80360a9b080004,
  0x8000ad080018d01787d0012080148d00ce30800c08006df007508808e01e78c003c0801cf9029c7c80d27e29a001b801add00010232a70002c046c280024083e3470001d080fca6da8801447a621005940817b39000178801008003350c3468800e08016f904da2c804c0800167080029303150d005c04e82c003408020c500dfbc804e176718000c08000fb031260801e0802ddf050664803005355c003c225eac0026073700002e81d41c008005adcc009c0800fbb00ce5c8078354ac4009c6d02ec000a0bf250008008004813204d0804c086c0770001c880065616240012080013908003d102c029002a48bd6c00425e2db0002008005f300e3f080520803ad5002ed480060802a8b004ce081220d5b9c00ca1527d8020608008511d0c2c819008016ed1baddc820a04baf80044080095939cb008046080149915fa2c815c95688c010e04e1200014,
  0x800c2f00691880bcd55d4002b61a73e402ae080052733ad388028080b87500124880143a598000340402d8003c080e4530010208092080112d14c44c800a17116800ba08114b9001aac806e05bdc8000608013eb00152c80460802a010133808032080092b01421c8018080008909013480900baa0c005e080642b00063080240807a5f0026888194119f60016e08051e301e94482f20e4420002039b860000a08390550001d480240804e9b0028148048458f34001a12448000540834e1f00014881ba1fccbc006232d4a0006a0805e1b0229a4802425b4140030092904001a401110002a054cf40018066704031c9e523c030e2db5780046080be070090e480241fd694005c240d24006411ff9400080800d2131974480460804ed10022c880843c97e0005c080115900861880280802a6500b0e8801e0bf31c0044,
  0x800fa702d99c80b6144938021a080031d395bd4800e0800a1f3dc018802868e008003c18a350003808001f702c2408054081dea50002c8806014e268000a081f55b0001a480662bd898004876ada800060c91bc004a1321180054104660006a0801f0d0cdfa48062080b91b000548801c5b29300030080035b95dc30805c4ca6a80064032af002ba08551e3000184804808003f109c734800411df5402427da520004e100b94011801da24004804a9f40002024700000ab595cc00127598580102080368b0194c482c008003d100cb548030080127906757480300fbeb400e80800e1704a30480380efffc00160838147000348800ea0e4540004081f3bb00159c8072200b50001437b1d802220b83d6b0000048178d8459c00680806dc301b14c80242e6804006426bd340036089f3590000188018,
  0x80023309c6f880cc0800209024370801e110c5c00040808357004674806e11f4d000ba1928d4004e08004b101288080d004362000f8510a1000286dda60003e0579f400040f93b40042080039708007c9004e49003222c874005e0800463375a68806c0800f07059d60847604ba0c012608ba78000a08005b301a0648006080041917b42880cc0814227002610807e14eb5400380801bbf011cec812a022ad001220800d010086a48006080f6df000560800a1448640044030334001c0856fff0001a4806602280000262c5664019208014b1000f10802e0801da7003d5c80660433c8003e12a0cc000601a2a000be1c5204007830401401a003b42c001008021e90038f4807a0800607abffa081fc08015d7003c7880b601d98c0096081a1f1000890800c08006fd0a45b8800a080a59d00779480924d2240000c080abd7003268803a,
  0x800c6d45802880360800fad003aa480261d5420000c0800593007bb880240206800052a891d402480806647003dac80540805c7502cf4480d8080aefd00403c80be48c88800d801e52801b208001d300f8ec80244a702c001c06b3ac01500287c40032080251300c860807e2045a401360800acf0022388002082079500022c80160800b7b005e98804e035cc400260801fa5004060810c2386c800026ab22400fa08017cb0b6a30807a098699100001c801008002e300627c80b00802e7f00c5d481c001d55c01ec08007cf0c8754826ac75210001a08005f3004c248016080004f080061f050911006810cb800004ce77380098080359b00b2488072d4723c0012051dc00096057a3c01ea02b2c001a4254c58002a0841aa90000cc80440b6ccc002a44b658008a1b139c0030824ccc000a080004908b74080e408053ff0219d88098,
  0x803bb9002468816c20ed7001b8227ce000602a5da000580800655003f9080020afd8400ae080183b0056508006c2c2ac004608150a3000168800807cd780028081a5c30001088024117b70010408042e3003b18803a0802807000594801a08188950006a0838839f2d000600801a3f229170801e080c5db00033c80140802e2d078c6480ac08002bd008994801e077e980018082c70d000498804a0832f5100011c801e08002dd227bd880ac08020e301b6c080a40e9b5802040882be9000050804e0819db300019c8126080086902da88814208030df003d14805a3ceaf00018319920000e143bac003044a46c00a276c720000a421e84001e037a10002a6e8fa40012240738002608121e1000244805208061550034c8806207b8a4019e08797bd000068815a08002e7456ce480482424fc007e0800e4b00cc7880b408000df0a950080720800fbb0150b48042,
  0x80049d36408480a85261b4054a08008512bd0e882d20c5254004e3bd748001c08003ad015bd080663626ac004e346458006603003c00080d6204001e0d01b0007c0800511c76cc88078080064d51cbb8802c45e230003401b288002602343400541aad04002a080467f0004408022cc936c0032083f4ed000068800608833e10000ec803608038e30688a08046080036d00caec80a208008690e6730802a0802ccf00093c834a534218018c214c1001de028bb4006e08037f303e308805204f4340116248e2800060f9a840064aeb784003c08012b901434c80740806fbf001cfc803a0c9b40002c864a28013e080026b011e04800c080b03f0003a4804e0803871001ce88022082b43b000084801208001fd031c5080a81000047101580803603e91c011c04efdc00be7124a0002c0808441000ff881062acb34010a,
  0x801fd30102588144080c09b00362080286ceeb0006608009a907e9b48174aaf22c0146bc8f30003c080095f002ac8805e08000a7080027705a98501ca08093430004888048033c6800820ef94c01a6080092b001e588190080069d020088800e08002cf023ad480060804879018b20804e08039a104a49480120272e00072080961f0001ac800a08469db00004880424a379c00780800e0923d0fc80181e5d2400f80801d6900359c81502d52c400044180bc0012080b3110019c8804408015b5021f40801008053db01aca0808a07446c05ca08015cd0e707881e80801e8f002b8880700808fb90004988030080927d003be8800808041bf02bd18800a0803e8700594c800810000f10c5ca480220800e1d00b43080025a29fc00460804bf70004e08036201ce400865570d800dc3e56b0001a080283f03a484803606401000060804f8100c46c806a080147100327080500804fcf000650802203b6340020,
  0xd2206800a87d3d6804c8080a597002438801808007e100d8c880420206cc002e0c5148003c0800167122370800204fb5c0028081bc77000324800608038d7000b70801e2f25e4002a080c9110001e0803003c6c0001e0e7714003e0800469084aa8801c1276b0003c08025430a6ff88036080009508000ad01b8ad01500800409016f2c80e635e70001ba080082700290481565189a0001a08003cb00f01c804c080038b00cf248026080098508db98800a01f10401ac08006df003c64828c118a1c004e08009250120488014080020b019780806c038348007208001f319e5cc80a209e380000a080474d000d1480503a111c007215cfb8007e371674002808191ad00033c8140082bafb000134805e0800a6f0019e0812e080062f00bdec810c02660400b64364800022087337b000084807208011ab094c38800c51aa40000c080020b05623880026ad4f4001e,
  0x80378d0007f8820ca01f60043e0803dc9008cb4801e08032f905610882d0080007102af5880c002f578001c0827adf0000f080c204e20c000a08001c9038d488006080023308003d101f0a5004e083dfff0002708038080ca9d000220801c080083f004c98804208076b701704c804208015251d6ee0801ecb2c2c001e089b9c3000048804e0949ec001205c9b800140803bd101bf80807008007cf601fe0812c080025902c2088024080064d156f008042080821f00072c800633e5500002112acc0064578ea401141484640054080035b008b148002080036d17fef08076022bcc001208004b103b4c0805a79ded400a808000d3154d948032080123700b738800602a15401da0a8f88004206982c00244776ec005e0b21700018083e6ab000060800e0fb23c00dc0801723023a548060082278f00006c802a03bf88000c5448600012128acc009608010730555f0814c,
  0x1d5ff80018084ac8007e080341900f80480720801271012708802a08000c70cbdfc805a04de2000380808077003d90802a7dbb2c006a08287ff000a98808408001b72fa3008048a01df0005a79989c029a083180100004880500806e77009068804247fd7c001e0800b8d170168801c0a2810008a11ca240072082309f0000a880a49507100082922fa4041604a48000b211b56c00320921c8002a55e584003c524ffc00302fe6f4002e080004f08000d337c6b1002a077de4002a08020ed08e9c8805a08016ed013dac8014cae9ec0024080738100fa7c800a031950001a08058030012ec81322ca3f8001609288c003008594b30000b4814a080047f0f8b3880506be3d800360801093013fb480420480080018c7be08001c0c0d20008a080022d00891c807a539ea800820b534400260801a23004da88028,
  0x8000ef2cb840802e03fcfc004206bb20000e01bc9400c403da7c004420b924017e8fbd5800b608027b3029494803a0e5c6800081b3068005a08001e702f5f480a208001f70b79d083820a92ab700000c800e0803c0d000b30800a0800095080010f58d37d000808221470007e480be01c4d0008a0800ddb7ba4ac803c08a98400860b67f8006611ce6c004608000b503f7e080300817b0f001140801a02026c00340800755005d84803c080006b02a1d4803009f324005608000e301a9608226080096b3b47ec81820e3cb0002a406db4000608003ad6316308028bf5920000608003a101497c800804207400120802f45001ae08040080d943000120801e0254dc00620483e00006080735700f4f4806a08000490328808102097d98b00000c80da0800c4100980882fa124f84015c217834003405d204005608045f701bc28801008061e10010988018,
  0x245cd8000c080008b33920080040e9b98002a1339a40062036520000c08009710465c8804608018b3011ea480980e14040168080028d00f184804819ad2c00a0080002f37e6248108080229f002de480cc080a9d90002ac807a53e910005417eca8034c08004c104329081a005f630004608016c301793480540236dc002a08005c999c5888038080004f0800095724c2900120810c87000a6c8022086087700027080f60817fd10014f48090080fc01000ccc802a05025000060828bbf0003fc80262057f8000c174b2000b4053b88001e08033a108c4ec80220346680068082ec310000e8800c08002930291d0801e0800841017aac810c08000c50800185087e7d004a0e35780030080bf330025a880e80801993001f98805c0f268004000800e7107ea80801e080044f8b7034801e08002ab0a7fe880426a12a4005a080276b0010b0806227ca24004e083e1fd00023080c0ba1d9000d8,
  0x80630004008004c700e07080800813045000410835404d03800120328ac004024891c002c02b864003c57d7b40022134a90006c080040f007008806808014b710f238804c0804165026bb08014080021d214058803a083c27700006c80560fb698003a08002e303846c804e2a2ad801440801db30059d0809c080552b0093a883aa2f6894006008044c900d24c803c080023900f094806008016eb00c56c802809090c001e08000351b1200802c08005b320946880460bc22c00cc080083302e6d480cc08003f500a194800c0804e1d001884802c0800a8191dd14807e3f24800024086ff8f0000c8801c08001b106d800803e08011d70456dc800a0800cb90020d08044095cc800de4158ac00ac08000c107ca0481be080092f003fc8816c080003d13458082d832dc5000720800a63034d5c802202227800180b1a68013e0479640036089d900032d74244008a,
  0x800db73fedcc80120816f6f000708800856cd080040491598000208002b301b82c804c08001e795f574808a0800295505278802001aba8010c129ff000180800a7b00d6e0801e08000fb0875f4806609dadd300001880081b79880058080099b7d0e3881081162080116027e24016e080021d0aec8084320b4d64012003bfec00a808036b903e0a4804c08005151f610480cc08021b50054b4806007dbec00080199b4001c080042d02d654802a0855af3000300808c22937800103eb218000c080018d080038b00f871003c37cb48002002549800480eca08002e08077d5000474802008116c300032c80340800443114ef4804a080033d02aaf08022030474009e278f3000be080058f07335c801e02d16800660800095050cac817a0800d01667d5880120801bc5045414810808859c005c082a4850005e48024094a5c001c09e8bc004a063d2803e4,
  0x80d1410001ac80b24e68d000140805d1300a1688016026b140006087f5550000308014080023300b3188010c2d708006008022030017e880021ff81c001208010690263e080f0080e07b0035c0824421acc8003008004ff003f788042071ab4000e0808b0900021880540800035042b9080060801ab905ecdc8016088ab80014080771d000b9080760800313012dbc8042244740004a08035b700140c823218940801c4080758b00ecc08084082421d0001e8805e08019b500117c803ed96c0000481fc2b0001602cf94004a046330001008003df0a2870803208017bf002a8c809c0800c83006194803604a8d800720c206c002e666ac8003c08044bf00ae308018082914d000120803c08000a31ed848810e0806539000d74806608000b5aa49c08096a614cc040a080010d10de008108080018510a8d083240801a51006c2880e40648200070080025908af00803808028f700cdd08022,
  0x5a450000c0821fb3000dc880260803761001b64801e085f9ff0000d0800c3f852800065fab2c001e08009c700b630800a080c56f00189c8012aa1c78001408026c9001cf080ba08051d3002bdc805a0801393083ea8800a4a52b4007209516550000308054080045d0043c8839601d0c40306427290006008012fd01833080d40807ca3000808800c080044557f310804208001f334bdf4809a020fe800aa0806f1f00ecfc806020443c005e0670f8000844e528000c08035c30023608046080042500a4f48132020df0003e0800955016c0c8028080075701062c806602bba8002c48f4c0000c0f30980018080275f002c688076080042d05f2ec80080800371a599348012082709b0006f8802a0bd66400707e2fc40048bc57c400262f22c8003c0806695003af0804208017c9001bdc80180bf5cc5000004801e08001cd4d356086e8097770003688b1740008,
  0x31d71803620803f370169cc80280800107d923e480de0800611131478809c080ca3700021080726ac83c003008198670016bc804ac82a6800100860569000078808010941800ae18df3c00480804445000994807811cfcc025e067480008408160550001588160080035f01171880502d4838007607c7340140080077376ced4807e080510b01e0b080ea47245c009cdabb74000a080374503a17080200527b000360802e0d004424807608001f7a7251880060aab8af00000c8020080c0b30030d48046080067f0032a0801222170c00780802eb7041afc801e0800f4d00c6f0806e0801fff002ac4800a08011630022e080720a0554020408000a70162cc82dc0803aa501fe3c808c0800a2101b1ac80ae6b38a80054081d1bb0006a080160a0e2400b4080279500e31c80620835abf0000b880a03d2798003e0800a9300503c8016080076160f0608212080065516ea9c800a080017b1a5668803c,
]

theorem S0 : RSFrame.seg 52065478000000 52065478998160 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000104100104054554155004455054510105514405514551555510404154101104115451514545115500115154514114115414454415550504504114554155514514144554415515154514515554514555554554514515515555515554515555514155554514554555555555515555555555514555555515554555555555514555554555555555551555555555555555555555515555555555555155555555555505555155555515555555155555555555555115555555555555554555554555555555555555555555555555554555555555555555545555555555555555555515555555555555555555555555555555555554555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065477991808 0x0 D0 7546 = true := by decide +kernel

theorem F : RSFrame.finOK 52065478000000 52065479000000 52065478998160 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000104100104054554155004455054510105514405514551555510404154101104115451514545115500115154514114115414454415550504504114554155514514144554415515154514515554514555554554514515515555515554515555514155554514554555555555515555555555514555555515554555555555514555554555555555551555555555555555555555515555555555555155555555555505555155555515555555155555555555555115555555555555554555554555555555555555555555555555554555555555555555545555555555555555555515555555555555555555555555555555555554555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065478 * 1000000 ≤ n → n < 52065479 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065478000000 52065477991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065478 <= b) (hhi : b < 52065479) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065478 52065479 RSData.cov b hb hlo hhi
